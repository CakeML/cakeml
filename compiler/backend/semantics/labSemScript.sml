(*
  The formal semantics of labLang.

  The semantics executes whole blocks: it never tracks a position
  inside a block. Control is a label (the pc field). A run of blocks
  continues structurally through FallThrough terminators and not-taken
  CondGoto terminators, and only a transfer of control to a label
  (Goto, taken CondGoto, GotoReg) goes back to the top-level loop.

  The semantics is parametric in an instance: the meaning of instance
  instructions, inst : 'i -> 'a dstate -> 'a dstate option, and of
  branch conditions, cond : 'j -> 'a dstate -> bool option. Both can
  only access registers, flags and memory.

  Registers are partial maps, as in stackLang: calls forget every
  register outside ffi_save_regs and all floating-point registers, so
  no oracle for clobbered registers is needed. Flags only live from
  instance instructions in a block body to the terminator of the same
  block: they are forgotten on entry to every block and by every core
  instruction.

  The clock is decremented at the following points, and only there:
  before each shared-memory operation, and before each transfer of
  control to a label. These are the points where Tick-free stackLang
  checks its clock (plus the control transfers, needed for
  termination), and every one of them is compiled to at least one
  machine instruction.
*)
Theory labSem
Ancestors
  labLang wordSem mallocSem asmSem fpSem targetSem[qualified]
Libs
  preamble

(* The part of the state that instance instructions can access. Flags
   are numbered by the instance; the target-neutral instance uses
   none. The memory domain contains only word-aligned addresses. *)
Datatype:
  dstate =
    <| regs       : num |-> 'a word_loc
     ; fp_regs    : num |-> word64
     ; flags      : num |-> bool
     ; mem        : 'a word -> 'a word_loc
     ; mem_domain : 'a word set
     ; be         : bool
     |>
End

Datatype:
  state =
    <| ds                : 'a dstate
     ; pc                : lab
     ; code              : ('i,'j) sec list
     ; clock             : num
     ; ffi               : 'ffi ffi_state
     ; shared_mem_domain : 'a word set
     ; ffi_save_regs     : num set
     ; ptr_reg           : num
     ; len_reg           : num
     ; ptr2_reg          : num
     ; len2_reg          : num
     ; link_reg          : num
     ; malloc_oracle     : num -> 'a word # ('a word -> 'a word)
     ; malloc_state      : ('a word # num) set
     ; malloc_arena      : 'a word set
     ; code_buffer       : ('a,8) buffer
     ; compile           : 'c -> ('i,'j) sec list -> (word8 list # 'c) option
     ; compile_oracle    : num -> 'c # ('i,'j) sec list
     |>
End

(* An instance: the meaning of instance instructions and of branch
   conditions. *)
Datatype:
  instance =
    <| inst : 'i -> 'a dstate -> 'a dstate option
     ; cond : 'j -> 'a dstate -> bool option
     |>
End

(* -- registers and addresses -- *)

Definition get_reg_def:
  get_reg r (ds:'a dstate) = FLOOKUP ds.regs r
End

Definition get_word_def:
  get_word r (ds:'a dstate) =
    case FLOOKUP ds.regs r of
    | SOME (Word w) => SOME w
    | _ => NONE
End

Definition set_reg_def:
  set_reg r v (ds:'a dstate) = ds with regs := ds.regs |+ (r,v)
End

Definition get_fp_def:
  get_fp d (ds:'a dstate) = FLOOKUP ds.fp_regs d
End

Definition set_fp_def:
  set_fp d v (ds:'a dstate) = ds with fp_regs := ds.fp_regs |+ (d,v)
End

Definition ri_val_def:
  ri_val (Reg r) (ds:'a dstate) = FLOOKUP ds.regs r ∧
  ri_val (Imm i) (ds:'a dstate) = SOME (Word (i2w i))
End

Definition eff_addr_def:
  eff_addr (Addr r off) (ds:'a dstate) =
    case get_word r ds of
    | SOME w => SOME (w + i2w off)
    | NONE => NONE
End

(* -- code -- *)

Definition find_section_def:
  find_section n [] = NONE ∧
  find_section n (Section k bs md :: rest) =
    if k = n then SOME bs else find_section n rest
End

(* the blocks from the one labelled m to the end of the section *)
Definition find_block_def:
  find_block m [] = NONE ∧
  find_block m (Block lo body t c :: bs) =
    if lo = SOME m then SOME (Block lo body t c :: bs) else find_block m bs
End

Definition fetch_def:
  fetch (Lab n m) code =
    case find_section n code of
    | NONE => NONE
    | SOME bs => find_block m bs
End

(* a program starts at label 0 of its first section *)
Definition start_pc_def:
  start_pc [] = Lab 0 0 ∧
  start_pc (Section k _ _ :: _) = Lab k 0
End

Definition dec_clock_def:
  dec_clock s = s with clock := s.clock - 1
End

Definition clear_flags_def:
  clear_flags s = s with ds := (s.ds with flags := FEMPTY)
End

Theorem clear_flags_clock[simp]:
  (clear_flags s).clock = s.clock
Proof
  simp[clear_flags_def]
QED

Theorem clear_flags_with_clock[simp]:
  clear_flags (s with clock := c) = clear_flags s with clock := c
Proof
  simp[clear_flags_def]
QED

(* registers that survive a call: the link register is always
   overwritten by the call sequence *)
Definition call_regs_def:
  call_regs s = DRESTRICT (s.ds.regs \\ s.link_reg) s.ffi_save_regs
End

(* -- shared memory -- *)

Definition sh_mem_ok_def:
  sh_mem_ok s (v:'a word) (n:num) ⇔
    if n = 0 then byte_aligned v ∧ v ∈ s.shared_mem_domain
    else byte_align v ∈ s.shared_mem_domain
End

Definition share_mem_load_def:
  share_mem_load r a s (n:num) =
    case eff_addr a s.ds of
    | NONE => (SOME Error, s)
    | SOME v =>
      if ¬sh_mem_ok s v n then (SOME Error, s) else
        case call_FFI s.ffi (SharedMem MappedRead) [n2w n]
               (word_to_bytes v F) of
        | FFI_final outcome => (SOME (Halt (FFI_outcome outcome)), s)
        | FFI_return new_ffi new_bytes =>
            (NONE, s with <| ffi := new_ffi;
                             ds := set_reg r (Word (word_of_bytes F 0w new_bytes)) s.ds |>)
End

Definition share_mem_store_def:
  share_mem_store r a s (n:num) =
    case (get_word r s.ds, eff_addr a s.ds) of
    | (SOME w, SOME v) =>
      if ¬sh_mem_ok s v n then (SOME Error, s) else
        (case call_FFI s.ffi (SharedMem MappedWrite) [n2w n]
                ((if n = 0 then word_to_bytes w F
                  else TAKE n (word_to_bytes w F)) ++ word_to_bytes v F) of
         | FFI_final outcome => (SOME (Halt (FFI_outcome outcome)), s)
         | FFI_return new_ffi new_bytes => (NONE, s with ffi := new_ffi))
    | _ => (SOME Error, s)
End

Definition share_mem_op_def:
  share_mem_op Load    r a s = share_mem_load r a s 0 ∧
  share_mem_op Load8   r a s = share_mem_load r a s 1 ∧
  share_mem_op Load16  r a s = share_mem_load r a s 2 ∧
  share_mem_op Load32  r a s = share_mem_load r a s 4 ∧
  share_mem_op Store   r a s = share_mem_store r a s 0 ∧
  share_mem_op Store8  r a s = share_mem_store r a s 1 ∧
  share_mem_op Store16 r a s = share_mem_store r a s 2 ∧
  share_mem_op Store32 r a s = share_mem_store r a s 4
End

(* -- calls -- *)

Definition call_ffi_def:
  call_ffi name s =
    case (get_word s.len_reg s.ds, get_word s.ptr_reg s.ds,
          get_word s.len2_reg s.ds, get_word s.ptr2_reg s.ds) of
    | (SOME w, SOME w2, SOME w3, SOME w4) =>
      (case (read_bytearray w2 (w2n w)
               (mem_load_byte_aux s.ds.mem s.ds.mem_domain s.ds.be),
             read_bytearray w4 (w2n w3)
               (mem_load_byte_aux s.ds.mem s.ds.mem_domain s.ds.be)) of
       | (SOME bytes, SOME bytes2) =>
         (case call_FFI s.ffi (ExtCall name) bytes bytes2 of
          | FFI_final outcome => (SOME (Halt (FFI_outcome outcome)), s)
          | FFI_return new_ffi new_bytes =>
              (NONE, s with <| ffi := new_ffi;
                               ds := (s.ds with <|
                                 mem := write_bytearray w4 new_bytes
                                          s.ds.mem s.ds.mem_domain s.ds.be;
                                 regs := call_regs s;
                                 fp_regs := FEMPTY |>) |>))
       | _ => (SOME Error, s))
    | _ => (SOME Error, s)
End

(* Install appends the new sections, but fetch looks sections up by
   name, so the semantics does not depend on where they are placed. *)
Definition install_def:
  install s =
    case code_buffer_install (FLOOKUP s.ds.regs s.ptr_reg)
           (FLOOKUP s.ds.regs s.len_reg) (FLOOKUP s.ds.regs s.ptr2_reg)
           (mem_load_byte_aux s.ds.mem s.ds.mem_domain s.ds.be)
           s.code_buffer of
    | NONE => (SOME Error, s)
    | SOME (bytes, cb) =>
      let (cfg, new_code) = s.compile_oracle 0 in
      let new_oracle = shift_seq 1 s.compile_oracle in
        case (s.compile cfg new_code, new_code) of
        | (SOME (bytes', cfg'), Section k _ _ :: _) =>
            if bytes = bytes' ∧ FST (new_oracle 0) = cfg' then
              (NONE, s with <| code := s.code ++ new_code;
                               code_buffer := cb;
                               compile_oracle := new_oracle;
                               ds := (s.ds with <|
                                 regs := call_regs s |+ (s.ptr_reg, Loc k 0);
                                 fp_regs := FEMPTY |>) |>)
            else (SOME Error, s)
        | _ => (SOME Error, s)
End

Definition malloc_def:
  malloc s =
    case get_word s.ptr_reg s.ds of
    | NONE => (SOME Error, s)
    | SOME sz =>
      let (a, c) = s.malloc_oracle 0 in
      let span = malloc_span a (w2n sz) in
      let s1 = s with malloc_oracle := shift_seq 1 s.malloc_oracle in
        if malloc_ok s.malloc_arena s.ds.mem_domain a (w2n sz) then
          (NONE, s1 with <|
                   malloc_state := (a, w2n sz) INSERT s.malloc_state;
                   ds := (s.ds with <|
                     mem_domain := s.ds.mem_domain ∪ span;
                     mem := (λx. if x ∈ span then Word (c x) else s.ds.mem x);
                     regs := call_regs s |+ (s.ptr_reg, Word a);
                     fp_regs := FEMPTY |>) |>)
        else
          (NONE, s1 with ds := (s.ds with <|
                   regs := call_regs s |+ (s.ptr_reg, Word 0w);
                   fp_regs := FEMPTY |>))
End

Definition free_def:
  free s =
    case get_word s.ptr_reg s.ds of
    | NONE => (SOME Error, s)
    | SOME a =>
      (case some n. (a, n) ∈ s.malloc_state of
       | NONE => (SOME Error, s)
       | SOME n =>
           (NONE, s with <|
                    malloc_state := s.malloc_state DELETE (a, n);
                    ds := (s.ds with <|
                      mem_domain := s.ds.mem_domain DIFF malloc_span a n;
                      regs := call_regs s;
                      fp_regs := FEMPTY |>) |>))
End

(* -- instructions and blocks -- *)

(* The core instructions (all but Asm) forget the flags. *)
Definition exec_instr_def:
  exec_instr isa (Asm i) s =
    (case isa.inst i s.ds of
     | NONE => (SOME Error, s)
     | SOME ds => (NONE, s with ds := ds)) ∧
  exec_instr isa (LocValue r (Lab n m)) s =
    (NONE, clear_flags (s with ds := set_reg r (Loc n m) s.ds)) ∧
  exec_instr isa (ShareMem op r a) s =
    (if s.clock = 0 then (SOME TimeOut, s)
     else share_mem_op op r a (clear_flags (dec_clock s))) ∧
  exec_instr isa (CallFFI name) s = call_ffi name (clear_flags s) ∧
  exec_instr isa Install s = install (clear_flags s) ∧
  exec_instr isa Malloc s = malloc (clear_flags s) ∧
  exec_instr isa Free s = free (clear_flags s)
End

Definition run_body_def:
  run_body isa [] s = (NONE, s) ∧
  run_body isa (i::is) s =
    case exec_instr isa i s of
    | (NONE, s1) => run_body isa is s1
    | res => res
End

Datatype:
  next = NextBlock lab | Stop machine_result
End

(* transfer of control to a label: the only place where a run of
   blocks hands control back to the top-level loop *)
(* the cutset of a block: on a jump only its registers stay *)
Definition cut_regs_def:
  cut_regs NONE s = s ∧
  cut_regs (SOME (live:num |-> unit)) s =
    s with ds := (s.ds with regs := DRESTRICT s.ds.regs (FDOM live))
End

Definition goto_def:
  goto l c s =
    if s.clock = 0 then (SOME (Stop TimeOut), s)
    else (SOME (NextBlock l), cut_regs c (dec_clock s))
End

(* A terminator either continues with the next block of the list
   (NONE) or ends the run of blocks. *)
Definition step_term_def:
  step_term isa FallThrough c s = (NONE, s) ∧
  step_term isa (Goto l) c s = goto l c s ∧
  step_term isa (CondGoto j l) c s =
    (case isa.cond j s.ds of
     | SOME T => goto l c s
     | SOME F => (NONE, s)
     | NONE => (SOME (Stop Error), s)) ∧
  step_term isa (GotoReg r) c s =
    (case get_reg r s.ds of
     | SOME (Loc n m) => goto (Lab n m) c s
     | _ => (SOME (Stop Error), s)) ∧
  step_term isa Exit c s =
    (case get_word s.ptr_reg s.ds of
     | SOME w =>
         (SOME (Stop (Halt (if w = 0w then Success else Resource_limit_hit))),
          s)
     | NONE => (SOME (Stop Error), s))
End

Definition step_block_def:
  step_block isa (Block lo body t c) s =
    case run_body isa body (clear_flags s) of
    | (SOME r, s1) => (SOME (Stop r), s1)
    | (NONE, s1) => step_term isa t c s1
End

Definition run_blocks_def:
  run_blocks isa [] s = (Stop Error, s) ∧
  run_blocks isa (b :: bs) s =
    case step_block isa b s of
    | (NONE, s1) => run_blocks isa bs s1
    | (SOME nx, s1) => (nx, s1)
End

(* Running from a position (rest of a body, its terminator, the blocks
   after it); unlike run_blocks it does not forget the flags. *)
Definition run_from_def:
  run_from isa (body, t, c, bs) s =
    case run_body isa body s of
    | (SOME r, s1) => (Stop r, s1)
    | (NONE, s1) =>
      case step_term isa t c s1 of
      | (NONE, s2) => run_blocks isa bs s2
      | (SOME nx, s2) => (nx, s2)
End

(* -- the clock never increases within a run of blocks -- *)

Theorem share_mem_op_clock[local]:
  share_mem_op op r a s = (res, s1) ⇒ s1.clock = s.clock
Proof
  Cases_on `op`
  \\ rw[share_mem_op_def, share_mem_load_def, share_mem_store_def]
  \\ gvs[AllCaseEqs()]
QED

Theorem calls_clock[local]:
  (call_ffi name s = (res, s1) ⇒ s1.clock = s.clock) ∧
  (install s = (res, s1) ⇒ s1.clock = s.clock) ∧
  (malloc s = (res, s1) ⇒ s1.clock = s.clock) ∧
  (free s = (res, s1) ⇒ s1.clock = s.clock)
Proof
  rpt conj_tac
  >- (rw[call_ffi_def] \\ gvs[AllCaseEqs()])
  >- (
    rw[install_def] \\ gvs[AllCaseEqs()]
    \\ Cases_on `s.compile_oracle 0` \\ gvs[AllCaseEqs()])
  >- (
    rw[malloc_def] \\ gvs[AllCaseEqs()]
    \\ Cases_on `s.malloc_oracle 0` \\ gvs[AllCaseEqs()])
  \\ rw[free_def] \\ gvs[AllCaseEqs()]
QED

Theorem exec_instr_clock[local]:
  exec_instr isa i s = (res, s1) ⇒ s1.clock ≤ s.clock
Proof
  Cases_on `i`
  >~ [`Asm j`] >- (rw[exec_instr_def] \\ gvs[AllCaseEqs()])
  >~ [`LocValue r l`] >- (Cases_on `l` \\ rw[exec_instr_def] \\ simp[])
  >~ [`ShareMem op r a`] >- (
    rw[exec_instr_def] \\ imp_res_tac share_mem_op_clock
    \\ gvs[dec_clock_def])
  \\ rw[exec_instr_def] \\ imp_res_tac calls_clock \\ simp[]
QED

Theorem run_body_clock[local]:
  ∀is s res s1. run_body isa is s = (res, s1) ⇒ s1.clock ≤ s.clock
Proof
  Induct \\ rw[run_body_def]
  \\ Cases_on `exec_instr isa h s` \\ rename1 `_ = (r0, s0)`
  \\ drule exec_instr_clock
  \\ Cases_on `r0` \\ gvs[]
  \\ first_x_assum drule \\ simp[]
QED

Theorem step_block_clock[local]:
  step_block isa b s = (nx, s1) ⇒
  s1.clock ≤ s.clock ∧ ∀l. nx = SOME (NextBlock l) ⇒ s1.clock < s.clock
Proof
  Cases_on `b` \\ rename1 `Block lo body t c`
  \\ simp[step_block_def]
  \\ Cases_on `run_body isa body (clear_flags s)` \\ rename1 `_ = (r0, s0)`
  \\ drule run_body_clock \\ simp[] \\ rpt strip_tac
  \\ Cases_on `r0` \\ gvs[]
  \\ Cases_on `t` \\ Cases_on `c`
  \\ gvs[step_term_def, goto_def, dec_clock_def, cut_regs_def, AllCaseEqs()]
QED

Theorem run_blocks_clock:
  ∀bs s l s1. run_blocks isa bs s = (NextBlock l, s1) ⇒ s1.clock < s.clock
Proof
  Induct \\ simp[run_blocks_def]
  \\ rpt gen_tac
  \\ Cases_on `step_block isa h s` \\ rename1 `_ = (nx, s0)`
  \\ drule step_block_clock \\ strip_tac
  \\ Cases_on `nx` \\ rw[] \\ gvs[]
  \\ first_x_assum drule \\ simp[]
QED

(* -- top level -- *)

Definition evaluate_def:
  evaluate isa s =
    case fetch s.pc s.code of
    | NONE => (Error, s)
    | SOME bs =>
      case run_blocks isa bs s of
      | (NextBlock l, s1) => evaluate isa (s1 with pc := l)
      | (Stop r, s1) => (r, s1)
Termination
  WF_REL_TAC `measure (λ(isa,s). s.clock)`
  \\ rw[] \\ imp_res_tac run_blocks_clock \\ simp[]
End

Definition semantics_def:
  semantics isa s =
  if ∃k. FST (evaluate isa (s with clock := k)) = Error then Fail
  else
    case some res.
      ∃k t outcome.
        evaluate isa (s with clock := k) = (Halt outcome, t) ∧
        res = Terminate outcome t.ffi.io_events
      of
    | SOME res => res
    | NONE =>
      Diverge
         (build_lprefix_lub
           (IMAGE (λk. fromList
              (SND (evaluate isa (s with clock := k))).ffi.io_events) UNIV))
End

(* -- the target-neutral instance --

   The instance instructions are asm$inst and their semantics,
   asm_isem, is defined on the register and memory part (dstate) of
   the state. Values are word_loc, so code addresses stay symbolic;
   only register moves and whole-word loads and stores may handle a
   Loc. The definitions follow stackSem$inst closely, which keeps the
   instruction case of the stack_to_lab proof simple. Branch conditions
   compare a register with a register or an immediate; the instance
   never uses flags. *)

Definition binop_word_def:
  binop_word Add (w1:'a word) w2 = w1 + w2 ∧
  binop_word Sub w1 w2 = w1 - w2 ∧
  binop_word And w1 w2 = word_and w1 w2 ∧
  binop_word Or  w1 w2 = word_or w1 w2 ∧
  binop_word Xor w1 w2 = word_xor w1 w2
End

Definition arith_sem_def:
  (arith_sem (Binop b r1 r2 ri) (ds:'a dstate) =
     if b = Or ∧ ri = Reg r2 then
       (case get_reg r2 ds of
        | SOME v => SOME (set_reg r1 v ds)
        | NONE => NONE)
     else
       case (get_word r2 ds, ri_val ri ds) of
       | (SOME w1, SOME (Word w2)) =>
           SOME (set_reg r1 (Word (binop_word b w1 w2)) ds)
       | _ => NONE) ∧
  (arith_sem (Shift l r1 r2 ri) ds =
     case (get_word r2 ds, ri_val ri ds) of
     | (SOME w1, SOME (Word w2)) =>
         if w2n w2 < dimindex (:'a) then
           SOME (set_reg r1 (Word (word_shift l w1 (w2n w2))) ds)
         else NONE
     | _ => NONE) ∧
  (arith_sem (Div r1 r2 r3) ds =
     case (get_word r3 ds, get_word r2 ds) of
     | (SOME q, SOME w2) =>
         if q ≠ 0w then SOME (set_reg r1 (Word (w2 / q)) ds) else NONE
     | _ => NONE) ∧
  (arith_sem (AddCarry r1 r2 r3 r4) ds =
     case (get_word r2 ds, get_word r3 ds, get_word r4 ds) of
     | (SOME w2, SOME w3, SOME w4) =>
         let r = w2n w2 + w2n w3 + (if w4 = 0w then 0 else 1) in
           SOME (set_reg r4 (Word (if dimword (:'a) ≤ r then 1w else 0w))
                   (set_reg r1 (Word (n2w r)) ds))
     | _ => NONE) ∧
  (arith_sem (LongMul r1 r2 r3 r4) ds =
     case (get_word r3 ds, get_word r4 ds) of
     | (SOME w3, SOME w4) =>
         let r = w2n w3 * w2n w4 in
           SOME (set_reg r2 (Word (n2w r))
                   (set_reg r1 (Word (n2w (r DIV dimword (:'a)))) ds))
     | _ => NONE) ∧
  (arith_sem (LongDiv r1 r2 r3 r4 r5) ds =
     case (get_word r3 ds, get_word r4 ds, get_word r5 ds) of
     | (SOME w3, SOME w4, SOME w5) =>
         let n = w2n w3 * dimword (:'a) + w2n w4 in
         let d = w2n w5 in
         let q = n DIV d in
           if d ≠ 0 ∧ q < dimword (:'a) then
             SOME (set_reg r1 (Word (n2w q))
                     (set_reg r2 (Word (n2w (n MOD d))) ds))
           else NONE
     | _ => NONE) ∧
  (arith_sem (AddOverflow r1 r2 r3 r4) ds =
     case (get_word r2 ds, get_word r3 ds) of
     | (SOME w2, SOME w3) =>
         SOME (set_reg r4
                 (Word (if w2i (w2 + w3) ≠ w2i w2 + w2i w3 then 1w else 0w))
                 (set_reg r1 (Word (w2 + w3)) ds))
     | _ => NONE) ∧
  (arith_sem (SubOverflow r1 r2 r3 r4) ds =
     case (get_word r2 ds, get_word r3 ds) of
     | (SOME w2, SOME w3) =>
         SOME (set_reg r4
                 (Word (if w2i (w2 - w3) ≠ w2i w2 - w2i w3 then 1w else 0w))
                 (set_reg r1 (Word (w2 - w3)) ds))
     | _ => NONE) ∧
  (arith_sem (IMul rd ra rb ro) ds =
     case (get_word ra ds, get_word rb ds) of
     | (SOME a, SOME b) =>
         SOME (set_reg ro
                 (Word (if w2i (a * b) ≠ w2i a * w2i b then 1w else 0w))
                 (set_reg rd (Word (a * b)) ds))
     | _ => NONE) ∧
  (arith_sem (IDiv rq rr ra rb) ds =
     case (get_word ra ds, get_word rb ds) of
     | (SOME wa, SOME wb) =>
         let a = w2i wa in
         let b = w2i wb in
         let q = a quot b in
         let wq = i2w q : 'a word in
           if b ≠ 0 ∧ w2i wq = q then
             SOME (set_reg rq (Word wq) (set_reg rr (Word (i2w (a rem b))) ds))
           else NONE
     | _ => NONE)
End

(* Word accesses need an aligned address in the domain; the domain
   only holds aligned addresses, the explicit check keeps the
   semantics independent of that invariant. *)
Definition mem_sem_def:
  (mem_sem Load r a (ds:'a dstate) =
     case eff_addr a ds of
     | SOME w =>
         if byte_aligned w ∧ w ∈ ds.mem_domain
         then SOME (set_reg r (ds.mem w) ds) else NONE
     | NONE => NONE) ∧
  (mem_sem Store r a ds =
     case (eff_addr a ds, get_reg r ds) of
     | (SOME w, SOME v) =>
         if byte_aligned w ∧ w ∈ ds.mem_domain
         then SOME (ds with mem := (w =+ v) ds.mem) else NONE
     | _ => NONE) ∧
  (mem_sem Load8 r a ds =
     case eff_addr a ds of
     | SOME w =>
         (case mem_load_byte_aux ds.mem ds.mem_domain ds.be w of
          | SOME b => SOME (set_reg r (Word (w2w b)) ds)
          | NONE => NONE)
     | NONE => NONE) ∧
  (mem_sem Store8 r a ds =
     case (eff_addr a ds, get_word r ds) of
     | (SOME w, SOME v) =>
         (case mem_store_byte_aux ds.mem ds.mem_domain ds.be w (w2w v) of
          | SOME m => SOME (ds with mem := m)
          | NONE => NONE)
     | _ => NONE) ∧
  (mem_sem Load32 r a ds =
     case eff_addr a ds of
     | SOME w =>
         (case mem_load_32 ds.mem ds.mem_domain ds.be w of
          | SOME v => SOME (set_reg r (Word (w2w v)) ds)
          | NONE => NONE)
     | NONE => NONE) ∧
  (mem_sem Store32 r a ds =
     case (eff_addr a ds, get_word r ds) of
     | (SOME w, SOME v) =>
         (case mem_store_32 ds.mem ds.mem_domain ds.be w (w2w v) of
          | SOME m => SOME (ds with mem := m)
          | NONE => NONE)
     | _ => NONE) ∧
  (mem_sem Load16 r a ds = NONE) ∧
  (mem_sem Store16 r a ds = NONE)
End

Definition fp_sem_def:
  (fp_sem (FPLess r d1 d2) (ds:'a dstate) =
     case (get_fp d1 ds, get_fp d2 ds) of
     | (SOME f1, SOME f2) =>
         SOME (set_reg r (Word (if fp64_lessThan f1 f2 then 1w else 0w)) ds)
     | _ => NONE) ∧
  (fp_sem (FPLessEqual r d1 d2) ds =
     case (get_fp d1 ds, get_fp d2 ds) of
     | (SOME f1, SOME f2) =>
         SOME (set_reg r (Word (if fp64_lessEqual f1 f2 then 1w else 0w)) ds)
     | _ => NONE) ∧
  (fp_sem (FPEqual r d1 d2) ds =
     case (get_fp d1 ds, get_fp d2 ds) of
     | (SOME f1, SOME f2) =>
         SOME (set_reg r (Word (if fp64_equal f1 f2 then 1w else 0w)) ds)
     | _ => NONE) ∧
  (fp_sem (FPMov d1 d2) ds =
     case get_fp d2 ds of
     | SOME f => SOME (set_fp d1 f ds)
     | NONE => NONE) ∧
  (fp_sem (FPAbs d1 d2) ds =
     case get_fp d2 ds of
     | SOME f => SOME (set_fp d1 (fp64_abs f) ds)
     | NONE => NONE) ∧
  (fp_sem (FPNeg d1 d2) ds =
     case get_fp d2 ds of
     | SOME f => SOME (set_fp d1 (fp64_negate f) ds)
     | NONE => NONE) ∧
  (fp_sem (FPSqrt d1 d2) ds =
     case get_fp d2 ds of
     | SOME f => SOME (set_fp d1 (fix_NaN (fp64_sqrt roundTiesToEven f)) ds)
     | NONE => NONE) ∧
  (fp_sem (FPAdd d1 d2 d3) ds =
     case (get_fp d2 ds, get_fp d3 ds) of
     | (SOME f1, SOME f2) =>
         SOME (set_fp d1 (fix_NaN (fp64_add roundTiesToEven f1 f2)) ds)
     | _ => NONE) ∧
  (fp_sem (FPSub d1 d2 d3) ds =
     case (get_fp d2 ds, get_fp d3 ds) of
     | (SOME f1, SOME f2) =>
         SOME (set_fp d1 (fix_NaN (fp64_sub roundTiesToEven f1 f2)) ds)
     | _ => NONE) ∧
  (fp_sem (FPMul d1 d2 d3) ds =
     case (get_fp d2 ds, get_fp d3 ds) of
     | (SOME f1, SOME f2) =>
         SOME (set_fp d1 (fix_NaN (fp64_mul roundTiesToEven f1 f2)) ds)
     | _ => NONE) ∧
  (fp_sem (FPDiv d1 d2 d3) ds =
     case (get_fp d2 ds, get_fp d3 ds) of
     | (SOME f1, SOME f2) =>
         SOME (set_fp d1 (fix_NaN (fp64_div roundTiesToEven f1 f2)) ds)
     | _ => NONE) ∧
  (fp_sem (FPFma d1 d2 d3) ds =
     case (get_fp d1 ds, get_fp d2 ds, get_fp d3 ds) of
     | (SOME f1, SOME f2, SOME f3) => SOME (set_fp d1 (fpfma f1 f2 f3) ds)
     | _ => NONE) ∧
  (fp_sem (FPMovToReg r1 r2 d) ds =
     case get_fp d ds of
     | SOME v =>
         if dimindex (:'a) = 64 then SOME (set_reg r1 (Word (w2w v)) ds)
         else SOME (set_reg r2 (Word ((63 >< 32) v))
                      (set_reg r1 (Word ((31 >< 0) v)) ds))
     | NONE => NONE) ∧
  (fp_sem (FPMovFromReg d r1 r2) ds =
     if dimindex (:'a) = 64 then
       (case get_word r1 ds of
        | SOME w1 => SOME (set_fp d (w2w w1) ds)
        | NONE => NONE)
     else
       (case (get_word r1 ds, get_word r2 ds) of
        | (SOME w1, SOME w2) => SOME (set_fp d (w2 @@ w1) ds)
        | _ => NONE)) ∧
  (fp_sem (FPToInt d1 d2) ds =
     case get_fp d2 ds of
     | NONE => NONE
     | SOME f =>
       case fp64_to_int roundTiesToEven f of
       | NONE => NONE
       | SOME i =>
         let w = i2w i : word32 in
           if w2i w ≠ i then NONE
           else if dimindex (:'a) = 64 then SOME (set_fp d1 (w2w w) ds)
           else
             case get_fp (d1 DIV 2) ds of
             | NONE => NONE
             | SOME f0 =>
                 let (h, l) = if ODD d1 then (63, 32) else (31, 0) in
                   SOME (set_fp (d1 DIV 2) (bit_field_insert h l w f0) ds)) ∧
  (fp_sem (FPFromInt d1 d2) ds =
     if dimindex (:'a) = 64 then
       (case get_fp d2 ds of
        | SOME f =>
            SOME (set_fp d1
                    (int_to_fp64 roundTiesToEven (w2i ((31 >< 0) f : word32))) ds)
        | NONE => NONE)
     else
       (case get_fp (d2 DIV 2) ds of
        | SOME v =>
            let i = w2i (if ODD d2 then (63 >< 32) v else (31 >< 0) v : 'a word) in
              SOME (set_fp d1 (int_to_fp64 roundTiesToEven i) ds)
        | NONE => NONE))
End

Definition asm_isem_def:
  asm_isem Skip (ds:'a dstate) = SOME ds ∧
  asm_isem (Const r i) ds = SOME (set_reg r (Word (i2w i)) ds) ∧
  asm_isem (Arith a) ds = arith_sem a ds ∧
  asm_isem (Mem m r a) ds = mem_sem m r a ds ∧
  asm_isem (FP f) ds = fp_sem f ds
End

(* Branch conditions: wordSem's word_cmp, which also decides some
   comparisons of code addresses, e.g. that label-0 addresses are
   even. *)
Definition asm_cond_def:
  asm_cond ((c, r, ri) : cmp # num # reg_imm) (ds:'a dstate) =
    case (get_reg r ds, ri_val ri ds) of
    | (SOME x, SOME y) => wordSem$word_cmp c x y
    | _ => NONE
End

Definition asm_instance_def:
  asm_instance = <| inst := asm_isem; cond := asm_cond |>
End

(* The semantics of the target-neutral instance. *)
Overload asm_evaluate = “labSem$evaluate asm_instance”
Overload asm_semantics = “labSem$semantics asm_instance”
