(*
  This compiler phase generates concrete (ARM, x64, ag32, RISC-V,
  MIPS) machine code from labLang programs. This phase is the CakeML
  compiler's assembler: it computes label positions and encodes all
  instructions according to the instruction encoder stored in the
  compiler configuration.

  The assembler is generic in the instance of labLang: an assembler
  instance gives the encodings of instance instructions and of
  conditional branches. The core instructions are encoded through asm.

  Instance instructions may read constants (literals) from code memory,
  e.g. a pc-relative load. The assembler places such literals in
  literal pools: every block whose terminator never falls through is
  followed by a pool with the literals of the blocks since the previous
  pool. An instruction is encoded given the offsets of its literals.

  The assembler validates its own output. Every item (instruction or
  terminator) of the annotated program carries the code (asm
  instructions, or an instance instruction or branch) that its bytes
  encode. An unverified loop chooses a length (a slot) for every item,
  growing slots until every encoding fits; an item is only re-encoded
  when its code changes, so label-independent instructions are encoded
  exactly once. The result is accepted only if the label table agrees
  with the positions of the final program, and every item's code is
  the one that belongs at its position. Correctness rests on that
  check and on the invariant that bytes always encode the stored code
  (padded with nops), not on the loop.
*)
Theory lab_to_target
Ancestors
  labLang ffi
Libs
  preamble

(* Number of bytes per FFI *)
Definition ffi_offset_def:
  ffi_offset = 16:num
End

(* It should never happen that get_ffi_index returns the default 0 ---
   nonetheless, having a default prevents the translator from generating
   painful preconditions.
 *)
Definition get_ffi_index_def:
  get_ffi_index ffis s =
    the 0 (find_index s ffis 0)
End

(* -- assembler instances -- *)

(* The encodings of instance instructions (given the offsets of their
   literals from the instruction) and of conditional branches (given the
   offset of the branch target), when they are valid, and the literals
   that an instance instruction reads. *)
Datatype:
  assembler =
    <| ienc  : 'i -> int list -> word8 list
     ; iok   : 'i -> int list -> bool
     ; ilits : 'i -> word8 list list
     ; cenc  : 'j -> int -> word8 list
     ; cok   : 'j -> int -> bool
     |>
End

(* The target-neutral instance: asm instructions and JumpCmp, no
   literals. The instructions are not checked: the correctness proof
   assumes that they are ok (asm_insts_ok), which follows from how
   the instruction selector and the register allocator produce them. The
   unverified perf mode (see word_to_stack) relies on this, since it uses
   registers that are in avoid_regs. *)
Definition asm_assembler_def:
  asm_assembler (c:asm_config) =
    <| ienc  := (λi offs. c.encode (Inst i))
     ; iok   := (λi offs. T)
     ; ilits := (λi. [])
     ; cenc  := (λ((cmp,r,ri):asm_cond) off. c.encode (JumpCmp cmp r ri off))
     ; cok   := (λ((cmp,r,ri):asm_cond) off. asm_ok (JumpCmp cmp r ri off) c)
     |>
End

(* the code that the bytes of an item encode *)
Datatype:
  icode = Asms (asm list)      (* core items *)
        | IEnc 'i (int list)   (* an instance instruction, with the
                                  offsets of its literals *)
        | CEnc 'j int          (* a conditional branch with its offset *)
End

Definition icode_offs_def:
  icode_offs (IEnc i offs) = offs ∧
  icode_offs _ = []
End

(* -- annotated programs: every item with its code and bytes -- *)

(* The terminator item also carries the literal pool that follows its
   bytes: a list of literals, laid out one after the other. *)
Datatype:
  ablock = ABlock (num option) (('i instr # ('i,'j) icode # word8 list) list)
                  ('j term # ('i,'j) icode # word8 list # word8 list list)
                  ((num |-> unit) option)
End

(* A section has padding before its first block, which keeps the
   position of label 0 even. *)
Datatype:
  asec = ASec num (word8 list) (('i,'j) ablock list) backend_common$metadata
End

Definition instrs_length_def:
  instrs_length [] = 0:num ∧
  instrs_length ((i,a,bs)::xs) = LENGTH bs + instrs_length xs
End

Definition ablock_length_def:
  ablock_length (ABlock lo xs (t,ta,tb,pl) cs) =
    instrs_length xs + LENGTH tb + LENGTH (FLAT pl)
End

Definition blocks_length_def:
  blocks_length [] = 0:num ∧
  blocks_length (b::bs) = ablock_length b + blocks_length bs
End

Definition asec_length_def:
  asec_length (ASec k pad bs md) = LENGTH pad + blocks_length bs
End

Definition prog_length_def:
  prog_length [] = 0:num ∧
  prog_length (s::ss) = asec_length s + prog_length ss
End

(* the bytes of a program, as an app_list *)
Definition instrs_bytes_def:
  instrs_bytes [] = Nil ∧
  instrs_bytes ((i,a,bs)::xs) = Append (List bs) (instrs_bytes xs)
End

Definition blocks_bytes_def:
  blocks_bytes [] = Nil ∧
  blocks_bytes (ABlock lo xs (t,ta,tb,pl) cs :: bs) =
    Append (Append (instrs_bytes xs) (List (tb ++ FLAT pl))) (blocks_bytes bs)
End

Definition prog_bytes_def:
  prog_bytes [] = Nil ∧
  prog_bytes (ASec k pad bs md :: ss) =
    Append (Append (List pad) (blocks_bytes bs)) (prog_bytes ss)
End

(* -- label positions -- *)

Definition lab_pos_def:
  lab_pos (Lab k1 k2) labs =
    case FLOOKUP labs k1 of
    | NONE => 0:num
    | SOME l => case FLOOKUP l k2 of NONE => 0 | SOME p => p
End

Definition lab_defined_def:
  lab_defined (Lab k1 k2) labs ⇔
    case FLOOKUP labs k1 of
    | NONE => F
    | SOME l => FLOOKUP l k2 ≠ NONE
End

(* the labels of the blocks of a section, given its start position *)
Definition blocks_labels_def:
  blocks_labels pos [] acc = (pos, acc) ∧
  blocks_labels pos (b :: bs) acc =
    let acc = (case b of ABlock NONE _ _ _ => acc
                       | ABlock (SOME l) _ _ _ => (l,pos)::acc) in
      blocks_labels (pos + ablock_length b) bs acc
End

Definition compute_labels_def:
  compute_labels pos [] labs = labs ∧
  compute_labels pos (ASec k pad bs md :: rest) labs =
    let (pos1, ls) = blocks_labels (pos + LENGTH pad) bs [] in
      compute_labels pos1 rest (labs |+ (k,alist_to_fmap ls))
End

(* -- literal positions -- *)

(* every literal of the pools, with its position *)
Definition pool_lits_def:
  pool_lits pos [] = [] ∧
  pool_lits pos (l :: ls) = (pos, l) :: pool_lits (pos + LENGTH l) ls
End

Definition blocks_lits_def:
  blocks_lits pos [] = [] ∧
  blocks_lits pos (ABlock lo xs (t,ta,tb,pl) cs :: bs) =
    let pos1 = pos + instrs_length xs + LENGTH tb in
      pool_lits pos1 pl ++ blocks_lits (pos1 + LENGTH (FLAT pl)) bs
End

Definition prog_lits_def:
  prog_lits pos [] = [] ∧
  prog_lits pos (ASec k pad bs md :: rest) =
    blocks_lits (pos + LENGTH pad) bs ++
    prog_lits (pos + LENGTH pad + blocks_length bs) rest
End

(* -- the code of a single item at a position -- *)

(* the register that holds the return address of a call *)
Definition link_reg_of_def:
  link_reg_of (c:asm_config) =
    case c.link_reg of NONE => 0 | SOME n => n
End

(* A call: put the return address (the end of the item's slot) in the
   link register, then jump to the entry point, k bytes before the
   start of the code. *)
Definition call_asm_def:
  call_asm (c:asm_config) pos slot (k:num) =
    let loc = Loc (link_reg_of c) (&slot) in
    let lb = c.encode loc in
      [loc; Jump (-&(pos + LENGTH lb + k))]
End

(* the code of an instruction at pos with a slot of the given length;
   offs are the offsets of the literals of an instance instruction *)
Definition instr_code_def:
  instr_code c ffis labs pos slot offs (Asm i) = IEnc i offs ∧
  instr_code c ffis labs pos slot offs (LocValue r l) =
    Asms [Loc r (&lab_pos l labs - &pos)] ∧
  instr_code c ffis labs pos slot offs (ShareMem m r a) =
    Asms [Inst (Mem m r a)] ∧
  instr_code c ffis labs pos slot offs (CallFFI s) =
    Asms (call_asm c pos slot
            ((5 + get_ffi_index ffis (ExtCall s)) * ffi_offset)) ∧
  instr_code c ffis labs pos slot offs Install =
    Asms (call_asm c pos slot (2 * ffi_offset)) ∧
  instr_code c ffis labs pos slot offs Malloc =
    Asms (call_asm c pos slot (3 * ffi_offset)) ∧
  instr_code c ffis labs pos slot offs Free =
    Asms (call_asm c pos slot (4 * ffi_offset))
End

Definition term_code_def:
  term_code labs pos (Goto l) = Asms [Jump (&lab_pos l labs - &pos)] ∧
  term_code labs pos (CondGoto j l) = CEnc j (&lab_pos l labs - &pos) ∧
  term_code labs pos FallThrough = Asms [] ∧
  term_code labs pos (GotoReg r) = Asms [JumpReg r] ∧
  term_code labs pos Exit = Asms [Jump (-&(pos + ffi_offset))]
End

Definition enc_asms_def:
  enc_asms (c:asm_config) [] = [] ∧
  enc_asms c [a] = c.encode a ∧
  enc_asms c (a::as) = c.encode a ++ enc_asms c as
End

Definition enc_code_def:
  enc_code c A (Asms as) = enc_asms c as ∧
  enc_code c A (IEnc i offs) = A.ienc i offs ∧
  enc_code c A (CEnc j off) = A.cenc j off
End

Definition code_ok_def:
  code_ok c A (Asms as) = EVERY (λa. asm_ok a c) as ∧
  code_ok c A (IEnc i offs) = A.iok i offs ∧
  code_ok c A (CEnc j off) = A.cok j off
End

(* pad bytes with nop instructions up to length len *)
Definition pad_nops_def:
  pad_nops nop len bytes =
    if len ≤ LENGTH bytes then bytes
    else bytes ++ FLAT (REPLICATE ((len - LENGTH bytes) DIV LENGTH nop) nop)
End

(* the new bytes of an item whose code is a1: the old bytes if the
   code is unchanged, otherwise the new encoding padded to the old
   length if it fits *)
Definition upd_bytes_def:
  upd_bytes c A nop a1 a bs =
    if a1 = a then bs else
      let new = enc_code c A a1 in
        if LENGTH new ≤ LENGTH bs then pad_nops nop (LENGTH bs) new else new
End

(* -- one pass of the search for slot lengths --

   Every item keeps its length (its slot) if its encoding fits; otherwise
   it grows. The pass reports whether any position may have changed. *)

(* The offsets of the literals of an instruction at pos: the literals
   of the program are at the positions lps, in the order in which the
   instructions read them. Returns the positions not yet used. *)
Definition lit_offsets_def:
  lit_offsets A pos lps (Asm i) =
    (let n = LENGTH (A.ilits i) in
       (MAP (λq. &q - &pos) (TAKE n lps), DROP n lps)) ∧
  lit_offsets A pos lps _ = ([]:int list, lps:num list)
End

Definition upd_instrs_def:
  upd_instrs c A nop ffis labs lps pos [] = ([], lps, pos, F) ∧
  upd_instrs c A nop ffis labs lps pos ((i,a,bs)::xs) =
    let (offs,lps1) = lit_offsets A pos lps i in
    let a1 = instr_code c ffis labs pos (LENGTH bs) offs i in
    let bs1 = upd_bytes c A nop a1 a bs in
    let (xs1,lps2,pos1,ch1) =
      upd_instrs c A nop ffis labs lps1 (pos + LENGTH bs1) xs in
      ((i,a1,bs1)::xs1, lps2, pos1, ch1 ∨ LENGTH bs1 ≠ LENGTH bs)
End

(* the pools are fixed; they follow the terminators *)
Definition upd_blocks_def:
  upd_blocks c A nop ffis labs lps pos [] = ([], lps, pos, F) ∧
  upd_blocks c A nop ffis labs lps pos (ABlock lo xs (t,ta,tb,pl) cs :: bs) =
    let (xs1,lps1,pos1,ch1) = upd_instrs c A nop ffis labs lps pos xs in
    let ta1 = term_code labs pos1 t in
    let tb1 = upd_bytes c A nop ta1 ta tb in
    let (bs1,lps2,pos2,ch2) =
      upd_blocks c A nop ffis labs lps1 (pos1 + LENGTH tb1 + LENGTH (FLAT pl))
        bs in
      (ABlock lo xs1 (t,ta1,tb1,pl) cs :: bs1, lps2, pos2,
       ch1 ∨ ch2 ∨ LENGTH tb1 ≠ LENGTH tb)
End

(* a section starts at an even position: label 0 must be even *)
Definition sec_pad_def:
  sec_pad nop pos = if EVEN pos then [] else nop
End

Definition upd_secs_def:
  upd_secs c A nop ffis labs lps pos [] = ([], F) ∧
  upd_secs c A nop ffis labs lps pos (ASec k pad bs md :: rest) =
    let pad1 = sec_pad nop pos in
    let (bs1,lps1,pos1,ch1) =
      upd_blocks c A nop ffis labs lps (pos + LENGTH pad1) bs in
    let (rest1,ch2) = upd_secs c A nop ffis labs lps1 pos1 rest in
      (ASec k pad1 bs1 md :: rest1, ch1 ∨ ch2 ∨ LENGTH pad1 ≠ LENGTH pad)
End

(* -- the unverified search for slot lengths -- *)

(* the literals that the instance instructions of a body read, in order *)
Definition instrs_lits_def:
  instrs_lits A [] = [] ∧
  instrs_lits A (Asm i :: xs) = A.ilits i ++ instrs_lits A xs ∧
  instrs_lits A (_ :: xs) = instrs_lits A xs
End

(* the terminators after which control may continue with the next block *)
Definition can_fall_def:
  can_fall (CondGoto j l) = T ∧
  can_fall FallThrough = T ∧
  can_fall _ = F
End

Definition init_instrs_def:
  init_instrs [] = [] ∧
  init_instrs (i :: xs) = (i,Asms [],[]) :: init_instrs xs
End

(* Initially, no item has code or bytes; the first pass encodes every
   item. Every block that never falls through gets a pool with the
   literals ls of the blocks since the previous such block (including
   itself). Literals after the last such block of a section get no
   pool, so the check fails for them. *)
Definition init_blocks_def:
  init_blocks A ls [] = [] ∧
  init_blocks A ls (Block lo xs t cs :: bs) =
    let ls1 = ls ++ instrs_lits A xs in
      if can_fall t then
        ABlock lo (init_instrs xs) (t,Asms [],[],[]) cs :: init_blocks A ls1 bs
      else
        ABlock lo (init_instrs xs) (t,Asms [],[],ls1) cs :: init_blocks A [] bs
End

Definition init_sec_def:
  init_sec A (Section k bs md) = ASec k [] (init_blocks A [] bs) md
End

(* returns the final program and the label table its last pass used *)
Definition remove_labels_loop_def:
  remove_labels_loop clock c A nop ffis pos init_labs aprog =
    let labs = compute_labels pos aprog init_labs in
    let lps = MAP FST (prog_lits pos aprog) in
    let (aprog1,changed) = upd_secs c A nop ffis labs lps pos aprog in
      if ¬changed then SOME (aprog1, labs)
      else if clock = 0:num then NONE
      else remove_labels_loop (clock - 1) c A nop ffis pos init_labs aprog1
End

(* -- the check -- *)

Definition term_lab_def:
  term_lab (Goto l) = [l] ∧
  term_lab (CondGoto _ l) = [l] ∧
  term_lab _ = []
End

Definition instr_lab_def:
  instr_lab (LocValue _ l) = [l] ∧
  instr_lab _ = []
End

(* the literals ls are in the pools at the offsets offs from pos;
   lits maps the position of every literal of the pools to the literal *)
Definition lits_at_def:
  lits_at lits pos [] [] = T ∧
  lits_at lits pos (off::offs) (l::ls) =
    (0 ≤ &pos + off ∧ lookup (Num (&pos + off)) lits = SOME l ∧
     lits_at lits pos offs ls) ∧
  lits_at lits pos _ _ = F
End

Definition code_lits_ok_def:
  code_lits_ok A lits pos (IEnc i offs) = lits_at lits pos offs (A.ilits i) ∧
  code_lits_ok A lits pos _ = T
End

(* every item has the code that belongs at its position, the code is
   valid, the literals of an instance instruction are where its code
   says, and every label mentioned is defined *)
Definition instrs_ok_def:
  instrs_ok c A ffis labs lits pos [] = (pos, T) ∧
  instrs_ok c A ffis labs lits pos ((i,a,bs)::xs) =
    let ok = (instr_code c ffis labs pos (LENGTH bs) (icode_offs a) i = a ∧
              code_ok c A a ∧ code_lits_ok A lits pos a ∧
              EVERY (λl. lab_defined l labs) (instr_lab i)) in
    let (pos1,ok1) = instrs_ok c A ffis labs lits (pos + LENGTH bs) xs in
      (pos1, ok ∧ ok1)
End

(* A pool follows only a terminator that never falls through, so it is
   never executed, and its length keeps the next block aligned. *)
Definition pool_ok_def:
  pool_ok (c:asm_config) t pl ⇔
    (can_fall t ⇒ pl = []) ∧ LENGTH (FLAT pl) MOD 2 ** c.code_alignment = 0
End

Definition blocks_ok_def:
  blocks_ok c A ffis labs lits pos [] = (pos, T) ∧
  blocks_ok c A ffis labs lits pos (ABlock lo xs (t,ta,tb,pl) cs :: bs) =
    let (pos1,ok1) = instrs_ok c A ffis labs lits pos xs in
    let ok2 = (term_code labs pos1 t = ta ∧
               code_ok c A ta ∧
               EVERY (λl. lab_defined l labs) (term_lab t) ∧
               pool_ok c t pl) in
    let (pos2,ok3) =
      blocks_ok c A ffis labs lits (pos1 + LENGTH tb + LENGTH (FLAT pl)) bs in
      (pos2, ok1 ∧ ok2 ∧ ok3)
End

Definition block_labels_def:
  block_labels [] = [] ∧
  block_labels (ABlock NONE _ _ _ :: bs) = block_labels bs ∧
  block_labels (ABlock (SOME l) _ _ _ :: bs) = l :: block_labels bs
End

Definition secs_ok_def:
  secs_ok c A ffis labs lits pos [] = T ∧
  secs_ok c A ffis labs lits pos (ASec k pad bs md :: rest) =
    let (pos1,ok) = blocks_ok c A ffis labs lits (pos + LENGTH pad) bs in
      ok ∧ EVEN (lab_pos (Lab k 0) labs) ∧
      ALL_DISTINCT (block_labels bs) ∧
      secs_ok c A ffis labs lits pos1 rest
End

Definition asec_num_def[simp]:
  asec_num (ASec k _ _ _) = k
End

Definition asec_pad_def[simp]:
  asec_pad (ASec _ pad _ _) = pad
End

(* the first section starts at pos, with label 0 there *)
Definition first_sec_ok_def:
  (first_sec_ok labs pos [] ⇔ T) ∧
  (first_sec_ok labs pos (s :: rest) ⇔
     asec_pad s = [] ∧ lab_defined (Lab (asec_num s) 0) labs ∧
     lab_pos (Lab (asec_num s) 0) labs = pos)
End

Definition check_aprog_def:
  check_aprog c A ffis pos init_labs labs aprog ⇔
    let names = MAP asec_num aprog in
    let lits = fromAList (prog_lits pos aprog) in
      compute_labels pos aprog init_labs = labs ∧
      secs_ok c A ffis labs lits pos aprog ∧
      first_sec_ok labs pos aprog ∧
      ALL_DISTINCT names ∧
      EVERY (λk. FLOOKUP init_labs k = NONE) names
End

Definition remove_labels_def:
  remove_labels init_clock c A pos init_labs ffis prog =
    let nop = c.encode (Inst Skip) in
    case remove_labels_loop init_clock c A nop ffis pos init_labs
           (MAP (init_sec A) prog) of
    | NONE => NONE
    | SOME (aprog,labs) =>
        if check_aprog c A ffis pos init_labs labs aprog then
          SOME (aprog, labs)
        else NONE
End

(* -- information about the code for the machine semantics -- *)

Datatype:
  shmem_info_num
  = <| entry_pc: num
       ; nbytes: word8
       ; addr_reg: num
       ; addr_off: int
       ; reg: num
       ; exit_pc: num
    |>
End

Datatype:
  config = <|
    labels : num |-> num |-> num
    ; sec_pos_len : (mlstring # num # num) list
    ; pos : num
    ; init_clock : num
    ; ffi_names : ffiname list option
    ; shmem_extra: shmem_info_num list
    ; hash_size : num
    |>
End

Definition list_add_if_fresh_def:
  (list_add_if_fresh e [] = [e]) /\
  (list_add_if_fresh e (f::r) =
    if e = f then f::r else f::list_add_if_fresh e r)
End

Definition instrs_ffi_names_def:
  instrs_ffi_names [] acc = acc ∧
  instrs_ffi_names (CallFFI s :: xs) acc =
    instrs_ffi_names xs (list_add_if_fresh (ExtCall s) acc) ∧
  instrs_ffi_names (_ :: xs) acc = instrs_ffi_names xs acc
End

Definition blocks_ffi_names_def:
  blocks_ffi_names [] acc = acc ∧
  blocks_ffi_names (Block _ xs _ _ :: bs) acc =
    blocks_ffi_names bs (instrs_ffi_names xs acc)
End

(* the names of the external calls, in order of first occurrence *)
Definition find_ffi_names_def:
  find_ffi_names [] acc = acc ∧
  find_ffi_names (Section _ bs _ :: rest) acc =
    find_ffi_names rest (blocks_ffi_names bs acc)
End

Definition get_memop_info_def:
  get_memop_info Load = (MappedRead, 0w:word8) /\
  get_memop_info Load32 = (MappedRead,4w) /\
  get_memop_info Load16 = (MappedRead,2w) /\
  get_memop_info Load8 = (MappedRead,1w) /\
  get_memop_info Store = (MappedWrite, 0w) /\
  get_memop_info Store32 = (MappedWrite,4w) /\
  get_memop_info Store16 = (MappedWrite,2w) /\
  get_memop_info Store8 =(MappedWrite,1w)
End

(* the ffi names and positions of the shared memory instructions,
   accumulated in reverse order *)
Definition instrs_shmem_info_def:
  instrs_shmem_info [] pos acc = (pos, acc) ∧
  instrs_shmem_info ((ShareMem m r ad, a, bs) :: xs) pos (names, infos) =
    (let (name,nb) = get_memop_info m in
       instrs_shmem_info xs (pos + LENGTH bs)
         (SharedMem name :: names,
          <| entry_pc := pos
           ; nbytes := nb
           ; addr_reg := (case ad of Addr r off => r)
           ; addr_off := (case ad of Addr r off => off)
           ; reg := r
           ; exit_pc := pos + LENGTH bs |> :: infos)) ∧
  instrs_shmem_info ((_, a, bs) :: xs) pos acc =
    instrs_shmem_info xs (pos + LENGTH bs) acc
End

Definition blocks_shmem_info_def:
  blocks_shmem_info [] pos acc = (pos, acc) ∧
  blocks_shmem_info (ABlock _ xs (_,_,tb,pl) cs :: bs) pos acc =
    let (pos1, acc1) = instrs_shmem_info xs pos acc in
      blocks_shmem_info bs (pos1 + LENGTH tb + LENGTH (FLAT pl)) acc1
End

Definition secs_shmem_info_def:
  secs_shmem_info [] pos acc = acc ∧
  secs_shmem_info (ASec _ pad bs _ :: rest) pos acc =
    let (pos1, acc1) = blocks_shmem_info bs (pos + LENGTH pad) acc in
      secs_shmem_info rest pos1 acc1
End

Definition get_shmem_info_def:
  get_shmem_info aprog pos =
    let (names, infos) = secs_shmem_info aprog pos ([],[]) in
      (REVERSE names, REVERSE infos)
End

Definition get_symbols_def:
  (get_symbols pos [] = []) /\
  (get_symbols pos ((ASec k pad bs (Metadata name _))::secs) =
    let len = LENGTH pad + blocks_length bs in
      (name, pos, len)::get_symbols (pos+len) secs)
End

(* The labels that code assembled later can refer to: the entry point
   (label 0) of each section. The assembler returns only these, so the
   label table kept between compilations (and stored in the compiler
   configuration) has one entry per section; a later reference to any
   other label of earlier code fails the check. *)
Definition entry_labels_def:
  entry_labels (labs : num |-> num |-> num) =
    (λl. case FLOOKUP l 0 of NONE => FEMPTY | SOME p => FEMPTY |+ (0n,p)) o_f labs
End

(* used for translations *)
Theorem entry_labels_eq:
  entry_labels labs =
    alist_to_fmap
      (MAP (λ(k,l). (k, case FLOOKUP l 0 of
                        | NONE => FEMPTY
                        | SOME p => FEMPTY |+ (0,p)))
           (fmap_to_sorted_alist num_cmp labs))
Proof
  rw [entry_labels_def, alist_to_fmap_MAP_values,
      alist_to_fmap_fmap_to_sorted_alist]
QED

(* -- top-level assembler function -- *)

Definition assemble_def:
  assemble A asm_conf c prog =
    let current_ffis = find_ffi_names prog [] in
    let (ffis,ffis_ok) =
        (case c.ffi_names of
         | SOME ffis => (ffis, list_subset current_ffis ffis)
         | _ => (current_ffis,T))
    in
    if ffis_ok then
      case remove_labels c.init_clock asm_conf A c.pos c.labels ffis prog of
      | SOME (aprog,labs) =>
          (* keep the total length even, so that the next section
             installed after this code starts at an even position *)
          let nop = asm_conf.encode (Inst Skip) in
          let bytes = append (if EVEN (prog_length aprog) then prog_bytes aprog
                              else Append (prog_bytes aprog) (List nop)) in
          if ¬EVEN (LENGTH bytes) then NONE else
          let (new_ffis,shmem_infos) = get_shmem_info aprog c.pos in
          SOME (bytes,
                c with <| labels := entry_labels labs;
                          pos := LENGTH bytes + c.pos;
                          sec_pos_len := get_symbols c.pos aprog;
                          ffi_names := SOME (ffis ++ new_ffis);
                          shmem_extra := shmem_infos |>)
      | NONE => NONE
    else NONE
End

(* the assembler for the target-neutral instance *)
Definition compile_lab_def:
  compile_lab asm_conf c (prog:labLang$prog) =
    assemble (asm_assembler asm_conf) asm_conf c prog
End

(* -- error messages, computed only when the assembler fails -- *)

Definition first_bad_sec_def:
  first_bad_sec c A ffis labs lits pos [] = NONE ∧
  first_bad_sec c A ffis labs lits pos (ASec k pad bs (Metadata name _) :: rest) =
    let (pos1,ok) = blocks_ok c A ffis labs lits (pos + LENGTH pad) bs in
      if ok ∧ EVEN (lab_pos (Lab k 0) labs) ∧ ALL_DISTINCT (block_labels bs)
      then first_bad_sec c A ffis labs lits pos1 rest
      else SOME name
End

Definition first_missing_ffi_def:
  first_missing_ffi ffis [] = NONE ∧
  first_missing_ffi ffis (x::xs) =
    if MEM x ffis then first_missing_ffi ffis xs else SOME x
End

Definition ffi_name_str_def:
  ffi_name_str (ExtCall s) = s ∧
  ffi_name_str (SharedMem _) = «shared memory»
End

(* missing: an FFI missing from the configured list;
   loop_res: NONE if remove_labels_loop failed, otherwise whether
   check_aprog passed and the first section that failed it *)
Definition assemble_error_msg_def:
  assemble_error_msg (SOME f) loop_res =
    «the code calls an FFI that is not in the configured list of FFI names: » ^
    ffi_name_str f ∧
  assemble_error_msg NONE NONE =
    «the assembler ran out of clock before the code layout converged» ∧
  assemble_error_msg NONE (SOME (ok,bad)) =
    if ok then «the assembled code has an odd length» else
    case bad of
    | NONE => «the assembled code failed the assembler's checks»
    | SOME name =>
        if name = «» then «the assembler could not encode some code»
        else «the assembler could not encode the code of function » ^ name
End

(* why assemble returned NONE *)
Definition assemble_error_def:
  assemble_error A asm_conf c prog =
    let current_ffis = find_ffi_names prog [] in
    let ffis = (case c.ffi_names of SOME ffis => ffis | NONE => current_ffis) in
    let missing = first_missing_ffi ffis current_ffis in
    if IS_SOME missing then assemble_error_msg missing NONE else
      let nop = asm_conf.encode (Inst Skip) in
      case remove_labels_loop c.init_clock asm_conf A nop ffis c.pos c.labels
             (MAP (init_sec A) prog) of
      | NONE => assemble_error_msg NONE NONE
      | SOME (aprog,labs) =>
          assemble_error_msg NONE
            (SOME (check_aprog asm_conf A ffis c.pos c.labels labs aprog,
                   first_bad_sec asm_conf A ffis labs
                     (fromAList (prog_lits c.pos aprog)) c.pos aprog))
End

Definition compile_def:
  compile asm_conf c (prog:labLang$prog) = compile_lab asm_conf c prog
End
