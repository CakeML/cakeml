(*
  The formal semantics of stackLang
*)
Theory stackSem
Ancestors
  wordSem
  stackLang mallocSem
  wordSem[qualified] (* for word_loc and word_cmp *)
Libs
  preamble


Datatype:
  result = Result ('w word_loc)
         | Exception ('w word_loc)
         | Break num
         | Continue num
         | Halt ('w word_loc)
         | TimeOut
         | FinalFFI final_event
         | Error
End

Definition bit_length_def:
  bit_length w = if w = 0w then (0:num) else bit_length (w >>> 1) + 1
End

Definition filter_bitmap_def:
  (filter_bitmap [] rs = SOME ([],rs)) /\
  (filter_bitmap (F::bs) (r::rs) = filter_bitmap bs rs) /\
  (filter_bitmap (T::bs) (r::rs) =
     case filter_bitmap bs rs of
     | NONE => NONE
     | SOME (ts,rs') => SOME (r::ts,rs')) /\
  (filter_bitmap _ _ = NONE)
End

Definition map_bitmap_def:
  (map_bitmap [] ts rs = SOME ([],ts,rs)) /\
  (map_bitmap (F::bs) ts (r::rs) =
     case map_bitmap bs ts rs of
     | NONE => NONE
     | SOME (xs,ys,zs) => SOME (r::xs,ys,zs)) /\
  (map_bitmap (T::bs) (t::ts) (r::rs) =
     case map_bitmap bs ts rs of
     | NONE => NONE
     | SOME (xs,ys,zs) => SOME (t::xs,ys,zs)) /\
  (map_bitmap _ _ _ = NONE)
End

Theorem filter_bitmap_LENGTH:
   !bs xs x y. (filter_bitmap bs xs = SOME (x,y)) ==> LENGTH y <= LENGTH xs
Proof
  Induct \\ fs [filter_bitmap_def] \\ Cases_on `xs` \\ TRY (Cases_on `h`)
  \\ fs [filter_bitmap_def] \\ Cases \\ fs [filter_bitmap_def]
  \\ REPEAT STRIP_TAC \\ RES_TAC \\ res_tac
  \\ BasicProvers.EVERY_CASE_TAC \\ fs [] \\ SRW_TAC [] []
  \\ res_tac \\ decide_tac
QED

Theorem map_bitmap_LENGTH:
   !t1 t2 t3 x y z. (map_bitmap t1 t2 t3 = SOME (x,y,z)) ==>
                   LENGTH y ≤ LENGTH t2 ∧
                   LENGTH z <= LENGTH t3
Proof
  Induct \\ fs [map_bitmap_def] \\ Cases_on `t2` \\ Cases_on `t3`
  \\ TRY (Cases_on `h`)
  \\ fs [map_bitmap_def] \\ Cases \\ fs [map_bitmap_def]
  \\ REPEAT STRIP_TAC \\ RES_TAC \\ res_tac
  \\ BasicProvers.EVERY_CASE_TAC \\ fs [] \\ SRW_TAC [] []
  \\ res_tac \\ fs[] \\ decide_tac
QED

Definition read_bitmap_def:
  (read_bitmap [] = NONE) /\
  (read_bitmap ((w:'a word)::ws) =
     if word_msb w then (* there is a continuation *)
       case read_bitmap ws of
       | NONE => NONE
       | SOME bs => SOME (GENLIST (\i. w ' i) (dimindex (:'a) - 1) ++ bs)
     else (* this is the last bitmap word *)
       SOME (GENLIST (\i. w ' i) (bit_length w - 1)))
End

Datatype:
  state =
    <| regs    : num |-> 'a word_loc
     ; fp_regs : num |-> word64
     ; store   : store_name |-> 'a word_loc
     ; stack   : ('a word_loc) list
     ; stack_space : num
     ; memory  : 'a word -> 'a word_loc
     ; mdomain : ('a word) set
     ; sh_mdomain : ('a word) set
     ; bitmaps : 'a word list
     ; compile : 'c -> (num # stackLang$prog # metadata) list -> (word8 list # 'c) option
     ; compile_oracle : num -> 'c # (num # stackLang$prog # metadata) list # 'a word list
     ; code_buffer : ('a,8) buffer
     ; data_buffer : ('a,'a) buffer
     ; gc_fun  : 'a gc_fun_type
     ; heap_grow : num option (* as in wordSem *)
     ; use_stack : bool
     ; use_store : bool
     ; use_alloc : bool
     ; clock   : num
     ; code    : (stackLang$prog # metadata) num_map
     ; ffi     : 'ffi ffi_state
     ; ffi_save_regs : num set
     ; malloc_oracle : num -> 'a word # ('a word -> 'a word)
                       (* address to allocate at, contents of new words *)
     ; malloc_state : ('a word # num) set (* allocated address, size *)
     ; malloc_arena : 'a word set (* Malloc only allocates in here *)
     ; be      : bool (* is big-endian *) |>
End

Definition mem_store_def:
  mem_store (addr:'a word) (w:'a word_loc) (s:('a,'c,'ffi) stackSem$state) =
    if addr IN s.mdomain then
      SOME (s with memory := (addr =+ w) s.memory)
    else NONE
End

Definition mem_load_def:
  mem_load (addr:'a word) (s:('a,'c,'ffi) stackSem$state) =
    if addr IN s.mdomain then
      SOME (s.memory addr)
    else NONE
End

Definition dec_clock_def:
  dec_clock (s:('a,'c,'ffi) stackSem$state) = s with clock := s.clock - 1
End

Definition word_exp_def:
  (word_exp s (Const i) = SOME (i2w i)) /\
  (word_exp s (Var v) =
     case FLOOKUP s.regs v of
     | SOME (Word w) => SOME w
     | _ => NONE) /\
  (word_exp s (Lookup name) =
     case FLOOKUP s.store name of
     | SOME (Word w) => SOME w
     | _ => NONE) /\
  (word_exp s (Load addr) =
     case word_exp s addr of
     | SOME w => (case mem_load w s of
                  | SOME (Word w) => SOME w
                  | _ => NONE)
     | _ => NONE) /\
  (word_exp s (Op op wexps) =
     let ws = MAP (word_exp s) wexps in
       if EVERY IS_SOME ws then word_op op (MAP THE ws) else NONE) /\
  (word_exp s (Shift sh wexp wexp1) =
     case (word_exp s wexp, word_exp s wexp1) of
     | (SOME w, SOME w1) => word_sh sh w (w2n w1)
     | _ => NONE)
Termination
  WF_REL_TAC `measure (exp_size o SND)`
End

Definition get_var_def:
  get_var v (s:('a,'c,'ffi) stackSem$state) = FLOOKUP s.regs v
End

Definition get_vars_def:
  (get_vars [] s = SOME []) /\
  (get_vars (v::vs) s =
     case get_var v s of
     | NONE => NONE
     | SOME x => (case get_vars vs s of
                  | NONE => NONE
                  | SOME xs => SOME (x::xs)))
End

Definition get_fp_var_def:
  get_fp_var v (s:('a,'c,'ffi) stackSem$state) = FLOOKUP s.fp_regs v
End

Definition set_var_def:
  set_var v x (s:('a,'c,'ffi) stackSem$state) =
    (s with regs := (s.regs |+ (v,x)))
End

Definition set_fp_var_def:
  set_fp_var v x (s:('a,'c,'ffi) stackSem$state) =
    (s with fp_regs := (s.fp_regs |+ (v,x)))
End

Definition set_store_def:
  set_store v x (s:('a,'c,'ffi) stackSem$state) = (s with store := s.store |+ (v,x))
End

Definition empty_env_def:
  empty_env (s:('a,'c,'ffi) stackSem$state) = s with <| regs := FEMPTY ; stack := [] |>
End

(* keep only the registers in the cutset live *)
Overload cut_regs[local] =
  “λ(live:num_set) (s:('a,'c,'ffi) stackSem$state).
     s with regs := DRESTRICT s.regs (domain live)”

Definition sh_mem_store_def:
  sh_mem_store r (a:'a word) (s:('a,'c,'ffi) stackSem$state):'a result option # ('a,'c,'ffi) stackSem$state =
  (case get_var r s of
     SOME (Word w) =>
       if a IN s.sh_mdomain then
         (case call_FFI s.ffi (SharedMem MappedWrite) [0w:word8]
                        (word_to_bytes w F ++ word_to_bytes a F) of
            FFI_final outcome => (SOME (FinalFFI outcome), s)
          | FFI_return new_ffi new_bytes => (NONE, s with ffi := new_ffi))
       else (SOME Error, s)
   | _ => (SOME Error, s))
End

Definition sh_mem_load_def:
  sh_mem_load r (a:'a word) (s:('a,'c,'ffi) stackSem$state):'a result option # ('a,'c,'ffi) stackSem$state =
  if a IN s.sh_mdomain then
    (case call_FFI s.ffi (SharedMem MappedRead) [0w:word8]
                   (word_to_bytes a F) of
       FFI_final outcome => (SOME (FinalFFI outcome), s)
     | FFI_return new_ffi new_bytes =>
         (NONE,
          s with <|
              regs := s.regs |+ (r,Word (word_of_bytes F 0w new_bytes)) ;
              ffi := new_ffi |>))
  else (SOME Error, s)
End

Definition sh_mem_store_byte_def:
  sh_mem_store_byte r (a:'a word) (s:('a,'c,'ffi) stackSem$state):'a result option # ('a,'c,'ffi) stackSem$state =
  (case get_var r s of
     SOME (Word w) =>
       if byte_align a IN s.sh_mdomain then
         (case call_FFI s.ffi (SharedMem MappedWrite) [1w:word8]
                        ([get_byte 0w w F] ++ word_to_bytes a F) of
            FFI_final outcome => (SOME (FinalFFI outcome), s)
          | FFI_return new_ffi new_bytes => (NONE,s with ffi := new_ffi))
       else (SOME Error, s)
   | _ => (SOME Error, s))
End

Definition sh_mem_store16_def:
  sh_mem_store16 r (a:'a word) (s:('a,'c,'ffi) stackSem$state):'a result option # ('a,'c,'ffi) stackSem$state =
  (case get_var r s of
     SOME (Word w) =>
       if byte_align a IN s.sh_mdomain then
         (case call_FFI s.ffi (SharedMem MappedWrite) [2w:word8]
                        (TAKE 2 (word_to_bytes w F) ++ word_to_bytes a F) of
            FFI_final outcome => (SOME (FinalFFI outcome), s)
          | FFI_return new_ffi new_bytes => (NONE,s with ffi := new_ffi))
       else (SOME Error, s)
   | _ => (SOME Error, s))
End

Definition sh_mem_store32_def:
  sh_mem_store32 r (a:'a word) (s:('a,'c,'ffi) stackSem$state):'a result option # ('a,'c,'ffi) stackSem$state =
  (case get_var r s of
     SOME (Word w) =>
       if byte_align a IN s.sh_mdomain then
         (case call_FFI s.ffi (SharedMem MappedWrite) [4w:word8]
                        (TAKE 4 (word_to_bytes w F) ++ word_to_bytes a F) of
            FFI_final outcome => (SOME (FinalFFI outcome), s)
          | FFI_return new_ffi new_bytes => (NONE,s with ffi := new_ffi))
       else (SOME Error, s)
   | _ => (SOME Error, s))
End

Definition sh_mem_load_byte_def:
  sh_mem_load_byte r (a:'a word) (s:('a,'c,'ffi) stackSem$state):'a result option # ('a,'c,'ffi) stackSem$state =
  if byte_align a IN s.sh_mdomain then
    (case call_FFI s.ffi (SharedMem MappedRead) [1w:word8] (word_to_bytes a F) of
       FFI_final outcome => (SOME (FinalFFI outcome), s)
     | FFI_return new_ffi new_bytes =>
         (NONE,
          s with <|
              regs := s.regs |+ (r, Word (word_of_bytes F 0w new_bytes)) ;
              ffi := new_ffi |>))
  else (SOME Error, s)
End

Definition sh_mem_load16_def:
  sh_mem_load16 r (a:'a word) (s:('a,'c,'ffi) stackSem$state):'a result option # ('a,'c,'ffi) stackSem$state =
  if byte_align a IN s.sh_mdomain then
    (case call_FFI s.ffi (SharedMem MappedRead) [2w:word8] (word_to_bytes a F) of
       FFI_final outcome => (SOME (FinalFFI outcome), s)
     | FFI_return new_ffi new_bytes =>
         (NONE,
          s with <|
              regs := s.regs |+ (r, Word (word_of_bytes F 0w new_bytes)) ;
              ffi := new_ffi |>))
  else (SOME Error, s)
End

Definition sh_mem_load32_def:
  sh_mem_load32 r (a:'a word) (s:('a,'c,'ffi) stackSem$state):'a result option # ('a,'c,'ffi) stackSem$state =
  if byte_align a IN s.sh_mdomain then
    (case call_FFI s.ffi (SharedMem MappedRead) [4w:word8] (word_to_bytes a F) of
       FFI_final outcome => (SOME (FinalFFI outcome), s)
     | FFI_return new_ffi new_bytes =>
         (NONE,
          s with <|
              regs := s.regs |+ (r, Word (word_of_bytes F 0w new_bytes)) ;
              ffi := new_ffi |>))
  else (SOME Error, s)
End

Definition sh_mem_op_def:
  (sh_mem_op Load r ad (s:('a,'c,'ffi) stackSem$state) = sh_mem_load r ad s) ∧
  (sh_mem_op Store r ad s = sh_mem_store r ad s) ∧
  (sh_mem_op Load8 r ad s = sh_mem_load_byte r ad s) ∧
  (sh_mem_op Store8 r ad s = sh_mem_store_byte r ad s) ∧
  (sh_mem_op Load16 r ad s = sh_mem_load16 r ad s) ∧
  (sh_mem_op Store16 r ad s = sh_mem_store16 r ad s) ∧
  (sh_mem_op Load32 r ad s = sh_mem_load32 r ad s) ∧
  (sh_mem_op Store32 r ad s = sh_mem_store32 r ad s)
End

Definition full_read_bitmap_def:
  (full_read_bitmap bitmaps (Word w) =
     if w = 0w then NONE
     else read_bitmap (DROP (w2n (w - 1w)) bitmaps)) /\
  (full_read_bitmap bitmaps _ = NONE)
End

Definition enc_stack_def:
  (enc_stack bitmaps [] = NONE) /\
  (enc_stack bitmaps (w::ws) =
     if w = Word 0w then (if ws = [] then SOME [] else NONE) else
       case full_read_bitmap bitmaps w of
       | NONE => NONE
       | SOME bs =>
          case filter_bitmap bs ws of
          | NONE => NONE
          | SOME (ts,ws') =>
              case enc_stack bitmaps ws' of
              | NONE => NONE
              | SOME rs => SOME (ts ++ rs))
Termination
  WF_REL_TAC `measure (LENGTH o SND)` \\ REPEAT STRIP_TAC
  \\ IMP_RES_TAC filter_bitmap_LENGTH
  \\ fs [] \\ decide_tac
End

Definition dec_stack_def:
  (dec_stack bitmaps _ [] = NONE) ∧
  (dec_stack bitmaps ts (w::ws) =
    if w = Word 0w then (if ts = [] ∧ ws = [] then SOME [Word 0w] else NONE) else
     case full_read_bitmap bitmaps w of
     | NONE => NONE
     | SOME bs =>
        case map_bitmap bs ts ws of
        | NONE => NONE
        | SOME (hd,ts',ws') =>
           case dec_stack bitmaps ts' ws' of
           | NONE => NONE
           | SOME rest => SOME ([w] ++ hd ++ rest))
Termination
  WF_REL_TAC `measure (LENGTH o SND o SND)` \\ rw []
   \\ IMP_RES_TAC map_bitmap_LENGTH
   \\ fs [LENGTH_NIL] \\ rw []
   \\ fs [map_bitmap_def] \\ rw [] \\ decide_tac
End

Definition gc_def:
  gc s =
    if LENGTH s.stack < s.stack_space then NONE else
      let unused = TAKE s.stack_space s.stack in
      let stack = DROP s.stack_space s.stack in
        case enc_stack s.bitmaps (DROP s.stack_space s.stack) of
        | NONE => NONE
        | SOME wl_list =>
          case s.gc_fun (wl_list, s.memory, s.mdomain, s.store) of
          | NONE => NONE
          | SOME (wl,m,st) =>
           (case dec_stack s.bitmaps wl stack of
            | NONE => NONE
            | SOME stack =>
                SOME (s with <| stack := unused ++ stack
                              ; store := st
                              ; regs := FEMPTY
                              ; memory := m |>))
End

Definition has_space_def:
  has_space wl store =
    case (wl, FLOOKUP store NextFree, FLOOKUP store TriggerGC) of
    | (Word w, SOME (Word n), SOME (Word l)) => SOME (w2n w <= w2n (l - n))
    | _ => NONE
End

(* grow the heap if needed, in malloc mode; see wordSem. NONE when the
   heap is malformed, SOME (F,s) when out of memory *)
Definition grow_def:
  grow (s:('a,'c,'ffi) stackSem$state) =
    case s.heap_grow of
    | NONE => SOME (T,s)
    | SOME lim =>
      case grow_heap lim s.malloc_arena
             (s.memory,s.mdomain,s.store,s.malloc_state,s.malloc_oracle) of
      | NONE => NONE
      | SOME (r,m,dm,st,mst,orc) =>
          SOME (IS_SOME r,
                s with <| memory := m; mdomain := dm; store := st;
                          malloc_state := mst; malloc_oracle := orc;
                          fp_regs := if r = SOME F then s.fp_regs else FEMPTY |>)
End

Definition alloc_def:
  alloc (w:'a word) (s:('a,'c,'ffi) stackSem$state) =
    (* perform garbage collection *)
      case gc (set_store AllocSize (Word w) s) of
      | NONE => (SOME Error,s)
      | SOME s =>
      case grow s of
      | NONE => (SOME Error,s)
      | SOME (F,s) => (SOME (Halt (Word (1w:'a word))),empty_env s)
      | SOME (T,s) =>
         (* read how much space should be allocated *)
         (case FLOOKUP s.store AllocSize of
          | NONE => (SOME Error, s)
          | SOME w =>
           (* check how much space there is *)
           (case has_space w s.store of
            | NONE => (SOME Error, s)
            | SOME T => (* success there is that much space *)
                        (NONE,s)
            | SOME F => (* fail, GC didn't free up enough space *)
                        (SOME (Halt (Word (1w:'a word))),empty_env s)))
End

Definition assign_def:
  assign reg exp s =
    case word_exp s exp of
     | NONE => NONE
     | SOME w => SOME (set_var reg (Word w) s)
End

Definition inst_def:
  inst i (s:('a,'c,'ffi) stackSem$state) =
    case i of
    | Skip => SOME s
    | Const reg w => assign reg (Const w) s
    | Arith (Binop bop r1 r2 ri) =>
        if bop = Or /\ ri = Reg r2 then
          case FLOOKUP s.regs r2 of
          | NONE => NONE
          | SOME w => SOME (set_var r1 w s)
        else
          assign r1
            (Op bop [Var r2; case ri of Reg r3 => Var r3
                                      | Imm w => Const w]) s
    | Arith (Shift sh r1 r2 ri) =>
        assign r1
          (Shift sh (Var r2) (case ri of Reg r3 => Var r3
                                       | Imm w => Const w)) s
    | Arith (Div r1 r2 r3) =>
       (let vs = get_vars[r3;r2] s in
       case vs of
       SOME [Word q;Word w2] =>
         if q ≠ 0w then
           SOME (set_var r1 (Word (w2 / q)) s)
         else NONE
      | _ => NONE)
    | Arith (AddCarry r1 r2 r3 r4) =>
        (let vs = get_vars [r2;r3;r4] s in
        case vs of
        SOME [Word l;Word r;Word c] =>
          let res = w2n l + w2n r + if c = (0w:'a word) then 0 else 1 in
            SOME (set_var r4 (Word (if dimword(:'a) ≤ res then (1w:'a word) else 0w))
                 (set_var r1 (Word (n2w res)) s))
        | _ => NONE)
    | Arith (AddOverflow r1 r2 r3 r4) =>
        (let vs = get_vars [r2;r3] s in
        case vs of
        SOME [Word w2;Word w3] =>
          SOME (set_var r4 (Word (if w2i (w2 + w3) ≠ w2i w2 + w2i w3 then 1w else 0w))
                 (set_var r1 (Word (w2 + w3)) s))
        | _ => NONE)
    | Arith (SubOverflow r1 r2 r3 r4) =>
        (let vs = get_vars [r2;r3] s in
        case vs of
        SOME [Word w2;Word w3] =>
          SOME (set_var r4 (Word (if w2i (w2 - w3) ≠ w2i w2 - w2i w3 then 1w else 0w))
                 (set_var r1 (Word (w2 - w3)) s))
        | _ => NONE)
    | Arith (LongMul r1 r2 r3 r4) =>
        (let vs = get_vars [r3;r4] s in
        case vs of
        SOME [Word w3;Word w4] =>
         let r = w2n w3 * w2n w4 in
           SOME (set_var r2 (Word (n2w r)) (set_var r1 (Word (n2w (r DIV dimword(:'a)))) s))
        | _ => NONE)
    | Arith (LongDiv r1 r2 r3 r4 r5) =>
       (let vs = get_vars [r3;r4;r5] s in
       case vs of
       SOME [Word w3;Word w4;Word w5] =>
         let n = w2n w3 * dimword (:'a) + w2n w4 in
         let d = w2n w5 in
         let q = n DIV d in
         if (d ≠ 0 ∧ q < dimword(:'a)) then
           SOME (set_var r1 (Word (n2w q)) (set_var r2 (Word (n2w (n MOD d))) s))
         else NONE
      | _ => NONE)
    | Arith (IMul rd ra rb ro) =>
       (case get_vars [ra;rb] s of
       | SOME [Word a;Word b] =>
           SOME (set_var ro
             (Word (if w2i (a * b) ≠ w2i a * w2i b then 1w else 0w))
             (set_var rd (Word (a * b)) s))
       | _ => NONE)
    | Arith (IDiv rq rr ra rb) =>
       (case get_vars [ra;rb] s of
       | SOME [Word wa;Word wb] =>
           let a = w2i wa in
           let b = w2i wb in
           let q = a quot b in
           let wq = i2w q : 'a word in
             if b ≠ 0 ∧ w2i wq = q then
               SOME (set_var rq (Word wq)
                 (set_var rr (Word (i2w (a rem b))) s))
             else NONE
       | _ => NONE)
    | Mem Load r (Addr a w) =>
       (case word_exp s (Op Add [Var a; Const w]) of
        | NONE => NONE
        | SOME w =>
            case mem_load w s of
            | NONE => NONE
            | SOME w => SOME (set_var r w s))
    | Mem Load8 r (Addr a w) =>
       (case word_exp s (Op Add [Var a; Const w]) of
        | SOME w =>
           (case mem_load_byte_aux s.memory s.mdomain s.be w of
            | NONE => NONE
            | SOME w => SOME (set_var r (Word (w2w w)) s))
        | _ => NONE)
    | Mem Load16 _ _ => NONE
    | Mem Load32 r (Addr a w) =>
       (case word_exp s (Op Add [Var a; Const w]) of
        | SOME w =>
           (case mem_load_32 s.memory s.mdomain s.be w of
            | NONE => NONE
            | SOME w => SOME (set_var r (Word (w2w w)) s))
        | _ => NONE)
    | Mem Store r (Addr a w) =>
       (case (word_exp s (Op Add [Var a; Const w]), get_var r s) of
        | (SOME a, SOME w) =>
            (case mem_store a w s of
             | SOME s1 => SOME s1
             | NONE => NONE)
        | _ => NONE)
    | Mem Store8 r (Addr a w) =>
       (case (word_exp s (Op Add [Var a; Const w]), get_var r s) of
        | (SOME a, SOME (Word w)) =>
            (case mem_store_byte_aux s.memory s.mdomain s.be a (w2w w) of
             | SOME new_m => SOME (s with memory := new_m)
             | NONE => NONE)
        | _ => NONE)
    | Mem Store16 _ _ => NONE
    | Mem Store32 r (Addr a w) =>
       (case (word_exp s (Op Add [Var a; Const w]), get_var r s) of
        | (SOME a, SOME (Word w)) =>
            (case mem_store_32 s.memory s.mdomain s.be a (w2w w) of
             | SOME new_m => SOME (s with memory := new_m)
             | NONE => NONE)
        | _ => NONE)
    | FP (FPLess r d1 d2) =>
      (case (get_fp_var d1 s,get_fp_var d2 s) of
      | (SOME f1 ,SOME f2) =>
        SOME (set_var r
          (Word (if fp64_lessThan f1 f2
                 then 1w
                 else 0w)) s)
      | _ => NONE)
    | FP (FPLessEqual r d1 d2) =>
      (case (get_fp_var d1 s,get_fp_var d2 s) of
      | (SOME f1, SOME f2) =>
        SOME (set_var r
          (Word (if fp64_lessEqual f1 f2
                 then 1w
                 else 0w)) s)
      | _ => NONE)
    | FP (FPEqual r d1 d2) =>
      (case (get_fp_var d1 s,get_fp_var d2 s) of
      | (SOME f1, SOME f2) =>
        SOME (set_var r
          (Word (if fp64_equal f1 f2
                 then 1w
                 else 0w)) s)
      | _ => NONE)
    | FP (FPMov d1 d2) =>
      (case get_fp_var d2 s of
      | SOME f =>
        SOME (set_fp_var d1 f s)
      | _ => NONE)
    | FP (FPAbs d1 d2) =>
      (case get_fp_var d2 s of
      | SOME f =>
        SOME (set_fp_var d1 (fp64_abs f) s)
      | _ => NONE)
    | FP (FPNeg d1 d2) =>
      (case get_fp_var d2 s of
      | SOME f =>
        SOME (set_fp_var d1 (fp64_negate f) s)
      | _ => NONE)
    | FP (FPSqrt d1 d2) =>
      (case get_fp_var d2 s of
      | SOME f =>
        SOME (set_fp_var d1 (fpSem$fix_NaN (fp64_sqrt roundTiesToEven f)) s)
      | _ => NONE)
    | FP (FPAdd d1 d2 d3) =>
      (case (get_fp_var d2 s,get_fp_var d3 s) of
      | (SOME f1,SOME f2) =>
        SOME (set_fp_var d1 (fpSem$fix_NaN (fp64_add roundTiesToEven f1 f2)) s)
      | _ => NONE)
    | FP (FPSub d1 d2 d3) =>
      (case (get_fp_var d2 s,get_fp_var d3 s) of
      | (SOME f1,SOME f2) =>
        SOME (set_fp_var d1 (fpSem$fix_NaN (fp64_sub roundTiesToEven f1 f2)) s)
      | _ => NONE)
    | FP (FPMul d1 d2 d3) =>
      (case (get_fp_var d2 s,get_fp_var d3 s) of
      | (SOME f1,SOME f2) =>
        SOME (set_fp_var d1 (fpSem$fix_NaN (fp64_mul roundTiesToEven f1 f2)) s)
      | _ => NONE)
    | FP (FPDiv d1 d2 d3) =>
      (case (get_fp_var d2 s,get_fp_var d3 s) of
      | (SOME f1,SOME f2) =>
        SOME (set_fp_var d1 (fpSem$fix_NaN (fp64_div roundTiesToEven f1 f2)) s)
      | _ => NONE)
    | FP (FPFma d1 d2 d3) =>
      (case (get_fp_var d1 s, get_fp_var d2 s, get_fp_var d3 s) of
      | (SOME f1, SOME f2, SOME f3) =>
        SOME (set_fp_var d1 (fpSem$fpfma f1 f2 f3) s)
      | _ => NONE)
    | FP (FPMovToReg r1 r2 d) =>
      (case get_fp_var d s of
      | SOME v =>
        if dimindex(:'a) = 64 then
          SOME (set_var r1 (Word (w2w v)) s)
        else
          SOME (set_var r2 (Word ((63 >< 32) v)) (set_var r1 (Word ((31 >< 0) v)) s))
      | _ => NONE)
    | FP (FPMovFromReg d r1 r2) =>
      (if dimindex(:'a) = 64 then
        case get_var r1 s of
          SOME (Word w1) => SOME (set_fp_var d (w2w w1) s)
        | _ => NONE
      else
        case (get_var r1 s,get_var r2 s) of
          (SOME (Word w1),SOME (Word w2)) => SOME (set_fp_var d (w2 @@ w1) s)
        | _ => NONE)
    | FP (FPToInt d1 d2) =>
      (case get_fp_var d2 s of
        NONE => NONE
      | SOME f =>
      case fp64_to_int roundTiesToEven f of
        NONE => NONE
      | SOME i =>
        let w = i2w i : word32 in
        if w2i w = i then
          (if dimindex(:'a) = 64 then
             SOME (set_fp_var d1 (w2w w) s)
           else
           case get_fp_var (d1 DIV 2) s of
             NONE => NONE
           | SOME f =>
             let (h, l) = if ODD d1 then (63, 32) else (31, 0) in
                  SOME (set_fp_var (d1 DIV 2) (bit_field_insert h l w f) s))
        else
          NONE)
    | FP (FPFromInt d1 d2) =>
      if dimindex(:'a) = 64 then
        case get_fp_var d2 s of
        | SOME f =>
          let i =  w2i ((31 >< 0) f : word32) in
            SOME (set_fp_var d1 (int_to_fp64 roundTiesToEven i) s)
        | NONE => NONE
      else
        case get_fp_var (d2 DIV 2) s of
        | SOME v =>
          let i =  w2i (if ODD d2 then (63 >< 32) v else (31 >< 0) v : 'a word) in
            SOME (set_fp_var d1 (int_to_fp64 roundTiesToEven i) s)
        | NONE => NONE
    | _ => NONE
End

Definition get_var_imm_def:
  (get_var_imm ((Reg n):reg_imm) s = get_var n s) /\
  (get_var_imm (Imm w) s = SOME(Word (i2w w)))
End

Definition find_code_def:
  (find_code (INL p) regs code = OPTION_MAP FST (sptree$lookup p code)) /\
  (find_code (INR r) regs code =
     case FLOOKUP regs r of
       SOME (Loc loc 0) => OPTION_MAP FST (lookup loc code)
     | other => NONE)
End

Definition fix_clock_def:
  fix_clock s (res,s1) = (res,s1 with clock := MIN s.clock s1.clock)
End

Theorem fix_clock_IMP[local]:
  fix_clock s x = (res,s1) ==> s1.clock <= s.clock
Proof
  Cases_on `x` \\ fs [fix_clock_def] \\ rw [] \\ fs []
QED

Definition STOP_def:
  STOP x = x
End

Definition get_labels_def:
  (get_labels (Seq p1 p2) = get_labels p1 UNION get_labels p2) /\
  (get_labels (If _ _ _ p1 p2) = get_labels p1 UNION get_labels p2) /\
  (get_labels (Loop p) = get_labels p) /\
  (get_labels (Call ret _ handler _) =
     (case ret of
      | NONE => {}
      | SOME (r,_,l1,l2) => (l1,l2) INSERT get_labels r UNION
          (case handler of
           | NONE => {}
           | SOME (r,l1,l2) => (l1,l2) INSERT get_labels r))) /\
  (get_labels (Halt _) = {}) /\
  (get_labels _ = {})
End

Definition loc_check_def:
  loc_check code (l1,l2) <=>
    (l2 = 0 /\ l1 ∈ domain code) \/
    ?n e. OPTION_MAP FST (lookup n code) = SOME e /\ (l1,l2) IN get_labels e
End

Definition copy_words_for_pattern_def:
  copy_words_for_pattern (pattern :'a word) (i:num) (a :'a word) (off :'a word) bs dm m =
    if pattern = 0w then NONE else
    if pattern = 1w then SOME (i,a,m) else
      if a IN dm ∧ i < LENGTH bs then
        let b = pattern ' 0 in
        let w = EL i bs in
        let m = (a =+ Word (if b then w + off else w)) m in
          copy_words_for_pattern
            (pattern >>> 1) (i + 1) (a + bytes_in_word) off bs dm m
      else NONE
End

Theorem copy_words_for_pattern_LESS_EQ:
  ∀p i a f bs dm m j a1.
    copy_words_for_pattern p i a f bs dm m = SOME (j,a1) ⇒ i ≤ j
Proof
  ho_match_mp_tac copy_words_for_pattern_ind \\ rw []
  \\ pop_assum mp_tac
  \\ once_rewrite_tac [copy_words_for_pattern_def]
  \\ fs [] \\ rw [] \\ gvs []
QED

Definition copy_words_def:
  copy_words i a off bs dm m =
    if LENGTH bs ≤ i then NONE else
      let pattern = EL i bs in
        case copy_words_for_pattern pattern (i + 1) a off bs dm m of
        | NONE => NONE
        | SOME (i1,a1,m1) =>
            if word_msb pattern then copy_words i1 a1 off bs dm m1 else
              SOME (a1,m1)
Termination
  WF_REL_TAC ‘measure (λ(i,a,f,bs,dm,m). LENGTH bs - i)’
  \\ rw [] \\ imp_res_tac copy_words_for_pattern_LESS_EQ \\ fs []
End

Definition unset_var_def:
  unset_var v (s:('a,'c,'ffi) stackSem$state) = s with regs := s.regs \\ v
End

Definition store_const_sem_def:
  store_const_sem t1 t2 (s:('a,'c,'ffi) stackSem$state) =
    if ~ ALL_DISTINCT [0;1;2;3;t1;t2] then (SOME Error, s) else
      case (get_var 1 s, get_var 2 s, get_var 3 s) of
      | (SOME (Word i), SOME (Word a), SOME (Word off)) =>
          (case copy_words (w2n i) a off s.bitmaps s.mdomain s.memory of
           | NONE => (SOME Error, s)
           | SOME (a,m) => (NONE,
              (if s.use_alloc then unset_var 0 else I)
                (set_var t1 (Word 1w) (set_var t2 (Word 1w)
                  (set_var 1 (Word 1w) (set_var 2 (Word a) (s with memory := m)))))))
      | _ => (SOME Error, s)
End

Definition check_store_consts_opt_def:
  check_store_consts_opt t1 t2 NONE _ = T ∧
  check_store_consts_opt t1 t2 (SOME n) c =
    (OPTION_MAP FST (lookup n c) =
       SOME (Seq (StoreConsts t1 t2 NONE) (Return 0 (store_consts_live t2))))
End

Definition dest_Seq_def:
  dest_Seq (Seq p1 p2) = SOME (p1,p2:stackLang$prog) /\
  dest_Seq _ = NONE
End

Definition bad_fun_return_def[simp]:
  bad_fun_return NONE = T ∧
  bad_fun_return (SOME (Break _)) = T ∧
  bad_fun_return (SOME (Continue _)) = T ∧
  bad_fun_return _ = F
End

Definition cont_loop_def[simp]:
  cont_loop NONE = T ∧
  cont_loop (SOME (Continue n)) = (n = 0) ∧
  cont_loop _ = F
End

Definition exit_loop_def[simp]:
  exit_loop (SOME (Break n)) = (if n = 0 then NONE else SOME (Break (n - 1))) ∧
  exit_loop (SOME (Continue n)) = SOME (Continue (n - 1)) ∧
  exit_loop res = res
End

Definition evaluate_def:
  (evaluate (Skip:stackLang$prog,s) = (NONE,s:('a,'c,'ffi) stackSem$state)) /\
  (evaluate (Halt v,s) =
     case get_var v s of
     | SOME w => (SOME (Halt w), empty_env s)
     | NONE => (SOME Error, s)) /\
  (evaluate (Alloc n,s) =
     if ~s.use_alloc then (SOME Error,s) else
     case get_var n s of
     | SOME (Word w) => alloc w s
     | _ => (SOME Error,s)) /\
  (evaluate (StoreConsts t1 t2 stub_opt,s) =
     if ~s.use_store then (SOME Error,s) else
     if ~s.use_alloc ∧ IS_SOME stub_opt then (SOME Error,s) else
     if ~check_store_consts_opt t1 t2 stub_opt s.code then (SOME Error,s) else
       case store_const_sem t1 t2 s of
       | (NONE,s1) =>
           (NONE, if IS_SOME stub_opt then cut_regs (store_consts_live t2) s1
                  else s1)
       | res => res) /\
  (evaluate (Inst i,s) =
     case inst i s of
     | SOME s1 => (NONE, s1)
     | NONE => (SOME Error, s)) /\
  (evaluate (Get v name,s) =
     if ¬s.use_store then (SOME Error,s) else
     case FLOOKUP s.store name of
     | SOME x => (NONE, set_var v x s)
     | NONE => (SOME Error, s)) /\
  (evaluate (Set name v,s) =
     if ¬s.use_store then (SOME Error,s) else
     case get_var v s of
     | SOME w => (NONE, set_store name w s)
     | NONE => (SOME Error, s)) /\
  (evaluate (OpCurrHeap binop v src,s) =
     if ¬s.use_store then (SOME Error,s) else
     case word_exp s (Op binop [Var src; Lookup CurrHeap]) of
     | SOME w => (NONE, set_var v (Word w) s)
     | _ => (SOME Error, s)) /\
  (evaluate (Tick,s) =
     if s.clock = 0 then (SOME TimeOut,empty_env s)
                    else (NONE,dec_clock s)) /\
  (evaluate (Seq c1 c2,s) =
     let (res,s1) = fix_clock s (evaluate (c1,s)) in
       if res = NONE then evaluate (c2,s1) else (res,s1)) /\
  (evaluate (Return n live,s) =
     case get_var n s of
     | SOME (Loc l1 l2) => (SOME (Result (Loc l1 l2)),cut_regs live s)
     | _ => (SOME Error,s)) /\
  (evaluate (Raise n live,s) =
     case get_var n s of
     | SOME (Loc l1 l2) => (SOME (Exception (Loc l1 l2)),cut_regs live s)
     | _ => (SOME Error,s)) /\
  (evaluate (Break n,s) = (SOME (Break n),s)) /\
  (evaluate (Continue n,s) = (SOME (Continue n),s)) /\
  (evaluate (If cmp r1 ri c1 c2,s) =
    (case (get_var r1 s,get_var_imm ri s)of
    | SOME x,SOME y =>
     (case wordSem$word_cmp cmp x y of
      | SOME T => evaluate (c1,s)
      | SOME F => evaluate (c2,s)
      | NONE => (SOME Error,s))
    | _ => (SOME Error,s))) /\
  (evaluate (Loop c1,s) =
    (let (res,s1) = fix_clock s (evaluate (c1,s)) in
       if cont_loop res then
         (if s1.clock = 0 then (SOME TimeOut, empty_env s1) else
            evaluate (STOP (Loop c1), dec_clock s1))
       else (exit_loop res,s1))) /\
  (evaluate (JumpLower r1 r2 dest live,s) =
    case (get_var r1 s, get_var r2 s) of
    | SOME (Word x),SOME (Word y) =>
      if word_cmp Lower x y then
       (case find_code (INL dest) s.regs s.code of
        | NONE => (SOME Error,s)
        | SOME prog =>
           if s.clock = 0 then (SOME TimeOut,empty_env s) else
             (case evaluate (prog,dec_clock (cut_regs live s)) of
              | (res,s) => if bad_fun_return res then (SOME Error,s) else (res,s)))
      else (NONE,s)
    | _ => (SOME Error,s)) /\
  (evaluate (RawCall dest live,s) =
    case sptree$lookup dest s.code of
    | NONE => (SOME Error,s)
    | SOME (prog,md) =>
       (case dest_Seq prog of
        | SOME (_,body) =>
           if s.clock = 0 then (SOME TimeOut,empty_env s) else
             (case evaluate (body,dec_clock (cut_regs live s)) of
              | (res,s) => if bad_fun_return res then (SOME Error,s) else (res,s))
        | _ => (SOME Error,s))
    | _ => (SOME Error,s)) /\
  (evaluate (Call ret dest handler live,s) =
     case ret of
     (* tail call *)
     | NONE =>
       (case find_code dest s.regs s.code of
        | NONE => (SOME Error,s)
        | SOME prog =>
           if handler <> NONE then (SOME Error,s) else
           if s.clock = 0 then (SOME TimeOut,empty_env s) else
             (case fix_clock (dec_clock (cut_regs live s))
                     (evaluate (prog,dec_clock (cut_regs live s))) of
              | (res,s) => if bad_fun_return res then (SOME Error,s) else (res,s)))
     (* returning call, returns into var n *)
     | SOME (ret_handler,link_reg,l1,l2) =>
       (case find_code dest (s.regs \\ link_reg) s.code of
        | NONE => (SOME Error,s)
        | SOME prog =>
           if s.clock = 0 then (SOME TimeOut,empty_env s) else
             (case fix_clock (dec_clock (set_var link_reg (Loc l1 l2) (cut_regs live s)))
             (evaluate (prog, dec_clock (set_var link_reg (Loc l1 l2) (cut_regs live s)))) of
              | (SOME (Result x),s2) =>
                  if x <> Loc l1 l2 then (SOME Error,s2)
                  else evaluate(ret_handler,s2)
              | (SOME (Exception x),s2) =>
                  (case handler of (* if handler is present, then handle exc *)
                   | NONE => (SOME (Exception x),s2)
                   | SOME (h,l1,l2) =>
                      if x <> Loc l1 l2 then (SOME Error,s2) else
                        evaluate (h,s2))
              | (NONE,s) => (SOME Error,s)
              | (SOME (Break _),s) => (SOME Error,s)
              | (SOME (Continue _),s) => (SOME Error,s)
              | (res,s) => (res,s)))) /\
  (evaluate (Install ptr len cptr dptr dptr_end ret,s) =
   (case code_buffer_install (get_var ptr s)
                             (get_var len s)
                             (get_var cptr s)
                             (mem_load_byte_aux s.memory s.mdomain s.be)
                             s.code_buffer of
    | SOME (bytes,cb) =>
   (case (get_var dptr s, get_var dptr_end s) of
    | SOME (Word dptrw), SOME (Word dptr_endw) =>
       let (cfg,progs,bm) = s.compile_oracle 0 in
       (case (if s.use_stack then buffer_flush s.data_buffer dptrw dptr_endw
              else SOME (bm, s.data_buffer)) of
         SOME (data, db) =>
        let new_oracle = shift_seq 1 s.compile_oracle in
        (case s.compile cfg progs, progs of
          | SOME (bytes',cfg'), (k,_)::_ =>
            if bytes = bytes' ∧ data = bm ∧ FST(new_oracle 0) = cfg' then
            let s' =
                s with <|
                  bitmaps := s.bitmaps ++ bm
                ; code_buffer := cb
                ; data_buffer := db
                ; code := union s.code (fromAList progs)
                (* This order is convenient because it means all of s.code's entries are preserved *)
                (* TODO: this might need to be a new field, cc_save_regs *)
                ; regs := (DRESTRICT s.regs s.ffi_save_regs) |+ (ptr,Loc k 0)
                ; fp_regs := FEMPTY
                ; compile_oracle := new_oracle
                |> in
              (NONE,s')
            else (SOME Error,s)
          | _ => (SOME Error,s))
        | _ => (SOME Error,s))
      | _ => (SOME Error,s))
      | _ => (SOME Error,s))) /\
  (evaluate (ShMemOp op r (Addr a w),s) =
    (case word_exp s (Op Add [Var a; Const w]) of
     | SOME a =>
         if s.clock = 0 then (SOME TimeOut,empty_env s) else
           sh_mem_op op r a (dec_clock s)
     | _ => (SOME Error,s))) /\
  (evaluate (DataBufferWrite r1 r2,s) =
    if ~s.use_stack then (SOME Error,s) else
    (case (get_var r1 s,get_var r2 s) of
        | (SOME (Word w1), SOME (Word w2)) =>
          (case buffer_write s.data_buffer w1 w2 of
          | SOME new_db =>
            (NONE,s with data_buffer:=new_db)
          | _ => (SOME Error,s))
        | _ => (SOME Error,s))) /\
  (evaluate (FFI ffi_index ptr len ptr2 len2 ret,s) =
   (case (get_var len s, get_var ptr s,get_var len2 s, get_var ptr2 s) of
    | SOME (Word w),SOME (Word w2),SOME (Word w3),SOME (Word w4) =>
         (case (read_bytearray w2 (w2n w) (mem_load_byte_aux s.memory s.mdomain s.be),
                read_bytearray w4 (w2n w3) (mem_load_byte_aux s.memory s.mdomain s.be)) of
          | SOME bytes,SOME bytes2 =>
             (case call_FFI s.ffi (ExtCall ffi_index) bytes bytes2 of
              | FFI_final outcome => (SOME (FinalFFI outcome),s)
              | FFI_return new_ffi new_bytes =>
                  let new_m = write_bytearray w4 new_bytes s.memory s.mdomain s.be in
                    (NONE, s with <| memory := new_m ;
                                     regs := DRESTRICT s.regs s.ffi_save_regs;
                                     fp_regs := FEMPTY;
                                     ffi := new_ffi |>))
          | _ => (SOME Error,s))
     | res => (SOME Error,s))) /\
  (evaluate (Malloc ptr ret,s) =
   (case get_var ptr s of
    | SOME (Word sz) =>
        let (a,c) = s.malloc_oracle 0 in
        let span = malloc_span a (w2n sz) in
        let s1 = s with <| malloc_oracle := shift_seq 1 s.malloc_oracle ;
                           fp_regs := FEMPTY |> in
          if malloc_ok s.malloc_arena s.mdomain a (w2n sz) then
            (NONE, s1 with <|
                     mdomain := s.mdomain ∪ span ;
                     memory := (λx. if x ∈ span then Word (c x) else s.memory x) ;
                     malloc_state := (a,w2n sz) INSERT s.malloc_state ;
                     regs := DRESTRICT s.regs s.ffi_save_regs |+ (ptr,Word a) |>)
          else
            (NONE, s1 with
                     regs := DRESTRICT s.regs s.ffi_save_regs |+ (ptr,Word 0w))
    | _ => (SOME Error,s))) /\
  (evaluate (Free ptr ret,s) =
   (case get_var ptr s of
    | SOME (Word a) =>
        (case some n. (a,n) ∈ s.malloc_state of
         | SOME n =>
             (NONE, s with <|
                      mdomain := s.mdomain DIFF malloc_span a n ;
                      malloc_state := s.malloc_state DELETE (a,n) ;
                      regs := DRESTRICT s.regs s.ffi_save_regs ;
                      fp_regs := FEMPTY |>)
         | NONE => (SOME Error,s))
    | _ => (SOME Error,s))) /\
  (evaluate (LocValue r l1 l2,s) =
     if loc_check s.code (l1,l2) then
       (NONE,set_var r (Loc l1 l2) s)
     else (SOME Error,s)) /\
  (evaluate (StackAlloc n,s) =
     if ~s.use_stack then (SOME Error,s) else
     if s.stack_space < n then (SOME (Halt (Word 2w)),empty_env s) else
       (NONE, s with stack_space := s.stack_space - n)) /\
  (evaluate (StackFree n,s) =
     if ~s.use_stack then (SOME Error,s) else
     if LENGTH s.stack < s.stack_space + n then (SOME Error,empty_env s) else
       (NONE, s with stack_space := s.stack_space + n)) /\
  (evaluate (StackLoad r n,s) =
     if ~s.use_stack then (SOME Error,s) else
     if s.stack_space + n < LENGTH s.stack
       then (NONE, set_var r (EL (s.stack_space + n) s.stack) s)
     else (SOME Error,empty_env s)) /\
  (evaluate (StackLoadAny r rn,s) =
     if ~s.use_stack then (SOME Error,s) else
       case get_var rn s of
       | SOME (Word (w:'a word)) =>
         let i = s.stack_space + w2n (w >>> word_shift (dimindex (:'a))) in
           if i < LENGTH s.stack /\
              ((w >>> word_shift (dimindex (:'a))) << word_shift (dimindex (:'a)) = w)
           then (NONE, set_var r (EL i s.stack) s)
           else (SOME Error,empty_env s)
       | _ => (SOME Error,empty_env s)) /\
  (evaluate (StackStore r n,s) =
     if ~s.use_stack then (SOME Error,s) else
     if LENGTH s.stack ≤ s.stack_space + n then (SOME Error,empty_env s) else
       case get_var r s of
       | NONE => (SOME Error,empty_env s)
       | SOME v => (NONE, s with stack := LUPDATE v (s.stack_space + n) s.stack)) /\
  (evaluate (StackStoreAny r rn,s) =
     if ~s.use_stack then (SOME Error,s) else
       case (get_var r s, get_var rn s) of
       | (SOME v, SOME (Word (w:'a word))) =>
         let i = s.stack_space + w2n (w >>> word_shift (dimindex (:'a))) in
           if i < LENGTH s.stack /\
              ((w >>> word_shift (dimindex (:'a))) << word_shift (dimindex (:'a)) = w)
           then (NONE, s with stack := LUPDATE v i s.stack)
           else (SOME Error,empty_env s)
       | _ => (SOME Error,empty_env s)) /\
  (evaluate (StackGetSize r,s) =
     if ~s.use_stack then (SOME Error,s) else
     (NONE, set_var r (Word (n2w s.stack_space)) s)) /\
  (evaluate (StackSetSize r,s) =
     if ~s.use_stack then (SOME Error,s) else
     case get_var r s of
     | SOME (Word (w:'a word)) =>
         if LENGTH s.stack ≤ w2n w then (SOME Error,empty_env s)
         else (NONE, set_var r (Word (w << word_shift (dimindex (:'a))))
                       (s with stack_space := w2n w))
     | _ => (SOME Error,s)) /\
  (evaluate (BitmapLoad r v,s) =
     if ~s.use_stack \/ r = v then (SOME Error,s) else
     case get_var v s of
     | SOME (Word w) =>
         if LENGTH s.bitmaps <= w2n w then (SOME Error,s)
         else (NONE, set_var r (Word (EL (w2n w) s.bitmaps)) s)
     | _ => (SOME Error,s))
Termination
  WF_REL_TAC `(inv_image (measure I LEX measure prog_size)
                             (\(xs,(s:('a,'c,'ffi) stackSem$state)). (s.clock,xs)))`
   \\ rpt strip_tac
   \\ fs[empty_env_def,dec_clock_def,set_var_def,STOP_def]
   \\ imp_res_tac fix_clock_IMP \\ fs []
   \\ imp_res_tac (GSYM fix_clock_IMP) \\ fs [] \\ decide_tac
End

(* We prove that the clock never increases. *)

Theorem gc_clock:
   !s1 s2. (gc s1 = SOME s2) ==> s2.clock <= s1.clock
Proof
  fs [gc_def,LET_DEF] \\ SRW_TAC [] []
  \\ every_case_tac >> fs[]
  \\ SRW_TAC [] [] \\ fs []
QED

Theorem grow_IMP:
  grow s = SOME (b,t) ⇒
  ∃m dm st mst orc fp.
    t = s with <| memory := m; mdomain := dm; store := st;
                  malloc_state := mst; malloc_oracle := orc; fp_regs := fp |>
Proof
  rw[grow_def,AllCaseEqs()] \\ gvs[]
  \\ simp[theorem "state_component_equality"]
QED

Theorem alloc_clock:
   !xs s1 vs s2. (alloc x s1 = (vs,s2)) ==> s2.clock <= s1.clock
Proof
  SIMP_TAC std_ss [alloc_def] \\ REPEAT STRIP_TAC
  \\ every_case_tac \\ SRW_TAC [] [] \\ fs []
  \\ Q.ABBREV_TAC `s3 = set_store AllocSize (Word x) s1`
  \\ `s3.clock=s1.clock` by (Q.UNABBREV_TAC`s3`>>fs[set_store_def])
  \\ IMP_RES_TAC gc_clock \\ IMP_RES_TAC grow_IMP
  \\ gvs [empty_env_def]
QED

Theorem store_const_sem_clock:
  ∀s1 v s2. (store_const_sem t1 t2 s1 = (v,s2)) ==> s2.clock <= s1.clock
Proof
  rw [store_const_sem_def,AllCaseEqs(),unset_var_def] \\ fs [set_var_def]
QED

Theorem inst_clock[local]:
  inst i s = SOME s2 ==> s2.clock <= s.clock
Proof
  Cases_on `i` \\ fs [inst_def,assign_def] \\ every_case_tac
  \\ SRW_TAC [] [set_var_def] \\ fs []
  \\ fs [mem_store_def] \\ SRW_TAC [] []\\
  EVAL_TAC \\ fs[]
QED

Theorem sh_mem_op_clock[local]:
  sh_mem_op op r a s = (res, s') ⇒ s'. clock ≤ s.clock
Proof
  strip_tac>>Cases_on ‘op’>>
  fs[sh_mem_op_def,sh_mem_store_def,sh_mem_load_def,sh_mem_store32_def,
     sh_mem_load32_def,sh_mem_load16_def,sh_mem_store16_def,
     sh_mem_store_byte_def,sh_mem_load_byte_def,ffiTheory.call_FFI_def]>>
  every_case_tac>>gvs[]
QED

Theorem evaluate_clock:
   !xs s1 vs s2. (evaluate (xs,s1) = (vs,s2)) ==> s2.clock <= s1.clock
Proof
  recInduct evaluate_ind \\ REPEAT STRIP_TAC
  \\ POP_ASSUM MP_TAC \\ ONCE_REWRITE_TAC [evaluate_def]
  \\ FULL_SIMP_TAC std_ss [STOP_def]
  \\ TRY BasicProvers.TOP_CASE_TAC \\ fs []
  \\ rpt (every_case_tac \\ fs []
    \\ REPEAT STRIP_TAC \\ SRW_TAC [] [empty_env_def]
    \\ IMP_RES_TAC inst_clock
    \\ IMP_RES_TAC alloc_clock
    \\ IMP_RES_TAC store_const_sem_clock
    \\ IMP_RES_TAC sh_mem_op_clock
    \\ fs [set_var_def,set_store_def,dec_clock_def,LET_THM]
    \\ rpt (pairarg_tac \\ fs [])
    \\ every_case_tac \\ fs []
    \\ imp_res_tac fix_clock_IMP \\ fs []
    \\ imp_res_tac LESS_EQ_TRANS \\ fs [] \\ rfs []
    \\ TRY decide_tac)
QED

Theorem fix_clock_evaluate:
   fix_clock s (evaluate (xs,s)) = evaluate (xs,s)
Proof
  Cases_on `evaluate (xs,s)` \\ fs [fix_clock_def]
  \\ imp_res_tac evaluate_clock
  \\ fs [MIN_DEF,GSYM NOT_LESS,theorem "state_component_equality"]
QED

Theorem evaluate_def[compute,allow_rebind] =
  REWRITE_RULE [fix_clock_evaluate] evaluate_def;

Theorem evaluate_ind[allow_rebind] =
  REWRITE_RULE [fix_clock_evaluate] evaluate_ind;

(* observational semantics *)

(* The program starts with a call to start that keeps the registers in
   live. *)
Definition semantics_def:
  semantics live start s =
  let prog = Call NONE (INL start) NONE live in
  if ∃k. let res = FST (evaluate (prog, s with clock := k)) in
           res <> SOME TimeOut /\ res <> SOME (Result (Loc 1 0)) /\
           (!w. res <> SOME (Halt (Word w))) /\ !f. res <> SOME (FinalFFI f)
  then Fail
  else
    case some res.
      ∃k t r outcome.
        evaluate (prog, s with clock := k) = (SOME r,t) ∧
        (case r of
         | FinalFFI e => outcome = FFI_outcome e
         | Halt w => outcome = if w = Word 0w then Success
                               else Resource_limit_hit
         | Result _ => outcome = Success
         | _ => F) ∧
        res = Terminate outcome t.ffi.io_events
      of
    | SOME res => res
    | NONE =>
      Diverge
         (build_lprefix_lub
           (IMAGE (λk. fromList (SND (evaluate (prog,s with clock := k))).ffi.io_events) UNIV))
End

(* record accessors *)

Definition read_stack_def:
  read_stack s = (s:('a,'b,'c) stackSem$state).stack
End

Definition read_stack_space_def:
  read_stack_space s = (s:('a,'b,'c) stackSem$state).stack_space
End
