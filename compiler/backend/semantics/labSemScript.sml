(*
  The formal semantics of labLang
*)
Theory labSem
Ancestors
  labLang wordSem mallocSem alignment[qualified] targetSem[qualified]
Libs
  preamble

Datatype:
  word8_loc = Byte word8 | LocByte num num num
End

Datatype:
  state =
    <| regs       : num -> 'a word_loc
     ; fp_regs    : num -> word64
     ; mem        : 'a word -> 'a word_loc
     ; mem_domain : 'a word set
     ; shared_mem_domain: 'a word set
     ; pc         : num
     ; be         : bool
     ; ffi        : 'ffi ffi_state  (* oracle *)
                  (* oracle: sequence of havoc on registers at each FFI call *)
     ; io_regs    : num (* seq number *) -> ffiname (* ffi name *) -> num (* register *) -> 'a word option
     ; cc_regs    : num -> num -> 'a word option (* same as io_regs but for calling clear cache *)
                  (* oracles: sequence of havoc on FP registers at each FFI
                     call / clear-cache call; a SharedMem call consumes an
                     io_fp_regs position without using it (the machine-level
                     counter is shared with ExtCall) *)
     ; io_fp_regs : num (* seq number *) -> num (* FP register *) -> word64
     ; cc_fp_regs : num -> num -> word64
                  (* oracles: havoc on registers / FP registers at each
                     Malloc or Free call *)
     ; mf_regs    : num -> num -> 'a word option
     ; mf_fp_regs : num -> num -> word64
     ; malloc_oracle : num -> 'a word # ('a word -> 'a word)
     ; malloc_state : ('a word # num) set
     ; malloc_arena : 'a word set
     ; code       : labLang$prog
     ; compile    : 'c -> labLang$prog -> (word8 list # 'c) option
     ; compile_oracle : num -> 'c # labLang$prog
     ; code_buffer : ('a,8) buffer
     ; clock      : num
     ; failed     : bool
     ; ptr_reg    : num
     ; len_reg    : num
     ; ptr2_reg    : num
     ; len2_reg    : num
     ; link_reg   : num
     |>
End

Definition is_Label_def[simp]:
  (is_Label (Label _ _ _) = T) /\
  (is_Label _ = F)
End

Definition asm_fetch_aux_def:
  (asm_fetch_aux pos [] = NONE) /\
  (asm_fetch_aux pos ((Section k [] md)::xs) = asm_fetch_aux pos xs) /\
  (asm_fetch_aux pos ((Section k (y::ys) md)::xs) =
     if is_Label y
     then asm_fetch_aux pos ((Section k ys md)::xs)
     else if pos = 0:num
          then SOME y
          else asm_fetch_aux (pos-1) ((Section k ys md)::xs))
End

Definition asm_fetch_def:
  asm_fetch s = asm_fetch_aux s.pc s.code
End

Definition upd_pc_def:
  upd_pc pc s = s with pc := pc
End
Definition upd_reg_def:
  upd_reg r w s = s with regs := (r =+ w) s.regs
End
Definition upd_mem_def:
  upd_mem a w s = s with mem := (a =+ w) s.mem
End

Overload read_reg = ``λr s. s.regs r``

Definition assert_def:
  assert b s = s with failed := (~b \/ s.failed)
End

Definition reg_imm_def[simp]:
  (reg_imm (Reg r) s = read_reg r s) /\
  (reg_imm (Imm w) s = Word (i2w w))
End

Definition binop_upd_def:
  (binop_upd r Add w1 w2 = upd_reg r (Word (w1 + w2))) /\
  (binop_upd r Sub w1 w2 = upd_reg r (Word (w1 - w2))) /\
  (binop_upd r And w1 w2 = upd_reg r (Word (word_and w1 w2))) /\
  (binop_upd r Or  w1 w2 = upd_reg r (Word (word_or w1 w2))) /\
  (binop_upd r Xor w1 w2 = upd_reg r (Word (word_xor w1 w2)))
End

Definition arith_upd_def[simp]:
  (arith_upd (Binop b r1 r2 (ri:reg_imm)) (s:('a,'c,'ffi) labSem$state) =
     case (read_reg r2 s, reg_imm ri s) of
     | (Word w1, Word w2) => binop_upd r1 b w1 w2 s
     | (x,_) => if b = Or /\ ri = Reg r2 then upd_reg r1 x s else assert F s) /\
  (arith_upd (Shift l r1 r2 ri) s =
     case (read_reg r2 s, reg_imm ri s) of
     | (Word w1, Word w2) =>
         assert (w2n w2 < dimindex (:'a)) (upd_reg r1 (Word (word_shift l w1 (w2n w2))) s)
     | _ => assert F s) /\
  (arith_upd (Div r1 r2 r3) s =
     case (read_reg r3 s,read_reg r2 s) of
     | (Word q,Word w2) =>
       assert (q <> 0w) (upd_reg r1 (Word (w2 / q)) s)
     | _ => assert F s) /\
  (arith_upd (AddCarry r1 r2 r3 r4) s =
     case (read_reg r2 s, read_reg r3 s, read_reg r4 s) of
     | (Word w2, Word w3, Word w4) =>
       let r = w2n w2 + w2n w3 + (if w4 = 0w then 0 else 1)
       in
         upd_reg r4 (Word (if dimword(:'a) <= r then 1w else 0w))
            (upd_reg r1 (Word (n2w r)) s)
     | _ => assert F s) /\
  (arith_upd (LongMul r1 r2 r3 r4) s =
     case (read_reg r3 s, read_reg r4 s) of
     | (Word w3, Word w4) =>
       let r = w2n w3 * w2n w4 in
      upd_reg r2 (Word (n2w r))
       (upd_reg r1 (Word (n2w (r DIV dimword(:'a)))) s)
     | _ => assert F s)
     /\
  (arith_upd (LongDiv r1 r2 r3 r4 r5) s =
     case (read_reg r3 s, read_reg r4 s, read_reg r5 s) of
     | (Word w3, Word w4, Word w5) =>
       let n = w2n w3 * dimword (:'a) + w2n w4 in
       let d = w2n w5 in
       let q = n DIV d in
       assert (d ≠ 0 ∧ q < dimword(:'a))
         (upd_reg r1 (Word (n2w q)) (upd_reg r2 (Word (n2w (n MOD d))) s))
     | _ => assert F s)
      /\
  (arith_upd (AddOverflow r1 r2 r3 r4) s =
     case (read_reg r2 s, read_reg r3 s) of
     | (Word w2, Word w3) =>
         upd_reg r4 (Word (if w2i (w2 + w3) ≠ w2i w2 + w2i w3 then 1w else 0w))
            (upd_reg r1 (Word (w2 + w3)) s)
     | _ => assert F s) /\
  (arith_upd (SubOverflow r1 r2 r3 r4) s =
     case (read_reg r2 s, read_reg r3 s) of
     | (Word w2, Word w3) =>
         upd_reg r4 (Word (if w2i (w2 - w3) ≠ w2i w2 - w2i w3 then 1w else 0w))
            (upd_reg r1 (Word (w2 - w3)) s)
     | _ => assert F s) /\
  (arith_upd (IMul rd ra rb ro) s =
     case (read_reg ra s, read_reg rb s) of
     | (Word a, Word b) =>
         upd_reg ro (Word (if w2i (a * b) ≠ w2i a * w2i b then 1w else 0w))
           (upd_reg rd (Word (a * b)) s)
     | _ => assert F s) /\
  (arith_upd (IDiv rq rr ra rb) s =
     case (read_reg ra s, read_reg rb s) of
     | (Word wa, Word wb) =>
         let a = w2i wa in
         let b = w2i wb in
         let q = a quot b in
         let wq = i2w q : 'a word in
           assert (b ≠ 0 ∧ w2i wq = q)
             (upd_reg rq (Word wq)
               (upd_reg rr (Word (i2w (a rem b))) s))
     | _ => assert F s)
End

Definition upd_fp_reg_def:
  upd_fp_reg r v s = s with fp_regs := (r =+ v) s.fp_regs
End
Definition read_fp_reg_def:
  read_fp_reg r s = s.fp_regs r
End

Definition fp_upd_def[simp]:
  (fp_upd (FPLess r d1 d2) (s:('a,'c,'ffi) state) =
     upd_reg r (Word (if fp64_lessThan (read_fp_reg d1 s) (read_fp_reg d2 s)
                      then 1w
                      else 0w)) s) /\
  (fp_upd (FPLessEqual r d1 d2) s =
     upd_reg r (Word (if fp64_lessEqual (read_fp_reg d1 s) (read_fp_reg d2 s)
                      then 1w
                      else 0w)) s) /\
  (fp_upd (FPEqual r d1 d2) s =
     upd_reg r (Word (if fp64_equal (read_fp_reg d1 s) (read_fp_reg d2 s)
                      then 1w
                      else 0w)) s) /\
  (fp_upd (FPMov d1 d2) s = upd_fp_reg d1 (read_fp_reg d2 s) s) /\
  (fp_upd (FPAbs d1 d2) s = upd_fp_reg d1 (fp64_abs (read_fp_reg d2 s)) s) /\
  (fp_upd (FPNeg d1 d2) s = upd_fp_reg d1 (fp64_negate (read_fp_reg d2 s)) s) /\
  (fp_upd (FPSqrt d1 d2) s =
     upd_fp_reg d1 (fpSem$fix_NaN (fp64_sqrt roundTiesToEven (read_fp_reg d2 s))) s) /\
  (fp_upd (FPAdd d1 d2 d3) s =
     upd_fp_reg d1
       (fpSem$fix_NaN (fp64_add roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s) /\
  (fp_upd (FPSub d1 d2 d3) s =
     upd_fp_reg d1
       (fpSem$fix_NaN (fp64_sub roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s) /\
  (fp_upd (FPMul d1 d2 d3) s =
     upd_fp_reg d1
       (fpSem$fix_NaN (fp64_mul roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s) /\
  (fp_upd (FPDiv d1 d2 d3) s =
     upd_fp_reg d1
       (fpSem$fix_NaN (fp64_div roundTiesToEven (read_fp_reg d2 s) (read_fp_reg d3 s))) s) /\
  (fp_upd (FPFma d1 d2 d3) s =
     upd_fp_reg d1
       (fpSem$fpfma (read_fp_reg d1 s) (read_fp_reg d2 s) (read_fp_reg d3 s)) s) /\
  (fp_upd (FPMovToReg r1 r2 d) s =
     if dimindex(:'a) = 64 then
       upd_reg r1 (Word (w2w (read_fp_reg d s))) s
     else let v = read_fp_reg d s in
       upd_reg r2 (Word ((63 >< 32) v)) (upd_reg r1 (Word ((31 >< 0) v)) s)) /\
  (fp_upd (FPMovFromReg d r1 r2) s =
     if dimindex(:'a) = 64 then
       case read_reg r1 s of
         Word w1 => upd_fp_reg d (w2w w1) s
       | _ => assert F s
     else
       case (read_reg r1 s,read_reg r2 s) of
         (Word w1,Word w2) => upd_fp_reg d (w2 @@ w1) s
       | _ => assert F s) /\
  (fp_upd (FPToInt d1 d2) s =
     case fp64_to_int roundTiesToEven (read_fp_reg d2 s) of
         SOME i =>
           let w = i2w i : word32 in
             (if dimindex(:'a) = 64 then
                upd_fp_reg d1 (w2w w)
              else let (h, l) = if ODD d1 then (63, 32) else (31, 0) in
                     upd_fp_reg (d1 DIV 2)
                       (bit_field_insert h l w (read_fp_reg (d1 DIV 2) s)))
                (assert (w2i w = i) s)
      | _ => assert F s) /\
  (fp_upd (FPFromInt d1 d2) s =
     let i = if dimindex(:'a) = 64 then
               w2i ((31 >< 0) (read_fp_reg d2 s) : word32)
             else let v = read_fp_reg (d2 DIV 2) s in
               w2i (if ODD d2 then (63 >< 32) v else (31 >< 0) v : 'a word)
     in
       upd_fp_reg d1 (int_to_fp64 roundTiesToEven i) s)
End

Definition addr_def:
  addr (Addr r offset) s =
    case read_reg r s of
    | Word w => SOME (w + i2w offset)
    | _ => NONE
End

Definition is_Loc_def:
  (is_Loc (Loc _ _) = T) /\ (is_Loc _ = F)
End

Definition mem_store_def:
  mem_store r a (s:('a,'c,'ffi) labSem$state) =
    case addr a s of
    | NONE => assert F s
    | SOME w => assert ((w2n w MOD (dimindex (:'a) DIV 8) = 0) /\
                        w IN s.mem_domain)
                  (upd_mem w (read_reg r s) s)
End

Definition mem_load_def:
  mem_load r a (s:('a,'c,'ffi) labSem$state) =
    case addr a s of
    | NONE => assert F s
    | SOME w => assert ((w2n w MOD (dimindex (:'a) DIV 8) = 0) /\
                        w IN s.mem_domain)
                  (upd_reg r (s.mem w) s)
End

Definition mem_load32_def:
  mem_load32 r a (s:('a,'c,'ffi) labSem$state) =
    case addr a s of
    | NONE => assert F s
    | SOME w =>
        case mem_load_32 s.mem s.mem_domain s.be w of
        | SOME v => upd_reg r (Word (w2w v)) s
        | NONE => assert F s
End

Definition mem_store32_def:
  mem_store32 r a (s:('a,'c,'ffi) labSem$state) =
    case addr a s of
    | NONE => assert F s
    | SOME w =>
        case read_reg r s of
        | Word b =>
           (case mem_store_32 s.mem s.mem_domain s.be w (w2w b) of
            | SOME m => (s with mem := m)
            | NONE => assert F s)
        | _ => assert F s
End

Definition mem_load_byte_def:
  mem_load_byte r a (s:('a,'c,'ffi) labSem$state) =
    case addr a s of
    | NONE => assert F s
    | SOME w =>
        case mem_load_byte_aux s.mem s.mem_domain s.be w of
        | SOME v => upd_reg r (Word (w2w v)) s
        | NONE => assert F s
End

Definition mem_store_byte_def:
  mem_store_byte r a (s:('a,'c,'ffi) labSem$state) =
    case addr a s of
    | NONE => assert F s
    | SOME w =>
        case read_reg r s of
        | Word b =>
           (case mem_store_byte_aux s.mem s.mem_domain s.be w (w2w b) of
            | SOME m => (s with mem := m)
            | NONE => assert F s)
        | _ => assert F s
End

Definition mem_op_def[simp]:
  (mem_op Load r a = mem_load r a) /\
  (mem_op Store r a = mem_store r a) /\
  (mem_op Load32 r a = mem_load32 r a) /\
  (mem_op Store32 r a = mem_store32 r a) /\
  (mem_op Load8 r a = mem_load_byte r a) /\
  (mem_op Store8 r a = mem_store_byte r a) /\
  (mem_op Load16 r (a:addr) = assert F) /\
  (mem_op Store16 r (a:addr) = assert F)
End

Definition asm_inst_def[simp]:
  (asm_inst Skip s = (s:('a,'c,'ffi) labSem$state)) /\
  (asm_inst (Const r imm) s = upd_reg r (Word (i2w imm)) s) /\
  (asm_inst (Arith x) s = arith_upd x s) /\
  (asm_inst (Mem m r a) s = mem_op m r a s) /\
  (asm_inst (FP fp) s = fp_upd fp s)
End

Definition dec_clock_def:
  dec_clock s = s with clock := s.clock - 1
End

Definition inc_pc_def:
  inc_pc s = s with pc := s.pc + 1
End

Definition asm_code_length_def:
  (asm_code_length [] = 0) /\
  (asm_code_length ((Section k [] md)::xs) = asm_code_length xs) /\
  (asm_code_length ((Section k (y::ys) md)::xs) =
     asm_code_length ((Section k ys md)::xs) + if is_Label y then 0 else 1:num)
End

Theorem asm_fetch_IMP[local]:
  (asm_fetch s = SOME x) ==>
    s.pc < asm_code_length s.code
Proof
  fs [asm_fetch_def,asm_code_length_def]
  \\ Q.SPEC_TAC (`s.pc`,`pc`)
  \\ Q.SPEC_TAC (`s.code`,`xs`)
  \\ HO_MATCH_MP_TAC (theorem "asm_code_length_ind")
  \\ rpt strip_tac \\ fs [asm_fetch_aux_def,asm_code_length_def]
  \\ Cases_on `is_Label y` \\ fs []
  \\ Cases_on `pc = 0` \\ fs []
  \\ res_tac \\ decide_tac
QED

Definition lab_to_loc_def:
  lab_to_loc (Lab n1 n2) = Loc n1 n2
End

Definition loc_to_pc_def:
  (loc_to_pc n1 n2 [] = NONE) /\
  (loc_to_pc n1 n2 ((Section k xs md)::ys) =
     if (k = n1) /\ (n2 = 0n) then SOME (0:num) else
       case xs of
       | [] => loc_to_pc n1 n2 ys
       | (z::zs) =>
         if (?k. z = Label n1 n2 k) /\ n2 <> 0 then SOME 0n else
           if is_Label z then loc_to_pc n1 n2 ((Section k zs md)::ys)
           else
             case loc_to_pc n1 n2 ((Section k zs md)::ys) of
             | NONE => NONE
             | SOME pos => SOME (pos + 1:num))
End

Theorem asm_inst_consts:
   ((asm_inst i s).pc = s.pc) /\
   ((asm_inst i s).code = s.code) /\
   ((asm_inst i s).clock = s.clock) /\
   ((asm_inst i s).ffi = s.ffi) ∧
   ((asm_inst i s).io_regs = s.io_regs) ∧
   ((asm_inst i s).io_fp_regs = s.io_fp_regs) ∧
   ((asm_inst i s).cc_regs = s.cc_regs) ∧
   ((asm_inst i s).cc_fp_regs = s.cc_fp_regs) ∧
   ((asm_inst i s).mf_regs = s.mf_regs) ∧
   ((asm_inst i s).mf_fp_regs = s.mf_fp_regs) ∧
   ((asm_inst i s).malloc_oracle = s.malloc_oracle) ∧
   ((asm_inst i s).malloc_state = s.malloc_state) ∧
   ((asm_inst i s).malloc_arena = s.malloc_arena) ∧
   ((asm_inst i s).ptr_reg = s.ptr_reg) ∧
   ((asm_inst i s).len_reg = s.len_reg) ∧
   ((asm_inst i s).ptr2_reg = s.ptr2_reg) ∧
   ((asm_inst i s).len2_reg = s.len2_reg) ∧
   ((asm_inst i s).link_reg = s.link_reg)
Proof
  Cases_on `i` \\ fs [asm_inst_def,upd_reg_def,arith_upd_def]
  >-
    (Cases_on `a`
    \\ fs [asm_inst_def,upd_reg_def,arith_upd_def]
    \\ BasicProvers.EVERY_CASE_TAC \\ TRY (Cases_on `b`)
    \\ fs [binop_upd_def,upd_reg_def,assert_def])
  >-
    (Cases_on `m`
    \\ fs [mem_op_def,mem_load_def,LET_DEF,mem_load_byte_def,upd_mem_def,
         mem_load32_def,mem_store32_def,
         assert_def,upd_reg_def,mem_store_def,mem_store_byte_def,
         mem_store_byte_aux_def,addr_def]
    \\ BasicProvers.EVERY_CASE_TAC \\ fs [])
  >>
    Cases_on`f`
    \\ fs[fp_upd_def,upd_reg_def,upd_fp_reg_def,assert_def]
    \\ BasicProvers.EVERY_CASE_TAC \\ fs[upd_fp_reg_def]
QED

Definition get_pc_value_def:
  get_pc_value lab (s:('a,'c,'ffi) labSem$state) =
    case lab of
    | Lab n1 n2 => loc_to_pc n1 n2 s.code
End

Definition next_label_def:
  (next_label [] = NONE) /\
  (next_label ((Section k [] md)::xs) = next_label xs) /\
  (next_label ((Section k (Label n1 n2 _::ys) md)::xs) = SOME (Loc n1 n2)) /\
  (next_label ((Section k (y::ys) md)::xs) = next_label (Section k ys md::xs))
End

Definition get_lab_after_def:
  (get_lab_after pos [] = NONE) /\
  (get_lab_after pos ((Section k [] md)::xs) = get_lab_after pos xs) /\
  (get_lab_after pos ((Section k (y::ys) md)::xs) =
     if is_Label y
     then get_lab_after pos ((Section k ys md)::xs)
     else if pos = 0:num
          then next_label ((Section k ys md)::xs)
          else get_lab_after (pos-1) ((Section k ys md)::xs))
End

Definition get_ret_Loc_def:
  get_ret_Loc s = get_lab_after s.pc s.code
End

Definition share_mem_load_def:
  share_mem_load r ad (s: ('a,'c,'ffi) labSem$state) n =
    case addr ad s of
    | NONE => NONE
    | SOME v =>
        if (if n = 0
            then (w2n v MOD (dimindex (:'a) DIV 8) = 0
                 ∧ (v IN s.shared_mem_domain))
            else byte_align v IN s.shared_mem_domain)
        then
          (case call_FFI s.ffi (SharedMem MappedRead)
            [n2w n]
            (word_to_bytes v F) of
          | FFI_final outcome => SOME (FFI_final outcome, s)
          | FFI_return new_ffi new_bytes =>
              SOME (FFI_return new_ffi new_bytes,
                s with <|
                  ffi := new_ffi;
                  regs := (r =+ Word (word_of_bytes F 0w new_bytes)) s.regs;
                  pc := s.pc + 1;
                  clock := s.clock - 1 |>))
        else NONE
End

Definition share_mem_store_def:
  share_mem_store r ad (s: ('a,'c,'ffi) labSem$state) n =
    case s.regs r of
    | Word w =>
      (case addr ad s of
       | NONE => NONE
       | SOME v =>
        if (if n = 0
            then (w2n v MOD (dimindex (:'a) DIV 8) = 0
                 ∧ (v IN s.shared_mem_domain))
            else byte_align v IN s.shared_mem_domain)
           then
             (case call_FFI s.ffi (SharedMem MappedWrite)
               [n2w n]
               ((if n = 0
                 then word_to_bytes w F
                 else TAKE n (word_to_bytes w F)) ++ (word_to_bytes v F)) of
              | FFI_final outcome => SOME (FFI_final outcome,s)
              | FFI_return new_ffi new_bytes =>
                 SOME ((FFI_return new_ffi new_bytes),
                   inc_pc (dec_clock (s with ffi := new_ffi))))
           else NONE)
    | _ => NONE
End

Definition share_mem_op_def:
  (share_mem_op Load r ad (s: ('a,'c,'ffi) labSem$state) =
    share_mem_load r ad s 0) /\
  (share_mem_op Load8 r ad s = share_mem_load r ad s 1) /\
  (share_mem_op Load16 r ad s = share_mem_load r ad s 2) /\
  (share_mem_op Store r ad s = share_mem_store r ad s 0) /\
  (share_mem_op Store8 r ad s = share_mem_store r ad s 1) /\
  (share_mem_op Store16 r ad s = share_mem_store r ad s 2) /\
  (share_mem_op Load32 r ad s = share_mem_load r ad s 4) /\
  (share_mem_op Store32 r ad s = share_mem_store r ad s 4)
End

Definition evaluate_def:
  evaluate (s:('a,'c,'ffi) labSem$state) =
    if s.clock = 0 then (TimeOut,s) else
    case asm_fetch s of
    | SOME (Asm (Asmi a) _ _) =>
        (case a of
         | Inst i =>
            (let s1 = asm_inst i s in
               if s1.failed then (Error,s)
               else evaluate (inc_pc (dec_clock s1)))
         | JumpReg r =>
            (case read_reg r s of
             | Loc n1 n2 =>
                 (case loc_to_pc n1 n2 s.code of
                  | NONE => (Error,s)
                  | SOME p =>
                      evaluate (upd_pc p (dec_clock s)))
             | _ => (Error,s))
         | _ => (Error,s))
    | SOME (Asm (ShareMem m r ad) _ _) =>
       (case share_mem_op m r ad s of
        | SOME (FFI_final outcome,s') => (Halt (FFI_outcome outcome),s')
        | SOME (FFI_return _ _,s') =>
            evaluate (s' with <| io_regs := shift_seq 1 s'.io_regs ;
                                 io_fp_regs := shift_seq 1 s'.io_fp_regs |>)
        | NONE => (Error, s))
    | SOME (LabAsm Halt _ _ _) =>
       (case s.regs s.ptr_reg of
        | Word 0w => (Halt Success,s)
        | Word _ => (Halt Resource_limit_hit,s)
        | _ => (Error,s))
    | SOME (LabAsm (LocValue r lab) _ _ _) =>
       (if get_pc_value lab s = NONE then (Error,s) else
          let s1 = upd_reg r (lab_to_loc lab) s in
            evaluate (inc_pc (dec_clock s1)))
    | SOME (LabAsm (Jump l) _ _ _) =>
       (case get_pc_value l s of
        | NONE => (Error,s)
        | SOME p => evaluate (upd_pc p (dec_clock s)))
    | SOME (LabAsm (JumpCmp c r ri l) _ _ _) =>
       (case word_cmp c (read_reg r s) (reg_imm ri s) of
        | NONE => (Error,s)
        | SOME F => evaluate (inc_pc (dec_clock s))
        | SOME T =>
         (case get_pc_value l s of
          | NONE => (Error,s)
          | SOME p => evaluate (upd_pc p (dec_clock s))))
    | SOME (LabAsm (Call l) _ _ _) =>
       (case get_pc_value l s of
        | NONE => (Error,s)
        | SOME p =>
         (case get_ret_Loc s of
          | NONE => (Error,s)
          | SOME k =>
             let s1 = upd_reg s.link_reg k s in
               evaluate (upd_pc p (dec_clock s1))))
    | SOME (LabAsm Install _ _ _) =>
       (case (code_buffer_install (SOME $ s.regs s.ptr_reg)
                                  (SOME $ s.regs s.len_reg)
                                  (SOME $ s.regs s.ptr2_reg)
                                  (mem_load_byte_aux s.mem s.mem_domain s.be)
                                  s.code_buffer,
              s.regs s.link_reg) of
        | (SOME (bytes, cb), Loc n1 n2) =>
           (case (loc_to_pc n1 n2 s.code) of
            | SOME new_pc =>
              let (cfg,prog) = s.compile_oracle 0 in (* the next oracle program *)
              let new_oracle = shift_seq 1 s.compile_oracle in
                (case (s.compile cfg prog, prog) of
                 | (SOME (bytes',cfg'), Section k _ _ :: _) =>
                   if bytes = bytes' ∧ FST(new_oracle 0) = cfg' then (* the oracle was correct *)
                     evaluate
                       (s with <|
                                pc := new_pc
                              ; code_buffer := cb
                              ; code := s.code ++ prog
                              ; cc_regs := shift_seq 1 s.cc_regs
                              ; cc_fp_regs := shift_seq 1 s.cc_fp_regs
                              ; regs := (s.ptr_reg =+ Loc k 0)
                                          (λa. get_reg_value  (s.cc_regs 0 a)
                                                   (s.regs a) Word)
                              ; fp_regs := (λn. s.cc_fp_regs 0 n)
                              ; compile_oracle := new_oracle
                              ; clock := s.clock - 1
                              |>)
                   else
                     (Error,s)
                 | _ => (Error, s))
                 | _ => (Error, s))
        | _ => (Error, s))
    | SOME (LabAsm Malloc _ _ _) =>
       (case (s.regs s.ptr_reg, s.regs s.link_reg) of
        | (Word sz, Loc n1 n2) =>
           (case loc_to_pc n1 n2 s.code of
            | NONE => (Error,s)
            | SOME new_pc =>
              let (a,c) = s.malloc_oracle 0 in
              let span = malloc_span a (w2n sz) in
              let regs = (λr. get_reg_value (s.mf_regs 0 r) (s.regs r) Word) in
              let s1 = s with <|
                         malloc_oracle := shift_seq 1 s.malloc_oracle
                       ; mf_regs := shift_seq 1 s.mf_regs
                       ; mf_fp_regs := shift_seq 1 s.mf_fp_regs
                       ; fp_regs := (λn. s.mf_fp_regs 0 n)
                       ; pc := new_pc
                       ; clock := s.clock - 1 |> in
                if malloc_ok s.malloc_arena s.mem_domain a (w2n sz) then
                  evaluate (s1 with <|
                              mem_domain := s.mem_domain ∪ malloc_extent s.mem_domain span
                            ; mem := (λx. if x ∈ span then Word (c x) else s.mem x)
                            ; malloc_state := (a,w2n sz) INSERT s.malloc_state
                            ; regs := (s.ptr_reg =+ Word a) regs |>)
                else
                  evaluate (s1 with regs := (s.ptr_reg =+ Word 0w) regs))
        | _ => (Error,s))
    | SOME (LabAsm Free _ _ _) =>
       (case (s.regs s.ptr_reg, s.regs s.link_reg) of
        | (Word a, Loc n1 n2) =>
           (case ((some n. (a,n) ∈ s.malloc_state), loc_to_pc n1 n2 s.code) of
            | (SOME n, SOME new_pc) =>
                evaluate (s with <|
                            mem_domain := s.mem_domain DIFF
                                            malloc_extent s.mem_domain (malloc_span a n)
                          ; malloc_state := s.malloc_state DELETE (a,n)
                          ; mf_regs := shift_seq 1 s.mf_regs
                          ; mf_fp_regs := shift_seq 1 s.mf_fp_regs
                          ; regs := (λr. get_reg_value (s.mf_regs 0 r) (s.regs r) Word)
                          ; fp_regs := (λn. s.mf_fp_regs 0 n)
                          ; pc := new_pc
                          ; clock := s.clock - 1 |>)
            | _ => (Error,s))
        | _ => (Error,s))
    | SOME (LabAsm (CallFFI ffi_index) _ _ _) =>
       (case (s.regs s.len_reg,s.regs s.ptr_reg,
              s.regs s.len2_reg,s.regs s.ptr2_reg,s.regs s.link_reg) of
        | (Word w, Word w2, Word w3, Word w4, Loc n1 n2) =>
         (case (read_bytearray w2 (w2n w) (mem_load_byte_aux s.mem s.mem_domain s.be),
                read_bytearray w4 (w2n w3) (mem_load_byte_aux s.mem s.mem_domain s.be),
                loc_to_pc n1 n2 s.code) of
          | (SOME bytes, SOME bytes2, SOME new_pc) =>
             (case call_FFI s.ffi (ExtCall ffi_index) bytes bytes2 of
              | FFI_final outcome => (Halt (FFI_outcome outcome),s)
              | FFI_return new_ffi new_bytes =>
                  let new_io_regs = shift_seq 1 s.io_regs in
                  let new_io_fp_regs = shift_seq 1 s.io_fp_regs in
                  let new_m = write_bytearray w4 new_bytes s.mem s.mem_domain s.be in
                    evaluate (s with <|
                                   mem := new_m ;
                                   ffi := new_ffi ;
                                   io_regs := new_io_regs ;
                                   io_fp_regs := new_io_fp_regs ;
                                   regs := (\a. get_reg_value (s.io_regs 0 (ExtCall ffi_index) a)
                                                  (s.regs a) Word);
                                   fp_regs := (\n. s.io_fp_regs 0 n);
                                   pc := new_pc ;
                                   clock := s.clock - 1 |>))
          | _ => (Error,s))
       | _ => (Error,s))
    | _ => (Error,s)
Termination
  WF_REL_TAC `measure (\s. s.clock)`
  \\ fs [inc_pc_def] \\ rw [] \\ IMP_RES_TAC asm_fetch_IMP
  \\ fs[asm_inst_consts,upd_reg_def,upd_pc_def,dec_clock_def,inc_pc_def]
  \\ Cases_on `m`
  \\ fs[share_mem_op_def,share_mem_load_def,share_mem_store_def]
  \\ gvs[AllCaseEqs(),inc_pc_def,dec_clock_def]
End

Definition semantics_def:
  semantics s =
  if ∃k. FST(evaluate (s with clock := k)) = Error then Fail
  else
    case some res.
      ∃k t outcome.
        evaluate (s with clock := k) = (Halt outcome,t) ∧
        res = Terminate outcome t.ffi.io_events
      of
    | SOME res => res
    | NONE =>
      Diverge
         (build_lprefix_lub
           (IMAGE (λk. fromList (SND (evaluate (s with clock := k))).ffi.io_events) UNIV))
End
