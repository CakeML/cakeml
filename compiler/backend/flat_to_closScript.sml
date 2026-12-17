(*
  Compilation from flatLang to closLang. This compiler phase converts
  explicit variable names of flatLang to de Bruijn indexing of
  closLang. It also makes all division-by-zero and out-of-bounds
  exceptions raised explicitly.
*)
Theory flat_to_clos
Ancestors
  flatLang clos_interp
Libs
  preamble

val _ = patternMatchesSyntax.temp_enable_pmatch();

Definition dest_pat_def:
  dest_pat [(Pvar v, h)] = SOME (v:mlstring,h) /\
  dest_pat _ = NONE
End

Theorem dest_pat_pmatch:
  dest_pat x =
    pmatch x of [(Pvar v, h)] => SOME (v:mlstring,h) | _ => NONE
Proof
  CONV_TAC(RAND_CONV patternMatchesLib.PMATCH_ELIM_CONV)
  \\ every_case_tac \\ fs [dest_pat_def]
QED

Theorem dest_pat_thm:
  dest_pat pes = SOME (p_1,p_2) <=> pes = [(Pvar p_1, p_2)]
Proof
  Cases_on `pes` \\ fs [dest_pat_def]
  \\ Cases_on `t` \\ fs [dest_pat_def]
  \\ Cases_on `h` \\ fs [dest_pat_def]
  \\ Cases_on `q` \\ fs [dest_pat_def]
QED

Definition compile_lit_def:
  compile_lit t l =
    closLang$Op t
     (case l of
      | IntLit i => IntOp (Const i)
      | Char c => IntOp (Const (& (ORD c)))
      | StrLit s => BlockOp (Constant (ConstStr s))
      | Word8 b => IntOp (Const (& (w2n b)))
      | Word64 w => BlockOp (Constant (ConstWord64 w))
      | Float64 w => BlockOp (Constant (ConstWord64 w))) []
End

Definition arg1_def:
  arg1 xs f =
    case xs of [x] => f x | _ => closLang$Let None xs (Var None 0)
End

Theorem arg1_pmatch:
  arg1 xs f =
    pmatch xs of [x] => f x | _ => closLang$Let None xs (Var None 0)
Proof
  CONV_TAC(RAND_CONV patternMatchesLib.PMATCH_ELIM_CONV)
  \\ every_case_tac \\ fs [arg1_def]
QED

Definition arg2_def:
  arg2 xs f =
    case xs of [x; y] => f x y | _ => closLang$Let None xs (Var None 0)
End

Theorem arg2_pmatch:
  arg2 xs f =
    pmatch xs of [x; y] => f x y | _ => closLang$Let None xs (Var None 0)
Proof
  CONV_TAC(RAND_CONV patternMatchesLib.PMATCH_ELIM_CONV)
  \\ every_case_tac \\ fs [arg2_def]
QED

fun var_fun m n = ``closLang$Var t ^(numSyntax.term_of_int(m-n))``;

(* both offsets are within the source, so their sum is a small index *)
fun check1 tm var =
``(If t (Op t (MemOp (BoundsCheckByte T)) [^(var 2); ^(var 0)])
  (If t (Op t (MemOp (BoundsCheckByte T)) [^(var 1); ^(var 0)])
  (If t (Op t (MemOp (BoundsCheckByte T))
          [Op t (IntOp (Smallnum SmallAdd)) [^(var 0); ^(var 2); ^(var 1)]; ^(var 0)]) ^tm
  (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
  (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
  (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))``;

val checkT = check1
  ``(closLang$Op t (MemOp (CopyByte T)) [Var t 0; Var t 1; Var t 2])`` (var_fun 2);

val checkF = check1
``(If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) []; Var t 0]) (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) []))
  (If t (Op t (MemOp (BoundsCheckByte T)) [Op t (IntOp Add) [Var t 2; Var t 0]; Var t 1])
     (Op t (MemOp (CopyByte F)) [Var t 0; Var t 1; Var t 2; Var t 3; Var t 4])
     (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) []))))`` (var_fun 4);

Definition CopyByteStr_def:
  CopyByteStr t = ^checkT
End

Definition CopyByteAw8_def:
  CopyByteAw8 t = ^checkF
End

Definition compile_scan_def:
  compile_scan t neq xs =
    Let t xs
      (If t (Op t (MemOp (BoundsCheckByte T)) [Var t 3; Var t 0])
        (If t (Op t (MemOp (BoundsCheckByte T)) [Var t 2; Var t 0])
          (Op t (MemOp (ScanByte neq)) [Var t 0; Var t 1; Var t 2; Var t 3])
          (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
End

Definition CopyWord_checked_def:
  CopyWord_checked t src_array alloc_new =
    let src_len = if src_array then MemOp Length else BlockOp LengthBlock in
    let fail = Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) []) in
    let finish =
      if alloc_new then
        Op t (MemOp (CopyWord T)) [Var t 0; Var t 1; Var t 2]
      else
        If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) []; Var t 0]) fail
          (If t (Op t (IntOp LessEq)
             [Op t (MemOp Length) [Var t 1];
              Op t (IntOp Add) [Var t 2; Var t 0]])
            (Op t (MemOp (CopyWord F))
              [Var t 0; Var t 1; Var t 2; Var t 3; Var t 4]) fail) in
    let n = if alloc_new then 2 else 4 in
      If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) []; Var t (n-1)]) fail
        (If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) []; Var t (n-2)]) fail
          (If t (Op t (IntOp LessEq)
            [Op t src_len [Var t n];
             Op t (IntOp Add) [Var t (n-1); Var t (n-2)]]) finish fail))
End

Definition compile_shift_def:
  compile_shift t ws sh xs =
    case (ws,xs) of
    | (W8,[Op _ (IntOp (Const i)) []; x]) =>
        if 0 <= i /\ i < 256 then
          Op t (WordOp (WordShift W8 sh (Num i))) [x]
        else Op t (WordOp (WordShiftVar W8 sh)) xs
    | (W64,[Op _ (BlockOp (Constant (ConstWord64 n))) []; x]) =>
        Op t (WordOp (WordShift W64 sh (w2n n))) [x]
    | _ => Op t (WordOp (WordShiftVar ws sh)) xs
End

(* Helper code for integer division rounding towards zero (quot/rem),
   implemented using the flooring Div and Mod of closLang. In each helper,
   Var k holds the divisor y (assumed non-zero) and Var (k+1) the dividend x.
   The results of Div/Mod need correcting exactly when x % y <> 0 and the
   signs of x and y differ. *)

Definition compile_sign_differs_def:
  compile_sign_differs t k =
    If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) []; Var t (k+1)])
      (Op t (IntOp GreaterEq) [Op t (IntOp (Const 0)) []; Var t k])
      (Op t (IntOp Less) [Op t (IntOp (Const 0)) []; Var t k])
End

Definition compile_quot_def:
  compile_quot t k =
    Let t [Op t (IntOp Mod) [Var t k; Var t (k+1)];
           Op t (IntOp Div) [Var t k; Var t (k+1)]]
      (If t (Op t (BlockOp Equal) [Var t 0; Op t (IntOp (Const 0)) []])
         (Var t 1)
         (If t (compile_sign_differs t (k+2))
            (Op t (IntOp Add) [Var t 1; Op t (IntOp (Const 1)) []])
            (Var t 1)))
End

Definition compile_rem_def:
  compile_rem t k =
    Let t [Op t (IntOp Mod) [Var t k; Var t (k+1)]]
      (If t (Op t (BlockOp Equal) [Var t 0; Op t (IntOp (Const 0)) []])
         (Var t 0)
         (If t (compile_sign_differs t (k+1))
            (Op t (IntOp Sub) [Var t (k+1); Var t 0])
            (Var t 0)))
End

Definition compile_trunc_div_def:
  compile_trunc_div t is_div k xs =
    Let t xs
      (If t (Op t (BlockOp Equal) [Var t k; Op t (IntOp (Const 0)) []])
         (Raise t (Op t (BlockOp (Cons (runtime_exn_tag div_tag))) []))
         (if is_div then compile_quot t k else compile_rem t k))
End

Definition compile_arith_def:
  compile_arith t (a: ast$arith) ty xs =
    case ty of
    | IntT => (case a of
               | Add => Op t (IntOp Add) xs
               | Sub => Op t (IntOp Sub) xs
               | Mul => Op t (IntOp Mult) xs
               | Div RoundDown => Let t xs (If t (Op t (BlockOp Equal) [Var t 0; Op t (IntOp (Const 0)) []])
                                   (Raise t (Op t (BlockOp (Cons (runtime_exn_tag div_tag))) []))
                                   (Op t (IntOp closLang$Div) [Var t 0; Var t 1]))
               | Mod RoundDown => Let t xs (If t (Op t (BlockOp Equal) [Var t 0; Op t (IntOp (Const 0)) []])
                                   (Raise t (Op t (BlockOp (Cons (runtime_exn_tag div_tag))) []))
                                   (Op t (IntOp closLang$Mod) [Var t 0; Var t 1]))
               | Div TowardsZero => compile_trunc_div t T 0 xs
               | Mod TowardsZero => compile_trunc_div t F 0 xs
               | And => Op t (IntOp IntAnd) xs
               | Or => Op t (IntOp IntOr) xs
               | Xor => Op t (IntOp IntXor) xs
               | Shift _ => Op t (IntOp IntShift) xs
               | _ => Let None xs (Var None 0))
    | Float64T => (case a of
                   | Absolute => Op t (WordOp (FP_uop FP_Abs)) xs
                   | Neg => Op t (WordOp (FP_uop FP_Neg)) xs
                   | Sqrt => Op t (WordOp (FP_uop FP_Sqrt)) xs
                   | Add => Op t (WordOp (FP_bop FP_Add)) xs
                   | Sub => Op t (WordOp (FP_bop FP_Sub)) xs
                   | Mul => Op t (WordOp (FP_bop FP_Mul)) xs
                   | Div _ => Op t (WordOp (FP_bop FP_Div)) xs
                   | FMA => Op t (WordOp (FP_top FP_Fma)) xs
                   | _   => Let None xs (Var None 0))
    | WordT ws => (case a of
                   | Add => Op t (WordOp (WordOpw ws Add)) xs
                   | Sub => Op t (WordOp (WordOpw ws Sub)) xs
                   | And => Op t (WordOp (WordOpw ws Andw)) xs
                   | Or  => Op t (WordOp (WordOpw ws Orw)) xs
                   | Xor => Op t (WordOp (WordOpw ws Xor)) xs
                   | Shift sh => compile_shift t ws sh xs
                   | _   => Let None xs (Var None 0))
    | BoolT => Op t (BlockOp BoolNot) xs
    | _ => Let None xs (Var None 0)
End

Definition compile_smallnum_div_def:
  compile_smallnum_div t smallop xs =
    Let t xs
      (If t (Op t (IntOp (Smallnum SmallEqual))
        (if LENGTH xs = 3 then
           [Var t 0; Op t (IntOp (Const 0)) []; Var t 1]
         else [Var t 0; Op t (IntOp (Const 0)) []]))
        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag div_tag))) []))
        (Op t (IntOp (Smallnum smallop))
          (GENLIST (Var t) (LENGTH xs))))
End

Definition compile_smallnum_arith_def:
  compile_smallnum_arith t (a:ast$arith) xs =
    case a of
    | Add => Op t (IntOp (Smallnum SmallAdd)) xs
    | Sub => Op t (IntOp (Smallnum SmallSub)) xs
    | Mul => Op t (IntOp (Smallnum SmallMult)) xs
    | Div RoundDown => compile_smallnum_div t SmallDiv xs
    | Mod RoundDown => compile_smallnum_div t SmallMod xs
    | Div TowardsZero => compile_trunc_div t T (if LENGTH xs = 3 then 1 else 0) xs
    | Mod TowardsZero => compile_trunc_div t F (if LENGTH xs = 3 then 1 else 0) xs
    | And => Op t (IntOp (Smallnum SmallAnd)) xs
    | Or => Op t (IntOp (Smallnum SmallOr)) xs
    | Xor => Op t (IntOp (Smallnum SmallXor)) xs
    | Shift _ => Op t (IntOp (Smallnum SmallShift)) xs
    | _ => Let None xs (Var None 0)
End

(* Recognises constants and negated constants, i.e. 0 - j. The bounds on j are
   those of a smallnum subtraction. *)
Definition dest_const_def:
  dest_const (Op _ (IntOp (Const i)) []) = SOME i /\
  dest_const (Op _ (IntOp (Smallnum SmallSub))
                [Op _ (IntOp (Const j)) []; Op _ (IntOp (Const i)) []]) =
    (if i = 0 /\ 0 <= j /\ j < 1073741824 (* 2 ** 30 *)
     then SOME (-j) else NONE) /\
  dest_const _ = NONE
End

Definition dest_const_arg_def:
  dest_const_arg [e; x] =
    (case dest_const e of
     | NONE => NONE
     | SOME i => SOME (i,x)) /\
  dest_const_arg _ = NONE
End

(* dest_pow2 n = SOME k when n = 2 ** k *)
Definition dest_pow2_def:
  dest_pow2 n =
    if n = 1n then SOME 0n else
    if n = 0 \/ n MOD 2 <> 0 then NONE else
      case dest_pow2 (n DIV 2) of
      | NONE => NONE
      | SOME k => SOME (k + 1)
Termination
  WF_REL_TAC `measure I` \\ rw []
End

(* Index arithmetic whose second argument is a constant: shifts by a fixed
   amount and division and modulus by a power of two become fixed shifts and
   masking. Shifting by 0 and dividing by 1 are no-ops. *)
Definition compile_smallnum_const_arith_def:
  compile_smallnum_const_arith t (a:ast$arith) xs =
    case dest_const_arg xs of
    | NONE => compile_smallnum_arith t a xs
    | SOME (i,x) =>
      case a of
      | Shift _ =>
          if i = 0 then x else
          if 0 <= i then Op t (IntOp (SmallLsl (Num i))) [x]
          else Op t (IntOp (SmallAsr (Num (-i)))) [x]
      | Div RoundDown =>
          if i = 1 then x else
          (case if i < 0 then NONE else dest_pow2 (Num i) of
           | NONE => compile_smallnum_arith t a xs
           | SOME k => Op t (IntOp (SmallAsr k)) [x])
      | Mod RoundDown =>
          (case if i < 0 then NONE else dest_pow2 (Num i) of
           | NONE => compile_smallnum_arith t a xs
           | SOME _ => Op t (IntOp (Smallnum SmallAnd))
                         [Op t (IntOp (Const (i - 1))) []; x])
      | _ => compile_smallnum_arith t a xs
End

Definition compile_smallnum_test_def:
  compile_smallnum_test t test xs =
    case test of
    | Compare Lt  => Op t (IntOp (Smallnum SmallLess)) xs
    | Compare Leq => Op t (IntOp (Smallnum SmallLessEq)) xs
    | Compare Gt  => Op t (IntOp (Smallnum SmallGreater)) xs
    | Compare Geq => Op t (IntOp (Smallnum SmallGreaterEq)) xs
    | _          => Op t (IntOp (Smallnum SmallEqual)) xs
End

Definition compile_unsafe_index_def:
  compile_unsafe_index t f xs =
    if LENGTH xs = 2 \/ LENGTH xs = 3 then f xs
    else Let None xs (Var None 0)
End

Definition compile_op_def:
  compile_op t op xs =
    case op of
    | TagLenEq tag n => closLang$Op t (BlockOp (TagLenEq tag n)) xs
    | LenEq n => closLang$Op t (BlockOp (LenEq n)) xs
    | El n => arg1 xs (\x. Op t (MemOp El) [Op None (IntOp (Const (& n))) []; x])
    | GlobalVarAlloc n => Let t xs (Op t (GlobOp AllocGlobal) [Op t (IntOp (Const (&n))) []])
    | GlobalVarInit n => Op t (GlobOp (SetGlobal (n+1))) xs
    | GlobalVarLookup n => Op t (GlobOp (Global (n+1))) xs
    | Id => arg1 xs (\x. x)
    | Src Opapp => arg2 xs (\x f. closLang$App t NONE f [x])
    | Src Opassign => arg2 xs (\x y. Op t (MemOp Update) [x; Op None (IntOp (Const 0)) []; y])
    | Src Opref => Op t (MemOp Ref) xs
    | Src ConfigGC => Op t (MemOp ConfigGC) xs
    | Src Equality => Op t (BlockOp Equal) xs
    | Src PolyCompare => Op t (BlockOp closLang$PolyCompare) xs
    | Src PtrEq => Op t (BlockOp PtrEqual) xs
    | Src (FFI n) => Op t (FFI n) xs
    | Src ListAppend => Op t (BlockOp ListAppend) xs
    | Src Vlength => Op t (BlockOp LengthBlock) xs
    | Src Alength => Op t (MemOp Length) xs
    | Src Implode => Op t (MemOp FromListByte) xs
    | Src Explode => Op t (MemOp ToListByte) xs
    | Src Strlen => Op t (MemOp LengthByteVec) xs
    | Src Strcat => Op t (MemOp ConcatByteVec) xs
    | Src CopyVecVec => Let t xs (CopyWord_checked t F T)
    | Src CopyVecArr => Let t xs (CopyWord_checked t F F)
    | Src CopyArrVec => Let t xs (CopyWord_checked t T T)
    | Src CopyArrArr => Let t xs (CopyWord_checked t T F)
    | Src CopyStrStr => Let t xs (CopyByteStr t)
    | Src CopyStrAw8 => Let t xs (CopyByteAw8 t)
    | Src CopyAw8Str => Let t xs (CopyByteStr t)
    | Src CopyAw8Aw8 => Let t xs (CopyByteAw8 t)
    | Src XorAw8Str_unsafe => Op t (MemOp XorByte) xs
    | Src VfromList => Op t (BlockOp (FromList 0)) xs
    | Src (Test test test_ty) =>
         (case test_ty of
          | BoolT     => Op t (BlockOp (BoolTest test)) xs
          | CharT     => Op t (WordOp (WordTest W8 test)) xs
          | WordT W8  => Op t (WordOp (WordTest W8 test)) xs
          | IntT      => (case test of
                          | Compare Lt  => Op t (IntOp Less) xs
                          | Compare Leq => Op t (IntOp LessEq) xs
                          | Compare Gt  => Op t (IntOp Greater) xs
                          | Compare Geq => Op t (IntOp GreaterEq) xs
                          | _           => Op t (BlockOp Equal) xs)
          | Float64T  => (case test of
                          | Compare Lt  => Op t (WordOp (FP_cmp FP_Less)) xs
                          | Compare Leq => Op t (WordOp (FP_cmp FP_LessEqual)) xs
                          | Compare Gt  => Op t (WordOp (FP_cmp FP_Greater)) xs
                          | Compare Geq => Op t (WordOp (FP_cmp FP_GreaterEqual)) xs
                          | _           => Op t (WordOp (FP_cmp FP_Equal)) xs)
          | StrT      => (case test of
                          | Compare opb    => Op t (MemOp (StringCmp F opb)) xs
                          | AltCompare opb => Op t (MemOp (StringCmp T opb)) xs
                          | _              => Op t (BlockOp Equal) xs)
          | _         => Op t (BlockOp Equal) xs)
    | Src Aw8length => Op t (MemOp LengthByte) xs
    | Src AallocFixed => Op t (MemOp Ref) xs
    | Src Aalloc => Let t xs (If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) []; Var t 1])
                               (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) []))
                               (Op t (MemOp RefArray) [Var t 0; Var t 1]))
    | Src Aw8alloc => Let t xs (If t (Op t (IntOp Less) [Op t (IntOp (Const 0)) []; Var t 1])
                                 (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) []))
                                 (Op t (MemOp (RefByte F)) [Var t 0; Var t 1]))
    | Src Vsub => Let t xs (If t (Op t (BlockOp BoundsCheckBlock) [Var t 0; Var t 1])
                             (Op t (MemOp El) [Var t 0; Var t 1])
                             (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
    | Src Vsub_unsafe => Op t (MemOp El) xs
    | Src Asub => Let t xs (If t (Op t (MemOp BoundsCheckArray) [Var t 0; Var t 1])
                             (Op t (MemOp El) [Var t 0; Var t 1])
                             (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
    | Src Asub_unsafe => Op t (MemOp El) xs
    | Src Aupdate => Let t xs (If t (Op t (MemOp BoundsCheckArray) [Var t 1; Var t 2])
                                (Op t (MemOp Update) [Var t 0; Var t 1; Var t 2])
                                (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
    | Src Aupdate_unsafe => Op t (MemOp Update) xs
    | Src Aw8ScanEq => compile_scan t F xs
    | Src Aw8ScanNeq => compile_scan t T xs
    | Src StrScanEq => compile_scan t F xs
    | Src StrScanNeq => compile_scan t T xs
    | Src Aw8sub => Let t xs (If t (Op t (MemOp (BoundsCheckByte F)) [Var t 0; Var t 1])
                               (Op t (MemOp DerefByte) [Var t 0; Var t 1])
                               (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
    | Src Aw8sub_unsafe => Op t (MemOp DerefByte) xs
    | Src Aw8update => Let t xs (If t (Op t (MemOp (BoundsCheckByte F)) [Var t 1; Var t 2])
                                  (Op t (MemOp UpdateByte) [Var t 0; Var t 1; Var t 2])
                                  (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
    | Src Aw8update_unsafe => Op t (MemOp UpdateByte) xs
    | Src Aw8subBit => Let t xs (If t (Op t (MemOp BoundsCheckBit) [Var t 0; Var t 1])
                                  (Op t (MemOp DerefBit) [Var t 0; Var t 1])
                                  (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
    | Src Aw8updateBit => Let t xs (If t (Op t (MemOp BoundsCheckBit) [Var t 1; Var t 2])
                                     (Op t (MemOp UpdateBit) [Var t 0; Var t 1; Var t 2])
                                     (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
    | Src Aw8subBit_unsafe => Op t (MemOp DerefBit) xs
    | Src Aw8updateBit_unsafe => Op t (MemOp UpdateBit) xs
    | Src Strsub => Let t xs (If t (Op t (MemOp (BoundsCheckByte F)) [Var t 0; Var t 1])
                               (Op t (MemOp DerefByteVec) [Var t 0; Var t 1])
                               (Raise t (Op t (BlockOp (Cons (runtime_exn_tag subscript_tag))) [])))
    | Src Strsub_unsafe => Op t (MemOp DerefByteVec) xs
    | Src Eval => Op t Install xs
    | Src (ThunkOp op) => Op t (ThunkOp op) xs
    | Src (Arith a ty) => compile_arith t a ty xs
    | Src (UnsafeIndexArith a) =>
        compile_unsafe_index t (\ys. compile_smallnum_const_arith t a ys) xs
    | Src (UnsafeIndexTest test) =>
        compile_unsafe_index t (\ys. compile_smallnum_test t test ys) xs
    | Src (FromTo (WordT W8) IntT) => arg1 xs (\x. x)
    | Src (FromTo (WordT W64) IntT) => Op t (WordOp WordToInt) xs
    | Src (FromTo IntT (WordT W8)) =>
        (* avoid the division when the int is already a byte *)
        Let t xs (If t (Op t (IntOp Less) [Op None (IntOp (Const 0)) []; Var t 0])
                   (Op t (IntOp Mod) [Op None (IntOp (Const 256)) []; Var t 0])
                   (If t (Op t (IntOp Less) [Op None (IntOp (Const 256)) []; Var t 0])
                     (Var t 0)
                     (Op t (IntOp Mod) [Op None (IntOp (Const 256)) []; Var t 0])))
    | Src (FromTo IntT (WordT W64)) => Op t (WordOp WordFromInt) xs
    | Src (FromTo IntT CharT) => Let t xs (If t (Op t (IntOp Less) [Op None (IntOp (Const 0)) []; Var t 0])
                        (Raise t (Op t (BlockOp (Cons (runtime_exn_tag chr_tag))) []))
                        (If t (Op t (IntOp Less) [Var t 0; Op None (IntOp (Const 255)) []])
                          (Raise t (Op t (BlockOp (Cons (runtime_exn_tag chr_tag))) []))
                          (Var t 0)))
    | Src (FromTo Float64T (WordT W64)) => Let None xs (Var None 0)
    | Src (FromTo (WordT W64) Float64T) => Let None xs (Var None 0)
    | Src _ => Let None xs (Var None 0)
End

Definition join_strings_def:
  join_strings (x:mlstring$mlstring) y =
    if mlstring$strlen x = 0 then y
    else mlstring$concat [x; implode "_"; y]
End

Definition dest_nop_def:
  dest_nop op e =
    if op = Src (FromTo IntT (WordT W8)) then
      (case e of
       | [App _ op1 [x]] => (if op1 = Src (FromTo CharT IntT) then SOME x else NONE)
       | _ => NONE)
    else if op = Src (FromTo IntT CharT) then
      (case e of
       | [App _ op1 [x]] => (if op1 = Src (FromTo (WordT W8) IntT) then SOME x else NONE)
       | _ => NONE)
    else NONE
End

Theorem dest_nop_thm:
  dest_nop op es = SOME x ⇔
    (∃t. op = Src (FromTo IntT (WordT W8)) ∧ es = [App t (Src (FromTo CharT IntT)) [x]]) ∨
    (∃t. op = Src (FromTo IntT CharT) ∧ es = [App t (Src (FromTo (WordT W8) IntT)) [x]])
Proof
  Cases_on `op` \\ gvs [dest_nop_def]
  \\ fs [dest_nop_def] \\ every_case_tac \\ fs []
QED

Definition dest_Constant_def:
  dest_Constant (Op t (BlockOp (Constant c)) []) = SOME c ∧
  dest_Constant (Op t (IntOp (Const i)) []) = SOME (ConstInt i) ∧
  dest_Constant (Op t (BlockOp (Cons n)) []) = SOME (ConstCons n []) ∧
  dest_Constant _ = NONE
End

Theorem dest_Constant_pmatch:
  dest_Constant xs =
    pmatch xs of
    | Op t (BlockOp (Constant x)) [] => SOME x
    | Op t (IntOp (Const i)) [] => SOME (ConstInt i)
    | Op t (BlockOp (Cons n)) [] => SOME (ConstCons n [])
    | _ => NONE
Proof
  CONV_TAC(RAND_CONV patternMatchesLib.PMATCH_ELIM_CONV)
  \\ every_case_tac \\ fs [dest_Constant_def]
QED

Definition dest_Constants_def:
  dest_Constants [] = SOME [] ∧
  dest_Constants (c::cs) =
    case dest_Constant c of
    | NONE => NONE
    | SOME x => case dest_Constants cs of
                | NONE => NONE
                | SOME xs => SOME (x::xs)
End

Definition SmartCons_def:
  SmartCons t tag xs =
    if NULL xs then Op t (BlockOp (Cons tag)) [] else
    case dest_Constants xs of
    | NONE => Op t (BlockOp (Cons tag)) xs
    | SOME cs => Op t (BlockOp (Constant (ConstCons tag (REVERSE cs)))) []
End

Definition compile_def:
  (compile m [] = []) /\
  (compile m (x::y::xs) = compile m [x] ++ compile m (y::xs)) /\
  (compile m [flatLang$Raise t e] = [closLang$Raise t (HD (compile m [e]))]) /\
  (compile m [Lit t l] = [compile_lit t l]) /\
  (compile m [Var_local t v] = [Var t (findi (SOME v) m)]) /\
  (compile m [Con t n es] =
     let tag = (case n of SOME (t,ty) => encode_ctor_tag t ty | _ => 0) in
       [SmartCons t tag (compile m (REVERSE es))]) /\
  (compile m [App t op es] =
     case dest_nop op es of
     | SOME e => compile m [e]
     | NONE => [compile_op t op (compile m (REVERSE es))]) /\
  (compile m [Fun t v e] =
     [Fn t NONE NONE 1 (HD (compile (SOME v::m) [e]))]) /\
  (compile m [If t x1 x2 x3] =
     [If t (HD (compile m [x1]))
           (HD (compile m [x2]))
           (HD (compile m [x3]))]) /\
  (compile m [Let t vo e1 e2] =
     [Let t (compile m [e1]) (HD (compile (vo::m) [e2]))]) /\
  (compile m [Mat t e pes] = [Op t (IntOp (Const 0)) []]) /\
  (compile m [Handle t e pes] =
     case dest_pat pes of
     | SOME (v,h) => [Handle t (HD (compile m [e])) (HD (compile (SOME v::m) [h]))]
     | _ => compile m [e]) /\
  (compile m [Letrec t funs e] =
     let new_m = MAP (\n. SOME (FST n)) funs ++ m in
       [Letrec (MAP (\n. join_strings t (FST n)) funs) NONE NONE
          (MAP ( \ (f,v,x). (1, HD (compile (SOME v :: new_m) [x]))) funs)
          (HD (compile new_m [e]))]) /\
  (compile m [flatLang$Tick t e] =
     [closLang$Let t [HD (compile m [e])] (closLang$Tick t (Var t 0))])
Termination
  WF_REL_TAC `measure (list_size flatLang$exp_size o SND)` \\ rw []
  \\ gvs [dest_nop_thm, dest_pat_thm]
End

Definition compile_decs_def:
  compile_decs [] = [] /\
  compile_decs (e::xs) = compile [] [e] ++ compile_decs xs
End

Definition compile_prog_def:
  compile_prog xs =
    attach_interpreter (compile_decs xs)
End

Definition inc_compile_decs_def:
  inc_compile_decs decs =
    let xs = compile_decs decs ++ compile_decs [Con None NONE []] in
      (insert_interp xs,[])
End

Theorem LENGTH_compile:
  !m xs. LENGTH (compile m xs) = LENGTH xs
Proof
  ho_match_mp_tac compile_ind \\ fs [compile_def]
  \\ rw [] \\ every_case_tac \\ fs []
QED

Theorem compile_NOT_NIL[simp]:
  compile m (x::xs) <> []
Proof
  rewrite_tac [GSYM LENGTH_NIL,LENGTH_compile] \\ fs []
QED

Theorem HD_compile[simp]:
  [HD (compile m [x])] = compile m [x]
Proof
  qspecl_then [`m`,`[x]`] mp_tac (SIMP_RULE std_ss [] LENGTH_compile)
  \\ Cases_on `compile m [x]` \\ fs []
QED
