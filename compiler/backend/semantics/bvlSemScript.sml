(*
  The formal semantics of BVL
*)
Theory bvlSem
Ancestors
  bvl closSem
  clos_to_bvl (* for closure_tag and num_added_globals *)
Libs
  preamble

val _ = Parse.hide "str";

(* --- Semantics of BVL --- *)

Datatype:
  ref = ValueArray ('a list)
      | ByteArray bool (word8 list)
               (* T = compare-by-contents, immutable
                  F = compare-by-pointer, mutable *)
               (* in closLang all are ByteArray F,
                  ByteArray T introduced in BVL to implement ByteVector *)
      | Thunk thunk_mode 'a
      | MutBlock num bool ('a list) 'a ('a list)
End

(* these parts are shared by bytecode and, if bytecode is to be supported, need
   to move to a common ancestor *)

Datatype:
  v =
    Number int          (* integer *)
  | Word64 word64       (* 64-bit word *)
  | Block num (v list)  (* cons block: tag and payload *)
  | CodePtr num         (* code pointer *)
  | RefPtr bool num     (* pointer to ref cell, bool is T if Eq test is allows *)
End

Definition Boolv_def:
  Boolv b = bvlSem$Block (bool_to_tag b) []
End

Definition Unit_def:
  Unit = bvlSem$Block (tuple_tag) []
End

(* -- *)

Datatype:
  state =
    <| globals : (bvlSem$v option) list
     ; refs    : num |-> bvlSem$v ref
     ; clock   : num
     ; compile : 'c -> (num # num # bvl$exp # metadata) list -> (mlstring # word64 list # 'c) option
     ; compile_oracle : num -> 'c # (num # num # bvl$exp # metadata) list
     ; code    : (num # bvl$exp # metadata) num_map
     ; ffi     : 'ffi ffi_state
     ; ptr_eq_oracle : num -> num -> bool |>
End

Definition v_to_list_def:
  (v_to_list (Block tag []) =
     if tag = nil_tag then SOME [] else NONE) ∧
  (v_to_list (Block tag [h;bt]) =
     if tag = cons_tag then
       (case v_to_list bt of
        | SOME t => SOME (h::t)
        | _ => NONE )
     else NONE) ∧
  (v_to_list _ = NONE)
End

Definition list_to_v_def:
  list_to_v [] = Block nil_tag [] /\
  list_to_v (v::vs) = Block cons_tag [v; list_to_v vs]
End

Definition isClos_def:
  isClos t1 l1 = (((t1 = closure_tag) \/ (t1 = partial_app_tag)) /\ l1 <> [])
End

Definition do_cmp_def[simp]:
  (do_cmp _ (CodePtr _) _ = Cmp_type_error) ∧
  (do_cmp _ _ (CodePtr _) = Cmp_type_error) ∧
  (do_cmp _ (Number n1) (Number n2) = Cmp_val (compare_int n1 n2)) ∧
  (do_cmp _ (Number _) _ = Cmp_type_error) ∧
  (do_cmp _ _ (Number _) = Cmp_type_error) ∧
  (do_cmp _ (Word64 w1) (Word64 w2) = Cmp_val (compare_int (&w2n w1) (&w2n w2))) ∧
  (do_cmp _ (Word64 _) _ = Cmp_type_error) ∧
  (do_cmp _ _ (Word64 _) = Cmp_type_error) ∧
  (do_cmp refs (RefPtr b1 n1) (RefPtr b2 n2) =
    if b1 ∧ b2 then
      (case (FLOOKUP refs n1, FLOOKUP refs n2) of
         (SOME (ByteArray T bs1), SOME (ByteArray T bs2)) =>
           compare_lit (StrLit (bytes_to_mlstring bs1)) (StrLit (bytes_to_mlstring bs2))
       | (SOME (ByteArray T bs1), _) => Cmp_type_error
       | (_, SOME (ByteArray T bs2)) => Cmp_type_error
       | _ => Cmp_val (if n1 = n2 then 0 else 1))
    else Cmp_type_error) ∧
  (do_cmp _ (RefPtr _ _) _ = Cmp_type_error) ∧
  (do_cmp _ _ (RefPtr _ _) = Cmp_type_error) ∧
  (do_cmp refs (Block t1 l1) (Block t2 l2) =
    if isClos t1 l1 ∨ isClos t2 l2 then
      if isClos t1 l1 ∧ isClos t2 l2 then Cmp_val 0 else Cmp_type_error
    else if t1 = t2 ∧ LENGTH l1 = LENGTH l2 then do_cmp_list refs l1 l2
    else if is_exn_tag t1 then Cmp_val 1
    else if t1 = t2 then Cmp_val (compare_int (&LENGTH l1) (&LENGTH l2))
    else if NULL l1 ∧ ¬NULL l2 then Cmp_val (-1)
    else if ¬NULL l1 ∧ NULL l2 then Cmp_val 1
    else Cmp_val (compare_int (&t1) (&t2))) ∧
  (do_cmp_list _ [] [] = Cmp_val 0) ∧
  (do_cmp_list _ [] (_::ys) = Cmp_val (-1)) ∧
  (do_cmp_list _ (_::xs) [] = Cmp_val 1) ∧
  (do_cmp_list refs (v1::vs1) (v2::vs2) =
    case do_cmp refs v1 v2 of
      Cmp_val n => if n = 0 then do_cmp_list refs vs1 vs2 else Cmp_val n
    | bad => bad)
End

Overload Error[local] = ``(Rerr(Rabort Rtype_error)):(bvlSem$v#('c,'ffi) bvlSem$state, bvlSem$v raised)result``

Definition v_to_mlstring_def:
  v_to_mlstring refs lv =
    case lv of
    | RefPtr _ p =>
        (case FLOOKUP refs p of
         | SOME (ByteArray T bs) => SOME (bytes_to_mlstring bs)
         | _ => NONE)
    | _ => NONE
End

Definition v_to_words_def:
  v_to_words lv = some ns. v_to_list lv = SOME (MAP Word64 ns)
End

val s = ``(s:('c,'ffi) bvlSem$state)``

Definition do_install_def:
  do_install vs ^s =
      (case vs of
       | [v1;v2] =>
           (case (v_to_mlstring s.refs v1, v_to_words v2) of
            | (SOME bytes, SOME data) =>
               let (cfg,progs) = s.compile_oracle 0 in
               let new_oracle = shift_seq 1 s.compile_oracle in
                (if DISJOINT (domain s.code) (set (MAP FST progs)) /\
                    ALL_DISTINCT (MAP FST progs) then
                 (case s.compile cfg progs, progs of
                  | SOME (bytes',data',cfg'), (k,_)::_ =>
                      if bytes = bytes' ∧ data = data' ∧ FST(new_oracle 0) = cfg' then
                        let s' =
                          s with <|
                             code := union s.code (fromAList progs)
                           ; compile_oracle := new_oracle
                           ; ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle |>
                        in
                          Rval (CodePtr k, s')
                      else Rerr(Rabort Rtype_error)
                  | _ => Rerr(Rabort Rtype_error))
                  else Rerr(Rabort Rtype_error))
            | _ => Rerr(Rabort Rtype_error))
       | _ => Rerr(Rabort Rtype_error))
End

Definition do_part_def:
  do_part m (Int i) refs = (Number i, refs) ∧
  do_part m (W64 w) refs = (Word64 w, refs) ∧
  do_part m (Con t ns) refs = (Block t (MAP m ns), refs) ∧
  do_part m (Str t) refs =
    let ptr = (LEAST ptr. ¬(ptr IN FDOM refs)) in
    let bytes = MAP (n2w o ORD) (mlstring$explode t) in
      (RefPtr T ptr, refs |+ (ptr,(ByteArray T bytes):v ref))
End

Definition do_build_def:
  do_build m i [] refs = (m (i-1), refs) ∧
  do_build m i (p::rest) refs =
    let (x,refs1) = do_part m p refs in
      do_build ((i =+ x) m) (i+1) rest refs1
End

Definition do_build_const_def:
  do_build_const xs refs = do_build (λx. Number 0) 0 xs refs
End
(* same as closSem$do_int_app *)
(* a list also bounds indices up to three times its length *)
Definition smallnum_witness_length_def:
  smallnum_witness_length refs (Block tag xs) =
    (if tag = 0 then
       SOME (MAX (256 * LENGTH xs)
                 (case v_to_list (Block tag xs) of
                  | SOME vs => 3 * LENGTH vs
                  | NONE => 0))
     else NONE) /\
  smallnum_witness_length refs (RefPtr _ ptr) =
    (case FLOOKUP refs ptr of
       SOME (ValueArray xs) => SOME (256 * LENGTH xs)
     | SOME (ByteArray _ xs) => SOME (32 * LENGTH xs)
     | _ => NONE) /\
  smallnum_witness_length refs v = NONE
End

Definition do_int_app_def:
  do_int_app (Const n) [] = SOME (Number n) /\
  do_int_app (Add) [Number n1;Number n2] = SOME (Number (n1 + n2)) /\
  do_int_app (Sub) [Number n1;Number n2] = SOME (Number (n1 - n2)) /\
  do_int_app (Mult) [Number n1;Number n2] = SOME (Number (n1 * n2)) /\
  do_int_app (Div) [Number n1;Number n2] =
      (if n2 = 0 then NONE else SOME (Number (n1 / n2))) /\
  do_int_app (Mod) [Number n1;Number n2] =
      (if n2 = 0 then NONE else SOME (Number (n1 % n2))) /\
  do_int_app (Less) [Number n1;Number n2] = SOME (Boolv (n1 < n2)) /\
  do_int_app (LessEq) [Number n1;Number n2] = SOME (Boolv (n1 <= n2)) /\
  do_int_app (Greater) [Number n1;Number n2] = SOME (Boolv (n1 > n2)) /\
  do_int_app (GreaterEq) [Number n1;Number n2] = SOME (Boolv (n1 >= n2)) /\
  do_int_app (IntEq) [Number n1;Number n2] = SOME (Boolv (n1 = n2)) /\
  do_int_app (Smallnum op) [Number i; Number j] =
    OPTION_MAP (\r. case r of INL n => Number n | INR b => Boolv b)
      (backendProps$bounded_smallnum_app NONE op i j) /\
  do_int_app IntAnd [Number n1;Number n2] = SOME (Number (int_and n1 n2)) /\
  do_int_app IntOr [Number n1;Number n2] = SOME (Number (int_or n1 n2)) /\
  do_int_app IntXor [Number n1;Number n2] = SOME (Number (int_xor n1 n2)) /\
  do_int_app IntShift [Number n1;Number n2] = SOME (Number (int_shift n1 n2)) /\
  do_int_app (SmallLsl k) [Number n] =
    (if semanticPrimitives$index_in_bounds NONE n /\
        semanticPrimitives$index_in_bounds NONE (n * 2 ** k)
     then SOME (Number (n * 2 ** k)) else NONE) /\
  do_int_app (SmallAsr k) [Number n] =
    (if semanticPrimitives$index_in_bounds NONE n /\
        semanticPrimitives$index_in_bounds NONE (n / 2 ** k)
     then SOME (Number (n / 2 ** k)) else NONE) /\
  do_int_app (op:closLang$int_op) (vs:bvlSem$v list) = NONE
End

Theorem do_int_app_eq_some:
  (!n. do_int_app (Const n) vs = SOME res ==>
    vs = [] /\ res = Number n) /\
  (do_int_app (Add) vs = SOME res ==>
    ?n1 n2. vs = [Number n1;Number n2] /\ res = Number (n1 + n2)) /\
  (do_int_app (Sub) vs = SOME res ==>
    ?n1 n2. vs = [Number n1;Number n2] /\ res = Number (n1 - n2)) /\
  (do_int_app (Mult) vs = SOME res ==>
    ?n1 n2. vs = [Number n1;Number n2] /\ res = Number (n1 * n2)) /\
  (do_int_app (Div) vs = SOME res ==>
    ?n1 n2. vs = [Number n1;Number n2] /\ n2 ≠ 0 ∧ res = Number (n1 / n2)) /\
  (do_int_app (Mod) vs = SOME res ==>
    ?n1 n2. vs = [Number n1;Number n2] /\ n2 ≠ 0 ∧ res = Number (n1 % n2)) /\
  (do_int_app (Less) vs = SOME res ==>
    ?n1 n2. vs = [Number n1;Number n2] /\ res = Boolv (n1 < n2)) /\
  (do_int_app (LessEq) vs = SOME res ==>
    ?n1 n2. vs = [Number n1;Number n2] /\ res = Boolv (n1 <= n2)) /\
  (do_int_app (Greater) vs = SOME res ==>
    ?n1 n2. vs = [Number n1;Number n2] /\ res = Boolv (n1 > n2)) /\
  (do_int_app (IntEq) vs = SOME res ==>
    ?n1 n2. vs = [Number n1;Number n2] /\ res = Boolv (n1 = n2)) /\
  (do_int_app (GreaterEq) vs = SOME res ==>
    ?n1 n2. vs = [Number n1;Number n2] /\ res = Boolv (n1 >= n2))
Proof
  simp [oneline do_int_app_def] \\ rpt CASE_TAC \\ rw []
QED

(* same as closSem$do_word_app *)
Definition do_word_app_def:
  (do_word_app (WordOpw W8 opw) [Number n1; Number n2] =
       (case some (w1:word8,w2:word8). n1 = &(w2n w1) ∧ n2 = &(w2n w2) of
        | NONE => NONE
        | SOME (w1,w2) => SOME (Number &(w2n (opw_lookup opw w1 w2))))) /\
  do_word_app (WordOpw W64 opw) [Word64 w1; Word64 w2] =
        SOME (Word64 (opw_lookup opw w1 w2)) /\
  do_word_app (WordTest W8 test) [Number n1; Number n2] =
       (if 0 ≤ n1 ∧ n1 < 256 ∧ 0 ≤ n2 ∧ n2 < 256 then
          (case test of
           | Equal       => SOME (Boolv (n1 = n2))
           | Compare cmp => SOME (Boolv (int_cmp cmp n1 n2))
           | _           => NONE)
        else NONE) /\
  do_word_app (WordTest W64 Equal) [Word64 w1; Word64 w2] =
       SOME (Boolv (w1 = w2)) /\
  do_word_app (WordShift W8 sh n) [Number i] =
       (case some (w:word8). i = &(w2n w) of
        | NONE => NONE
        | SOME w => SOME (Number &(w2n (shift_lookup sh w n)))) /\
  do_word_app (WordShift W64 sh n) [Word64 w] =
       SOME (Word64 (shift_lookup sh w n)) /\
  do_word_app (WordShiftVar W8 sh) [Number i; Number n] =
       (case some (w:word8,count:word8). i = &(w2n w) /\ n = &(w2n count) of
        | NONE => NONE
        | SOME (w,count) => SOME (Number &(w2n (shift_lookup sh w (w2n count))))) /\
  do_word_app (WordShiftVar W64 sh) [Word64 w; Word64 count] =
       SOME (Word64 (shift_lookup sh w (w2n count))) /\
  do_word_app (WordFromInt) [Number i] =
       SOME (Word64 (i2w i)) /\
  do_word_app WordToInt [Word64 w] =
       SOME (Number (&(w2n w))) /\
  do_word_app (WordFromWord T) [Word64 w] =
       SOME (Number (&(w2n ((w2w:word64->word8) w)))) /\
  do_word_app (WordFromWord F) [Number n] =
       (case some (w:word8). n = &(w2n w) of
        | NONE => NONE
        | SOME w => SOME (Word64 (w2w w))) /\
  do_word_app (FP_top t_op) ws =
        (case ws of
         | [Word64 w1; Word64 w2; Word64 w3] =>
             (SOME (Word64 (fp_top_comp t_op w1 w2 w3)))
         | _ => NONE) /\
  do_word_app (FP_bop bop) ws =
        (case ws of
         | [Word64 w1; Word64 w2] => (SOME (Word64 (fp_bop_comp bop w1 w2)))
         | _ => NONE) /\
  do_word_app (FP_uop uop) ws =
        (case ws of
         | [Word64 w] => (SOME (Word64 (fp_uop_comp uop w)))
         | _ => NONE) /\
  do_word_app (FP_cmp cmp) ws =
        (case ws of
         | [Word64 w1; Word64 w2] => (SOME (Boolv (fp_cmp_comp cmp w1 w2)))
         | _ => NONE) /\
  do_word_app (op:closLang$word_op) (vs:bvlSem$v list) = NONE
End

Datatype:
  dest_thunk_ret
    = BadRef
    | NotThunk
    | IsThunk thunk_mode v
End

Definition dest_thunk_def:
  dest_thunk (RefPtr b ptr) refs =
    (case FLOOKUP refs ptr of
     | NONE => BadRef
     | SOME (Thunk Evaluated v) =>
         if b then BadRef else IsThunk Evaluated v
     | SOME (Thunk NotEvaluated v) =>
         if b then BadRef else IsThunk NotEvaluated v
     | SOME _ => NotThunk) ∧
  dest_thunk _ refs = NotThunk
End

Definition bad_thunk_update_def:
  bad_thunk_update m v refs ⇔
    m = Evaluated ∧ dest_thunk v refs ≠ NotThunk
End

(* same as closSem$do_app, except:
    - LengthByteVec and DerefByteVec are removed
    - FromListByte, ToListByte, String, ConcatByteVec, and
      CopyByte work on ByteArrays rather than ByteVectors
    - Build now has full semantics, i.e. can handle all cases
    - Label is added *)

Definition do_app_def:
  do_app op vs ^s =
    case (op,vs) of
    | (GlobOp (Global n),[]) =>
        (case get_global n s.globals of
         | SOME (SOME v) => Rval (v,s)
         | _ => Error)
    | (GlobOp (Global _),[Number i]) =>
        (if i < 0 then Error else
         case get_global (Num i + num_added_globals) s.globals of
         | SOME (SOME v) => Rval (v,s)
         | _ => Error)
    | (GlobOp (SetGlobal n),[v]) =>
        (case get_global n s.globals of
         | SOME _ => Rval (Unit,
             s with globals := (LUPDATE (SOME v) n s.globals))
         | _ => Error)
    | (GlobOp AllocGlobal,[Number i]) =>
        (if i < 0 then Error
         else Rval (Unit, s with globals := s.globals ++ REPLICATE (Num i) NONE))
    | (Install,vs) => do_install vs s
    | (BlockOp (Cons tag),xs) => Rval (Block tag xs, s)
    | (BlockOp (BoolTest test),[v1;v2]) =>
        (if (v1 ≠ Boolv T ∧ v1 ≠ Boolv F) then Error else
         if (v2 ≠ Boolv T ∧ v2 ≠ Boolv F) then Error else
           Rval (Boolv (v1 = v2), s))
    | (BlockOp BoolNot,[v1]) =>
        (if v1 = Boolv T then Rval (Boolv F, s) else
         if v1 = Boolv F then Rval (Boolv T, s) else Error)
    | (BlockOp (Build parts),[]) =>
        (let (v,rs) = do_build_const parts s.refs in Rval (v, s with refs := rs))
    | (BlockOp (ConsExtend tag),Block _ xs'::Number lower::Number len::Number tot::xs) =>
        if lower < 0 ∨ len < 0 ∨ lower + len > &LENGTH xs' ∨
           tot = 0 ∨ tot ≠ &LENGTH xs + len then
          Error
        else
          Rval (Block tag (xs++TAKE (Num len) (DROP (Num lower) xs')), s)
    | (BlockOp (ConsExtend tag),_) => Error
    | (MemOp El,[Block tag xs; Number i]) =>
        if 0 ≤ i ∧ Num i < LENGTH xs then Rval (EL (Num i) xs, s) else Error
    | (MemOp El,[RefPtr _ ptr; Number i]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ValueArray xs) =>
            (if 0 <= i /\ i < & (LENGTH xs)
             then Rval (EL (Num i) xs, s)
             else Error)
         | _ => Error)
    | (BlockOp (ElemAt n),[Block tag xs]) =>
        if n < LENGTH xs then Rval (EL n xs, s) else Error
    | (BlockOp (ElemAt n),[RefPtr _ ptr]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ValueArray xs) =>
            (if n < LENGTH xs
             then Rval (EL n xs, s)
             else Error)
         | _ => Error)
    | (BlockOp ListAppend,[x1;x2]) =>
        (case (v_to_list x1, v_to_list x2) of
         | (SOME xs, SOME ys) => Rval (list_to_v (xs ++ ys),s)
         | _ => Error)
    | (BlockOp LengthBlock,[Block tag xs]) =>
        Rval (Number (&LENGTH xs), s)
    | (MemOp Length,[RefPtr _ ptr]) =>
        (case FLOOKUP s.refs ptr of
          | SOME (ValueArray xs) =>
              Rval (Number (&LENGTH xs), s)
          | _ => Error)
    | (MemOp LengthByte,[RefPtr _ ptr]) =>
        (case FLOOKUP s.refs ptr of
          | SOME (ByteArray _ xs) =>
              Rval (Number (&LENGTH xs), s)
          | _ => Error)
    | (MemOp (RefByte F),[Number i;Number b]) =>
         if 0 ≤ i ∧ (∃w:word8. b = & (w2n w)) then
           let ptr = (LEAST ptr. ¬(ptr IN FDOM s.refs)) in
             Rval (RefPtr T ptr, s with refs := s.refs |+
               (ptr,ByteArray F (REPLICATE (Num i) (i2w b))))
         else Error
    | (MemOp RefArray,[Number i;v]) =>
        if 0 ≤ i then
          let ptr = (LEAST ptr. ¬(ptr IN FDOM s.refs)) in
            Rval (RefPtr T ptr, s with refs := s.refs |+
              (ptr,ValueArray (REPLICATE (Num i) v)))
         else Error
    | (MemOp (ScanByte neq),[Number start; Number end; Number b; RefPtr _ ptr]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray _ ws) =>
             if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws ∧
                0 ≤ b ∧ b < 256 then
               Rval (Number (&(if Num end ≤ Num start then Num end else Num start +
                 LENGTH (FST (SPLITP (\w. (w = i2w b) ⇔ ¬neq)
                   (DROP (Num start) (TAKE (Num end) ws)))))),s)
             else Error
         | _ => Error)
    | (MemOp DerefByte,[RefPtr _ ptr; Number i]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray _ ws) =>
            (if 0 ≤ i ∧ i < &LENGTH ws
             then Rval (Number (& (w2n (EL (Num i) ws))),s)
             else Error)
         | _ => Error)
    | (MemOp UpdateByte,[RefPtr _ ptr; Number i; Number b]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray f bs) =>
            (if 0 ≤ i ∧ i < &LENGTH bs ∧ (∃w:word8. b = & (w2n w))
             then
               Rval (Unit, s with refs := s.refs |+
                 (ptr, ByteArray f (LUPDATE (i2w b) (Num i) bs)))
             else Error)
         | _ => Error)
    | (MemOp DerefBit,[RefPtr _ ptr; Number i]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray _ ws) =>
            (if 0 ≤ i ∧ i < 8 * &LENGTH ws
             then Rval (Boolv ((EL (Num i DIV 8) ws) ' (Num i MOD 8)),s)
             else Error)
         | _ => Error)
    | (MemOp UpdateBit,[RefPtr _ ptr; Number i; v]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray f bs) =>
            (if 0 ≤ i ∧ i < 8 * &LENGTH bs ∧ (v = Boolv T ∨ v = Boolv F)
             then
               Rval (Unit, s with refs := s.refs |+
                 (ptr, ByteArray f (LUPDATE (((Num i MOD 8) :+ (v = Boolv T))
                                             (EL (Num i DIV 8) bs))
                                            (Num i DIV 8) bs)))
             else Error)
         | _ => Error)
    | (MemOp ConcatByteVec,[lv]) =>
         (case
            (some wss. ∃ps.
              v_to_list lv = SOME (MAP (RefPtr T) ps) ∧
              MAP (FLOOKUP s.refs) ps = MAP (SOME o ByteArray T) wss)
          of SOME wss =>
            let ptr = (LEAST ptr. ¬(ptr IN FDOM s.refs)) in
              Rval (RefPtr T ptr, s with refs := s.refs |+
                       (ptr,ByteArray T (FLAT wss)))
          | _ => Error)
    | (BlockOp (FromList n),[lv]) =>
        (case v_to_list lv of
         | SOME vs => Rval (Block n vs, s)
         | _ => Error)
    | (MemOp FromListByte,[lv]) =>
        (case some ns. v_to_list lv = SOME (MAP (Number o $&) ns) ∧ EVERY (λn. n < 256) ns of
          | SOME ns => let ptr = (LEAST ptr. ¬(ptr IN FDOM s.refs)) in
                         Rval (RefPtr T ptr, s with refs := s.refs |+
                           (ptr,ByteArray T (MAP n2w ns)))
          | NONE => Error)
    | (MemOp ToListByte,[RefPtr _ ptr]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray f bs) =>
            (Rval (list_to_v (MAP (\b. Number (& (w2n b))) bs), s))
         | _ => Error)
    | (MemOp (CopyWord F),[Block tag ws; Number srcoff; Number len; RefPtr _ dst; Number dstoff]) =>
        (case FLOOKUP s.refs dst of
         | SOME (ValueArray ds) =>
           (case copy_array (ws,srcoff) len (SOME(ds,dstoff)) of
            | SOME ds => Rval (Unit, s with refs := s.refs |+ (dst, ValueArray ds))
            | NONE => Error)
         | _ => Error)
    | (MemOp (CopyWord F),[RefPtr _ src; Number srcoff; Number len; RefPtr _ dst; Number dstoff]) =>
        (case (FLOOKUP s.refs src, FLOOKUP s.refs dst) of
         | (SOME (ValueArray ws), SOME (ValueArray ds)) =>
           (case copy_array (ws,srcoff) len (SOME(ds,dstoff)) of
            | SOME ds => Rval (Unit, s with refs := s.refs |+ (dst, ValueArray ds))
            | NONE => Error)
         | _ => Error)
    | (MemOp (CopyWord T),[Block tag ws; Number srcoff; Number len]) =>
        (case copy_array (ws,srcoff) len NONE of
         | SOME ds => Rval (Block 0 ds, s)
         | NONE => Error)
    | (MemOp (CopyWord T),[RefPtr _ src; Number srcoff; Number len]) =>
        (case FLOOKUP s.refs src of
         | SOME (ValueArray ws) =>
           (case copy_array (ws,srcoff) len NONE of
            | SOME ds => Rval (Block 0 ds, s)
            | NONE => Error)
         | _ => Error)
    | (MemOp (CopyByte F),[RefPtr _ src; Number srcoff; Number len; RefPtr _ dst; Number dstoff]) =>
        (case (FLOOKUP s.refs src, FLOOKUP s.refs dst) of
         | (SOME (ByteArray _ ws), SOME (ByteArray fl ds)) =>
           (case copy_array (ws,srcoff) len (SOME(ds,dstoff)) of
            | SOME ds => Rval (Unit, s with refs := s.refs |+ (dst, ByteArray fl ds))
            | NONE => Error)
         | _ => Error)
    | (MemOp (CopyByte T),[RefPtr _ src; Number srcoff; Number len]) =>
       (case (FLOOKUP s.refs src) of
        | SOME (ByteArray _ ws) =>
           (case copy_array (ws,srcoff) len NONE of
            | SOME ds =>
              let ptr = (LEAST ptr. ~(ptr IN FDOM s.refs)) in
              Rval (RefPtr T ptr, s with
                    refs := s.refs |+ (ptr, ByteArray T ds))
            | _ => Error)
        | _ => Error)
    | (MemOp XorByte,[RefPtr _ dst; RefPtr _ src]) =>
        (case (FLOOKUP s.refs src, FLOOKUP s.refs dst) of
         | (SOME (ByteArray _ ws), SOME (ByteArray fl ds)) =>
           (case xor_bytes ws ds of
            | SOME ds1 => Rval (Unit, s with refs := s.refs |+ (dst, ByteArray fl ds1))
            | NONE => Error)
         | _ => Error)
    | (MemOp (StringCmp test),[RefPtr _ s1; RefPtr _ s2]) =>
        (case (FLOOKUP s.refs s1, FLOOKUP s.refs s2) of
         | (SOME (ByteArray f1 ws1), SOME (ByteArray f2 ws2)) =>
             if test = Equal ∧ ¬(f1 ∧ f2) then Error else
             (let s1 = implode (MAP (CHR o w2n) ws1) in
              let s2 = implode (MAP (CHR o w2n) ws2) in
                Rval (Boolv (backendProps$str_test test s1 s2), s))
         | _ => Error)
    | (BlockOp (TagEq n),[Block tag xs]) =>
        Rval (Boolv (tag = n), s)
    | (BlockOp (LenEq l),[Block tag xs]) =>
        Rval (Boolv (LENGTH xs = l),s)
    | (BlockOp (TagLenEq n l),[Block tag xs]) =>
        Rval (Boolv (tag = n ∧ LENGTH xs = l),s)
    | (BlockOp (EqualConst p),[x1]) =>
        (case p of
         | Int i => (case x1 of Number j => Rval (Boolv (i = j), s) | _ => Error)
         | W64 i => (case x1 of Word64 j => Rval (Boolv (i = j), s) | _ => Error)
         | Str i => (case x1 of RefPtr _ p =>
                       (case FLOOKUP s.refs p of SOME (ByteArray T j) =>
                          Rval (Boolv (j = MAP (n2w ∘ ORD) (explode i)), s)
                        | _ => Error)
                     | _ => Error)
         | _ => Error)
    | (BlockOp PolyCompare,[x1;x2]) =>
        (case do_cmp s.refs x1 x2 of
         | Cmp_val n => Rval (Number n, s)
         | _ => Error)
    | (BlockOp Equal,[x1;x2]) =>
        (case do_cmp s.refs x1 x2 of
         | Cmp_val n => Rval (Boolv (n = 0), s)
         | _ => Error)
    | (BlockOp PtrEqual,[x1;x2]) =>
        (case do_cmp s.refs x1 x2 of
         | Cmp_val n =>
             Rval (Boolv (n = 0 ∧ s.ptr_eq_oracle 0 0),
                   s with ptr_eq_oracle :=
                     (0 =+ shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle)
         | _ => Error)
    | (MemOp Ref,xs) =>
        let ptr = (LEAST ptr. ~(ptr IN FDOM s.refs)) in
          Rval (RefPtr T ptr, s with refs := s.refs |+ (ptr,ValueArray xs))
    | (MemOp Update,[RefPtr _ ptr; Number i; x]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ValueArray xs) =>
            (if 0 <= i /\ i < & (LENGTH xs)
             then Rval (Unit, s with refs := s.refs |+
                              (ptr,ValueArray (LUPDATE x (Num i) xs)))
             else Error)
         | _ => Error)
    | (Label n,[]) =>
        if n IN domain s.code then Rval (CodePtr n, s) else Error
    | (IntOp (Smallnum smallop), [Number i; Number j; witness]) =>
        (case smallnum_witness_length s.refs witness of
           NONE => Error
         | SOME len =>
             case backendProps$bounded_smallnum_app (SOME len) smallop i j of
               NONE => Error
             | SOME (INL n) => Rval (Number n,s)
             | SOME (INR b) => Rval (Boolv b,s))
    | (IntOp intop, vs) =>
        (case do_int_app intop vs of
        | SOME res => Rval (res ,s)
        | _ => Error)
    | (WordOp wordop, vs) =>
        (case do_word_app wordop vs of
        | SOME res => Rval (res ,s)
        | _ => Error)
    | (FFI n, [RefPtr _ cptr; RefPtr _ ptr]) =>
        (case (FLOOKUP s.refs cptr, FLOOKUP s.refs ptr) of
         | SOME (ByteArray T cws), SOME (ByteArray F ws) =>
           (case call_FFI s.ffi (ExtCall n) cws ws of
            | FFI_return ffi' ws' =>
                Rval (Unit,
                      s with <| refs := s.refs |+ (ptr,ByteArray F ws')
                              ; ffi   := ffi'|>)
            | FFI_final outcome =>
                Rerr (Rabort (Rffi_error outcome)))
         | _ => Error)
    | (BlockOp BoundsCheckBlock,xs) =>
        (case xs of
         | [Block tag ys; Number i] =>
               Rval (Boolv (0 <= i /\ i < & LENGTH ys),s)
         | _ => Error)
    | (MemOp (BoundsCheckByte loose),xs) =>
        (case xs of
         | [RefPtr _ ptr; Number i] =>
          (case FLOOKUP s.refs ptr of
           | SOME (ByteArray _ ws) =>
               Rval (Boolv (0 <= i /\ (if loose then $<= else $<) i (& LENGTH ws)),s)
           | _ => Error)
         | _ => Error)
    | (MemOp BoundsCheckBit,xs) =>
        (case xs of
         | [RefPtr _ ptr; Number i] =>
          (case FLOOKUP s.refs ptr of
           | SOME (ByteArray _ ws) =>
               Rval (Boolv (0 <= i /\ i < 8 * & LENGTH ws),s)
           | _ => Error)
         | _ => Error)
    | (MemOp BoundsCheckArray,xs) =>
        (case xs of
         | [RefPtr _ ptr; Number i] =>
          (case FLOOKUP s.refs ptr of
           | SOME (ValueArray ws) =>
               Rval (Boolv (0 <= i /\ i < & LENGTH ws),s)
           | _ => Error)
         | _ => Error)
    | (MemOp ConfigGC,[Number _; Number _]) => (Rval (Unit, s))
    | (ThunkOp th_op, vs) =>
        (case (th_op,vs) of
         | (AllocThunk m, [v]) =>
             (if bad_thunk_update m v s.refs then Error else
              let ptr = (LEAST ptr. ~(ptr IN FDOM s.refs)) in
                Rval (RefPtr F ptr, s with refs := s.refs |+ (ptr,Thunk m v)))
         | (UpdateThunk m, [RefPtr F ptr; v]) =>
             (if bad_thunk_update m v s.refs then Error else
              case FLOOKUP s.refs ptr of
              | SOME (Thunk NotEvaluated _) =>
                 Rval (Unit, s with refs := s.refs |+ (ptr,Thunk m v))
              | _ => Error)
         | _ => Error)
    | _ => Error
End

Definition dec_clock_def:
  dec_clock n s = s with clock := s.clock - n
End

(* Functions for looking up function definitions *)

Definition find_code_def:
  (find_code (SOME p) args code =
     case lookup p code of
     | NONE => NONE
     | SOME (arity,exp,md) => if LENGTH args = arity then SOME (args,exp)
                                                  else NONE) /\
  (find_code NONE args code =
     if args = [] then NONE else
       case LAST args of
       | CodePtr loc =>
           (case sptree$lookup loc code of
            | NONE => NONE
            | SOME (arity,exp,md) => if LENGTH args = arity + 1
                                  then SOME (FRONT args,exp)
                                  else NONE)
       | other => NONE)
End

(* The evaluation is defined as a clocked functional version of
   a conventional big-step operational semantics. *)

(* Proving termination of the evaluator directly is tricky. We make
   our life simpler by forcing the clock to stay good using
   fix_clock. At the bottom of this file, we remove all occurrences
   of fix_clock. *)

Definition fix_clock_def:
  fix_clock s (res,s1) = (res,s1 with clock := MIN s.clock s1.clock)
End

Theorem fix_clock_IMP[local]:
  fix_clock s x = (res,s1) ==> s1.clock <= s.clock
Proof
  Cases_on `x` \\ fs [fix_clock_def] \\ rw [] \\ fs []
QED

(* The semantics of expression evaluation is defined next. For
   convenience of subsequent proofs, the evaluation function is
   defined to evaluate a list of exp expressions. *)

Definition evaluate_def:
  (evaluate ([],env,^s) = (Rval [],s)) /\
  (evaluate (x::y::xs,env,s) =
     case fix_clock s (evaluate ([x],env,s)) of
     | (Rval v1,s1) =>
         (case evaluate (y::xs,env,s1) of
          | (Rval vs,s2) => (Rval (HD v1::vs),s2)
          | res => res)
     | res => res) /\
  (evaluate ([Var n],env,s) =
     if n < LENGTH env then (Rval [EL n env],s) else (Rerr(Rabort Rtype_error),s)) /\
  (evaluate ([If x1 x2 x3],env,s) =
     case fix_clock s (evaluate ([x1],env,s)) of
     | (Rval vs,s1) =>
          if Boolv T = HD vs then evaluate([x2],env,s1) else
          if Boolv F = HD vs then evaluate([x3],env,s1) else
            (Rerr(Rabort Rtype_error),s1)
     | res => res) /\
  (evaluate ([Let xs x2],env,s) =
     case fix_clock s (evaluate (xs,env,s)) of
     | (Rval vs,s1) => evaluate ([x2],vs++env,s1)
     | res => res) /\
  (evaluate ([Raise x1],env,s) =
     case evaluate ([x1],env,s) of
     | (Rval vs,s) => (Rerr(Rraise (Exn (HD vs))),s)
     | res => res) /\
  (evaluate ([Handle x1 x2],env,s1) =
     case fix_clock s1 (evaluate ([x1],env,s1)) of
     | (Rerr(Rraise (Exn v)),s) => evaluate ([x2],v::env,s)
     | (Rerr(Rraise (ExitTo _ _)),s) => (Rerr(Rabort Rtype_error),s)
     | res => res) /\
  (evaluate ([Op op xs],env,s) =
     case fix_clock s (evaluate (xs,env,s)) of
     | (Rval vs,s) =>
         (case do_app op (REVERSE vs) s of
          | Rerr err => (Rerr err,s)
          | Rval (v,s) => (Rval [v],s))
     | res => res) /\
  (evaluate ([Tick x],env,s) =
     if s.clock = 0 then (Rerr(Rabort Rtimeout_error),s)
     else evaluate ([x],env,dec_clock 1 s)) /\
  (evaluate ([Force force_loc n],env,s) =
     if ~(n < LENGTH env) then (Rerr(Rabort Rtype_error),s) else
       let thunk_v = EL n env in
         case dest_thunk thunk_v s.refs of
         | BadRef => (Rerr (Rabort Rtype_error),s)
         | NotThunk => (Rerr (Rabort Rtype_error),s)
         | IsThunk Evaluated v => (Rval [v],s)
         | IsThunk NotEvaluated f =>
             (case find_code (SOME force_loc) [thunk_v; f] s.code of
              | NONE => (Rerr(Rabort Rtype_error),s)
              | SOME (args,exp) =>
                  if s.clock = 0 then
                    (Rerr(Rabort Rtimeout_error),s with clock := 0)
                  else
                    block_exits (evaluate ([exp],args,dec_clock 1 s)))) /\
  (evaluate ([Call ticks dest xs],env,s1) =
     case fix_clock s1 (evaluate (xs,env,s1)) of
     | (Rval vs,s) =>
         (case find_code dest vs s.code of
          | NONE => (Rerr(Rabort Rtype_error),s)
          | SOME (args,exp) =>
              if s.clock < ticks + 1 then (Rerr(Rabort Rtimeout_error),s with clock := 0) else
                  block_exits (evaluate ([exp],args,dec_clock (ticks + 1) s)))
     | res => res) /\
  (evaluate ([Join n rhs body],env,s1) =
     case fix_clock s1 (evaluate ([body],env,s1)) of
     | (Rerr(Rraise (ExitTo k vs)),s) =>
         if k ≠ 0 then (Rerr(Rraise (ExitTo (k-1) vs)),s)
         else if LENGTH vs = n then evaluate ([rhs],vs ++ env,s)
         else (Rerr(Rabort Rtype_error),s)
     | res => res) /\
  (evaluate ([Exit n xs],env,s) =
     case evaluate (xs,env,s) of
     | (Rval vs,s) => (Rerr(Rraise (ExitTo n vs)),s)
     | res => res)
Termination
  WF_REL_TAC `(inv_image (measure I LEX measure (list_size exp_size))
                         (\(xs,env,s). (s.clock,xs)))`
  \\ rpt strip_tac
  \\ simp[dec_clock_def]
  \\ imp_res_tac fix_clock_IMP
  \\ FULL_SIMP_TAC (srw_ss()) []
  \\ decide_tac
End

val evaluate_ind = theorem"evaluate_ind";

(* We prove that the clock never increases. *)

Theorem case_eq_thms =
  (pair_case_eq::
   bool_case_eq::
   (List.map TypeBase.case_eq_of
             [``:'a list``, ``:'a option``, ``:closLang$op``, ``:v``, ``:'a ref``,
              ``:closLang$word_op``, ``:closLang$block_op``, ``:closLang$glob_op``,
              ``:closLang$mem_op``, ``:word_size``, ``:cmp_result``, ``:'a ffi_result``]))
  |> LIST_CONJ;

Theorem do_app_const:
   (bvlSem$do_app op args s1 = Rval (res,s2)) ==>
    (s2.clock = s1.clock) /\
    (op <> Install ==> s2.code = s1.code /\
                       s2.compile = s1.compile /\
                       s2.compile_oracle = s1.compile_oracle)
Proof
  rw[do_app_def,AllCaseEqs(),PULL_EXISTS,do_install_def,UNCURRY] \\ rw[]
QED

Theorem bvl_do_app_Ref[simp]:
   do_app (MemOp Ref) vs s = Rval
     (RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs),
      s with refs :=
        s.refs |+ ((LEAST ptr. ptr ∉ FDOM s.refs),ValueArray vs))
Proof
  fs [do_app_def,LET_THM] \\ every_case_tac \\ fs []
QED

Theorem bvl_do_app_Cons[simp]:
   do_app (BlockOp (Cons tag)) vs s = Rval (Block tag vs,s)
Proof
  fs [do_app_def,LET_THM] \\ every_case_tac \\ fs []
QED

Theorem evaluate_clock:
   !xs env s1 vs s2.
     (evaluate (xs,env,s1) = (vs,s2)) ==> s2.clock <= s1.clock
Proof
  recInduct evaluate_ind >> rw[evaluate_def] >>
  gvs [AllCaseEqs(),block_exits_cases,dec_clock_def] >>
  imp_res_tac fix_clock_IMP >> fs[] >>
  imp_res_tac do_app_const >> fs[]
QED

Theorem fix_clock_evaluate:
   fix_clock s (evaluate (xs,env,s)) = evaluate (xs,env,s)
Proof
  Cases_on `evaluate (xs,env,s)` \\ fs [fix_clock_def]
  \\ imp_res_tac evaluate_clock
  \\ fs [MIN_DEF,theorem "state_component_equality"]
QED

(* Finally, we remove fix_clock from the induction and definition theorems. *)

Theorem fix_clock_block_exits[local]:
  fix_clock s (block_exits (evaluate (xs,env,s))) =
  block_exits (evaluate (xs,env,s))
Proof
  Cases_on ‘block_exits (evaluate (xs,env,s))’ \\ fs [block_exits_cases]
  \\ imp_res_tac evaluate_clock
  \\ fs [fix_clock_def,MIN_DEF,theorem "state_component_equality"]
QED

Theorem evaluate_def[compute,allow_rebind] =
  REWRITE_RULE [fix_clock_evaluate,fix_clock_block_exits] evaluate_def;

Theorem evaluate_ind[allow_rebind] =
  REWRITE_RULE [fix_clock_evaluate,fix_clock_block_exits] evaluate_ind;

(* observational semantics *)

Definition initial_state_def:
  initial_state ffi code co cc pe k = <|
    clock := k;
    ffi := ffi;
    code := code;
    compile := cc;
    compile_oracle := co;
    globals := [];
    refs := FEMPTY;
    ptr_eq_oracle := pe
  |>
End

Definition semantics_def:
  semantics init_ffi code co cc pe start =
  let es = [Call 0 (SOME start) []] in
  let init = initial_state init_ffi code co cc pe in
    if ∃k. FST (evaluate (es,[],init k)) = Rerr (Rabort Rtype_error)
      then Fail
    else
    case some res.
      ∃k s r outcome.
        evaluate (es,[],init k) = (r,s) ∧
        (case r of
         | Rerr (Rabort Rtimeout_error) => F
         | Rerr (Rabort (Rffi_error e)) => outcome = FFI_outcome e
         | _ => outcome = Success) ∧
        res = Terminate outcome s.ffi.io_events
    of SOME res => res
     | NONE =>
       Diverge
         (build_lprefix_lub
           (IMAGE (λk. fromList
              (SND (evaluate (es,[],init k))).ffi.io_events) UNIV))
End

(* clean up *)

val _ = map delete_binding ["evaluate_AUX_def", "evaluate_primitive_def"];
