(*
  The formal semantics of dataLang
*)
Theory dataSem
Ancestors
  data_simp data_live data_space dataLang bvlSem raised multiword
Libs
  preamble

val _ = numLib.prefer_num ();

Datatype:
  v = Number int              (* integer *)
    | Word64 word64           (* 64-bit word *)
    | Block num (v list)      (* cons block: tag and payload *)
    | CodePtr num             (* code pointer *)
    | RefPtr bool num         (* pointer to ref cell *)
End

Definition Boolv_def:
  Boolv b = Block (bool_to_tag b) []
End

Definition Unit_def:
  Unit = Block (tuple_tag) []
End

(* Stack frame with:
   -  The local environment `env`
   -  Possibly a `handler`
  *)
Datatype:
  stack = Env (v num_map)
        | Exc (v num_map) num
End

Datatype:
  state =
    <| locals      : v num_map
     ; stack       : stack list
     ; global      : num option
     ; handler     : num
     ; refs        : v ref num_map
     ; compile     : 'c -> (num # num # dataLang$prog # metadata) list -> (mlstring # word64 list # 'c) option
     ; clock       : num
     ; arch_width  : asm$arch_width
     ; code        : (num # dataLang$prog # metadata) num_map
     ; ffi         : 'ffi ffi_state
     ; space       : num
     ; compile_oracle   : num -> 'c # (num # num # dataLang$prog # metadata) list
     ; ptr_eq_oracle    : num -> num -> bool |>
End

val s = ``(s:('c,'ffi) dataSem$state)``
val vs = ``(vs:dataSem$v list)``

Definition add_space_def:
  add_space ^s k = s with space := k
End

Definition consume_space_def:
  consume_space k ^s =
    if s.space < k then NONE else SOME (s with space := s.space - k)
End

Definition do_space_def:
  do_space op vs ^s =
    if op_space_reset op then SOME (s with space := 0)
    else if op_space_req op (LENGTH vs) = 0 then SOME s
    else consume_space (op_space_req op (LENGTH vs)) s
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

Definition v_to_mlstring_def:
  v_to_mlstring refs lv =
    case lv of
    | RefPtr _ p =>
        (case lookup p refs of
         | SOME (ByteArray T bs) => SOME (bytes_to_mlstring bs)
         | _ => NONE)
    | _ => NONE
End

Definition v_to_words_def:
  v_to_words lv = some ns. v_to_list lv = SOME (MAP Word64 ns)
End

(* TODO: move this stuff *)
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
      (case (sptree$lookup n1 refs, sptree$lookup n2 refs) of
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

Overload Error[local] =
  ``(Rerr(Rabort Rtype_error)):(dataSem$v#('c,'ffi) dataSem$state, dataSem$v raised)result``

Definition do_install_def:
  do_install vs ^s =
      (case vs of
       | [v1;v2;vl2] =>
           (case (v_to_mlstring s.refs v1, v_to_words v2) of
            | (SOME bytes, SOME data) =>
               if vl2 <> Number (& LENGTH data)
               then Rerr(Rabort Rtype_error) else
               let (cfg,progs) = s.compile_oracle 0 in
               let new_oracle = shift_seq 1 s.compile_oracle in
                 (case s.compile cfg progs, progs of
                  | SOME (bytes',data',cfg'), (k,_)::_ =>
                      if bytes = bytes' ∧ data = data' ∧ FST(new_oracle 0) = cfg' then
                        let s' =
                          s with <|
                             code := union s.code (fromAList progs) ;
                             compile_oracle := new_oracle ;
                             ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle |>
                        in
                          Rval (CodePtr k, s')
                      else Rerr(Rabort Rtype_error)
                  | _ => Rerr(Rabort Rtype_error))
            | _ => Rerr(Rabort Rtype_error))
       | _ => Rerr(Rabort Rtype_error))
End

Definition list_to_v_def:
  list_to_v t [] = t ∧
  list_to_v t (h::l) = Block cons_tag [h; list_to_v t l]
End

Overload Block_nil = ``Block nil_tag []``

Definition do_part_def:
  do_part m (Int i) s = (Number i, s) ∧
  do_part m (W64 w) s = (Word64 w, s) ∧
  do_part m (Con t ns) s = (Block t (MAP m ns), s) ∧
  do_part m (Str t) s =
    let ptr = (LEAST ptr. ¬(ptr IN domain s)) in
    let bytes = MAP (n2w o ORD) (mlstring$explode t) in
      (RefPtr T ptr, insert ptr (ByteArray T bytes) s)
End

Definition do_build_def:
  do_build m i [] s = (m (i-1), s) ∧
  do_build m i (p::rest) s =
    let (x,s1) = do_part m p s in
      do_build ((i =+ x) m) (i+1) rest s1
End

Definition do_build_const_def:
  do_build_const xs s = do_build (λx. Number 0) 0 xs s
End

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
    (case lookup ptr refs of
       SOME (ValueArray xs) => SOME (256 * LENGTH xs)
     | SOME (ByteArray _ xs) => SOME (32 * LENGTH xs)
     | _ => NONE) /\
  smallnum_witness_length refs v = NONE
End
Definition do_int_app_def:
  do_int_app (Const n) [] =
    (if small_enough_int n then SOME (Number n)
    else NONE) /\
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
  do_int_app (op:closLang$int_op) (vs:dataSem$v list) = NONE
End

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
           | Compare Lt  => SOME (Boolv (n1 < n2))
           | Compare Leq => SOME (Boolv (n1 <= n2))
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
  do_word_app (op:closLang$word_op) (vs:dataSem$v list) = NONE
End

Definition dest_Boolv_def:
  dest_Boolv (Block tag xs) =
    (if xs = [] ∧ tag < 2 then SOME (tag = 1) else NONE) ∧
  dest_Boolv _ = NONE
End

Datatype:
  dest_thunk_ret
    = BadRef
    | NotThunk
    | IsThunk thunk_mode v
End

Definition dest_thunk_def:
  dest_thunk (RefPtr b ptr) refs =
    (case lookup ptr refs of
     | NONE => BadRef
     | SOME (Thunk Evaluated v) =>
         if b then BadRef else IsThunk Evaluated v
     | SOME (Thunk NotEvaluated v) =>
         if b then BadRef else IsThunk NotEvaluated v
     | SOME _ => NotThunk) ∧
  dest_thunk v refs = NotThunk
End

Definition bad_thunk_update_def:
  bad_thunk_update m v refs ⇔
    m = Evaluated ∧ dest_thunk v refs ≠ NotThunk
End

(* mirrors bviSem$finalise_cons *)
Definition finalise_cons_def:
  (finalise_cons (RefPtr b ptr) refs =
    case lookup ptr refs of
    | SOME (MutBlock tag finalised l c r) =>
        if ~finalised then
          (case finalise_cons c (delete ptr refs) of
           | SOME (c',refs') =>
               SOME (Block tag (l ++ [c'] ++ r),
                     insert ptr (MutBlock tag T l c r) refs')
           | NONE => NONE)
        else NONE
    | SOME res => SOME (RefPtr b ptr,refs)
    | NONE => NONE) ∧
  (finalise_cons v refs = SOME (v,refs))
Termination
  WF_REL_TAC ‘measure (sptree$size o SND)’
  \\ rw [] \\ imp_res_tac miscTheory.lookup_zero
  \\ fs [sptreeTheory.size_delete]
End

(* -------------------------------------------------------------------------
   do_app: one helper per class of primitive operation
   ------------------------------------------------------------------------- *)

Definition do_glob_op_def:
  do_glob_op GlobalsPtr ^vs ^s =
    (case vs of
     | [] => (case s.global of
              | SOME p => Rval (RefPtr T p, s)
              | NONE => Error)
     | _ => Error) ∧
  do_glob_op (Global n) vs s =
    (case vs of
     | [] => (case s.global of
              | SOME ptr =>
                  (case sptree$lookup ptr s.refs of
                   | SOME (ValueArray xs) =>
                       (if n < LENGTH xs
                        then Rval (EL n xs, s)
                        else Error)
                   | _ => Error)
              | NONE => Error)
     | _ => Error) ∧
  do_glob_op (SetGlobal n) vs s =
    (case vs of
     | [x] => (case s.global of
               | SOME ptr =>
                   (case lookup ptr s.refs of
                    | SOME (ValueArray xs) =>
                        (if n < LENGTH xs
                         then Rval (Unit, s with refs := insert ptr
                                      (ValueArray (LUPDATE x n xs)) s.refs)
                         else Error)
                    | _ => Error)
               | NONE => Error)
     | _ => Error) ∧
  do_glob_op SetGlobalsPtr vs s =
    (case vs of
     | [RefPtr T p] => Rval (Unit, s with global := SOME p)
     | _ => Error) ∧
  do_glob_op AllocGlobal vs s = Error
End

Definition do_block_op_def:
  do_block_op (Cons tag) ^vs ^s = Rval (Block tag vs, s) ∧
  do_block_op (ConsExtend tag) vs s =
    (case vs of
     | Block _ xs'::Number lower::Number len::Number tot::xs =>
         if lower < 0 ∨ len < 0 ∨ lower + len > &LENGTH xs' ∨
            tot = 0 ∨ tot ≠ &LENGTH xs + len then
           Error
         else Rval (Block tag (xs ++ TAKE (Num len) (DROP (Num lower) xs')), s)
     | _ => Error) ∧
  do_block_op (ElemAt n) vs s =
    (case vs of
     | [Block tag xs] =>
         if n < LENGTH xs then Rval (EL n xs, s) else Error
     | [RefPtr _ ptr] =>
         (case lookup ptr s.refs of
          | SOME (ValueArray xs) =>
             (if n < LENGTH xs
              then Rval (EL n xs, s)
              else Error)
          | _ => Error)
     | _ => Error) ∧
  do_block_op (TagLenEq n l) vs s =
    (case vs of
     | [Block tag xs] => Rval (Boolv (tag = n ∧ LENGTH xs = l),s)
     | _ => Error) ∧
  do_block_op (LenEq l) vs s =
    (case vs of
     | [Block tag xs] => Rval (Boolv (LENGTH xs = l),s)
     | _ => Error) ∧
  do_block_op (TagEq n) vs s =
    (case vs of
     | [Block tag xs] => Rval (Boolv (tag = n), s)
     | _ => Error) ∧
  do_block_op LengthBlock vs s =
    (case vs of
     | [Block tag xs] => Rval (Number (&LENGTH xs), s)
     | _ => Error) ∧
  do_block_op (BoolTest test) vs s =
    (case vs of
     | [v1;v2] =>
         (case (dest_Boolv v1, dest_Boolv v2) of
          | (SOME b1, SOME b2) => Rval (Boolv (b1 = b2), s)
          | _ => Error)
     | _ => Error) ∧
  do_block_op BoolNot vs s =
    (case vs of
     | [v1] =>
         (case dest_Boolv v1 of
          | SOME b1 => Rval (Boolv (~b1), s)
          | _ => Error)
     | _ => Error) ∧
  do_block_op BoundsCheckBlock vs s =
    (case vs of
     | [Block tag ys; Number i] =>
         Rval (Boolv (0 <= i /\ i < & LENGTH ys),s)
     | _ => Error) ∧
  do_block_op (FromList n) vs s =
    (case vs of
     | [len;lv] =>
        (case v_to_list lv of
         | SOME xs => if len = Number (& (LENGTH xs))
                      then Rval (Block n xs, s)
                      else Error
         | _ => Error)
     | _ => Error) ∧
  do_block_op ListAppend vs s =
    (case vs of
     | [x1;x2] =>
         (case (v_to_list x1, v_to_list x2) of
          | (SOME xs, SOME ys) => Rval (list_to_v x2 xs, s)
          | _ => Error)
     | _ => Error) ∧
  do_block_op (Constant c) vs s = Error ∧
  do_block_op Equal vs s =
    (case vs of
     | [x1;x2] =>
         (case do_cmp s.refs x1 x2 of
          | Cmp_val n => Rval (Boolv (n = 0), s)
          | _ => Error)
     | _ => Error) ∧
  do_block_op PolyCompare vs s =
    (case vs of
     | [x1;x2] =>
         (case do_cmp s.refs x1 x2 of
          | Cmp_val n => Rval (Number n, s)
          | _ => Error)
     | _ => Error) ∧
  do_block_op PtrEqual vs s =
    (case vs of
     | [x1;x2] =>
         (case do_cmp s.refs x1 x2 of
          | Cmp_val n =>
              Rval (Boolv (n = 0 ∧ s.ptr_eq_oracle 0 0),
                    s with ptr_eq_oracle :=
                      (0 =+ shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle)
          | _ => Error)
     | _ => Error) ∧
  do_block_op (EqualConst p) vs s =
    (case vs of
     | [x1] =>
        (case p of
         | Int i => (case x1 of Number j => Rval (Boolv (i = j), s) | _ => Error)
         | W64 i => (case x1 of Word64 j => Rval (Boolv (i = j), s) | _ => Error)
         | Str i => (case x1 of RefPtr _ p =>
                       (case lookup p s.refs of SOME (ByteArray T j) =>
                          Rval (Boolv (j = MAP (n2w ∘ ORD) (explode i)), s)
                        | _ => Error)
                     | _ => Error)
         | _ => Error)
     | _ => Error) ∧
  do_block_op (Build parts) vs s =
    (case vs of
     | [] => (case do_build_const parts s.refs of
              | (v,refs1) => Rval (v, s with refs := refs1))
     | _ => Error)
End

Definition do_mem_op_def:
  do_mem_op Ref ^vs ^s =
    (let ptr = (LEAST ptr. ~(ptr IN domain s.refs)) in
       Rval (RefPtr T ptr, s with <| refs := insert ptr (ValueArray vs) s.refs|>)) ∧
  do_mem_op Update vs s =
    (case vs of
     | [RefPtr _ ptr; Number i; x] =>
         (case lookup ptr s.refs of
          | SOME (ValueArray xs) =>
             (if 0 <= i /\ i < & (LENGTH xs)
              then Rval (Unit, s with refs := insert ptr
                               (ValueArray (LUPDATE x (Num i) xs)) s.refs)
              else Error)
          | _ => Error)
     | _ => Error) ∧
  do_mem_op El vs s =
    (case vs of
     | [Block tag xs; Number i] =>
         if 0 ≤ i ∧ Num i < LENGTH xs then Rval (EL (Num i) xs, s) else Error
     | [RefPtr _ ptr; Number i] =>
         (case lookup ptr s.refs of
          | SOME (ValueArray xs) =>
             (if 0 <= i /\ i < & (LENGTH xs)
              then Rval (EL (Num i) xs, s)
              else Error)
          | _ => Error)
     | _ => Error) ∧
  do_mem_op Length vs s =
    (case vs of
     | [RefPtr _ ptr] =>
         (case lookup ptr s.refs of
           | SOME (ValueArray xs) =>
               Rval (Number (&LENGTH xs), s)
           | _ => Error)
     | _ => Error) ∧
  do_mem_op LengthByte vs s =
    (case vs of
     | [RefPtr _ ptr] =>
         (case lookup ptr s.refs of
           | SOME (ByteArray _ xs) =>
               Rval (Number (&LENGTH xs), s)
           | _ => Error)
     | _ => Error) ∧
  do_mem_op (RefByte f) vs s =
    (case vs of
     | [Number i; Number b] =>
         if 0 ≤ i ∧ (∃w:word8. b = & (w2n w)) then
           let ptr = (LEAST ptr. ¬(ptr IN domain s.refs)) in
             Rval (RefPtr T ptr, s with <|refs := insert ptr
               (ByteArray f (REPLICATE (Num i) (i2w b))) s.refs|>)
         else Error
     | _ => Error) ∧
  do_mem_op RefArray vs s =
    (case vs of
     | [Number i;v] =>
         if 0 ≤ i then
           let ptr = (LEAST ptr. ¬(ptr IN domain s.refs)) in
             Rval (RefPtr T ptr,
                   s with <|refs := insert ptr
                                     (ValueArray (REPLICATE (Num i) v)) s.refs|>)
          else Error
     | _ => Error) ∧
  do_mem_op (ScanByte neq) vs s =
    (case vs of
     | [Number start; Number end; Number b; RefPtr _ ptr] =>
         (case lookup ptr s.refs of
          | SOME (ByteArray _ ws) =>
              if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws ∧
                 0 ≤ b ∧ b < 256 then
                Rval (Number (&(if Num end ≤ Num start then Num end else Num start +
                  LENGTH (FST (SPLITP (\w. (w = i2w b) ⇔ ¬neq)
                    (DROP (Num start) (TAKE (Num end) ws)))))),s)
              else Error
          | _ => Error)
     | _ => Error) ∧
  do_mem_op DerefByte vs s =
    (case vs of
     | [RefPtr _ ptr; Number i] =>
         (case lookup ptr s.refs of
          | SOME (ByteArray _ ws) =>
             (if 0 ≤ i ∧ i < &LENGTH ws
              then Rval (Number (& (w2n (EL (Num i) ws))),s)
              else Error)
          | _ => Error)
     | _ => Error) ∧
  do_mem_op UpdateByte vs s =
    (case vs of
     | [RefPtr _ ptr; Number i; Number b] =>
         (case lookup ptr s.refs of
          | SOME (ByteArray f bs) =>
             (if 0 ≤ i ∧ i < &LENGTH bs ∧ (∃w:word8. b = & (w2n w))
              then
                Rval (Unit, s with refs := insert ptr
                  (ByteArray f (LUPDATE (i2w b) (Num i) bs)) s.refs)
              else Error)
          | _ => Error)
     | _ => Error) ∧
  do_mem_op DerefBit vs s =
    (case vs of
     | [RefPtr _ ptr; Number i] =>
         (case lookup ptr s.refs of
          | SOME (ByteArray _ ws) =>
             (if 0 ≤ i ∧ i < 8 * &LENGTH ws
              then Rval (Block (multiword$b2n ((EL (Num i DIV 8) ws) ' (Num i MOD 8))) [],s)
              else Error)
          | _ => Error)
     | _ => Error) ∧
  do_mem_op UpdateBit vs s =
    (case vs of
     | [RefPtr _ ptr; Number i; v] =>
         (case (lookup ptr s.refs, dest_Boolv v) of
          | (SOME (ByteArray f bs), SOME b) =>
             (if 0 ≤ i ∧ i < 8 * &LENGTH bs
              then
                Rval (Unit, s with refs := insert ptr
                  (ByteArray f (LUPDATE (((Num i MOD 8) :+ b) (EL (Num i DIV 8) bs))
                                        (Num i DIV 8) bs)) s.refs)
              else Error)
          | _ => Error)
     | _ => Error) ∧
  do_mem_op ConcatByteVec vs s = Error ∧
  do_mem_op (CopyWord T) vs s =
    (case vs of
     | [Block tag ws; Number srcoff; Number len] =>
         (case copy_array (ws,srcoff) len NONE of
          | SOME ds => Rval (Block 0 ds,s)
          | NONE => Error)
     | [RefPtr _ src; Number srcoff; Number len] =>
         (case lookup src s.refs of
          | SOME (ValueArray ws) =>
            (case copy_array (ws,srcoff) len NONE of
             | SOME ds => Rval (Block 0 ds,s)
             | NONE => Error)
          | _ => Error)
     | _ => Error) ∧
  do_mem_op (CopyWord F) vs s =
    (case vs of
     | [Block tag ws; Number srcoff; Number len; RefPtr _ dst; Number dstoff] =>
         (case lookup dst s.refs of
          | SOME (ValueArray ds) =>
            (case copy_array (ws,srcoff) len (SOME(ds,dstoff)) of
             | SOME ds => Rval (Unit, s with refs := insert dst (ValueArray ds) s.refs)
             | NONE => Error)
          | _ => Error)
     | [RefPtr _ src; Number srcoff; Number len; RefPtr _ dst; Number dstoff] =>
         (case (lookup src s.refs, lookup dst s.refs) of
          | (SOME (ValueArray ws), SOME (ValueArray ds)) =>
            (case copy_array (ws,srcoff) len (SOME(ds,dstoff)) of
             | SOME ds => Rval (Unit, s with refs := insert dst (ValueArray ds) s.refs)
             | NONE => Error)
          | _ => Error)
     | _ => Error) ∧
  do_mem_op (CopyByte T) vs s =
    (case vs of
     | [RefPtr _ src; Number srcoff; Number len] =>
         (case lookup src s.refs of
          | SOME (ByteArray _ ws) =>
            (case copy_array (ws,srcoff) len NONE of
             | SOME ds =>
               let ptr = (LEAST ptr. ~(ptr IN domain s.refs)) in
                 Rval (RefPtr T ptr, s with refs := insert ptr (ByteArray T ds) s.refs)
             | NONE => Error)
          | _ => Error)
     | _ => Error) ∧
  do_mem_op (CopyByte F) vs s =
    (case vs of
     | [RefPtr _ src; Number srcoff; Number len; RefPtr _ dst; Number dstoff] =>
         (case (lookup src s.refs, lookup dst s.refs) of
          | (SOME (ByteArray _ ws), SOME (ByteArray fl ds)) =>
            (case copy_array (ws,srcoff) len (SOME(ds,dstoff)) of
             | SOME ds => Rval (Unit, s with refs := insert dst (ByteArray fl ds) s.refs)
             | NONE => Error)
          | _ => Error)
     | _ => Error) ∧
  do_mem_op FromListByte vs s = Error ∧
  do_mem_op ToListByte vs s = Error ∧
  do_mem_op LengthByteVec vs s = Error ∧
  do_mem_op DerefByteVec vs s = Error ∧
  do_mem_op (StringCmp test) vs s =
    (case vs of
     | [RefPtr _ s1; RefPtr _ s2] =>
         (case (lookup s1 s.refs, lookup s2 s.refs) of
          | (SOME (ByteArray f1 ws1),SOME (ByteArray f2 ws2)) =>
              if test = Equal ∧ ¬(f1 ∧ f2) then Error else
              (let s1 = implode (MAP (CHR o w2n) ws1) in
               let s2 = implode (MAP (CHR o w2n) ws2) in
                 Rval (Boolv (backendProps$str_test test s1 s2), s))
          | _ => Error)
     | _ => Error) ∧
  do_mem_op XorByte vs s =
    (case vs of
     | [RefPtr _ dst; RefPtr _ src] =>
         (case (lookup src s.refs, lookup dst s.refs) of
          | (SOME (ByteArray _ ws),SOME (ByteArray f ds)) =>
            (case xor_bytes ws ds of
             | SOME ds1 => Rval (Unit, s with refs := insert dst (ByteArray f ds1) s.refs)
             | NONE => Error)
          | _ => Error)
     | _ => Error) ∧
  do_mem_op BoundsCheckArray vs s =
    (case vs of
     | [RefPtr _ ptr; Number i] =>
      (case lookup ptr s.refs of
       | SOME (ValueArray ws) =>
           Rval (Boolv (0 <= i /\ i < & LENGTH ws),s)
       | _ => Error)
     | _ => Error) ∧
  do_mem_op BoundsCheckBit vs s =
    (case vs of
     | [RefPtr _ ptr; Number i] =>
      (case lookup ptr s.refs of
       | SOME (ByteArray _ ws) =>
           Rval (Boolv (0 <= i /\ i < 8 * & LENGTH ws),s)
       | _ => Error)
     | _ => Error) ∧
  do_mem_op (BoundsCheckByte loose) vs s =
    (case vs of
     | [RefPtr _ ptr; Number i] =>
      (case lookup ptr s.refs of
       | SOME (ByteArray _ ws) =>
           Rval (Boolv (0 <= i /\ (if loose then $<= else $<) i (& LENGTH ws)),s)
       | _ => Error)
     | _ => Error) ∧
  do_mem_op (MutCons tag i) vs s =
    (let ptr = (LEAST ptr. ~(ptr IN domain s.refs)) in
       if i >= LENGTH vs then Error else
         let l = TAKE i vs in
         let c = EL i vs in
         let r = DROP (i+1) vs in
           Rval (RefPtr F ptr,
                 s with refs := insert ptr (MutBlock tag F l c r) s.refs)) ∧
  do_mem_op UpdateCons vs s =
    (case vs of
     | [RefPtr _ ptr; Number i; x] =>
         (case lookup ptr s.refs of
          | SOME (MutBlock tag finalised l c r) =>
              if i <> & LENGTH l \/ finalised then Error else
                Rval (Unit, s with refs := insert ptr (MutBlock tag F l x r) s.refs)
          | _ => Error)
     | _ => Error) ∧
  do_mem_op FinaliseCons vs s =
    (case vs of
     | [x] =>
         (case finalise_cons x s.refs of
          | SOME (v,refs') => Rval (v, s with refs := refs')
          | NONE => Error)
     | _ => Error) ∧
  do_mem_op ConfigGC vs s =
    (case vs of
     | [Number _; Number _] => Rval (Unit, s)
     | _ => Error)
End

Definition do_int_op_def:
  do_int_op (Smallnum smallop) ^vs ^s =
    (case vs of
     | [Number i; Number j] =>
         (case backendProps$arch_smallnum_app s.arch_width smallop i j of
          | NONE => Error
          | SOME (INL n) => Rval (Number n,s)
          | SOME (INR b) => Rval (Boolv b,s))
     | [Number i; Number j; witness] =>
         (case smallnum_witness_length s.refs witness of
            NONE => Error
          | SOME len =>
              case backendProps$bounded_smallnum_app (SOME len) smallop i j of
                NONE => Error
              | SOME (INL n) => Rval (Number n,s)
              | SOME (INR b) => Rval (Boolv b,s))
     | _ => Error) ∧
  do_int_op (IsSmallnum allow_neg) vs s =
    (case vs of
     | [Number i] =>
         Rval (Boolv (is_smallnum s.arch_width i /\ (allow_neg \/ 0 <= i)),s)
     | _ => Error) ∧
  do_int_op intop vs s =
    (case do_int_app intop vs of
     | SOME res => Rval (res,s)
     | _ => Error)
End

Definition do_thunk_op_def:
  do_thunk_op (AllocThunk m) ^vs ^s =
    (case vs of
     | [v] =>
         (if bad_thunk_update m v s.refs then Error else
          let ptr = (LEAST ptr. ptr ∉ domain s.refs) in
            Rval (RefPtr F ptr,
                  s with refs := insert ptr (Thunk m v) s.refs))
     | _ => Error) ∧
  do_thunk_op (UpdateThunk m) vs s =
    (case vs of
     | [RefPtr F ptr; v] =>
         (if bad_thunk_update m v s.refs then Error else
          case lookup ptr s.refs of
          | SOME (Thunk NotEvaluated _) =>
             Rval (Unit,s with refs := insert ptr (Thunk m v) s.refs)
          | _ => Error)
     | _ => Error) ∧
  do_thunk_op ForceThunk vs s = Error
End

Definition do_ffi_def:
  do_ffi n ^vs ^s =
    case vs of
    | [RefPtr _ cptr; RefPtr _ ptr] =>
        (case (lookup cptr s.refs, lookup ptr s.refs) of
         | SOME (ByteArray T cws), SOME (ByteArray F ws) =>
           (case call_FFI s.ffi (ExtCall n) cws ws of
            | FFI_return ffi' ws' =>
                Rval (Unit,
                      s with <| refs := insert ptr (ByteArray F ws') s.refs
                              ; ffi   := ffi'|>)
            | FFI_final outcome =>
                Rerr (Rabort (Rffi_error outcome)))
         | _ => Error)
    | _ => Error
End

Definition do_app_aux_def:
  do_app_aux op ^vs ^s =
    case op of
    | Label l =>
        (case vs of
         | [] => if l IN domain s.code then
                   Rval (CodePtr l, s)
                 else Error
         | _ => Error)
    | FFI n => do_ffi n vs s
    | IntOp intop => do_int_op intop vs s
    | WordOp wordop =>
        (case do_word_app wordop vs of
         | SOME res => Rval (res,s)
         | _ => Error)
    | BlockOp blockop => do_block_op blockop vs s
    | GlobOp globop => do_glob_op globop vs s
    | MemOp memop => do_mem_op memop vs s
    | ThunkOp thunkop => do_thunk_op thunkop vs s
    | Install => Error (* handled by do_app *)
End

Definition do_app_def:
  do_app op vs ^s =
    if op = Install then do_install vs s else
    if MEM op [IntOp Greater; IntOp GreaterEq] then Error else
    case do_space op vs s of
    | NONE => Error
    | SOME s1 => do_app_aux op vs s1
End

Definition get_var_def:
  get_var v = sptree$lookup v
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

Definition set_var_def:
set_var v x s = (s with locals := (insert v x s.locals))
End

Definition dec_clock_def:
dec_clock s = s with clock := s.clock -1
End

Definition fix_clock_def:
  fix_clock s (res,s1) = (res,s1 with clock := MIN s.clock s1.clock)
End

Theorem fix_clock_IMP[local]:
  fix_clock s x = (res,s1) ==> s1.clock <= s.clock
Proof
  Cases_on `x` \\ fs [fix_clock_def] \\ rw [] \\ fs []
QED

Theorem LESS_EQ_dec_clock[local]:
  r.clock <= (dec_clock s).clock ==> r.clock <= s.clock
Proof
  SRW_TAC [] [dec_clock_def] \\ DECIDE_TAC
QED

Definition flush_state_def:
   flush_state T ^s = s with <| locals := LN
                              ; stack := [] |>
∧  flush_state F ^s = s with <| locals := LN |>
End

Definition call_env_def:
  call_env args ^s = s with <| locals := fromList args |>
End

Definition push_env_def:
  (push_env env F ^s = s with <| stack := Env env :: s.stack |>)
∧ (push_env env T ^s =
     s with <| stack := Exc env s.handler :: s.stack
             ; handler := LENGTH s.stack |>)
End

Definition pop_env_def:
  pop_env ^s =
    case s.stack of
    | (Env e::xs) =>
        SOME (s with <| locals      := e
                      ; stack       := xs |>)
    | (Exc e n::xs) =>
        SOME (s with <| locals      := e
                      ; stack       := xs
                      ; handler     := n |>)
    | _ => NONE
End

Definition jump_exc_def:
  jump_exc ^s =
    if s.handler < LENGTH s.stack then
      case LASTN (s.handler+1) s.stack of
      | Exc e n :: xs =>
          SOME (s with <| handler     := n
                        ; locals      := e
                        ; stack       := xs |>)
      | _ => NONE
    else NONE
End

Definition cut_env_def:
  cut_env (name_set:num_set) env =
    if domain name_set SUBSET domain env
    then SOME (mk_wf (inter env name_set))
    else NONE
End

Definition cut_state_def:
  cut_state names ^s =
    case cut_env names s.locals of
    | NONE => NONE
    | SOME env => SOME (s with locals := env)
End

Definition cut_state_opt_def:
  cut_state_opt names s =
    case names of
    | NONE => SOME s
    | SOME names => cut_state names s
End

Theorem pop_env_clock[local]:
  (pop_env s = SOME s1) ==> (s1.clock = s.clock)
Proof
  full_simp_tac(srw_ss())[pop_env_def]
  \\ REPEAT BasicProvers.FULL_CASE_TAC \\ full_simp_tac(srw_ss())[]
  \\ SRW_TAC [] [] \\ full_simp_tac(srw_ss())[]
QED

Theorem push_env_clock[local]:
  (push_env env b s).clock = s.clock
Proof
  Cases_on `b` \\ full_simp_tac(srw_ss())[push_env_def]
QED

Definition find_code_def:
  (find_code (SOME p) args code =
     case sptree$lookup p code of
     | NONE => NONE
     | SOME (arity,exp,md) =>
        if LENGTH args = arity
        then SOME (args,exp)
        else NONE)
∧ (find_code NONE args code =
     if args = [] then NONE else
       case LAST args of
       | CodePtr loc =>
           (case sptree$lookup loc code of
            | NONE => NONE
            | SOME (arity,exp,md) =>
               if LENGTH args = arity + 1
               then SOME (FRONT args,exp)
               else NONE)
       | other => NONE)
End

Definition isBool_def:
  isBool b (Block tag []) = (bool_to_tag b = tag)
∧ isBool _ _                = F
End

Definition set_vars_def:
  set_vars ns vs s = (s with locals := union (fromAList (ZIP (ns,vs))) s.locals)
End

Definition evaluate_def:
  (evaluate (Skip,^s) = (NONE,s)) /\
  (evaluate (Move dest src,s) =
     case get_var src s.locals of
     | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
     | SOME v => (NONE, set_var dest v s)) /\
  (evaluate (Assign dest op args names_opt,s) =
     if op_requires_names op = IS_NONE names_opt then
       (SOME (Rerr(Rabort Rtype_error)),s)
     else
       case get_vars args s.locals of
       | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
       | SOME xs =>
           case cut_state_opt names_opt s of
           | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
           | SOME s =>
               case do_app op xs s of
               | Rerr e => (SOME (Rerr e),flush_state T s)
               | Rval (v,s) =>
                   (NONE, set_var dest v s)) /\
  (evaluate (Tick,s) =
     if s.clock = 0 then (SOME (Rerr(Rabort Rtimeout_error)),flush_state T s)
                    else (NONE,dec_clock s)) /\
  (evaluate (MakeSpace k names,s) =
     case cut_env names s.locals of
     | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
     | SOME env => (NONE,add_space (s with locals := env) k)) /\
  (evaluate (Raise n,s) =
     case get_var n s.locals of
     | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
     | SOME x =>
       (case jump_exc s of
        | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
        | SOME s => (SOME (Rerr(Rraise (Exn x))),s))) /\
  (evaluate (Return ns,s) =
     case get_vars ns s.locals of
     | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
     | SOME xs => (SOME (Rval xs),flush_state F s)) /\
  (evaluate (Seq c1 c2,s) =
     let (res,s1) = fix_clock s (evaluate (c1,s)) in
       if res = NONE then evaluate (c2,s1) else (res,s1)) /\
  (evaluate (If n c1 c2,s) =
     case get_var n s.locals of
     | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
                        (* no time stamp *)
     | SOME x => if isBool T x then evaluate (c1,s) else
                 if isBool F x then evaluate (c2,s) else
                   (SOME (Rerr(Rabort Rtype_error)),s)) /\
  (evaluate (Force ret loc src,s) =
     case get_var src s.locals of
     | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
     | SOME thunk_v =>
       (case dest_thunk thunk_v s.refs of
        | BadRef => (SOME (Rerr (Rabort Rtype_error)),s)
        | NotThunk => (SOME (Rerr (Rabort Rtype_error)),s)
        | IsThunk Evaluated v =>
          (case ret of
           | NONE => (SOME (Rval [v]),flush_state F s)
           | SOME (dest,names) =>
             (case cut_env names s.locals of
              | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
              | SOME env => (NONE, set_var dest v (s with locals := env))))
        | IsThunk NotEvaluated f =>
           (case find_code (SOME loc) [thunk_v; f] s.code of
            | NONE => (SOME (Rerr (Rabort Rtype_error)),s)
            | SOME (args1,prog) =>
              (case ret of
               | NONE =>
                  (if s.clock = 0 then
                     (SOME (Rerr(Rabort Rtimeout_error)),
                           s with <| stack := [] ; locals := LN |>)
                   else
                     (case evaluate (prog, call_env args1 (dec_clock s)) of
                      | (NONE,s) => (SOME (Rerr(Rabort Rtype_error)),s)
                      | (SOME (Rerr(Rraise (ExitTo _ _))),s) =>
                          (SOME (Rerr(Rabort Rtype_error)),s)
                      | (SOME res,s) => (SOME res,s)))
               | SOME (dest,names) =>
                 (case cut_env names s.locals of
                  | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
                  | SOME env =>
                      let s1 = call_env args1 (push_env env F (dec_clock s)) in
                        if s.clock = 0 then
                          (SOME (Rerr(Rabort Rtimeout_error)),
                           s1 with <| stack := [] ; locals := LN |>)
                        else
                          (case fix_clock s1 (evaluate (prog, s1)) of
                           | (SOME (Rval xs),s2) =>
                             (if LENGTH xs = 1 then
                                case pop_env s2 of
                                | NONE => (SOME (Rerr(Rabort Rtype_error)),s2)
                                | SOME s1 => (NONE, set_var dest (HD xs) s1)
                              else
                                (SOME (Rerr(Rabort Rtype_error)),s2))
                           | (NONE,s) => (SOME (Rerr(Rabort Rtype_error)),s)
                           | (SOME (Rerr(Rraise (ExitTo _ _))),s) =>
                               (SOME (Rerr(Rabort Rtype_error)),s)
                           | res => res)))))) /\
  (evaluate (Join names0 c1 names1 c2 names2,s) =
     case cut_env names0 s.locals of
     | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
     | SOME env =>
       (case fix_clock s (evaluate (c1,s with locals := env)) of
        | (NONE,s1) =>
            (case cut_env names2 s1.locals of
             | NONE => (SOME (Rerr(Rabort Rtype_error)),s1)
             | SOME env => (NONE,s1 with locals := env))
        | (SOME (Rerr(Rraise (ExitTo k vs))),s1) =>
            if k ≠ 0 then (SOME (Rerr(Rraise (ExitTo (k-1) vs))),s1) else
              (case cut_env names1 s1.locals of
               | NONE => (SOME (Rerr(Rabort Rtype_error)),s1)
               | SOME env =>
                 (case evaluate (c2,s1 with locals := env) of
                  | (NONE,s2) =>
                      (case cut_env names2 s2.locals of
                       | NONE => (SOME (Rerr(Rabort Rtype_error)),s2)
                       | SOME env => (NONE,s2 with locals := env))
                  | res => res))
        | res => res)) /\
  (evaluate (Exit k,s) = (SOME (Rerr(Rraise (ExitTo k []))),s)) /\
  (evaluate (Call ret dest args handler,s) =
     case get_vars args s.locals of
     | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
     | SOME xs =>
       (case find_code dest xs s.code of
        | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
        | SOME (args1,prog) =>
          (case ret of
           | NONE (* tail call *) =>
             if handler = NONE then
               if s.clock = 0
               then (SOME (Rerr(Rabort Rtimeout_error)),
                     flush_state T s)
               else
                 (case evaluate (prog, call_env args1 (dec_clock s)) of
                  | (NONE,s) => (SOME (Rerr(Rabort Rtype_error)),s)
                  | (SOME (Rerr(Rraise (ExitTo _ _))),s) =>
                      (SOME (Rerr(Rabort Rtype_error)),s)
                  | (SOME res,s) => (SOME res,s))
               else (SOME (Rerr(Rabort Rtype_error)),s)
           | SOME (ns,names) (* returning call, returns into var n *) =>
             if ¬ALL_DISTINCT ns then (SOME (Rerr(Rabort Rtype_error)),s) else
             (case cut_env names s.locals of
              | NONE => (SOME (Rerr(Rabort Rtype_error)),s)
              | SOME env =>
                let s1 = call_env args1
                        (push_env env (IS_SOME handler) (dec_clock s))
                in if s.clock = 0
                   then (SOME (Rerr(Rabort Rtimeout_error)),
                        s1 with <| stack := [] ; locals := LN |>)
                   else (case fix_clock s1 (evaluate (prog, s1)) of
                         | (SOME (Rval xs),s2) =>
                           (if LENGTH xs = LENGTH ns then
                              (case pop_env s2 of
                               | NONE => (SOME (Rerr(Rabort Rtype_error)),s2)
                               | SOME s1 => (NONE, set_vars ns xs s1))
                            else
                              (SOME (Rerr(Rabort Rtype_error)),s2))
                         | (SOME (Rerr(Rraise (Exn x))),s2) =>
                           (* if handler is present, then handle exc *)
                           (case handler of
                            | NONE => (SOME (Rerr(Rraise (Exn x))),s2)
                            | SOME (n,h) => evaluate (h, set_var n x s2))
                         | (NONE,s) => (SOME (Rerr(Rabort Rtype_error)),s)
                         | (SOME (Rerr(Rraise (ExitTo _ _))),s) =>
                             (SOME (Rerr(Rabort Rtype_error)),s)
                         | res => res)))))
Termination
  WF_REL_TAC `(inv_image (measure I LEX measure prog_size)
                         (\(xs,s). (s.clock,xs)))`
  \\ rpt strip_tac
  \\ simp[dec_clock_def]
  \\ imp_res_tac fix_clock_IMP
  \\ imp_res_tac (GSYM fix_clock_IMP)
  \\ FULL_SIMP_TAC (srw_ss()) [set_var_def,push_env_clock, call_env_def,LET_THM]
  \\ fs [dec_clock_def]
End

val evaluate_ind = theorem"evaluate_ind";

(* We prove that the clock never increases. *)

Theorem case_eq_thms =
  (pair_case_eq::
   bool_case_eq::
   (List.map TypeBase.case_eq_of
             [``:'a list``, ``:'a option``, ``:closLang$op``, ``:v``, ``:'a ref``,
              ``:word_size``, ``:cmp_result``, ``:'a ffi_result``]))
  |> LIST_CONJ

Theorem do_app_aux_clock[local]:
  do_app_aux op vs s = Rval (res,s2) ==> s2.clock = s.clock
Proof
  Cases_on ‘op’ \\ simp [do_app_aux_def, AllCaseEqs()] \\ rw [] \\ gvs []
  >~ [‘do_ffi’] >- gvs [do_ffi_def, AllCaseEqs()]
  >~ [‘do_int_op i’] >- (Cases_on ‘i’ \\ gvs [do_int_op_def, AllCaseEqs()])
  >~ [‘do_block_op b’] >- (Cases_on ‘b’ \\ gvs [do_block_op_def, AllCaseEqs()])
  >~ [‘do_glob_op g’] >- (Cases_on ‘g’ \\ gvs [do_glob_op_def, AllCaseEqs()])
  >~ [‘do_mem_op m’] >- (
    Cases_on ‘m’ \\ gvs [do_mem_op_def, AllCaseEqs()]
    \\ Cases_on ‘b’ \\ gvs [do_mem_op_def, AllCaseEqs()])
  >~ [‘do_thunk_op t’] >- (Cases_on ‘t’ \\ gvs [do_thunk_op_def, AllCaseEqs()])
QED

Theorem do_app_clock:
  (dataSem$do_app op args s1 = Rval (res,s2)) ==> s2.clock <= s1.clock
Proof
  rw [do_app_def, do_space_def, consume_space_def, do_install_def,
      AllCaseEqs(), UNCURRY]
  \\ imp_res_tac do_app_aux_clock \\ gvs []
QED

Theorem set_vars_clock[local,simp]:
  (set_vars ns vs s).clock = s.clock
Proof
  simp [set_vars_def]
QED

Theorem evaluate_clock:
  !xs s1 vs s2. (evaluate (xs,s1) = (vs,s2)) ==> s2.clock <= s1.clock
Proof
  recInduct evaluate_ind >> rw[evaluate_def] >>
  rpt (pairarg_tac >> gvs []) >>
  gvs [AllCaseEqs()] >>
  imp_res_tac fix_clock_IMP >>
  imp_res_tac pop_env_clock >>
  imp_res_tac do_app_clock >>
  gvs [set_var_def, cut_state_opt_def, cut_state_def, call_env_def,
       dec_clock_def, add_space_def, jump_exc_def, push_env_clock,
       flush_state_def, AllCaseEqs()]
QED

Theorem fix_clock_evaluate:
   fix_clock s (evaluate (xs,s)) = evaluate (xs,s)
Proof
  Cases_on `evaluate (xs,s)` \\ fs [fix_clock_def]
  \\ imp_res_tac evaluate_clock
  \\ fs [MIN_DEF,theorem "state_component_equality"]
QED

Theorem fix_clock_evaluate_locals[local]:
  fix_clock s (evaluate (xs,s with locals := env)) =
  evaluate (xs,s with locals := env)
Proof
  Cases_on ‘evaluate (xs,s with locals := env)’ \\ fs [fix_clock_def]
  \\ imp_res_tac evaluate_clock
  \\ fs [MIN_DEF,theorem "state_component_equality"]
QED

(* Finally, we remove fix_clock from the induction and definition theorems. *)

Theorem evaluate_def[compute,allow_rebind] =
  REWRITE_RULE [fix_clock_evaluate,fix_clock_evaluate_locals] evaluate_def;

Theorem evaluate_ind[allow_rebind] =
  REWRITE_RULE [fix_clock_evaluate,fix_clock_evaluate_locals] evaluate_ind;

(* observational semantics *)

Definition initial_state_def:
  initial_state ffi code coracle cc pe aw k = <|
    locals := LN
  ; stack := []
  ; global := NONE
  ; handler := 0
  ; refs := LN
  ; clock := k
  ; arch_width := aw
  ; code := code
  ; compile := cc
  ; compile_oracle := coracle
  ; ptr_eq_oracle := pe
  ; ffi := ffi
  ; space := 0
  |>
End

Definition semantics_def:
  semantics init_ffi code coracle cc pe aw start =
  let p = Call NONE (SOME start) [] NONE in
  let init = initial_state init_ffi code coracle cc pe aw in
    if ∃k. case FST(evaluate (p,init k)) of
             | SOME (Rerr e) => e ≠ Rabort Rtimeout_error /\ (!f. e ≠ Rabort(Rffi_error f))
             | NONE => T | _ => F
      then Fail
    else
    case some res.
      ∃k s r outcome.
        evaluate (p,init k) = (SOME r,s) ∧
        (case r of
         | Rerr (Rabort (Rffi_error e)) => outcome = FFI_outcome e
         | Rval _ => outcome = Success
         | _ => F) ∧
        res = Terminate outcome s.ffi.io_events
    of SOME res => res
     | NONE =>
       Diverge
         (build_lprefix_lub
           (IMAGE (λk. fromList (SND (evaluate (p,init k))).ffi.io_events) UNIV))
End

(* clean up *)

val _ = map delete_binding ["evaluate_AUX_def", "evaluate_primitive_def"];
