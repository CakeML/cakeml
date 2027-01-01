(*
  The formal semantics of flatLang
*)
Theory flatSem
Ancestors
  flatLang semanticPrimitivesProps fpSem[qualified] evaluate raised
  backendProps[qualified]
Libs
  preamble


val _ = temp_delsimps ["lift_disj_eq", "lift_imp_disj"]

(* The values of flatLang differ from source semantic values in that
 * the closures do not carry environments for global definitions.
 *
 * The semantics of flatLang differ from source in that there is no
 * module environment menv, nor are top-level bindings added to the
 * normal env, thus when a closure is created, only locals bindings
 * are put into it. There is a global environment genv, which is just
 * a list of the top-level bindings seen so far, with the older
 * bindings nearer the head. Global variable reference expressions
 * simply index into global environment. Top-level let rec
 * declarations evaluate to closures, rather than to recursive
 * closures, since the recursion can be handled through the genv. The
 * expressions bound to top-level lets must evaluate to a tuple with
 * exactly as many things in it as the number of bindings that the let
 * will bind.
 *)

val _ = temp_tight_equality();

Datatype:
  (* 'v *) environment = <|
    v : (varN, 'v) alist
  |>
End

Datatype:
  v =
    | Litv lit
    | Conv ((ctor_id # type_id) option) (v list)
    | Closure (v environment) varN exp
    | Recclosure (v environment) ((varN # varN # exp) list) varN
    | Loc bool num
    | Vectorv (v list)
End

Datatype:
  install_config =
   <| compile : 'c -> flatLang$exp list -> (mlstring # word64 list # 'c) option
    ; compile_oracle : num -> 'c # flatLang$exp list
    |>
End

Datatype:
  state = <|
    clock   : num;
    refs    : v store;
    ffi     : 'ffi ffi_state;
    globals : (v option) list;
    (* eval or install mode *)
    eval_config : 'c install_config;
    (* oracle deciding whether a structurally-equal PtrEq answers T, indexed
       first by install epoch and then by position within that epoch *)
    ptr_eq_oracle : num -> num -> bool
  |>
End

val s = ``s:('c,'ffi) flatSem$state``

Definition list_id_def:
  list_id = 1n
End

Definition Boolv_def:
  Boolv b = Conv (SOME (if b then true_tag else false_tag, SOME bool_id)) []
End

Definition Unitv_def:
  Unitv = Conv NONE []
End

Definition bind_exn_v_def:
  bind_exn_v = Conv (SOME (bind_tag, NONE)) []
End

Definition chr_exn_v_def:
  chr_exn_v = Conv (SOME (chr_tag, NONE)) []
End

Definition div_exn_v_def:
  div_exn_v = Conv (SOME (div_tag, NONE)) []
End

Definition subscript_exn_v_def:
  subscript_exn_v = Conv (SOME (subscript_tag, NONE)) []
End

Definition build_rec_env_def:
  build_rec_env funs cl_env add_to_env =
    FOLDR (λ(f,x,e) env'. (f, Recclosure cl_env funs f) :: env')
      add_to_env funs
End

Definition ctor_same_type_def:
  (ctor_same_type (SOME (_,t)) (SOME (_,t')) ⇔ t = t') ∧
  (ctor_same_type NONE NONE ⇔ T) ∧
  (ctor_same_type _ _ ⇔ F)
End

Definition do_cmp_def:
  do_cmp (Litv l1) (Litv l2) = compare_lit l1 l2 ∧
  do_cmp (Loc b1 l1) (Loc b2 l2) =
    (if b1 ∧ b2 then Cmp_val (if l1 = l2 then 0 else 1) else Cmp_type_error) ∧
  do_cmp (Conv cn1 vs1) (Conv cn2 vs2) =
    (if ¬ctor_same_type cn1 cn2 then Cmp_type_error
     else if cn1 = cn2 ∧ LENGTH vs1 = LENGTH vs2 then do_cmp_list vs1 vs2
     else if ctor_same_type cn1 (SOME (0,NONE)) then Cmp_val 1
     else if cn1 = cn2 then Cmp_val (compare_int (&LENGTH vs1) (&LENGTH vs2))
     else if NULL vs1 ∧ ¬NULL vs2 then Cmp_val (-1)
     else if ¬NULL vs1 ∧ NULL vs2 then Cmp_val 1
     else case (cn1,cn2) of
       (SOME (tag1,_), SOME (tag2,_)) =>
         Cmp_val (compare_int (&tag1) (&tag2))
     | _ => Cmp_type_error) ∧
  do_cmp (Vectorv vs1) (Vectorv vs2) =
    (if LENGTH vs1 = LENGTH vs2 then do_cmp_list vs1 vs2
     else Cmp_val (compare_int (&LENGTH vs1) (&LENGTH vs2))) ∧
  do_cmp (Closure _ _ _) (Closure _ _ _) = Cmp_val 0 ∧
  do_cmp (Closure _ _ _) (Recclosure _ _ _) = Cmp_val 0 ∧
  do_cmp (Recclosure _ _ _) (Closure _ _ _) = Cmp_val 0 ∧
  do_cmp (Recclosure _ _ _) (Recclosure _ _ _) = Cmp_val 0 ∧
  do_cmp _ _ = Cmp_type_error ∧
  do_cmp_list [] [] = Cmp_val 0 ∧
  do_cmp_list [] (_::ys) = Cmp_val (-1) ∧
  do_cmp_list (_::xs) [] = Cmp_val 1 ∧
  do_cmp_list (x::xs) (y::ys) =
    (case do_cmp x y of
       Cmp_type_error => Cmp_type_error
     | Cmp_val n => if n = 0 then do_cmp_list xs ys else Cmp_val n)
End

(* Do an application *)
Definition do_opapp_def:
  do_opapp vs =
  case vs of
    | [Closure env n e; v] =>
      SOME (env with v updated_by (\env. (n,v) :: env), e)
    | [Recclosure env funs n; v] =>
      if ALL_DISTINCT (MAP FST funs) then
        (case find_recfun n funs of
         | SOME (n,e) => SOME (env with v :=
             (n,v) :: build_rec_env funs env env.v, e)
         | NONE => NONE)
      else NONE
    | _ => NONE
End

Definition v_to_list_def:
  (v_to_list (Conv (SOME (cid, tid)) []) =
   if cid = nil_tag ∧ tid = SOME list_id then
     SOME []
   else NONE)
  ∧
  (v_to_list (Conv (SOME (cid, tid)) [v1;v2]) =
   if cid = cons_tag ∧ tid = SOME list_id then
     (case v_to_list v2 of
      | SOME vs => SOME (v1::vs)
      | NONE => NONE)
   else NONE)
  ∧
  (v_to_list _ = NONE)
End

Definition list_to_v_def:
  (list_to_v [] = Conv (SOME (nil_tag, SOME list_id)) []) ∧
  (list_to_v (x::xs) =
    Conv (SOME (cons_tag, SOME list_id)) [x; list_to_v xs])
End

Definition v_to_char_list_def:
 (v_to_char_list (Conv (SOME (cid, tid)) []) =
  if cid = nil_tag ∧ tid = SOME list_id then
    SOME []
  else NONE)
 ∧
 (v_to_char_list (Conv (SOME (cid, tid)) [Litv (Char c);v]) =
  if cid = cons_tag ∧ tid = SOME list_id then
    (case v_to_char_list v of
     | SOME cs => SOME (c::cs)
     | NONE => NONE)
  else NONE)
 ∧
 (v_to_char_list _ = NONE)
End

Definition vs_to_string_def:
  (vs_to_string [] = SOME «») ∧
  (vs_to_string (Litv(StrLit s1)::vs) =
   case vs_to_string vs of
   | SOME s2 => SOME (s1 ^ s2)
   | _ => NONE) ∧
  (vs_to_string _ = NONE)
End

Definition v_to_mlstring_def:
  v_to_mlstring lv =
    case lv of
    | Litv (StrLit s) => SOME s
    | _ => NONE
End

Definition v_to_words_def:
  v_to_words lv = some ns. v_to_list lv = SOME (MAP (Litv o Word64) ns)
End

Definition check_type_def:
  check_type BoolT v = (v = Boolv T ∨ v = Boolv F) ∧
  check_type IntT v = (∃i. v = Litv (IntLit i)) ∧
  check_type CharT v = (∃c. v = Litv (Char c)) ∧
  check_type StrT v = (∃s. v = Litv (StrLit s)) ∧
  check_type (WordT W8) v = (∃w. v = Litv (Word8 w)) ∧
  check_type (WordT W64) v = (∃w. v = Litv (Word64 w)) ∧
  check_type Float64T v = (∃w. v = Litv (Float64 w))
End

Definition dest_Litv_def:
  dest_Litv (Litv v) = SOME v ∧
  dest_Litv _ = NONE
End

Definition the_Litv_Float64_def:
  the_Litv_Float64 (Litv (Float64 w)) = w
End

Definition do_test_def:
  do_test Equal ty v1 v2 =
    (if check_type ty v1 ∧ check_type ty v2 then
       (if ty = Float64T
        then Eq_val (fp64_equal (the_Litv_Float64 v1) (the_Litv_Float64 v2))
        else case do_cmp v1 v2 of
          Cmp_type_error => Eq_type_error
        | Cmp_val n => Eq_val (n = 0))
     else Eq_type_error) ∧
  do_test (Compare cmp) ty v1 v2 =
    (case (ty, dest_Litv v1, dest_Litv v2) of
     | (IntT,     SOME (IntLit i),  SOME (IntLit j))  => Eq_val (int_cmp cmp i j)
     | (CharT,    SOME (Char c),    SOME (Char d))    => Eq_val (num_cmp cmp (ORD c) (ORD d))
     | (WordT W8, SOME (Word8 w),   SOME (Word8 v))   => Eq_val (num_cmp cmp (w2n w) (w2n v))
     | (Float64T, SOME (Float64 w), SOME (Float64 v)) => Eq_val (fp_cmp cmp w v)
     | (StrT,     SOME (StrLit s),  SOME (StrLit t))  => Eq_val (str_cmp F cmp s t)
     | _ => Eq_type_error) ∧
  do_test (AltCompare cmp) ty v1 v2 =
    (case (ty, dest_Litv v1, dest_Litv v2) of
     | (StrT,     SOME (StrLit s),  SOME (StrLit t))  => Eq_val (str_cmp T cmp s t)
     | _ => Eq_type_error)
End

Definition v_to_flat_def:
  v_to_flat (semanticPrimitives$Litv v) = flatSem$Litv v ∧
  v_to_flat (Conv x y) =
    (if Conv x y = Boolv T then Boolv T else
     if Conv x y = Boolv F then Boolv F else Vectorv []) ∧
  v_to_flat _ = Vectorv []
End

Definition flat_to_v_def:
  flat_to_v (flatSem$Litv v) = semanticPrimitives$Litv v ∧
  flat_to_v (Conv x y) =
    (if Conv x y = Boolv T then Boolv T else
     if Conv x y = Boolv F then Boolv F else Vectorv []) ∧
  flat_to_v _ = Vectorv []
End

Datatype:
  dest_thunk_ret
    = BadRef
    | NotThunk
    | IsThunk thunk_mode v
End

Definition dest_thunk_def:
  dest_thunk [Loc b n] st =
    (case store_lookup n st of
     | NONE => BadRef
     | SOME (Thunk Evaluated v) =>
         if b then BadRef else IsThunk Evaluated v
     | SOME (Thunk NotEvaluated v) =>
         if b then BadRef else IsThunk NotEvaluated v
     | SOME _ => NotThunk) ∧
  dest_thunk vs st = NotThunk
End

Definition update_thunk_def:
  update_thunk [Loc F n] st [v] =
    (case dest_thunk [v] st of
     | NotThunk => store_assign n (Thunk Evaluated v) st
     | _ => NONE) ∧
  update_thunk _ st _ = NONE
End

Definition bad_thunk_update_def:
  bad_thunk_update m v refs ⇔
    m = Evaluated ∧ dest_thunk [v] refs ≠ NotThunk
End

Definition index_witness_length_def:
  index_witness_length refs (Vectorv vs) = SOME (256 * LENGTH vs) /\
  index_witness_length refs (Litv (StrLit str)) = SOME (32 * strlen str) /\
  index_witness_length refs (Loc _ n) =
    (case store_lookup n refs of
       SOME (Varray vs) => SOME (256 * LENGTH vs)
     | SOME (W8array ws) => SOME (32 * LENGTH ws)
     | _ => NONE) /\
  index_witness_length refs v = NONE
End

Definition do_app_def:
  do_app s op (vs:flatSem$v list) =
  case (op, vs) of
  | (Src Equality, [v1; v2]) =>
    (case do_cmp v1 v2 of
     | Cmp_type_error => NONE
     | Cmp_val n => SOME (s, Rval (Boolv (n = 0))))
  | (Src PolyCompare, [v1; v2]) =>
    (case do_cmp v1 v2 of
     | Cmp_type_error => NONE
     | Cmp_val n => SOME (s, Rval (Litv (IntLit n))))
  | (Src PtrEq, [v1; v2]) =>
    (case do_cmp v1 v2 of
     | Cmp_type_error => NONE
     | Cmp_val n =>
         SOME (s with ptr_eq_oracle :=
                 (0 =+ shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle,
               Rval (Boolv (n = 0 ∧ s.ptr_eq_oracle 0 0))))
  | (Src (Test test test_ty), [v1; v2]) =>
    (case do_test test test_ty v1 v2 of
     | Eq_type_error => NONE
     | Eq_val b => SOME (s, Rval (Boolv b)))
  | (Src (Arith a ty), vs) =>
    (let vs = MAP flat_to_v vs in
       if EVERY (check_type ty) vs then
         (case do_arith a ty vs of
          | SOME (INR res) => SOME (s, Rval (v_to_flat res))
          | SOME (INL exn) => SOME (s, Rerr (Rraise div_exn_v))
          | NONE           => NONE)
       else NONE)
  | (Src (UnsafeIndexArith a), vs) =>
    (case vs of
       Litv (IntLit i1) :: Litv (IntLit i2) :: witnesses =>
         (case backendProps$unsafe_index_bound
                 (index_witness_length s.refs) witnesses of
            NONE => NONE
          | SOME bound =>
              if index_in_bounds bound i1 /\ index_in_bounds bound i2 then
                (case do_arith a IntT
                        [semanticPrimitives$Litv (IntLit i1);
                         semanticPrimitives$Litv (IntLit i2)] of
                   SOME (INR (semanticPrimitives$Litv (IntLit result))) =>
                     if index_in_bounds bound result then
                       SOME (s, Rval (Litv (IntLit result))) else NONE
                 | SOME (INL exn) => SOME (s, Rerr (Rraise div_exn_v))
                 | _ => NONE)
              else NONE)
     | _ => NONE)
  | (Src (UnsafeIndexTest test), vs) =>
    (case vs of
       Litv (IntLit i1) :: Litv (IntLit i2) :: witnesses =>
         (case backendProps$unsafe_index_bound
                 (index_witness_length s.refs) witnesses of
            NONE => NONE
          | SOME bound =>
              if index_in_bounds bound i1 /\ index_in_bounds bound i2 then
                (case do_test test IntT
                        (semanticPrimitives$Litv (IntLit i1))
                        (semanticPrimitives$Litv (IntLit i2)) of
                   Eq_val result => SOME (s, Rval (Boolv result))
                 | Eq_type_error => NONE)
              else NONE)
     | _ => NONE)
  | (Src (FromTo ty1 ty2), [v]) =>
    (let v = flat_to_v v in
       if check_type ty1 v then
         (case do_conversion v ty1 ty2 of
          | SOME (INR res) => SOME (s, Rval (v_to_flat res))
          | SOME (INL exn) => SOME (s, Rerr (Rraise chr_exn_v))
          | NONE           => NONE)
       else NONE)
  | (Src Opassign, [Loc _ lnum; v]) =>
    (case store_assign lnum (Refv v) s.refs of
     | SOME s' => SOME (s with refs := s', Rval Unitv)
     | NONE => NONE)
  | (Src Opref, [v]) =>
    let (s',n) = (store_alloc (Refv v) s.refs) in
      SOME (s with refs := s', Rval (Loc T n))
  | (Src Aw8alloc, [Litv (IntLit n); Litv (Word8 w)]) =>
    if n < 0 then
      SOME (s, Rerr (Rraise subscript_exn_v))
    else
      let (s',lnum) =
        store_alloc (W8array (REPLICATE (Num (ABS n)) w)) s.refs
      in
        SOME (s with refs := s', Rval (Loc T lnum))
  | (Src Aw8sub, [Loc _ lnum; Litv (IntLit i)]) =>
    (case store_lookup lnum s.refs of
     | SOME (W8array ws) =>
       if i < 0 then
         SOME (s, Rerr (Rraise subscript_exn_v))
       else
         let n = (Num (ABS i)) in
           if n >= LENGTH ws then
             SOME (s, Rerr (Rraise subscript_exn_v))
           else
             SOME (s, Rval (Litv (Word8 (EL n ws))))
     | _ => NONE)
  | (Src Aw8sub_unsafe, [Loc _ lnum; Litv (IntLit i)]) =>
    (case store_lookup lnum s.refs of
     | SOME (W8array ws) =>
       if i < 0 then
         NONE
       else
         let n = (Num (ABS i)) in
           if n >= LENGTH ws then
             NONE
           else
             SOME (s, Rval (Litv (Word8 (EL n ws))))
     | _ => NONE)
  | (Src Aw8ScanEq, [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w); Loc _ lnum]) =>
        (case store_lookup lnum s.refs of
            SOME (W8array ws) =>
              if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws then
                SOME (s, Rval (Litv (IntLit
                  (&(if Num end ≤ Num start then Num end else Num start +
                    LENGTH (FST (SPLITP (\x. x = w)
                      (DROP (Num start) (TAKE (Num end) ws)))))))))
              else SOME (s, Rerr (Rraise subscript_exn_v))
          | _ => NONE
        )
  | (Src Aw8ScanNeq, [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w); Loc _ lnum]) =>
        (case store_lookup lnum s.refs of
            SOME (W8array ws) =>
              if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws then
                SOME (s, Rval (Litv (IntLit
                  (&(if Num end ≤ Num start then Num end else Num start +
                    LENGTH (FST (SPLITP (\x. x ≠ w)
                      (DROP (Num start) (TAKE (Num end) ws)))))))))
              else SOME (s, Rerr (Rraise subscript_exn_v))
          | _ => NONE
        )
  | (Src Aw8length, [Loc _ n]) =>
    (case store_lookup n s.refs of
     | SOME (W8array ws) =>
       SOME (s,Rval (Litv(IntLit(int_of_num(LENGTH ws)))))
     | _ => NONE)
  | (Src Aw8update, [Loc _ lnum; Litv(IntLit i); Litv(Word8 w)]) =>
    (case store_lookup lnum s.refs of
     | SOME (W8array ws) =>
       if i < 0 then
         SOME (s, Rerr (Rraise subscript_exn_v))
       else
         let n = (Num (ABS i)) in
           if n >= LENGTH ws then
             SOME (s, Rerr (Rraise subscript_exn_v))
           else
             (case store_assign lnum (W8array (LUPDATE w n ws)) s.refs of
              | NONE => NONE
              | SOME s' => SOME (s with refs := s', Rval Unitv))
     | _ => NONE)
  | (Src Aw8update_unsafe, [Loc _ lnum; Litv(IntLit i); Litv(Word8 w)]) =>
    (case store_lookup lnum s.refs of
     | SOME (W8array ws) =>
       if i < 0 then
         NONE
       else
         let n = (Num (ABS i)) in
           if n >= LENGTH ws then
             NONE
           else
             (case store_assign lnum (W8array (LUPDATE w n ws)) s.refs of
              | NONE => NONE
              | SOME s' => SOME (s with refs := s', Rval Unitv))
     | _ => NONE)
  | (Src Aw8subBit, [Loc _ lnum; Litv (IntLit i)]) =>
    (case store_lookup lnum s.refs of
     | SOME (W8array ws) =>
       if 0 ≤ i ∧ i < 8 * &LENGTH ws then
         SOME (s, Rval (Boolv ((EL (Num i DIV 8) ws) ' (Num i MOD 8))))
       else SOME (s, Rerr (Rraise subscript_exn_v))
     | _ => NONE)
  | (Src Aw8updateBit, [Loc _ lnum; Litv (IntLit i); v]) =>
    (case store_lookup lnum s.refs of
     | SOME (W8array ws) =>
       if ¬(v = Boolv T ∨ v = Boolv F) then NONE else
       if 0 ≤ i ∧ i < 8 * &LENGTH ws then
         (case store_assign lnum
                 (W8array (LUPDATE (((Num i MOD 8) :+ (v = Boolv T))
                                    (EL (Num i DIV 8) ws))
                                   (Num i DIV 8) ws)) s.refs of
          | NONE => NONE
          | SOME s' => SOME (s with refs := s', Rval Unitv))
       else SOME (s, Rerr (Rraise subscript_exn_v))
     | _ => NONE)
  | (Src Aw8subBit_unsafe, [Loc _ lnum; Litv (IntLit i)]) =>
    (case store_lookup lnum s.refs of
     | SOME (W8array ws) =>
       if 0 ≤ i ∧ i < 8 * &LENGTH ws then
         SOME (s, Rval (Boolv ((EL (Num i DIV 8) ws) ' (Num i MOD 8))))
       else NONE
     | _ => NONE)
  | (Src Aw8updateBit_unsafe, [Loc _ lnum; Litv (IntLit i); v]) =>
    (case store_lookup lnum s.refs of
     | SOME (W8array ws) =>
       if 0 ≤ i ∧ i < 8 * &LENGTH ws ∧ (v = Boolv T ∨ v = Boolv F) then
         (case store_assign lnum
                 (W8array (LUPDATE (((Num i MOD 8) :+ (v = Boolv T))
                                    (EL (Num i DIV 8) ws))
                                   (Num i DIV 8) ws)) s.refs of
          | NONE => NONE
          | SOME s' => SOME (s with refs := s', Rval Unitv))
       else NONE
     | _ => NONE)
  | (Src CopyStrStr, [Litv(StrLit str);Litv(IntLit off);Litv(IntLit len)]) =>
      SOME (s,
      (case copy_array (explode str,off) len NONE of
        NONE => Rerr (Rraise subscript_exn_v)
      | SOME cs => Rval (Litv(StrLit(implode cs)))))
  | (Src CopyStrAw8, [Litv(StrLit str);Litv(IntLit off);Litv(IntLit len);
                  Loc _ dst;Litv(IntLit dstoff)]) =>
      (case store_lookup dst s.refs of
        SOME (W8array ws) =>
          (case copy_array (explode str,off) len (SOME(ws_to_chars ws,dstoff)) of
            NONE => SOME (s, Rerr (Rraise subscript_exn_v))
          | SOME cs =>
            (case store_assign dst (W8array (chars_to_ws cs)) s.refs of
              SOME s' =>  SOME (s with refs := s', Rval Unitv)
            | _ => NONE))
      | _ => NONE)
  | (Src CopyAw8Str, [Loc _ src;Litv(IntLit off);Litv(IntLit len)]) =>
    (case store_lookup src s.refs of
      SOME (W8array ws) =>
      SOME (s,
        (case copy_array (ws,off) len NONE of
          NONE => Rerr (Rraise subscript_exn_v)
        | SOME ws => Rval (Litv(StrLit(implode (ws_to_chars ws))))))
    | _ => NONE)
  | (Src CopyAw8Aw8, [Loc _ src;Litv(IntLit off);Litv(IntLit len);
                  Loc _ dst;Litv(IntLit dstoff)]) =>
    (case (store_lookup src s.refs, store_lookup dst s.refs) of
      (SOME (W8array ws), SOME (W8array ds)) =>
        (case copy_array (ws,off) len (SOME(ds,dstoff)) of
          NONE => SOME (s, Rerr (Rraise subscript_exn_v))
        | SOME ws =>
            (case store_assign dst (W8array ws) s.refs of
              SOME s' => SOME (s with refs := s', Rval Unitv)
            | _ => NONE))
    | _ => NONE)
  | (Src CopyVecVec, [Vectorv vs;Litv(IntLit off);Litv(IntLit len)]) =>
      SOME (s,
      (case copy_array (vs,off) len NONE of
        NONE => Rerr (Rraise subscript_exn_v)
      | SOME cs => Rval (Vectorv cs)))
  | (Src CopyVecArr, [Vectorv vs;Litv(IntLit off);Litv(IntLit len);
                  Loc _ dst;Litv(IntLit dstoff)]) =>
      (case store_lookup dst s.refs of
        SOME (Varray ws) =>
          (case copy_array (vs,off) len (SOME(ws,dstoff)) of
            NONE => SOME (s, Rerr (Rraise subscript_exn_v))
          | SOME cs =>
            (case store_assign dst (Varray cs) s.refs of
              SOME s' =>  SOME (s with refs := s', Rval Unitv)
            | _ => NONE))
      | _ => NONE)
  | (Src CopyArrVec, [Loc _ src;Litv(IntLit off);Litv(IntLit len)]) =>
    (case store_lookup src s.refs of
      SOME (Varray ws) =>
      SOME (s,
        (case copy_array (ws,off) len NONE of
          NONE => Rerr (Rraise subscript_exn_v)
        | SOME ws => Rval (Vectorv ws)))
    | _ => NONE)
  | (Src CopyArrArr, [Loc _ src;Litv(IntLit off);Litv(IntLit len);
                  Loc _ dst;Litv(IntLit dstoff)]) =>
    (case (store_lookup src s.refs, store_lookup dst s.refs) of
      (SOME (Varray ws), SOME (Varray ds)) =>
        (case copy_array (ws,off) len (SOME(ds,dstoff)) of
          NONE => SOME (s, Rerr (Rraise subscript_exn_v))
        | SOME ws =>
            (case store_assign dst (Varray ws) s.refs of
              SOME s' => SOME (s with refs := s', Rval Unitv)
            | _ => NONE))
    | _ => NONE)
  | (Src XorAw8Str_unsafe, [Loc _ dst; Litv (StrLit str_arg)]) =>
    (case store_lookup dst s.refs of
     | SOME (W8array ds) =>
         (case xor_bytes (MAP (n2w o ORD) (explode str_arg)) ds of
          | NONE => NONE
          | SOME new_bs =>
              (case store_assign dst (W8array new_bs) s.refs of
               | NONE => NONE
               | SOME s' => SOME (s with refs := s', Rval Unitv)))
     | _ => NONE)
  | (Src Implode, [v]) =>
    (case v_to_char_list v of
     | SOME ls =>
       SOME (s, Rval (Litv (StrLit (implode ls))))
     | NONE => NONE)
  | (Src Explode, [Litv (StrLit str)]) =>
    (SOME (s, Rval (list_to_v (MAP (\c. Litv (Char c)) (explode str)))))
  | (Src Strsub, [Litv (StrLit str); Litv (IntLit i)]) =>
    if i < 0 then
      SOME (s, Rerr (Rraise subscript_exn_v))
    else
      let n = (Num (ABS i)) in
        if n >= strlen str then
          SOME (s, Rerr (Rraise subscript_exn_v))
        else
          SOME (s, Rval (Litv (Char (strsub str n))))
  | (Src Strsub_unsafe, [Litv (StrLit str); Litv (IntLit i)]) =>
    if 0 ≤ i ∧ Num i < strlen str then
      SOME (s, Rval (Litv (Char (strsub str (Num i)))))
    else
      NONE
  | (Src StrScanEq, [Litv (IntLit start); Litv (IntLit end); Litv (Char c); Litv (StrLit str)]) =>
        if 0 ≤ start ∧ start ≤ &strlen str ∧ 0 ≤ end ∧ end ≤ &strlen str then
          SOME (s, Rval (Litv (IntLit (&scan_eq (Num start) (Num end) c str))))
        else SOME (s, Rerr (Rraise subscript_exn_v))
  | (Src StrScanNeq, [Litv (IntLit start); Litv (IntLit end); Litv (Char c); Litv (StrLit str)]) =>
        if 0 ≤ start ∧ start ≤ &strlen str ∧ 0 ≤ end ∧ end ≤ &strlen str then
          SOME (s, Rval (Litv (IntLit (&scan_neq (Num start) (Num end) c str))))
        else SOME (s, Rerr (Rraise subscript_exn_v))
  | (Src Strlen, [Litv (StrLit str)]) =>
    SOME (s, Rval (Litv(IntLit(int_of_num(strlen str)))))
  | (Src Strcat, [v]) =>
      (case v_to_list v of
        SOME vs =>
          (case vs_to_string vs of
            SOME str =>
              SOME (s, Rval (Litv(StrLit str)))
          | _ => NONE)
      | _ => NONE)
  | (Src VfromList, [v]) =>
    (case v_to_list v of
     | SOME vs =>
       SOME (s, Rval (Vectorv vs))
     | NONE => NONE)
  | (Src Vsub, [Vectorv vs; Litv (IntLit i)]) =>
    if i < 0 then
      SOME (s, Rerr (Rraise subscript_exn_v))
    else
      let n = (Num (ABS i)) in
        if n >= LENGTH vs then
          SOME (s, Rerr (Rraise subscript_exn_v))
        else
          SOME (s, Rval (EL n vs))
  | (Src Vsub_unsafe, [Vectorv vs; Litv (IntLit i)]) =>
    if 0 ≤ i ∧ Num i < LENGTH vs then
      SOME (s, Rval (EL (Num i) vs))
    else
      NONE
  | (Src Vlength, [Vectorv vs]) =>
    SOME (s, Rval (Litv (IntLit (int_of_num (LENGTH vs)))))
  | (Src Aalloc, [Litv (IntLit n); v]) =>
    if n < 0 then
      SOME (s, Rerr (Rraise subscript_exn_v))
    else
      let (s',lnum) =
        store_alloc (Varray (REPLICATE (Num (ABS n)) v)) s.refs
      in
        SOME (s with refs := s', Rval (Loc T lnum))
  | (Src AallocFixed, vs) =>
    let (s',lnum) =
      store_alloc (Varray vs) s.refs
    in
      SOME (s with refs := s', Rval (Loc T lnum))
  | (Src Asub, [Loc _ lnum; Litv (IntLit i)]) =>
    (case store_lookup lnum s.refs of
     | SOME (Varray vs) =>
     if i < 0 then
       SOME (s, Rerr (Rraise subscript_exn_v))
     else
       let n = (Num (ABS i)) in
         if n >= LENGTH vs then
           SOME (s, Rerr (Rraise subscript_exn_v))
         else
           SOME (s, Rval (EL n vs))
     | _ => NONE)
  | (Src Asub_unsafe, [Loc _ lnum; Litv (IntLit i)]) =>
    (case store_lookup lnum s.refs of
     | SOME (Varray vs) =>
     if i < 0 then
       NONE
     else
       let n = (Num (ABS i)) in
         if n >= LENGTH vs then
           NONE
         else
           SOME (s, Rval (EL n vs))
     | _ => NONE)
  | (Src Alength, [Loc _ n]) =>
      (case store_lookup n s.refs of
       | SOME (Varray ws) =>
         SOME (s,Rval (Litv (IntLit(int_of_num(LENGTH ws)))))
       | _ => NONE)
  | (Src Aupdate, [Loc _ lnum; Litv (IntLit i); v]) =>
    (case store_lookup lnum s.refs of
     | SOME (Varray vs) =>
     if i < 0 then
       SOME (s, Rerr (Rraise subscript_exn_v))
     else
       let n = (Num (ABS i)) in
         if n >= LENGTH vs then
           SOME (s, Rerr (Rraise subscript_exn_v))
         else
           (case store_assign lnum (Varray (LUPDATE v n vs)) s.refs of
            | NONE => NONE
            | SOME s' => SOME (s with refs := s', Rval Unitv))
     | _ => NONE)
  | (Src Aupdate_unsafe, [Loc _ lnum; Litv (IntLit i); v]) =>
    (case store_lookup lnum s.refs of
     | SOME (Varray vs) =>
     if i < 0 then
       NONE
     else
       let n = (Num (ABS i)) in
         if n >= LENGTH vs then
           NONE
         else
           (case store_assign lnum (Varray (LUPDATE v n vs)) s.refs of
            | NONE => NONE
            | SOME s' => SOME (s with refs := s', Rval Unitv))
     | _ => NONE)
  | (Src ListAppend, [x1; x2]) =>
    (case (v_to_list x1, v_to_list x2) of
     | (SOME xs, SOME ys) => SOME (s, Rval (list_to_v (xs ++ ys)))
     | _ => NONE)
  | (Src ConfigGC, [Litv (IntLit n1); Litv (IntLit n2)]) =>
       SOME (s, Rval Unitv)
  | (Src (FFI n), [Litv(StrLit conf); Loc _ lnum]) =>
    (case store_lookup lnum s.refs of
     | SOME (W8array ws) =>
       (case call_FFI s.ffi (ExtCall n) (MAP (λc. n2w(ORD c)) (explode conf)) ws of
        | FFI_final outcome => SOME(s, Rerr (Rabort (Rffi_error outcome)))
        | FFI_return t' ws' =>
          (case store_assign lnum (W8array ws') s.refs of
           | SOME s' => SOME (s with <| refs := s'; ffi := t'|>, Rval Unitv)
           | NONE => NONE))
     | _ => NONE)
  | (Src Opapp, _) => NONE (* handled specially in evaluate *)
  | (Src Eval, _) => NONE (* handled specially in evaluate *)
  | (Src (ThunkOp th_op), vs) =>
     (case (th_op,vs) of
      | (AllocThunk m, [v]) =>
          (if bad_thunk_update m v s.refs then NONE else
           let (r,n) = store_alloc (Thunk m v) s.refs in
             SOME (s with refs := r, Rval (Loc F n)))
      | (UpdateThunk m, [Loc F lnum; v]) =>
          (if bad_thunk_update m v s.refs then NONE else
           case store_assign lnum (Thunk m v) s.refs of
           | SOME r => SOME (s with refs := r, Rval (Conv NONE []))
           | NONE => NONE)
      | _ => NONE)
  | (Src _, _) => NONE (* remaining ast ops have no semantics in flatLang *)
  | (GlobalVarAlloc n, []) =>
    SOME (s with globals := s.globals ++ REPLICATE n NONE, Rval Unitv)
  | (GlobalVarInit n, [v]) =>
    if n < LENGTH s.globals ∧ IS_NONE (EL n s.globals) then
      SOME (s with globals := LUPDATE (SOME v) n s.globals, Rval Unitv)
    else
      NONE
  | (GlobalVarLookup n, []) =>
    if n < LENGTH s.globals ∧ IS_SOME (EL n s.globals) then
      SOME (s, Rval (THE (EL n s.globals)))
    else
      NONE
  | (TagLenEq n l, [Conv (SOME (tag,ty)) xs]) =>
    SOME (s, Rval (Boolv (encode_ctor_tag tag ty = n /\ LENGTH xs = l)))
  | (LenEq l, [Conv _ xs]) =>
    SOME (s, Rval (Boolv (LENGTH xs = l)))
  | (El n, [Conv _ vs]) =>
    (if n < LENGTH vs then SOME (s, Rval (EL n vs)) else NONE)
  | (El n, [Loc _ p]) =>
    (if n <> 0 then NONE else
       case store_lookup p s.refs of
       | SOME (Refv v) => SOME (s,Rval v)
       | _ => NONE)
  | (Id, [v1]) =>
    SOME (s, Rval v1)
  | _ => NONE
End

Definition do_if_def:
 (do_if v e1 e2 =
  if v = Boolv T then
    SOME e1
  else if v = Boolv F then
    SOME e2
  else
      NONE)
End

Theorem do_if_either_or:
   do_if v e1 e2 = SOME e ⇒ e = e1 ∨ e = e2
Proof
  simp [do_if_def]
  THEN1 (Cases_on `v = Boolv T`
  THENL [simp [],
    Cases_on `v = Boolv F` THEN simp []])
QED

Inductive pmatch_stamps_ok:
  ( (* exception constructors *)
    pmatch_stamps_ok (SOME (cn, NONE)) (SOME (cn', NONE)) n_ps n_vs) ∧
  ( (* constructors *)
        ty_id = ty_id' ∧ MEM (cn, n_ps) ctor_set ∧ MEM (cn', n_vs) ctor_set
  ==> pmatch_stamps_ok (SOME (cn, (SOME (ty_id, ctor_set))))
    (SOME (cn', SOME ty_id')) n_ps n_vs) ∧
  ( (* tuples *)
    n_ps = n_vs
  ==> pmatch_stamps_ok NONE NONE n_ps n_vs)
End

Definition pmatch_def:
  (pmatch s (Pvar x) v' bindings =
    (Match ((x,v') :: bindings))) ∧
  (pmatch s flatLang$Pany v' bindings = Match bindings) ∧
  (pmatch s (Plit l) (Litv l') bindings =
    if l = l' then
      Match bindings
    else if lit_same_type l l' then
      No_match
    else
      Match_type_error) ∧
  (pmatch s (Pcon stmp ps) (Conv stmp' vs) bindings =
    if ~ pmatch_stamps_ok stmp stmp' (LENGTH ps) (LENGTH vs) then
      Match_type_error
    else if OPTION_MAP FST stmp = OPTION_MAP FST stmp' ∧
       LENGTH ps = LENGTH vs then
      pmatch_list s ps vs bindings
    else
      No_match) ∧
  (pmatch s (Pas p i) v bindings =
    pmatch s p v ((i,v)::bindings)) ∧
  (pmatch s (Por p1 p2) v bindings =
    if PERM (pat_bindings p1) (pat_bindings p2) then
      case (pmatch s p1 v bindings, pmatch s p2 v []) of
      | (Match_type_error, _) => Match_type_error
      | (_, Match_type_error) => Match_type_error
      | (Match bindings', _) => Match bindings'
      | (No_match, No_match) => No_match
      | (No_match, Match binds) =>
          Match (reorder_bindings (pat_bindings p1) binds ++ bindings)
    else Match_type_error) ∧
  (pmatch s (Pref p) (Loc _ lnum) bindings =
    case store_lookup lnum s.refs of
    | SOME (Refv v) => pmatch s p v bindings
    | _ => Match_type_error) ∧
  (pmatch _ _ _ bindings = Match_type_error) ∧
  (pmatch_list s [] [] bindings = Match bindings) ∧
  (pmatch_list s (p::ps) (v::vs) bindings =
    case pmatch s p v bindings of
    | Match_type_error => Match_type_error
    | Match bindings' => pmatch_list s ps vs bindings'
    | No_match =>
      case pmatch_list s ps vs bindings of
      | Match_type_error => Match_type_error
      | _ => No_match) ∧
  (pmatch_list s _ _ bindings = Match_type_error)
Termination
  WF_REL_TAC `inv_image $< (\x. case x of INL (x,p,y,z) => pat_size p
                                        | INR (x,ps,y,z) => list_size pat_size ps)`
  \\ simp []
End

(* none of the patterns leads to a type error *)
Definition can_pmatch_all_def:
  can_pmatch_all s [] v = T ∧
  can_pmatch_all s (p::ps) v =
    (pmatch s p v [] ≠ Match_type_error ∧ can_pmatch_all s ps v)
End

Definition dec_clock_def:
  dec_clock s = s with clock := s.clock -1
End

Definition fix_clock_def:
  fix_clock s (s1,res) = (s1 with clock := MIN s.clock s1.clock,res)
End

Theorem fix_clock_IMP[local]:
  fix_clock s x = (s1,res) ==> s1.clock <= s.clock
Proof
  Cases_on `x` \\ fs [fix_clock_def] \\ rw [] \\ fs []
QED


Definition do_eval_def:
  do_eval (vs :v list) eval_config =
  (case vs of
    | [v1; v2] =>
      (case (v_to_mlstring v1, v_to_words v2) of
       | (SOME bytes, SOME data) =>
         let (st,decs) = eval_config.compile_oracle 0 in
         let new_oracle = shift_seq 1 eval_config.compile_oracle in
         (case eval_config.compile st decs of
          | SOME (bytes',data',st') =>
            if bytes = bytes' ∧ data = data' ∧ decs <> [] ∧
                FST (new_oracle 0) = st' then
              SOME (decs, eval_config with compile_oracle := new_oracle, Unitv)
            else NONE
          | _ => NONE)
       | _ => NONE)
    | _ => NONE)
End

Definition AppUnit_def:
  AppUnit x = flatLang$App None (Src Opapp) [x; Con None NONE []]
End

Definition exp_alt_size_def[simp]:
  exp_alt_size (Raise a0 a1) = 1 + (tra_size a0 + exp_alt_size a1) ∧
  exp_alt_size (Handle a0 a1 a2) =
  1 + (tra_size a0 + (exp_alt_size a1 + exp3_alt_size a2)) ∧
  exp_alt_size (Lit a0 a1) = 1 + (tra_size a0 + lit_size a1) ∧
  exp_alt_size (Con a0 a1 a2) =
  1 +
  (tra_size a0 +
   (option_size (pair_size (λx. x) (option_size (λx. x))) a1 +
    exp6_alt_size a2)) ∧
  exp_alt_size (Var_local a0 a1) = 1 + (tra_size a0 + mlstring_size a1) ∧
  exp_alt_size (Fun a0 a1 a2) =
  1 + (mlstring_size a0 + (mlstring_size a1 + exp_alt_size a2)) ∧
  exp_alt_size (App a0 a1 a2) =
  1 + (tra_size a0 + (op_size a1 + exp6_alt_size a2))
    + (if a1 = Src (ThunkOp ForceThunk) then 100 else 0) ∧
  exp_alt_size (If a0 a1 a2 a3) =
  1 + (tra_size a0 + (exp_alt_size a1 + (exp_alt_size a2 + exp_alt_size a3))) ∧
  exp_alt_size (Mat a0 a1 a2) =
  1 + (tra_size a0 + (exp_alt_size a1 + exp3_alt_size a2)) ∧
  exp_alt_size (Let a0 a1 a2 a3) =
  1 +
  (tra_size a0 +
   (option_size mlstring_size a1 + (exp_alt_size a2 + exp_alt_size a3))) ∧
  exp_alt_size (Letrec a0 a1 a2) =
  1 + (mlstring_size a0 + (exp1_alt_size a1 + exp_alt_size a2)) ∧
  exp_alt_size (Tick a0 a1) = 1 + (tra_size a0 + exp_alt_size a1) ∧
  exp_alt_size (Join a0 a1 a2 a3) =
  1 + (tra_size a0 + (list_size mlstring_size a1 +
       (exp_alt_size a2 + exp_alt_size a3))) ∧
  exp_alt_size (Exit a0 a1 a2) = 1 + (tra_size a0 + (a1 + exp6_alt_size a2)) ∧
  exp1_alt_size [] = 0 ∧
  exp1_alt_size (a0::a1) = 1 + (exp2_alt_size a0 + exp1_alt_size a1) ∧
  exp2_alt_size (a0,a1) = 1 + (mlstring_size a0 + exp4_alt_size a1) ∧
  exp3_alt_size [] = 0 ∧
  exp3_alt_size (a0::a1) = 1 + (exp5_alt_size a0 + exp3_alt_size a1) ∧
  exp4_alt_size (a0,a1) = 1 + (mlstring_size a0 + exp_alt_size a1) ∧
  exp5_alt_size (a0,a1) = 1 + (pat_size a0 + exp7_alt_size a1) ∧
  exp7_alt_size (a0,a1) = 1 + (exp8_alt_size a0 + exp_alt_size a1) ∧
  exp8_alt_size NONE = 0 ∧
  exp8_alt_size (SOME a0) = 1 + exp_alt_size a0 ∧
  exp6_alt_size [] = 0 ∧
  exp6_alt_size (a0::a1) = 1 + (exp_alt_size a0 + exp6_alt_size a1)
End

Theorem exp6_alt_size:
  exp6_alt_size xs = LENGTH xs + SUM (MAP exp_alt_size xs)
Proof
  Induct_on `xs` \\ simp []
QED

Definition dec_alt_size_def[simp]:
  dec_alt_size a = 1 + exp_alt_size a
End

Definition evaluate_def:
  (evaluate (env:v flatSem$environment) ^s ([]:flatLang$exp list) =
    (s,Rval [])) ∧
  (evaluate env s (e1::e2::es) =
    case fix_clock s (evaluate env s [e1]) of
    | (s, Rval v) =>
        (case evaluate env s (e2::es) of
         | (s, Rval vs) => (s, Rval (HD v::vs))
         | res => res)
    | res => res) ∧
  (evaluate env s [Lit _ l] = (s, Rval [Litv l])) ∧
  (evaluate env s [Raise _ e] =
   case evaluate env s [e] of
   | (s, Rval v) => (s, Rerr (Rraise (Exn (HD v))))
   | res => res) ∧
  (evaluate env s [Handle _ e pes] =
   case fix_clock s (evaluate env s [e]) of
   | (s, Rerr (Rraise (Exn v))) =>
       if can_pmatch_all s (MAP FST pes) v then
         evaluate_match env s v pes v
       else (s, Rerr (Rabort Rtype_error))
   | (s, Rerr (Rraise (ExitTo n vs))) => (s, Rerr (Rabort Rtype_error))
   | res => res) ∧
  (evaluate env s [Con _ NONE es] =
    case evaluate env s (REVERSE es) of
      | (s, Rval vs) => (s,Rval [Conv NONE (REVERSE vs)])
      | res => res) ∧
  (evaluate env s [Con _ (SOME cn) es] =
    case evaluate env s (REVERSE es) of
      | (s, Rval vs) => (s, Rval [Conv (SOME cn) (REVERSE vs)])
      | res => res) ∧
  (evaluate env s [Var_local _ n] = (s,
   case ALOOKUP env.v n of
   | SOME v => Rval [v]
   | NONE => Rerr (Rabort Rtype_error))) ∧
  (evaluate env s [Fun _ n e] = (s, Rval [Closure env n e])) ∧
  (evaluate env s [App _ op es] =
   case fix_clock s (evaluate env s (REVERSE es)) of
   | (s, Rval vs) =>
       if op = Src Opapp then
         (case flatSem$do_opapp (REVERSE vs) of
          | SOME (env', e) =>
            if s.clock = 0 then
              (s, Rerr (Rabort Rtimeout_error))
            else
              stop_exits (evaluate env' (dec_clock s) [e])
          | NONE => (s, Rerr (Rabort Rtype_error)))
       else if op = Src Eval then
         (case do_eval (REVERSE vs) s.eval_config of
            | SOME (decs, eval_config, retv) =>
              let s = s with <| eval_config := eval_config
                              ; ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle |> in
              if s.clock = 0 then
                (s, Rerr (Rabort Rtimeout_error))
              else (case evaluate_decs (dec_clock s) decs of
               | (s, NONE) => (s, Rval [retv])
               | (s, SOME e) => (s, Rerr e))
          | NONE => (s, Rerr (Rabort Rtype_error)))
       else if op = Src (ThunkOp ForceThunk) then
         (case dest_thunk vs s.refs of
          | BadRef => (s, Rerr (Rabort Rtype_error))
          | NotThunk => (s, Rerr (Rabort Rtype_error))
          | IsThunk Evaluated v => (s, Rval [v])
          | IsThunk NotEvaluated f =>
             (case stop_exits (evaluate <| v := [(«f»,f)] |> s
                    [AppUnit (Var_local None «f»)]) of
              | (s, Rval vs2) =>
                  (case update_thunk vs s.refs vs2 of
                   | NONE => (s, Rerr (Rabort Rtype_error))
                   | SOME refs => (s with refs := refs, Rval vs2))
              | (s, Rerr e) => (s, Rerr e)))
       else
        (case (do_app s op (REVERSE vs)) of
         | NONE => (s, Rerr (Rabort Rtype_error))
         | SOME (s',r) => (s', exn_result (evaluate$list_result r)))
   | res => res) ∧
  (evaluate env s [If _ e1 e2 e3] =
   case fix_clock s (evaluate env s [e1]) of
   | (s, Rval vs) =>
     (case do_if (HD vs) e2 e3 of
      | SOME e => evaluate env s [e]
      | NONE => (s, Rerr (Rabort Rtype_error)))
   | res => res) ∧
  (evaluate env s [Mat _ e pes] =
   case fix_clock s (evaluate env s [e]) of
   | (s, Rval v) =>
       if can_pmatch_all s (MAP FST pes) (HD v) then
         evaluate_match env s (HD v) pes bind_exn_v
       else (s, Rerr (Rabort Rtype_error))
   | res => res) ∧
  (evaluate env s [Let _ n e1 e2] =
   case fix_clock s (evaluate env s [e1]) of
   | (s, Rval vs) => evaluate (env with v updated_by opt_bind n (HD vs)) s [e2]
   | res => res) ∧
  (evaluate env s [Letrec _ funs e] =
   if ALL_DISTINCT (MAP FST funs)
   then evaluate (env with v := build_rec_env funs env env.v) s [e]
   else (s, Rerr(Rabort Rtype_error))) ∧
  (evaluate env s [Tick _ e] =
   case evaluate env s [e] of
   | (s, Rval vs) =>
       if s.clock = 0 then (s, Rerr (Rabort Rtimeout_error))
       else (dec_clock s, Rval vs)
   | res => res) ∧
  (evaluate env s [Join _ xs rhs body] =
   case fix_clock s (evaluate env s [body]) of
   | (s, Rerr (Rraise (ExitTo n vs))) =>
       if n ≠ 0 then (s, Rerr (Rraise (ExitTo (n - 1) vs)))
       else if LENGTH xs = LENGTH vs ∧ ALL_DISTINCT xs then
         evaluate (env with v := ZIP (xs,vs) ++ env.v) s [rhs]
       else (s, Rerr (Rabort Rtype_error))
   | res => res) ∧
  (evaluate env s [Exit _ n es] =
   case evaluate env s (REVERSE es) of
   | (s, Rval vs) => (s, Rerr (Rraise (ExitTo n (REVERSE vs))))
   | res => res) ∧
  (* match v against the rows in turn; raise err if no row applies *)
  (evaluate_match env s v [] err = (s, Rerr (Rraise (Exn err)))) ∧
  (evaluate_match env s v ((p,g,e)::pes) err =
   if ALL_DISTINCT (pat_bindings p) then
     (case pmatch s p v [] of
      | Match_type_error => (s, Rerr (Rabort Rtype_error))
      | No_match => evaluate_match env s v pes err
      | Match env' =>
        (case g of
         | NONE => evaluate (env with v := env' ++ env.v) s [e]
         | SOME ge =>
           (case fix_clock s (evaluate (env with v := env' ++ env.v) s [ge]) of
            | (s, Rval vs) =>
                if HD vs = Boolv T then
                  evaluate (env with v := env' ++ env.v) s [e]
                else if HD vs = Boolv F ∧ can_pmatch_all s (MAP FST pes) v then
                  evaluate_match env s v pes err
                else (s, Rerr (Rabort Rtype_error))
            | res => res)))
   else (s, Rerr (Rabort Rtype_error))) ∧
  (evaluate_dec s e =
   case stop_exits (evaluate <| v := [] |> s [e]) of
   | (s, Rval x) =>
     if x = [Unitv] then
       (s, NONE)
     else
       (s, SOME (Rabort Rtype_error))
   | (s, Rerr e) => (s, SOME e)) ∧
  (evaluate_decs s [] = (s, NONE)) ∧
  (evaluate_decs s (d::ds) =
   case fix_clock s (evaluate_dec s d) of
   | (s, NONE) => evaluate_decs s ds
   | (s, SOME e) => (s, SOME e))
Termination
  wf_rel_tac `inv_image ($< LEX $<)
    (\x. case x of
        | INL (env,s,exps) => (s.clock, SUM (MAP exp_alt_size exps) + LENGTH exps)
        | (INR(INL(env,s,v,pes,err))) => (s.clock,exp3_alt_size pes + 1)
        | (INR(INR(INL(s,d)))) => (s.clock,dec_alt_size d + 1)
        | (INR(INR(INR(s,ds)))) => (s.clock,SUM (MAP dec_alt_size ds) + LENGTH ds + 1))`
  \\ simp [dec_clock_def]
  \\ rw []
  \\ imp_res_tac fix_clock_IMP
  \\ imp_res_tac do_if_either_or
  \\ fs []
  \\ simp [MAP_REVERSE, SUM_REVERSE, exp6_alt_size, AppUnit_def, char_size_def]
End

val eqs = LIST_CONJ (map TypeBase.case_eq_of
  [``:op``, ``:'a list``, ``:'a option``, ``:v``, ``:'a store_v``, ``:lit``,
   ``:eq_result``, ``:cmp_result``, ``:word_size``, ``:('a,'b) result``, ``:'a ffi_result``,
   ``:'a error_result``])

Theorem case_eq_thms =
  eqs

Theorem do_app_const:
  do_app s op vs = SOME (s',r) ⇒ s.clock = s'.clock
Proof
  Cases_on `op` \\ rw [do_app_def,AllCaseEqs()]
  \\ rpt (pairarg_tac \\ gvs []) \\ gvs []
  \\ Cases_on `a` \\ gvs [do_app_def,AllCaseEqs()]
  \\ rpt (pairarg_tac \\ gvs []) \\ gvs []
QED

Theorem evaluate_clock:
   (∀env ^s e r s2. evaluate env s e = (s2,r) ⇒ s2.clock ≤ s.clock) ∧
   (∀env ^s v pes err r s2.
      evaluate_match env s v pes err = (s2,r) ⇒ s2.clock ≤ s.clock) ∧
   (∀^s e r s2. evaluate_dec s e = (s2,r) ⇒ s2.clock ≤ s.clock) ∧
   (∀^s e r s2. evaluate_decs s e = (s2,r) ⇒ s2.clock ≤ s.clock)
Proof
  ho_match_mp_tac evaluate_ind >> rw[evaluate_def] >>
  every_case_tac >> fs[dec_clock_def, stop_exits_cases] >> rw[] >> rfs[] >>
  imp_res_tac fix_clock_IMP >> imp_res_tac do_app_const >> fs[]
QED

Theorem fix_clock_evaluate:
   fix_clock s (evaluate env s e) = evaluate env s e /\
   fix_clock s (evaluate_match env s v pes err) = evaluate_match env s v pes err /\
   fix_clock s (evaluate_dec s d) = evaluate_dec s d /\
   fix_clock s (evaluate_decs s ds) = evaluate_decs s ds
Proof
  Cases_on `evaluate env s e` \\ fs [fix_clock_def]
  \\ Cases_on `evaluate_match env s v pes err` \\ fs [fix_clock_def]
  \\ Cases_on `evaluate_dec s d` \\ fs [fix_clock_def]
  \\ Cases_on `evaluate_decs s ds` \\ fs [fix_clock_def]
  \\ imp_res_tac evaluate_clock
  \\ fs [MIN_DEF,theorem "state_component_equality"]
QED

Theorem evaluate_def[compute,allow_rebind] =
  REWRITE_RULE [fix_clock_evaluate] evaluate_def;

Theorem evaluate_ind[allow_rebind] =
  REWRITE_RULE [fix_clock_evaluate] evaluate_ind;

Definition initial_state_def:
  initial_state ffi k ec pe =
    <| clock       := k
     ; refs        := []
     ; ffi         := ffi
     ; globals     := []
     ; eval_config := ec
     ; ptr_eq_oracle := pe
     |> :('c,'ffi) flatSem$state
End

Definition semantics_def:
  semantics (ec:'c install_config) (ffi:'ffi ffi_state) pe prog =
    if ∃k. SND (evaluate_decs (initial_state ffi k ec pe) prog)
           = SOME (Rabort Rtype_error)
      then Fail
    else
    case some res.
      ∃k s r outcome.
        evaluate_decs (initial_state ffi k ec pe) prog = (s,r) ∧
        (case r of
         | SOME (Rabort (Rffi_error e)) => outcome = FFI_outcome e
         | SOME (Rabort _) => F
         | _ => outcome = Success) ∧
        res = Terminate outcome s.ffi.io_events
    of SOME res => res
     | NONE =>
       Diverge
         (lprefix_lub$build_lprefix_lub
           (IMAGE (λk. fromList
             (FST (evaluate_decs (initial_state ffi k ec pe) prog)).ffi.io_events)
               UNIV))
End

val _ = map (can delete_const)
  ["do_cmp_UNION_aux","do_cmp_UNION",
   "pmatch_UNION_aux","pmatch_UNION"];
