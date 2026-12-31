(*
  Definition of CakeML's type inferencer.
*)
Theory infer
Ancestors
  misc ast namespace typeSystem namespaceProps infer_t unify
  string primTypes ml_monadBase mlstring_namespace
Libs
  preamble

val _ = monadsyntax.temp_add_monadsyntax()
val _ = patternMatchesSyntax.temp_enable_pmatch();

val _ = monadsyntax.temp_enable_monad "st_ex";


Type err_var = (type_of ``primTypes$prim_tenv.t``)

(* What a constraint t1 = t2 is about; only used for error messages *)
Datatype:
  err_ctx =
    NoCtx
    (* descriptions that are printed before t1 and t2 *)
  | MismatchCtx mlstring mlstring
    (* arguments of this constructor *)
  | ConCtx ((mlstring,mlstring) id)
    (* locations of a function and its argument *)
  | AppCtx (locs option) (locs option)
    (* location of the expression that is matched against a single pattern *)
  | RhsCtx (locs option)
End

Datatype:
  loc_err_info = <| loc : locs option ;
                    err : err_var ;
                    ctx : err_ctx |>
End

Definition failwith_def:
  (failwith : loc_err_info -> α -> (β, γ, (locs option # α)) M) l msg =
    (\s. (M_failure (l.loc, msg), s))
End

Definition guard_def:
  guard P l msg = if P then return () else failwith l msg
End

Definition read_def:
  (read : (α, α, β) M) =
  \s. (M_success s, s)
End

Definition write_def:
  (write : α -> (α, unit, β) M) v =
  \s. (M_success (), v)
End

Definition lookup_st_ex_def:
  lookup_st_ex l err id ienv st =
    case msLookup ienv id of
    | NONE => (M_failure (l.loc, concat [«Undefined »; err; «: »; id_to_string id]), st)
    | SOME v => (M_success v, st)
End

Datatype:
  infer_st = <| next_uvar : num;
                subst : type_ident |-> infer_t ;
                next_id : num;
              |>
End

Definition fresh_uvar_def:
  (fresh_uvar : (infer_st, infer_t, α) M) =
  \s. (M_success (Infer_Tuvar s.next_uvar), s with <| next_uvar := s.next_uvar + 1 |>)
End

Definition n_fresh_uvar_def:
  n_fresh_uvar (n:num) =
  if n = 0 then
    return []
  else
    do v <- fresh_uvar;
       vs <- n_fresh_uvar (n - 1);
       return (v::vs)
    od
End

Definition n_fresh_id_def:
  n_fresh_id n =
  λs.
  (M_success (GENLIST (λx. s.next_id+x) n), s with next_id := s.next_id+n)
End

(* Doesn't reset the ID component *)
Definition init_infer_state_def:
  init_infer_state st = st with <| next_uvar := 0; subst := FEMPTY |>
End

Definition init_state_def:
  init_state =
  \st.
    (M_success (), init_infer_state st)
End

(* Error messages for type mismatches *)

(* adds the unification variables of a type to acc, in order of appearance *)
Definition get_uvars_def:
  (get_uvars (Infer_Tuvar n) acc = if MEM n acc then acc else acc ++ [n:num]) ∧
  (get_uvars (Infer_Tvar_db n) acc = acc) ∧
  (get_uvars (Infer_Tapp ts tc) acc = get_uvars_list ts acc) ∧
  (get_uvars_list [] acc = acc) ∧
  (get_uvars_list (t::ts) acc = get_uvars_list ts (get_uvars t acc))
End

Definition uvar_index_def:
  uvar_index n [] = 0:num ∧
  uvar_index n (m::ms) = if n = m:num then 0 else uvar_index n ms + 1
End

(* makes the names of the unification variables small *)
Definition rename_uvars_def:
  (rename_uvars ns (Infer_Tuvar n) = Infer_Tuvar (uvar_index n ns)) ∧
  (rename_uvars ns (Infer_Tvar_db n) = Infer_Tvar_db n) ∧
  (rename_uvars ns (Infer_Tapp ts tc) = Infer_Tapp (rename_uvars_list ns ts) tc) ∧
  (rename_uvars_list ns [] = []) ∧
  (rename_uvars_list ns (t::ts) = rename_uvars ns t :: rename_uvars_list ns ts)
End

(* t1 = t2 requires a type that contains itself *)
Definition circular_def:
  (circular t1 t2 =
     case t1 of
     | Infer_Tuvar n => t2 ≠ Infer_Tuvar n ∧ MEM n (get_uvars t2 [])
     | Infer_Tvar_db _ => F
     | Infer_Tapp ts1 tc1 =>
         case t2 of
         | Infer_Tuvar n => MEM n (get_uvars t1 [])
         | Infer_Tvar_db _ => F
         | Infer_Tapp ts2 tc2 => tc1 = tc2 ∧ circular_list ts1 ts2) ∧
  (circular_list [] ts2 = F) ∧
  (circular_list (t1::ts1) ts2 =
     case ts2 of
     | [] => F
     | t2::ts2 => circular t1 t2 ∨ circular_list ts1 ts2)
End

(* The location to blame, descriptions of the two types and the two types *)
Definition explain_mismatch_def:
  explain_mismatch l t1 t2 =
    case l.ctx of
    | MismatchCtx s1 s2 => (l.loc, concat [«: »; s1], concat [«, »; s2], t1, t2)
    | ConCtx cn =>
        if cn = Short «::» then
          (l.loc, «: the rest of the list has type»,
                  «, but its first element requires», t1, t2)
        else
          (l.loc, concat [«: an argument of »; id_to_string cn; « has type»],
                  «, but the expected type is», t1, t2)
    | AppCtx f_loc arg_loc =>
        (case t2 of
         | Infer_Tapp (arg::_) _ =>
             (let not_fun = (f_loc, «: this is not a function, it has type»,
                             «, but is applied to an argument of type», t1, arg)
              in
                case t1 of
                | Infer_Tuvar _ =>
                    (f_loc, «: this has type»,
                            «, but is applied to an argument of type», t1, arg)
                | Infer_Tapp (t::_) tc =>
                    if tc = Tfn_num then
                      (arg_loc, «: the argument has type»,
                                «, but the function expects», arg, t)
                    else not_fun
                | _ => not_fun)
         | _ => (l.loc, « between», « and», t1, t2))
    | _ => (l.loc, « between», « and», t1, t2)
End

Definition mismatch_def:
  mismatch l t1 t2 =
    let (loc, s1, s2, u1, u2) = explain_mismatch l t1 t2 in
    let ns = get_uvars u2 (get_uvars u1 []) in
    let str1 = inf_type_to_string l.err (rename_uvars ns u1) in
    let str2 = inf_type_to_string l.err (rename_uvars ns u2) in
      (loc : locs option,
       concat [«Type mismatch»; s1; « »; str1; s2; « »; str2;
               if circular t1 t2 then «; this would require an infinite type»
               else if str1 = str2 ∧ u1 ≠ u2 then
                 «; these are different types with the same name»
               else «»])
End

Definition add_constraint_def:
  add_constraint (l : loc_err_info) t1 t2 =
  \st.
    case t_unify st.subst t1 t2 of
      | NONE =>
          (M_failure (mismatch l (t_walkstar st.subst t1)
                                 (t_walkstar st.subst t2)), st)
      | SOME s =>
          (M_success (), st with <| subst := s |>)
End

Definition add_constraints_def:
(add_constraints l [] [] =
  return ()) ∧
(add_constraints l (t1::ts1) (t2::ts2) =
  do () <- add_constraint l t1 t2;
     () <- add_constraints l ts1 ts2;
     return ()
  od) ∧
(add_constraints l _ _ =
  failwith l («Internal error: Bad call to add_constraints»))
End

Definition get_next_uvar_def:
get_next_uvar =
  \st. (M_success st.next_uvar, st)
End

Definition apply_subst_def:
apply_subst t =
  do st <- read;
     return (t_walkstar st.subst t)
  od
End

Definition apply_subst_list_def:
apply_subst_list ts =
  do st <- read;
     return (MAP (t_walkstar st.subst) ts)
  od
End

(* The location of an expression *)
Definition exp_loc_def:
  exp_loc l e =
    case e of
    | Lannot _ (Locs p q) => SOME (Locs p q)
    | _ => l.loc
End

(* l for a constraint t1 = t2, with descriptions of t1 and t2 *)
Definition mismatch_info_def:
  mismatch_info l s1 s2 = l with ctx := MismatchCtx s1 s2
End

(* the same, but about the expression e *)
Definition exp_info_def:
  exp_info l e s1 s2 = l with <| loc := exp_loc l e; ctx := MismatchCtx s1 s2 |>
End

Definition app_info_def:
  app_info l op es =
    l with ctx :=
      (case op of
       | Opapp => (case es of
                   | [e1; e2] => AppCtx (exp_loc l e1) (exp_loc l e2)
                   | _ => NoCtx)
       | _ => NoCtx)
End

(* for matching the value of e against the patterns in pes *)
Definition match_info_def:
  match_info l e pes =
    l with ctx := (case pes of [_] => RhsCtx (exp_loc l e) | _ => NoCtx)
End

(* Patterns do not have locations: a pattern is located at the expression e to
   the right of its arrow, or at the matched expression if there is only one
   pattern, e.g. in let val (x,y) = f z in ... end *)
Definition pat_info_def:
  pat_info l e =
    l with loc := (case l.ctx of RhsCtx loc => loc | _ => exp_loc l e)
End

Definition pat_mismatch_info_def:
  pat_mismatch_info l e =
    mismatch_info (pat_info l e) «the value being matched has type»
      (case l.ctx of
       | RhsCtx _ => «but the pattern has type»
       | _ => «but the pattern before this expression has type»)
End

(* We use a state argument for the inferencer's typing environment. This corresponds to the type system's typing environment
  The module and variable environment's types differ slightly.
  mv, mc and mt are copies of inf_v, inf_c and inf_t (each is ns_copy of its
  namespace); the inferencer's lookups use the copies.
*)

Datatype:
  inf_env =
  <| inf_v : (modN, varN, num # infer_t) namespace
   ; inf_c : tenv_ctor
   ; inf_t : tenv_abbrev
   ; mv : (num # infer_t) mlstring_namespace
   ; mc : (tvarN list # t list # type_ident) mlstring_namespace
   ; mt : (tvarN list # t) mlstring_namespace
   |>
End

(* Generalise the unification variables greater than m, starting at deBruijn index n.
 * Return how many were generalised, the generalised type, and a substitution
 * that describes the generalisation *)
Definition generalise_def:
(generalise m n s (Infer_Tapp ts tc) =
  let (num_gen, s', ts') = generalise_list m n s ts in
    (num_gen, s', Infer_Tapp ts' tc)) ∧
(generalise m n s (Infer_Tuvar uv) =
  case FLOOKUP s uv of
    | SOME n => (0, s, Infer_Tvar_db n)
    | NONE =>
        if m ≤ uv then
          (1, s|+(uv,n), Infer_Tvar_db n)
        else
          (0, s, Infer_Tuvar uv)) ∧
(generalise m n s (Infer_Tvar_db k) =
    (0, s, Infer_Tvar_db k)) ∧
(generalise_list m n s [] =
  (0,s,[])) ∧
(generalise_list m n s (t::ts) =
  let (num_gen, s', t') = generalise m n s t in
  let (num_gen', s'', ts') = generalise_list m (num_gen + n) s' ts in
    (num_gen+num_gen', s'', t'::ts'))
End

Definition infer_type_subst_def:
(infer_type_subst s (Tvar tv) =
  case ALOOKUP s tv of
   | SOME t => t
   | NONE => Infer_Tvar_db 0) ∧ (* should not happen *)
(infer_type_subst s (Tvar_db n) =
  Infer_Tvar_db n) ∧
(infer_type_subst s (Tapp ts tn) =
  Infer_Tapp (infer_type_subst_list s ts) tn) ∧
(infer_type_subst_list s [] = []) ∧
(infer_type_subst_list s (x::xs) =
  infer_type_subst s x :: infer_type_subst_list s xs)
End

Theorem infer_type_subst_alt:
(infer_type_subst s (Tvar tv) =
  case ALOOKUP s tv of
   | SOME t => t
   | NONE => Infer_Tvar_db 0) ∧ (* should not happen *)
(infer_type_subst s (Tvar_db n) =
  Infer_Tvar_db n) ∧
(infer_type_subst s (Tapp ts tn) =
  Infer_Tapp (MAP (infer_type_subst s) ts) tn)
Proof
  rewrite_tac [infer_type_subst_def]
  \\ Induct_on ‘ts’ \\ gvs [infer_type_subst_def]
QED

Definition infer_deBruijn_subst_def:
(infer_deBruijn_subst s (Infer_Tvar_db n) =
  if n < LENGTH s then
    EL n s
  else
    (* should not happen *)
    Infer_Tvar_db (n - LENGTH s)) ∧
(infer_deBruijn_subst s (Infer_Tapp ts tn) =
  Infer_Tapp (infer_deBruijn_subst_list s ts) tn) ∧
(infer_deBruijn_subst s (Infer_Tuvar n) =
  Infer_Tuvar n) ∧
(infer_deBruijn_subst_list s [] = []) ∧
(infer_deBruijn_subst_list s (t::ts) =
  infer_deBruijn_subst s t :: infer_deBruijn_subst_list s ts)
End

Theorem infer_deBruijn_subst_alt:
(infer_deBruijn_subst s (Infer_Tvar_db n) =
  if n < LENGTH s then
    EL n s
  else
    (* should not happen *)
    Infer_Tvar_db (n - LENGTH s)) ∧
(infer_deBruijn_subst s (Infer_Tapp ts tn) =
  Infer_Tapp (MAP (infer_deBruijn_subst s) ts) tn) ∧
(infer_deBruijn_subst s (Infer_Tuvar n) =
  Infer_Tuvar n)
Proof
  rewrite_tac [infer_deBruijn_subst_def]
  \\ Induct_on ‘ts’ \\ gvs [infer_deBruijn_subst_def]
QED

Definition type_name_check_subst_def:
  (type_name_check_subst l err_string_f tenvT fvs (Atvar tv) =
    do
      guard (MEM tv fvs) l (err_string_f tv);
      return (Tvar tv)
    od) ∧
  (type_name_check_subst l f tenvT fvs (Attup ts) =
    do
      ts' <- type_name_check_subst_list l f tenvT fvs ts;
      return (Ttup ts')
    od) ∧
  (type_name_check_subst l f tenvT fvs (Atfun t1 t2) =
    do
      t1' <- type_name_check_subst l f tenvT fvs t1;
      t2' <- type_name_check_subst l f tenvT fvs t2;
      return (Tfn t1' t2');
    od) ∧
  (type_name_check_subst l f tenvT fvs (Atapp ts tc) =
    do
      ts' <- type_name_check_subst_list l f tenvT fvs ts;
      (tvs', t') <- lookup_st_ex l «type constructor» tc tenvT;
      guard (LENGTH tvs' = LENGTH ts) l
                 (concat [«Type constructor »; id_to_string tc; « given »;
                          toString (&LENGTH ts); « arguments, but expected »;
                          toString (&LENGTH tvs')]);
      return (type_subst (alist_to_fmap (ZIP (tvs', ts'))) t');
    od) ∧
  (type_name_check_subst_list l f tenvT fvs [] = return []) ∧
  (type_name_check_subst_list l f tenvT fvs (t::ts) =
    do
      t' <- type_name_check_subst l f tenvT fvs t;
      ts' <- type_name_check_subst_list l f tenvT fvs ts;
      return (t'::ts');
    od)
End

Theorem bind_guard:
  st_ex_bind (guard b l x) g =
  λs. if b then g () s else (M_failure (l.loc,x),s)
Proof
  rw [st_ex_bind_def,guard_def,st_ex_return_def,failwith_def]
QED

Theorem ignore_bind_guard:
  st_ex_ignore_bind (guard b l x) g =
  λs. if b then g s else (M_failure (l.loc,x),s)
Proof
  rw [st_ex_ignore_bind_def,guard_def,st_ex_return_def,failwith_def]
QED

Theorem st_ex_bind_pair:
  monad_bind x f =
  (λs.
     case x s of
     | (M_success (y,z),s) => f (y,z) s
     | (M_failure x,s) => (M_failure x,s))
Proof
  gvs [st_ex_bind_def,FUN_EQ_THM]
  \\ rw [] \\ Cases_on ‘x s’ \\ gvs []
  \\ Cases_on ‘q’ \\ gvs [] \\ PairCases_on ‘a’ \\ gvs []
QED

Theorem st_ex_bind_triple:
  monad_bind x f =
  (λs.
     case x s of
     | (M_success (y,z,q),s) => f (y,z,q) s
     | (M_failure x,s) => (M_failure x,s))
Proof
  gvs [st_ex_bind_def,FUN_EQ_THM]
  \\ rw [] \\ Cases_on ‘x s’ \\ gvs []
  \\ Cases_on ‘q’ \\ gvs [] \\ PairCases_on ‘a’ \\ gvs []
QED

val type_name_check_subst_alt =
  type_name_check_subst_def
  |> SRULE [bind_guard, ignore_bind_guard]
  |> SRULE [st_ex_bind_pair]
  |> SRULE [st_ex_bind_def,st_ex_ignore_bind_def,lookup_st_ex_def,
            st_ex_return_def];

Definition type_name_check_sub_def:
   (type_name_check_sub l tenvT fvs (Atvar tv) =
        (λs. if MEM tv fvs then (M_success (Tvar tv),s)
             else (M_failure (l.loc,INR tv),s))) ∧
   (type_name_check_sub l tenvT fvs (Attup ts) =
        (λs. case type_name_check_sub_list l tenvT fvs ts s of
               (M_success ts',s) => (M_success (Ttup ts'),s)
             | (M_failure x,s) => (M_failure x,s))) ∧
   (type_name_check_sub l tenvT fvs (Atfun t1 t2) =
        (λs. case type_name_check_sub l tenvT fvs t1 s of
               (M_success t1',s) =>
                 (case type_name_check_sub l tenvT fvs t2 s of
                    (M_success t2',s) => (M_success (Tfn t1' t2'),s)
                  | (M_failure x,s) => (M_failure x,s))
             | (M_failure x,s) => (M_failure x,s))) ∧
   (type_name_check_sub l tenvT fvs (Atapp ts tc) =
        (λs. case type_name_check_sub_list l tenvT fvs ts s of
               (M_success ts',s) =>
                 (case
                    case msLookup tenvT tc of
                      NONE =>
                        (M_failure
                           (l.loc, INL $
                            concat
                              [«Undefined »;
                               «type constructor»; «: »;
                               id_to_string tc]),s)
                    | SOME v => (M_success v,s)
                  of
                    (M_success (y,z),s) =>
                      if LENGTH y = LENGTH ts then
                        (M_success (type_subst (alist_to_fmap (ZIP (y,ts'))) z),
                         s)
                      else
                        (M_failure
                           (l.loc, INL $
                            concat
                              [«Type constructor »; id_to_string tc;
                               « given »; toString (LENGTH ts);
                               « arguments, but expected »;
                               toString (LENGTH y)]),s)
                  | (M_failure x,s) => (M_failure x,s))
             | (M_failure x,s) => (M_failure x,s))) ∧
   (type_name_check_sub_list l tenvT fvs [] = (λs. (M_success [],s))) ∧
   (type_name_check_sub_list l tenvT fvs (t::ts) =
       (λs. case type_name_check_sub l tenvT fvs t s of
              (M_success t',s) =>
                (case type_name_check_sub_list l tenvT fvs ts s of
                   (M_success ts',s) => (M_success (t'::ts'),s)
                 | (M_failure x,s) => (M_failure x,s))
            | (M_failure x,s) => (M_failure x,s)))
End

Theorem to_type_name_check_sub:
  (∀l tenvT fvs t f.
     type_name_check_subst l f tenvT fvs t =
     λs:'a. case type_name_check_sub l tenvT fvs t s of
         | (M_failure (x,INR r),s) => (M_failure (x,f r),s)
         | (M_failure (x,INL r),s) => (M_failure (x,r),s)
         | (M_success y,s) => (M_success y,s)) ∧
  (∀l tenvT fvs t f.
     type_name_check_subst_list l f tenvT fvs t =
     λs:'a. case type_name_check_sub_list l tenvT fvs t s of
         | (M_failure (x,INR r),s) => (M_failure (x,f r),s)
         | (M_failure (x,INL r),s) => (M_failure (x,r),s)
         | (M_success y,s) => (M_success y,s))
Proof
  ho_match_mp_tac type_name_check_sub_ind \\ rpt strip_tac
  \\ simp [type_name_check_subst_alt,type_name_check_sub_def,FUN_EQ_THM]
  \\ rw []
  >~ [‘Ttup’] >- (
    Cases_on ‘type_name_check_sub_list l tenvT fvs t s’ \\ gvs []
    \\ Cases_on ‘q’ \\ gvs []
    \\ rpt (TOP_CASE_TAC \\ gvs []))
  >~ [‘type_subst’] >- (
    Cases_on ‘type_name_check_sub_list l tenvT fvs t s’ \\ gvs []
    \\ Cases_on ‘q’ \\ gvs []
    >- (
      Cases_on ‘msLookup tenvT tc’ \\ gvs []
      \\ PairCases_on ‘x’ \\ rw [])
    \\ PairCases_on ‘b’ \\ Cases_on ‘b1’ \\ gvs [])
  >~ [‘Tfn’] >- (
    Cases_on ‘type_name_check_sub l tenvT fvs t s’ \\ gvs []
    \\ Cases_on ‘q’ \\ gvs []
    >- (
      first_x_assum drule \\ rw []
      \\ Cases_on ‘type_name_check_sub l tenvT fvs t' r’ \\ Cases_on ‘q’ \\ gvs []
      \\ PairCases_on ‘b’ \\ Cases_on ‘b1’ \\ gvs [])
    \\ PairCases_on ‘b’ \\ Cases_on ‘b1’ \\ gvs [])
  \\ Cases_on ‘type_name_check_sub l tenvT fvs t s’ \\ gvs []
  \\ Cases_on ‘q’ \\ gvs []
  >- (
    first_x_assum drule \\ rw []
    \\ Cases_on ‘type_name_check_sub_list l tenvT fvs t' r’ \\ Cases_on ‘q’
    \\ gvs []
    \\ PairCases_on ‘b’ \\ Cases_on ‘b1’ \\ gvs [])
  \\ PairCases_on ‘b’ \\ Cases_on ‘b1’ \\ gvs []
QED

Theorem bind_type_name_check_subst:
  (st_ex_bind (type_name_check_subst l f tenvT fvs t) g =
   λs:'a. case type_name_check_sub l tenvT fvs t s of
          | (M_failure (x,INR r),s) => (M_failure (x,f r),s)
          | (M_failure (x,INL r),s) => (M_failure (x,r),s)
          | (M_success y,s) => g y s) ∧
  (st_ex_bind (type_name_check_subst_list l f tenvT fvs ts) gs =
   λs:'a. case type_name_check_sub_list l tenvT fvs ts s of
          | (M_failure (x,INR r),s) => (M_failure (x,f r),s)
          | (M_failure (x,INL r),s) => (M_failure (x,r),s)
          | (M_success y,s) => gs y s)
Proof
  rw [to_type_name_check_sub,st_ex_bind_def,FUN_EQ_THM]
  \\ rpt (FULL_CASE_TAC \\ gvs [])
QED

Theorem ignore_bind_type_name_check_subst:
  (st_ex_ignore_bind (type_name_check_subst l f tenvT fvs t) g =
   λs:'a. case type_name_check_sub l tenvT fvs t s of
          | (M_failure (x,INR r),s) => (M_failure (x,f r),s)
          | (M_failure (x,INL r),s) => (M_failure (x,r),s)
          | (M_success y,s) => g s) ∧
  (st_ex_ignore_bind (type_name_check_subst_list l f tenvT fvs ts) gs =
   λs:'a. case type_name_check_sub_list l tenvT fvs ts s of
          | (M_failure (x,INR r),s) => (M_failure (x,f r),s)
          | (M_failure (x,INL r),s) => (M_failure (x,r),s)
          | (M_success y,s) => gs s)
Proof
  rw [to_type_name_check_sub,st_ex_ignore_bind_def,FUN_EQ_THM]
  \\ rpt (FULL_CASE_TAC \\ gvs [])
QED

Definition find_dup_def:
  find_dup [] = NONE ∧
  find_dup (x::xs) = if MEM x xs then SOME x else find_dup xs
End

Definition check_dups_def:
  (check_dups l f [] = return ()) ∧
  (check_dups l f (h::t) =
     if MEM h t then
       failwith l (f h)
     else
       check_dups l f t)
End

Theorem check_dups_eq_find_dup:
  ∀xs.
    st_ex_ignore_bind (check_dups l f xs) g =
    λs. case find_dup xs of
        | NONE => g s
        | SOME x => (M_failure (l.loc, f x), s)
Proof
  Induct
  \\ simp [check_dups_def,st_ex_return_def,find_dup_def]
  >- gvs [st_ex_ignore_bind_def]
  \\ rw [failwith_def]
  \\ gvs [st_ex_ignore_bind_def]
QED

Definition check_ctor_types_def:
  (check_ctor_types l tenvT tvs [] = return ()) ∧
  (check_ctor_types l tenvT tvs ((cn,ts)::ctors) =
    do
      type_name_check_subst_list l
            (\tv. concat [«Unbound type variable »; tv;
                          « in type definition with constructor »; cn])
            tenvT tvs ts;
      check_ctor_types l tenvT tvs ctors
    od)
End

Theorem check_ctor_types_expand = check_ctor_types_def
  |> SRULE [ignore_bind_type_name_check_subst,FUN_EQ_THM,st_ex_return_def];

Definition check_ctors_def:
  (check_ctors l tenvT [] = return ()) ∧
  (check_ctors l tenvT ((tvs,tn,ctors)::tds) =
    do
      check_dups l
                 (\n. concat [«Duplicate constructor »; n;
                              « in the definition of type »; tn])
                 (MAP FST ctors);
      check_dups l
                 (\n. concat [«Duplicate type variable binding »; n;
                              « in the definition of type »; tn])
                 tvs;
      check_ctor_types l tenvT tvs ctors;
      check_ctors l tenvT tds;
    od)
End

Theorem check_ctors_expand = check_ctors_def
  |> SRULE [check_dups_eq_find_dup,FUN_EQ_THM,st_ex_return_def]
  |> SRULE [st_ex_ignore_bind_def];

Definition check_type_definition_def:
  check_type_definition l tenvT tds =
    do
      check_dups l
                 (\n. concat [«Duplicate type constructor »; n;
                              « in a mutually recursive type definition»])
                 (MAP (FST o SND) tds);
      check_ctors l tenvT tds;
    od
End

Theorem check_type_definition_expand = check_type_definition_def
  |> SRULE [check_dups_eq_find_dup,FUN_EQ_THM,st_ex_return_def];

(* The first of the names that is missing from the other list *)
Definition find_missing_def:
  find_missing [] ys = NONE ∧
  find_missing (x::xs) ys = if MEM x ys then find_missing xs ys else SOME x
End

(* The two sides of an or pattern must bind the same names *)
Definition check_same_names_def:
  check_same_names l xs ys =
    case find_missing xs ys of
    | SOME n =>
      failwith l (concat [«Variable »; n;
                          « is only bound by the left side of an or pattern»])
    | NONE =>
      case find_missing ys xs of
      | SOME n =>
        failwith l (concat [«Variable »; n;
                            « is only bound by the right side of an or pattern»])
      | NONE => return ()
End

(* The types that tenv2 gives to the names of tenv1, in the order of tenv1. The
   NONE case cannot happen once check_same_names has succeeded. *)
Definition or_pat_types_def:
  or_pat_types [] tenv2 = [] ∧
  or_pat_types ((n,t)::tenv1) tenv2 =
    (case ALOOKUP tenv2 n of NONE => t | SOME t2 => t2) ::
    or_pat_types tenv1 tenv2
End

Definition infer_p_def:
  (infer_p l ienv (Pvar n) =
    do t <- fresh_uvar;
       return (t, [(n,t)])
    od) ∧
  (infer_p l ienv Pany =
    do t <- fresh_uvar;
       return (t, [])
    od) ∧
  (infer_p l ienv (Plit (IntLit i)) =
    return (Infer_Tapp [] Tint_num, [])) ∧
  (infer_p l ienv (Plit (Char s)) =
    return (Infer_Tapp [] Tchar_num, [])) ∧
  (infer_p l ienv (Plit (StrLit s)) =
    return (Infer_Tapp [] Tstring_num, [])) ∧
  (infer_p l ienv (Plit (Word8 w)) =
    return (Infer_Tapp [] Tword8_num, [])) ∧
  (infer_p l ienv (Plit (Word64 w)) =
    return (Infer_Tapp [] Tword64_num, [])) ∧
  (infer_p l ienv (Plit (Float64 f)) =
    failwith l «Floats cannot be used in patterns» ) ∧
  (infer_p l ienv (Pcon cn_opt ps) =
    case cn_opt of
      | NONE =>
          do (ts,tenv) <- infer_ps l ienv ps;
             return (Infer_Tapp ts Ttup_num, tenv)
          od
      | SOME cn =>
          do (tvs',ts,tn) <- lookup_st_ex l «constructor» cn ienv.mc;
             (ts'',tenv) <- infer_ps l ienv ps;
             ts' <- n_fresh_uvar (LENGTH tvs');
             guard (LENGTH ts'' = LENGTH ts) l
                   (concat [«Constructor »; id_to_string cn; « given »;
                            toString (&LENGTH ts''); « arguments, but expected »;
                            toString (&LENGTH ts)]);
             () <- add_constraints (l with ctx := ConCtx cn) ts''
                     (MAP (infer_type_subst (ZIP(tvs',ts'))) ts);
             return (Infer_Tapp ts' tn, tenv)
          od) ∧
  (infer_p l ienv (Pref p) =
    do (t,tenv) <- infer_p l ienv p;
      return (Infer_Tapp [t] Tref_num, tenv)
    od) ∧
  (infer_p l ienv (Pas p v) =
    do (t,tenv) <- infer_p l ienv p;
      return (t, tenv++[(v,t)])
    od) ∧
  (infer_p l ienv (Por p1 p2) =
    do (t1,tenv1) <- infer_p l ienv p1;
       check_dups l (\n. concat [«Duplicate variable »; n; « in pattern»])
                 (MAP FST tenv1);
       (t2,tenv2) <- infer_p l ienv p2;
       check_dups l (\n. concat [«Duplicate variable »; n; « in pattern»])
                 (MAP FST tenv2);
       () <- check_same_names l (MAP FST tenv1) (MAP FST tenv2);
       () <- add_constraint l t1 t2;
       () <- add_constraints l (MAP SND tenv1) (or_pat_types tenv1 tenv2);
       return (t1, tenv1)
    od) ∧
  (infer_p l ienv (Ptannot p t) =
   do (t',tenv) <- infer_p l ienv p;
      t'' <- type_name_check_subst l
              (\tv. concat [«Type variable »; tv; « found in type annotation. »;
                            «Type variables are not supported in type annotations.»])
              ienv.mt [] t;
      () <- add_constraint
              (mismatch_info l «the pattern has type» «but its annotation is»)
              t' (infer_type_subst [] t'');
      return (t', tenv)
   od) ∧
  (infer_ps l ienv [] =
    return ([], [])) ∧
  (infer_ps l ienv (p::ps) =
    do (t, tenv) <- infer_p l ienv p;
       (ts, tenv') <- infer_ps l ienv ps;
       return (t::ts, tenv'++tenv)
    od)
End

Theorem option_case_rand:
  (case x of NONE => y | SOME a => f a) s =
  (case x of NONE => y s | SOME a => f a s)
Proof
  Cases_on ‘x’ \\ gvs []
QED

Theorem infer_p_expand = infer_p_def
  |> SRULE [check_dups_eq_find_dup,ignore_bind_guard,bind_guard,bind_type_name_check_subst]
  |> SRULE [st_ex_bind_triple]
  |> SRULE [st_ex_bind_pair]
  |> SRULE [st_ex_bind_def,st_ex_ignore_bind_def,FUN_EQ_THM,st_ex_return_def,
            failwith_def,option_case_rand];

Definition word_tc_def:
  (word_tc W8 = Tword8_num) ∧
  (word_tc W64 = Tword64_num)
End

Definition op_to_string_def:
  (op_to_string Equality = («Equality», 2)) ∧
  (op_to_string PolyCompare = («PolyCompare», 2)) ∧
  (op_to_string PtrEq = («PtrEq», 2)) ∧
  (op_to_string (Arith a ty) =
     («Arith»,
      case supported_arith a ty of SOME n => (n:num) | NONE => 0n)) ∧
  (op_to_string (UnsafeIndexArith _) = («UnsafeIndexArith», 2)) ∧
  (op_to_string (UnsafeIndexTest _) = («UnsafeIndexTest», 2)) ∧
  (op_to_string (FromTo _ _) = («FromTo», 1)) ∧
  (op_to_string (Test _ _) = («Test», 2)) ∧
  (op_to_string Opapp = («Opapp», 2)) ∧
  (op_to_string Opassign = («Opassign», 2)) ∧
  (op_to_string Opref = («Opref», 1)) ∧
  (op_to_string Opderef = («Opderef», 1)) ∧
  (op_to_string Aw8alloc = («Aw8alloc», 2)) ∧
  (op_to_string Aw8sub = («Aw8sub», 2)) ∧
  (op_to_string Aw8ScanEq = («Aw8ScanEq», 4)) ∧
  (op_to_string Aw8ScanNeq = («Aw8ScanNeq», 4)) ∧
  (op_to_string Aw8length = («Aw8length», 1)) ∧
  (op_to_string Aw8update = («Aw8update», 3)) ∧
  (op_to_string Aw8sub_unsafe = («Aw8sub_unsafe», 2)) ∧
  (op_to_string Aw8update_unsafe = («Aw8update_unsafe», 3)) ∧
  (op_to_string XorAw8Str_unsafe = («XorAw8Str_unsafe», 2)) ∧
  (op_to_string Aw8subBit = («Aw8subBit», 2)) ∧
  (op_to_string Aw8updateBit = («Aw8updateBit», 3)) ∧
  (op_to_string Aw8subBit_unsafe = («Aw8subBit_unsafe», 2)) ∧
  (op_to_string Aw8updateBit_unsafe = («Aw8updateBit_unsafe», 3)) ∧
  (op_to_string CopyStrStr = («CopyStrStr», 3)) ∧
  (op_to_string CopyStrAw8 = («CopyStrAw8», 5)) ∧
  (op_to_string CopyAw8Str = («CopyAw8Str», 3)) ∧
  (op_to_string CopyVecVec = («CopyVecVec», 3)) ∧
  (op_to_string CopyVecArr = («CopyVecArr», 5)) ∧
  (op_to_string CopyArrVec = («CopyArrVec», 3)) ∧
  (op_to_string CopyArrArr = («CopyArrArr», 5)) ∧
  (op_to_string CopyAw8Aw8 = («CopyAw8Aw8», 5)) ∧
  (op_to_string Strsub = («Strsub», 2)) ∧
  (op_to_string Implode = («Implode», 1)) ∧
  (op_to_string Explode = («Explode», 1)) ∧
  (op_to_string StrScanEq = («StrScanEq», 4)) ∧
  (op_to_string StrScanNeq = («StrScanNeq», 4)) ∧
  (op_to_string Strlen = («Strlen», 1)) ∧
  (op_to_string Strcat = («Strcat», 1)) ∧
  (op_to_string VfromList = («VfromList», 1)) ∧
  (op_to_string Vsub = («Vsub», 2)) ∧
  (op_to_string Vsub_unsafe = («Vsub_unsafe», 2)) ∧
  (op_to_string Strsub_unsafe = («Strsub_unsafe», 2)) ∧
  (op_to_string Vlength = («Vlength», 1)) ∧
  (op_to_string Aalloc = («Aalloc», 2)) ∧
  (op_to_string AallocEmpty = («AallocEmpty», 1)) ∧
  (op_to_string AallocFixed = («AallocFixed», 1)) ∧
  (op_to_string Asub = («Asub», 2)) ∧
  (op_to_string Alength = («Alength», 1)) ∧
  (op_to_string Aupdate = («Aupdate», 3)) ∧
  (op_to_string Asub_unsafe = («Asub_unsafe», 2)) ∧
  (op_to_string Aupdate_unsafe = («Aupdate_unsafe», 3)) ∧
  (op_to_string ConfigGC = («ConfigGC», 2)) ∧
  (op_to_string Eval = («Eval», 6)) ∧
  (op_to_string Env_id = («Env_id», 1)) ∧
  (op_to_string ListAppend = («ListAppend», 2)) ∧
  (op_to_string (FFI _) = («FFI», 2)) ∧
  (op_to_string (ThunkOp ForceThunk) = («ForceThunk», 1)) ∧
  (op_to_string (ThunkOp (AllocThunk _)) = («AllocThunk», 1)) ∧
  (op_to_string (ThunkOp (UpdateThunk _)) = («UpdateThunk», 2))
End

Overload Tem[local,inferior] = ``Infer_Tapp []``

Definition t_num_of_def[simp]:
  t_num_of BoolT       = Tbool_num   ∧
  t_num_of IntT        = Tint_num    ∧
  t_num_of CharT       = Tchar_num   ∧
  t_num_of StrT        = Tstring_num ∧
  t_num_of (WordT W8)  = Tword8_num  ∧
  t_num_of (WordT W64) = Tword64_num ∧
  t_num_of Float64T    = Tdouble_num
End

Definition op_simple_constraints_def:
op_simple_constraints op =
  case op of
   | Arith a ty => (case supported_arith a ty of
                    | NONE => (F, [], Tem Tbool_num)
                    | SOME arity =>
                       (T, REPLICATE arity (Tem (t_num_of ty)), Tem (t_num_of ty)))
   | FromTo ty1 ty2 => (supported_conversion ty1 ty2,
                        [Tem (t_num_of ty1)],
                        Tem (t_num_of ty2))
   | Test test ty => (supported_test test ty,
                      [Tem (t_num_of ty); Tem (t_num_of ty)],
                      Tem Tbool_num)
   | Aw8alloc => (T, [Tem Tint_num; Tem Tword8_num], Tem Tword8array_num)
   | Aw8sub => (T, [Tem Tword8array_num; Tem Tint_num], Tem Tword8_num)
   | Aw8ScanEq => (T, [Tem Tint_num; Tem Tint_num; Tem Tword8_num; Tem Tword8array_num], Tem Tint_num)
   | Aw8ScanNeq => (T, [Tem Tint_num; Tem Tint_num; Tem Tword8_num; Tem Tword8array_num], Tem Tint_num)
   | Aw8length => (T, [Tem Tword8array_num], Tem Tint_num)
   | Aw8update => (T, [Tem Tword8array_num; Tem Tint_num; Tem Tword8_num],
        Tem Ttup_num)
   | Aw8subBit => (T, [Tem Tword8array_num; Tem Tint_num], Tem Tbool_num)
   | Aw8updateBit => (T, [Tem Tword8array_num; Tem Tint_num; Tem Tbool_num],
        Tem Ttup_num)
   | CopyStrStr => (T, [Tem Tstring_num; Tem Tint_num; Tem Tint_num],
        Tem Tstring_num)
   | CopyStrAw8 => (T, [Tem Tstring_num; Tem Tint_num; Tem Tint_num;
            Tem Tword8array_num; Tem Tint_num], Tem Ttup_num)
   | CopyAw8Str => (T, [Tem Tword8array_num; Tem Tint_num; Tem Tint_num],
        Tem Tstring_num)
   | CopyAw8Aw8 => (T, [Tem Tword8array_num; Tem Tint_num; Tem Tint_num;
            Tem Tword8array_num; Tem Tint_num], Tem Ttup_num)
   | Strsub => (T, [Tem Tstring_num; Tem Tint_num], Tem Tchar_num)
   | StrScanEq => (T, [Tem Tint_num; Tem Tint_num; Tem Tchar_num; Tem Tstring_num], Tem Tint_num)
   | StrScanNeq => (T, [Tem Tint_num; Tem Tint_num; Tem Tchar_num; Tem Tstring_num], Tem Tint_num)
   | Strlen => (T, [Tem Tstring_num], Tem Tint_num)
   | ConfigGC => (T, [Tem Tint_num; Tem Tint_num], Tem Ttup_num)
   | FFI _ => (T, [Tem Tstring_num; Tem Tword8array_num], Tem Ttup_num)
   | Implode => (T, [Infer_Tapp [Infer_Tapp [] Tchar_num] Tlist_num],
        Tem Tstring_num)
   | Explode => (T, [Tem Tstring_num], Infer_Tapp [Tem Tchar_num] Tlist_num)
   | Strcat => (T, [Infer_Tapp [Tem Tstring_num] Tlist_num], Tem Tstring_num)
   | _ => (F, [], Tem Tbool_num)
End

Definition op_n_args_msg_def:
  op_n_args_msg op n =
    let (ops, args) = op_to_string op in
    concat [«Primitive »; ops; « given »;
        toString (& n); « arguments, but expects »;
        toString (& args)]
End

Definition constrain_op_def[nocompute]:
constrain_op l op ts s =
  let (simple, op_arg_ts, op_ret_t) = op_simple_constraints op in
  if simple then
    if LENGTH ts <> LENGTH op_arg_ts
    then failwith l (op_n_args_msg op (LENGTH ts)) s
    else do () <- add_constraints l ts (MAP I op_arg_ts);
      return op_ret_t
    od s
  else pmatch (op,ts) of
   | (Equality, [t1;t2]) =>
       do () <- add_constraint l t1 t2;
          return (Infer_Tapp [] Tbool_num)
       od s
   | (PolyCompare, [t1;t2]) =>
       do () <- add_constraint l t1 t2;
          return (Infer_Tapp [] Tint_num)
       od s
   | (PtrEq, [t1;t2]) =>
       do () <- add_constraint l t1 t2;
          return (Infer_Tapp [] Tbool_num)
       od s
   | (Opapp, [t1;t2]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t1 (Infer_Tapp [t2;uvar] Tfn_num);
          return uvar
       od s
   | (Opassign, [t1;t2]) =>
       do () <- add_constraint l t1 (Infer_Tapp [t2] Tref_num);
          return (Infer_Tapp [] Ttup_num)
       od s
   | (Opref, [t]) => return (Infer_Tapp [t] Tref_num) s
   | (Opderef, [t]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t (Infer_Tapp [uvar] Tref_num);
          return uvar
       od s
   | (CopyVecVec, [t1;t2;t3]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t1 (Infer_Tapp [uvar] Tvector_num);
          () <- add_constraint l t2 (Infer_Tapp [] Tint_num);
          () <- add_constraint l t3 (Infer_Tapp [] Tint_num);
          return (Infer_Tapp [uvar] Tvector_num)
       od s
   | (CopyVecArr, [t1;t2;t3;t4;t5]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t1 (Infer_Tapp [uvar] Tvector_num);
          () <- add_constraint l t2 (Infer_Tapp [] Tint_num);
          () <- add_constraint l t3 (Infer_Tapp [] Tint_num);
          () <- add_constraint l t4 (Infer_Tapp [uvar] Tarray_num);
          () <- add_constraint l t5 (Infer_Tapp [] Tint_num);
          return (Infer_Tapp [] Ttup_num)
       od s
   | (CopyArrVec, [t1;t2;t3]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t1 (Infer_Tapp [uvar] Tarray_num);
          () <- add_constraint l t2 (Infer_Tapp [] Tint_num);
          () <- add_constraint l t3 (Infer_Tapp [] Tint_num);
          return (Infer_Tapp [uvar] Tvector_num)
       od s
   | (CopyArrArr, [t1;t2;t3;t4;t5]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t1 (Infer_Tapp [uvar] Tarray_num);
          () <- add_constraint l t2 (Infer_Tapp [] Tint_num);
          () <- add_constraint l t3 (Infer_Tapp [] Tint_num);
          () <- add_constraint l t4 (Infer_Tapp [uvar] Tarray_num);
          () <- add_constraint l t5 (Infer_Tapp [] Tint_num);
          return (Infer_Tapp [] Ttup_num)
       od s
   | (VfromList, [t]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t (Infer_Tapp [uvar] Tlist_num);
          return (Infer_Tapp [uvar] Tvector_num)
       od s
   | (Vsub, [t1;t2]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t1 (Infer_Tapp [uvar] Tvector_num);
          () <- add_constraint l t2 (Infer_Tapp [] Tint_num);
          return uvar
       od s
   | (Vlength, [t]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t (Infer_Tapp [uvar] Tvector_num);
          return (Infer_Tapp [] Tint_num)
       od s
   | (Aalloc, [t1;t2]) =>
       do () <- add_constraint l t1 (Infer_Tapp [] Tint_num);
          return (Infer_Tapp [t2] Tarray_num)
       od s
   | (AallocEmpty, [t1]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t1 (Infer_Tapp [] Ttup_num);
          return (Infer_Tapp [uvar] Tarray_num)
       od s
   | (Asub, [t1;t2]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t1 (Infer_Tapp [uvar] Tarray_num);
          () <- add_constraint l t2 (Infer_Tapp [] Tint_num);
          return uvar
       od s
   | (Alength, [t]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t (Infer_Tapp [uvar] Tarray_num);
          return (Infer_Tapp [] Tint_num)
       od s
   | (Aupdate, [t1;t2;t3]) =>
       do () <- add_constraint l t1 (Infer_Tapp [t3] Tarray_num);
          () <- add_constraint l t2 (Infer_Tapp [] Tint_num);
          return (Infer_Tapp [] Ttup_num)
       od s
   | (ListAppend, [t1;t2]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t1 (Infer_Tapp [uvar] Tlist_num);
          () <- add_constraint l t2 (Infer_Tapp [uvar] Tlist_num);
          return (Infer_Tapp [uvar] Tlist_num)
       od s
   | (UnsafeIndexArith _, _) => failwith l («Unsafe ops do not have a type») s
   | (UnsafeIndexTest _, _) => failwith l («Unsafe ops do not have a type») s
   | (Vsub_unsafe, _) => failwith l («Unsafe ops do not have a type») s
   | (Strsub_unsafe, _) => failwith l («Unsafe ops do not have a type») s
   | (Asub_unsafe, _) => failwith l («Unsafe ops do not have a type») s
   | (Aupdate_unsafe, _) => failwith l («Unsafe ops do not have a type») s
   | (Aw8sub_unsafe, _) => failwith l («Unsafe ops do not have a type») s
   | (Aw8update_unsafe, _) => failwith l («Unsafe ops do not have a type») s
   | (XorAw8Str_unsafe, _) => failwith l («Unsafe ops do not have a type») s
   | (Aw8subBit_unsafe, _) => failwith l («Unsafe ops do not have a type») s
   | (Aw8updateBit_unsafe, _) => failwith l («Unsafe ops do not have a type») s
   | (AallocFixed, _) => failwith l («Unsafe ops do not have a type»)  s(* not actually unsafe *)
   | (Eval, _) => failwith l («Unsafe ops do not have a type») s
   | (Env_id, _) => failwith l («Unsafe ops do not have a type») s
   | (ThunkOp _, _) => failwith l («Thunk ops do not have a type») s
   | (Arith _ _, _) => failwith l («Type mismatch») s
   | (FromTo _ _, _) => failwith l («Type mismatch») s
   | (Test _ _, _) => failwith l («Type mismatch») s
   | _ => failwith l (op_n_args_msg op (LENGTH ts)) s
End

Theorem constrain_op_case_def[compute] = CONV_RULE
  (TOP_DEPTH_CONV patternMatchesLib.PMATCH_ELIM_CONV) constrain_op_def;

Theorem constrain_op_expand = constrain_op_case_def
  |> SRULE [st_ex_bind_def,st_ex_return_def];

Theorem st_ex_bind_failure:
  st_ex_bind f g s = (M_failure r, s') <=>
  (f s = (M_failure r, s') \/
    (?x st. f s = (M_success x, st) /\ g x st = (M_failure r, s')))
Proof
  simp [st_ex_bind_def]
  \\ every_case_tac
QED

Theorem mismatch_prefix[local]:
  mismatch l t1 t2 = (l',msg) ⇒ IS_PREFIX (explode msg) "Type mismatch"
Proof
  simp [mismatch_def] >> pairarg_tac >> rw [] >>
  simp [mlstringTheory.concat_thm]
QED

Theorem constrain_op_error_msg_sanity:
  ∀l op args s l' s' msg.
    LENGTH args = SND (op_to_string op) ∧
    constrain_op l op args s = (M_failure (l',msg), s')
    ⇒
    IS_PREFIX (explode msg) "Type mismatch" ∨
    IS_PREFIX (explode msg) "Unsafe" ∨
    IS_PREFIX (explode msg) "Thunk"
Proof
  rpt strip_tac >>
  qmatch_abbrev_tac `IS_PREFIX _ m1 \/ IS_PREFIX _ m2 \/ IS_PREFIX _ m3` >>
  Cases_on ‘∃a ty. op = Arith a ty’ >-
   (gvs []
    \\ fs [constrain_op_def]
    \\ pairarg_tac \\ fs []
    \\ gvs [op_to_string_def]
    \\ gvs [AllCaseEqs(),op_simple_constraints_def,op_to_string_def]
    \\ gvs [failwith_def, st_ex_bind_failure, st_ex_return_def]
    \\ Cases_on ‘ty’ \\ gvs[supported_arith_def] \\ TRY (Cases_on ‘a:arith’)
    \\ gvs [supported_arith_def, LENGTH_EQ_NUM_compute,
            add_constraints_def, add_constraint_def,
            st_ex_bind_failure, st_ex_return_def, option_case_eq]
    \\ imp_res_tac mismatch_prefix
    \\ unabbrev_all_tac \\ fs [mlstringTheory.concat_thm]) >>
  cases_on `op` >>
  fs [op_to_string_def, constrain_op_case_def, op_simple_constraints_def] >>
  gvs [LENGTH_EQ_NUM_compute] >>
  rfs [] >>
  fs [add_constraints_def, add_constraint_def, fresh_uvar_def,
      st_ex_bind_failure, st_ex_return_def, option_case_eq] >>
  rw [] >>
  fs [mlstringTheory.concat_thm] >>
  fs [failwith_def] >> rw [] >> fs [] >>
  imp_res_tac mismatch_prefix >>
  unabbrev_all_tac >> fs [] >>
  pop_assum mp_tac >>
  IF_CASES_TAC >> gvs [] >>
  fs [add_constraints_def, add_constraint_def, fresh_uvar_def,
      st_ex_bind_failure, st_ex_return_def, option_case_eq] >>
  fs [mlstringTheory.concat_thm] >>
  fs [failwith_def] >> rw [] >> fs [] >>
  imp_res_tac mismatch_prefix >>
  unabbrev_all_tac >> fs []
QED

(* The arity of a constructor in the inference environment *)
Definition ienv_con_arity_def:
  ienv_con_arity ienv cn =
    case msLookup ienv.mc cn of
    | NONE => 0
    | SOME (tvs,ts,tn) => LENGTH ts
End

(* Constrain t so that the shape assertion is satisfied by values of type t *)
Definition infer_shape_def:
  (infer_shape l ienv AnyA t = return ()) ∧
  (infer_shape l ienv (PrimA ty) t =
    add_constraint l t (Infer_Tapp [] (t_num_of ty))) ∧
  (infer_shape l ienv (ConsA cn) t =
    do (t', bindings) <-
         infer_p l ienv (Pcon (SOME cn) (REPLICATE (ienv_con_arity ienv cn) Pany));
       add_constraint l t t'
    od) ∧
  (infer_shape l ienv (TupleA sas) t =
    do ts <- n_fresh_uvar (LENGTH sas);
       () <- add_constraint l t (Infer_Tapp ts Ttup_num);
       infer_shapes l ienv sas ts
    od) ∧
  (infer_shape l ienv (ListA sa) t =
    do t1 <- fresh_uvar;
       () <- add_constraint l t (Infer_Tapp [t1] Tlist_num);
       infer_shape l ienv sa t1
    od) ∧
  (infer_shapes l ienv [] [] = return ()) ∧
  (infer_shapes l ienv (sa::sas) (t::ts) =
    do () <- infer_shape l ienv sa t;
       infer_shapes l ienv sas ts
    od) ∧
  (infer_shapes l ienv _ _ = failwith l «Shape assertion arity mismatch»)
End

Definition extend_dec_ienv_def:
  extend_dec_ienv ienv' ienv =
     <| inf_v := nsAppend ienv'.inf_v ienv.inf_v;
        inf_c := nsAppend ienv'.inf_c ienv.inf_c;
        inf_t := nsAppend ienv'.inf_t ienv.inf_t;
        mv := msAppendL ienv'.inf_v ienv'.mv ienv.mv;
        mc := msAppendL ienv'.inf_c ienv'.mc ienv.mc;
        mt := msAppendL ienv'.inf_t ienv'.mt ienv.mt |>
End

Definition open_ienv_def:
  open_ienv path (ienv:inf_env) =
    case nsOpen path ienv.inf_v of
    | NONE => NONE
    | SOME env_v =>
      case nsOpen path ienv.inf_c of
      | NONE => NONE
      | SOME env_c =>
        case nsOpen path ienv.inf_t of
        | NONE => NONE
        | SOME env_t =>
          case msOpen path ienv.mv of
          | NONE => NONE
          | SOME menv_v =>
            case msOpen path ienv.mc of
            | NONE => NONE
            | SOME menv_c =>
              case msOpen path ienv.mt of
              | NONE => NONE
              | SOME menv_t =>
                SOME <|inf_v := env_v; inf_c := env_c; inf_t := env_t;
                       mv := menv_v; mc := menv_c; mt := menv_t|>
End

Definition mod_path_to_string_def:
  mod_path_to_string [] = «» ∧
  mod_path_to_string (mn::path) =
    if NULL path then mn else concat [mn; «.»; mod_path_to_string path]
End

Definition infer_open_def:
  infer_open l path ienv =
    case open_ienv path ienv of
    | NONE =>
      failwith l (concat [«Undefined module: »; mod_path_to_string path])
    | SOME opened => return opened
End

Definition infer_e_def:
  (infer_e l ienv (Raise e) =
    do t2 <- infer_e l ienv e;
       () <- add_constraint
               (exp_info l e «the raised value has type» «but the expected type is»)
               t2 (Infer_Tapp [] Texn_num);
       t1 <- fresh_uvar;
       return t1
    od) ∧
  (infer_e l ienv (Handle e pes) =
    if pes = [] then
      failwith l («No patterns in handle»)
    else
      do t1 <- infer_e l ienv e;
         () <- infer_pes (l with ctx := NoCtx) ienv pes (Infer_Tapp [] Texn_num) t1;
         return t1
      od) ∧
  (infer_e l ienv (Lit (IntLit i)) =
    return (Infer_Tapp [] Tint_num)) ∧
  (infer_e l ienv (Lit (Char c)) =
    return (Infer_Tapp [] Tchar_num)) ∧
  (infer_e l ienv (Lit (StrLit s)) =
    return (Infer_Tapp [] Tstring_num)) ∧
  (infer_e l ienv (Lit (Word8 w)) =
    return (Infer_Tapp [] Tword8_num)) ∧
  (infer_e l ienv (Lit (Word64 _)) =
    return (Infer_Tapp [] Tword64_num)) ∧
  (infer_e l ienv (Lit (Float64 _)) =
    return (Infer_Tapp [] Tdouble_num)) ∧
  (infer_e l ienv (Var id) =
    do (tvs,t) <- lookup_st_ex l «variable» id ienv.mv;
       uvs <- n_fresh_uvar tvs;
       return (infer_deBruijn_subst uvs t)
    od) ∧
  (infer_e l ienv (Con cn_opt es) =
    case cn_opt of
        NONE =>
         do ts <- infer_es l ienv es;
            return (Infer_Tapp ts Ttup_num)
         od
      | SOME cn =>
         do (tvs',ts,tn) <- lookup_st_ex l «constructor» cn ienv.mc;
            ts'' <- infer_es l ienv es;
            ts' <- n_fresh_uvar (LENGTH tvs');
             guard (LENGTH ts'' = LENGTH ts) l
                   (concat [«Constructor »; id_to_string cn; « given »;
                            toString (&LENGTH ts''); « arguments, but expected »;
                            toString (&LENGTH ts)]);
            () <- add_constraints (l with ctx := ConCtx cn) ts''
                    (MAP (infer_type_subst (ZIP(tvs',ts'))) ts);
            return (Infer_Tapp ts' tn)
         od) ∧
  (infer_e l ienv (Fun x e) =
    do t1 <- fresh_uvar;
       t2 <- infer_e l (ienv with <| inf_v := nsBind x (0,t1) ienv.inf_v;
                                     mv := msBind x (0,t1) ienv.mv |>) e;
       return (Infer_Tapp [t1;t2] Tfn_num)
    od) ∧
  (infer_e l ienv (App op es) =
    do ts <- infer_es l ienv es;
       t <- constrain_op (app_info l op es) op ts;
       return t
    od) ∧
  (infer_e l ienv (Log log e1 e2) =
    do t1 <- infer_e l ienv e1;
       t2 <- infer_e l ienv e2;
       () <- add_constraint
               (exp_info l e1 «this operand has type» «but the expected type is»)
               t1 (Infer_Tapp [] Tbool_num);
       () <- add_constraint
               (exp_info l e2 «this operand has type» «but the expected type is»)
               t2 (Infer_Tapp [] Tbool_num);
       return (Infer_Tapp [] Tbool_num)
    od) ∧
  (infer_e l ienv (If e1 e2 e3) =
    do t1 <- infer_e l ienv e1;
       () <- add_constraint
               (exp_info l e1 «the condition has type» «but the expected type is»)
               t1 (Infer_Tapp [] Tbool_num);
       t2 <- infer_e l ienv e2;
       t3 <- infer_e l ienv e3;
       () <- add_constraint
               (exp_info l e3 «the then-branch has type» «but the else-branch has type»)
               t2 t3;
       return t2
    od) ∧
  (infer_e l ienv (Mat e pes) =
    if pes = [] then
      failwith l («No patterns in case»)
    else
      do t1 <- infer_e l ienv e;
         t2 <- fresh_uvar;
         () <- infer_pes (match_info l e pes) ienv pes t1 t2;
         return t2
    od) ∧
  (infer_e l ienv (Let x e1 e2) =
  (* Don't do polymorphism for non-top-level lets
    if is_value e1 then
      do n <- get_next_uvar;
         t1 <- infer_e l ienv e1;
         t1' <- apply_subst t1;
         (num_gen,s,t1'') <- return (generalise n 0 FEMPTY t1');
         t2 <- infer_e l (ienv with inf_v:=(bind x (num_gen,t1'') ienv.inf_v)) e2;
         return t2
      od
    else
      *)
      do t1 <- infer_e l ienv e1;
         t2 <- infer_e l (ienv with <| inf_v := nsOptBind x (0,t1) ienv.inf_v;
                                       mv := msOptBind x (0,t1) ienv.mv |>) e2;
         return t2
      od) ∧
  (* Don't do polymorphism for non-top-level let recs
  (infer_e l ienv (Letrec funs e) =
    do () <- guard (ALL_DISTINCT (MAP FST funs)) "Duplicate function name variable";
       next <- get_next_uvar;
       uvars <- n_fresh_uvar (LENGTH funs);
       env' <- return (merge (list$MAP2 (\(f,x,e) uvar. (f,(0,uvar))) funs uvars) env);
       funs_ts <- infer_funs l (ienv with inf_v := env') funs;
       () <- add_constraints l uvars funs_ts;
       ts <- apply_subst_list uvars;
       (num_gen,s,ts') <- return (generalise_list next 0 FEMPTY ts);
       env'' <- return (merge (list$MAP2 (\(f,x,e) t. (f,(num_gen,t))) funs ts') env);
       t <- infer_e l (ienv with inf_v := env'') e;
       return t
    od) ∧
    *)
  (infer_e l ienv (Letrec funs e) =
    do
      check_dups l (\n. concat [«Duplicate function name »; n;
                                « in mutually recursive function definition»])
                   (MAP FST funs);
       uvars <- n_fresh_uvar (LENGTH funs);
       env' <- return (nsAppend (alist_to_ns (list$MAP2 (\(f,x,e) uvar. (f,(0,uvar))) funs uvars)) ienv.inf_v);
       menv' <- return (msBindList (list$MAP2 (\(f,x,e) uvar. (f,(0,uvar))) funs uvars) ienv.mv);
       funs_ts <- infer_funs l (ienv with <| inf_v := env'; mv := menv' |>) funs;
       () <- add_constraints
               (mismatch_info l «a use of a recursive function requires type»
                                «but its definition has type»)
               uvars funs_ts;
       t <- infer_e l (ienv with <| inf_v := env'; mv := menv' |>) e;
       return t
    od) ∧
  (infer_e l ienv (Tannot e t) =
    do t' <- infer_e l ienv e ;
       t'' <- type_name_check_subst l
              (\tv. concat [«Type variable »; tv; « found in type annotation. »;
                            «Type variables are not supported in type annotations.»])
              ienv.mt [] t;
       () <- add_constraint
               (exp_info l e «this has type» «but its annotation is»)
               t' (infer_type_subst [] t'');
       return t'
     od) ∧
  (infer_e l ienv (Lannot e new_l) =
    infer_e (l with loc := SOME new_l) ienv e) ∧
  (infer_e l ienv (Open path e) =
    do opened <- infer_open l path ienv;
       infer_e l (extend_dec_ienv opened ienv) e
    od) ∧
  (infer_e l ienv (Assert e sa) =
    do t <- infer_e l ienv e;
       () <- infer_shape l ienv sa t;
       return t
    od) ∧
  (infer_es l ienv [] =
    return []) ∧
  (infer_es l ienv (e::es) =
    do t <- infer_e l ienv e;
       ts <- infer_es l ienv es;
       return (t::ts)
    od) ∧
  (infer_pes l ienv [] t1 t2 =
     return ()) ∧
  (infer_pes l ienv ((p,g,e)::pes) t1 t2 =
    do (t1', env') <- infer_p (pat_info l e) ienv p;
      check_dups (pat_info l e) (\n. concat [«Duplicate variable »; n; « in pattern»])
                (MAP FST env');
       () <- add_constraint (pat_mismatch_info l e) t1 t1' ;
       ienv' <- return (ienv with <| inf_v := nsAppend (alist_to_ns (MAP (\(n,t). (n,(0,t))) env')) ienv.inf_v;
                                     mv := msBindList (MAP (\(n,t). (n,(0,t))) env') ienv.mv |>);
       () <- (case g of
              | NONE => return ()
              | SOME ge =>
                do t <- infer_e l ienv' ge;
                   add_constraint
                     (exp_info l ge «the guard has type» «but the expected type is»)
                     t (Infer_Tapp [] Tbool_num)
                od);
       t2' <- infer_e l ienv' e;
       () <- add_constraint
               (exp_info l e «the previous results have type» «but this one has type»)
               t2 t2';
       () <- infer_pes l ienv pes t1 t2;
       return ()
    od) ∧
  (infer_funs l ienv [] = return []) ∧
  (infer_funs l ienv ((f, x, e)::funs) =
    do uvar <- fresh_uvar;
       t <- infer_e l (ienv with <| inf_v := nsBind x (0,uvar) ienv.inf_v;
                                    mv := msBind x (0,uvar) ienv.mv |>) e;
       ts <- infer_funs l ienv funs;
       return (Infer_Tapp [uvar;t] Tfn_num::ts)
    od)
Termination
  WF_REL_TAC ‘measure (\x. case x of
  | INL (_,_,e) => exp_size e
  | INR (INL (_,_,es)) => list_size exp_size es
  | INR (INR (INL (_,_,pes,_,_))) => list_size (pair_size pat_size
         (pair_size (option_size exp_size) exp_size)) pes
  | INR (INR (INR (_,_,funs))) =>
    list_size (pair_size mlstring_size
         (pair_size mlstring_size exp_size)) funs)’ >>
  rw []
End

Theorem FUN_EQ_THM_state[local]:
  f = g ⇔ ∀s. f s = g s
Proof
  gvs [FUN_EQ_THM]
QED

Theorem infer_e_expand = infer_e_def
  |> SRULE [check_dups_eq_find_dup,ignore_bind_guard,bind_type_name_check_subst]
  |> SRULE [st_ex_bind_triple]
  |> SRULE [st_ex_bind_pair]
  |> SRULE [st_ex_bind_def,st_ex_ignore_bind_def,FUN_EQ_THM_state,st_ex_return_def,
            failwith_def,option_case_rand,COND_RATOR];

Theorem infer_shape_expand = infer_shape_def
  |> SRULE [st_ex_bind_pair]
  |> SRULE [st_ex_bind_def,st_ex_ignore_bind_def,FUN_EQ_THM_state,st_ex_return_def,
            failwith_def];

Definition lift_ienv_def:
  lift_ienv mn ienv =
    <| inf_v := nsLift mn ienv.inf_v;
       inf_c := nsLift mn ienv.inf_c;
       inf_t := nsLift mn ienv.inf_t;
       mv := msLift mn ienv.mv;
       mc := msLift mn ienv.mc;
       mt := msLift mn ienv.mt |>
End

(* type_name_subst and build_ctor_tenv, on the copy of tenvT *)
Definition type_name_subst_ms_def:
  type_name_subst_ms tenvT (Atvar tv) = Tvar tv ∧
  type_name_subst_ms tenvT (Attup ts) = Ttup (MAP (type_name_subst_ms tenvT) ts) ∧
  type_name_subst_ms tenvT (Atfun t1 t2) =
    Tfn (type_name_subst_ms tenvT t1) (type_name_subst_ms tenvT t2) ∧
  type_name_subst_ms tenvT (Atapp ts tc) =
    let args = MAP (type_name_subst_ms tenvT) ts in
      case msLookup tenvT tc of
      | SOME (tvs, t) => type_subst (alist_to_fmap (ZIP (tvs, args))) t
      | NONE => Ttup args
End

Definition build_ctor_tenv_ms_def:
  build_ctor_tenv_ms tenvT [] [] = alist_to_ns [] ∧
  build_ctor_tenv_ms tenvT ((tvs,tn,ctors)::tds) (id::ids) =
    nsAppend
      (build_ctor_tenv_ms tenvT tds ids)
      (alist_to_ns
        (REVERSE
          (MAP
            (λ(cn,ts). (cn,(tvs,MAP (type_name_subst_ms tenvT) ts, id)))
            ctors))) ∧
  build_ctor_tenv_ms tenvT _ _ = alist_to_ns []
End

(* Select a module's inference components as a declaration delta. *)

Theorem open_ienv_success_components:
  open_ienv path ienv = SOME opened ⇒
  nsOpen path ienv.inf_v = SOME opened.inf_v ∧
  nsOpen path ienv.inf_c = SOME opened.inf_c ∧
  nsOpen path ienv.inf_t = SOME opened.inf_t
Proof
  rw [open_ienv_def] >>
  every_case_tac >> gvs []
QED

Theorem infer_open_success:
  infer_open l path ienv st = (M_success opened,st') ⇔
  open_ienv path ienv = SOME opened ∧ st' = st
Proof
  Cases_on `open_ienv path ienv` >>
  simp [infer_open_def, failwith_def, st_ex_return_def] >>
  metis_tac []
QED

Theorem infer_open_missing:
  open_ienv path ienv = NONE ⇒
  infer_open l path ienv st =
    (M_failure
       (l.loc,concat [«Undefined module: »; mod_path_to_string path]),st)
Proof
  simp [infer_open_def, failwith_def]
QED

Definition infer_d_def:
(infer_d ienv (Dlet locs p e) =
  do () <- init_state;
     n <- get_next_uvar;
     t1 <- infer_e <| loc := SOME locs; err := ienv.inf_t; ctx := NoCtx |> ienv e;
     (t2,env') <- infer_p <| loc := SOME locs; err := ienv.inf_t; ctx := NoCtx |> ienv p;
     check_dups <| loc := SOME locs; err := ienv.inf_t; ctx := NoCtx |>
                   (\n. concat [«Duplicate variable »; n;
                                « in the left-hand side of a definition»])
                (MAP FST env');
     () <- add_constraint
             (exp_info <| loc := SOME locs; err := ienv.inf_t; ctx := NoCtx |> e
                «the right-hand side has type» «but the pattern has type»)
             t1 t2;
     ts <- apply_subst_list (MAP SND env');
     (num_tvs, s, ts') <- return (generalise_list n 0 FEMPTY ts);
     () <- guard (num_tvs = 0 ∨ is_value e) <| loc := SOME locs; err := ienv.inf_t; ctx := NoCtx |>
                 (concat [«Value restriction violated: this definition would have a »;
                          «polymorphic type, but its right-hand side is not a »;
                          «function or another value»]);
     return <| inf_v := alist_to_ns (ZIP (MAP FST env', MAP (\t. (num_tvs, t)) ts'));
               inf_c := nsEmpty;
               inf_t := nsEmpty;
               mv := alist_to_ms (ZIP (MAP FST env', MAP (\t. (num_tvs, t)) ts'));
               mc := msEmpty;
               mt := msEmpty |>
  od) ∧
(infer_d ienv (Dletrec locs funs) =
  do
    check_dups <| loc := SOME locs; err := ienv.inf_t; ctx := NoCtx |>
       (\n. concat [«Duplicate function name »; n;
            « in a mutually recursive function definition»])
               (MAP FST funs);
     () <- init_state;
     next <- get_next_uvar;
     uvars <- n_fresh_uvar (LENGTH funs);
     env' <- return (nsAppend (alist_to_ns (list$MAP2 (\(f,x,e) uvar. (f,(0,uvar))) funs uvars)) ienv.inf_v);
     menv' <- return (msBindList (list$MAP2 (\(f,x,e) uvar. (f,(0,uvar))) funs uvars) ienv.mv);
     funs_ts <- infer_funs <| loc := SOME locs; err := ienv.inf_t; ctx := NoCtx |>
                           (ienv with <| inf_v := env'; mv := menv' |>) funs;
     () <- add_constraints
             (mismatch_info <| loc := SOME locs; err := ienv.inf_t; ctx := NoCtx |>
                «a use of a recursive function requires type»
                «but its definition has type»)
             uvars funs_ts;
     ts <- apply_subst_list uvars;
     (num_gen,s,ts') <- return (generalise_list next 0 FEMPTY ts);
     return <| inf_v := alist_to_ns (list$MAP2 (\(f,x,e) t. (f,(num_gen,t))) funs ts');
               inf_c := nsEmpty;
               inf_t := nsEmpty;
               mv := alist_to_ms (list$MAP2 (\(f,x,e) t. (f,(num_gen,t))) funs ts');
               mc := msEmpty;
               mt := msEmpty |>
  od) ∧
(infer_d ienv (Dtype locs tdefs) =
  do
     tids <- n_fresh_id (LENGTH tdefs);
     ienvT1 <- return (alist_to_ns (MAP2 (\ (tvs,tn,ctors) i . (tn, (tvs, Tapp (MAP Tvar tvs) i))) tdefs tids));
     menvT1 <- return (alist_to_ms (MAP2 (\ (tvs,tn,ctors) i . (tn, (tvs, Tapp (MAP Tvar tvs) i))) tdefs tids));
     menvT2 <- return (msAppendL ienvT1 menvT1 ienv.mt);
     check_type_definition <| loc := SOME locs; err := ienv.inf_t; ctx := NoCtx |> menvT2 tdefs;
     ctors <- return (build_ctor_tenv_ms menvT2 tdefs tids);
     return <| inf_v := nsEmpty;
               inf_c := ctors;
               inf_t := ienvT1;
               mv := msEmpty;
               mc := ns_copy ctors;
               mt := menvT1 |>
  od) ∧
(infer_d ienv (Dtabbrev locs tvs tn t) =
  do
    check_dups <| loc := SOME locs; err := ienv.inf_t; ctx := NoCtx |>
       (\n. concat [«Duplicate type variable bindings for »;
                    n; « in type abbreviation »;
                    tn])
              tvs;
     t' <- type_name_check_subst <| loc := SOME locs; err := ienv.inf_t; ctx := NoCtx |>
            (\tv. concat [«Unbound type variable »; tv; « in type abbreviation »; tn])
            ienv.mt tvs t;
     return <| inf_v := nsEmpty;
               inf_c := nsEmpty;
               inf_t := nsSing tn (tvs,t');
               mv := msEmpty;
               mc := msEmpty;
               mt := msSing tn (tvs,t') |>
  od) ∧
(infer_d ienv (Dexn locs cn ts) =
  do
    ts' <- type_name_check_subst_list <| loc := SOME locs; err := ienv.inf_t; ctx := NoCtx |>
            (\tv. concat [«Type variable »; tv; « found in declaration of exception »; cn;
                          «. Type variables are not allowed in exception declarations.»])
            ienv.mt [] ts;
    return <| inf_v := nsEmpty;
              inf_c := nsSing cn ([], ts', Texn_num);
              inf_t := nsEmpty;
              mv := msEmpty;
              mc := msSing cn ([], ts', Texn_num);
              mt := msEmpty |>
  od) ∧
(infer_d ienv (Dopen locs path) =
  infer_open <|loc := SOME locs; err := ienv.inf_t; ctx := NoCtx|> path ienv) ∧
(infer_d ienv (Denv n) =
  failwith <| loc := NONE; err := ienv.inf_t; ctx := NoCtx |>
    («Env declaration (Denv) is not supported.»)) ∧
(infer_d ienv (Dmod mn ds) =
  do ienv' <- infer_ds ienv ds;
     return (lift_ienv mn ienv')
  od) ∧
(infer_d ienv (Dlocal lds ds) =
  do ienv' <- infer_ds ienv lds;
    infer_ds (extend_dec_ienv ienv' ienv) ds
  od) ∧
(infer_ds ienv [] =
  return <| inf_v := nsEmpty; inf_c := nsEmpty; inf_t := nsEmpty;
            mv := msEmpty; mc := msEmpty; mt := msEmpty |>) ∧
(infer_ds ienv (d::ds) =
  do
    ienv' <- infer_d ienv d;
    ienv'' <- infer_ds (extend_dec_ienv ienv' ienv) ds;
    return (extend_dec_ienv ienv'' ienv')
  od)
End

Theorem infer_d_expand = infer_d_def
  |> SRULE [check_dups_eq_find_dup,bind_guard,bind_type_name_check_subst]
  |> SRULE [st_ex_bind_triple]
  |> SRULE [st_ex_bind_pair]
  |> SRULE [st_ex_bind_def,st_ex_ignore_bind_def,FUN_EQ_THM,st_ex_return_def,
            failwith_def,option_case_rand];

(* infer_ds, accumulating the declarations' environments onto acc *)
Definition infer_ds_acc_def:
  infer_ds_acc ienv acc [] = return acc ∧
  infer_ds_acc ienv acc (d::ds) =
    do
      ienv' <- infer_d ienv d;
      infer_ds_acc (extend_dec_ienv ienv' ienv) (extend_dec_ienv ienv' acc) ds
    od
End

(* The starting Id should be greater than Tlist_num :: (Tbool_num :: prim_type_nums) *)
Definition start_type_id_def:
  start_type_id =
    ^(EVAL``(FOLDR MAX 0 (Tlist_num :: (Tbool_num :: prim_type_nums)))+1`` |> rconc)
End

Definition infertype_prog_def:
  infertype_prog ienv prog =
    case FST (infer_ds ienv prog (init_infer_state <| next_uvar := 0; subst := FEMPTY; next_id := start_type_id |>)) of
    | M_success new_ienv => M_success (extend_dec_ienv new_ienv ienv)
    | M_failure x => M_failure x
End

Definition infertype_prog_inc_def:
  infertype_prog_inc (ienv, next_id) prog =
  case infer_ds ienv prog (init_infer_state <| next_id := next_id |>) of
    (M_success new_ienv, st) =>
    (M_success (extend_dec_ienv new_ienv ienv, st.next_id))
  | (M_failure x, _) => M_failure x
End

Definition init_config_def:
  init_config : inf_env =
    <| inf_c := primTypes$prim_tenv.c;
       inf_v := nsEmpty;
       inf_t := primTypes$prim_tenv.t;
       mc := ns_copy primTypes$prim_tenv.c;
       mv := ns_copy nsEmpty;
       mt := ns_copy primTypes$prim_tenv.t |>
End

(* The following aren't needed to run the inferencer, but are useful in the proofs
 * about it *)

Definition infer_deBruijn_inc_def:
  (infer_deBruijn_inc n (Infer_Tvar_db m) =
    Infer_Tvar_db (m + n)) ∧
  (infer_deBruijn_inc n (Infer_Tapp ts tn) =
    Infer_Tapp (MAP (infer_deBruijn_inc n) ts) tn) ∧
  (infer_deBruijn_inc n (Infer_Tuvar m) =
    Infer_Tuvar m)
End

Definition infer_subst_def:
  (infer_subst s (Infer_Tvar_db n) = Infer_Tvar_db n) ∧
  (infer_subst s (Infer_Tapp ts tc) = Infer_Tapp (MAP (infer_subst s) ts) tc) ∧
  (infer_subst s (Infer_Tuvar n) =
    case FLOOKUP s n of
        NONE => Infer_Tuvar n
      | SOME m => Infer_Tvar_db m)
End

Definition pure_add_constraints_def:
(pure_add_constraints s [] s' = (s = s')) ∧
(pure_add_constraints s1 ((t1,t2)::rest) s' =
  ?s2. (t_unify s1 t1 t2 = SOME s2) ∧
       pure_add_constraints s2 rest s')
End

Definition check_t_def:
  (check_t n uvars (Infer_Tuvar v) = (v ∈ uvars)) ∧
  (check_t n uvars (Infer_Tvar_db n') =
    (n' < n)) ∧
  (check_t n uvars (Infer_Tapp ts tc) = EVERY (check_t n uvars) ts)
End

Definition ienv_val_ok_def:
ienv_val_ok uvars env =
  nsAll (\x (tvs,t). check_t tvs uvars t) env
End

Definition check_s_def:
check_s tvs uvs s =
  !uv. uv ∈ FDOM s ⇒ check_t tvs uvs (s ' uv)
End

(* Adding the constraints extra_constraints moves the constraint set from s1 to
 * s2, and s2 is required to be complete in that it assigns to (at least) all
 * the uvars ≤ next_uvar, and when we apply it to any uvar, we get back a type
 * without any uvars in it. *)
Definition sub_completion_def:
sub_completion tvs next_uvar s1 extra_constraints s2 =
  (pure_add_constraints s1 extra_constraints s2 ∧
   (count next_uvar SUBSET FDOM s2) ∧
   (!uv. uv ∈ FDOM s2 ⇒ check_t tvs {} (t_walkstar s2 (Infer_Tuvar uv))))
End

(* printing of types *)

Definition alist_nub_def:
  alist_nub [] = [] /\
  alist_nub ((x,y)::xs) = (x,y) :: alist_nub (FILTER (\t. x <> FST t) xs)
Termination
  WF_REL_TAC `measure LENGTH` \\ fs [LESS_EQ,LENGTH_FILTER_LEQ]
End

Definition ns_nub_def:
  ns_nub (Bind xs ys) = Bind (alist_nub xs) (alist_nub (inner_ns_nubs ys)) ∧
  inner_ns_nubs [] = [] ∧
  inner_ns_nubs ((x,y)::tl) = (x, ns_nub y)::inner_ns_nubs tl
End

Definition ns_to_alist_def:
  (ns_to_alist (Bind [] []) = []) /\
  (ns_to_alist (Bind [] ((n,x)::ms)) =
    MAP (\(x,y). (n ^ «.» ^ x,y)) (ns_to_alist x) ++
    ns_to_alist (Bind [] ms)) /\
  (ns_to_alist (Bind ((s,x)::xs) m) = (s,x) :: ns_to_alist (Bind xs m))
End

Definition inf_env_to_types_string_def:
  inf_env_to_types_string s =
    let l = ns_to_alist (ns_nub s.inf_v) in
    let xs = MAP (\(n,_,t). concat [n; «: »;
                                    inf_type_to_string s.inf_t t;
                                    «\n»;]) l in
      (* sort mlstring_le *) REVERSE xs
End
