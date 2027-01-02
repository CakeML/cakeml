(*
  Proof of semantic preservation from Scheme to CakeML
*)
Theory scheme_to_cakeProof
Ancestors
  mlstring mlint scheme_to_cake_env scheme_ast scheme_semantics scheme_to_cake
  scheme_semanticsProps ast evaluate evaluateProps ml_prog (*primSemEnv num ffi*)
  semanticPrimitives namespace primTypes namespaceProps integer basicSize
  wellorder
Libs
  preamble computeLib

val _ = (max_print_depth := 30);

Type state = ``:'ffi semanticPrimitives$state``

Definition closure_in_env_def:
  closure_in_env env dec env_cl =
    case dec of
      | Dlet _ (Pvar x) e => nsLookup env.v (Short x) = SOME (case evaluate
          (<|clock:=0;next_type_stamp:=0;next_exn_stamp:=0|> :unit state)
          env_cl [e] of
        | (st', Rval [v]) => v)
      | Dletrec _ funs => EVERY
          (λ(f,_,_). nsLookup env.v (Short f) = SOME $ Recclosure env_cl funs f)
        funs
End

Definition scheme_cons_env_def[nocompute]:
  scheme_cons_env = nsAppend scheme_to_cake_env_env_1.c init_env.c
End

Theorem scheme_cons_env_simp =
  scheme_cons_env_def
  |> SRULE [Once scheme_init_env_defs, init_env_def]
  |> SRULE [Once scheme_init_env_defs]
  |> SRULE [scheme_to_cake_env_env_def, empty_env_def]
  |> SRULE [Ntimes write_cons_def 22]
  |> SRULE [nsBind_def, nsEmpty_def, nsAppend_def];

Theorem scheme_env_app_def[allow_rebind, compute] = SRULE [] $ EVAL_RULE $ zDefine ‘
  scheme_env_app env <=>
    env.c = scheme_cons_env ∧
    EVERY (λ dec. ∃ env_cl . env_cl.c = scheme_cons_env ∧ closure_in_env env dec env_cl)
      (TAKE 2 scheme_basis ++ DROP 3 scheme_basis ++ [scheme_basis_list]) /\
    (? env_sminus . env_sminus.c = scheme_cons_env /\ closure_in_env env (EL 2 scheme_basis) env_sminus /\
      (? env_sadd . env_sadd.c = scheme_cons_env /\ closure_in_env env_sminus (EL 0 scheme_basis) env_sadd))
’;

Theorem scheme_env_def[allow_rebind, compute] = SRULE [] $ RESTR_EVAL_RULE [``scheme_env_app``] $ zDefine ‘
  scheme_env env <=>
    env.c = scheme_cons_env ∧
    (∃ env_app .
      scheme_env_app env_app ∧
      closure_in_env env scheme_basis_app env_app) /\
    ? env_list .
      env_list.c = scheme_cons_env /\
      closure_in_env env scheme_basis_list env_list
’;

val scheme_init_conjs = BODY_CONJUNCTS scheme_init_env_defs;
val scheme_init_env_defs_but_1 = LIST_CONJ $ append (List.take (scheme_init_conjs,9)) (List.drop (scheme_init_conjs,10));

Theorem basis_scheme_env:
  scheme_env scheme_to_cake_env
Proof
  simp[scheme_env_def, scheme_to_cake_env_def]
  >> rpt conj_tac >- (
    simp[merge_env_def]
    >> simp[Once scheme_init_env_defs]
    >> simp[Once scheme_init_env_defs]
    >> simp[Once scheme_init_env_defs]
    >> simp[Once scheme_init_env_defs]
    >> simp[Once scheme_init_env_defs]
    >> simp[Once scheme_init_env_defs]
    >> simp[Once scheme_init_env_defs]
    >> simp[Once scheme_init_env_defs]
    >> simp[Once scheme_init_env_defs]
    >> simp[Once scheme_init_env_defs]
    >> simp[Once scheme_init_env_defs]
    >> simp[Once scheme_init_env_defs]
    >> simp[scheme_cons_env_def]
  )
  >- (
    qexists ‘merge_env scheme_to_cake_env_env_12 init_env’
    >> simp[cj 11 scheme_init_env_defs]
    >> simp[scheme_init_v_defs]
    >> simp[merge_env_def]
    >> simp[scheme_env_app_def]
    >> simp[cj 12 scheme_init_env_defs]
    >> simp[cj 13 scheme_init_env_defs]
    >> simp[cj 14 scheme_init_env_defs]
    >> simp[cj 2 scheme_init_env_defs]
    >> simp[cj 3 scheme_init_env_defs]
    >> simp[cj 4 scheme_init_env_defs]
    >> simp[cj 5 scheme_init_env_defs]
    >> simp[cj 6 scheme_init_env_defs]
    >> simp[cj 7 scheme_init_env_defs]
    >> simp[cj 8 scheme_init_env_defs]
    >> simp[cj 9 scheme_init_env_defs]
    >> simp[scheme_cons_env_def]
    >> simp[scheme_init_v_defs, merge_env_def]
    >> simp[scheme_init_env_cons]
    >> simp[scheme_init_env_defs_but_1]
    >> simp[scheme_init_v_defs]
    >> simp[merge_env_def]
  )
  >> simp[cj 11 scheme_init_env_defs]
  >> simp[merge_env_def]
  >> simp[cj 12 scheme_init_env_defs]
  >> simp[scheme_cons_env_def]
  >> simp[scheme_init_v_defs, merge_env_def]
  >> simp[scheme_init_env_defs_but_1]
QED

(*
Example lambda calculus code of conditional expression,
before and after step in CEK machine

(\k0 -> (\k1 -> k1 $ SBool T)
  (\t0 -> match t0
          | SBool F => (\k2 -> k2 (SNum 1)) k0
          | _ => (\k2 -> k2 (SNum 2)) k0))
(\t -> t)

-->

(\k1 -> k1 $ SBool T)
(\t0 -> match t0
        | SBool F => (\k2 -> k2 (SNum 1)) (\t -> t)
        | _ => (\k2 -> k2 (SNum 2)) (\t -> t)))
*)

Theorem scheme_conses_def[allow_rebind, compute] = EVAL_RULE $ SRULE [scheme_cons_env_simp] $ zDefine‘
  scheme_conses = case scheme_cons_env of
    Bind cs _ => MAP FST cs
’;

Theorem scheme_runtime_funs_def[allow_rebind, compute] = EVAL_RULE $ SRULE [scheme_cons_env_simp] $ zDefine‘
  scheme_runtime_funs = FOLDL (λ acc dec. acc ++ case dec of
    | Dlet _ (Pvar x) _ => [x]
    | Dletrec _ funs => MAP FST funs) [] $
    scheme_basis ++ [scheme_basis_list; scheme_basis_app]
’;

Definition scheme_typestamp_def:
  scheme_typestamp con = SND $ THE $ nsLookup scheme_cons_env (Short con)
End

Theorem scheme_typestamp_eq[simp, compute] = SRULE [] $
  SIMP_CONV pure_ss [SimpRHS, scheme_typestamp_def, EVERY_DEF,
      scheme_conses_def, SND, THE_DEF, nsLookup_def, scheme_cons_env_simp]
    “EVERY (λ x . scheme_typestamp x = scheme_typestamp x) scheme_conses”;

Inductive env_rel:
  FEVERY (λ (x, l).
    nsLookup env.v (Short («var» ^ x)) = SOME (Loc T l)) se
  ⇒
  env_rel se env
End

Theorem vcons_list_def[allow_rebind] = SRULE [] $ Define ‘
  vcons_list [] = Conv (SOME (scheme_typestamp «[]»)) [] ∧
  vcons_list (v::vs) = Conv (SOME (scheme_typestamp «::»)) [v; vcons_list vs]
’;

Definition cps_app_ts_def:
  cps_app_ts (v::vs) = (let
    (t, ts) = cps_app_ts vs
  in
    («t» ^ toString (SUC (LENGTH ts)), t::ts)) ∧

  cps_app_ts [] = («t0», [])
End

val (bool_val_rel_rules,bool_val_rel_ind,bool_val_rel_cases) =
(fn (x,y,z) => (SRULE [] x,SRULE [] y, SRULE [] z)) $ Hol_reln ‘
  bool_val_rel T (Conv (SOME (scheme_typestamp «True»)) []) ∧
  bool_val_rel F (Conv (SOME (scheme_typestamp «False»)) [])
’;

val (prim_val_rel_rules,prim_val_rel_ind,prim_val_rel_cases) =
(fn (x,y,z) => (SRULE [] x,SRULE [] y, SRULE [] z)) $ Hol_reln ‘
  prim_val_rel SAdd (Conv (SOME (scheme_typestamp «SAdd»)) []) ∧
  prim_val_rel SMul (Conv (SOME (scheme_typestamp «SMul»)) []) ∧
  prim_val_rel SMinus (Conv (SOME (scheme_typestamp «SMinus»)) []) ∧
  prim_val_rel SEqv (Conv (SOME (scheme_typestamp «SEqv»)) []) ∧
  prim_val_rel CallCC (Conv (SOME (scheme_typestamp «CallCC»)) []) ∧
  prim_val_rel Cons (Conv (SOME (scheme_typestamp «Cons»)) []) ∧
  prim_val_rel Car (Conv (SOME (scheme_typestamp «Car»)) []) ∧
  prim_val_rel Cdr (Conv (SOME (scheme_typestamp «Cdr»)) []) ∧
  prim_val_rel IsNull (Conv (SOME (scheme_typestamp «IsNull»)) []) ∧
  prim_val_rel IsPair (Conv (SOME (scheme_typestamp «IsPair»)) [])
’;

Inductive val_cont_rels:
[~SBool:]
  bool_val_rel b mlb
  ==>
  ml_v_vals (SBool b) $ Conv (SOME (scheme_typestamp «SBool»)) [mlb]
[~SNum:]
  ml_v_vals (SNum i) $
    Conv (SOME (scheme_typestamp «SNum»)) [Litv (IntLit i)]
[~Prim:]
  prim_val_rel prim mlprim
  ==>
  ml_v_vals (Prim prim) $ Conv (SOME (scheme_typestamp «Prim»)) [mlprim]
[~Wrong:]
  ml_v_vals (Wrong s) $
    Conv (SOME (scheme_typestamp «Wrong»)) [Litv (StrLit $ implode s)]
[~Proc:]
  scheme_env env ∧
  env_rel se env
  ⇒
  ml_v_vals (Proc se xs xp e) $
    Conv (SOME (scheme_typestamp «Proc»)) [
      Closure env «k» $ Fun «ts» $ proc_ml xs xp $ cps_transform e «k»
    ]
[~Throw:]
  cont_rel ks kv
  ⇒
  ml_v_vals (Throw ks) $
    Conv (SOME (scheme_typestamp «Throw»)) [kv]
[~PairP:]
  ml_v_vals (PairP l) $
    Conv (SOME (scheme_typestamp «PairP»)) [Loc T l]
[~Null:]
  ml_v_vals Null $
    Conv (SOME (scheme_typestamp «Null»)) []

[~Id:]
  scheme_env env
  ⇒
  cont_rel []
    (Closure env «t» (Var (Short «t»)))
[~CondK:]
  cont_rel ks kv ∧
  nsLookup env.v (Short «k») = SOME kv ∧
  scheme_env env ∧
  env_rel se env
  ⇒
  cont_rel ((se, CondK te fe) :: ks)
    (Closure env «t» $ Mat (Var (Short «t»)) [
      (Pcon (SOME $ Short «SBool») [Pcon (SOME $ Short «False») []], NONE, cps_transform fe «k»);
      (Pany, NONE, cps_transform te «k»)
    ])
[~ApplyK_NONE:]
  cont_rel ks kv ∧
  nsLookup env.v (Short «k») = SOME kv ∧
  inner = cps_transform_app (Var (Short «t»)) [] es «k» ∧
  scheme_env env ∧
  env_rel se env
  ⇒
  cont_rel ((se, ApplyK NONE es) :: ks)
    (Closure env «t» $ inner)
[~ApplyK_SOME:]
  cont_rel ks kv ∧
  nsLookup env.v (Short «k») = SOME kv ∧
  (t, ts) = cps_app_ts vs ∧
  inner = cps_transform_app (Var (Short «t»))
    (MAP (Var o Short) (t::ts)) es «k» ∧
  ml_v_vals fn mlfn ∧
  nsLookup env.v (Short «t») = SOME mlfn ∧
  LIST_REL ml_v_vals vs mlvs ∧
  LIST_REL (λ x mlv . nsLookup env.v (Short x) = SOME mlv) ts mlvs ∧
  scheme_env env ∧
  env_rel se env
  ⇒
  cont_rel ((se, ApplyK (SOME (fn, vs)) es) :: ks)
    (Closure env t $ inner)
[~BeginK:]
  cont_rel ks kv ∧
  nsLookup env.v (Short «k») = SOME kv ∧
  inner = cps_transform_seq «k» es e ∧
  scheme_env env ∧
  env_rel se env
  ⇒
  cont_rel ((se, BeginK es e) :: ks)
    (Closure env «_» $ inner)
[~SetK:]
  cont_rel ks kv ∧
  nsLookup env.v (Short «k») = SOME kv ∧
  inner = refunc_set (Var (Short «t»)) «k» x ∧
  scheme_env env ∧
  env_rel se env
  ⇒
  cont_rel ((se, SetK x) :: ks)
    (Closure env «t» $ inner)
[~LetinitK:]
  cont_rel ks kv ∧
  nsLookup env.v (Short «k») = SOME kv ∧
  (t, ts) = cps_app_ts xvs ∧
  inner = cps_transform_letinit
    ((x,Var (Short t))::ZIP (MAP FST xvs, MAP (Var o Short) ts))
    bs e «k» ∧
  LIST_REL ml_v_vals (MAP SND xvs) mlvs ∧
  LIST_REL (λ x mlv . nsLookup env.v (Short x) = SOME mlv) ts mlvs ∧
  scheme_env env ∧
  env_rel se env
  ⇒
  cont_rel ((se, LetinitK xvs x bs e) :: ks)
    (Closure env t $ inner)
End

Theorem val_cont_rels_ind[allow_rebind] = SRULE [] $ val_cont_rels_ind;
Theorem ml_v_vals_cases = SRULE [] $ cj 1 val_cont_rels_cases;
Theorem cont_rel_cases = cj 2 val_cont_rels_cases;

Theorem mlv_always_conv:
  ! v mlv .
    ml_v_vals v mlv
    ==>
    ? cons type pos vs .
      mlv = Conv (SOME (TypeStamp cons type pos)) vs /\
      (? sbool_pos . TypeStamp «SBool» type sbool_pos = scheme_typestamp «SBool») /\
      (cons = «SNum» ==> TypeStamp cons type pos = scheme_typestamp «SNum») /\
      (cons = «SBool» ==> TypeStamp cons type pos = scheme_typestamp «SBool») /\
      (cons = «PairP» ==> TypeStamp cons type pos = scheme_typestamp «PairP») /\
      (cons = «Null» ==> TypeStamp cons type pos = scheme_typestamp «Null»)
Proof
  rpt strip_tac
  >> gvs[Once ml_v_vals_cases]
QED

Theorem mlv_always_conv[allow_rebind] = SRULE [] mlv_always_conv;

Theorem ml_v_vals_not_num:
  ml_v_vals v mlv /\ (!n. v <> SNum n) ==>
  !xs. mlv <> Conv (SOME (scheme_typestamp «SNum»)) xs
Proof
  rpt strip_tac
  >> gvs[Once ml_v_vals_cases]
QED

Theorem ml_v_vals_not_bool:
  ml_v_vals v mlv /\ (!b. v <> SBool b) ==>
  !xs. mlv <> Conv (SOME (scheme_typestamp «SBool»)) xs
Proof
  rpt strip_tac
  >> gvs[Once ml_v_vals_cases]
QED

val (store_entry_rel_rules,store_entry_rel_ind,store_entry_rel_cases) =
(fn (x,y,z) => (SRULE [] x,SRULE [] y, SRULE [] z)) $ Hol_reln ‘
  store_entry_rel (Mut NONE) (Refv (Conv (SOME (scheme_typestamp «None»)) [])) ∧
  (ml_v_vals v mlv
  ⇒
  store_entry_rel (Mut (SOME v)) (Refv (Conv (SOME (scheme_typestamp «Some»)) [mlv]))) ∧
  (ml_v_vals v1 mlv1 ∧
  ml_v_vals v2 mlv2
  ⇒
  store_entry_rel (Pair (v1, v2)) (Varray [mlv1; mlv2]))
’;

Theorem scheme_cons_lookup:
  ! env . scheme_env env ==> EVERY (\c . nsLookup env.c (Short c) = nsLookup scheme_cons_env (Short c)) scheme_conses
Proof
  rpt strip_tac
  >> gvs[scheme_env_def, scheme_cons_env_simp, scheme_conses_def, nsLookup_def]
QED

Theorem scheme_app_cons_lookup:
  ! env . scheme_env_app env ==> EVERY (\c . nsLookup env.c (Short c) = nsLookup scheme_cons_env (Short c)) scheme_conses
Proof
  rpt strip_tac
  >> gvs[scheme_env_app_def, scheme_cons_env_simp, scheme_conses_def, nsLookup_def]
QED

Theorem scheme_env_cons_lookup:
  EVERY (\c . nsLookup scheme_cons_env (Short c) = nsLookup scheme_cons_env (Short c)) scheme_conses
Proof
  simp[]
QED

val _ = augment_srw_ss $ single $ rewrites $ BODY_CONJUNCTS $ SRULE [IMP_CONJ_THM, scheme_cons_env_simp, nsLookup_def] $ RESTR_EVAL_RULE [``scheme_env``] scheme_cons_lookup;
val _ = augment_srw_ss $ single $ rewrites $ BODY_CONJUNCTS $ SRULE [IMP_CONJ_THM, scheme_cons_env_simp, nsLookup_def] $ RESTR_EVAL_RULE [``scheme_env_app``] scheme_app_cons_lookup;
val _ = augment_srw_ss $ single $ rewrites $ BODY_CONJUNCTS $ EVAL_RULE $ SIMP_RULE pure_ss [SimpRHS, scheme_cons_env_simp, nsLookup_def] $ scheme_env_cons_lookup;

(*only to help write theorems*)
Definition trivial_eval_def[simp]:
  trivial_eval st env e v <=> evaluate st env [e] = (st, Rval [v])
End

Theorem factor_LIST_REL:
  ! P Q n .
    0 < n
    ==>
      ((! es vs . LIST_REL P es vs /\ LENGTH es = n ==> Q es vs)
      <=>
      (! e v es vs . LIST_REL P es vs /\ LENGTH es = n - 1 ==> P e v ==> Q (e::es) (v::vs)))
Proof
  rpt strip_tac
  >> iff_tac
  >> rpt strip_tac
  >> simp[]
  >> Cases_on ‘es’
  >> gvs[]
QED

Theorem cons_trivial_eval:
  ! env .
    scheme_env env
    ==>
      EVERY (\c. ! es vs . case nsLookup scheme_cons_env (Short c) of
      | SOME (l, ts) => (
        LIST_REL (\e v. ! st:'ffi state . trivial_eval st env e v) es vs /\
        LENGTH es = l
        ==>
        (! st:'ffi state . trivial_eval st env (Con (SOME $ Short c) es) (Conv (SOME (scheme_typestamp c)) vs))
      )) scheme_conses
Proof
  rpt strip_tac
  >> simp_tac std_ss [scheme_cons_env_simp, scheme_conses_def, EVERY_DEF, nsLookup_def]
  >> simp [evaluate_def, do_con_check_def, build_conv_def, nsLookup_def]
  >> rpt strip_tac
  >> Cases_on ‘es’ using SNOC_CASES
  >> gvs[]
  >> simp[REVERSE_SNOC]
  >> simp[Once evaluate_cons]
  >> gvs[Once LIST_REL_SNOC]
  >> Cases_on ‘l’ using SNOC_CASES
  >> gvs[]
  (*I barely know what I'm doing here*)
QED

Theorem cons_trivial_eval[allow_rebind, simp] = SRULE [cj 1 PULL_FORALL] $
  SRULE [IMP_CONJ_THM, FORALL_AND_THM, factor_LIST_REL] $ RESTR_EVAL_RULE [``scheme_env``, ``evaluate``] cons_trivial_eval;

Theorem lit_trivial_eval:
  ! env st:'ffi state l .
    trivial_eval st env (Lit l) (Litv l)
Proof
  simp[evaluate_def]
QED

Theorem lit_trivial_eval[allow_rebind, simp] = SRULE [] lit_trivial_eval;

Theorem var_trivial_eval:
  ! env st:'ffi state x v .
    nsLookup env.v (Short x) = SOME v
    ==>
    trivial_eval st env (Var (Short x)) v
Proof
  simp[evaluate_def]
QED

Theorem var_trivial_eval[allow_rebind, simp] = SRULE [] var_trivial_eval;

Inductive cps_rel:
[~Val:]
  ml_v_vals v mlv ∧
  (! st:'a state . trivial_eval st env ve mlv)  ∧
  nsLookup env.v (Short k) = SOME kv
  ⇒
  cps_rel (st:'a state) (Val v) k env kv $ App Opapp [Var (Short k); ve]
[~Exp:]
  nsLookup env.v (Short «k») = SOME kv ∧
  scheme_env env ∧
  env_rel senv env
  ⇒
  cps_rel st (Exp senv e) var env kv $ cps_transform e «k»
[~Exception:]
  env.c = scheme_cons_env
  ⇒
  cps_rel st (Exception s) var env kv $
    Con (SOME $ Short «Ex») [Lit $ StrLit s]
End

Theorem env_rel_FEMPTY[simp]:
  ∀ env . env_rel FEMPTY env
Proof
  simp[env_rel_cases, FEVERY_FEMPTY]
QED

Theorem env_rel_FUPDATE:
  ! se env env_v x l .
    env_rel se (env with v := env_v)
    ==>
    env_rel (se |+ (x, l))
      (env with v := nsBind («var» ^ x) (Loc T l) env_v)
Proof
  simp[env_rel_cases]
  >> rpt strip_tac
  >> gvs[FEVERY_DEF]
  >> strip_tac
  >> rename1 ‘y = x’
  >> Cases_on ‘y = x’
  >> simp[FAPPLY_FUPDATE_THM]
QED

Theorem env_rel_non_var[simp]:
  ! se env envv var v .
    (! x . var <> «var» ^ x)
    ==>
    env_rel se (env with v := nsBind var v envv) = env_rel se (env with v := envv)
Proof
  simp[env_rel_cases]
QED

Theorem scheme_env_sub:
  ∀ env envv var v .
    ¬ MEM var scheme_runtime_funs
    ⇒
   (scheme_env (env with v := nsBind var v envv) ⇔ scheme_env (env with v := envv))
Proof
  simp[scheme_runtime_funs_def, scheme_env_def]
QED

val scheme_env_tac = irule_at (Pat ‘scheme_env _’) $ iffRL scheme_env_sub >> simp[scheme_runtime_funs_def];

Theorem compile_in_rel:
  ∀ p st env .
    scheme_env env
    ⇒
    ∃ st' env' var mle ks kv .
      cps_rel st (Exp FEMPTY p) var env' kv mle ∧
      cont_rel ks kv ∧
      evaluate st env [compile_scheme_prog p] = evaluate st' env' [mle]
Proof
  simp[Once cps_rel_cases, compile_scheme_prog_def]
  >> rpt strip_tac
  >> simp[Ntimes evaluate_def 2, nsOptBind_def]
  >> irule_at (Pos last) EQ_REFL
  >> scheme_env_tac
  >> qexists ‘[]’
  >> simp[Once cont_rel_cases]
  >> metis_tac[]
QED

(*
open scheme_to_cakeProofTheory;
open scheme_parsingTheory;
*)

Theorem cps_app_ts_res:
  ∀ t ts vs .
    (t, ts) = cps_app_ts vs
    ⇒
    t = «t» ^ toString (LENGTH ts) ∧
    (∀ n:num . n ≥ LENGTH ts ⇒ ¬ MEM («t» ^ toString n) ts) ∧
    LENGTH vs = LENGTH ts
Proof
  Induct_on ‘vs’
  >> fs[cps_app_ts_def, strcat_thm, num_to_str_thm]
  >> rpt (pairarg_tac >> gvs[])
QED

Theorem str_not_num:
  ∀ (n:num) str . ¬ EVERY isDigit str ⇒ toString n ≠ str
Proof
  simp[EVERY_isDigit_num_to_dec_string]
QED

Theorem cps_app_ts_distinct:
  ∀ t ts vs .
    (t, ts) = cps_app_ts vs
    ⇒
    ¬ MEM t ts ∧
    ALL_DISTINCT ts ∧
    t ≠ «t» ∧
    t ≠ «k» ∧
    ¬ MEM «t» ts ∧
    ¬ MEM «k» ts ∧
    ¬ MEM t scheme_runtime_funs ∧
    EVERY (λ t. ¬ MEM t scheme_runtime_funs) ts ∧
    (∀ x . t ≠ «var» ^ x) ∧
    EVERY (λ t. ∀ x . t ≠ «var» ^ x) ts
Proof
  Induct_on ‘vs’
  >> simp[cps_app_ts_def]
  >> rpt (pairarg_tac >> gvs[])
  >> gvs[scheme_runtime_funs_def, strcat_thm, num_to_str_thm]
  >> drule_then mp_tac $ GSYM cps_app_ts_res
  >> simp [strcat_thm, num_to_str_thm]
  >> strip_tac
  >> qpat_x_assum ‘_ = t’ $ assume_tac o GSYM
  >> simp[]
  >> irule_at Any str_not_num
  >> simp[isDigit_def]
QED

Theorem cons_list_val:
  ∀ st env ts vs .
    scheme_env env ∧
    LIST_REL (λ x v . nsLookup env.v (Short x) = SOME v) ts vs
    ⇒
    evaluate (st:'ffi state) env [cons_list (MAP (Var o Short) ts)]
      = (st, Rval [vcons_list vs])
Proof
  rpt strip_tac
  >> pop_assum mp_tac
  >> qid_spec_tac ‘vs’
  >> qid_spec_tac ‘ts’
  >> ho_match_mp_tac LIST_REL_ind
  >> simp[evaluate_def, cons_list_def, vcons_list_def,
    do_con_check_def, build_conv_def]
  >> gvs[scheme_env_def]
QED

Definition eval_eq_def:
  eval_eq st mlenv mle st' mlenv' mle' ck = ∀ start.
    evaluate (st with clock := ck + start) mlenv [mle]
    =
    evaluate (st' with clock := start) mlenv' [mle']
End

Theorem eval_eq_trivial:
  ∀ st mlenv mle .
    eval_eq st mlenv mle st mlenv mle 0
Proof
  simp[eval_eq_def]
QED

Theorem eval_eq_trans:
  ∀ st mlenv mle st' mlenv' mle' st'' mlenv'' mle'' ck ck' .
    eval_eq st mlenv mle st' mlenv' mle' ck ∧
    eval_eq st' mlenv' mle' st'' mlenv'' mle'' ck'
    ⇒
    eval_eq st mlenv mle st'' mlenv'' mle'' (ck + ck')
Proof
  simp[eval_eq_def]
QED

Definition val_eval_def:
  val_eval st env k mlv = evaluate st env [App Opapp [Var (Short k); mlv]]
End

Definition exp_eval_def:
  exp_eval st env e k = evaluate st env [cps_transform e k]
End

Definition ex_eval_def:
  ex_eval st env s = evaluate st env [Con (SOME $ Short «Ex») [Lit $ StrLit s]]
End

Theorem state_ffi_trivial[simp]:
  ! st:'ffi state . st with ffi := st.ffi = st
Proof
  simp[state_component_equality]
QED

Theorem state_refs_trivial[simp]:
  ! st:'ffi state . st with refs := st.refs = st
Proof
  simp[state_component_equality]
QED

Theorem state_clock_trivial[simp]:
  ! st:'ffi state . st with clock := st.clock = st
Proof
  simp[state_component_equality]
QED

Definition letpreinit_mlenv_def:
  letpreinit_mlenv mlenv xs l
  =
  (mlenv with v := nsAppend (Bind (REVERSE $ MAP (\ p. («var» ^ (FST p), Loc T $ l + SND p)) $ ZIP (xs, GENLIST I $ LENGTH xs)) []) mlenv.v)
End

Theorem letpreinit_ml_eval:
  ! xs (st:'ffi state) mlenv e .
    scheme_env mlenv
    ==>
    evaluate st mlenv [letpreinit_ml xs e]
    =
    evaluate
      (st with refs := st.refs ++ (GENLIST (K $ Refv $ Conv (SOME $ scheme_typestamp «None») []) $ LENGTH xs))
      (letpreinit_mlenv mlenv xs $ LENGTH st.refs)
      [e]
Proof
  Induct
  >> simp[letpreinit_mlenv_def, letpreinit_ml_def, GSYM nsEmpty_def]
  >> rpt strip_tac
  >> gvs[letpreinit_mlenv_def]
  >> simp[evaluate_def, do_con_check_def, build_conv_def,
    do_app_def, store_alloc_def, nsOptBind_def]
  >> simp_tac bool_ss [SIMP_RULE bool_ss [Once CONS_APPEND] GENLIST_CONS, APPEND_ASSOC]
  >> simp[]
  >> Cases_on ‘mlenv.v’
  >> simp_tac bool_ss [nsAppend_def, GSYM APPEND_ASSOC]
  >> simp_tac bool_ss [GSYM nsAppend_def]
  >> simp[GSYM nsBind_def]
  >> pop_assum $ simp o single o GSYM
  >> ‘! l . GENLIST SUC l = MAP SUC $ GENLIST I l’ by simp[MAP_GENLIST]
  >> pop_assum $ simp o single
  >> simp[cj 2 ZIP_MAP, MAP_MAP_o, o_DEF]
  >> qpat_abbrev_tac ‘st' = st with refs := _’
  >> qpat_abbrev_tac ‘mlenv' = mlenv with v := _’
  >> last_x_assum $ qspec_then ‘st'’ $
    qspec_then ‘mlenv'’ $ qspec_then ‘e’ $ assume_tac
  >> ‘scheme_env mlenv'’ by
    (unabbrev_all_tac >> rpt scheme_env_tac >> simp [strcat_thm])
  >> unabbrev_all_tac
  >> simp[]
  >> ‘! n . SUC n = n + 1’ by simp[]
  >> simp[]
QED

Theorem letpreinit_ml_eval[allow_rebind] = SRULE [] letpreinit_ml_eval;

Theorem letpreinit_env_rel:
  ! mlenv xs env l .
    env_rel env mlenv
    ==>
    env_rel (letrec_preinit_env env xs l) (letpreinit_mlenv mlenv xs l)
Proof
  simp[letrec_preinit_env_def, letpreinit_mlenv_def, env_rel_cases]
  >> gen_tac
  >> ‘? mlenvv . mlenv.v = mlenvv’ by simp[]
  >> pop_assum $ simp o single
  >> qid_spec_tac ‘mlenvv’
  >> Induct_on ‘xs’
  >> simp[GSYM nsEmpty_def, FUPDATE_LIST]
  >> rpt strip_tac
  >> simp[GENLIST_CONS]
  >> simp[GSYM FUPDATE_LIST]
  >> Cases_on ‘mlenvv’
  >> simp_tac bool_ss [nsAppend_def, GSYM APPEND_ASSOC]
  >> simp[GSYM nsAppend_def, GSYM nsBind_def]
  >> ‘! l . GENLIST SUC l = MAP SUC $ GENLIST I l’ by simp[MAP_GENLIST]
  >> pop_assum $ simp o single
  >> simp[cj 2 ZIP_MAP, MAP_MAP_o, o_DEF]
  >> ‘! x y . x + SUC y = SUC x + y’ by simp[]
  >> pop_assum $ simp_tac bool_ss o single
  >> last_x_assum irule
  >> gvs[FEVERY_DEF, SPECIFICATION]
  >> rename1 ‘_ |+ (x,l)’
  >> qx_gen_tac ‘x'’
  >> Cases_on ‘x' = x’
  >> simp[FAPPLY_FUPDATE_THM]
QED

Theorem allocate_list_ml:
  ! store store' (st:'ffi state) env env_list vs mlvs tail ts ck .
    env.c = scheme_cons_env /\
    env_list.c = scheme_cons_env /\
    closure_in_env env scheme_basis_list env_list /\
    nsLookup env.v (Short ts) = SOME (vcons_list mlvs) /\
    allocate_list store vs = (store', tail) /\
    LIST_REL ml_v_vals vs mlvs /\
    LIST_REL store_entry_rel store st.refs /\
    ¬ MEM ts scheme_runtime_funs
    ==>
    ? ck st' mltail .
      (! start . evaluate (st with clock := ck + start) env [App Opapp [
        Var (Short «allocate_list»);
        Var (Short ts)
      ]]
      = (st' with clock := start, Rval [mltail])) /\
      LIST_REL store_entry_rel store' st'.refs /\
      ml_v_vals tail mltail /\
      st.ffi = st'.ffi
Proof
  Induct_on ‘vs’
  >> rpt strip_tac
  >> qpat_x_assum ‘closure_in_env _ _ _’ $ assume_tac o EVAL_RULE
  >> gvs[allocate_list_def, vcons_list_def, scheme_cons_env_simp]
  >> qrefine ‘ck+1’
  >> simp[evaluate_def, dec_clock_def]
  >> simp[do_opapp_def]
  >> simp[Ntimes find_recfun_def 2, Ntimes build_rec_env_def 2]
  >> simp[Ntimes evaluate_def 2, can_pmatch_all_def, pmatch_def, nsLookup_def,
    same_type_def, same_ctor_def, evaluate_match_def, pat_bindings_def]
  >- (
    simp[evaluate_def, do_con_check_def, build_conv_def, nsLookup_def]
    >> qexists ‘0’
    >> simp[Once ml_v_vals_cases]
    >> first_assum $ irule_at $ Pat ‘LIST_REL _ _ _’
    >> simp[]
  )
  >> gvs[fresh_loc_def]
  >> rpt (pairarg_tac >> gvs[])
  >> simp[Ntimes evaluate_def 3, do_con_check_def, build_conv_def, nsLookup_def]
  >> qpat_abbrev_tac ‘newenv = env_list with v := _’
  >> last_x_assum $ drule_at_then (Pat ‘allocate_list _ _’) assume_tac
  >> rpt (pop_assum $ drule_at_then (Pat ‘LIST_REL _ _ _’) assume_tac)
  >> ‘closure_in_env newenv scheme_basis_list env_list’
    by (EVAL_TAC >> unabbrev_all_tac >> simp[])
  >> first_x_assum $ dxrule_at_then (Pat ‘closure_in_env _ _’) assume_tac
  >> pop_assum $ qspec_then ‘«ts'»’ assume_tac
  >> unabbrev_all_tac
  >> gvs[scheme_runtime_funs_def]
  >> qexists ‘ck’
  >> simp[]
  >> simp[Once evaluate_def, do_app_def, store_alloc_def, SNOC_APPEND]
  >> qpat_abbrev_tac ‘newst = _ with refs := _’
  >> qexists ‘newst’
  >> unabbrev_all_tac
  >> simp[store_entry_rel_cases]
  >> simp[Once ml_v_vals_cases]
  >> irule $ GSYM LIST_REL_LENGTH
  >> first_assum $ irule_at $ Pos hd
QED

fun dup n x = if n = 0 then [] else x::dup (n-1) x;

fun reduce_to_cps ck (thms:thm list) = EVERY (dup ck $ qrefine ‘ck+1’)
    >> simp([GSYM val_eval_def, GSYM ex_eval_def, do_opapp_def, evaluate_def,
            do_con_check_def, build_conv_def, dec_clock_def, nsOptBind_def,
            do_app_def, can_pmatch_all_def, pmatch_def, store_lookup_def,
            same_type_def, same_ctor_def, pat_bindings_def, store_assign_def, store_v_same_type_def]
         @ thms)
    >> simp([exp_eval_def, val_eval_def, ex_eval_def] @ thms);

Theorem letinit_preservation:
  ∀ (st:'ffi state) mlenv mlvs store env e k kv xvs ts .
    EVERY (FDOM env) (MAP FST xvs) ∧
    EVERY (valid_val store) (MAP SND xvs) ∧
    LIST_REL ml_v_vals (MAP SND xvs) mlvs ∧
    LIST_REL (λx mlv. nsLookup mlenv.v (Short x) = SOME mlv) ts mlvs ∧
    cont_rel k kv ∧ nsLookup mlenv.v (Short «k») = SOME kv ∧
    scheme_env mlenv ∧
    env_rel env mlenv ∧
    can_lookup env store ∧
    LIST_REL store_entry_rel store st.refs
    ⇒
    ∃ck st' mlenv' var' kv' mle'.
      (∀start.
         evaluate (st with clock := ck + start) mlenv
           [letinit_ml
              (ZIP (MAP FST xvs,MAP (Var ∘ Short) ts))
              (cps_transform e «k»)] =
         evaluate (st' with clock := start) mlenv' [mle']) ∧
      cont_rel k kv' ∧ cps_rel st' (Exp env e) var' mlenv' kv' mle' ∧
      LIST_REL store_entry_rel (letinit store env xvs) st'.refs ∧
      st.ffi = st'.ffi
Proof
  Induct_on ‘xvs’
  >> rpt strip_tac
  >> gvs[letinit_ml_def, letinit_def] >- (
    simp[GSYM eval_eq_def]
    >> irule_at (Pos hd) eval_eq_trivial
    >> simp[Once cps_rel_cases]
  )
  >> PairCases_on ‘h’
  >> simp[letinit_def]
  >> gvs[]
  >> qpat_assum ‘env_rel env _’ $ drule_then assume_tac
    o SRULE [env_rel_cases, FEVERY_DEF, SPECIFICATION]
  >> qpat_assum ‘can_lookup env _’ $ drule
    o SRULE [can_lookup_cases, FEVERY_DEF, SPECIFICATION]
  >> strip_tac
  >> drule_then assume_tac EVERY2_LENGTH
  >> drule_all_then assume_tac $ cj 2 $ iffLR LIST_REL_EL_EQN
  >> gvs[store_entry_rel_cases]
  >> (reduce_to_cps 0 []
  >> qpat_abbrev_tac ‘newst = st with refs := _’
  >> ‘st.ffi = newst.ffi’ by (unabbrev_all_tac >> simp[])
  >> pop_assum $ simp o single
  >> last_x_assum irule
  >> unabbrev_all_tac
  >> first_assum $ irule_at $ Pos last
  >> simp[]
  >> irule_at (Pos hd) EVERY_MONOTONIC
  >> last_assum $ irule_at $ Pat ‘EVERY _ _’
  >> strip_tac >- (
    rpt strip_tac
    >> irule valid_val_LUPDATE_same
    >> simp[]
  )
  >> gvs[can_lookup_LUPDATE_same]
  >> irule EVERY2_LUPDATE_same
  >> simp[store_entry_rel_cases])
QED

(* Selection computes only the recursive-list spine, never function bodies. *)
fun app_recfun_conv tm =
  let
    val unfold = REWR_CONV find_recfun_def tm
    val cases = FIRST_CONV
      (map REWR_CONV (CONJUNCTS (TypeBase.case_def_of ``:'a list``)))
    val pairs = REWR_CONV (TypeBase.case_def_of ``:'a # 'b``)
    val step = (cases THENC
      (RATOR_CONV BETA_CONV THENC BETA_CONV) THENC
      pairs THENC (RATOR_CONV BETA_CONV THENC BETA_CONV) THENC
      pairs THENC (RATOR_CONV BETA_CONV THENC BETA_CONV) THENC
      RATOR_CONV (RATOR_CONV (RAND_CONV EVAL)) THENC COND_CONV)
      (rhs (concl unfold))
    val result = TRANS unfold step
  in
    if same_const (#1 (strip_comb tm)) (#1 (strip_comb (rhs (concl result)))) then
      TRANS result (app_recfun_conv (rhs (concl result)))
    else result
  end;

(* Reduce the match spine, but never descend into a selected expression. *)
fun app_match_conv tests tm =
  let
    val unfold = FIRST_CONV (map REWR_CONV (CONJUNCTS evaluate_match_def)) tm
    val after = rhs (concl unfold)
  in
    if boolSyntax.is_cond after then
      let
        val guard = (RATOR_CONV (RATOR_CONV (RAND_CONV tests))
                     THENC COND_CONV) after
        val select = (RATOR_CONV (RATOR_CONV (RATOR_CONV
                        (RAND_CONV tests))) THENC
                      FIRST_CONV (map REWR_CONV
                        (CONJUNCTS (TypeBase.case_def_of ``:'a match_result``)))
                      THENC REPEATC BETA_CONV) (rhs (concl guard))
        val result = TRANS unfold (TRANS guard select)
        val rest = rhs (concl result)
      in
        if same_const (#1 (strip_comb tm)) (#1 (strip_comb rest)) then
          TRANS result (app_match_conv tests rest)
        else result
      end
    else unfold
  end;

Theorem sadd_evaluate_nil_exact:
  !env env_sadd (n:int) kv (st:'ffi state).
    env.c = scheme_cons_env /\
    env_sadd.c = scheme_cons_env /\
    closure_in_env env (EL 0 scheme_basis) env_sadd /\
    nsLookup env.v (Short «n») = SOME (Litv (IntLit n)) /\
    nsLookup env.v (Short «ts») = SOME (vcons_list []) /\
    nsLookup env.v (Short «k») = SOME kv
    ==>
    !start.
      evaluate (st with clock := start + 3) env
        [App Opapp [App Opapp [App Opapp
          [Var (Short «sadd»); Var (Short «k»)]; Var (Short «n»)];
          Var (Short «ts»)]] =
      val_eval (st with clock := start) env «k»
        (Con (SOME (Short «SNum»)) [Lit (IntLit n)])
Proof
  rpt strip_tac
  >> fs[closure_in_env_def, scheme_basis_def]
  >> drule_all (Q.INST [‘a’ |-> ‘«k»’, ‘b’ |-> ‘«n»’, ‘c’ |-> ‘«ts»’] evaluate_Recclosure_3)
  >> disch_then (qspecl_then [‘start’, ‘st’] mp_tac)
  >> disch_then SUBST1_TAC
  >> simp[Once (cj 12 evaluate_def), cj 7 evaluate_def,
          vcons_list_def, can_pmatch_all_def, pmatch_def,
          same_type_def, same_ctor_def, evaluate_match_def, pat_bindings_def]
  >> simp[val_eval_def, Once (cj 9 evaluate_def), Once evaluate_cons,
          cj 6 evaluate_def, cj 7 evaluate_def, cj 3 evaluate_def,
          do_con_check_def, build_conv_def]
  >> simp[SimpRHS, Once (cj 9 evaluate_def), Once evaluate_cons,
          cj 6 evaluate_def, cj 7 evaluate_def, cj 3 evaluate_def,
          do_con_check_def, build_conv_def]
  >> simp[]
QED

Theorem sadd_evaluate_nonnum_exact:
  !env env_sadd v mlv mlvs (n:int) kv (st:'ffi state).
    env.c = scheme_cons_env /\
    env_sadd.c = scheme_cons_env /\
    closure_in_env env (EL 0 scheme_basis) env_sadd /\
    ml_v_vals v mlv /\ ~(?i. v = SNum i) /\
    nsLookup env.v (Short «n») = SOME (Litv (IntLit n)) /\
    nsLookup env.v (Short «ts») = SOME (vcons_list (mlv::mlvs)) /\
    nsLookup env.v (Short «k») = SOME kv
    ==>
    !start.
      evaluate (st with clock := start + 3) env
        [App Opapp [App Opapp [App Opapp
          [Var (Short «sadd»); Var (Short «k»)]; Var (Short «n»)];
          Var (Short «ts»)]] =
      ex_eval (st with clock := start) env «Arith-op applied to non-number»
Proof
  rpt strip_tac
  >> ‘!vs. mlv <> Conv (SOME (scheme_typestamp «SNum»)) vs’
       by (spose_not_then assume_tac >> gvs[Once ml_v_vals_cases])
  >> drule_then strip_assume_tac mlv_always_conv
  >> gvs[]
  >> fs[closure_in_env_def, scheme_basis_def]
  >> drule_all (Q.INST [‘a’ |-> ‘«k»’, ‘b’ |-> ‘«n»’, ‘c’ |-> ‘«ts»’] evaluate_Recclosure_3)
  >> disch_then (qspecl_then [‘start’, ‘st’] mp_tac)
  >> disch_then SUBST1_TAC
  >> simp[Once (cj 12 evaluate_def), cj 7 evaluate_def,
          vcons_list_def, can_pmatch_all_def, pmatch_def,
          same_type_def, same_ctor_def, evaluate_match_def, pat_bindings_def]
  >> simp[Once (cj 12 evaluate_def), cj 7 evaluate_def,
          can_pmatch_all_def, pmatch_def, same_type_def, same_ctor_def,
          evaluate_match_def, pat_bindings_def]
  >> simp[ex_eval_def, evaluate_def, do_con_check_def, build_conv_def]
QED

Theorem sadd_evaluate_nil:
  !env env_sadd (n:int) kv (st:'ffi state).
    env.c = scheme_cons_env /\
    env_sadd.c = scheme_cons_env /\
    closure_in_env env (EL 0 scheme_basis) env_sadd /\
    nsLookup env.v (Short «n») = SOME (Litv (IntLit n)) /\
    nsLookup env.v (Short «ts») = SOME (vcons_list []) /\
    nsLookup env.v (Short «k») = SOME kv
    ==>
    ?ck. !start.
      evaluate (st with clock := start + ck) env
        [App Opapp [App Opapp [App Opapp
          [Var (Short «sadd»); Var (Short «k»)]; Var (Short «n»)];
          Var (Short «ts»)]] =
      val_eval (st with clock := start) env «k»
        (Con (SOME (Short «SNum»)) [Lit (IntLit n)])
Proof
  rpt strip_tac >> qexists_tac ‘3’ >> irule sadd_evaluate_nil_exact >> metis_tac[]
QED

Theorem sadd_evaluate_nonnum:
  !env env_sadd v mlv mlvs (n:int) kv (st:'ffi state).
    env.c = scheme_cons_env /\
    env_sadd.c = scheme_cons_env /\
    closure_in_env env (EL 0 scheme_basis) env_sadd /\
    ml_v_vals v mlv /\ ~(?i. v = SNum i) /\
    nsLookup env.v (Short «n») = SOME (Litv (IntLit n)) /\
    nsLookup env.v (Short «ts») = SOME (vcons_list (mlv::mlvs)) /\
    nsLookup env.v (Short «k») = SOME kv
    ==>
    ?ck. !start.
      evaluate (st with clock := start + ck) env
        [App Opapp [App Opapp [App Opapp
          [Var (Short «sadd»); Var (Short «k»)]; Var (Short «n»)];
          Var (Short «ts»)]] =
      ex_eval (st with clock := start) env «Arith-op applied to non-number»
Proof
  rpt strip_tac >> qexists_tac ‘3’ >> irule sadd_evaluate_nonnum_exact >> metis_tac[]
QED

Theorem val_eval_SNum_env:
  !env env' k kv m (st:'ffi state).
    env.c = env'.c /\
    nsLookup env.v (Short k) = SOME kv /\
    nsLookup env'.v (Short k) = SOME kv ==>
    val_eval st env k (Con (SOME (Short «SNum»)) [Lit (IntLit m)]) =
    val_eval st env' k (Con (SOME (Short «SNum»)) [Lit (IntLit m)])
Proof
  rpt strip_tac
  >> simp[val_eval_def, Once (cj 9 evaluate_def), Once evaluate_cons,
          cj 6 evaluate_def, cj 7 evaluate_def, cj 3 evaluate_def,
          do_con_check_def, build_conv_def]
  >> simp[SimpRHS, Once (cj 9 evaluate_def), Once evaluate_cons,
          cj 6 evaluate_def, cj 7 evaluate_def, cj 3 evaluate_def,
          do_con_check_def, build_conv_def]
  >> simp[]
QED

Theorem ex_eval_env:
  !env env' s (st:'ffi state).
    env.c = env'.c ==> ex_eval st env s = ex_eval st env' s
Proof
  rpt strip_tac
  >> simp[ex_eval_def, evaluate_def, do_con_check_def, build_conv_def]
QED

Theorem sadd_evaluate_step:
  !env env_sadd (n:int) i kv mlvs.
    env.c = scheme_cons_env /\ env_sadd.c = scheme_cons_env /\
    closure_in_env env (EL 0 scheme_basis) env_sadd /\
    nsLookup env.v (Short «n») = SOME (Litv (IntLit n)) /\
    nsLookup env.v (Short «ts») = SOME
      (vcons_list (Conv (SOME (scheme_typestamp «SNum»)) [Litv (IntLit i)]::mlvs)) /\
    nsLookup env.v (Short «k») = SOME kv ==>
    ?rho.
      rho.c = scheme_cons_env /\
      closure_in_env rho (EL 0 scheme_basis) env_sadd /\
      nsLookup rho.v (Short «n») = SOME (Litv (IntLit (i+n))) /\
      nsLookup rho.v (Short «ts») = SOME (vcons_list mlvs) /\
      nsLookup rho.v (Short «k») = SOME kv /\
      !s (st:'ffi state).
        evaluate (st with clock := s+6) env
          [App Opapp [App Opapp [App Opapp
            [Var (Short «sadd»); Var (Short «k»)]; Var (Short «n»)];
            Var (Short «ts»)]] =
        evaluate (st with clock := s+3) rho
          [App Opapp [App Opapp [App Opapp
            [Var (Short «sadd»); Var (Short «k»)]; Var (Short «n»)];
            Var (Short «ts»)]]
Proof
  rpt strip_tac
  >> fs[closure_in_env_def, scheme_basis_def]
  >> qmatch_asmsub_abbrev_tac ‘SOME (Recclosure env_sadd funs «sadd»)’
  >> qabbrev_tac ‘rho = env_sadd with v :=
       nsBind «ts» (vcons_list mlvs)
         (nsBind «n» (Litv (IntLit (i+n)))
           (nsBind «k» kv (build_rec_env funs env_sadd env_sadd.v)))’
  >> qexists_tac ‘rho’
  >> conj_tac >- simp[Abbr ‘rho’]
  >> conj_tac
  >- simp[Abbr ‘rho’, closure_in_env_def, scheme_basis_def,
          Abbr ‘funs’, build_rec_env_def]
  >> conj_tac >- simp[Abbr ‘rho’]
  >> conj_tac >- simp[Abbr ‘rho’]
  >> conj_tac >- simp[Abbr ‘rho’]
  >> rpt gen_tac
  >> qpat_x_assum ‘Abbrev (funs = _)’ (SUBST_ALL_TAC o
       REWRITE_RULE [markerTheory.Abbrev_def])
  >> drule_all (Q.INST [‘a’ |-> ‘«k»’, ‘b’ |-> ‘«n»’, ‘c’ |-> ‘«ts»’] evaluate_Recclosure_3)
  >> disch_then (qspecl_then [‘s+3’, ‘st’] mp_tac)
  >> simp[ADD_ASSOC]
  >> disch_then SUBST1_TAC
  >> simp[Once (cj 12 evaluate_def), cj 7 evaluate_def,
          vcons_list_def, can_pmatch_all_def, pmatch_def,
          same_type_def, same_ctor_def, evaluate_match_def, pat_bindings_def]
  >> simp[Once (cj 12 evaluate_def), cj 7 evaluate_def,
          can_pmatch_all_def, pmatch_def, same_type_def, same_ctor_def,
          evaluate_match_def, pat_bindings_def]
  >> qmatch_goalsub_abbrev_tac ‘evaluate _ call_env [App Opapp _]’
  >> qmatch_asmsub_abbrev_tac
       ‘Recclosure env_sadd [(«sadd»,«k»,Fun «n» (Fun «ts» body))] «sadd»’
  >> ‘nsLookup call_env.v (Short «sadd») =
        SOME (Recclosure env_sadd [(«sadd»,«k»,Fun «n» (Fun «ts» body))] «sadd») /\
      nsLookup call_env.v (Short «k») = SOME kv /\
      nsLookup call_env.v (Short «n») = SOME (Litv (IntLit n)) /\
      nsLookup call_env.v (Short «tn») = SOME (Litv (IntLit i)) /\
      nsLookup call_env.v (Short «ts'») = SOME (vcons_list mlvs)’
       by simp[Abbr ‘call_env’, build_rec_env_def]
  >> ‘!q:'ffi state. evaluate q call_env
        [App (Arith Add IntT) [Var (Short «n»); Var (Short «tn»)]] =
        (q,Rval [Litv (IntLit (i+n))])’
    by (gen_tac
        >> simp[Once (cj 9 evaluate_def), do_app_def, do_arith_def,
                check_type_def]
        >> simp[Once evaluate_cons, cj 7 evaluate_def, cj 3 evaluate_def]
        >> simp[check_type_def, list_result_def, INT_ADD_COMM])
  >> ‘!q:'ffi state. evaluate q call_env [Var (Short «k»)] = (q,Rval [kv])’
       by simp[cj 7 evaluate_def]
  >> ‘!q:'ffi state. evaluate q call_env [Var (Short «ts'»)] =
        (q,Rval [vcons_list mlvs])’ by simp[cj 7 evaluate_def]
  >> drule_all (Q.INST
       [‘ea’ |-> ‘Var (Short «k»)’,
        ‘eb’ |-> ‘App (Arith Add IntT) [Var (Short «n»); Var (Short «tn»)]’,
        ‘ec’ |-> ‘Var (Short «ts'»)’] evaluate_Recclosure_3_args)
  >> disch_then (qspecl_then [‘s’, ‘st’] mp_tac)
  >> disch_then SUBST1_TAC
  >> ‘nsLookup rho.v (Short «sadd») =
        SOME (Recclosure env_sadd [(«sadd»,«k»,Fun «n» (Fun «ts» body))] «sadd») /\
      nsLookup rho.v (Short «k») = SOME kv /\
      nsLookup rho.v (Short «n») = SOME (Litv (IntLit (i+n))) /\
      nsLookup rho.v (Short «ts») = SOME (vcons_list mlvs)’
       by simp[Abbr ‘rho’, build_rec_env_def]
  >> qpat_x_assum ‘nsLookup env.v (Short «sadd») = _’ kall_tac
  >> qpat_x_assum ‘nsLookup call_env.v (Short «sadd») = _’ kall_tac
  >> drule_all (Q.INST [‘a’ |-> ‘«k»’, ‘b’ |-> ‘«n»’, ‘c’ |-> ‘«ts»’] evaluate_Recclosure_3)
  >> disch_then (qspecl_then [‘s’, ‘st’] mp_tac)
  >> simp[]
QED

Theorem sadd_evaluate_offset[local]:
  !vs mlvs env env_sadd (n:int) kv (st:'ffi state).
    env.c = scheme_cons_env /\ env_sadd.c = scheme_cons_env /\
    closure_in_env env (EL 0 scheme_basis) env_sadd /\
    LIST_REL ml_v_vals vs mlvs /\
    nsLookup env.v (Short «n») = SOME (Litv (IntLit n)) /\
    nsLookup env.v (Short «ts») = SOME (vcons_list mlvs) /\
    nsLookup env.v (Short «k») = SOME kv ==>
    ?d. !start.
      evaluate (st with clock := start+(d+3)) env
        [App Opapp [App Opapp [App Opapp
          [Var (Short «sadd»); Var (Short «k»)]; Var (Short «n»)];
          Var (Short «ts»)]] =
      case sadd vs n of
        Val (SNum m) => val_eval (st with clock := start) env «k»
          (Con (SOME (Short «SNum»)) [Lit (IntLit m)])
      | Exception s => ex_eval (st with clock := start) env s
      | _ => ex_eval (st with clock := start) env «Arith-op applied to non-number»
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- (gvs[] >> qexists_tac ‘0’ >> simp[sadd_def]
      >> irule sadd_evaluate_nil_exact >> simp[] >> metis_tac[])
  >> Cases_on ‘mlvs’ >> gvs[]
  >> rename1 ‘ml_v_vals h mlv’
  >> Cases_on ‘?i. h = SNum i’
  >- (gvs[Once ml_v_vals_cases]
      >> drule_all (SRULE [] sadd_evaluate_step) >> strip_tac
      >> first_x_assum (drule_all_then (qspec_then ‘st’ strip_assume_tac))
      >> qexists_tac ‘d+3’ >> gen_tac
      >> qpat_x_assum ‘!s st. _’ (qspecl_then [‘start+d’, ‘st’] mp_tac)
      >> ‘d+3+(start+3) = start+d+6’ by decide_tac
      >> ‘start+d+3 = d+(start+3)’ by decide_tac
      >> pure_asm_rewrite_tac []
      >> disch_then SUBST1_TAC
      >> pure_rewrite_tac [Once sadd_def]
      >> qspecl_then [‘vs’, ‘i+n’] strip_assume_tac sadd_num_or_exception
      >> simp[]
      >- (irule val_eval_SNum_env >> metis_tac[])
      >> irule ex_eval_env >> simp[])
  >> qexists_tac ‘0’ >> fs[NOT_EXISTS_THM]
  >> simp[sadd_not_num_exception]
  >> irule sadd_evaluate_nonnum_exact >> simp[] >> metis_tac[]
QED

Theorem sadd_evaluate:
  !vs mlvs env env_sadd (n:int) kv (st:'ffi state).
    env.c = scheme_cons_env /\ env_sadd.c = scheme_cons_env /\
    closure_in_env env (EL 0 scheme_basis) env_sadd /\
    LIST_REL ml_v_vals vs mlvs /\
    nsLookup env.v (Short «n») = SOME (Litv (IntLit n)) /\
    nsLookup env.v (Short «ts») = SOME (vcons_list mlvs) /\
    nsLookup env.v (Short «k») = SOME kv ==>
    ?ck. !start.
      evaluate (st with clock := start+ck) env
        [App Opapp [App Opapp [App Opapp
          [Var (Short «sadd»); Var (Short «k»)]; Var (Short «n»)];
          Var (Short «ts»)]] =
      case sadd vs n of
        Val (SNum m) => val_eval (st with clock := start) env «k»
          (Con (SOME (Short «SNum»)) [Lit (IntLit m)])
      | Exception s => ex_eval (st with clock := start) env s
      | _ => ex_eval (st with clock := start) env «Arith-op applied to non-number»
Proof
  rpt strip_tac >> drule_all sadd_evaluate_offset
  >> disch_then (qspec_then ‘st’ strip_assume_tac)
  >> qexists_tac ‘d+3’ >> asm_rewrite_tac[]
QED

Theorem sadd_evaluate_body:
  !env_sadd body vs mlvs (n:int) kv (st:'ffi state).
    env_sadd.c = scheme_cons_env /\ LIST_REL ml_v_vals vs mlvs /\
    EL 0 scheme_basis = Dletrec NoLocs [(«sadd»,«k»,Fun «n» (Fun «ts» body))] ==>
    ?ck. !start.
      evaluate (st with clock := start+ck) (env_sadd with v := nsBind «ts» (vcons_list mlvs)
      (nsBind «n» (Litv (IntLit n))
        (nsBind «k» kv (build_rec_env [(«sadd»,«k»,Fun «n» (Fun «ts» body))] env_sadd env_sadd.v)))) [body] =
      case sadd vs n of
        Val (SNum m) => val_eval (st with clock := start) (env_sadd with v := nsBind «ts» (vcons_list mlvs)
      (nsBind «n» (Litv (IntLit n))
        (nsBind «k» kv (build_rec_env [(«sadd»,«k»,Fun «n» (Fun «ts» body))] env_sadd env_sadd.v)))) «k»
          (Con (SOME (Short «SNum»)) [Lit (IntLit m)])
      | Exception s => ex_eval (st with clock := start) (env_sadd with v := nsBind «ts» (vcons_list mlvs)
      (nsBind «n» (Litv (IntLit n))
        (nsBind «k» kv (build_rec_env [(«sadd»,«k»,Fun «n» (Fun «ts» body))] env_sadd env_sadd.v)))) s
      | _ => ex_eval (st with clock := start) (env_sadd with v := nsBind «ts» (vcons_list mlvs)
      (nsBind «n» (Litv (IntLit n))
        (nsBind «k» kv (build_rec_env [(«sadd»,«k»,Fun «n» (Fun «ts» body))] env_sadd env_sadd.v)))) «Arith-op applied to non-number»
Proof
  rpt gen_tac >> strip_tac >> simp_tac bool_ss [LET_THM]
  >> qmatch_goalsub_abbrev_tac ‘evaluate _ rho [body]’
  >> ‘rho.c = scheme_cons_env /\
      closure_in_env rho (EL 0 scheme_basis) env_sadd /\
      nsLookup rho.v (Short «n») = SOME (Litv (IntLit n)) /\
      nsLookup rho.v (Short «ts») = SOME (vcons_list mlvs) /\
      nsLookup rho.v (Short «k») = SOME kv’
    by (simp[Abbr ‘rho’, closure_in_env_def]
        >> simp[build_rec_env_def])
  >> drule_all sadd_evaluate_offset
  >> disch_then (qspec_then ‘st’ strip_assume_tac)
  >> qexists_tac ‘d’ >> gen_tac
  >> ‘nsLookup rho.v (Short «sadd») = SOME
        (Recclosure env_sadd [(«sadd»,«k»,Fun «n» (Fun «ts» body))] «sadd»)’
       by simp[Abbr ‘rho’, build_rec_env_def]
  >> drule_all (Q.INST [‘a’ |-> ‘«k»’, ‘b’ |-> ‘«n»’, ‘c’ |-> ‘«ts»’] evaluate_Recclosure_3)
  >> disch_then (qspecl_then [‘start+d’, ‘st’] mp_tac)
  >> ‘start+d+3 = start+(d+3)’ by decide_tac
  >> pure_asm_rewrite_tac[]
  >> simp[Abbr ‘rho’]
QED

Theorem sminus_evaluate_body:
  !env_sminus env_sadd body vs mlvs kv (st:'ffi state).
    env_sminus.c = scheme_cons_env /\ env_sadd.c = scheme_cons_env /\
    closure_in_env env_sminus (EL 0 scheme_basis) env_sadd /\
    LIST_REL ml_v_vals vs mlvs /\
    EL 2 scheme_basis = Dlet NoLocs (Pvar «sminus») (Fun «k» (Fun «ts» body)) ==>
    ?ck. !start.
      evaluate (st with clock := start+ck) (env_sminus with v := nsBind «ts» (vcons_list mlvs)
      (nsBind «k» kv env_sminus.v)) [body] =
      case sminus vs of
        Val (SNum m) => val_eval (st with clock := start) (env_sminus with v := nsBind «ts» (vcons_list mlvs)
      (nsBind «k» kv env_sminus.v)) «k»
          (Con (SOME (Short «SNum»)) [Lit (IntLit m)])
      | Exception s => ex_eval (st with clock := start) (env_sminus with v := nsBind «ts» (vcons_list mlvs)
      (nsBind «k» kv env_sminus.v)) s
      | _ => ex_eval (st with clock := start) (env_sminus with v := nsBind «ts» (vcons_list mlvs)
      (nsBind «k» kv env_sminus.v)) «Arith-op applied to non-number»
Proof
  rpt gen_tac >> strip_tac
  >> fs[scheme_basis_def]
  >> simp_tac bool_ss [LET_THM]
  >> Cases_on ‘vs’ >> gvs[]
  >- (qexists_tac ‘0’
      >> simp[sminus_def, vcons_list_def, ex_eval_def,
           Ntimes evaluate_def 2, evaluate_match_def, can_pmatch_all_def,
           pmatch_def, nsLookup_def, same_type_def, same_ctor_def, pat_bindings_def])
  >> rename1 ‘ml_v_vals v mlv’
  >> rename1 ‘LIST_REL ml_v_vals vs mlvs’
  >> Cases_on ‘?i. v = SNum i’
  >- (gvs[Once ml_v_vals_cases]
      >> Cases_on ‘vs’ >> gvs[]
      >- (qexists_tac ‘0’
          >> simp[sminus_def, vcons_list_def, val_eval_def,
               Ntimes evaluate_def 3, evaluate_match_def, can_pmatch_all_def,
               pmatch_def, nsLookup_def, same_type_def, same_ctor_def,
               pat_bindings_def, do_arith_def, check_type_def]
          >> simp[evaluate_def, evaluate_match_def, can_pmatch_all_def,
               pmatch_def, nsLookup_def, same_type_def, same_ctor_def,
               pat_bindings_def, do_arith_def, check_type_def, build_conv_def,
               do_con_check_def, do_app_def])
      >> qmatch_goalsub_abbrev_tac ‘evaluate _ rho [_]’
      >> qmatch_asmsub_abbrev_tac ‘closure_in_env _ sadd_decl _’
      >> simp[cj 12 evaluate_def, cj 7 evaluate_def, vcons_list_def, evaluate_match_def,
           can_pmatch_all_def, pmatch_def, nsLookup_def, same_type_def,
           same_ctor_def, pat_bindings_def, Abbr ‘rho’]
      >> fs[closure_in_env_def, Abbr ‘sadd_decl’]
      >> qmatch_asmsub_abbrev_tac ‘Recclosure env_sadd [(«sadd»,«k»,Fun «n» (Fun «ts» sum_body))] «sadd»’
      >> qmatch_goalsub_abbrev_tac ‘evaluate _ call_env [_]’
      >> ‘nsLookup call_env.v (Short «ts'») = SOME (vcons_list (y::ys))’
          by simp[Abbr ‘call_env’, vcons_list_def]
      >> qmatch_goalsub_abbrev_tac ‘Fun «t» minus_cont’
      >> qabbrev_tac ‘minus_k = Closure call_env «t» minus_cont’
      >> ‘nsLookup call_env.v (Short «sadd») = SOME
           (Recclosure env_sadd [(«sadd»,«k»,Fun «n» (Fun «ts» sum_body))] «sadd»)’
          by simp[Abbr ‘call_env’]
      >> ‘!q:'ffi state. evaluate q call_env [Fun «t» minus_cont] =
            (q,Rval [minus_k])’ by simp[cj 8 evaluate_def, Abbr ‘minus_k’]
      >> ‘!q:'ffi state. evaluate q call_env [Lit (IntLit 0)] =
            (q,Rval [Litv (IntLit 0)])’ by simp[cj 3 evaluate_def]
      >> ‘!q:'ffi state. evaluate q call_env [Var (Short «ts'»)] =
            (q,Rval [vcons_list (y::ys)])’ by simp[cj 7 evaluate_def]
      >> ‘EL 0 scheme_basis = Dletrec NoLocs
           [(«sadd»,«k»,Fun «n» (Fun «ts» sum_body))]’
          by simp[scheme_basis_def, Abbr ‘sum_body’]
      >> qspecl_then [‘env_sadd’, ‘sum_body’, ‘h::t’, ‘y::ys’] mp_tac sadd_evaluate_body
      >> simp[]
      >> disch_then (qspecl_then [‘0’, ‘minus_k’, ‘st’] strip_assume_tac)
      >> drule_all (Q.INST
           [‘ea’ |-> ‘Fun «t» minus_cont’, ‘eb’ |-> ‘Lit (IntLit 0)’,
            ‘ec’ |-> ‘Var (Short «ts'»)’] evaluate_Recclosure_3_args)
      >> disch_then (mk_asm "entry")
      >> qspecl_then [‘h::t’, ‘0’] strip_assume_tac sadd_num_or_exception
      >- (qexists_tac ‘ck+4’ >> gen_tac
      >> asm "entry" (qspecl_then [‘start+ck+1’, ‘st’] mp_tac)
      >> ‘ck+4+start = start+ck+1+3’ by decide_tac
      >> pure_asm_rewrite_tac[]
      >> disch_then SUBST1_TAC
      >> qmatch_asmsub_abbrev_tac ‘evaluate _ sum_env [sum_body]’
      >> ‘start+ck+1 = ck+(start+1)’ by decide_tac
      >> pure_asm_rewrite_tac[]
      >> first_x_assum (qspec_then ‘start+1’ mp_tac)
      >> simp[sminus_def]
      >> disch_then SUBST1_TAC
      >> qpat_x_assum ‘Abbrev (sum_body = _)’ kall_tac
      >> qpat_x_assum ‘EL 0 scheme_basis = _’ kall_tac
      >> qpat_x_assum ‘nsLookup env_sminus.v _ = _’ kall_tac
      >> qpat_x_assum ‘nsLookup call_env.v (Short «sadd») = _’ kall_tac
      >> qpat_x_assum ‘nsLookup call_env.v (Short «ts'») = _’ kall_tac
      >> qpat_x_assum ‘!q. evaluate q _ [Fun _ _] = _’ kall_tac
      >> qpat_x_assum ‘!q. evaluate q _ [Lit _] = _’ kall_tac
      >> qpat_x_assum ‘!q. evaluate q _ [Var _] = _’ kall_tac
      >> simp[SimpLHS, val_eval_def, Once (cj 9 evaluate_def),
           Once evaluate_cons, cj 6 evaluate_def, cj 7 evaluate_def,
           cj 3 evaluate_def, Abbr ‘sum_env’, do_con_check_def, build_conv_def]
      >> simp[Abbr ‘minus_k’, do_opapp_def, dec_clock_def]
      >> simp[Abbr ‘minus_cont’, cj 12 evaluate_def, cj 7 evaluate_def,
           evaluate_match_def, can_pmatch_all_def, pmatch_def,
           same_type_def, same_ctor_def, pat_bindings_def, Abbr ‘call_env’]
      >> simp[val_eval_def, Once (cj 9 evaluate_def), Once evaluate_cons,
           cj 6 evaluate_def, cj 7 evaluate_def, cj 3 evaluate_def,
           do_con_check_def, build_conv_def]
      >> simp[Once (cj 9 evaluate_def), Once evaluate_cons,
           cj 7 evaluate_def, cj 3 evaluate_def, do_app_def,
           do_arith_def, check_type_def, list_result_def]
      >> simp[Once evaluate_cons, cj 7 evaluate_def, cj 3 evaluate_def,
           do_app_def, do_arith_def, check_type_def, list_result_def]
      >> simp[Once (cj 9 evaluate_def), Once evaluate_cons,
           cj 6 evaluate_def, cj 7 evaluate_def, cj 3 evaluate_def,
           do_con_check_def, build_conv_def]
      >> simp[SimpRHS, Once evaluate_cons, cj 6 evaluate_def, cj 7 evaluate_def,
           cj 3 evaluate_def, do_con_check_def, build_conv_def]
      >> Cases_on ‘do_opapp [kv; Conv (SOME (TypeStamp «SNum» 4)) [Litv (IntLit (i-m))]]’
      >> simp[]
      >> PairCases_on ‘x’ >> simp[]
      >> Cases_on ‘start = 0’ >> simp[]
      >> Cases_on ‘evaluate (dec_clock (st with clock := start)) x0 [x1]’
      >> Cases_on ‘r’ >> simp[])
      >> qexists_tac ‘ck+3’ >> gen_tac
      >> asm "entry" (qspecl_then [‘start+ck’, ‘st’] mp_tac)
      >> ‘ck+3+start = start+ck+3’ by decide_tac
      >> pure_asm_rewrite_tac[] >> disch_then SUBST1_TAC
      >> qpat_x_assum ‘!start. _’ (qspec_then ‘start’ mp_tac)
      >> simp[sminus_def, ADD_COMM]
      >> disch_then SUBST1_TAC
      >> simp[ex_eval_def, evaluate_def,
           do_con_check_def, build_conv_def])
  >> ‘!xs. mlv <> Conv (SOME (scheme_typestamp «SNum»)) xs’
      by (spose_not_then assume_tac >> gvs[Once ml_v_vals_cases])
  >> drule_then strip_assume_tac mlv_always_conv
  >> fs[NOT_EXISTS_THM]
  >> drule sminus_not_num_exception >> disch_then (qspec_then ‘vs’ assume_tac)
  >> ‘cons <> «SNum»’ by (strip_tac >> gvs[scheme_typestamp_def])
  >> qpat_x_assum ‘closure_in_env _ _ _’ kall_tac
  >> qexists_tac ‘0’
  >> simp[sminus_not_num_exception, vcons_list_def, ex_eval_def,
       Ntimes evaluate_def 3, evaluate_match_def, can_pmatch_all_def,
       pmatch_def, nsLookup_def, same_type_def, same_ctor_def, pat_bindings_def]
  >> simp[cj 12 evaluate_def, cj 7 evaluate_def, evaluate_match_def,
       can_pmatch_all_def, pmatch_def, same_type_def, same_ctor_def,
       pat_bindings_def]
  >> simp[evaluate_def, do_con_check_def, build_conv_def]
QED

(* Common terminal cases for the finite eqv? argument classification. *)
val seqv_arity_error =
  simp[seqv_def] >>
  reduce_to_cps 0 [can_pmatch_all_def, pmatch_def, nsLookup_def] >>
  simp[GSYM eval_eq_def] >> irule_at (Pos hd) eval_eq_trivial >>
  simp[Once cps_rel_cases] >> first_assum (irule_at (Pos hd));

val seqv_false_result =
  simp[GSYM eval_eq_def] >> irule_at (Pos hd) eval_eq_trivial >>
  simp[seqv_not_num_false, seqv_not_bool_false, seqv_not_num_or_bool_false] >>
  simp[Once cps_rel_cases, Once ml_v_vals_cases, bool_val_rel_cases] >>
  simp[evaluate_def, do_con_check_def, build_conv_def, nsLookup_def];

Theorem application_preservation:
  ∀ store store' env env' fn vs e' ks ks' (st : 'ffi state) t mlfn ts mlvs mlenv k kv mle .
    application store ks fn vs = (store',ks',e') ∧
    valid_val store fn ∧
    EVERY (valid_val store) vs ∧
    valid_cont store ks ∧
    cont_rel ks kv ∧
    LIST_REL store_entry_rel store st.refs ∧
    nsLookup mlenv.v (Short k) = SOME kv ∧
    ml_v_vals fn mlfn ∧
    nsLookup mlenv.v (Short t) = SOME mlfn ∧
    LIST_REL ml_v_vals vs mlvs ∧
    LIST_REL (λx mlv. nsLookup mlenv.v (Short x) = SOME mlv) ts mlvs ∧
    scheme_env mlenv ∧
    env_rel env mlenv
    ⇒
    ∃ ck st' mlenv' k' kv' mle' .
      (∀ start . evaluate (st with clock := start + ck) mlenv
        [App Opapp
          [App Opapp
            [App Opapp [Var (Short «app»); Var (Short k)];
            Var (Short t)];
          cons_list (MAP (Var o Short) ts)]]
      =
      evaluate (st' with clock := start) mlenv' [mle']) ∧
      cont_rel ks' kv' ∧
      cps_rel st' e' k' mlenv' kv' mle'∧
      LIST_REL store_entry_rel store' st'.refs ∧
      st.ffi = st'.ffi
Proof
  rpt strip_tac
  >> drule_all_then assume_tac cons_list_val
  >> gvs[Once ml_v_vals_cases, prim_val_rel_cases]
  >> drule $ cj 2 $ iffLR scheme_env_def
  >> strip_tac
  >> qmatch_asmsub_abbrev_tac ‘Recclosure env_app app_funs «app»’
  >> qpat_assum ‘Abbrev (app_funs = _)’
    (assume_tac o CONV_RULE (RHS_CONV app_recfun_conv) o
      AP_TERM ``find_recfun «app» : (mlstring # mlstring # exp) list -> (mlstring # exp) option`` o
      REWRITE_RULE [markerTheory.Abbrev_def])
  >> qpat_assum ‘Abbrev (app_funs = _)’
    (assume_tac o CONV_RULE (RHS_CONV (listLib.MAP_CONV (REWR_CONV pairTheory.FST))) o
      AP_TERM ``MAP FST : (mlstring # mlstring # exp) list -> mlstring list`` o
      REWRITE_RULE [markerTheory.Abbrev_def])
  >> ‘(\(f,x,e). f) = (FST : (mlstring # mlstring # exp) -> mlstring)’
    by simp[FUN_EQ_THM, FORALL_PROD]
  >> ‘! env base. build_rec_env app_funs env base =
        nsBind «callcc» (Recclosure env app_funs «callcc»)
          (nsBind «app» (Recclosure env app_funs «app») base)’
    by simp[semanticPrimitivesPropsTheory.build_rec_env_nsBindList_names, nsBindList_def]
  >> qmatch_asmsub_abbrev_tac ‘SOME («k», Fun «fn» dispatch)’
  >> qabbrev_tac ‘app_env = env_app with v :=
       nsBind «k» kv (build_rec_env app_funs env_app env_app.v)’
  >> ‘!app_st : 'ffi state. app_st.clock <> 0 ==>
       evaluate app_st mlenv [App Opapp [Var (Short «app»); Var (Short k)]] =
       (dec_clock app_st, Rval [Closure app_env «fn» dispatch])’
    by (qx_gen_tac ‘app_st’ >> strip_tac
        >> irule EQ_TRANS >> qexists ‘evaluate (dec_clock app_st) app_env [Fun «fn» dispatch]’
        >> conj_tac
        >- (irule evaluate_Opapp_body
            >> conj_tac >- simp[]
            >> qexists ‘[kv; Recclosure env_app app_funs «app»]’
            >> conj_tac
            >- simp[do_opapp_def, Abbr ‘app_env’]
            >> simp[Once evaluate_cons, cj 7 evaluate_def])
        >> simp[Once evaluate_def])
  >> qmatch_asmsub_abbrev_tac ‘nsLookup mlenv.v (Short t) = SOME fn_val’
  >> qabbrev_tac ‘fn_env = app_env with v := nsBind «fn» fn_val app_env.v’
  >> ‘!app_st : 'ffi state. 1 < app_st.clock ==>
       evaluate app_st mlenv
         [App Opapp [App Opapp [Var (Short «app»); Var (Short k)]; Var (Short t)]] =
       evaluate (dec_clock (dec_clock app_st)) fn_env [dispatch]’
    by (qx_gen_tac ‘app_st’ >> strip_tac
        >> irule evaluate_Opapp_body
        >> conj_tac >- simp[dec_clock_def]
        >> qexists ‘[fn_val; Closure app_env «fn» dispatch]’
        >> conj_tac >- simp[do_opapp_def, Abbr ‘fn_env’]
        >> simp[Once evaluate_cons, cj 7 evaluate_def])
  >> qmatch_asmsub_abbrev_tac ‘Abbrev (dispatch = Mat _ branches)’
  >> ‘!app_st : 'ffi state. evaluate app_st fn_env [dispatch] =
        evaluate_match app_st fn_env fn_val branches bind_exn_v’
    by simp[Abbr ‘dispatch’, cj 12 evaluate_def, cj 7 evaluate_def, Abbr ‘fn_env’,
            Abbr ‘branches’, Abbr ‘fn_val’, Abbr ‘app_env’,
            can_pmatch_all_def, pmatch_def, same_type_def, same_ctor_def]
  >> ‘fn_env.c = env_app.c’ by simp[Abbr ‘fn_env’, Abbr ‘app_env’]
  >> qpat_x_assum ‘!app_st. evaluate app_st fn_env [dispatch] = _’ mp_tac
  >> qpat_assum ‘Abbrev (branches = _)’ (fn th =>
       CONV_TAC (LAND_CONV (BINDER_CONV (RHS_CONV
         (RATOR_CONV (RAND_CONV
           (REWR_CONV (REWRITE_RULE [markerTheory.Abbrev_def] th))))))))
  >> qpat_assum ‘Abbrev (fn_val = _)’ (fn th =>
       CONV_TAC (LAND_CONV (BINDER_CONV (RHS_CONV
         (RATOR_CONV (RATOR_CONV (RAND_CONV
           (REWR_CONV (REWRITE_RULE [markerTheory.Abbrev_def] th)))))))))
  >> ASSUM_LIST (fn ths => CONV_TAC (LAND_CONV (BINDER_CONV (RHS_CONV
       (app_match_conv (SIMP_CONV (srw_ss())
         (ths @ [pmatch_def, same_type_def, same_ctor_def, pat_bindings_def])))))))
  >> strip_tac
  >> qrefine ‘ck+3’
  >> simp[Once (cj 9 evaluate_def), Once evaluate_cons,
          cj 8 evaluate_def, do_opapp_def, dec_clock_def]
  >> simp[Abbr ‘fn_env’, Abbr ‘app_env’]
  >> qpat_x_assum ‘!app_st. app_st.clock <> 0 ==> _’ kall_tac
  >> qpat_x_assum ‘!app_st. 1 < app_st.clock ==> _’ kall_tac
  >> qpat_x_assum ‘!app_st. evaluate app_st _ [dispatch] = _’ kall_tac
  >~ [‘Prim SAdd’] >- (
    drule $ cj 2 $ iffLR scheme_env_app_def
    >> strip_tac
    >> gvs[application_def]
    >> qrefine ‘ck+2’
    >> simp[evaluate_def]
    >> simp[do_opapp_def, dec_clock_def]
    >> simp[Ntimes find_recfun_def 2, Ntimes build_rec_env_def 2]
    >> simp[Ntimes evaluate_def 2]
    >> qmatch_goalsub_abbrev_tac ‘evaluate _ rho [body]’
    >> qspec_then ‘env_cl’ mp_tac sadd_evaluate_body
    >> disch_then (qspec_then ‘body’ mp_tac)
    >> simp[Abbr ‘body’, scheme_basis_def]
    >> disch_then drule
    >> disch_then (qspecl_then [‘0’, ‘kv’, ‘st’] mp_tac)
    >> simp[LET_THM, build_rec_env_def]
    >> strip_tac
    >> qexists_tac ‘ck’
    >> simp[ADD_COMM]
    >> qspecl_then [‘vs’, ‘0’] strip_assume_tac sadd_num_or_exception
    >> simp[]
    >- (qexistsl_tac [‘st’, ‘rho’, ‘«k»’, ‘kv’,
          ‘App Opapp [Var (Short «k»); Con (SOME (Short «SNum»)) [Lit (IntLit m)]]’]
        >> simp[val_eval_def, Once cps_rel_cases, Once ml_v_vals_cases]
        >> simp[Abbr ‘rho’, evaluate_def, do_con_check_def, build_conv_def, nsLookup_def])
    >> qexistsl_tac [‘st’, ‘rho’, ‘«k»’, ‘kv’,
         ‘Con (SOME (Short «Ex»)) [Lit (StrLit s)]’]
    >> simp[ex_eval_def, Once cps_rel_cases]
    >> simp[Abbr ‘rho’]
  )
  >~ [‘Prim SMul’] >- (
    drule $ cj 3 $ iffLR scheme_env_app_def
    >> strip_tac
    >> gvs[application_def]
    >> qrefine ‘ck+2’
    >> simp[evaluate_def]
    >> simp[do_opapp_def, dec_clock_def]
    >> simp[Ntimes find_recfun_def 2, Ntimes build_rec_env_def 2]
    >> simp[Ntimes evaluate_def 2]
    >> ‘? n . 1:int = n’ by simp[]
    >> pop_assum $ simp_tac std_ss o single
    >> rpt $ pop_assum mp_tac
    >> qid_spec_tac ‘n’
    >> qid_spec_tac ‘vs’
    >> qid_spec_tac ‘ts’
    >> Induct_on ‘mlvs’
    >> rpt strip_tac >- (
      fs[cons_list_def, vcons_list_def, smul_def]
      >> rpt strip_tac
      >> reduce_to_cps 0 [can_pmatch_all_def, pmatch_def, nsLookup_def,
        same_type_def, same_ctor_def, evaluate_match_def,
        pat_bindings_def]
      >> simp[GSYM eval_eq_def]
      >> irule_at (Pos hd) eval_eq_trivial
      >> simp[Once cps_rel_cases, Once ml_v_vals_cases]
      >> simp[evaluate_def, do_con_check_def, build_conv_def, nsLookup_def]
    )
    >> Cases_on ‘vs’
    >> fs[]
    >> Cases_on ‘ts’
    >> fs[cons_list_def, vcons_list_def]
    >> simp[Ntimes evaluate_def 2]
    >> simp[can_pmatch_all_def, pmatch_def, nsLookup_def,
      same_type_def, same_ctor_def, evaluate_match_def,
      pat_bindings_def]
    >> rename1 ‘smul (v::vs) _’
    >> Cases_on ‘? i . v = SNum i’ >>> HEADGOAL $ gvs[Once ml_v_vals_cases]
    >>> LASTGOAL (
      gvs[]
      >> rename1 ‘ml_v_vals v mlv’
      >> ‘! vs . mlv <> Conv (SOME $ scheme_typestamp «SNum») vs’
        by (spose_not_then assume_tac >> gvs[Once ml_v_vals_cases])
      >> drule_then assume_tac mlv_always_conv
      >> gvs[]
    )
    >> simp[Ntimes evaluate_def 2]
    >> simp[can_pmatch_all_def, pmatch_def, nsLookup_def,
      same_type_def, same_ctor_def, evaluate_match_def,
      pat_bindings_def]
    >- (
      qrefine ‘ck+3’
      >> simp[evaluate_def]
      >> simp[do_opapp_def, do_app_def, dec_clock_def, do_arith_def, check_type_def]
      >> simp[Ntimes find_recfun_def 2, Ntimes build_rec_env_def 2]
      >> simp[Ntimes evaluate_def 2]
      >> simp[smul_def]
      >> simp[Once INT_MUL_COMM]
      >> last_x_assum irule
      >> simp[]
      >> last_assum $ irule_at $ Pos last
      >> irule cons_list_val
      >> simp[]
    )
    >> simp[smul_not_num_exception]
    >> simp[GSYM eval_eq_def]
    >> irule_at (Pos hd) eval_eq_trivial
    >> simp[Once cps_rel_cases]
    >> first_assum $ irule_at $ Pos hd
  )
  >~ [‘Prim SMinus’] >- (
    drule $ cj 12 $ iffLR scheme_env_app_def
    >> strip_tac
    >> gvs[application_def]
    >> qrefine ‘ck+1’
    >> simp[evaluate_def]
    >> simp[do_opapp_def, dec_clock_def]
    >> simp[Once evaluate_def]
    >> qmatch_goalsub_abbrev_tac ‘evaluate _ rho [body]’
    >> ‘closure_in_env env_sminus (EL 0 scheme_basis) env_sadd’
         by simp[closure_in_env_def, scheme_basis_def]
    >> ‘EL 2 scheme_basis = Dlet NoLocs (Pvar «sminus») (Fun «k» (Fun «ts» body))’
         by simp[scheme_basis_def, Abbr ‘body’]
    >> drule_all sminus_evaluate_body
    >> disch_then (qspecl_then [‘kv’, ‘st’] mp_tac)
    >> simp[LET_THM]
    >> strip_tac
    >> qexists_tac ‘ck’
    >> simp[Abbr ‘rho’, ADD_COMM]
    >> qmatch_goalsub_abbrev_tac ‘val_eval _ rho’
    >> qspec_then ‘vs’ strip_assume_tac sminus_num_or_exception
    >> simp[]
    >- (qexistsl_tac [‘st’, ‘rho’, ‘«k»’, ‘kv’,
          ‘App Opapp [Var (Short «k»); Con (SOME (Short «SNum»)) [Lit (IntLit m)]]’]
        >> simp[val_eval_def, Once cps_rel_cases, Once ml_v_vals_cases]
        >> simp[Abbr ‘rho’, evaluate_def, do_con_check_def, build_conv_def, nsLookup_def])
    >> qexistsl_tac [‘st’, ‘rho’, ‘«k»’, ‘kv’,
         ‘Con (SOME (Short «Ex»)) [Lit (StrLit s)]’]
    >> simp[ex_eval_def, Once cps_rel_cases]
    >> simp[Abbr ‘rho’]
  )
  >~ [‘Prim SEqv’] >- (
    drule $ cj 4 $ iffLR scheme_env_app_def
    >> strip_tac
    >> gvs[application_def]
    >> qrefine ‘ck+1’
    >> simp[evaluate_def]
    >> simp[do_opapp_def, dec_clock_def]
    >> simp[Once evaluate_def]
    >> Cases_on ‘vs’
    >> gvs[LIST_REL_CONS1, vcons_list_def]
    >- seqv_arity_error
    >> rename1 ‘seqv (v::vs)’
    >> Cases_on ‘vs’
    >> gvs[LIST_REL_CONS1, vcons_list_def]
    >- seqv_arity_error
    >> rename1 ‘seqv (v::v'::vs)’
    >> Cases_on ‘vs’
    >> gvs[LIST_REL_CONS1, vcons_list_def]
    >- (
          reduce_to_cps 0 [can_pmatch_all_def, pmatch_def, nsLookup_def,
            same_type_def, same_ctor_def, evaluate_match_def,
            pat_bindings_def, do_arith_def, check_type_def]
          >> Cases_on ‘? n . v = SNum n’ >- (
            gvs[Once ml_v_vals_cases]
            >> Cases_on ‘? m . v' = SNum m’ >- (
              gvs[Once ml_v_vals_cases]
              >> simp[seqv_def]
              >> reduce_to_cps 0 [can_pmatch_all_def, pmatch_def, nsLookup_def,
                do_eq_def, Boolv_def, bool_type_num_def, ctor_same_type_def, lit_same_type_def]
              >> simp[GSYM eval_eq_def]
              >> irule_at (Pos hd) eval_eq_trivial
              >> simp[Once cps_rel_cases, Once ml_v_vals_cases, bool_val_rel_cases]
              >> simp[evaluate_def, do_app_def, do_eq_def, lit_same_type_def, Boolv_def, bool_type_num_def]
              >> IF_CASES_TAC
              >> simp[do_con_check_def, build_conv_def, nsLookup_def]
            )
            >> rename1 ‘ml_v_vals v' mlv'’
            >> ‘! vs . mlv' <> Conv (SOME $ scheme_typestamp «SNum») vs’
              by metis_tac[ml_v_vals_not_num]
            >> drule_then assume_tac mlv_always_conv
            >> gvs[]
            >> reduce_to_cps 0 [can_pmatch_all_def, pmatch_def, nsLookup_def]
            >> seqv_false_result
          )
          >> Cases_on ‘? b . v = SBool b’ >- (
            gvs[Once ml_v_vals_cases]
            >> Cases_on ‘? b' . v' = SBool b'’ >- (
              gvs[bool_val_rel_cases]
              >> gvs[Once ml_v_vals_cases, bool_val_rel_cases]
              >> simp[seqv_def]
              >> reduce_to_cps 0 [can_pmatch_all_def, pmatch_def, nsLookup_def,
                do_eq_def, Boolv_def, bool_type_num_def, ctor_same_type_def, lit_same_type_def]
              >> simp[GSYM eval_eq_def]
              >> irule_at (Pos hd) eval_eq_trivial
              >> simp[Once cps_rel_cases, Once ml_v_vals_cases, bool_val_rel_cases]
              >> simp[evaluate_def, do_app_def, do_eq_def, lit_same_type_def, Boolv_def, bool_type_num_def]
              >> simp[do_con_check_def, build_conv_def, nsLookup_def, ctor_same_type_def, same_type_def]
            )
            >> gvs[]
            >> rename1 ‘ml_v_vals v' mlv'’
            >> ‘! vs . mlv' <> Conv (SOME $ scheme_typestamp «SBool») vs’
              by metis_tac[ml_v_vals_not_bool]
            >> drule_then assume_tac mlv_always_conv
            >> gvs[]
            >> reduce_to_cps 0 [can_pmatch_all_def, pmatch_def, nsLookup_def]
            >> seqv_false_result
          )
          >> rename1 ‘ml_v_vals v mlv’
          >> ‘! vs . mlv <> Conv (SOME $ scheme_typestamp «SNum») vs’
            by metis_tac[ml_v_vals_not_num]
          >> ‘! vs . mlv <> Conv (SOME $ scheme_typestamp «SBool») vs’
            by metis_tac[ml_v_vals_not_bool]
          >> rev_drule_then assume_tac mlv_always_conv
          >> gvs[]
          >> reduce_to_cps 0 [can_pmatch_all_def, pmatch_def, nsLookup_def,
            do_eq_def, Boolv_def, bool_type_num_def, ctor_same_type_def]
          >> seqv_false_result
    )
    >> seqv_arity_error
  )
  >~ [‘Proc se xs xp e’] >- (
    pop_assum kall_tac
    >> pop_assum kall_tac
    >> rename1 ‘Closure proc_env _ _’
    >> qrefine ‘ck+1’
    >> simp[evaluate_def]
    >> simp[do_opapp_def, dec_clock_def]
    >> simp[Once evaluate_def]
    >> gvs[application_def]
    >> rpt (pairarg_tac >> gvs[])
    >> last_x_assum kall_tac
    >> last_x_assum kall_tac
    >> last_x_assum kall_tac
    >> qpat_x_assum ‘! _._’ kall_tac
    >> qpat_x_assum ‘scheme_env mlenv’ kall_tac
    >> qpat_x_assum ‘env_rel _ mlenv’ kall_tac
    >> qpat_x_assum ‘scheme_env_app _’ kall_tac
    >> rpt $ qpat_x_assum ‘nsLookup mlenv.v _ = _’ kall_tac
    >> qpat_x_assum ‘LIST_REL _ ts _’ kall_tac
    >> qpat_abbrev_tac ‘proc_env' = proc_env with v:= _’
    >> ‘scheme_env proc_env'’ by (unabbrev_all_tac >> rpt scheme_env_tac)
    >> ‘env_rel se proc_env'’ by
      (simp[Abbr ‘proc_env'’]
       >> DEP_REWRITE_TAC [env_rel_non_var]
       >> simp [strcat_thm])
    >> ‘nsLookup proc_env'.v (Short «ts») = SOME (vcons_list mlvs)’ by simp[Abbr ‘proc_env'’]
    >> ‘nsLookup proc_env'.v (Short «k») = SOME kv’ by simp[Abbr ‘proc_env'’]
    >> qpat_x_assum ‘Abbrev _’ kall_tac
    >> qpat_x_assum ‘scheme_env proc_env’ kall_tac
    >> qpat_x_assum ‘env_rel _ proc_env’ kall_tac
    >> qpat_x_assum ‘!s. evaluate s mlenv _ = _’ kall_tac
    >> qpat_x_assum ‘Abbrev (fn_val = _)’ kall_tac
    >> rpt $ pop_assum mp_tac
    >> qid_spec_tac ‘se’
    >> qid_spec_tac ‘proc_env'’
    >> qid_spec_tac ‘store’
    >> qid_spec_tac ‘st’
    >> qid_spec_tac ‘vs’
    >> qid_spec_tac ‘mlvs’
    >> Induct_on ‘xs’
    >> rpt strip_tac
    >> gvs[]
    >- (
      Cases_on ‘xp’
      >> gvs[proc_ml_def] >- (
        Cases_on ‘vs’
        >> gvs[parameterize_def]
        >> reduce_to_cps 0 [can_pmatch_all_def, vcons_list_def, pmatch_def]
        >> simp[GSYM eval_eq_def]
        >> irule_at (Pos hd) eval_eq_trivial
        >> first_assum $ irule_at $ Pat ‘cont_rel _ _’
        >> simp[Once cps_rel_cases]
        >> gvs[scheme_env_def]
      )
      >> gvs[parameterize_def, fresh_loc_def]
      >> rpt (pairarg_tac >> gvs[])
      >> simp[Ntimes evaluate_def 3, nsOptBind_def, dec_clock_def,
        do_con_check_def, build_conv_def, do_opapp_def]
      >> drule_at_then (Pat ‘allocate_list _ _ = _’) assume_tac allocate_list_ml
      >> rpt $ pop_assum $ drule_at_then (Pat ‘LIST_REL _ _ _’) assume_tac
      >> drule_then assume_tac $ cj 1 $ iffLR scheme_env_def
      >> drule $ cj 3 $ iffLR scheme_env_def
      >> strip_tac
      >> ‘closure_in_env proc_env' scheme_basis_list env_list’ by (EVAL_TAC >> simp[])
      >> first_x_assum $ drule_at_then (Pat ‘closure_in_env _ _ _’) assume_tac
      >> pop_assum $ qspec_then ‘«ts»’ assume_tac
      >> gvs[scheme_cons_env_simp, scheme_runtime_funs_def]
      >> qrefine ‘ck + ck'’
      >> simp[do_app_def, store_alloc_def]
      >> simp[GSYM eval_eq_def]
      >> irule_at (Pos hd) eval_eq_trivial
      >> simp[SNOC_APPEND]
      >> first_assum $ irule_at $ Pos hd
      >> simp[Once cps_rel_cases]
      >> rpt scheme_env_tac
      >> simp[store_entry_rel_cases]
      >> drule_then assume_tac LIST_REL_LENGTH
      >> simp[SRULE [] env_rel_FUPDATE]
      >> simp [strcat_thm])
    >> simp[proc_ml_def]
    >> Cases_on ‘vs’
    >> gvs[parameterize_def] >- (
      first_assum $ irule_at (Pat ‘cont_rel _ _’)
      >> reduce_to_cps 0 [can_pmatch_all_def, vcons_list_def, pmatch_def]
      >> simp[GSYM eval_eq_def]
      >> irule_at (Pos hd) eval_eq_trivial
      >> simp[Once cps_rel_cases]
      >> gvs[scheme_env_def]
    )
    >> reduce_to_cps 0 [can_pmatch_all_def, vcons_list_def, pmatch_def, store_alloc_def]
    >> qpat_abbrev_tac ‘new_st = st with refs := new_refs’
    >> ‘st.ffi = new_st.ffi’ by (unabbrev_all_tac >> simp[])
    >> pop_assum $ simp o single
    >> qpat_x_assum ‘!mlvs vs st store proc_env se. _’ irule
    >> unabbrev_all_tac
    >> simp[]
    >> rpt scheme_env_tac
    >> gvs[fresh_loc_def]
    >> first_assum $ irule_at $ Pat ‘parameterize _ _ _ _ _ _ = _’
    >> simp[SNOC_APPEND]
    >> simp[Once store_entry_rel_cases]
    >> rev_drule_then assume_tac LIST_REL_LENGTH
    >> simp []
    >> DEP_REWRITE_TAC [env_rel_FUPDATE, env_rel_non_var]
    >> simp[strcat_thm]
    >> irule_at Any EQ_REFL
    >> simp[]
  )
  >~ [‘Prim CallCC’] >- (
    qmatch_asmsub_abbrev_tac ‘(«callcc», «k», callcc_fun)’
    >> ‘find_recfun «callcc» app_funs = SOME («k», callcc_fun)’
      by simp[Abbr ‘app_funs’, find_recfun_def]
    >> gvs[application_def]
    >> qrefine ‘ck+1’
    >> simp[evaluate_def]
    >> simp[do_opapp_def, dec_clock_def]
    >> simp[Abbr ‘callcc_fun’]
    >> simp[Once evaluate_def]
    >> Cases_on ‘mlvs’
    >> Cases_on ‘vs’
    >> gvs[vcons_list_def] >>> LASTGOAL (
      rename1 ‘vcons_list mlvs’
      >> rename1 ‘LIST_REL ml_v_vals vs mlvs’
      >> simp[Ntimes evaluate_def 2, can_pmatch_all_def, pmatch_def, nsLookup_def,
        same_type_def, same_ctor_def, evaluate_match_def,
        pat_bindings_def, do_arith_def, check_type_def]
      >> Cases_on ‘mlvs’
      >> Cases_on ‘vs’
      >> gvs[vcons_list_def] >- (
        reduce_to_cps 0 [can_pmatch_all_def, vcons_list_def, pmatch_def, nsLookup_def]
        >> simp[GSYM eval_eq_def]
        >> irule_at (Pos hd) eval_eq_trivial
        >> simp[Once cps_rel_cases, Once ml_v_vals_cases]
        >> simp[Once cont_rel_cases]
        >> simp[cps_transform_def, cps_app_ts_def, cons_list_def]
        >> drule_then assume_tac $ cj 1 $ iffLR scheme_env_app_def
        >> simp[evaluate_def, do_con_check_def, build_conv_def, nsLookup_def]
        >> gvs[scheme_env_def, scheme_env_app_def]
      )
    )
    >> reduce_to_cps 0 [can_pmatch_all_def, vcons_list_def, pmatch_def, nsLookup_def]
    >> simp[GSYM eval_eq_def]
    >> irule_at (Pos hd) eval_eq_trivial
    >> simp[Once cps_rel_cases]
    >> gvs[]
    >> first_assum $ irule_at $ Pos hd
    >> gvs[scheme_env_app_def]
  )
  >~ [‘Throw ks’] >- (
    drule $ cj 10 $ iffLR scheme_env_app_def
    >> strip_tac
    >> gvs[application_def]
    >> qrefine ‘ck+1’
    >> simp[evaluate_def]
    >> simp[do_opapp_def, dec_clock_def]
    >> simp[Abbr ‘app_funs’, Ntimes find_recfun_def 2, Ntimes build_rec_env_def 2]
    >> simp[Once evaluate_def]
    >> Cases_on ‘mlvs’
    >> Cases_on ‘vs’
    >> gvs[vcons_list_def] >>> LASTGOAL (
      rename1 ‘vcons_list mlvs’
      >> rename1 ‘LIST_REL ml_v_vals vs mlvs’
      >> simp[Ntimes evaluate_def 2, can_pmatch_all_def, pmatch_def, nsLookup_def,
        same_type_def, same_ctor_def, evaluate_match_def,
        pat_bindings_def, do_arith_def, check_type_def]
      >> Cases_on ‘mlvs’
      >> Cases_on ‘vs’
      >> gvs[vcons_list_def]
    )
    >> reduce_to_cps 0 [can_pmatch_all_def, vcons_list_def, pmatch_def, nsLookup_def]
    >> simp[GSYM eval_eq_def]
    >> irule_at (Pos hd) eval_eq_trivial
    >> simp[Once cps_rel_cases]
    >> first_assum $ irule_at $ Pos hd
    >> irule_at Any EQ_REFL
    >> first_assum $ irule_at $ Pos hd
    >> simp[evaluate_def]
  )
  >~ [‘Prim Cons’] >- (
    drule $ cj 5 $ iffLR scheme_env_app_def
    >> strip_tac
    >> gvs[application_def]
    >> qrefine ‘ck+1’
    >> simp[evaluate_def]
    >> simp[do_opapp_def, dec_clock_def]
    >> simp[Once evaluate_def]
    >> Cases_on ‘mlvs’
    >> Cases_on ‘vs’
    >> gvs[vcons_list_def] >>> LASTGOAL (
      rename1 ‘vcons_list mlvs’
      >> rename1 ‘LIST_REL ml_v_vals vs mlvs’
      >> simp[Ntimes evaluate_def 2, can_pmatch_all_def, pmatch_def, nsLookup_def,
        same_type_def, same_ctor_def, evaluate_match_def,
        pat_bindings_def, do_arith_def, check_type_def]
      >> Cases_on ‘mlvs’
      >> Cases_on ‘vs’
      >> gvs[vcons_list_def] >>> LASTGOAL (
        rename1 ‘vcons_list mlvs’
        >> rename1 ‘LIST_REL ml_v_vals vs mlvs’
        >> simp[Ntimes evaluate_def 2, can_pmatch_all_def, pmatch_def, nsLookup_def,
          same_type_def, same_ctor_def, evaluate_match_def,
          pat_bindings_def, do_arith_def, check_type_def]
        >> Cases_on ‘mlvs’
        >> Cases_on ‘vs’
        >> gvs[vcons_list_def] >- (
          reduce_to_cps 0 [can_pmatch_all_def, vcons_list_def, pmatch_def, store_alloc_def, nsLookup_def]
          >> gvs[fresh_loc_def]
          >> simp[GSYM eval_eq_def]
          >> irule_at (Pos hd) eval_eq_trivial
          >> simp[Once cps_rel_cases, SNOC, SNOC_APPEND]
          >> simp[Once ml_v_vals_cases]
          >> simp[Once store_entry_rel_cases]
          >> simp[evaluate_def]
          >> irule $ GSYM LIST_REL_LENGTH
          >> first_assum $ irule_at $ Pos hd
        )
      )
    )
    >> reduce_to_cps 0 [can_pmatch_all_def, vcons_list_def, pmatch_def, nsLookup_def]
    >> gvs[application_def]
    >> simp[GSYM eval_eq_def]
    >> irule_at (Pos hd) eval_eq_trivial
    >> simp[Once cps_rel_cases]
    >> first_assum $ irule_at $ Pos hd
  )
  >~ [‘Prim Car’] >- (
    drule $ cj 6 $ iffLR scheme_env_app_def
    >> strip_tac
    >> gvs[application_def]
    >> qrefine ‘ck+1’
    >> simp[evaluate_def]
    >> simp[do_opapp_def, dec_clock_def]
    >> simp[Once evaluate_def]
    >> Cases_on ‘mlvs’
    >> Cases_on ‘vs’
    >> gvs[vcons_list_def] >>> LASTGOAL (
      rename1 ‘vcons_list mlvs’
      >> rename1 ‘LIST_REL ml_v_vals vs mlvs’
      >> simp[Ntimes evaluate_def 2, can_pmatch_all_def, pmatch_def, nsLookup_def,
        same_type_def, same_ctor_def, evaluate_match_def,
        pat_bindings_def, do_arith_def, check_type_def]
      >> Cases_on ‘mlvs’
      >> Cases_on ‘vs’
      >> gvs[vcons_list_def] >>> HEADGOAL (
        rename1 ‘ml_v_vals v mlv’
        >> Cases_on ‘? l . v = PairP l’
        >>> HEADGOAL (
          gvs[Once ml_v_vals_cases]
          >> rfs[Once valid_val_cases]
          >> drule $ iffLR LIST_REL_EL_EQN
          >> strip_tac
          >> pop_assum $ drule_then assume_tac
          >> gvs[Once store_entry_rel_cases]
        )
        >>> LASTGOAL (
          ‘! vs . mlv <> Conv (SOME $ scheme_typestamp «PairP») vs’
            by (spose_not_then assume_tac >> gvs[Once ml_v_vals_cases])
          >> drule_then assume_tac mlv_always_conv
          >> gvs[car_not_pairp_exception]
        )
      )
    )
    >> reduce_to_cps 0 [can_pmatch_all_def, vcons_list_def, pmatch_def, nsLookup_def]
    >> simp[GSYM eval_eq_def]
    >> irule_at (Pos hd) eval_eq_trivial
    >> simp[Once cps_rel_cases]
    >> first_assum $ irule_at $ Pos hd
    >> irule_at Any EQ_REFL
    >> first_assum $ irule_at $ Pos hd
    >> simp[evaluate_def]
  )
  >~ [‘Prim Cdr’] >- (
    drule $ cj 7 $ iffLR scheme_env_app_def
    >> strip_tac
    >> gvs[application_def]
    >> qrefine ‘ck+1’
    >> simp[evaluate_def]
    >> simp[do_opapp_def, dec_clock_def]
    >> simp[Once evaluate_def]
    >> Cases_on ‘mlvs’
    >> Cases_on ‘vs’
    >> gvs[vcons_list_def] >>> LASTGOAL (
      rename1 ‘vcons_list mlvs’
      >> rename1 ‘LIST_REL ml_v_vals vs mlvs’
      >> simp[Ntimes evaluate_def 2, can_pmatch_all_def, pmatch_def, nsLookup_def,
        same_type_def, same_ctor_def, evaluate_match_def,
        pat_bindings_def, do_arith_def, check_type_def]
      >> Cases_on ‘mlvs’
      >> Cases_on ‘vs’
      >> gvs[vcons_list_def] >>> HEADGOAL (
        rename1 ‘ml_v_vals v mlv’
        >> Cases_on ‘? l . v = PairP l’
        >>> HEADGOAL (
          gvs[Once ml_v_vals_cases]
          >> rfs[Once valid_val_cases]
          >> drule $ iffLR LIST_REL_EL_EQN
          >> strip_tac
          >> pop_assum $ drule_then assume_tac
          >> gvs[Once store_entry_rel_cases]
        )
        >>> LASTGOAL (
          ‘! vs . mlv <> Conv (SOME $ scheme_typestamp «PairP») vs’
            by (spose_not_then assume_tac >> gvs[Once ml_v_vals_cases])
          >> drule_then assume_tac mlv_always_conv
          >> gvs[cdr_not_pairp_exception]
        )
      )
    )
    >> reduce_to_cps 0 [can_pmatch_all_def, vcons_list_def, pmatch_def, nsLookup_def]
    >> simp[GSYM eval_eq_def]
    >> irule_at (Pos hd) eval_eq_trivial
    >> simp[Once cps_rel_cases]
    >> first_assum $ irule_at $ Pos hd
    >> irule_at Any EQ_REFL
    >> first_assum $ irule_at $ Pos hd
    >> simp[evaluate_def]
  )
  >~ [‘Prim IsNull’] >- (
    drule $ cj 8 $ iffLR scheme_env_app_def
    >> strip_tac
    >> gvs[application_def]
    >> qrefine ‘ck+1’
    >> simp[evaluate_def]
    >> simp[do_opapp_def, dec_clock_def]
    >> simp[Once evaluate_def]
    >> Cases_on ‘mlvs’
    >> Cases_on ‘vs’
    >> gvs[vcons_list_def] >>> LASTGOAL (
      rename1 ‘vcons_list mlvs’
      >> rename1 ‘LIST_REL ml_v_vals vs mlvs’
      >> simp[Ntimes evaluate_def 2, can_pmatch_all_def, pmatch_def, nsLookup_def,
        same_type_def, same_ctor_def, evaluate_match_def,
        pat_bindings_def, do_arith_def, check_type_def]
      >> Cases_on ‘mlvs’
      >> Cases_on ‘vs’
      >> gvs[vcons_list_def] >>> HEADGOAL (
        rename1 ‘ml_v_vals v mlv’
        >> Cases_on ‘v = Null’ >>> HEADGOAL $ gvs[Once ml_v_vals_cases]
        >>> LASTGOAL (
          ‘! vs . mlv <> Conv (SOME $ scheme_typestamp «Null») vs’
            by (spose_not_then assume_tac >> gvs[Once ml_v_vals_cases])
          >> drule_then assume_tac mlv_always_conv
          >> gvs[isnull_not_null_false]
        )
      )
    )
    >> reduce_to_cps 0 [can_pmatch_all_def, vcons_list_def, pmatch_def, nsLookup_def]
    >> simp[GSYM eval_eq_def]
    >> irule_at (Pos hd) eval_eq_trivial
    >> simp[Once cps_rel_cases]
    >> simp[Once ml_v_vals_cases, bool_val_rel_cases]
    >> TRY $ first_assum $ irule_at $ Pos hd
    >> simp[evaluate_def, do_con_check_def, build_conv_def, nsLookup_def]
  )
  >~ [‘Prim IsPair’] >- (
    drule $ cj 9 $ iffLR scheme_env_app_def
    >> strip_tac
    >> gvs[application_def]
    >> qrefine ‘ck+1’
    >> simp[evaluate_def]
    >> simp[do_opapp_def, dec_clock_def]
    >> simp[Once evaluate_def]
    >> Cases_on ‘mlvs’
    >> Cases_on ‘vs’
    >> gvs[vcons_list_def] >>> LASTGOAL (
      rename1 ‘vcons_list mlvs’
      >> rename1 ‘LIST_REL ml_v_vals vs mlvs’
      >> simp[Ntimes evaluate_def 2, can_pmatch_all_def, pmatch_def, nsLookup_def,
        same_type_def, same_ctor_def, evaluate_match_def,
        pat_bindings_def, do_arith_def, check_type_def]
      >> Cases_on ‘mlvs’
      >> Cases_on ‘vs’
      >> gvs[vcons_list_def] >>> HEADGOAL (
        rename1 ‘ml_v_vals v mlv’
        >> Cases_on ‘? l . v = PairP l’ >>> HEADGOAL $ gvs[Once ml_v_vals_cases]
        >>> LASTGOAL (
          ‘! vs . mlv <> Conv (SOME $ scheme_typestamp «PairP») vs’
            by (spose_not_then assume_tac >> gvs[Once ml_v_vals_cases])
          >> drule_then assume_tac mlv_always_conv
          >> gvs[ispair_not_pairp_false]
        )
      )
    )
    >> reduce_to_cps 0 [can_pmatch_all_def, vcons_list_def, pmatch_def, nsLookup_def]
    >> simp[GSYM eval_eq_def]
    >> irule_at (Pos hd) eval_eq_trivial
    >> simp[Once cps_rel_cases]
    >> simp[Once ml_v_vals_cases, bool_val_rel_cases]
    >> TRY $ first_assum $ irule_at $ Pos hd
    >> simp[evaluate_def, do_con_check_def, build_conv_def, nsLookup_def]
  )
  >> reduce_to_cps 0 []
  >> gvs[application_def]
  >> simp[GSYM eval_eq_def]
  >> irule_at (Pos hd) eval_eq_trivial
  >> simp[Once cps_rel_cases]
  >> first_assum $ irule_at $ Pos hd
  >> gvs[scheme_env_app_def]
QED

Definition lex_scheme_exp_order_def:
  lex_scheme_exp_order = inv_image ($< LEX $< LEX $<) (\ e.
    case e of
    | Exp _ e' => (1,
      scheme_ast$exp_size e',
      case e' of Letrecstar _ _ => 1n | _ => 0)
    | _ => (0n, 0n, 0n)
  )
End

Theorem WF_lex_scheme_exp_order:
  WF lex_scheme_exp_order
Proof
  simp[lex_scheme_exp_order_def]
  >> irule WF_inv_image
  >> rpt (irule WF_LEX >> simp[])
QED

Definition lex_sim_order_def:
  lex_sim_order = ($< :num -> num -> bool) LEX lex_scheme_exp_order
End

Theorem lex_sim_order_simp =
  lex_sim_order_def |> SRULE [lex_scheme_exp_order_def, inv_image_def, LEX_DEF];

Theorem WF_lex_sim_order:
  WF lex_sim_order
Proof
  simp[lex_sim_order_def]
  >> irule WF_LEX
  >> simp[WF_lex_scheme_exp_order]
QED

Theorem lex_sim_order_ind =
  WF_lex_sim_order |> SRULE [WF_IND];

Theorem step_preservation:
  ∀ store store' e e' ks ks' (st : 'ffi state) mlenv k kv mle .
    step (store, ks, e) = (store', ks', e') ∧
    valid_state store ks e ∧
    cont_rel ks kv ∧
    cps_rel st e k mlenv kv mle ∧
    LIST_REL store_entry_rel store st.refs
    ⇒
    ∃ ck st' mlenv' k' kv' mle' .
      (∀ start . evaluate (st with clock := start + ck) mlenv [mle]
        =
        evaluate (st' with clock := start) mlenv' [mle'] ∧
        (¬terminating_state (store, ks, e) ==> lex_sim_order (start, e') (start + ck, e))
      ) ∧
      cont_rel ks' kv' ∧
      cps_rel st' e' k' mlenv' kv' mle' ∧
      LIST_REL store_entry_rel store' st'.refs ∧
      st.ffi = st'.ffi
Proof
  Cases_on ‘e’
  >> simp[terminating_state_def]
  >~ [‘Exception s’] >- (
    simp[step_def, Once cps_rel_cases]
    >> rpt strip_tac
    >> simp[GSYM eval_eq_def]
    >> irule_at (Pos hd) eval_eq_trivial
    >> simp[Once cps_rel_cases, Once cont_rel_cases]
    >> irule_at (Pos hd) basis_scheme_env
  )
  >~ [‘Exp env e’] >- (
    Cases_on ‘e’
    >> simp[step_def, Once cps_rel_cases]
    >~ [‘Letrec bs e’] >- (
      Cases_on ‘bs’
      >> rpt strip_tac
      >> gvs[cps_transform_def] >- (
        reduce_to_cps 0 [letpreinit_ml_def, letinit_ml_def]
        >> simp[lex_sim_order_simp]
        >> simp[GSYM eval_eq_def]
        >> irule_at (Pos hd) eval_eq_trivial
        >> first_assum $ irule_at $ Pos hd
        >> simp[Once cps_rel_cases]
      )
      >> PairCases_on ‘h’
      >> gvs[]
      >> simp[cps_transform_def]
      >> rpt (pairarg_tac >> gvs[])
      >> simp[letpreinit_ml_eval]
      >> gvs[letrec_preinit_APPEND]
      >> reduce_to_cps 0 []
      >> simp[lex_sim_order_simp]
      >> simp[GSYM eval_eq_def]
      >> irule_at (Pos hd) eval_eq_trivial
      >> simp[Once cps_rel_cases]
      >> simp[Once cont_rel_cases]
      >> first_assum $ irule_at $ Pos hd
      >> drule_then assume_tac LIST_REL_LENGTH
      >> DEP_REWRITE_TAC [env_rel_non_var]
      >> conj_tac >- simp [strcat_thm]
      >> simp[cps_app_ts_def, letpreinit_env_rel]
      >> simp[letrec_preinit_env_def, letpreinit_mlenv_def]
      >> strip_tac >- (
        simp[nsLookup_nsAppend_some, id_to_mods_def,
          nsLookup_def, ALOOKUP_NONE, MEM_MAP]
        >> disj2_tac
        >> PairCases
        >> simp[strcat_thm]
      )
      >> strip_tac >- simp [strcat_thm, num_to_str_thm]
      >> rpt scheme_env_tac
      >> strip_tac >- (
        gvs[scheme_env_def]
        >> simp[nsLookup_nsAppend_some, id_to_mods_def,
          nsLookup_def, ALOOKUP_NONE, MEM_MAP]
        >> first_assum $ irule_at $ Pos hd
        >> qexists ‘env_list’
        >> simp[]
        >> rpt strip_tac
        >> disj2_tac
        >> PairCases
        >> simp[strcat_thm]
      )
      >> irule LIST_REL_APPEND_suff
      >> simp[LIST_REL_EL_EQN, Once store_entry_rel_cases]
    )
    >~ [‘Letrecstar bs e’] >- (
      simp[cps_transform_def]
      >> rpt strip_tac
      >> rpt (pairarg_tac >> gvs[])
      >> simp[letpreinit_ml_eval]
      >> gvs[letrec_preinit_APPEND]
      >> simp[lex_sim_order_simp]
      >> simp[UNCURRY, LAMBDA_PROD,
        SRULE [LAMBDA_PROD] $ lambdify $ oneline pair_size_def]
      >> simp[GSYM eval_eq_def]
      >> irule_at (Pos hd) eval_eq_trivial
      >> simp[Once cps_rel_cases]
      >> first_assum $ irule_at $ Pos hd
      >> simp[cps_transform_def]
      >> drule_then assume_tac LIST_REL_LENGTH
      >> simp[letpreinit_env_rel]
      >> simp[letrec_preinit_env_def, letpreinit_mlenv_def]
      >> strip_tac >- (
        simp[nsLookup_nsAppend_some, id_to_mods_def,
          nsLookup_def, ALOOKUP_NONE, MEM_MAP]
        >> disj2_tac
        >> PairCases
        >> simp[strcat_thm]
      )
      >> strip_tac >- (
        gvs[scheme_env_def]
        >> simp[nsLookup_nsAppend_some, id_to_mods_def,
          nsLookup_def, ALOOKUP_NONE, MEM_MAP]
        >> first_assum $ irule_at $ Pos hd
        >> qexists ‘env_list’
        >> simp[]
        >> rpt strip_tac
        >> disj2_tac
        >> PairCases
        >> simp[strcat_thm]
      )
      >> irule LIST_REL_APPEND_suff
      >> simp[LIST_REL_EL_EQN, Once store_entry_rel_cases]
    )
    >~ [‘Begin es e’] >>> HEADGOAL $ Cases_on ‘es’
    >> simp[cps_transform_def]
    >~ [‘Lit l’] >>> HEADGOAL (
      Cases_on ‘l’
      >~ [‘LitBool b’] >>> HEADGOAL $ Cases_on ‘b’ (*for Bool cases*)
      >~ [‘LitPrim p’] >>> HEADGOAL $ Cases_on ‘p’
      >> simp[lit_to_val_def, lit_to_ml_val_def]
    )
    >> rpt strip_tac
    >~ [‘scheme_ast$Ident x’] >- (
      gvs[Once valid_state_cases]
      >> gvs[Once static_scope_def]
      >> gvs[Once $ GSYM SPECIFICATION]
      >> qpat_assum ‘env_rel _ _’ $ drule_then assume_tac
        o SRULE [env_rel_cases, FEVERY_DEF]
      >> qpat_assum ‘can_lookup _ _’ $ drule
        o SRULE [can_lookup_cases, FEVERY_DEF]
      >> strip_tac
      >> drule $ iffLR LIST_REL_EL_EQN
      >> strip_tac
      >> pop_assum $ drule_then assume_tac
      >> gvs[store_entry_rel_cases]
      >> reduce_to_cps 0 []
      >> simp[lex_sim_order_simp]
      >> simp[GSYM eval_eq_def]
      >> irule_at (Pos hd) eval_eq_trivial
      >> qpat_assum ‘cont_rel _ _’ $ irule_at (Pos hd)
      >> simp[Once cps_rel_cases]
      >- gvs[scheme_env_def]
      >> first_assum $ irule_at Any
      >> simp[]
    )
    >> reduce_to_cps 0 []
    >> simp[lex_sim_order_simp]
    >> simp[GSYM eval_eq_def]
    >> irule_at (Pos hd) eval_eq_trivial
    >> TRY $ qpat_assum ‘cont_rel _ _’ $ irule_at (Pos hd)
    >> simp[Once cps_rel_cases]
    >> simp[Once ml_v_vals_cases, Once cont_rel_cases,
      bool_val_rel_cases, prim_val_rel_cases]
    >~ [‘Lambda x xp e’] >- (
      first_assum $ irule_at Any
      >> irule_at Any EQ_REFL
      >> simp[]
      >> irule_at Any $ cj 2 cons_trivial_eval
      >> simp[evaluate_def]
    )
    >> rpt scheme_env_tac
    >> DEP_REWRITE_TAC [env_rel_non_var]
    >> simp [strcat_thm]
  )
  >~ [‘Val v’] >- (
    Cases_on ‘ks’
    >- (
      simp[step_def, return_def]
      >> rw[]
      >> simp[lex_sim_order_simp]
      >> simp[GSYM eval_eq_def]
      >> irule_at (Pos hd) eval_eq_trivial
      >> simp[]
      >> rpt $ first_assum $ irule_at Any
    )
    >> PairCases_on ‘h’
    >> Cases_on ‘∃ te fe . h1 = CondK te fe’ >- (
      gvs[]
      >> simp[step_def, return_def]
      >> simp[Once cps_rel_cases, Once cont_rel_cases]
      >> rpt strip_tac
      >> Cases_on ‘? b . v = SBool b’
      >>> HEADGOAL $ gvs[Once ml_v_vals_cases, bool_val_rel_cases]
      >>> LASTGOAL (
        gvs[]
        >> ‘! vs . mlv <> Conv (SOME $ scheme_typestamp «SBool») vs’
         by (spose_not_then assume_tac >> gvs[Once ml_v_vals_cases, bool_val_rel_cases])
        >> drule_then assume_tac mlv_always_conv
        >> gvs[]
      )
      >> simp[Once evaluate_def]
      >> reduce_to_cps 1 []
      >> simp[lex_sim_order_simp]
      >> simp[GSYM eval_eq_def]
      >> irule_at (Pos hd) eval_eq_trivial
      >> qpat_assum ‘cont_rel _ _’ $ irule_at (Pos hd)
      >> simp[Once cps_rel_cases]
      >> scheme_env_tac
      >> DEP_REWRITE_TAC [env_rel_non_var]
      >> simp [strcat_thm]
    )
    >> Cases_on ‘∃ es e . h1 = BeginK es e’ >- (
      gvs[]
      >> Cases_on ‘es’
      >> rpt strip_tac
      >> gvs[Once cont_rel_cases, Once cps_rel_cases]
      >> gvs[cps_transform_def, step_def, return_def]
      >> simp[Once evaluate_def]
      >> reduce_to_cps 1 []
      >> simp[lex_sim_order_simp]
      >> simp[GSYM eval_eq_def]
      >> irule_at (Pos hd) eval_eq_trivial
      >> simp[Once cps_rel_cases]
      >> simp[Once cont_rel_cases]
      >> rpt scheme_env_tac
      >> DEP_REWRITE_TAC [env_rel_non_var]
      >> simp [strcat_thm]
    )
    >> Cases_on ‘∃ x . h1 = SetK x’ >- (
      gvs[]
      >> simp[step_def, return_def, Once cps_rel_cases, refunc_set_def,
        Once cont_rel_cases, cps_transform_def, cps_app_ts_def]
      >> rpt strip_tac
      >> gvs[Once valid_state_cases, Once valid_cont_cases]
      >> qpat_assum ‘env_rel _ _’ $ drule_then assume_tac
        o SRULE [env_rel_cases, FEVERY_DEF, SPECIFICATION]
      >> qpat_assum ‘can_lookup _ _’ $ drule
        o SRULE [can_lookup_cases, FEVERY_DEF, SPECIFICATION]
      >> strip_tac
      >> drule $ iffLR LIST_REL_EL_EQN
      >> strip_tac
      >> pop_assum $ drule_then assume_tac
      >> gvs[store_entry_rel_cases]
      >> simp[Once evaluate_def]
      >> reduce_to_cps 1 []
      >> fs [strcat_thm]
      >> simp[lex_sim_order_simp]
      >> simp[GSYM eval_eq_def]
      >> irule_at (Pos hd) eval_eq_trivial
      >> simp[]
      >> qpat_assum ‘cont_rel _ _’ $ irule_at (Pos hd)
      >> simp[Once cps_rel_cases, Once ml_v_vals_cases]
      >> simp[evaluate_def, do_con_check_def, build_conv_def, nsLookup_def]
      >> irule EVERY2_LUPDATE_same
      >> simp[Once store_entry_rel_cases]
    )
    >> Cases_on ‘∃ xvs x bs e . h1 = LetinitK xvs x bs e’ >- (
      gvs[]
      >> Cases_on ‘bs’
      >> rpt strip_tac
      >> gvs[Once cont_rel_cases, Once cps_rel_cases]
      >> gvs[cps_transform_def, step_def, return_def]
      >> simp[Once evaluate_def]
      >> reduce_to_cps 1 []
      >> simp[lex_sim_order_simp]
      >- (
        gvs[Once valid_state_cases]
        >> gvs[Once valid_cont_cases]
        >> ‘∃ xvs' . (x,v)::xvs = xvs'’ by simp[]
        >> first_assum $ simp_tac bool_ss o single
        >> ‘x::(MAP FST xvs) = MAP FST xvs'’ by gvs[]
        >> simp_tac bool_ss [Once $ cj 3 $ GSYM ZIP_def]
        >> first_assum $ simp_tac bool_ss o single
        >> drule cps_app_ts_distinct >> strip_tac
        >> ‘! x xs . Var (Short x)::MAP (Var o Short) xs = MAP (Var o Short) (x::xs)’ by gvs[]
        >> first_assum $ simp_tac bool_ss o single
        >> irule letinit_preservation
        >> drule cps_app_ts_distinct
        >> strip_tac
        >> gvs[]
        >> last_assum $ irule_at $ Pos last
        >> last_assum $ irule_at $ Pos last
        >> irule_at (Pos last) EQ_REFL
        >> irule_at Any EQ_REFL
        >> rpt scheme_env_tac
        >> irule_at (Pos last) EVERY2_MEM_MONO
        >> first_assum $ irule_at $ Pat ‘LIST_REL _ _ _’
        >> PairCases
        >> simp[]
        >> rpt strip_tac
        >> qpat_assum ‘LIST_REL _ ts mlvs’ $ assume_tac
        >> dxrule_then assume_tac EVERY2_LENGTH
        >> drule_at_then (Pos $ el 2) assume_tac $ cj 1 MEM_ZIP_MEM_MAP
        >> gvs[]
        >> qmatch_goalsub_abbrev_tac ‘nsLookup (nsBind x1 _ _) (Short x2) = SOME _’
        >> Cases_on ‘x1 = x2’
        >> gvs[]
      )
      >> PairCases_on ‘h’
      >> gvs[]
      >> simp[cps_transform_def]
      >> reduce_to_cps 0 []
      >> simp[lex_sim_order_simp]
      >> simp[GSYM eval_eq_def]
      >> irule_at (Pos hd) eval_eq_trivial
      >> simp[Once cps_rel_cases, Once cont_rel_cases]
      >> simp_tac bool_ss [Once $ GSYM ZIP_def]
      >> ‘! x xs . Var (Short x)::MAP (Var o Short) xs = MAP (Var o Short) (x::xs)’ by gvs[]
      >> first_assum $ simp_tac bool_ss o single
      >> irule_at (Pos hd) EQ_REFL
      >> simp[cps_app_ts_def]
      >> rpt (pairarg_tac >> gvs[])
      >> qpat_assum ‘LIST_REL _ ts mlvs’ $ assume_tac
      >> dxrule_then assume_tac EVERY2_LENGTH
      >> qpat_assum ‘LIST_REL ml_v_vals _ mlvs’ $ assume_tac
      >> dxrule_then assume_tac EVERY2_LENGTH
      >> gvs[]
      >> first_assum $ irule_at $ Pos hd
      >> first_assum $ irule_at (Pos $ el 2)
      >> drule $ GSYM cps_app_ts_distinct
      >> strip_tac
      >> simp[]
      >> irule_at (Pos hd) EVERY2_MEM_MONO
      >> first_assum $ irule_at (Pat ‘LIST_REL _ ts mlvs’)
      >> strip_tac >- (
        PairCases
        >> simp[]
        >> rpt strip_tac
        >> drule_at_then (Pos $ el 2) assume_tac $ cj 1 MEM_ZIP_MEM_MAP
        >> gvs[]
        >> qmatch_goalsub_abbrev_tac ‘nsLookup (nsBind x1 _ _) (Short x2) = SOME _’
        >> Cases_on ‘x1 = x2’
        >> gvs[]
      )
      >> rpt scheme_env_tac
      >> DEP_REWRITE_TAC [env_rel_non_var]
      >> simp [strcat_thm]
    )
    >> Cases_on ‘∃ e es . h1 = ApplyK NONE (e::es)’ >- (
      gvs[]
      >> simp[step_def, return_def, Once cps_rel_cases,
        Once cont_rel_cases, cps_transform_def, cps_app_ts_def]
      >> rpt strip_tac
      >> simp[evaluate_def]
      >> reduce_to_cps 1 []
      >> simp[lex_sim_order_simp]
      >> simp[GSYM eval_eq_def]
      >> irule_at (Pos hd) eval_eq_trivial
      >> simp[Once cps_rel_cases, Once cont_rel_cases]
      >> simp[cps_app_ts_def]
      >> rpt scheme_env_tac
      >> DEP_REWRITE_TAC [env_rel_non_var]
      >> simp [strcat_thm, num_to_str_thm]
    )
    >> Cases_on ‘∃ fn vs e es . h1 = ApplyK (SOME (fn, vs)) (e::es)’ >- (
      gvs[]
      >> simp[step_def, return_def, Once cps_rel_cases,
        Once cont_rel_cases, cps_transform_def, cps_app_ts_def]
      >> rpt strip_tac
      >> simp[evaluate_def]
      >> reduce_to_cps 1 []
      >> simp[lex_sim_order_simp]
      >> simp[GSYM eval_eq_def]
      >> irule_at (Pos hd) eval_eq_trivial
      >> simp[Once cps_rel_cases, Once cont_rel_cases]
      >> simp[PULL_EXISTS]
      >> irule_at (Pos hd) EQ_REFL
      >> qpat_assum ‘cont_rel _ _’ $ irule_at (Pos hd)
      >> simp[cps_app_ts_def]
      >> rpt (pairarg_tac >> gvs[])
      >> qpat_assum ‘ml_v_vals _ _’ $ irule_at Any
      >> qpat_assum ‘LIST_REL ml_v_vals _ _’ $ irule_at Any
      >> drule $ GSYM cps_app_ts_distinct
      >> strip_tac
      >> simp[]
      >> irule_at (Pos hd) EVERY2_MEM_MONO
      >> first_assum $ irule_at $ Pat ‘LIST_REL _ _ _’
      >> qpat_x_assum ‘LIST_REL _ ts _’ $ assume_tac
      >> drule_then assume_tac EVERY2_LENGTH
      >> strip_tac >- (
        PairCases >> simp[]
        >> strip_tac
        >> drule_at_then (Pos last) assume_tac MEM_ZIP_MEM_MAP
        >> gvs[]
        >> qsuff_tac ‘x0 ≠ t'’
        >> strip_tac
        >> gvs[]
      )
      >> rpt scheme_env_tac
      >> DEP_REWRITE_TAC [env_rel_non_var]
      >> simp [strcat_thm]
    )
    >> Cases_on ‘h1 = ApplyK NONE []’ >- (
      gvs[]
      >> simp[step_def, return_def]
      >> rpt strip_tac
      >> gvs[Once cps_rel_cases, Once cont_rel_cases]
      >> simp[Once evaluate_def]
      >> reduce_to_cps 1 []
      >> simp[lex_sim_order_simp]
      >> simp[cps_transform_def]
      >> simp_tac bool_ss [Once ADD_COMM]
      >> ‘cons_list [] = cons_list $ MAP (Var o Short) []’ by simp[]
      >> pop_assum $ simp_tac bool_ss o single
      >> irule application_preservation
      >> simp[]
      >> rpt scheme_env_tac
      >> rename [‘application store t v’, ‘env_rel h0’]
      >> qexistsl [‘store’, ‘t’, ‘v’, ‘h0’]
      >> gvs[Once valid_state_cases]
      >> gvs[Once valid_cont_cases]
      >> DEP_REWRITE_TAC [env_rel_non_var]
      >> simp [strcat_thm]
    )
    >> Cases_on ‘∃ fn vs . h1 = ApplyK (SOME (fn, vs)) []’ >- (
      gvs[]
      >> simp[step_def, return_def, Once cps_rel_cases]
      >> rpt strip_tac
      >> gvs[Once cont_rel_cases, Excl "MAP"]
      >> simp[Once evaluate_def]
      >> reduce_to_cps 1 [Excl "MAP"]
      >> simp[lex_sim_order_simp, Excl "MAP"]
      >> gvs[cps_transform_def, Excl "MAP"]
      >> simp_tac bool_ss [GSYM MAP_REVERSE, Excl "MAP"]
      >> simp_tac bool_ss [Once ADD_COMM]
      >> irule application_preservation
      >> simp[]
      >> drule cps_app_ts_distinct >> strip_tac
      >> rpt scheme_env_tac
      >> first_assum $ irule_at $ Pat ‘application _ _ _ _ = _’
      >> first_assum $ irule_at $ Pos hd
      >> gvs[Once valid_state_cases]
      >> gvs[Once valid_cont_cases]
      >> qrefine ‘SNOC front lst’
      >> simp[SNOC_APPEND]
      >> rpt $ irule_at Any EVERY2_REVERSE
      >> first_assum $ irule_at $ Pos hd
      >> irule EVERY2_MEM_MONO
      >> first_assum $ irule_at $ Pat ‘LIST_REL _ _ _’
      >> qpat_x_assum ‘LIST_REL _ ts _’ $ assume_tac
      >> drule_then assume_tac EVERY2_LENGTH
      >> PairCases >> simp[]
      >> strip_tac
      >> drule_at_then (Pos last) assume_tac MEM_ZIP_MEM_MAP
      >> gvs[]
      >> qsuff_tac ‘x0 ≠ t'’
      >> strip_tac
      >> gvs[]
    )
    >> Cases_on ‘h1’ >> gvs[]
    >> Cases_on ‘l’ >> gvs[]
    >> Cases_on ‘o'’ >> gvs[]
    >> PairCases_on ‘x’ >> gvs[]
  )
QED

Theorem steps_preservation:
  ∀ n store store' e e' k k' (st : 'ffi state) mlenv var kv mle .
  FUNPOW step n (store, k, e) = (store', k', e') ∧
  valid_state store k e ∧
  cont_rel k kv ∧
  cps_rel st e var mlenv kv mle ∧
  LIST_REL store_entry_rel store st.refs
  ⇒
  ∃ ck st' mlenv' var' kv' mle' .
    (∀ start . evaluate (st with clock := start + ck) mlenv [mle]
    =
    evaluate (st' with clock := start) mlenv' [mle']) ∧
    cont_rel k' kv' ∧
    cps_rel st' e' var' mlenv' kv' mle' ∧
    LIST_REL store_entry_rel store' st'.refs ∧
    (*(¬ terminating_state (store', k', e') ⇒ n ≤ ck) ∧*)
    st.ffi = st'.ffi
Proof
  Induct >- (
    simp[terminating_state_def]
    >> rpt strip_tac
    >> rpt $ pop_assum $ irule_at Any
    >> qexists ‘0’
    >> simp[]
  )
  >> simp[FUNPOW]
  >> rpt strip_tac
  >> drule valid_state_progress
  >> rpt strip_tac
  >> gvs[]
  >> last_x_assum $ drule_then assume_tac
  >> pop_assum $ drule_then assume_tac
  >> drule_all step_preservation
  >> rpt strip_tac
  >> first_x_assum drule_all
  >> rpt strip_tac
  >> qexists ‘ck + ck'’
  >> gvs[SF SFY_ss]
  >> rpt $ first_assum $ irule_at Any
  >> simp[]
  >> strip_tac
  >> gvs[terminating_state_def]
  >> drule_all_then assume_tac terminating_direction_n
  >> gvs[]
QED

Theorem value_terminating:
  ∀ n e v mle mlv store store' ks (st:'ffi state) mlenv var kv .
    FUNPOW step n (store, ks, e) = (store', [], Val v) ∧
    valid_state store ks e ∧
    cps_rel st e var mlenv kv mle ∧
    cont_rel ks kv ∧
    LIST_REL store_entry_rel store st.refs
    ⇒
    ∃ ck st' mlv . evaluate (st with clock:=ck) mlenv [mle]
      = (st', Rval [mlv]) ∧
    ml_v_vals v mlv ∧
    st.ffi = st'.ffi
Proof
  rpt strip_tac
  >> drule_all steps_preservation
  >> rpt strip_tac
  >> first_x_assum $ qspec_then ‘1’ $ assume_tac
  >> qexists ‘1 + ck’
  >> irule_at (Pos hd) EQ_TRANS
  >> pop_assum $ irule_at (Pos hd)
  >> qpat_x_assum ‘cps_rel _ (Val v) _ _ _ _’ $ mp_tac
    o SRULE [Once cps_rel_cases]
  >> rpt strip_tac
  >> gvs[]
  >> qpat_x_assum ‘cont_rel [] _’ $ mp_tac
    o SRULE [Once cont_rel_cases]
  >> rpt strip_tac
  >> gvs[]
  >> simp[evaluate_def, do_opapp_def, dec_clock_def]
QED

Theorem exception_terminating:
  ∀ n e s mle store store' ks (st:'ffi state) mlenv var kv .
    FUNPOW step n (store, ks, e) = (store', [], Exception s) ∧
    valid_state store ks e ∧
    cps_rel st e var mlenv kv mle ∧
    cont_rel ks kv ∧
    LIST_REL store_entry_rel store st.refs
    ⇒
    ∃ ck st' mlv . evaluate (st with clock:=ck) mlenv [mle]
      = (st', Rval [Conv (SOME (scheme_typestamp «Ex»)) [Litv (StrLit s)]]) ∧
    st.ffi = st'.ffi
Proof
  rpt strip_tac
  >> drule_all steps_preservation
  >> rpt strip_tac
  >> first_x_assum $ qspec_then ‘1’ $ assume_tac
  >> qexists ‘1 + ck’
  >> irule_at (Pos hd) EQ_TRANS
  >> pop_assum $ irule_at (Pos hd)
  >> qpat_x_assum ‘cps_rel _ (Exception s) _ _ _ _’ $ mp_tac
    o SRULE [Once cps_rel_cases]
  >> rpt strip_tac
  >> gvs[]
  >> simp[evaluate_def, do_con_check_def, build_conv_def]
QED

Theorem exception_terminating[allow_rebind] = exception_terminating |> SRULE [];


Theorem evaluate_clock_dec =
  cj 2 $
    SRULE [is_clock_io_mono_def, pair_CASE_eq_forall] $
      cj 1 is_clock_io_mono_evaluate;

Theorem clock_to_io_mono =
  (* cj 4 $ *) SRULE [PULL_FORALL] $ cj 1 $
    SRULE [is_clock_io_mono_def, pair_CASE_eq_forall] $
      cj 1 is_clock_io_mono_evaluate;

Theorem evaluate_imp_clock[local] =
  SRULE [is_clock_io_mono_def, pair_CASE_eq_forall] $
        cj 1 is_clock_io_mono_evaluate;

Theorem evaluate_too_small_clock_lemma[local]:
  evaluate (st with clock := ck') mlenv es =
  evaluate (st' with clock := 0) mlenv' es' ∧
  evaluate (st' with clock := 0) mlenv' es' = (q,r) ∧ st'.ffi = q.ffi ∧
  st.ffi = st'.ffi ∧
  ck < ck' ⇒
  ∃st''.
    evaluate (st with clock := ck) mlenv es =
    (st'',Rerr (Rabort Rtimeout_error)) ∧
    st'.ffi = st''.ffi
Proof
  Cases_on ‘evaluate (st' with clock := 0) mlenv' es' = (q,r)’ \\ simp []
  \\ Cases_on ‘q.ffi = st'.ffi’ \\ simp []
  \\ Cases_on ‘r = Rerr (Rabort Rtimeout_error)’
  >-
   (Cases_on ‘evaluate (st with clock := ck) mlenv es’ \\ gvs []
    \\ strip_tac
    \\ drule evaluate_imp_clock
    \\ strip_tac \\ gvs []
    \\ first_x_assum $ qspec_then ‘ck’ assume_tac \\ rfs []
    \\ gvs []
    \\ imp_res_tac evaluatePropsTheory.evaluate_io_events_mono_imp
    \\ fs []
    \\ irule evaluatePropsTheory.io_events_mono_antisym
    \\ simp [] \\ metis_tac [])
  \\ ‘q.clock = 0’ by (drule evaluate_imp_clock \\ simp [])
  \\ strip_tac
  \\ CCONTR_TAC \\ fs []
  \\ Cases_on ‘evaluate (st with clock := ck) mlenv es’ \\ gvs []
  \\ ‘∃extra. ck' = ck + extra ∧ extra ≠ 0’ by
    (qexists_tac ‘ck' - ck’ \\ decide_tac)
  \\ gvs []
  \\ Cases_on ‘r' = Rerr (Rabort Rtimeout_error)’ \\ gvs []
  >-
   (drule evaluate_imp_clock
    \\ strip_tac \\ gvs []
    \\ pop_assum $ qspec_then ‘ck + extra’ assume_tac \\ gvs []
    \\ qpat_x_assum ‘_ es = (q,r)’ assume_tac
    \\ drule evaluate_imp_clock
    \\ strip_tac \\ gvs []
    \\ pop_assum $ qspec_then ‘ck’ assume_tac
    \\ rfs []
    \\ qpat_x_assum ‘st'.ffi ≠ q'.ffi’ mp_tac \\ simp []
    \\ irule evaluatePropsTheory.io_events_mono_antisym
    \\ simp [] \\ metis_tac [])
  \\ drule_all evaluate_add_to_clock
  \\ disch_then $ qspec_then ‘extra’ assume_tac
  \\ fs [state_component_equality]
QED

Definition scheme_exp_unique_decomp_def:
  scheme_exp_unique_decomp (Lit v) = T /\
  scheme_exp_unique_decomp (Lambda xs xp e) = T /\
  scheme_exp_unique_decomp (Ident x) = T /\
  scheme_exp_unique_decomp (Cond c t f) = scheme_exp_unique_decomp c /\
  scheme_exp_unique_decomp (Apply fn args) = scheme_exp_unique_decomp fn /\
  scheme_exp_unique_decomp (Begin [] e) = scheme_exp_unique_decomp e /\
  scheme_exp_unique_decomp (Begin (e::es) e') = scheme_exp_unique_decomp e /\
  scheme_exp_unique_decomp (Set x e) = scheme_exp_unique_decomp e /\
  scheme_exp_unique_decomp (Letrec [] e) = scheme_exp_unique_decomp e /\
  scheme_exp_unique_decomp (Letrec ((x,e)::bs) e') = scheme_exp_unique_decomp e /\
  scheme_exp_unique_decomp (Letrecstar [] e) = scheme_exp_unique_decomp e /\
  scheme_exp_unique_decomp (Letrecstar ((x,e)::bs) e') = scheme_exp_unique_decomp e
End

Theorem cps_transform_clock_zero_ffi_eq:
  ! prog k kv (st :'ffi state) env st' res .
    scheme_env env /\
    evaluate (st with clock := 0) env [cps_transform prog k] = (st', res)
    ==>
    st.ffi = st'.ffi
Proof
  ho_match_mp_tac scheme_exp_unique_decomp_ind
  >> rpt strip_tac
  >- (
    gvs[cps_transform_def]
    >> gvs[evaluate_def]
    >> Cases_on ‘prog’
    >~ [‘LitPrim p’] >>> HEADGOAL $ Cases_on ‘p’
    >~ [‘LitBool b’] >>> HEADGOAL $ Cases_on ‘b’
    >> gvs[lit_to_ml_val_def, evaluate_def, do_con_check_def, build_conv_def]
    >> Cases_on ‘nsLookup env.v (Short k)’ >> gvs[]
    >> qmatch_asmsub_abbrev_tac ‘do_opapp args’
    >> Cases_on ‘do_opapp args’ >> gvs[]
    >> rename1 ‘do_opapp args = SOME result’
    >> PairCases_on ‘result’ >> gvs[]
  )
  >- (
    gvs[cps_transform_def]
    >> gvs[evaluate_def, do_app_def, do_con_check_def, build_conv_def]
    >> rpt (FULL_CASE_TAC >> gvs[])
  )
  >- (
    gvs[cps_transform_def]
    >> gvs[evaluate_def, do_app_def, do_con_check_def, build_conv_def]
    >> Cases_on ‘nsLookup env.v (Short («var» ^ x))’ >> gvs[]
    >> rename1 ‘nsLookup env.v _ = SOME v’
    >> Cases_on ‘v’ >> gvs[]
    >> rename1 ‘store_lookup n st.refs’
    >> Cases_on ‘store_lookup n st.refs’ >> gvs[]
    >> rename1 ‘store_lookup n st.refs = SOME sv’
    >> Cases_on ‘sv’ >> gvs[]
    >> qmatch_asmsub_abbrev_tac ‘can_pmatch_all _ _ pats a’
    >> Cases_on ‘can_pmatch_all env.c st.refs pats a’ >> gvs[]
    >> gvs[pat_bindings_def]
    >> Cases_on ‘pmatch env.c st.refs (Pcon (SOME (Short «None»)) []) a []’ >> gvs[]
    >> Cases_on ‘pmatch env.c st.refs (Pcon (SOME (Short «Some»)) [Pvar «t»]) a []’ >> gvs[]
    >> rename1 ‘Match binds’
    >> Cases_on ‘nsLookup (nsAppend (alist_to_ns binds) env.v) (Short «t»)’ >> gvs[]
    >> Cases_on ‘nsLookup (nsAppend (alist_to_ns binds) env.v) (Short k)’ >> gvs[]
    >> qmatch_asmsub_abbrev_tac ‘do_opapp args’
    >> Cases_on ‘do_opapp args’ >> gvs[]
    >> rename1 ‘do_opapp args = SOME result’
    >> PairCases_on ‘result’ >> gvs[]
  )
  >~ [‘Letrec ((_,_)::_) _’] >- (
    gvs[cps_transform_def, letinit_ml_def, letpreinit_ml_def]
    >> gvs[evaluate_def, do_app_def, store_alloc_def, nsOptBind_def]
    >> qmatch_asmsub_abbrev_tac ‘evaluate _ newenv _’
    >> ‘scheme_env newenv’ by
      (unabbrev_all_tac
       >> DEP_REWRITE_TAC [scheme_env_sub]
       >> simp[scheme_runtime_funs_def, strcat_thm])
    >> gvs[letpreinit_ml_eval]
    >> gvs[evaluate_def, nsOptBind_def]
    >> last_x_assum $ drule_at_then (Pos last) assume_tac
    >> gvs[scheme_env_sub, scheme_runtime_funs_def, letpreinit_mlenv_def]
    >> pop_assum irule
    >> gvs[scheme_env_def]
    >> simp[nsLookup_nsAppend_some, id_to_mods_def,
      nsLookup_def, ALOOKUP_NONE, MEM_MAP]
    >> first_assum $ irule_at $ Pos hd
    >> qexists ‘env_list'’
    >> simp[]
    >> rpt strip_tac
    >> disj2_tac
    >> PairCases
    >> simp[strcat_thm]
  )
  >~ [‘Letrecstar ((_,_)::_) _’] >- (
    gvs[cps_transform_def, letinit_ml_def, letpreinit_ml_def]
    >> gvs[evaluate_def, do_app_def, store_alloc_def, nsOptBind_def]
    >> qmatch_asmsub_abbrev_tac ‘evaluate _ newenv _’
    >> ‘scheme_env newenv’ by
      (unabbrev_all_tac
       >> DEP_REWRITE_TAC [scheme_env_sub]
       >> simp[scheme_runtime_funs_def, strcat_thm])
    >> gvs[letpreinit_ml_eval]
    >> gvs[evaluate_def, nsOptBind_def]
    >> last_x_assum $ drule_at_then (Pos last) assume_tac
    >> gvs[scheme_env_sub, scheme_runtime_funs_def, letpreinit_mlenv_def]
    >> pop_assum irule
    >> gvs[scheme_env_def]
    >> simp[nsLookup_nsAppend_some, id_to_mods_def,
      nsLookup_def, ALOOKUP_NONE, MEM_MAP]
    >> first_assum $ irule_at $ Pos hd
    >> qexists ‘env_list'’
    >> simp[]
    >> rpt strip_tac
    >> disj2_tac
    >> PairCases
    >> simp[strcat_thm]
  )
  >> gvs[cps_transform_def]
  >> gvs[evaluate_def, nsOptBind_def, letinit_ml_def, letpreinit_ml_def]
  >> last_x_assum $ drule_at_then (Pos last) irule
  >> simp[scheme_env_sub, scheme_runtime_funs_def]
QED

Theorem cps_rel_clock_zero_ffi_eq:
  cps_rel st e k mlenv kv mle ∧
  evaluate (st with clock := 0) mlenv [mle] = (st1,res) ⇒
  st.ffi = st1.ffi
Proof
  strip_tac
  >> gvs[Once cps_rel_cases]
  >- (
    gvs[evaluate_def]
    >> FULL_CASE_TAC
    >> gvs[]
    >> Cases_on ‘x’
    >> gvs[]
  )
  >- (
    irule cps_transform_clock_zero_ffi_eq
    >> rpt $ first_assum $ irule_at Any
  )
  >> gvs[evaluate_def]
  >> rpt FULL_CASE_TAC
  >> gvs[]
QED

Theorem diverges:
  ∀ e v mle mlv store ks (st:'ffi state) mlenv var kv ck_e ck .
    ck_e = (ck, e) ==>
    (∀ n . ¬terminating_state (FUNPOW step n (store, ks, e))) ∧
    valid_state store ks e ∧
    cps_rel st e var mlenv kv mle ∧
    cont_rel ks kv ∧
    LIST_REL store_entry_rel store st.refs
    ⇒
    ∃ st' . evaluate (st with clock:=ck) mlenv [mle]
      = (st', Rerr (Rabort Rtimeout_error)) ∧
      st.ffi = st'.ffi
Proof
  Induct_on ‘ck_e’ using lex_sim_order_ind
  >> rpt strip_tac
  >> gvs[]
  >> Cases_on ‘step (store, ks, e)’
  >~ [‘step _ = (store',ks_e')’]
  >> PairCases_on ‘ks_e'’
  >~ [‘step _ = (store',ks',e')’]
  >> drule_all_then assume_tac step_preservation
  >> gvs[]
  >> Cases_on ‘ck' <= ck’ >- (
    gvs[LESS_EQ_EXISTS]
    >> last_x_assum irule
    >> rpt $ first_assum $ irule_at Any
    >> irule_at Any EQ_REFL
    >> drule_then assume_tac valid_state_progress
    >> gvs[]
    >> conj_tac >- (
      gen_tac
      >> last_x_assum $ qspec_then ‘SUC n’ assume_tac
      >> gvs[FUNPOW]
    )
    >> last_x_assum $ qspec_then ‘0’ assume_tac
    >> gvs[FUNPOW]
  )
  >> first_x_assum $ qspec_then ‘0’ assume_tac
  >> gvs[]
  >> gvs [GSYM NOT_LESS]
  >> drule evaluate_too_small_clock_lemma
  >> Cases_on ‘evaluate (st' with clock := 0) mlenv' [mle']’ >> simp []
  >> drule_all cps_rel_clock_zero_ffi_eq >> strip_tac
  >> disch_then drule_all
  >> strip_tac
  >> fs []
QED
