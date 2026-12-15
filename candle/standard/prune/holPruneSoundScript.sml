(*
  Conservativity of removing subtypes, given the guard's checks on the
  axioms and on the choice basis, and soundness of the printed context.
*)
Theory holPruneSound
Ancestors
  holSyntaxLib holSyntax holSyntaxExtra holBoolSyntax holAxiomsSyntax
  holSemantics holSemanticsExtra holPrune holPruneModel holPruneInterpret
  holPruneSimple holPruneChoice
Libs
  preamble

(* Closed predicates translate to closed terms, which can serve as part of a
   projection underneath binders. *)

Definition closed_ops_def:
  closed_ops (s:sig) dst (γ:tm_ops) ⇔
    ∀n ρ. n ∈ FDOM (tmsof s) ∧ (∀x. rep_ok dst (ρ x)) ⇒ dbclosed (γ n ρ)
End

Overload full_model[local] = ``λsrc dst δ γ. rep_model (rep_ok dst) src dst δ γ``

Overload admitted[local] = ``λdst ρ. ∀x:mlstring. rep_ok dst (ρ x)``

Theorem dbtrans_closed:
  (∀ty. type_ok (tysof s) ty ⇒ closed_proj (d ty)) ∧
  (∀n ty. term_ok s (Const n ty) ⇒ dbclosed (k n ty)) ⇒
  ∀t env rs. term_ok s t ∧ scoped (LENGTH rs) (dbterm env t) ∧ EVERY closed_proj rs ⇒
    dbclosed (dbtrans d k (K truth) rs (dbterm env t))
Proof
  strip_tac >> Induct >> rpt gen_tac >> strip_tac
  >~ [`term_ok _ (Var _ _)`] >- (
    fs[dbterm_def] >> CASE_TAC >> fs[scoped_def, dbtrans_def, dbclosed_def, EVERY_EL]
    >> simp[dbVFREE_IN_project])
  >~ [`term_ok _ (Const _ _)`] >- simp[dbtrans_def]
  >> gvs[term_ok_def, scoped_def, dbtrans_def, dbclosed_def]
QED

Theorem closed_const_rep:
  closed_ops s dst γ ∧ rep_types (rep_ok dst) s dst δ ∧ admitted dst ρ ∧
  term_ok s (Const n a) ⇒ dbclosed (const_rep s (typesem δ ρ) γ n a)
Proof
  rw[term_ok_def, closed_ops_def] >> simp[const_rep_instance]
  >> first_assum irule >> reverse conj_tac >- fs[FLOOKUP_DEF]
  >> metis_tac[rep_types_instance]
QED

Theorem closed_rep_term:
  closed_ops s dst γ ∧ rep_types (rep_ok dst) s dst δ ∧ admitted dst ρ ∧
  term_ok s t ∧ CLOSED t ⇒ dbclosed (rep_term s δ γ ρ v t)
Proof
  strip_tac
  >> `rep_term s δ γ ρ v t = rep_term s δ γ ρ (K truth) t`
    by (irule translate_closed >> metis_tac[term_ok_welltyped])
  >> pop_assum SUBST1_TAC >> PURE_REWRITE_TAC [GSYM dbterm_db]
  >> irule dbtrans_closed >> simp[dbterm_db, scoped_db] >> qexists_tac `s` >> simp[]
  >> mp_tac (Q.INST [`U` |-> `rep_ok dst`] rep_types_typesem) >> simp[]
  >> metis_tac[rep_ok_types, closed_const_rep]
QED

Theorem closed_ops_step:
  closed_ops (sigof ctxt) dst γ ∧ same_ops (sigof ctxt) δ γ ε κ ∧
  (∀n ty ρ. MEM (n,ty) (consts_of_upd u) ∧ admitted dst ρ ⇒ dbclosed (κ n ρ)) ⇒
  closed_ops (sigof (u::ctxt)) dst κ
Proof
  simp[closed_ops_def, same_ops_def, MEM_MAP, EXISTS_PROD] >> metis_tac[]
QED

Theorem closed_project:
  rep_ok dst a ∧ dbclosed t ⇒ dbclosed (project a t)
Proof
  strip_tac >> imp_res_tac rep_ok_types >> fs[dbclosed_def, dbVFREE_IN_project]
QED

Theorem closed_ops_init:
  theory_ok dst ⇒ closed_ops (sigof init_ctxt) dst initial_constants
Proof
  rw[closed_ops_def, initial_constants_def, rep_equal_def]
  >> irule closed_project >> simp[dbclosed_def] >> qexists_tac `dst`
  >> simp[rep_ok_arrow, rep_ok_bool]
QED

Theorem sub_pred_properties:
  TypeDefn n p abs rep updates ctxt ⇒
  term_ok (sigof ctxt) p ∧ CLOSED p ∧
  typeof p = Fun (domain (typeof p)) Bool ∧
  type_ok (tysof ctxt) (domain (typeof p)) ∧
  set (tyvars (domain (typeof p))) ⊆ set (tvars p) ∧
  ∃w. (thyof ctxt,[]) |- Comb p w ∧ typeof w = domain (typeof p)
Proof
  simp[updates_cases] >> strip_tac
  >> drule proves_term_ok >> drule proves_theory_ok >> simp[]
  >> strip_tac >> imp_res_tac theory_ok_sig >> simp[term_ok_def]
  >> strip_tac >> imp_res_tac WELLTYPED_LEMMA
  >> gvs[] >> imp_res_tac term_ok_type_ok >> simp[]
  >> mp_tac (Q.SPECL [`p`,`typeof p`] tyvars_typeof_subset_tvars)
  >> PURE_REWRITE_TAC [GSYM WELLTYPED]
  >> fs[tyvars_def, MEM_LIST_UNION] >> metis_tac[]
QED

Theorem sub_model_inhabited:
  TypeDefn n p abs rep updates ctxt ∧ full_model (thyof ctxt) dst δ γ ∧
  closed_ops (sigof ctxt) dst γ ∧ choice_theory dst ∧ admitted dst ρ ⇒
  sub_inhabited dst (typesem δ ρ (domain (typeof p))) (witness_value (sigof ctxt) δ γ p ρ)
Proof
  strip_tac >> drule_then strip_assume_tac sub_pred_properties
  >> qabbrev_tac `a = domain (typeof p)`
  >> drule_all_then assume_tac rep_model_signature
  >> drule_all_then assume_tac rep_model_models
  >> drule_then assume_tac var_env_ok
  >> drule_all_then assume_tac models_proves
  >> drule proves_term_ok >> simp[] >> strip_tac
  >> drule_then (qspecl_then [`w`,`var_env (typesem δ ρ)`] mp_tac) translate_rep
  >> drule_then (qspecl_then [`p`,`var_env (typesem δ ρ)`] mp_tac) translate_rep
  >> fs[term_ok_def, dbtrans_def] >> rpt strip_tac
  >> imp_res_tac represents_typed
  >> `rep_types (rep_ok dst) (sigof ctxt) dst δ` by fs[rep_model_def]
  >> simp[sub_inhabited_def, witness_value_def]
  >> rpt conj_tac
  >- (fs[rep_signature_def] >> first_assum irule >> simp[])
  >- metis_tac[closed_rep_term]
  >- (
    `typesem δ ρ (Fun a Bool) = arrow (typesem δ ρ a) (plain Bool)`
      by fs[rep_signature_def]
    >> gvs[arrow_carrier, project_plain])
  >> first_assum $ irule_at Any >> simp[]
QED

(* A retained polymorphic symbol denotes itself at plain instances. At a
   projected type argument it is interpreted as if it had been removed. *)

Definition mixed_types_def:
  mixed_types keep u (δ:ty_ops) (f:ty_ops) n args =
    if MEM n (MAP FST (types_of_upd u)) then
      if keep ∧ EVERY (λa. SND a = NONE) args then keep_types u δ n args
      else f n args
    else δ n args
End

Definition mixed_constants_def:
  mixed_constants keep u (γ:tm_ops) (g:tm_ops) n ρ =
    if MEM n (MAP FST (consts_of_upd u)) then
      if keep ∧ ordinary ρ then keep_constants u γ n ρ else g n ρ
    else γ n ρ
End

Definition step_env_def:
  step_env keep u ctxt small dst δ γ ⇔
    aligned may_drop ctxt small ∧ u updates ctxt ∧
    (keep ⇒ u updates small ∧ dst extends (u::small)) ∧
    choice_theory (thyof dst) ∧ full_model (thyof ctxt) (thyof dst) δ γ ∧
    closed_ops (sigof ctxt) (thyof dst) γ ∧ retains (sigof small) δ γ
End

Definition step_result_def:
  step_result keep u ctxt small dst δ γ ε κ ⇔
    full_model (thyof (u::ctxt)) (thyof dst) ε κ ∧
    closed_ops (sigof (u::ctxt)) (thyof dst) κ ∧
    same_ops (sigof ctxt) δ γ ε κ ∧
    (keep ⇒ retains (sigof (u::small)) ε κ)
End

Theorem mixed_same:
  u updates ctxt ⇒
  same_ops (sigof ctxt) δ γ (mixed_types keep u δ f) (mixed_constants keep u γ g)
Proof
  strip_tac >> drule updates_upd_DISJOINT >> simp[same_ops_def, IN_DISJOINT]
  >> strip_tac >> conj_tac >> rpt strip_tac
  >- (
    `¬MEM n (MAP FST (types_of_upd u))` by metis_tac[]
    >> simp[FUN_EQ_THM, mixed_types_def])
  >> `¬MEM n (MAP FST (consts_of_upd u))` by metis_tac[]
  >> simp[FUN_EQ_THM, mixed_constants_def]
QED

Theorem mixed_retains:
  u updates small ∧ retains (sigof small) δ γ ⇒
  retains (sigof (u::small)) (mixed_types T u δ f) (mixed_constants T u γ g)
Proof
  strip_tac >> irule retains_step >> rpt conj_tac
  >- (
    rpt strip_tac >> drule_all_then assume_tac keep_type
    >> `MEM n (MAP FST (types_of_upd u))` by (simp[MEM_MAP] >> metis_tac[FST])
    >> simp[mixed_types_def, MAP_MAP_o, plain_def, combinTheory.o_DEF, EVERY_MAP, EVERY_MEM])
  >- (
    rpt strip_tac >> drule_all_then assume_tac keep_literal
    >> `MEM n (MAP FST (consts_of_upd u))` by (simp[MEM_MAP] >> metis_tac[FST])
    >> simp[mixed_constants_def, literal_plain, ordinary_plain])
  >> metis_tac[mixed_same, retains_same_ops]
QED

Theorem full_base:
  theory_ok dst ⇒ rep_base (rep_ok dst) dst
Proof
  simp[rep_base_def, rep_ok_plain, rep_ok_arrow]
QED

Theorem mixed_type_ok:
  step_env keep u ctxt small dst δ γ ∧ MEM (n,LENGTH args) (types_of_upd u) ∧
  EVERY (rep_ok (thyof dst)) args ∧ rep_ok (thyof dst) (f n args) ⇒
  rep_ok (thyof dst) (mixed_types keep u δ f n args)
Proof
  strip_tac
  >> `MEM n (MAP FST (types_of_upd u))` by (simp[MEM_MAP] >> metis_tac[FST])
  >> simp[mixed_types_def] >> IF_CASES_TAC >> simp[]
  >> fs[step_env_def] >> irule keep_type_ok >> metis_tac[choice_ok, full_base]
QED

Theorem mixed_constant_ok:
  step_env keep u ctxt small dst δ γ ∧ MEM (n,ty) (consts_of_upd u) ∧
  admitted (thyof dst) ρ ∧
  (¬(keep ∧ ordinary (restrict_val ty ρ)) ⇒
   represents (thyof dst) (typesem (mixed_types keep u δ f) ρ ty) (g n (restrict_val ty ρ))) ⇒
  represents (thyof dst) (typesem (mixed_types keep u δ f) ρ ty)
    (mixed_constants keep u γ g n (restrict_val ty ρ))
Proof
  strip_tac
  >> `MEM n (MAP FST (consts_of_upd u))` by (simp[MEM_MAP] >> metis_tac[FST])
  >> simp[mixed_constants_def] >> IF_CASES_TAC >> simp[]
  >> gvs[step_env_def]
  >> `theory_ok (thyof (u::small)) ∧ theory_ok (thyof dst)`
    by metis_tac[aligned_extends, extends_theory_ok, init_theory_ok, updates_theory_ok, choice_ok]
  >> mp_tac (Q.INST [`ε` |-> `mixed_types T u δ f`, `κ` |-> `mixed_constants T u γ g`,
                    `ρ` |-> `restrict_val ty ρ`] keep_constant_ok)
  >> simp[restrict_val_idem, typesem_restrict_val, mixed_retains]
  >> disch_then irule >> gen_tac
  >> `rep_ok (thyof dst) (restrict_val ty ρ x)`
    by (rw[restrict_val_def] >> simp[rep_ok_bool])
  >> fs[ordinary_def, plain_rep_def, rep_ok_def]
QED

Theorem mixed_closed:
  step_env keep u ctxt small dst δ γ ∧
  (∀n ty ρ. MEM (n,ty) (consts_of_upd u) ∧ admitted (thyof dst) ρ ⇒ dbclosed (g n ρ)) ⇒
  closed_ops (sigof (u::ctxt)) (thyof dst) (mixed_constants keep u γ g)
Proof
  strip_tac
  >> qpat_x_assum `step_env _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [step_env_def])
  >> irule closed_ops_step >> conj_tac
  >- (
    rpt strip_tac >> drule_all_then strip_assume_tac keep_literal
    >> `MEM n (MAP FST (consts_of_upd u))` by (simp[MEM_MAP] >> metis_tac[FST])
    >> simp[mixed_constants_def] >> IF_CASES_TAC
    >- simp[literal_def, dbclosed_def]
    >> metis_tac[])
  >> metis_tac[mixed_same]
QED

Theorem mixed_step:
  step_env keep u ctxt small dst δ γ ∧
  ε = mixed_types keep u δ f ∧ κ = mixed_constants keep u γ g ∧
  (∀n args. MEM (n,LENGTH args) (types_of_upd u) ∧ EVERY (rep_ok (thyof dst)) args ⇒
            rep_ok (thyof dst) (f n args)) ∧
  (∀n ty ρ. MEM (n,ty) (consts_of_upd u) ∧ admitted (thyof dst) ρ ⇒
    dbclosed (g n ρ) ∧
    (¬(keep ∧ ordinary (restrict_val ty ρ)) ⇒
     represents (thyof dst) (typesem ε ρ ty) (g n (restrict_val ty ρ)))) ∧
  (∀ρ v p. admitted (thyof dst) ρ ∧ db_env (sigof (u::ctxt)) (thyof dst) (typesem ε ρ) v ∧
           MEM p (axioms_of_upd u) ∧
           rep_signature (sigof (u::ctxt)) (thyof dst) (typesem ε ρ)
             (const_rep (sigof (u::ctxt)) (typesem ε ρ) κ) ∧
           ¬(keep ∧ ∀x. MEM x (tvars p) ⇒ SND (ρ x) = NONE) ⇒
           dbproves (thyof dst) {} (rep_term (sigof (u::ctxt)) ε κ ρ v p)) ⇒
  step_result keep u ctxt small dst δ γ ε κ
Proof
  strip_tac
  >> qpat_assum `step_env _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [step_env_def])
  >> `same_ops (sigof ctxt) δ γ ε κ` by metis_tac[mixed_same]
  >> sg `keep ⇒ retains (sigof (u::small)) ε κ`
  >- (strip_tac >> PURE_ASM_REWRITE_TAC [] >> irule mixed_retains >> simp[])
  >> PURE_REWRITE_TAC [step_result_def] >> reverse conj_tac
  >- metis_tac[mixed_closed]
  >> irule rep_model_step >> rpt conj_tac
  >- (
    rpt strip_tac
    >> reverse (Cases_on `keep ∧ ∀x. MEM x (tvars p) ⇒ SND (ρ x) = NONE`)
    >- (first_assum irule >> metis_tac[])
    >> irule keep_axiom
    >> `∀x. MEM x (tvars p) ⇒ plain_rep (thyof dst) (ρ x)`
      by (fs[plain_rep_def, rep_ok_def])
    >> metis_tac[aligned_keep])
  >- (rpt strip_tac >> metis_tac[mixed_type_ok])
  >- (rpt strip_tac >> metis_tac[mixed_constant_ok])
  >- (first_assum ACCEPT_TAC)
  >> qexistsl_tac [`γ`,`δ`] >> metis_tac[]
QED

Theorem absent_const_subst:
  ∀t. ¬VFREE_IN (Var n ty) t ⇒ VSUBST [(Const n ty,Var n ty)] t = t
Proof
  Induct >> simp[VSUBST_thm, REV_ASSOCD] >> rw[] >> fs[VSUBST_NIL]
QED

Theorem const_def_props:
  ConstDef n t updates ctxt ⇒
  term_ok (sigof ctxt) t ∧ CLOSED t ∧
  axioms_of_upd (ConstDef n t) = [Const n (typeof t) === t] ∧
  set (tvars (Const n (typeof t) === t)) ⊆ set (tyvars (typeof t))
Proof
  strip_tac >> drule spec_witness >> simp[] >> strip_tac
  >> simp[conexts_of_upd_def, equation_def, VSUBST_thm, REV_ASSOCD]
  >> fs[CLOSED_def, absent_const_subst, tvars_def, tyvars_def, SUBSET_DEF,
        MEM_LIST_UNION, MEM_FOLDR_LIST_UNION]
  >> metis_tac[]
QED

Theorem translated_const_def:
  ConstDef n t updates ctxt ∧ theory_ok (thyof ctxt) ∧
  same_ops (sigof ctxt) δ γ δ κ ∧
  κ n (restrict_val (typeof t) ρ) =
    witness_value (sigof ctxt) δ γ t (restrict_val (typeof t) ρ) ∧
  u = ConstDef n t ∧
  db_env (sigof (u::ctxt)) dst (typesem δ ρ) v ∧
  rep_signature (sigof (u::ctxt)) dst (typesem δ ρ)
    (const_rep (sigof (u::ctxt)) (typesem δ ρ) κ) ⇒
  dbproves dst {} (rep_term (sigof (u::ctxt)) δ κ ρ v (Const n (typeof t) === t))
Proof
  strip_tac >> drule_then strip_assume_tac const_def_props
  >> drule_then strip_assume_tac update_submaps
  >> drule_all_then assume_tac updates_theory_ok
  >> irule translate_eq_refl >> reverse conj_tac
  >- (qexists_tac `sigof (u::ctxt)` >> metis_tac[update_axiom, MEM])
  >> `rep_term (sigof (u::ctxt)) δ κ ρ v t = rep_term (sigof ctxt) δ γ ρ v t`
    by metis_tac[same_ops_term, SND]
  >> pop_assum SUBST1_TAC
  >> `FLOOKUP (tmsof (sigof (u::ctxt))) n = SOME (typeof t)` by simp[FLOOKUP_UPDATE]
  >> drule_then (fn th => PURE_REWRITE_TAC [db_def, dbtrans_def, th]) const_rep_scheme
  >> simp[] >> irule witness_value_eq >> first_assum $ irule_at Any >> simp[]
QED

Theorem mixed_types_none:
  types_of_upd u = [] ⇒ mixed_types keep u δ f = δ
Proof
  simp[FUN_EQ_THM, mixed_types_def]
QED

Theorem restrict_ordinary:
  ordinary (restrict_val ty ρ) ⇔ ∀x. MEM x (tyvars ty) ⇒ SND (ρ x) = NONE
Proof
  simp[ordinary_def, restrict_val_def, COND_RAND, plain_def] >> metis_tac[]
QED

Theorem mixed_constdef:
  step_env keep (ConstDef n t) ctxt small dst δ γ ⇒
  step_result keep (ConstDef n t) ctxt small dst δ γ δ
    (mixed_constants keep (ConstDef n t) γ (λ_. witness_value (sigof ctxt) δ γ t))
Proof
  strip_tac
  >> qpat_assum `step_env _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [step_env_def])
  >> drule_then strip_assume_tac const_def_props
  >> irule mixed_step
  >> rpt conj_tac
  >- (
    rpt gen_tac >> strip_tac
    >> `p = (Const n (typeof t) === t)` by metis_tac[MEM]
    >> pop_assum SUBST_ALL_TAC >> irule translated_const_def
    >> PURE_ASM_REWRITE_TAC []
    >> `theory_ok (thyof ctxt)` by fs[rep_model_def]
    >> simp[] >> qexists_tac `γ` >> conj_tac
    >- (
      simp[mixed_constants_def] >> IF_CASES_TAC >> simp[]
      >> fs[restrict_ordinary, SUBSET_DEF] >> metis_tac[])
    >> drule_then (fn th => mp_tac (SRULE [mixed_types_none] th)) mixed_same
    >> metis_tac[])
  >- (
    qexists_tac `λ_. witness_value (sigof ctxt) δ γ t` >> simp[] >> gen_tac
    >> strip_tac >> conj_tac
    >- (simp[witness_value_def] >> metis_tac[closed_rep_term, rep_model_def, FST])
    >> strip_tac >> irule witness_value_ok >> first_assum $ irule_at Any >> metis_tac[MEM])
  >- (simp[mixed_types_none])
  >> first_assum ACCEPT_TAC
QED

Theorem mixed_newtype:
  step_env keep (NewType n ar) ctxt small dst δ γ ⇒
  step_result keep (NewType n ar) ctxt small dst δ γ
    (mixed_types keep (NewType n ar) δ (λ_ _. plain Bool)) γ
Proof
  strip_tac >> irule mixed_step >> simp[conexts_of_upd_def]
  >> conj_tac
  >- (qexists_tac `γ` >> simp[FUN_EQ_THM, mixed_constants_def])
  >> qexists_tac `λ_ _. plain Bool` >> simp[] >> fs[step_env_def]
  >> metis_tac[rep_ok_bool, choice_ok]
QED

Overload sel_ty[local] = ``λa. Fun (Fun a Bool) a``

Overload sel_rep[local] = ``λa. arrow (arrow a (plain Bool)) a``

Definition rep_select_def:
  rep_select a = project (sel_rep a) (dbselect (carrier a))
End

Definition closed_dummy_def:
  closed_dummy a = project a (pick_value (carrier a) (dbtruefun (carrier a)))
End

Definition new_value_def:
  new_value δ ty (ρ:rep_val) =
    if ty = sel_ty (Tyvar «A») then rep_select (ρ «A»)
    else closed_dummy (typesem δ ρ ty)
End

Theorem rep_select_ok:
  choice_theory dst ∧ rep_ok dst a ⇒
  represents dst (sel_rep a) (rep_select a) ∧ dbclosed (rep_select a)
Proof
  strip_tac >> imp_res_tac rep_ok_types >> simp[rep_select_def]
  >> `rep_ok dst (sel_rep a)` by simp[rep_ok_arrow, rep_ok_bool]
  >> conj_tac
  >- (
    irule (cj 1 rep_ok_project) >> simp[arrow_carrier, project_plain]
    >> simp[dbtyped_select])
  >> irule closed_project >> simp[dbclosed_def] >> metis_tac[]
QED

Theorem closed_dummy_ok:
  choice_theory dst ∧ rep_ok dst a ⇒
  represents dst a (closed_dummy a) ∧ dbclosed (closed_dummy a)
Proof
  strip_tac >> imp_res_tac rep_ok_types >> imp_res_tac choice_typed
  >> simp[closed_dummy_def] >> conj_tac
  >- (
    irule (cj 1 rep_ok_project) >> simp[]
    >> irule dbtyped_apply >> qexists_tac `Fun (carrier a) Bool`
    >> simp[dbtyped_select, dbtruefun_lam, dbtyped_lam])
  >> irule closed_project >> simp[dbclosed_def] >> metis_tac[]
QED

Theorem new_value_ok:
  choice_theory dst ∧ rep_types (rep_ok dst) s dst δ ∧ type_ok (tysof s) ty ∧
  admitted dst ρ ⇒
  dbclosed (new_value δ ty ρ) ∧
  represents dst (typesem δ ρ ty) (new_value δ ty (restrict_val ty ρ))
Proof
  strip_tac >> `rep_ok dst (typesem δ ρ ty)` by metis_tac[rep_types_typesem]
  >> simp[new_value_def, typesem_restrict_val] >> IF_CASES_TAC
  >- (
    fs[rep_types_def, typesem_def, restrict_val_def, tyvars_def, MEM_FOLDR_LIST_UNION]
    >> metis_tac[rep_select_ok])
  >> metis_tac[closed_dummy_ok]
QED

Theorem mixed_newconst:
  step_env keep (NewConst n ty) ctxt small dst δ γ ⇒
  step_result keep (NewConst n ty) ctxt small dst δ γ δ
    (mixed_constants keep (NewConst n ty) γ (λ_. new_value δ ty))
Proof
  strip_tac >> irule mixed_step >> simp[conexts_of_upd_def, mixed_types_none]
  >> qexists_tac `λ_. new_value δ ty` >> simp[]
  >> fs[step_env_def, rep_model_def, updates_cases]
  >> metis_tac[new_value_ok, FST]
QED

Theorem mixed_select:
  mixed_constants T (NewConst «@» (sel_ty (Tyvar «A»))) γ
    (λ_. new_value δ (sel_ty (Tyvar «A»))) «@» ρ = rep_select (ρ «A»)
Proof
  simp[mixed_constants_def, keep_constants_def, new_value_def]
  >> IF_CASES_TAC >> simp[] >> fs[ordinary_def]
  >> simp[literal_def, typesem_def, rep_select_def, project_def, arrow_def, plain_def]
QED

(* Interpreting a type definition. The sorted parameter list determines the
   parent representation and the defining predicate. *)

Overload params[local] = ``λp. MAP implode (STRING_SORT (MAP explode (tvars p)))``

Overload sub_ty[local] = ``λn p. Tyapp n (MAP Tyvar (params p))``

Overload parent_ty[local] = ``λp. domain (typeof p)``

Theorem params_mem:
  MEM x (params p) ⇔ MEM x (tvars p)
Proof
  simp[Once (GSYM LIST_TO_SET), set_MAP_implode_STRING_SORT_MAP_explode]
QED

Theorem sub_ty_mem:
  MEM x (tyvars (sub_ty n p)) ⇔ MEM x (tvars p)
Proof
  simp[tyvars_def, MEM_FOLDR_LIST_UNION, MEM_MAP, PULL_EXISTS, params_mem]
QED

Overload sub_value[local] = ``λs δ γ p ρ.
  sub_rep (typesem δ ρ (parent_ty p)) (witness_value s δ γ p ρ)``

Definition sub_op_def:
  sub_op dst s δ γ p n args =
    if ∃ρ. admitted dst ρ ∧ MAP ρ (params p) = args then
      sub_value s δ γ p (@ρ. admitted dst ρ ∧ MAP ρ (params p) = args)
    else plain Bool
End

Definition sub_cast_def:
  sub_cast s δ γ p abs sym ρ =
    let a = typesem δ ρ (parent_ty p);
        b = sub_value s δ γ p ρ
    in if sym = abs then dbcast a b else dbcast b a
End

Theorem sub_values_agree:
  TypeDefn n p abs rep updates ctxt ∧ (∀x. MEM x (tvars p) ⇒ ρ x = σ x) ⇒
  typesem δ ρ (parent_ty p) = typesem δ σ (parent_ty p) ∧
  witness_value (sigof ctxt) δ γ p ρ = witness_value (sigof ctxt) δ γ p σ
Proof
  strip_tac >> drule_then strip_assume_tac sub_pred_properties
  >> conj_tac
  >- (irule typesem_tyvars >> fs[SUBSET_DEF])
  >> PURE_REWRITE_TAC [witness_value_def]
  >> irule EQ_TRANS
  >> qexists_tac `rep_term (sigof ctxt) δ γ σ (var_env (typesem δ ρ)) p`
  >> conj_tac
  >- (irule rep_term_tyvars >> simp[])
  >> irule translate_closed >> metis_tac[term_ok_welltyped]
QED

Theorem sub_op_args:
  TypeDefn n p abs rep updates ctxt ∧ admitted dst ρ ⇒
  sub_op dst (sigof ctxt) δ γ p n (MAP ρ (params p)) = sub_value (sigof ctxt) δ γ p ρ
Proof
  strip_tac >> simp[sub_op_def] >> IF_CASES_TAC
  >- (
    SELECT_ELIM_TAC >> simp[] >> gen_tac >> simp[MAP_EQ_f, params_mem]
    >> strip_tac >> drule_all_then strip_assume_tac sub_values_agree >> simp[])
  >> metis_tac[]
QED

Theorem sub_op_ok:
  TypeDefn n p abs rep updates ctxt ∧ full_model (thyof ctxt) dst δ γ ∧
  closed_ops (sigof ctxt) dst γ ∧ choice_theory dst ⇒
  rep_ok dst (sub_op dst (sigof ctxt) δ γ p n args)
Proof
  strip_tac >> drule_then strip_assume_tac choice_ok
  >> simp[sub_op_def] >> IF_CASES_TAC >> simp[rep_ok_plain]
  >> SELECT_ELIM_TAC >> simp[] >> gen_tac >> strip_tac
  >> irule sub_rep_ok >> drule_all sub_model_inhabited >> simp[]
QED

Overload sub_types[local] = ``λkeep n p abs rep ctxt dst δ γ.
  mixed_types keep (TypeDefn n p abs rep) δ (sub_op dst (sigof ctxt) δ γ p)``

Overload sub_constants[local] = ``λkeep n p abs rep ctxt δ γ.
  mixed_constants keep (TypeDefn n p abs rep) γ (sub_cast (sigof ctxt) δ γ p abs)``

Theorem sub_types_eq:
  TypeDefn n p abs rep updates ctxt ∧ full_model (thyof ctxt) dst δ γ ∧
  admitted dst ρ ∧ ¬(keep ∧ ∀x. MEM x (tvars p) ⇒ SND (ρ x) = NONE) ∧
  ε = sub_types keep n p abs rep ctxt dst δ γ ⇒
  typesem ε ρ (parent_ty p) = typesem δ ρ (parent_ty p) ∧
  typesem ε ρ (sub_ty n p) = sub_value (sigof ctxt) δ γ p ρ ∧
  ∀a b. typesem ε ρ (Fun a b) = arrow (typesem ε ρ a) (typesem ε ρ b)
Proof
  strip_tac
  >> `same_ops (sigof ctxt) δ γ ε (sub_constants keep n p abs rep ctxt δ γ)`
    by metis_tac[mixed_same]
  >> `is_std_sig (sigof ctxt) ∧ ∀a b. δ «fun» [a;b] = arrow a b`
    by fs[rep_model_def, rep_types_def]
  >> drule_all_then strip_assume_tac same_ops_std
  >> rpt conj_tac
  >- (metis_tac[same_ops_typesem, sub_pred_properties, FST])
  >- (
    mp_tac sub_op_args
    >> simp[typesem_def, MAP_MAP_o, combinTheory.o_DEF, mixed_types_def,
            EVERY_MAP, EVERY_MEM, MEM_MAP, PULL_EXISTS])
  >> qpat_x_assum `ε = _` kall_tac >> simp[typesem_def]
QED

Theorem sub_cast_restrict:
  TypeDefn n p abs rep updates ctxt ∧ MEM (sym,ty) (consts_of_upd (TypeDefn n p abs rep)) ⇒
  sub_cast (sigof ctxt) δ γ p abs sym (restrict_val ty ρ) =
  sub_cast (sigof ctxt) δ γ p abs sym ρ ∧
  (ordinary (restrict_val ty ρ) ⇔ ∀x. MEM x (tvars p) ⇒ SND (ρ x) = NONE)
Proof
  strip_tac
  >> `∀x. MEM x (tyvars ty) ⇔ MEM x (tvars p)` by (
    drule_then (assume_tac o cj 5) sub_pred_properties
    >> fs[SUBSET_DEF] >> gvs[Once tyvars_def, MEM_LIST_UNION, sub_ty_mem] >> metis_tac[])
  >> simp[restrict_ordinary, sub_cast_def]
  >> mp_tac (Q.INST [`ρ` |-> `restrict_val ty ρ`, `σ` |-> `ρ`] sub_values_agree)
  >> simp[restrict_val_def]
QED

Theorem sub_cast_ok:
  TypeDefn n p abs rep updates ctxt ∧ full_model (thyof ctxt) dst δ γ ∧
  closed_ops (sigof ctxt) dst γ ∧ choice_theory dst ∧
  MEM (sym,ty) (consts_of_upd (TypeDefn n p abs rep)) ∧ admitted dst ρ ⇒
  dbclosed (sub_cast (sigof ctxt) δ γ p abs sym ρ) ∧
  (¬(keep ∧ ordinary (restrict_val ty ρ)) ⇒
   represents dst (typesem (sub_types keep n p abs rep ctxt dst δ γ) ρ ty)
     (sub_cast (sigof ctxt) δ γ p abs sym (restrict_val ty ρ)))
Proof
  strip_tac >> drule_all_then assume_tac sub_model_inhabited
  >> `rep_ok dst (typesem δ ρ (parent_ty p))` by fs[sub_inhabited_def]
  >> `abs ≠ rep` by fs[updates_cases]
  >> mp_tac sub_cast_restrict >> impl_tac >- simp[]
  >> disch_then (fn th => PURE_REWRITE_TAC [th]) >> conj_tac
  >- (
    simp[sub_cast_def] >> IF_CASES_TAC
    >> irule (cj 2 dbcast_ok)
    >> simp[sub_rep_carrier] >> qexists_tac `dst` >> simp[sub_rep_ok])
  >> strip_tac
  >> mp_tac (Q.INST [`ε` |-> `sub_types keep n p abs rep ctxt dst δ γ`] sub_types_eq)
  >> impl_tac >- (rpt conj_tac >> simp[] >> metis_tac[])
  >> strip_tac >> gvs[sub_cast_def]
  >> irule (cj 1 dbcast_ok) >> simp[sub_rep_ok, sub_rep_carrier]
QED

Theorem translate_eq_intro:
  rep_signature src dst d k ∧ db_env src dst d v ∧ term_ok src (l === r) ∧
  dbproves dst {} (dbeq (carrier (d (typeof r))) (translate_term d k v l)
                                                     (translate_term d k v r)) ⇒
  dbproves dst {} (translate_term d k v (l === r))
Proof
  strip_tac >> drule_all_then assume_tac translate_rep_eq
  >> `is_std_sig src` by fs[rep_signature_def]
  >> `typeof r = typeof l` by fs[term_ok_equation]
  >> metis_tac[dbproves_eq_mp, dbproves_sym]
QED

Theorem sub_equations:
  rep_signature s dst d k ∧ db_env s dst d v ∧
  MEM q (axioms_of_upd (TypeDefn n p abs rep)) ∧ term_ok s q ∧
  a = d (parent_ty p) ∧ b = d (sub_ty n p) ∧
  k abs (Fun (parent_ty p) (sub_ty n p)) = dbcast a b ∧
  k rep (Fun (sub_ty n p) (parent_ty p)) = dbcast b a ∧
  sub_inhabited dst a (translate_term d k v p) ∧
  b = sub_rep a (translate_term d k v p) ⇒
  dbproves dst {} (translate_term d k v q)
Proof
  strip_tac
  >> `is_std_sig s ∧ d Bool = plain Bool` by fs[rep_signature_def]
  >> qpat_x_assum `MEM q _` (strip_assume_tac o SRULE [conexts_of_upd_def, LET_THM])
  >> qpat_x_assum `q = _` SUBST_ALL_TAC
  >> irule translate_eq_intro
  >> first_assum $ irule_at Any >> PURE_ASM_REWRITE_TAC []
  >> qpat_x_assum `a = d _` (assume_tac o SYM)
  >> qpat_x_assum `b = d _` (assume_tac o SYM)
  >> qpat_x_assum `term_ok s (_ === _)` mp_tac
  >> simp[Once term_ok_equation, Excl "db_def"] >> strip_tac
  >> qpat_x_assum `db_env _ _ _ _`
       (fn th => assume_tac th >> assume_tac (REWRITE_RULE [db_env_def] th))
  >- (
    simp[dbtrans_def] >> irule sub_rep_abs_rep
    >> fs[term_ok_def] >> metis_tac[])
  >> drule_all_then assume_tac translate_rep_eq
  >> `codomain (typeof p) = Bool` by metis_tac[typeof_equation, term_ok_welltyped]
  >> simp[plain_def, dbtrans_def] >> irule dbproves_trans
  >> first_assum (irule_at (Pos last) o MATCH_MP dbproves_sym)
  >> simp[dbtrans_def] >> irule sub_rep_rep_abs >> fs[term_ok_def] >> metis_tac[]
QED

Theorem sub_equation_vars:
  TypeDefn n p abs rep updates ctxt ∧ MEM q (axioms_of_upd (TypeDefn n p abs rep)) ⇒
  ∀x. MEM x (tvars q) ⇒ MEM x (tvars p)
Proof
  strip_tac >> drule_then strip_assume_tac sub_pred_properties
  >> qabbrev_tac `a = parent_ty p`
  >> gvs[conexts_of_upd_def, equation_def, tvars_def, tyvars_def, MEM_LIST_UNION,
         MEM_FOLDR_LIST_UNION, MEM_MAP, PULL_EXISTS, SUBSET_DEF]
  >> metis_tac[]
QED

Theorem sub_constants_eq:
  TypeDefn n p abs rep updates ctxt ∧ u = TypeDefn n p abs rep ∧
  ¬(keep ∧ ∀x. MEM x (tvars p) ⇒ SND (ρ x) = NONE) ∧
  MEM (sym,ty) (consts_of_upd u) ⇒
  const_rep (sigof (u::ctxt)) (typesem ε ρ) (sub_constants keep n p abs rep ctxt δ γ) sym ty =
  sub_cast (sigof ctxt) δ γ p abs sym ρ
Proof
  strip_tac >> qpat_x_assum `u = _` SUBST_ALL_TAC
  >> `abs ≠ rep` by fs[updates_cases]
  >> `FLOOKUP (tmsof (sigof (TypeDefn n p abs rep::ctxt))) sym = SOME ty`
    by (gvs[FLOOKUP_UPDATE])
  >> drule_then (fn th => PURE_REWRITE_TAC [th]) const_rep_scheme
  >> mp_tac sub_cast_restrict >> simp[] >> strip_tac
  >> simp[mixed_constants_def] >> gvs[] >> metis_tac[]
QED

Theorem translated_type_def:
  u = TypeDefn n p abs rep ∧ u updates ctxt ∧ full_model (thyof ctxt) dst δ γ ∧
  closed_ops (sigof ctxt) dst γ ∧ choice_theory dst ∧
  ε = sub_types keep n p abs rep ctxt dst δ γ ∧
  κ = sub_constants keep n p abs rep ctxt δ γ ∧
  admitted dst ρ ∧ db_env (sigof (u::ctxt)) dst (typesem ε ρ) v ∧
  MEM q (axioms_of_upd u) ∧
  rep_signature (sigof (u::ctxt)) dst (typesem ε ρ)
    (const_rep (sigof (u::ctxt)) (typesem ε ρ) κ) ∧
  ¬(keep ∧ ∀x. MEM x (tvars q) ⇒ SND (ρ x) = NONE) ⇒
  dbproves dst {} (rep_term (sigof (u::ctxt)) ε κ ρ v q)
Proof
  strip_tac >> qpat_x_assum `u = _` SUBST_ALL_TAC
  >> `abs ≠ rep` by fs[updates_cases]
  >> `¬(keep ∧ ∀x. MEM x (tvars p) ⇒ SND (ρ x) = NONE)`
    by metis_tac[sub_equation_vars]
  >> drule_all_then strip_assume_tac sub_types_eq
  >> drule_all_then assume_tac sub_model_inhabited
  >> `theory_ok (thyof ctxt)` by fs[rep_model_def]
  >> drule_all_then assume_tac updates_theory_ok
  >> drule_all_then strip_assume_tac update_axiom
  >> `same_ops (sigof ctxt) δ γ ε κ` by metis_tac[mixed_same]
  >> drule_then strip_assume_tac update_submaps
  >> drule_then (strip_assume_tac o cj 1) sub_pred_properties
  >> `CLOSED p` by metis_tac[sub_pred_properties]
  >> `rep_term (sigof (TypeDefn n p abs rep::ctxt)) ε κ ρ v p =
      witness_value (sigof ctxt) δ γ p ρ`
    by (
      PURE_REWRITE_TAC [witness_value_def]
      >> irule EQ_TRANS >> qexists_tac `rep_term (sigof ctxt) δ γ ρ v p`
      >> conj_tac >- metis_tac[same_ops_term, SND]
      >> irule translate_closed >> metis_tac[term_ok_welltyped])
  >> irule sub_equations >> first_assum $ irule_at Any
  >> qpat_assum `MEM q _` (irule_at Any)
  >> qexistsl_tac [`sub_value (sigof ctxt) δ γ p ρ`,`typesem δ ρ (parent_ty p)`]
  >> qpat_x_assum `ε = _` kall_tac
  >> qpat_x_assum `κ = _` SUBST_ALL_TAC
  >> PURE_ASM_REWRITE_TAC []
  >> `∀sym ty. MEM (sym,ty) (consts_of_upd (TypeDefn n p abs rep)) ⇒
        const_rep (sigof (TypeDefn n p abs rep::ctxt)) (typesem ε ρ)
          (sub_constants keep n p abs rep ctxt δ γ) sym ty =
        sub_cast (sigof ctxt) δ γ p abs sym ρ`
    by metis_tac[sub_constants_eq]
  >> simp[sub_cast_def]
QED

Theorem mixed_typedef:
  step_env keep (TypeDefn n p abs rep) ctxt small dst δ γ ⇒
  step_result keep (TypeDefn n p abs rep) ctxt small dst δ γ
    (sub_types keep n p abs rep ctxt (thyof dst) δ γ)
    (sub_constants keep n p abs rep ctxt δ γ)
Proof
  strip_tac
  >> qpat_assum `step_env _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [step_env_def])
  >> irule mixed_step >> rpt conj_tac
  >- (
    rpt gen_tac >> strip_tac >> irule translated_type_def
    >> qpat_assum `MEM _ _` (irule_at Any)
    >> first_assum $ irule_at Any >> first_assum $ irule_at Any
    >> metis_tac[])
  >- (
    qexists_tac `sub_cast (sigof ctxt) δ γ p abs`
    >> metis_tac[sub_cast_ok])
  >- (
    qexists_tac `sub_op (thyof dst) (sigof ctxt) δ γ p` >> simp[]
    >> metis_tac[sub_op_ok])
  >> first_assum ACCEPT_TAC
QED

(* The eta and choice axioms hold in the interpretation. Extensionality on a
   projected type needs agreement only on represented arguments. *)

Theorem rep_apply:
  rep_ok thy a ∧ rep_ok thy b ∧ represents thy (arrow a b) f ∧
  dbtyped (sigof thy) x (carrier a) ⇒
  dbproves thy {} (dbeq (carrier b) (dbComb f x) (dbComb f (project a x)))
Proof
  strip_tac >> imp_res_tac represents_typed >> fs[arrow_carrier]
  >> drule_all_then assume_tac project_arrow_apply
  >> drule_all_then strip_assume_tac rep_ok_project
  >> drule_all_then assume_tac represents_comb
  >> fs[represents_def, arrow_carrier, arrow_map_def]
  >> irule dbproves_trans
  >> qexists_tac `dbComb (project (arrow a b) f) x`
  >> conj_tac
  >- (
    irule dbproves_comb >> qexists_tac `carrier a`
    >> imp_res_tac rep_ok_types >> simp[dbproves_refl, dbproves_sym])
  >> metis_tac[dbproves_trans]
QED

Theorem rep_ext:
  choice_theory thy ∧ rep_ok thy a ∧ rep_ok thy b ∧
  represents thy (arrow a b) f ∧ represents thy (arrow a b) g ∧
  (∀x. represents thy a x ⇒ dbproves thy {} (dbeq (carrier b) (dbComb f x) (dbComb g x))) ⇒
  dbproves thy {} (dbeq (Fun (carrier a) (carrier b)) f g)
Proof
  strip_tac >> imp_res_tac represents_typed >> fs[arrow_carrier]
  >> irule dbproves_ext >> simp[] >> rpt strip_tac
  >> drule_all_then strip_assume_tac rep_ok_project
  >> irule dbproves_trans >> qexists_tac `dbComb f (project a x)` >> simp[rep_apply]
  >> irule dbproves_trans >> qexists_tac `dbComb g (project a x)` >> simp[]
  >> irule dbproves_sym >> simp[rep_apply]
QED

Theorem rep_beta:
  rep_signature s dst d k ∧ db_env s dst d v ∧
  type_ok (tysof s) a ∧ term_ok s t ∧ represents dst (d a) u ⇒
  dbproves dst {} (dbeq (carrier (d (typeof t)))
    (dbComb (translate_term d k v (Abs (Var x a) t)) u)
    (translate_term d k (((x,a) =+ u) v) t))
Proof
  strip_tac
  >> qabbrev_tac `w = ((x,a) =+ u) v`
  >> `db_env s dst d w ∧ w (x,a) = u`
    by simp[Abbr`w`, db_env_update, combinTheory.APPLY_UPDATE_THM]
  >> `translate_term d k w (Abs (Var x a) t) = translate_term d k v (Abs (Var x a) t)`
    by (
      unabbrev_all_tac >> irule translate_not_free
      >> imp_res_tac term_ok_welltyped >> simp[WELLTYPED_CLAUSES])
  >> qpat_x_assum `Abbrev _` kall_tac
  >> qpat_x_assum `_ = translate_term _ _ _ _` (SUBST1_TAC o SYM)
  >> qpat_x_assum `w _ = _` (SUBST_ALL_TAC o SYM)
  >> irule translate_beta
  >> drule_then assume_tac rep_signature_typed
  >> drule_then assume_tac translate_typed >> imp_res_tac db_env_typed
  >> fs[represents_def, typed_map_def]
  >> qpat_x_assum `∀a. type_ok _ _ ⇒ _` (drule_then strip_assume_tac)
  >> simp[dbtyped_var, typed_env_update]
  >> qspecl_then [`carrier (d a)`,`{translate_term d k w t}`] mp_tac db_fresh
  >> simp[]
QED

Theorem rep_truefun:
  choice_theory thy ∧ rep_ok thy a ∧ represents thy (arrow a (plain Bool)) f ∧
  (∀x. represents thy a x ⇒ dbproves thy {} (dbComb f x)) ⇒
  dbproves thy {} (dbeq (Fun (carrier a) Bool) f (dbtruefun (carrier a)))
Proof
  strip_tac >> imp_res_tac choice_ok
  >> `rep_ok thy (plain Bool)` by simp[rep_ok_plain]
  >> imp_res_tac represents_typed
  >> irule dbpred_true >> simp[] >> qexists_tac `λx. dbComb f (project a x)`
  >> fs[dbpred_def, arrow_carrier, plain_def]
  >> conj_tac
  >- metis_tac[rep_ok_project]
  >> rpt strip_tac >> drule_all rep_apply >> simp[plain_def]
QED

Overload all_ty[local] = ``λa. Fun (Fun a Bool) Bool``

Definition quantifies_def:
  quantifies dst a c ⇔
    ∀f. represents dst (arrow a (plain Bool)) f ∧
        (∀x. represents dst a x ⇒ dbproves dst {} (dbComb f x)) ⇒
        dbproves dst {} (dbComb c f)
End

Overload va[local] = ``Tyvar «A»``

Overload body[local] = ``Var «P» (Fun va Bool) === Abs (Var «x» va) True``

Overload all_eq[local] = ``Const «!» (all_ty (Tyvar «A»)) === ForallDef``

Theorem rep_forall_body:
  choice_theory dst ∧ rep_signature s dst d k ∧ db_env s dst d v ∧
  term_ok s body ∧ k «T» Bool = truth ∧
  represents dst (arrow (d va) (plain Bool)) f ∧
  (∀x. represents dst (d va) x ⇒ dbproves dst {} (dbComb f x)) ⇒
  dbproves dst {} (translate_term d k (((«P»,Fun va Bool) =+ f) v) body)
Proof
  strip_tac
  >> `rep_ok dst (d va) ∧ d (Fun va Bool) = arrow (d va) (plain Bool)`
    by fs[rep_signature_def, type_ok_def]
  >> drule_all_then assume_tac rep_truefun
  >> irule translate_eq_intro >> first_assum $ irule_at Any
  >> simp[dbtrans_def, combinTheory.APPLY_UPDATE_THM, arrow_carrier, plain_def]
  >> irule db_env_update >> simp[]
QED

Theorem quantifies_defn:
  choice_theory dst ∧ rep_signature s dst d k ∧ db_env s dst d v ∧
  term_ok s all_eq ∧ k «T» Bool = truth ∧
  dbproves dst {} (translate_term d k v all_eq) ⇒
  quantifies dst (d va) (k «!» (all_ty va))
Proof
  strip_tac >> simp[quantifies_def] >> gen_tac >> strip_tac
  >> `is_std_sig s ∧ d Bool = plain Bool ∧ (∀a b. d (Fun a b) = arrow (d a) (d b))`
    by fs[rep_signature_def]
  >> drule_all_then assume_tac translate_rep_eq
  >> `type_ok (tysof s) (Fun va Bool) ∧ term_ok s body` by (
    qpat_x_assum `term_ok s all_eq` mp_tac >> simp[Once term_ok_equation, ForallDef_def]
    >> simp[Once (cj 4 term_ok_def)])
  >> drule_all_then assume_tac rep_forall_body
  >> irule dbproves_eq_mp >> first_assum $ irule_at (Pos hd)
  >> irule dbproves_sym >> irule dbproves_trans
  >> qexists_tac `dbComb (translate_term d k v ForallDef) f`
  >> conj_tac
  >- (
    irule dbproves_comb >> qexists_tac `Fun (carrier (d va)) Bool`
    >> imp_res_tac represents_typed >> imp_res_tac choice_ok
    >> drule_all_then mp_tac dbproves_eq_mp
    >> fs[dbtrans_def, arrow_carrier, plain_def, dbproves_refl])
  >> `represents dst (d (Fun va Bool)) f` by simp[]
  >> `typeof body = Bool` by metis_tac[typeof_equation, term_ok_welltyped]
  >> drule_all_then (qspec_then `«P»` mp_tac) rep_beta
  >> simp[ForallDef_def, plain_def]
QED

Theorem translate_forall:
  rep_signature s dst d k ∧ db_env s dst d v ∧
  quantifies dst (d a) (k «!» (all_ty a)) ∧ term_ok s (Forall n a p) ∧
  (∀w. db_env s dst d w ⇒ dbproves dst {} (translate_term d k w p)) ⇒
  dbproves dst {} (translate_term d k v (Forall n a p))
Proof
  strip_tac
  >> `type_ok (tysof s) a ∧ term_ok s p ∧ typeof p = Bool`
    by fs[term_ok_def, WELLTYPED_CLAUSES]
  >> `term_ok s (Abs (Var n a) p)` by simp[term_ok_def]
  >> `d Bool = plain Bool ∧ (∀a b. d (Fun a b) = arrow (d a) (d b))`
    by fs[rep_signature_def]
  >> PURE_REWRITE_TAC [cj 3 db_def, cj 2 db_def, dbtrans_def]
  >> qpat_x_assum `quantifies _ _ _` (irule o REWRITE_RULE [quantifies_def])
  >> reverse conj_tac
  >- (
    drule_then (qspecl_then [`Abs (Var n a) p`,`v`] mp_tac) translate_rep
    >> simp[])
  >> qx_gen_tac `u` >> strip_tac
  >> irule dbproves_eq_mp
  >> qexists_tac `translate_term d k (((n,a) =+ u) v) p` >> conj_tac
  >- simp[db_env_update]
  >> irule dbproves_sym
  >> mp_tac (Q.INST [`x` |-> `n`,`t` |-> `p`] rep_beta)
  >> simp[plain_def]
QED

Theorem translate_eta:
  choice_theory dst ∧ rep_signature s dst d k ∧ db_env s dst d v ∧
  term_ok s (Abs (Var x a) (Comb (Var n (Fun a b)) (Var x a)) === Var n (Fun a b)) ∧
  x ≠ n ⇒
  dbproves dst {} (translate_term d k v
    (Abs (Var x a) (Comb (Var n (Fun a b)) (Var x a)) === Var n (Fun a b)))
Proof
  strip_tac
  >> `is_std_sig s ∧ d (Fun a b) = arrow (d a) (d b)` by fs[rep_signature_def]
  >> irule translate_eq_intro >> first_assum $ irule_at Any >> PURE_ASM_REWRITE_TAC []
  >> qpat_x_assum `term_ok s (_ === _)` mp_tac
  >> simp[term_ok_equation, arrow_carrier, Excl "db_def"] >> strip_tac
  >> `type_ok (tysof s) a ∧ type_ok (tysof s) b`
    by fs[term_ok_def, type_ok_def]
  >> `rep_ok dst (d a) ∧ rep_ok dst (d b)` by fs[rep_signature_def]
  >> drule_then assume_tac translate_rep
  >> irule rep_ext >> simp[Excl "db_def"]
  >> conj_tac
  >- (
    qx_gen_tac `u` >> strip_tac
    >> mp_tac (Q.INST [`t` |-> `Comb (Var n (Fun a b)) (Var x a)`] rep_beta)
    >> `term_ok s (Comb (Var n (Fun a b)) (Var x a))` by fs[term_ok_def]
    >> simp[dbtrans_def, combinTheory.APPLY_UPDATE_THM])
  >> reverse conj_tac
  >- (first_x_assum (qspecl_then [`Var n (Fun a b)`,`v`] mp_tac) >> simp[])
  >> first_x_assum (qspecl_then [`Abs (Var x a) (Comb (Var n (Fun a b)) (Var x a))`,`v`] mp_tac)
  >> simp[]
QED

Theorem translate_eta_prop:
  choice_theory dst ∧ rep_signature s dst d k ∧ db_env s dst d v ∧ term_ok s eta_prop ∧
  (∀a. type_ok (tysof s) a ⇒ quantifies dst (d a) (k «!» (all_ty a))) ⇒
  dbproves dst {} (translate_term d k v eta_prop)
Proof
  strip_tac >> fs[eta_prop_def, Excl "db_def"]
  >> `is_std_sig s` by fs[rep_signature_def]
  >> irule translate_forall >> qpat_assum `rep_signature _ _ _ _` (irule_at Any)
  >> simp[term_ok_clauses, Excl "db_def"] >> rpt strip_tac
  >> irule translate_eta >> qpat_assum `rep_signature _ _ _ _` (irule_at Any) >> fs[term_ok_def]
QED

Theorem rep_select_eq:
  choice_theory thy ∧ rep_ok thy a ∧ represents thy (arrow a (plain Bool)) p ⇒
  dbproves thy {} (dbeq Bool (dbComb p (pick_value (carrier a) p))
                             (dbComb p (dbComb (rep_select a) p)))
Proof
  strip_tac >> imp_res_tac rep_ok_types >> imp_res_tac choice_ok
  >> `rep_ok thy (plain Bool)` by simp[rep_ok_plain]
  >> `dbtyped (sigof thy) p (Fun (carrier a) Bool)`
    by (imp_res_tac represents_typed >> fs[arrow_carrier, plain_def])
  >> `dbtyped (sigof thy) (dbselect (carrier a)) (sel_ty (carrier a))`
    by simp[dbtyped_select]
  >> `dbtyped (sigof thy) (pick_value (carrier a) p) (carrier a)`
    by metis_tac[dbtyped_apply]
  >> irule dbproves_trans >> qexists_tac `dbComb p (project a (pick_value (carrier a) p))`
  >> conj_tac
  >- (drule_all rep_apply >> simp[plain_def])
  >> irule dbproves_arg >> simp[] >> qexists_tac `carrier a` >> simp[] >> irule dbproves_sym
  >> simp[rep_select_def] >> irule project_arrow_value
  >> simp[rep_ok_arrow, arrow_carrier, plain_def]
QED

Theorem rep_select_imp:
  choice_theory thy ∧ rep_ok thy a ∧ represents thy (arrow a (plain Bool)) p ∧
  represents thy a x ⇒
  dbproves thy {} (dbimp (dbComb p x) (dbComb p (dbComb (rep_select a) p)))
Proof
  strip_tac >> imp_res_tac choice_ok >> imp_res_tac choice_typed
  >> drule_all_then assume_tac rep_select_eq >> imp_res_tac represents_typed
  >> fs[arrow_carrier, plain_def] >> drule_all_then assume_tac dbproves_select_imp
  >> irule dbproves_eq_mp >> first_assum $ irule_at (Pos hd)
  >> irule dbproves_arg >> first_assum $ irule_at Any >> simp[]
  >> metis_tac[dbtyped_apply]
QED

Theorem translate_select_prop:
  choice_theory dst ∧ rep_signature s dst d k ∧ db_env s dst d v ∧ term_ok s select_prop ∧
  (∀a. type_ok (tysof s) a ⇒ quantifies dst (d a) (k «!» (all_ty a))) ∧
  k «@» (sel_ty va) = rep_select (d va) ∧ k «==>» boolop = implication ⇒
  dbproves dst {} (translate_term d k v select_prop)
Proof
  strip_tac >> fs[select_prop_def, Excl "db_def"]
  >> `is_std_sig s` by fs[rep_signature_def]
  >> irule translate_forall >> qpat_assum `rep_signature _ _ _ _` (irule_at Any)
  >> simp[term_ok_clauses, Excl "db_def"] >> qx_gen_tac `w` >> strip_tac
  >> irule translate_forall >> qpat_assum `rep_signature _ _ _ _` (irule_at Any)
  >> simp[term_ok_clauses, Excl "db_def"] >> reverse conj_tac
  >- (fs[term_ok_clauses])
  >> qx_gen_tac `z` >> strip_tac
  >> simp[dbtrans_def] >> irule rep_select_imp
  >> qpat_x_assum `db_env _ _ _ z` (mp_tac o REWRITE_RULE [db_env_def])
  >> disch_then (fn th => mp_tac (Q.SPECL [`«P»`, `Fun va Bool`] th) >>
                            mp_tac (Q.SPECL [`«x»`, `va`] th))
  >> fs[rep_signature_def, term_ok_clauses]
QED

(* Conservativity when subtypes are removed. Freshness forces each basis
   constant used by an axiom to precede the axiom. *)

Overload select_upd[local] = ``NewConst «@» (sel_ty (Tyvar «A»))``

Definition basis_prefix_def:
  basis_prefix ctxt ⇔
    ∀u n. MEM u choice_basis ∧ MEM n (MAP FST (consts_of_upd u)) ∧
          n ∈ FDOM (tmsof ctxt) ⇒ MEM u ctxt
End

Theorem earlier_decl:
  full extends ctxt ∧ MEM n (MAP FST (consts_of_upd u)) ∧ n ∈ FDOM (tmsof ctxt) ∧
  MEM u full ⇒ MEM u ctxt
Proof
  strip_tac >> CCONTR_TAC
  >> mp_tac (Q.SPEC `λc. n ∈ FDOM (tmsof c) ∧ ¬MEM u c` extends_ind)
  >> impl_tac
  >- (
    rpt strip_tac >> drule_then (mp_tac o cj 1) updates_DISJOINT
    >> fs[IN_DISJOINT] >> metis_tac[])
  >> metis_tac[]
QED

Theorem basis_prefix_earlier:
  full extends ctxt ∧ basis_prefix full ⇒ basis_prefix ctxt
Proof
  strip_tac >> drule_then (assume_tac o cj 1) extends_sub
  >> drule_then (assume_tac o REWRITE_RULE [SUBSET_DEF]) SUBMAP_FDOM_SUBSET
  >> full_simp_tac std_ss [basis_prefix_def]
  >> rpt strip_tac >> irule earlier_decl
  >> metis_tac[]
QED

Theorem aligned_protected:
  ∀ctxt small. aligned may_drop ctxt small ⇒
    ∀u. MEM u choice_basis ∧ MEM u ctxt ⇒ MEM u small
Proof
  ho_match_mp_tac aligned_ind >> simp[] >> rpt strip_tac
  >> gvs[may_drop_def] >> Cases_on `u` >> fs[]
QED

Theorem decl_lookup:
  ctxt extends init_ctxt ∧ MEM u ctxt ∧ MEM (n,ty) (consts_of_upd u) ⇒
  FLOOKUP (tmsof ctxt) n = SOME ty
Proof
  strip_tac
  >> `ALL_DISTINCT (MAP FST (const_list ctxt))`
       by metis_tac[extends_ALL_DISTINCT, init_ALL_DISTINCT]
  >> `MEM (n,ty) (const_list ctxt)` by (simp[MEM_FLAT, MEM_MAP] >> metis_tac[])
  >> drule_all_then assume_tac ALOOKUP_ALL_DISTINCT_MEM >> simp[]
QED

Theorem basis_decl:
  basis_prefix ctxt ∧ MEM u choice_basis ∧ MEM (n,ty) (consts_of_upd u) ∧
  term_ok (sigof ctxt) (Const n a) ⇒ MEM u ctxt
Proof
  simp[basis_prefix_def, term_ok_def, FLOOKUP_DEF] >> rpt strip_tac
  >> first_x_assum irule >> simp[] >> qexists_tac `n` >> simp[]
  >> simp[MEM_MAP] >> metis_tac[FST]
QED

Theorem basis_literal:
  aligned may_drop ctxt small ∧ basis_prefix ctxt ∧ retains (sigof small) δ γ ∧
  MEM u choice_basis ∧ MEM (n,ty) (consts_of_upd u) ∧
  term_ok (sigof ctxt) (Const n ty) ∧ tyvars ty = [] ⇒
  const_rep (sigof ctxt) (typesem δ ρ) γ n ty = dbConst n (typesem Tyapp (λ_. Bool) ty)
Proof
  strip_tac >> drule_all_then assume_tac basis_decl
  >> drule_all_then assume_tac aligned_protected
  >> drule_then strip_assume_tac aligned_extends
  >> `FLOOKUP (tmsof (sigof ctxt)) n = SOME ty ∧ FLOOKUP (tmsof small) n = SOME ty`
    by metis_tac[decl_lookup, SND]
  >> `restrict_val ty ρ = plain o (λ_. Bool)`
    by simp[FUN_EQ_THM, restrict_val_def]
  >> drule_then (fn th => PURE_REWRITE_TAC [th]) const_rep_scheme
  >> fs[retains_def]
QED

Theorem basis_forall:
  theory_ok (thyof ctxt) ∧ basis_prefix ctxt ∧ term_ok (sigof ctxt) (Const «!» a) ⇒
  all_eq ∈ axsof ctxt ∧ term_ok (sigof ctxt) all_eq ∧
  term_ok (sigof ctxt) (Const «!» (all_ty va)) ∧ term_ok (sigof ctxt) True
Proof
  strip_tac
  >> `MEM (ConstDef «!» ForallDef) ctxt` by (
    irule basis_decl >> qpat_assum `term_ok _ _` (irule_at Any) >> simp[choice_basis_def])
  >> `MEM all_eq (axioms_of_upd (ConstDef «!» ForallDef))` by EVAL_TAC
  >> `all_eq ∈ axsof ctxt` by (simp[MEM_FLAT, MEM_MAP] >> metis_tac[])
  >> `term_ok (sigof ctxt) all_eq ∧ is_std_sig (sigof ctxt)` by fs[theory_ok_def]
  >> simp[] >> qpat_x_assum `term_ok _ all_eq` mp_tac
  >> simp[term_ok_equation, ForallDef_def, term_ok_clauses]
QED

Theorem basis_quantifies:
  aligned may_drop ctxt small ∧ basis_prefix ctxt ∧ retains (sigof small) δ γ ∧
  choice_theory dst ∧ full_model (thyof ctxt) dst δ γ ∧ admitted dst ρ ∧
  term_ok (sigof ctxt) (Const «!» a) ⇒
  quantifies dst (ρ «A») (const_rep (sigof ctxt) (typesem δ ρ) γ «!» (all_ty va))
Proof
  strip_tac >> `theory_ok (thyof ctxt)` by fs[rep_model_def]
  >> drule_all_then strip_assume_tac basis_forall
  >> drule_all_then assume_tac rep_model_signature
  >> drule_all_then (assume_tac o MATCH_MP var_env_ok) rep_model_models
  >> `const_rep (sigof ctxt) (typesem δ ρ) γ «T» Bool = truth` by (
    mp_tac (Q.INST [`u` |-> `ConstDef «T» TrueDef`,`n` |-> `«T»`,`ty` |-> `Bool`]
              basis_literal)
    >> simp[choice_basis_def, TrueDef_def, typeof_equation, equation_def, tyvars_def, typesem_def])
  >> mp_tac (Q.INST [`s` |-> `sigof ctxt`, `d` |-> `typesem δ ρ`,
       `k` |-> `const_rep (sigof ctxt) (typesem δ ρ) γ`,`v` |-> `var_env (typesem δ ρ)`]
       quantifies_defn)
  >> simp[typesem_def] >> disch_then irule >> fs[rep_model_def]
QED

Theorem basis_quantifies_all:
  aligned may_drop ctxt small ∧ basis_prefix ctxt ∧ retains (sigof small) δ γ ∧
  choice_theory dst ∧ full_model (thyof ctxt) dst δ γ ∧ admitted dst ρ ∧
  term_ok (sigof ctxt) (Const «!» a) ⇒
  ∀ty. type_ok (tysof (sigof ctxt)) ty ⇒
    quantifies dst (typesem δ ρ ty) (const_rep (sigof ctxt) (typesem δ ρ) γ «!» (all_ty ty))
Proof
  strip_tac >> gen_tac >> strip_tac
  >> `theory_ok (thyof ctxt) ∧ rep_types (rep_ok dst) (sigof ctxt) dst δ` by fs[rep_model_def]
  >> drule_all_then (assume_tac o cj 3) basis_forall
  >> `admitted dst (inst_val (typesem δ ρ) [(ty,va)])` by (
    irule rep_types_inst >> first_assum $ irule_at Any >> fs[])
  >> mp_tac (Q.INST [`ρ` |-> `inst_val (typesem δ ρ) [(ty,va)]`] basis_quantifies)
  >> simp[typesem_inst_val, GSYM const_rep_subst, REV_ASSOCD]
  >> simp[inst_val_def, REV_ASSOCD]
QED

Definition interprets_select_def:
  interprets_select ctxt (γ:tm_ops) ⇔
    MEM select_upd ctxt ⇒ ∀ρ. γ «@» ρ = rep_select (ρ «A»)
End

Theorem basis_select:
  ctxt extends init_ctxt ∧ basis_prefix ctxt ∧ interprets_select ctxt γ ∧
  term_ok (sigof ctxt) (Select va) ⇒
  const_rep (sigof ctxt) (typesem δ ρ) γ «@» (sel_ty va) = rep_select (typesem δ ρ va)
Proof
  strip_tac
  >> `MEM select_upd ctxt`
    by (irule basis_decl >> qpat_assum `term_ok _ _` (irule_at Any) >> simp[choice_basis_def])
  >> sg `FLOOKUP (tmsof (sigof ctxt)) «@» = SOME (sel_ty va)`
  >- (
    mp_tac (Q.INST [`u` |-> `select_upd`, `n` |-> `«@»`, `ty` |-> `sel_ty va`] decl_lookup)
    >> simp[])
  >> drule_then (fn th => PURE_REWRITE_TAC [th]) const_rep_scheme
  >> fs[interprets_select_def, restrict_val_def, tyvars_def, MEM_LIST_UNION, typesem_def]
QED

Theorem basis_poly:
  aligned may_drop ctxt small ∧ basis_prefix ctxt ∧ retains (sigof small) δ γ ∧
  choice_theory dst ∧ full_model (thyof ctxt) dst δ γ ∧ interprets_select ctxt γ ∧
  admitted dst ρ ∧ db_env (sigof ctxt) dst (typesem δ ρ) v ∧ term_ok (sigof ctxt) p ∧
  (p = eta_prop ∨ p = select_prop) ⇒
  dbproves dst {} (rep_term (sigof ctxt) δ γ ρ v p)
Proof
  strip_tac >> qpat_x_assum `p = _` SUBST_ALL_TAC
  >> drule_then strip_assume_tac aligned_extends
  >> drule_all_then assume_tac rep_model_signature
  >> `is_std_sig (sigof ctxt)` by fs[rep_signature_def]
  >- (
    `term_ok (sigof ctxt) (Const «!» (all_ty (Fun va (Tyvar «B»))))`
      by fs[eta_prop_def, term_ok_clauses]
    >> mp_tac (Q.INST [`a` |-> `all_ty (Fun va (Tyvar «B»))`] basis_quantifies_all)
    >> simp[] >> strip_tac >> irule translate_eta_prop >> qpat_assum `db_env _ _ _ _` (irule_at Any)
    >> fs[])
  >> `term_ok (sigof ctxt) (Const «!» (all_ty va)) ∧ term_ok (sigof ctxt) (Select va) ∧
   term_ok (sigof ctxt) (Const «==>» boolop)`
    by fs[select_prop_def, term_ok_clauses]
  >> mp_tac (Q.INST [`a` |-> `all_ty va`] basis_quantifies_all)
  >> simp[] >> strip_tac >> irule translate_select_prop
  >> qpat_assum `db_env _ _ _ _` (irule_at Any)
  >> fs[basis_select]
  >> mp_tac (Q.INST [`u` |-> `ConstDef «==>» ImpliesDef`,`n` |-> `«==>»`,`ty` |-> `boolop`]
              basis_literal)
  >> simp[choice_basis_def, ImpliesDef_def, equation_def, tyvars_def, typesem_def]
QED

Theorem mixed_axiom:
  step_env T (NewAxiom p) ctxt small dst δ γ ∧ basis_prefix ctxt ∧
  interprets_select ctxt γ ∧ supported (NewAxiom p) ⇒
  step_result T (NewAxiom p) ctxt small dst δ γ δ γ
Proof
  simp[step_env_def] >> strip_tac >> PURE_REWRITE_TAC [step_result_def]
  >> reverse conj_tac >- simp[same_ops_def]
  >> irule rep_model_axiom >> simp[]
  >> map_every qx_gen_tac [`ρ`,`v`] >> strip_tac
  >> Cases_on `ground_term p`
  >- (
    mp_tac (Q.INST [`u` |-> `NewAxiom p`,`allow` |-> `may_drop`,`ε` |-> `δ`,`κ` |-> `γ`]
                      keep_axiom)
    >> fs[ground_term_tvars, aligned_keep])
  >> irule basis_poly >> qpat_assum `aligned _ _ _` (irule_at Any)
  >> fs[updates_cases, supported_def]
QED

Theorem select_preserved:
  interprets_select ctxt γ ∧ u ≠ select_upd ∧ same_ops (sigof ctxt) δ γ ε κ ⇒
  interprets_select (u::ctxt) κ
Proof
  simp[interprets_select_def, same_ops_def] >> rpt strip_tac
  >> `MEM «@» (MAP FST (const_list ctxt))` by (
    simp[MEM_MAP, MEM_FLAT] >> qexists_tac `(«@»,sel_ty va)`
    >> simp[] >> qexists_tac `[(«@»,sel_ty va)]` >> simp[]
    >> qexists_tac `select_upd` >> simp[])
  >> metis_tac[]
QED

Theorem supported_step:
  step_env keep u ctxt small dst δ γ ∧ supported u ∧ basis_prefix ctxt ∧
  interprets_select ctxt γ ∧ (¬keep ⇒ may_drop u) ⇒
  ∃ε κ. step_result keep u ctxt small dst δ γ ε κ ∧ interprets_select (u::ctxt) κ
Proof
  strip_tac >> Cases_on `u = select_upd`
  >- (
    `keep` by (CCONTR_TAC >> fs[may_drop_def, choice_basis_def])
    >> gvs[] >> drule_then (irule_at Any) mixed_newconst
    >> simp[interprets_select_def, mixed_select])
  >> `∃ε κ. step_result keep u ctxt small dst δ γ ε κ`
    suffices_by (strip_tac >> metis_tac[select_preserved, step_result_def])
  >> Cases_on `u`
  >~ [`TypeDefn _ _ _ _`] >- metis_tac[mixed_typedef]
  >~ [`NewType _ _`] >- metis_tac[mixed_newtype]
  >~ [`supported (NewConst _ _)`] >- metis_tac[mixed_newconst]
  >~ [`NewAxiom _`] >- (
    `keep` by (CCONTR_TAC >> fs[may_drop_def])
    >> gvs[] >> metis_tac[mixed_axiom])
  >> qpat_x_assum `supported _` mp_tac >> simp[supported_def]
  >> rpt (TOP_CASE_TAC >> simp[]) >> strip_tac >> gvs[]
  >> metis_tac[mixed_constdef]
QED

Theorem full_aligned:
  ∀ctxt small. aligned may_drop ctxt small ⇒
    dst extends small ∧ choice_theory (thyof dst) ∧ EVERY supported ctxt ∧
    basis_prefix ctxt ⇒
    ∃δ γ. full_model (thyof ctxt) (thyof dst) δ γ ∧
          closed_ops (sigof ctxt) (thyof dst) γ ∧ retains (sigof small) δ γ ∧
          interprets_select ctxt γ
Proof
  ho_match_mp_tac aligned_strongind >> rpt strip_tac
  >- (
    qexistsl_tac [`initial_types`,`initial_constants`]
    >> `theory_ok (thyof dst)` by metis_tac[choice_ok]
    >> simp[rep_model_initial, full_base, closed_ops_init, retains_initial]
    >> simp[interprets_select_def, init_ctxt_def])
  >> `(u::ctxt) extends ctxt` by simp[updates_extends]
  >> drule_all_then assume_tac basis_prefix_earlier
  >> qpat_x_assum `EVERY _ _` (strip_assume_tac o REWRITE_RULE [EVERY_DEF])
  >- (
    `(u::small) extends small` by simp[updates_extends]
    >> `dst extends small` by metis_tac[extends_trans]
    >> first_x_assum (drule_all_then strip_assume_tac)
    >> mp_tac (Q.INST [`keep` |-> `T`] supported_step)
    >> impl_tac >- simp[step_env_def]
    >> metis_tac[step_result_def])
  >> first_x_assum (drule_all_then strip_assume_tac)
  >> mp_tac (Q.INST [`keep` |-> `F`] supported_step)
  >> impl_tac >- simp[step_env_def]
  >> strip_tac >> drule_then strip_assume_tac aligned_sub
  >> metis_tac[same_ops_sub, retains_same_ops, FST, SND, step_result_def]
QED

Theorem basis_conservative:
  aligned may_drop ctxt small ∧ EVERY supported ctxt ∧ has_basis ctxt ⇒
  conservative ctxt small
Proof
  strip_tac >> drule_then strip_assume_tac aligned_sub
  >> drule_then strip_assume_tac aligned_extends
  >> `basis_prefix ctxt ∧ has_basis small`
    by (fs[has_basis_def, EVERY_MEM, basis_prefix_def] >> metis_tac[aligned_protected])
  >> `choice_theory (thyof small)`
    by metis_tac[choice_theory_basis, extends_theory_ok, init_theory_ok]
  >> `small extends small` by simp[extends_def]
  >> drule_all_then strip_assume_tac full_aligned
  >> metis_tac[retains_conservative]
QED

(* Soundness of the printed context *)

Theorem good_axioms_safe:
  good_axioms ctxt ⇒ safe_drops may_drop ctxt
Proof
  simp[safe_drops_def] >> rpt strip_tac
  >> Cases_on `EVERY non_subtype full`
  >- metis_tac[aligned_without_subtypes, simple_conservative]
  >> drule_all_then strip_assume_tac good_axioms_suffix
  >> simp[basis_conservative]
QED

Theorem print_context_sound:
  ctxt extends init_ctxt ∧ (thyof ctxt,h) |- c ⇒
  print_context ctxt h c extends init_ctxt ∧ (thyof (print_context ctxt h c),h) |- c
Proof
  strip_tac >> simp[print_context_def, LET_THM] >> IF_CASES_TAC >> simp[]
  >> pop_assum strip_assume_tac
  >- (
    `safe_drops simple_drop ctxt` by metis_tac[safe_drops_def, simple_conservative]
    >> mp_tac (Q.INST [`allow` |-> `simple_drop`] prune_when_safe) >> simp[])
  >> mp_tac (Q.INST [`allow` |-> `may_drop`] prune_when_safe)
  >> simp[good_axioms_safe]
QED
