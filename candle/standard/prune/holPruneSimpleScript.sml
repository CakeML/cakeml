(*
  Conservativity of removing declarations and constant specifications.
  Retained symbols denote themselves and a removed constant specification
  is interpreted by its witnesses.
*)
Theory holPruneSimple
Ancestors
  holSyntaxLib holSyntax holSyntaxExtra holSemantics holSemanticsExtra
  holPrune holPruneModel holPruneInterpret
Libs
  preamble

(* A model that fixes the smaller signature gives conservativity. *)

Definition fixes_def:
  fixes (sig:sig) d k ⇔
    (∀ty. type_ok (tysof sig) ty ⇒ d ty = plain ty) ∧
    (∀n ty. term_ok sig (Const n ty) ⇒ k n ty = dbConst n ty)
End

Definition var_env_def:
  var_env d (x,a) = project (d a) (dbVar x (carrier (d a)))
End

Theorem var_env_ok:
  db_models src dst d k ⇒ db_env (sigof src) dst d (var_env d)
Proof
  strip_tac >> drule db_models_model >> simp[db_env_def, db_model_def, var_env_def]
QED

Theorem fixes_translate:
  fixes sig d k ∧ term_ok sig t ⇒ translate_term d k (var_env d) t = db t
Proof
  rw[fixes_def]
  >> drule_all_then (fn th => CONV_TAC (RAND_CONV (REWR_CONV (SYM th))))
       translate_identity
  >> irule dbtrans_frees >> simp[var_env_def] >> rpt strip_tac
  >> `VFREE_IN (Var x ty) t` by (
    drule term_ok_welltyped
    >> disch_then (mp_tac o Q.SPEC `Var x ty` o MATCH_MP dbVFREE_IN_VFREE_IN)
    >> simp[])
  >> drule_all term_ok_VFREE_IN >> simp[term_ok_def, project_plain]
QED

Theorem models_proves:
  db_models src dst d k ∧ (src,h) |- c ⇒
  dbproves dst (tr_hyps d k (var_env d) h) (translate_term d k (var_env d) c)
Proof
  strip_tac >> drule proves_transport >> simp[transported_def]
  >> drule var_env_ok >> metis_tac[]
QED

Theorem models_conservative:
  db_models (thyof ctxt) (thyof small) d k ∧ fixes (sigof small) d k ⇒
  conservative ctxt small
Proof
  simp[conservative_def] >> strip_tac >> conj_tac >> rpt strip_tac
  >> drule_all models_proves >> simp[dbtrans_def]
  >> drule_then assume_tac fixes_translate >> simp[]
  >- (
    `tr_hyps d k (var_env d) h = IMAGE db (set h)` by (
      irule IMAGE_CONG >> fs[EVERY_MEM])
    >> drule proves_term_ok >> simp[] >> strip_tac
    >> `EVERY (λp. term_ok (sigof small) p ∧ p has_type Bool) h`
      by (fs[EVERY_MEM] >> simp[])
    >> imp_res_tac term_ok_welltyped
    >> simp[SRULE [] dbproves_db])
  >> metis_tac[dbproves_witness, term_ok_welltyped]
QED

(* Instances of retained axioms. Free variables are abstracted before the
   types are instantiated, since two variables with the same name can
   become equal when their types do. *)

Overload plain_d[local] = ``λi. plain o TYPE_SUBST i``

Overload plain_k[local] = ``λi n a. dbConst n (TYPE_SUBST i a)``

Overload plain_term[local] = ``λi. translate_term (plain_d i) (plain_k i)``

Overload type_subst_ok[local] =
  ``λ(s:sig) (i:(type # type) list). EVERY (type_ok (tysof s)) (MAP FST i)``

Theorem plain_map:
  type_subst_ok (s:sig) i ⇒ typed_map s s (plain_d i) (plain_k i)
Proof
  simp[typed_map_def, project_plain, dbtyped_const, type_ok_TYPE_SUBST]
  >> rw[term_ok_def] >> simp[type_ok_TYPE_SUBST]
  >> metis_tac[TYPE_SUBST_compose]
QED

Theorem plain_closed:
  type_subst_ok s i ∧ term_ok s t ∧ CLOSED t ⇒
  plain_term i v t = dbINST i (db t)
Proof
  strip_tac
  >> `translate_term plain dbConst (UNCURRY dbVar) (INST i t) = db (INST i t)`
    by (irule translate_identity >> qexists_tac `s` >> simp[term_ok_INST])
  >> drule_then assume_tac term_ok_welltyped
  >> fs[INST_dbINST, dbtrans_dbINST]
  >> metis_tac[translate_closed]
QED

Theorem plain_beta:
  theory_ok thy ∧ type_subst_ok (sigof thy) i ∧ term_ok (sigof thy) t ∧
  type_ok (tysof thy) a ∧ typed_env (sigof thy) (sigof thy) (plain_d i) v ⇒
  dbproves thy {} (dbeq (TYPE_SUBST i (typeof t))
    (dbComb (plain_term i v (Abs (Var x a) t)) (v (x,a)))
    (plain_term i v t))
Proof
  strip_tac >> irule translate_beta
  >> qspecl_then [`TYPE_SUBST i a`,`{plain_term i v t}`] mp_tac db_fresh
  >> simp[project_plain, dbtyped_var, Excl "db_def"]
  >> disch_then (qx_choose_then `z` assume_tac)
  >> drule_then assume_tac plain_map >> drule translate_typed
  >> simp[project_plain, typed_env_update, type_ok_TYPE_SUBST] >> strip_tac
  >> `dbtyped (sigof thy) (v (x,a)) (TYPE_SUBST i a)`
    by fs[typed_env_def, project_plain]
  >> simp[dbproves_refl] >> qexists_tac `z` >> simp[]
  >> irule type_ok_TYPE_SUBST >> fs[]
QED

Theorem plain_abs_elim:
  theory_ok thy ∧ type_subst_ok (sigof thy) i ∧
  typed_env (sigof thy) (sigof thy) (plain_d i) v ∧
  term_ok (sigof thy) l ∧ term_ok (sigof thy) r ∧ typeof l = typeof r ∧
  type_ok (tysof thy) a ∧
  dbproves thy {} (dbeq (TYPE_SUBST i (Fun a (typeof l)))
    (plain_term i v (Abs (Var x a) l)) (plain_term i v (Abs (Var x a) r))) ⇒
  dbproves thy {} (dbeq (TYPE_SUBST i (typeof l))
    (plain_term i v l) (plain_term i v r))
Proof
  strip_tac
  >> `dbtyped (sigof thy) (v (x,a)) (TYPE_SUBST i a)`
    by fs[typed_env_def, project_plain]
  >> irule dbproves_trans
  >> qexists_tac `dbComb (plain_term i v (Abs (Var x a) l)) (v (x,a))`
  >> conj_tac >- (irule dbproves_sym >> irule plain_beta >> simp[])
  >> irule dbproves_trans
  >> qexists_tac `dbComb (plain_term i v (Abs (Var x a) r)) (v (x,a))`
  >> reverse conj_tac >- (PURE_ASM_REWRITE_TAC [] >> irule plain_beta >> simp[])
  >> irule dbproves_comb >> qexists_tac `TYPE_SUBST i a` >> gs[dbproves_refl]
QED

Theorem plain_eq_closed:
  (thy,[]) |- l === r ∧ type_subst_ok (sigof thy) i ∧
  term_ok (sigof thy) l ∧ term_ok (sigof thy) r ∧ CLOSED l ∧ CLOSED r ⇒
  dbproves thy {} (dbeq (TYPE_SUBST i (typeof l)) (plain_term i v l) (plain_term i v r))
Proof
  strip_tac
  >> `dbproves thy {} (db (l === r))` by (
    PURE_REWRITE_TAC [dbproves_def] >> qexistsl_tac [`[]`,`l === r`] >> simp[])
  >> drule_all (SRULE [] dbproves_inst_type)
  >> drule_then assume_tac plain_closed
  >> simp[equation_def, dbeq_def]
QED

Theorem plain_eq_frees:
  theory_ok thy ∧ type_subst_ok (sigof thy) i ∧
  typed_env (sigof thy) (sigof thy) (plain_d i) v ⇒
  ∀vs. FINITE vs ⇒
    ∀l r. (thy,[]) |- l === r ∧ term_ok (sigof thy) l ∧
      term_ok (sigof thy) r ∧ typeof l = typeof r ∧
      (∀x a. (x,a) ∈ vs ⇒ type_ok (tysof thy) a) ∧
      (∀x a. VFREE_IN (Var x a) l ∨ VFREE_IN (Var x a) r ⇒ (x,a) ∈ vs) ⇒
      dbproves thy {} (dbeq (TYPE_SUBST i (typeof l)) (plain_term i v l) (plain_term i v r))
Proof
  strip_tac >> Induct_on `FINITE vs` >> rpt strip_tac
  >- (irule plain_eq_closed >> fs[CLOSED_def])
  >> rename1 `key ∉ vs` >> namedCases_on `key` ["x a"]
  >> irule plain_abs_elim
  >> simp[Excl "db_def"] >> qexistsl_tac [`a`,`x`]
  >> first_x_assum (qspecl_then [`Abs (Var x a) l`,`Abs (Var x a) r`] mp_tac)
  >> simp[term_ok_def, proves_ABS, Excl "db_def"]
  >> fs[DISJ_IMP_THM, FORALL_AND_THM, Excl "db_def"]
  >> simp[SRULE [] proves_ABS, Excl "db_def"] >> metis_tac[]
QED

Theorem plain_eq:
  (thy,[]) |- l === r ∧ type_subst_ok (sigof thy) i ∧
  typed_env (sigof thy) (sigof thy) (plain_d i) v ⇒
  dbproves thy {} (dbeq (TYPE_SUBST i (typeof l)) (plain_term i v l) (plain_term i v r))
Proof
  strip_tac >> drule proves_theory_ok >> simp[] >> strip_tac
  >> drule_then assume_tac theory_ok_sig
  >> drule proves_term_ok >> simp[term_ok_equation] >> strip_tac
  >> irule plain_eq_frees
  >> simp[] >> qexists_tac `{(x,a) | VFREE_IN (Var x a) l} ∪
                            {(x,a) | VFREE_IN (Var x a) r}`
  >> simp[] >> metis_tac[term_ok_VFREE_IN, term_ok_def]
QED

Theorem plain_proves:
  (thy,[]) |- p ∧ type_subst_ok (sigof thy) i ∧
  typed_env (sigof thy) (sigof thy) (plain_d i) v ⇒
  dbproves thy {} (plain_term i v p)
Proof
  strip_tac >> drule proves_theory_ok >> drule proves_term_ok
  >> drule proves_wt >> simp[] >> rpt strip_tac
  >> `(thy,[]) |- p === p` by simp[proves_REFL]
  >> `(thy,[]) |- (p === p) === p` by (
    mp_tac (Q.SPECL [`p === p`,`p`,`[]`,`[]`,`thy`] proves_DEDUCT_ANTISYM)
    >> simp[])
  >> irule dbproves_eq_mp >> qexists_tac `plain_term i v (p === p)`
  >> reverse conj_tac
  >- (
    mp_tac (Q.INST [`l` |-> `p === p`, `r` |-> `p`] plain_eq)
    >> simp[] >> simp[equation_def])
  >> mp_tac (Q.INST [`l` |-> `p`, `r` |-> `p`] plain_eq)
  >> simp[] >> simp[dbeq_def, equation_def, dbtrans_def]
QED

(* Retained symbols denote themselves at plain instances, so a retained
   axiom, even an open one, holds at every such instance. *)

Definition retains_def:
  retains (s:sig) (δ:ty_ops) (γ:tm_ops) ⇔
    (∀n args. FLOOKUP (tysof s) n = SOME (LENGTH args) ⇒
              δ n (MAP plain args) = plain (Tyapp n args)) ∧
    (∀n ty τ. FLOOKUP (tmsof s) n = SOME ty ⇒
              γ n (plain o τ) = dbConst n (typesem Tyapp τ ty))
End

Definition ordinary_def:
  ordinary (ρ:rep_val) ⇔ ∀x. SND (ρ x) = NONE
End

Definition literal_def:
  literal n ty (ρ:rep_val) = dbConst n (typesem Tyapp (carrier o ρ) ty)
End

Theorem ordinary_plain:
  ordinary (plain o τ) ∧ (ordinary ρ ⇒ plain o (carrier o ρ) = ρ)
Proof
  simp[ordinary_def, FUN_EQ_THM, plain_def, PAIR_EQ] >> metis_tac[PAIR]
QED

Theorem literal_plain:
  literal n ty (plain o τ) = dbConst n (typesem Tyapp τ ty)
Proof
  simp[literal_def, combinTheory.o_DEF, project_plain, SF ETA_ss]
QED

Theorem retains_typesem:
  retains s δ γ ⇒
  ∀ty. type_ok (tysof s) ty ⇒
    typesem δ (plain o τ) ty = plain (typesem Tyapp τ ty)
Proof
  strip_tac >> ho_match_mp_tac type_induction
  >> simp[typesem_def, type_ok_def, EVERY_MEM] >> rpt strip_tac
  >> rename1 `δ n (MAP _ args)`
  >> `MAP (typesem δ (plain o τ)) args = MAP plain (MAP (typesem Tyapp τ) args)`
    by (simp[MAP_MAP_o, MAP_EQ_f] >> metis_tac[])
  >> fs[retains_def]
QED

Theorem retains_const:
  retains s δ γ ∧ term_ok s (Const n a) ⇒
  const_rep s (typesem δ (plain o τ)) γ n a = dbConst n (typesem Tyapp τ a)
Proof
  rw[term_ok_def] >> rename1 `TYPE_SUBST i ty`
  >> drule_then assume_tac type_ok_TYPE_SUBST_imp
  >> drule_then assume_tac retains_typesem
  >> `restrict_val ty (inst_val (typesem δ (plain o τ)) i) =
      plain o (λx. if MEM x (tyvars ty)
                   then typesem Tyapp τ (TYPE_SUBST i (Tyvar x))
                   else Bool)`
  by (
    simp[FUN_EQ_THM, restrict_val_def, inst_val_def]
    >> gen_tac >> IF_CASES_TAC >> simp[])
  >> fs[const_rep_instance, retains_def]
  >> qpat_x_assum `∀n ty τ. FLOOKUP _ _ = _ ⇒ _` (drule_then assume_tac)
  >> simp[Once typesem_TYPE_SUBST] >> irule typesem_tyvars >> simp[]
QED

Theorem typesem_Tyapp:
  ∀ty. typesem Tyapp Tyvar ty = ty
Proof
  ho_match_mp_tac type_induction >> simp[typesem_def, MAP_EQ_ID, EVERY_MEM]
QED

Theorem const_rep_submap:
  tmsof s ⊑ tmsof t ∧ term_ok s (Const n a) ⇒
  const_rep t d γ n a = const_rep s d γ n a
Proof
  rw[term_ok_def] >> drule_all_then assume_tac FLOOKUP_SUBMAP >> simp[const_rep_instance]
QED

Theorem retains_fixes:
  retains s δ γ ∧ tmsof s ⊑ tmsof t ⇒
  fixes s (typesem δ (plain o Tyvar)) (const_rep t (typesem δ (plain o Tyvar)) γ)
Proof
  strip_tac >> simp[fixes_def]
  >> metis_tac[retains_typesem, retains_const, const_rep_submap, typesem_Tyapp]
QED

Theorem retains_conservative:
  rep_model U (thyof ctxt) (thyof small) δ γ ∧
  retains (sigof small) δ γ ∧ tmsof small ⊑ tmsof ctxt ⇒
  conservative ctxt small
Proof
  strip_tac
  >> `∀x. U ((plain o Tyvar) x)` by fs[rep_model_def, rep_types_def, type_ok_def]
  >> drule_all_then assume_tac rep_model_models
  >> irule models_conservative
  >> qexistsl_tac [`typesem δ (plain o Tyvar)`,
        `const_rep (sigof ctxt) (typesem δ (plain o Tyvar)) γ`]
  >> fs[retains_fixes]
QED

Theorem retains_initial:
  retains (sigof init_ctxt) initial_types initial_constants
Proof
  simp[retains_def, init_ctxt_def, initial_types_def, initial_constants_def,
       FLOOKUP_UPDATE] >> rw[] >> gvs[AllCaseEqs(), LENGTH_EQ_NUM_compute,
       typesem_def, rep_equal_def, arrow_plain, project_plain]
QED

Theorem same_ops_sub:
  same_ops t δ γ ε κ ∧ tysof s ⊑ tysof t ∧ tmsof s ⊑ tmsof t ⇒
  same_ops s δ γ ε κ
Proof
  simp[same_ops_def, SUBMAP_DEF] >> metis_tac[]
QED

Theorem retains_same_ops:
  retains s δ γ ∧ same_ops s δ γ ε κ ⇒ retains s ε κ
Proof
  simp[retains_def, same_ops_def, FLOOKUP_DEF] >> metis_tac[]
QED

Theorem retains_step:
  retains (sigof small) δ γ ∧
  (∀n args. MEM (n,LENGTH args) (types_of_upd u) ⇒
            δ n (MAP plain args) = plain (Tyapp n args)) ∧
  (∀n ty τ. MEM (n,ty) (consts_of_upd u) ⇒
            γ n (plain o τ) = dbConst n (typesem Tyapp τ ty)) ⇒
  retains (sigof (u::small)) δ γ
Proof
  rw[retains_def]
  >> drule (PURE_REWRITE_RULE [alist_to_fmap_APPEND] lookup_step)
  >> simp[] >> metis_tac[]
QED

Theorem typesem_subst:
  typesem Tyapp (TYPE_SUBST i o Tyvar) a = TYPE_SUBST i a
Proof
  mp_tac (Q.ISPECL [`i:(type # type) list`,`a:type`,`Tyapp`,`Tyvar`] typesem_TYPE_SUBST)
  >> simp[typesem_Tyapp, combinTheory.o_DEF]
QED

Theorem retains_plain_term:
  retains s δ γ ∧ tmsof s ⊑ tmsof t ∧ term_ok s p ⇒
  rep_term t δ γ (plain o (TYPE_SUBST i o Tyvar)) v p = plain_term i v p
Proof
  strip_tac >> irule translate_term_cong >> qexists_tac `s`
  >> drule_then assume_tac retains_typesem
  >> drule_then assume_tac retains_const >> simp[typesem_subst]
  >> rpt strip_tac >> drule_all_then (fn th => PURE_REWRITE_TAC [th]) const_rep_submap
  >> simp[typesem_subst]
QED

Theorem valuation_subst:
  ∀vs. (∀x. MEM x vs ⇒ SND (ρ x) = NONE ∧ type_ok (tysof s) (carrier (ρ x))) ⇒
  ∃i. type_subst_ok s i ∧ (∀x. MEM x vs ⇒ ρ x = plain (TYPE_SUBST i (Tyvar x)))
Proof
  Induct >> simp[DISJ_IMP_THM, FORALL_AND_THM]
  >- (qexists_tac `[]` >> simp[])
  >> qx_gen_tac `y` >> strip_tac >> first_x_assum (drule_then strip_assume_tac)
  >> rename1 `type_subst_ok s i` >> qexists_tac `(carrier (ρ y),Tyvar y)::i`
  >> simp[REV_ASSOCD] >> rpt strip_tac >> gvs[plain_def]
  >> metis_tac[PAIR]
QED

Theorem plain_env:
  type_subst_ok s i ⇒
  ∃w. typed_env s s (plain_d i) w ∧
      ∀x a. dbtyped s (v (x,a)) (TYPE_SUBST i a) ⇒ w (x,a) = v (x,a)
Proof
  strip_tac
  >> qexists_tac `λ(x,a). if dbtyped s (v (x,a)) (TYPE_SUBST i a)
                          then v (x,a) else dbVar x (TYPE_SUBST i a)`
  >> simp[typed_env_def, project_plain] >> rpt strip_tac
  >> IF_CASES_TAC >> simp[dbtyped_var, type_ok_TYPE_SUBST]
QED

Theorem plain_proves_free:
  (thy,[]) |- p ∧ type_subst_ok (sigof thy) i ∧
  (∀x a. VFREE_IN (Var x a) p ⇒ dbtyped (sigof thy) (v (x,a)) (TYPE_SUBST i a)) ⇒
  dbproves thy {} (plain_term i v p)
Proof
  strip_tac >> imp_res_tac proves_wt
  >> mp_tac (Q.INST [`s` |-> `sigof (thy:thy)`] plain_env)
  >> simp[] >> disch_then (qx_choose_then `w` strip_assume_tac)
  >> `plain_term i v p = plain_term i w p` by (
    irule dbtrans_frees >> drule_then
      (fn th => simp[SRULE [] (Q.SPEC `Var x ty` th)]) dbVFREE_IN_VFREE_IN)
  >> simp[plain_proves]
QED

Theorem vfree_tvars:
  ∀p. VFREE_IN (Var x a) p ⇒ set (tyvars a) ⊆ set (tvars p)
Proof
  Induct >> fs[tvars_def, SUBSET_DEF, MEM_LIST_UNION] >> rw[] >> metis_tac[]
QED

Theorem retains_proves:
  retains s δ γ ∧ tmsof s ⊑ tmsof t ∧ term_ok s p ∧ term_ok t p ∧
  (dst,[]) |- p ∧ db_env t dst (typesem δ ρ) v ∧
  (∀x. MEM x (tvars p) ⇒ SND (ρ x) = NONE ∧ type_ok (tysof dst) (carrier (ρ x))) ⇒
  dbproves dst {} (rep_term t δ γ ρ v p)
Proof
  strip_tac
  >> mp_tac (Q.SPEC `tvars p` (Q.INST [`s` |-> `sigof (dst:thy)`] valuation_subst))
  >> impl_tac >- fs[]
  >> disch_then (qx_choose_then `i` strip_assume_tac)
  >> `rep_term t δ γ ρ v p = rep_term t δ γ (plain o (TYPE_SUBST i o Tyvar)) v p`
    by (irule rep_term_tyvars >> fs[])
  >> pop_assum SUBST1_TAC
  >> drule_all_then (fn th => PURE_REWRITE_TAC [th]) retains_plain_term
  >> irule plain_proves_free >> simp[] >> rpt strip_tac
  >> imp_res_tac term_ok_VFREE_IN >> drule_then assume_tac vfree_tvars
  >> `typesem δ ρ a = typesem δ (plain o (TYPE_SUBST i o Tyvar)) a`
    by (irule typesem_tyvars >> fs[SUBSET_DEF])
  >> drule_then assume_tac retains_typesem
  >> fs[db_env_def, term_ok_def, typesem_subst]
  >> first_x_assum (qspecl_then [`x`,`a`] mp_tac)
  >> simp[] >> disch_then (mp_tac o MATCH_MP represents_typed)
  >> simp[project_plain, typesem_subst]
QED

(* A removed constant specification is interpreted by its witnesses. *)

Theorem dbproves_cut:
  dbproves thy (p INSERT H) q ∧ dbproves thy H p ⇒ dbproves thy H q
Proof
  strip_tac >> irule dbproves_eq_mp >> qexists_tac `p` >> simp[]
  >> irule dbproves_deduct >> simp[] >> irule dbproves_weaken
  >> qexists_tac `H` >> simp[]
  >> SET_TAC[]
QED

Theorem dbproves_discharge:
  ∀h. dbproves thy (IMAGE f (set h)) q ∧
      (∀p. MEM p h ⇒ dbproves thy {} (f p)) ⇒ dbproves thy {} q
Proof
  Induct >> simp[DISJ_IMP_THM, FORALL_AND_THM]
  >> rpt strip_tac >> first_x_assum irule >> simp[]
  >> irule dbproves_cut >> first_assum (irule_at Any)
  >> irule dbproves_lift >> simp[]
QED

Theorem translate_eq_refl:
  rep_signature s dst d k ∧ db_env s dst d v ∧ term_ok s (l === r) ∧
  translate_term d k v l = translate_term d k v r ⇒
  dbproves dst {} (translate_term d k v (l === r))
Proof
  strip_tac >> drule_all_then assume_tac translate_rep_eq
  >> drule_then assume_tac translate_rep >> fs[rep_signature_def]
  >> drule_then (fs o single) term_ok_equation
  >> irule dbproves_eq_mp
  >> qexists_tac `dbeq (carrier (d (typeof l)))
       (translate_term d k v l) (translate_term d k v r)`
  >> reverse conj_tac >- (irule dbproves_sym >> first_assum ACCEPT_TAC)
  >> first_x_assum (qspecl_then [`l`,`v`] mp_tac)
  >> simp[] >> disch_then (assume_tac o MATCH_MP represents_typed)
  >> irule dbproves_refl >> simp[]
QED

Overload spec_vars[local] = ``λeqs. MAP (λ(n,t). (n,typeof t)) eqs``

Overload spec_hyps[local] = ``λeqs. MAP (λ(n,t). Var n (typeof t) === t) eqs``

Overload spec_subst[local] =
  ``λeqs. MAP (λ(n,t). (Const n (typeof t),Var n (typeof t))) eqs``

Definition spec_env_def:
  spec_env eqs k v (x,a) =
    if MEM (x,a) (spec_vars eqs) then k x a else v (x,a)
End

Theorem spec_var:
  ∀eqs. VSUBST (spec_subst eqs) (Var x a) =
         if MEM (x,a) (spec_vars eqs) then Const x a else Var x a
Proof
  simp[VSUBST_def] >> Induct >> simp[REV_ASSOCD, FORALL_PROD] >> rw[] >> gvs[]
QED

Theorem translate_spec:
  welltyped p ⇒
  translate_term d k v (VSUBST (spec_subst eqs) p) =
  translate_term d k (spec_env eqs k v) p
Proof
  strip_tac
  >> mp_tac (Q.INST [`t` |-> `p`,`i` |-> `spec_subst eqs`] translate_VSUBST)
  >> simp[MEM_MAP, EXISTS_PROD, PULL_EXISTS]
  >> disch_then SUBST1_TAC >> irule dbtrans_frees
  >> simp[spec_env_def, spec_var] >> rpt strip_tac >> IF_CASES_TAC
  >> simp[dbtrans_def]
QED

Theorem spec_witness:
  ConstSpec eqs p updates ctxt ∧ MEM (n,t) eqs ⇒
  term_ok (sigof ctxt) t ∧ CLOSED t ∧ set (tvars t) ⊆ set (tyvars (typeof t))
Proof
  simp[updates_cases, EVERY_MAP, EVERY_MEM, SUBSET_DEF]
  >> strip_tac >> drule proves_term_ok
  >> simp[EVERY_MEM, MEM_MAP, EXISTS_PROD, PULL_EXISTS]
  >> strip_tac >> first_x_assum (drule_then strip_assume_tac)
  >> fs[equation_def, term_ok_def] >> metis_tac[SND]
QED

Theorem spec_proves:
  (thy,spec_hyps eqs) |- p ∧ db_models thy dst d k ∧
  rep_signature (sigof thy) dst d k ∧ db_env (sigof thy) dst d w ∧
  (∀n t. MEM (n,t) eqs ⇒ w (n,typeof t) = translate_term d k w t) ⇒
  dbproves dst {} (translate_term d k w p)
Proof
  strip_tac >> drule proves_transport >> simp[transported_def] >> strip_tac
  >> irule (Q.ISPEC `spec_hyps eqs` dbproves_discharge)
  >> qexistsl_tac [`eqs`, `translate_term d k w`]
  >> simp[MEM_MAP, EXISTS_PROD, PULL_EXISTS]
  >> drule proves_term_ok >> simp[EVERY_MEM, MEM_MAP, EXISTS_PROD, PULL_EXISTS]
  >> rpt strip_tac >> irule translate_eq_refl
  >> simp[dbtrans_def] >> qexists_tac `sigof thy` >> simp[]
QED

Definition witness_value_def:
  witness_value s δ γ t ρ = rep_term s δ γ ρ (var_env (typesem δ ρ)) t
End

Definition witness_ops_def:
  witness_ops s δ γ eqs n =
    case ALOOKUP eqs n of
      NONE => γ n
    | SOME t => witness_value s δ γ t
End

Theorem witness_value_eq:
  ConstSpec eqs p updates ctxt ∧ MEM (n,t) eqs ⇒
  witness_value (sigof ctxt) δ γ t (restrict_val (typeof t) ρ) =
  rep_term (sigof ctxt) δ γ ρ v t
Proof
  strip_tac >> drule_all_then strip_assume_tac spec_witness
  >> simp[witness_value_def]
  >> irule EQ_TRANS
  >> qexists_tac `rep_term (sigof ctxt) δ γ (restrict_val (typeof t) ρ) v t`
  >> conj_tac >- (irule translate_closed >> metis_tac[term_ok_welltyped])
  >> irule rep_term_tyvars >> fs[restrict_val_def, SUBSET_DEF]
QED

Theorem spec_lookup:
  ConstSpec eqs p updates ctxt ∧ MEM (n,t) eqs ⇒
  FLOOKUP (tmsof (ConstSpec eqs p::ctxt)) n = SOME (typeof t) ∧
  witness_ops s δ γ eqs n = witness_value s δ γ t
Proof
  strip_tac >> fs[updates_cases] >> drule_all_then assume_tac ALOOKUP_ALL_DISTINCT_MEM
  >> simp[ALOOKUP_APPEND, ALOOKUP_MAP, witness_ops_def]
QED

Theorem const_rep_scheme:
  FLOOKUP (tmsof s) n = SOME ty ⇒
  const_rep s (typesem δ ρ) γ n ty = γ n (restrict_val ty ρ)
Proof
  strip_tac
  >> mp_tac (Q.INST [`i` |-> `[]`, `d` |-> `typesem δ ρ`] const_rep_instance)
  >> `inst_val (typesem δ ρ) [] = ρ`
    by simp[FUN_EQ_THM, inst_val_def, typesem_def, REV_ASSOCD]
  >> simp[]
QED

Overload spec_k[local] = ``λctxt eqs p δ γ ρ.
  const_rep (sigof (ConstSpec eqs p::ctxt)) (typesem δ ρ)
    (witness_ops (sigof ctxt) δ γ eqs)``

Theorem spec_k_witness:
  ConstSpec eqs p updates ctxt ∧ MEM (n,t) eqs ⇒
  spec_k ctxt eqs p δ γ ρ n (typeof t) = rep_term (sigof ctxt) δ γ ρ v t
Proof
  strip_tac >> drule_all_then strip_assume_tac spec_lookup
  >> irule EQ_TRANS
  >> qexists_tac `witness_value (sigof ctxt) δ γ t (restrict_val (typeof t) ρ)`
  >> reverse conj_tac >- metis_tac[witness_value_eq]
  >> metis_tac[const_rep_scheme, SND]
QED

Theorem spec_env_ok:
  ConstSpec eqs p updates ctxt ∧
  rep_signature (sigof (ConstSpec eqs p::ctxt)) dst d k ∧
  db_env (sigof (ConstSpec eqs p::ctxt)) dst d v ⇒
  db_env (sigof ctxt) dst d (spec_env eqs k v)
Proof
  rw[db_env_def, spec_env_def] >> IF_CASES_TAC >> simp[]
  >> fs[MEM_MAP, EXISTS_PROD] >> gvs[]
  >> qpat_x_assum `rep_signature _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [rep_signature_def])
  >> first_x_assum irule >> PURE_REWRITE_TAC [term_ok_def, FST, SND]
  >> drule_all_then assume_tac (cj 1 spec_lookup)
  >> fs[ALOOKUP_APPEND, FLOOKUP_FUNION]
QED

Theorem same_ops_witness:
  ConstSpec eqs p updates ctxt ⇒
  same_ops (sigof ctxt) δ γ δ (witness_ops (sigof ctxt) δ γ eqs)
Proof
  rw[same_ops_def, updates_cases]
  >> `ALOOKUP eqs n = NONE` by metis_tac[ALOOKUP_NONE]
  >> simp[witness_ops_def]
QED

Theorem rep_model_signature:
  rep_model U src dst δ γ ∧ (∀x. U (ρ x)) ⇒
  rep_signature (sigof src) dst (typesem δ ρ) (const_rep (sigof src) (typesem δ ρ) γ)
Proof
  strip_tac >> irule instance_signature >> qexistsl_tac [`U`,`γ`] >> fs[rep_model_def]
QED

Theorem witness_value_ok:
  rep_model U (thyof ctxt) dst δ γ ∧ ConstSpec eqs p updates ctxt ∧
  MEM (n,t) eqs ∧ (∀x. U (ρ x)) ⇒
  represents dst (typesem δ ρ (typeof t))
    (witness_value (sigof ctxt) δ γ t (restrict_val (typeof t) ρ))
Proof
  strip_tac >> drule_all_then strip_assume_tac spec_witness
  >> mp_tac (Q.INST [`v` |-> `var_env (typesem δ ρ)`] witness_value_eq)
  >> simp[] >> disch_then SUBST1_TAC
  >> drule_all_then assume_tac rep_model_models
  >> metis_tac[db_model_term, db_models_model, var_env_ok, FST]
QED

Theorem spec_axiom:
  ConstSpec eqs p updates ctxt ∧ rep_model U (thyof ctxt) dst δ γ ∧
  (∀x. U (ρ x)) ∧ db_env (sigof (ConstSpec eqs p::ctxt)) dst (typesem δ ρ) v ∧
  rep_signature (sigof (ConstSpec eqs p::ctxt)) dst (typesem δ ρ)
    (spec_k ctxt eqs p δ γ ρ) ⇒
  dbproves dst {} (translate_term (typesem δ ρ) (spec_k ctxt eqs p δ γ ρ) v
    (VSUBST (spec_subst eqs) p))
Proof
  strip_tac
  >> `(thyof ctxt,spec_hyps eqs) |- p` by fs[updates_cases]
  >> `term_ok (sigof ctxt) p ∧ welltyped p` by (
    drule proves_term_ok >> simp[] >> metis_tac[term_ok_welltyped])
  >> drule_all_then assume_tac spec_env_ok
  >> drule_then assume_tac same_ops_witness
  >> drule_then strip_assume_tac update_submaps
  >> `∀w. rep_term (sigof (ConstSpec eqs p::ctxt)) δ
               (witness_ops (sigof ctxt) δ γ eqs) ρ w p =
           rep_term (sigof ctxt) δ γ ρ w p`
    by metis_tac[same_ops_term, SND]
  >> drule_then (fn th => PURE_REWRITE_TAC [th]) translate_spec
  >> pop_assum (fn th => PURE_REWRITE_TAC [th]) >> irule spec_proves
  >> qexistsl_tac [`eqs`,`thyof ctxt`]
  >> reverse conj_tac >- metis_tac[rep_model_signature, rep_model_models, FST]
  >> rpt strip_tac
  >> `MEM (n,typeof t) (spec_vars eqs)` by (
    simp[MEM_MAP, EXISTS_PROD] >> metis_tac[])
  >> PURE_ASM_REWRITE_TAC [spec_env_def, COND_CLAUSES] >> irule spec_k_witness >> simp[]
QED

Theorem rep_model_spec:
  rep_model U (thyof ctxt) dst δ γ ∧ ConstSpec eqs p updates ctxt ⇒
  rep_model U (thyof (ConstSpec eqs p::ctxt)) dst δ
    (witness_ops (sigof ctxt) δ γ eqs)
Proof
  strip_tac >> irule rep_model_step
  >> simp[conexts_of_upd_def, LET_THM, MEM_MAP, EXISTS_PROD, PULL_EXISTS]
  >> drule_then assume_tac same_ops_witness
  >> qexistsl_tac [`γ`,`δ`] >> simp[]
  >> conj_tac >> rpt strip_tac
  >- (irule (SRULE [] spec_axiom) >> metis_tac[])
  >> drule_all_then strip_assume_tac spec_lookup
  >> simp[] >> irule witness_value_ok >> metis_tac[]
QED

(* Conservativity when only declarations and constant specifications are
   removed. *)

Definition plain_rep_def:
  plain_rep (dst:thy) a ⇔ SND a = NONE ∧ type_ok (tysof dst) (carrier a)
End

Definition keep_types_def:
  keep_types u (δ:ty_ops) n args =
    if MEM n (MAP FST (types_of_upd u))
    then plain (Tyapp n (MAP carrier args))
    else δ n args
End

Definition keep_constants_def:
  keep_constants u (γ:tm_ops) n =
    case ALOOKUP (consts_of_upd u) n of
      NONE => γ n
    | SOME ty => literal n ty
End

Theorem plain_base:
  theory_ok dst ⇒ rep_base (plain_rep dst) dst
Proof
  strip_tac >> drule_then assume_tac theory_ok_sig
  >> simp[rep_base_def, plain_rep_def, arrow_def, term_ok_clauses]
  >> conj_tac
  >- (Cases >> simp[GSYM plain_def, rep_ok_plain])
  >> simp[plain_def]
QED

Theorem keep_same:
  u updates ctxt ⇒
  same_ops (sigof ctxt) δ γ (keep_types u δ) (keep_constants u γ)
Proof
  strip_tac >> drule updates_upd_DISJOINT >> simp[same_ops_def, IN_DISJOINT]
  >> strip_tac >> conj_tac >> rpt strip_tac
  >- (
    `¬MEM n (MAP FST (types_of_upd u))` by metis_tac[]
    >> simp[FUN_EQ_THM, keep_types_def])
  >> `ALOOKUP (consts_of_upd u) n = NONE` by metis_tac[ALOOKUP_NONE]
  >> simp[keep_constants_def]
QED

Theorem keep_literal:
  u updates small ∧ MEM (n,ty) (consts_of_upd u) ⇒
  keep_constants u γ n = literal n ty ∧
  FLOOKUP (tmsof (u::small)) n = SOME ty
Proof
  strip_tac >> drule_then strip_assume_tac updates_upd_ALL_DISTINCT
  >> drule_all_then assume_tac ALOOKUP_ALL_DISTINCT_MEM
  >> simp[keep_constants_def, ALOOKUP_APPEND]
QED

Theorem keep_type:
  u updates small ∧ MEM (n,ar) (types_of_upd u) ⇒
  keep_types u δ n args = plain (Tyapp n (MAP carrier args)) ∧
  FLOOKUP (tysof (u::small)) n = SOME ar
Proof
  strip_tac >> drule_then strip_assume_tac updates_upd_ALL_DISTINCT
  >> drule_all_then assume_tac ALOOKUP_ALL_DISTINCT_MEM
  >> `MEM n (MAP FST (types_of_upd u))` by (simp[MEM_MAP] >> metis_tac[FST])
  >> simp[keep_types_def, ALOOKUP_APPEND]
QED

Theorem retains_keep:
  u updates small ∧ retains (sigof small) δ γ ⇒
  retains (sigof (u::small)) (keep_types u δ) (keep_constants u γ)
Proof
  strip_tac >> irule retains_step >> rpt conj_tac
  >- (
    rpt strip_tac >> drule_all_then assume_tac keep_type
    >> simp[MAP_MAP_o, combinTheory.o_DEF, project_plain])
  >- (rpt strip_tac >> drule_all_then assume_tac keep_literal >> simp[literal_plain])
  >> metis_tac[retains_same_ops, keep_same]
QED

Theorem literal_ok:
  theory_ok dst ∧ retains s δ γ ∧ type_ok (tysof s) ty ∧
  FLOOKUP (tmsof dst) n = SOME ty ∧ (∀x. MEM x (tyvars ty) ⇒ plain_rep dst (ρ x)) ⇒
  represents dst (typesem δ ρ ty) (literal n ty (restrict_val ty ρ))
Proof
  strip_tac
  >> mp_tac (Q.SPEC `tyvars ty` (Q.INST [`s` |-> `sigof (dst:thy)`] valuation_subst))
  >> impl_tac >- fs[plain_rep_def]
  >> disch_then (qx_choose_then `i` strip_assume_tac)
  >> `typesem δ ρ ty = typesem δ (plain o (TYPE_SUBST i o Tyvar)) ty`
    by (irule typesem_tyvars >> fs[])
  >> `typesem Tyapp (carrier o restrict_val ty ρ) ty =
      typesem Tyapp (TYPE_SUBST i o Tyvar) ty`
    by (irule typesem_tyvars >> fs[restrict_val_def, project_plain])
  >> drule_then assume_tac retains_typesem
  >> simp[literal_def, typesem_subst, represents_def, project_plain]
  >> irule dbproves_refl >> simp[dbtyped_const, term_ok_def]
  >> drule_all_then assume_tac theory_lookup_ok
  >> fs[type_ok_TYPE_SUBST] >> metis_tac[]
QED

Theorem keep_type_ok:
  u updates small ∧ dst extends (u::small) ∧ rep_base U (thyof dst) ∧
  MEM (n,LENGTH args) (types_of_upd u) ∧ EVERY U args ⇒
  U (keep_types u δ n args)
Proof
  strip_tac >> drule_then strip_assume_tac extends_sub
  >> drule_all_then assume_tac (cj 2 keep_type)
  >> drule_all_then assume_tac FLOOKUP_SUBMAP
  >> drule_all_then assume_tac (cj 1 keep_type)
  >> simp[] >> fs[rep_base_def]
  >> first_x_assum irule >> simp[type_ok_def, EVERY_MAP, EVERY_MEM]
  >> fs[EVERY_MEM, rep_ok_def]
QED

Theorem keep_constant_ok:
  u updates small ∧ dst extends (u::small) ∧ theory_ok (thyof dst) ∧
  theory_ok (thyof (u::small)) ∧ retains (sigof (u::small)) ε κ ∧
  MEM (n,ty) (consts_of_upd u) ∧ (∀x. plain_rep (thyof dst) (ρ x)) ⇒
  represents (thyof dst) (typesem ε ρ ty) (keep_constants u γ n (restrict_val ty ρ))
Proof
  strip_tac >> drule_then strip_assume_tac extends_sub
  >> drule_all_then assume_tac (cj 2 keep_literal)
  >> drule_all_then assume_tac FLOOKUP_SUBMAP
  >> drule_all_then assume_tac (cj 1 keep_literal)
  >> simp[] >> irule literal_ok
  >> PURE_REWRITE_TAC [combinTheory.o_THM, FST, SND]
  >> drule_all_then assume_tac (PURE_REWRITE_RULE [combinTheory.o_THM, FST, SND]
       (Q.INST [`thy` |-> `thyof (u::small)`] theory_lookup_ok))
  >> metis_tac[FST]
QED

Theorem update_axiom:
  theory_ok (thyof (u::ctxt)) ∧ MEM p (axioms_of_upd u) ⇒
  (thyof (u::ctxt),[]) |- p ∧ term_ok (sigof (u::ctxt)) p
Proof
  strip_tac >> `(thyof (u::ctxt),[]) |- p` by (irule proves_axioms >> fs[])
  >> drule proves_term_ok >> simp[]
QED

Theorem keep_axiom:
  aligned allow (u::ctxt) (u::small) ∧ dst extends (u::small) ∧
  retains (sigof (u::small)) ε κ ∧
  db_env (sigof (u::ctxt)) (thyof dst) (typesem ε ρ) v ∧
  (∀x. MEM x (tvars p) ⇒ plain_rep (thyof dst) (ρ x)) ∧ MEM p (axioms_of_upd u) ⇒
  dbproves (thyof dst) {} (rep_term (sigof (u::ctxt)) ε κ ρ v p)
Proof
  strip_tac >> drule_then strip_assume_tac aligned_extends
  >> drule_then strip_assume_tac aligned_sub
  >> `theory_ok (thyof (u::small)) ∧ theory_ok (thyof (u::ctxt))`
    by metis_tac[extends_theory_ok, init_theory_ok]
  >> imp_res_tac update_axiom
  >> irule retains_proves
  >> `(thyof dst,[]) |- p` by metis_tac[extends_proves]
  >> fs[plain_rep_def] >> metis_tac[SND]
QED

Theorem plain_keep:
  aligned allow ctxt small ∧ u updates ctxt ∧ u updates small ∧
  dst extends (u::small) ∧ retains (sigof small) δ γ ∧
  rep_model (plain_rep (thyof dst)) (thyof ctxt) (thyof dst) δ γ ⇒
  rep_model (plain_rep (thyof dst)) (thyof (u::ctxt)) (thyof dst)
    (keep_types u δ) (keep_constants u γ)
Proof
  strip_tac
  >> `aligned allow (u::ctxt) (u::small)` by simp[aligned_keep]
  >> `theory_ok (thyof (u::small)) ∧ theory_ok (thyof dst)` by
       metis_tac[aligned_extends, extends_theory_ok, init_theory_ok]
  >> drule_then assume_tac plain_base >> drule_all_then assume_tac retains_keep
  >> irule rep_model_step >> rpt strip_tac
  >~ [`dbproves _ _ _`] >- (irule keep_axiom >> metis_tac[])
  >~ [`plain_rep _ (keep_types _ _ _ _)`] >- (irule keep_type_ok >> metis_tac[])
  >~ [`represents _ _ _`] >- (irule keep_constant_ok >> metis_tac[])
  >- (first_assum ACCEPT_TAC)
  >> qexistsl_tac [`γ`,`δ`] >> metis_tac[keep_same]
QED

Definition dummy_def:
  dummy δ ty ρ = var_env (typesem δ ρ) («v»,ty)
End

Theorem dummy_ok:
  rep_types U s dst δ ∧ type_ok (tysof s) ty ∧ (∀x. U (ρ x)) ⇒
  represents dst (typesem δ ρ ty) (dummy δ ty (restrict_val ty ρ))
Proof
  strip_tac >> mp_tac rep_types_typesem >> simp[] >> strip_tac
  >> `rep_ok dst (typesem δ ρ ty)` by fs[rep_types_def]
  >> drule_then strip_assume_tac rep_ok_types
  >> simp[dummy_def, var_env_def, typesem_restrict_val, rep_ok_project, dbtyped_var]
QED

Theorem simple_extension:
  simple_drop u ∧ u updates ctxt ∧ rep_model U (thyof ctxt) dst δ γ ⇒
  ∃ε κ. rep_model U (thyof (u::ctxt)) dst ε κ ∧ same_ops (sigof ctxt) δ γ ε κ
Proof
  strip_tac >> Cases_on `u` >> fs[simple_drop_def]
  >~ [`ConstSpec eqs p updates ctxt`] >- (
    qexistsl_tac [`δ`,`witness_ops (sigof ctxt) δ γ eqs`]
    >> drule_all_then assume_tac rep_model_spec
    >> drule_then assume_tac same_ops_witness >> fs[])
  >~ [`NewType name ar updates ctxt`] >- (
    qexistsl_tac [`(name =+ (λ_. plain Bool)) δ`,`γ`]
    >> conj_tac
    >- (
      irule (SRULE [] rep_model_new_type) >> simp[]
      >> fs[rep_model_def, rep_types_def]
      >> drule theory_ok_sig >> simp[term_ok_clauses])
    >> fs[same_ops_def, updates_cases, combinTheory.APPLY_UPDATE_THM]
    >> metis_tac[])
  >> rename1 `NewConst name ty updates ctxt`
  >> qexistsl_tac [`δ`,`(name =+ dummy δ ty) γ`]
  >> reverse conj_tac
  >- (
    fs[same_ops_def, updates_cases, combinTheory.APPLY_UPDATE_THM]
    >> metis_tac[])
  >> irule (SRULE [] rep_model_new_const) >> simp[] >> rpt strip_tac
  >> irule dummy_ok >> qexistsl_tac [`U`,`sigof ctxt`]
  >> fs[rep_model_def, updates_cases]
QED

Theorem plain_aligned:
  ∀ctxt small. aligned simple_drop ctxt small ⇒
    dst extends small ⇒
    ∃δ γ. rep_model (plain_rep (thyof dst)) (thyof ctxt) (thyof dst) δ γ ∧
          retains (sigof small) δ γ
Proof
  ho_match_mp_tac aligned_strongind >> rpt strip_tac
  >- metis_tac[rep_model_initial, plain_base, retains_initial,
               extends_theory_ok, init_theory_ok]
  >- (
    `(u::small) extends small` by simp[updates_extends]
    >> `dst extends small` by metis_tac[extends_trans]
    >> first_x_assum (drule_then strip_assume_tac)
    >> drule_all_then assume_tac plain_keep
    >> metis_tac[retains_keep])
  >> first_x_assum (drule_then strip_assume_tac)
  >> drule_all_then strip_assume_tac simple_extension
  >> drule_then strip_assume_tac aligned_sub
  >> metis_tac[same_ops_sub, retains_same_ops, FST, SND]
QED

Theorem simple_conservative:
  aligned simple_drop ctxt small ⇒ conservative ctxt small
Proof
  strip_tac >> `small extends small` by simp[extends_def]
  >> drule_then strip_assume_tac aligned_sub
  >> drule_all_then strip_assume_tac plain_aligned
  >> metis_tac[retains_conservative]
QED
