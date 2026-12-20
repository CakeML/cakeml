(*
  Syntactic models built from representations of types and constants.
  A representation is a carrier type with an optional idempotent
  projection. Models are extended one context update at a time.
*)
Theory holPruneInterpret
Ancestors
  holSyntaxLib holSyntax holSyntaxExtra holSemantics holSemanticsExtra
  holPrune holPruneModel
Libs
  preamble

(* Representing a type by the fixed points of a closed idempotent. Plain
   types have no projection, so that retained terms translate to themselves. *)

Definition rep_ok_def:
  rep_ok thy a ⇔
    theory_ok thy ∧ type_ok (tysof thy) (carrier a) ∧ closed_proj a ∧
    (∀f. SND a = SOME f ⇒
       dbtyped (sigof thy) f (Fun (carrier a) (carrier a))) ∧
    (∀t. dbtyped (sigof thy) t (carrier a) ⇒ represents thy a (project a t))
End

Definition arrow_map_def:
  arrow_map a b f x = project b (dbComb f (project a x))
End

Definition arrow_proj_def:
  arrow_proj a b =
    let fn_ty = Fun (carrier a) (carrier b) in
      dblam «f» fn_ty
        (dblam «x» (carrier a)
          (arrow_map a b (dbVar «f» fn_ty) (dbVar «x» (carrier a))))
End

Definition arrow_def:
  arrow a b =
    (Fun (carrier a) (carrier b),
     if SND a = NONE ∧ SND b = NONE then NONE else SOME (arrow_proj a b))
End

Theorem rep_ok_plain:
  theory_ok thy ∧ type_ok (tysof thy) a ⇒ rep_ok thy (plain a)
Proof
  simp[rep_ok_def, represents_def, project_plain, plain_def, project_def,
       closed_proj_def, dbproves_refl]
QED

Theorem rep_ok_project:
  rep_ok thy a ∧ dbtyped (sigof thy) t (carrier a) ⇒
  represents thy a (project a t) ∧ dbtyped (sigof thy) (project a t) (carrier a)
Proof
  simp[rep_ok_def] >> metis_tac[represents_typed]
QED

Theorem project_cong:
  rep_ok thy a ∧ dbproves thy H (dbeq (carrier a) s t) ⇒
  dbproves thy H (dbeq (carrier a) (project a s) (project a t))
Proof
  Cases_on `SND a` >> simp[project_def, rep_ok_def]
  >> rpt strip_tac >> irule dbproves_comb
  >> qexists_tac `carrier a` >> simp[dbproves_refl]
QED

Theorem represents_cong:
  rep_ok thy a ∧ represents thy a s ∧ dbproves thy {} (dbeq (carrier a) s t) ⇒
  represents thy a t
Proof
  strip_tac >> drule_all_then assume_tac project_cong
  >> fs[represents_def] >> metis_tac[dbproves_trans, dbproves_sym]
QED

Theorem project_typed = cj 2 rep_ok_project

Theorem arrow_map_typed:
  rep_ok thy a ∧ rep_ok thy b ∧
  dbtyped (sigof thy) f (Fun (carrier a) (carrier b)) ∧
  dbtyped (sigof thy) x (carrier a) ⇒
  dbtyped (sigof thy) (arrow_map a b f x) (carrier b)
Proof
  strip_tac >> simp[arrow_map_def] >> irule project_typed
  >> simp[dbtyped_comb] >> qexists_tac `carrier a` >> simp[rep_ok_project]
QED

Theorem rep_ok_types:
  rep_ok thy a ⇒
  theory_ok thy ∧ closed_proj a ∧ type_ok (tysof (sigof thy)) (carrier a) ∧
  FLOOKUP (tysof (sigof thy)) «fun» = SOME 2 ∧
  FLOOKUP (tysof (sigof thy)) «bool» = SOME 0
Proof
  simp[rep_ok_def] >> metis_tac[theory_ok_sig, is_std_sig_def]
QED

Theorem arrow_body_typed:
  rep_ok thy a ∧ rep_ok thy b ∧
  dbtyped (sigof thy) f (Fun (carrier a) (carrier b)) ⇒
  dbtyped (sigof thy)
    (dblam z (carrier a) (arrow_map a b f (dbVar z (carrier a))))
    (Fun (carrier a) (carrier b))
Proof
  strip_tac >> imp_res_tac rep_ok_types >> irule dbtyped_lam
  >> simp[] >> irule arrow_map_typed >> simp[dbtyped_var]
QED

Theorem arrow_proj_typed:
  rep_ok thy a ∧ rep_ok thy b ⇒
  dbtyped (sigof thy) (arrow_proj a b)
    (Fun (Fun (carrier a) (carrier b)) (Fun (carrier a) (carrier b)))
Proof
  strip_tac >> imp_res_tac rep_ok_types >> simp[arrow_proj_def]
  >> irule dbtyped_lam >> simp[type_ok_def]
  >> irule arrow_body_typed >> simp[dbtyped_var, type_ok_def]
QED

Theorem dbVFREE_IN_project:
  closed_proj a ⇒
  (dbVFREE_IN (dbVar x ty) (project a t) ⇔ dbVFREE_IN (dbVar x ty) t)
Proof
  Cases_on `SND a` >> simp[closed_proj_def, dbclosed_def, project_def]
QED

Theorem arrow_proj_closed:
  closed_proj a ∧ closed_proj b ⇒ dbclosed (arrow_proj a b)
Proof
  simp[dbclosed_def, arrow_proj_def, dblam_def, arrow_map_def,
       dbVFREE_IN_bind, dbVFREE_IN_project] >> metis_tac[]
QED

Theorem arrow_proj_subst:
  closed_proj a ∧ closed_proj b ∧ ¬dbVFREE_IN (dbVar z (carrier a)) f ⇒
  let fn_ty = Fun (carrier a) (carrier b) in
  dbVSUBST [(f,dbVar «f» fn_ty)]
    (dblam «x» (carrier a)
       (arrow_map a b (dbVar «f» fn_ty) (dbVar «x» (carrier a)))) =
  dblam z (carrier a) (arrow_map a b f (dbVar z (carrier a)))
Proof
  simp[dblam_def, arrow_map_def, bind_project, bind_not_free,
       dbVSUBST_project, REV_ASSOCD]
QED

Theorem arrow_proj_beta:
  rep_ok thy a ∧ rep_ok thy b ∧
  dbtyped (sigof thy) f (Fun (carrier a) (carrier b)) ∧
  ¬dbVFREE_IN (dbVar z (carrier a)) f ⇒
  dbproves thy {}
    (dbeq (Fun (carrier a) (carrier b)) (dbComb (arrow_proj a b) f)
       (dblam z (carrier a) (arrow_map a b f (dbVar z (carrier a)))))
Proof
  strip_tac >> imp_res_tac rep_ok_types
  >> mp_tac (SRULE [LET_THM] arrow_proj_subst) >> simp[]
  >> disch_then (SUBST1_TAC o SYM)
  >> simp[arrow_proj_def, LET_THM] >> irule dbproves_beta
  >> simp[] >> irule arrow_body_typed >> simp[dbtyped_var, type_ok_def]
QED

Theorem arrow_map_subst:
  closed_proj a ∧ closed_proj b ∧ ¬dbVFREE_IN (dbVar z (carrier a)) f ⇒
  dbVSUBST [(x, dbVar z (carrier a))]
    (arrow_map a b f (dbVar z (carrier a))) = arrow_map a b f x
Proof
  simp[arrow_map_def, dbVSUBST_project, dbVSUBST_not_free, REV_ASSOCD]
QED

Theorem arrow_proj_apply:
  rep_ok thy a ∧ rep_ok thy b ∧
  dbtyped (sigof thy) f (Fun (carrier a) (carrier b)) ∧
  dbtyped (sigof thy) x (carrier a) ⇒
  dbproves thy {} (dbeq (carrier b)
    (dbComb (dbComb (arrow_proj a b) f) x) (arrow_map a b f x))
Proof
  strip_tac >> imp_res_tac rep_ok_types
  >> qspecl_then [`carrier a`,`{f}`] mp_tac db_fresh
  >> simp[] >> disch_then (qx_choose_then `z` assume_tac)
  >> irule dbproves_trans
  >> qexists_tac `dbComb (dblam z (carrier a)
       (arrow_map a b f (dbVar z (carrier a)))) x`
  >> conj_tac
  >- (irule dbproves_comb >> qexists_tac `carrier a` >> simp[dbproves_refl, arrow_proj_beta])
  >> mp_tac arrow_map_subst >> simp[] >> disch_then (SUBST1_TAC o SYM)
  >> irule dbproves_beta >> simp[] >> irule arrow_map_typed >> simp[dbtyped_var]
QED

Theorem arrow_map_project:
  rep_ok thy a ∧ rep_ok thy b ∧
  dbtyped (sigof thy) f (Fun (carrier a) (carrier b)) ∧
  dbtyped (sigof thy) x (carrier a) ⇒
  dbproves thy {} (dbeq (carrier b)
    (arrow_map a b (dbComb (arrow_proj a b) f) x) (arrow_map a b f x))
Proof
  strip_tac >> imp_res_tac rep_ok_types
  >> `represents thy b (arrow_map a b f x)` by (
    simp[arrow_map_def] >> irule (cj 1 rep_ok_project)
    >> simp[dbtyped_comb] >> qexists_tac `carrier a` >> simp[project_typed])
  >> irule dbproves_trans >> qexists_tac `project b (arrow_map a b f x)`
  >> reverse conj_tac >- fs[represents_def]
  >> PURE_REWRITE_TAC [arrow_map_def] >> irule project_cong >> simp[]
  >> irule dbproves_trans >> qexists_tac `arrow_map a b f (project a x)`
  >> simp[arrow_proj_apply, project_typed]
  >> simp[arrow_map_def] >> irule project_cong >> simp[]
  >> irule dbproves_comb >> qexists_tac `carrier a` >> simp[dbproves_refl]
  >> drule_all rep_ok_project >> simp[represents_def]
QED

Theorem arrow_proj_idem:
  rep_ok thy a ∧ rep_ok thy b ∧
  dbtyped (sigof thy) f (Fun (carrier a) (carrier b)) ⇒
  dbproves thy {} (dbeq (Fun (carrier a) (carrier b))
    (dbComb (arrow_proj a b) (dbComb (arrow_proj a b) f))
    (dbComb (arrow_proj a b) f))
Proof
  strip_tac >> imp_res_tac rep_ok_types
  >> qspecl_then [`carrier a`,`{f; dbComb (arrow_proj a b) f}`] mp_tac db_fresh
  >> simp[DISJ_IMP_THM, FORALL_AND_THM]
  >> disch_then (qx_choose_then `z` strip_assume_tac)
  >> irule dbproves_trans
  >> qexists_tac `dblam z (carrier a)
       (arrow_map a b (dbComb (arrow_proj a b) f) (dbVar z (carrier a)))`
  >> conj_tac
  >- (
    irule arrow_proj_beta >> simp[dbtyped_comb]
    >> qexists_tac `Fun (carrier a) (carrier b)` >> simp[arrow_proj_typed])
  >> irule dbproves_trans
  >> qexists_tac `dblam z (carrier a) (arrow_map a b f (dbVar z (carrier a)))`
  >> reverse conj_tac >- (irule dbproves_sym >> simp[arrow_proj_beta])
  >> irule dbproves_abs >> simp[] >> irule arrow_map_project >> simp[dbtyped_var]
QED

Theorem rep_ok_arrow:
  rep_ok thy a ∧ rep_ok thy b ⇒ rep_ok thy (arrow a b)
Proof
  strip_tac >> imp_res_tac rep_ok_types
  >> Cases_on `SND a = NONE ∧ SND b = NONE`
  >> simp[Once rep_ok_def, arrow_def, closed_proj_def, arrow_proj_closed,
          arrow_proj_typed, type_ok_def, represents_def, project_def,
          dbproves_refl, arrow_proj_idem]
QED

Theorem project_arrow_apply:
  rep_ok thy a ∧ rep_ok thy b ∧
  dbtyped (sigof thy) f (Fun (carrier a) (carrier b)) ∧
  dbtyped (sigof thy) x (carrier a) ⇒
  dbproves thy {} (dbeq (carrier b)
    (dbComb (project (arrow a b) f) x) (arrow_map a b f x))
Proof
  strip_tac >> imp_res_tac rep_ok_types
  >> Cases_on `SND a = NONE ∧ SND b = NONE`
  >> simp[arrow_def, project_def, arrow_proj_apply]
  >> simp[arrow_map_def, project_def]
  >> irule dbproves_refl >> simp[dbtyped_comb]
  >> qexists_tac `carrier a` >> simp[]
QED

Theorem arrow_carrier:
  carrier (arrow a b) = Fun (carrier a) (carrier b)
Proof
  simp[arrow_def]
QED

Theorem project_arrow_value:
  rep_ok thy a ∧ rep_ok thy b ∧
  dbtyped (sigof thy) f (Fun (carrier a) (carrier b)) ∧ represents thy a x ⇒
  dbproves thy {} (dbeq (carrier b)
    (dbComb (project (arrow a b) f) x) (project b (dbComb f x)))
Proof
  strip_tac >> imp_res_tac rep_ok_types >> imp_res_tac represents_typed
  >> irule dbproves_trans >> qexists_tac `arrow_map a b f x`
  >> simp[project_arrow_apply] >> simp[arrow_map_def] >> irule project_cong
  >> simp[] >> irule dbproves_comb >> qexists_tac `carrier a`
  >> fs[represents_def, dbproves_refl]
QED

Theorem represents_comb:
  rep_ok thy a ∧ rep_ok thy b ∧ represents thy (arrow a b) f ∧ represents thy a x ⇒
  represents thy b (dbComb f x)
Proof
  strip_tac >> imp_res_tac rep_ok_types >> imp_res_tac represents_typed
  >> fs[arrow_carrier] >> drule_all_then assume_tac project_arrow_value
  >> fs[represents_def, arrow_carrier]
  >> irule dbproves_trans >> qexists_tac `dbComb (project (arrow a b) f) x`
  >> conj_tac >- (irule dbproves_sym >> simp[])
  >> irule dbproves_comb >> qexists_tac `carrier a` >> simp[dbproves_refl]
QED

Theorem represents_lam:
  rep_ok thy a ∧ rep_ok thy b ∧ represents thy b t ∧
  dbproves thy {} (dbeq (carrier b)
    (dbVSUBST [(project a (dbVar z (carrier a)), dbVar z (carrier a))] t) t) ⇒
  represents thy (arrow a b) (dblam z (carrier a) t)
Proof
  strip_tac >> imp_res_tac rep_ok_types >> imp_res_tac represents_typed
  >> `dbtyped (sigof thy) (dblam z (carrier a) t) (Fun (carrier a) (carrier b))`
    by (irule dbtyped_lam >> simp[])
  >> Cases_on `SND a = NONE ∧ SND b = NONE`
  >> simp[represents_def, arrow_def, project_def, dbproves_refl]
  >> irule dbproves_trans
  >> qexists_tac `dblam z (carrier a)
       (arrow_map a b (dblam z (carrier a) t) (dbVar z (carrier a)))`
  >> conj_tac
  >- (irule arrow_proj_beta >> simp[dblam_def, dbVFREE_IN_bind])
  >> irule dbproves_abs >> simp[arrow_map_def]
  >> irule dbproves_trans >> qexists_tac `project b t`
  >> reverse conj_tac >- fs[represents_def]
  >> irule project_cong >> simp[]
  >> irule dbproves_trans
  >> qexists_tac `dbVSUBST [(project a (dbVar z (carrier a)), dbVar z (carrier a))] t`
  >> simp[] >> irule dbproves_beta >> simp[project_typed, dbtyped_var]
QED

Theorem arrow_plain:
  arrow (plain a) (plain b) = plain (Fun a b)
Proof
  simp[plain_def, arrow_def]
QED

(* Models from representations of the symbols. Function space and equality
   have fixed interpretations. *)

Definition rep_equal_def:
  rep_equal a =
    project (arrow a (arrow a (plain Bool))) (db (Equal (carrier a)))
End

Definition rep_signature_def:
  rep_signature (src:sig) dst d k ⇔
    is_std_sig src ∧ theory_ok dst ∧
    d Bool = plain Bool ∧ (∀a b. d (Fun a b) = arrow (d a) (d b)) ∧
    (∀a. type_ok (tysof src) a ⇒ rep_ok dst (d a)) ∧
    (∀n a. term_ok src (Const n a) ⇒ represents dst (d a) (k n a)) ∧
    (∀a. type_ok (tysof src) a ⇒
         k «=» (Fun a (Fun a Bool)) = rep_equal (d a))
End

Theorem rep_ok_bool:
  theory_ok thy ⇒ rep_ok thy (plain Bool)
Proof
  strip_tac >> irule rep_ok_plain >> drule theory_ok_sig
  >> simp[term_ok_clauses]
QED

Theorem project_binary:
  rep_ok thy a ∧ rep_ok thy b ∧ rep_ok thy c ∧
  dbtyped (sigof thy) f (Fun (carrier a) (Fun (carrier b) (carrier c))) ∧
  represents thy a x ∧ represents thy b y ⇒
  dbproves thy {} (dbeq (carrier c)
    (dbComb (dbComb (project (arrow a (arrow b c)) f) x) y)
    (project c (dbComb (dbComb f x) y)))
Proof
  strip_tac >> imp_res_tac represents_typed >> imp_res_tac rep_ok_types
  >> irule dbproves_trans
  >> qexists_tac `dbComb (project (arrow b c) (dbComb f x)) y`
  >> reverse conj_tac
  >- (
    irule project_arrow_value >> simp[dbtyped_comb]
    >> qexists_tac `carrier a` >> simp[])
  >> irule dbproves_comb >> qexists_tac `carrier b` >> simp[dbproves_refl]
  >> mp_tac (Q.INST [`b` |-> `arrow b c`] project_arrow_value)
  >> simp[rep_ok_arrow, arrow_carrier]
QED

Theorem dbtyped_equal:
  theory_ok thy ∧ type_ok (tysof thy) a ⇒
  dbtyped (sigof thy) (db (Equal a)) (Fun a (Fun a Bool))
Proof
  simp[dbtyped_const] >> strip_tac >> drule theory_ok_sig >> simp[term_ok_clauses]
QED

Theorem rep_equal_ok:
  rep_ok thy a ⇒ represents thy (arrow a (arrow a (plain Bool))) (rep_equal a)
Proof
  strip_tac >> imp_res_tac rep_ok_types >> PURE_REWRITE_TAC [rep_equal_def]
  >> irule (cj 1 rep_ok_project)
  >> simp[arrow_carrier, project_plain, rep_ok_arrow, rep_ok_bool,
          SRULE [] dbtyped_equal]
QED

Theorem rep_equal_apply:
  rep_ok thy a ∧ represents thy a x ∧ represents thy a y ⇒
  dbproves thy {} (dbeq Bool
    (dbComb (dbComb (rep_equal a) x) y) (dbeq (carrier a) x y))
Proof
  strip_tac >> imp_res_tac rep_ok_types
  >> mp_tac (Q.INST [`b` |-> `a`,`c` |-> `plain Bool`,
                     `f` |-> `db (Equal (carrier a))`] project_binary)
  >> simp[rep_equal_def, dbeq_def, rep_ok_bool, project_plain, SRULE [] dbtyped_equal]
QED

Theorem rep_signature_typed:
  rep_signature src dst d k ⇒ typed_map src (sigof dst) d k
Proof
  simp[rep_signature_def, typed_map_def, arrow_carrier]
  >> metis_tac[rep_ok_types, represents_typed, project_typed, arrow_carrier]
QED

Theorem translate_rep_abs:
  rep_signature src dst d k ∧ db_env src dst d v ∧
  type_ok (tysof src) a ∧ term_ok src t ∧
  (∀w. db_env src dst d w ⇒
       represents dst (d (typeof t)) (translate_term d k w t)) ⇒
  represents dst (arrow (d a) (d (typeof t)))
    (translate_term d k v (Abs (Var x a) t))
Proof
  strip_tac >> drule_then assume_tac rep_signature_typed
  >> `rep_ok dst (d a) ∧ rep_ok dst (d (typeof t))`
    by (fs[rep_signature_def] >> metis_tac[term_ok_type_ok])
  >> imp_res_tac rep_ok_types
  >> qspecl_then [`carrier (d a)`,`{translate_term d k v t}`] mp_tac db_fresh
  >> simp[Excl "db_def"] >> disch_then (qx_choose_then `z` assume_tac)
  >> imp_res_tac translate_Abs >> simp[Excl "db_def"]
  >> irule represents_lam >> simp[db_env_update, rep_ok_project, dbtyped_var]
  >> simp[dbtrans_update, dbVSUBST_project, REV_ASSOCD]
  >> irule dbtrans_update_cong >> qexistsl_tac [`carrier (d a)`,`z`]
  >> simp[GSYM represents_def, rep_ok_project, dbtyped_var]
  >> drule translate_typed >> disch_then irule
  >> simp[typed_env_update, db_env_typed, dbtyped_var]
QED

Theorem translate_rep:
  rep_signature src dst d k ⇒
  ∀t v. term_ok src t ∧ db_env src dst d v ⇒
    represents dst (d (typeof t)) (translate_term d k v t)
Proof
  strip_tac >> Induct >> rpt gen_tac >> strip_tac
  >~ [`term_ok _ (Var _ _)`] >- fs[dbtrans_def, db_env_def, term_ok_def]
  >~ [`term_ok _ (Const _ _)`] >- fs[dbtrans_def, rep_signature_def]
  >~ [`term_ok _ (Comb f arg)`] >- (
    `is_std_sig src` by fs[rep_signature_def]
    >> drule_all_then assume_tac term_ok_type_ok
    >> fs[term_ok_def, dbtrans_def] >> gs[rep_signature_def]
    >> irule represents_comb >> simp[] >> qexists_tac `d (typeof arg)`
    >> simp[term_ok_type_ok])
  >> gvs[term_ok_def, Excl "db_def"]
  >> `∀a b. d (Fun a b) = arrow (d a) (d b)` by fs[rep_signature_def]
  >> simp[Excl "db_def"] >> irule translate_rep_abs
  >> qexists_tac `src` >> simp[]
QED

Theorem translate_rep_eq:
  rep_signature src dst d k ∧ db_env src dst d v ∧ term_ok src (l === r) ⇒
  dbproves dst {}
    (dbeq Bool (translate_term d k v (l === r))
       (dbeq (carrier (d (typeof l))) (translate_term d k v l)
                                     (translate_term d k v r)))
Proof
  strip_tac >> drule_then assume_tac translate_rep
  >> fs[rep_signature_def]
  >> drule_then (fs o single) term_ok_equation
  >> simp[equation_def, dbtrans_def, term_ok_type_ok] >> irule rep_equal_apply
  >> simp[term_ok_type_ok] >> metis_tac[]
QED

Theorem rep_signature_model:
  rep_signature (sigof src) dst d k ∧
  (∀v p. db_env (sigof src) dst d v ∧ p ∈ axsof src ⇒
         dbproves dst {} (translate_term d k v p)) ⇒
  db_model src dst d k
Proof
  strip_tac >> drule_then assume_tac translate_rep
  >> drule_then assume_tac translate_rep_eq
  >> simp[db_model_def, rep_signature_typed]
  >> fs[rep_signature_def] >> rpt strip_tac
  >> irule (cj 1 rep_ok_project) >> simp[dbtyped_var]
  >> metis_tac[rep_ok_types]
QED

(* Parametric interpretations: typesem with representations as values. A
   constant occurrence is interpreted via the type parameters of its
   declared type, so other type variables cannot affect it. *)

Type rep_val = ``:mlstring -> representation``

Type ty_ops = ``:mlstring -> representation list -> representation``

Type tm_ops = ``:mlstring -> rep_val -> dbterm``

Definition restrict_val_def:
  restrict_val ty (ρ:rep_val) x =
    if MEM x (tyvars ty) then ρ x else plain Bool
End

Definition inst_val_def:
  inst_val d i x = d (TYPE_SUBST i (Tyvar x))
End

Definition const_rep_def:
  const_rep (s:sig) d (γ:tm_ops) n a =
    let ty = THE (FLOOKUP (tmsof s) n) in
    let i = @i. TYPE_SUBST i ty = a in
      γ n (restrict_val ty (inst_val d i))
End

Theorem const_rep_instance:
  FLOOKUP (tmsof s) n = SOME ty ⇒
  const_rep s d γ n (TYPE_SUBST i ty) =
  γ n (restrict_val ty (inst_val d i))
Proof
  strip_tac >> simp[const_rep_def, LET_THM]
  >> SELECT_ELIM_TAC >> conj_tac >- metis_tac[]
  >> simp[TYPE_SUBST_tyvars] >> rpt strip_tac >> AP_TERM_TAC
  >> simp[FUN_EQ_THM, restrict_val_def, inst_val_def]
  >> rw[] >> simp[]
QED

Theorem const_rep_subst:
  term_ok s (Const n a) ⇒
  const_rep s d γ n (TYPE_SUBST i a) = const_rep s (d o TYPE_SUBST i) γ n a
Proof
  rw[term_ok_def] >> simp[TYPE_SUBST_compose, const_rep_instance]
  >> rpt AP_TERM_TAC >> simp[FUN_EQ_THM, inst_val_def, GSYM TYPE_SUBST_compose]
QED

Theorem typesem_inst_val:
  typesem δ (inst_val (typesem δ ρ) i) = typesem δ ρ o TYPE_SUBST i
Proof
  simp[FUN_EQ_THM, Once typesem_TYPE_SUBST] >> gen_tac
  >> AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM, inst_val_def]
QED

Theorem typesem_restrict_val:
  typesem δ (restrict_val ty ρ) ty = typesem δ ρ ty
Proof
  irule typesem_tyvars >> simp[restrict_val_def]
QED

(* U specifies the admissible representations.  It can be restricted to
   plain ones when all type operators are uninterpreted. *)
Definition rep_types_def:
  rep_types U (s:sig) (dst:thy) (δ:ty_ops) ⇔
    theory_ok dst ∧ is_std_sig s ∧
    (∀a. U a ⇒ rep_ok dst a) ∧
    (∀a. type_ok (tysof dst) a ⇒ U (plain a)) ∧
    δ «bool» [] = plain Bool ∧ (∀a b. δ «fun» [a;b] = arrow a b) ∧
    ∀n ar args. FLOOKUP (tysof s) n = SOME ar ∧ LENGTH args = ar ∧
                EVERY U args ⇒ U (δ n args)
End

Definition rep_constants_def:
  rep_constants U (s:sig) dst δ (γ:tm_ops) ⇔
    (∀ρ. γ «=» ρ = rep_equal (ρ «A»)) ∧
    ∀n ty ρ. FLOOKUP (tmsof s) n = SOME ty ∧ (∀x. U (ρ x)) ⇒
             represents dst (typesem δ ρ ty) (γ n (restrict_val ty ρ))
End

Theorem rep_types_typesem:
  rep_types U s dst δ ∧ (∀x. U (ρ x)) ⇒
  ∀ty. type_ok (tysof s) ty ⇒ U (typesem δ ρ ty)
Proof
  strip_tac >> ho_match_mp_tac type_induction
  >> simp[type_ok_def, typesem_def, EVERY_MEM] >> rpt strip_tac
  >> fs[rep_types_def] >> first_x_assum irule >> simp[EVERY_MAP, EVERY_MEM]
QED

Theorem rep_types_inst:
  rep_types U s dst δ ∧ (∀x. U (ρ x)) ∧
  EVERY (type_ok (tysof s)) (MAP FST i) ⇒
  ∀x. U (inst_val (typesem δ ρ) i x)
Proof
  strip_tac >> gen_tac >> PURE_REWRITE_TAC [inst_val_def]
  >> irule rep_types_typesem >> conj_tac >- simp[]
  >> qexistsl_tac [`dst`,`s`]
  >> reverse conj_tac >- simp[]
  >> irule type_ok_TYPE_SUBST >> simp[type_ok_def]
QED

Theorem rep_types_instance:
  rep_types U s dst δ ∧ (∀x. U (ρ x)) ∧ type_ok (tysof s) (TYPE_SUBST i ty) ⇒
  ∀x. U (restrict_val ty (inst_val (typesem δ ρ) i) x)
Proof
  strip_tac >> mp_tac rep_types_typesem >> simp[] >> strip_tac
  >> drule_then assume_tac type_ok_TYPE_SUBST_imp
  >> rw[restrict_val_def, inst_val_def]
  >> fs[rep_types_def] >> drule theory_ok_sig >> simp[term_ok_clauses]
QED

Theorem restrict_val_idem:
  restrict_val ty (restrict_val ty ρ) = restrict_val ty ρ
Proof
  rw[FUN_EQ_THM, restrict_val_def]
QED

Theorem const_rep_ok:
  rep_types U s dst δ ∧ rep_constants U s dst δ γ ∧ (∀x. U (ρ x)) ∧
  term_ok s (Const n a) ⇒
  represents dst (typesem δ ρ a) (const_rep s (typesem δ ρ) γ n a)
Proof
  rw[term_ok_def, rep_constants_def] >> rename1 `TYPE_SUBST i ty`
  >> mp_tac rep_types_instance >> simp[const_rep_instance] >> strip_tac
  >> first_x_assum (qspecl_then
       [`n`,`ty`,`restrict_val ty (inst_val (typesem δ ρ) i)`] mp_tac)
  >> simp[restrict_val_idem, typesem_restrict_val, typesem_inst_val]
QED

Theorem const_rep_equal:
  is_std_sig s ∧ (∀ρ. γ «=» ρ = rep_equal (ρ «A»)) ⇒
  const_rep s d γ «=» (Fun a (Fun a Bool)) = rep_equal (d a)
Proof
  rw[is_std_sig_def]
  >> mp_tac (Q.INST [`n` |-> `«=»`, `i` |-> `[(a,Tyvar «A»)]`,
      `ty` |-> `Fun (Tyvar «A») (Fun (Tyvar «A») Bool)`] const_rep_instance)
  >> simp[restrict_val_def, inst_val_def, tyvars_def, MEM_FOLDR_LIST_UNION,
          REV_ASSOCD]
QED

Theorem translate_cong:
  (∀ty. type_ok (tysof s) ty ∧ set (tyvars ty) ⊆ vs ⇒ d ty = e ty) ∧
  (∀n ty. term_ok s (Const n ty) ∧ set (tyvars ty) ⊆ vs ⇒ k n ty = j n ty) ⇒
  ∀t env rs. term_ok s t ∧ set (tvars t) ⊆ vs ⇒
    dbtrans d k v rs (dbterm env t) = dbtrans e j v rs (dbterm env t)
Proof
  strip_tac >> Induct >> rpt gen_tac >> strip_tac
  >~ [`term_ok _ (Var _ _)`] >- (simp[dbterm_def] >> CASE_TAC >> simp[dbtrans_def])
  >~ [`term_ok _ (Const _ _)`] >- fs[dbterm_def, dbtrans_def, tvars_def]
  >> gvs[term_ok_def, tvars_def, dbterm_def, dbtrans_def, SUBSET_DEF, MEM_LIST_UNION]
QED

Theorem translate_term_cong:
  term_ok s t ∧
  (∀ty. type_ok (tysof s) ty ⇒ d ty = e ty) ∧
  (∀n ty. term_ok s (Const n ty) ⇒ k n ty = j n ty) ⇒
  translate_term d k v t = translate_term e j v t
Proof
  strip_tac >> PURE_REWRITE_TAC [GSYM dbterm_db]
  >> irule translate_cong >> qexistsl_tac [`s`,`UNIV`] >> simp[]
QED

Theorem instance_signature:
  rep_types U s dst δ ∧ rep_constants U s dst δ γ ∧ (∀x. U (ρ x)) ∧
  (∀n a. term_ok s (Const n a) ⇒ k n a = const_rep s (typesem δ ρ) γ n a) ⇒
  rep_signature s dst (typesem δ ρ) k
Proof
  strip_tac >> mp_tac rep_types_typesem >> simp[] >> strip_tac
  >> simp[rep_signature_def] >> rpt conj_tac
  >> rpt strip_tac
  >~ [`represents _ _ _`] >- (irule const_rep_ok >> metis_tac[])
  >~ [`_ = rep_equal _`] >- (
    fs[rep_types_def, rep_constants_def] >> simp[term_ok_clauses, const_rep_equal])
  >> fs[rep_types_def, typesem_def]
QED

Overload rep_term =
  ``λs δ γ ρ v. translate_term (typesem δ ρ) (const_rep s (typesem δ ρ) γ) v``

Definition rep_model_def:
  rep_model U (src:thy) dst δ γ ⇔
    theory_ok src ∧ rep_types U (sigof src) dst δ ∧
    rep_constants U (sigof src) dst δ γ ∧
    ∀ρ v p. (∀x. U (ρ x)) ∧ db_env (sigof src) dst (typesem δ ρ) v ∧
           p ∈ axsof src ⇒
           dbproves dst {} (rep_term (sigof src) δ γ ρ v p)
End

Theorem rep_model_instance:
  rep_model U src dst δ γ ∧ (∀x. U (ρ x)) ∧
  (∀n a. term_ok (sigof src) (Const n a) ⇒
         k n a = const_rep (sigof src) (typesem δ ρ) γ n a) ⇒
  db_model src dst (typesem δ ρ) k
Proof
  strip_tac >> irule rep_signature_model >> fs[rep_model_def]
  >> reverse conj_tac >- (irule instance_signature >> metis_tac[])
  >> rpt strip_tac
  >> `translate_term (typesem δ ρ) k v p = rep_term (sigof src) δ γ ρ v p` by (
    irule translate_term_cong >> qexists_tac `sigof src` >> fs[theory_ok_def])
  >> simp[]
QED

Theorem rep_model_models:
  rep_model U src dst δ γ ∧ (∀x. U (ρ x)) ⇒
  db_models src dst (typesem δ ρ) (const_rep (sigof src) (typesem δ ρ) γ)
Proof
  strip_tac >> simp[db_models_def] >> rpt strip_tac
  >> ONCE_REWRITE_TAC [GSYM typesem_inst_val]
  >> irule rep_model_instance
  >> qexistsl_tac [`U`,`γ`] >> simp[typesem_inst_val, const_rep_subst]
  >> irule rep_types_inst >> fs[rep_model_def] >> metis_tac[]
QED

Theorem const_rep_tyvars:
  term_ok s (Const n a) ∧ (∀x. MEM x (tyvars a) ⇒ ρ x = σ x) ⇒
  const_rep s (typesem δ ρ) γ n a = const_rep s (typesem δ σ) γ n a
Proof
  rw[term_ok_def] >> simp[const_rep_instance] >> AP_TERM_TAC
  >> rw[FUN_EQ_THM, restrict_val_def, inst_val_def]
  >> IF_CASES_TAC >> simp[] >> irule typesem_tyvars
  >> fs[SRULE [EXTENSION] tyvars_TYPE_SUBST] >> metis_tac[]
QED

Theorem rep_term_tyvars:
  term_ok s t ∧ (∀x. MEM x (tvars t) ⇒ ρ x = σ x) ⇒
  rep_term s δ γ ρ v t = rep_term s δ γ σ v t
Proof
  strip_tac >> PURE_REWRITE_TAC [GSYM dbterm_db]
  >> irule translate_cong >> qexistsl_tac [`s`,`set (tvars t)`]
  >> simp[SUBSET_DEF] >> metis_tac[typesem_tyvars, const_rep_tyvars]
QED

Theorem translate_closed:
  CLOSED t ∧ welltyped t ⇒ translate_term d k v t = translate_term d k w t
Proof
  strip_tac >> irule dbtrans_frees
  >> drule_then (fn th => simp[SRULE [] (Q.SPEC `Var x ty` th)]) dbVFREE_IN_VFREE_IN
  >> fs[CLOSED_def]
QED

(* Extending an interpretation by one update: only the new symbols and the
   new axioms have to be checked. *)

Definition same_ops_def:
  same_ops (s:sig) (δ:ty_ops) (γ:tm_ops) ε κ ⇔
    (∀n. n ∈ FDOM (tysof s) ⇒ ε n = δ n) ∧
    (∀n. n ∈ FDOM (tmsof s) ⇒ κ n = γ n)
End

Theorem same_ops_typesem:
  same_ops s δ γ ε κ ⇒
  ∀ty. type_ok (tysof s) ty ⇒ typesem ε ρ ty = typesem δ ρ ty
Proof
  strip_tac >> ho_match_mp_tac type_induction
  >> simp[type_ok_def, typesem_def, EVERY_MEM] >> rpt strip_tac
  >> fs[same_ops_def, FLOOKUP_DEF] >> AP_TERM_TAC >> rw[MAP_EQ_f]
QED

Theorem same_ops_const:
  same_ops s δ γ ε κ ∧ tmsof s ⊑ tmsof t ∧ term_ok s (Const n a) ⇒
  const_rep t (typesem ε ρ) κ n a = const_rep s (typesem δ ρ) γ n a
Proof
  rw[term_ok_def] >> drule_all_then assume_tac FLOOKUP_SUBMAP
  >> simp[const_rep_instance] >> drule_then assume_tac type_ok_TYPE_SUBST_imp
  >> mp_tac same_ops_typesem >> simp[] >> strip_tac
  >> `κ n = γ n` by fs[same_ops_def, FLOOKUP_DEF]
  >> simp[] >> AP_TERM_TAC
  >> simp[FUN_EQ_THM, restrict_val_def, inst_val_def]
  >> gen_tac >> IF_CASES_TAC >> simp[]
QED

Theorem same_ops_term:
  same_ops s δ γ ε κ ∧ tmsof s ⊑ tmsof t ∧ term_ok s p ⇒
  rep_term t ε κ ρ v p = rep_term s δ γ ρ v p
Proof
  strip_tac >> irule translate_term_cong >> qexists_tac `s`
  >> metis_tac[same_ops_typesem, same_ops_const]
QED

Theorem same_ops_env:
  same_ops s δ γ ε κ ∧ tysof s ⊑ tysof t ∧ db_env t dst (typesem ε ρ) v ⇒
  db_env s dst (typesem δ ρ) v
Proof
  rw[db_env_def] >> metis_tac[type_ok_extend, same_ops_typesem]
QED

Theorem lookup_step:
  FLOOKUP (alist_to_fmap (news ++ olds)) n = SOME v ⇒
  MEM (n,v) news ∨ FLOOKUP (alist_to_fmap olds) n = SOME v
Proof
  simp[ALOOKUP_APPEND] >> CASE_TAC >> simp[] >> metis_tac[ALOOKUP_MEM]
QED

Theorem same_ops_std:
  same_ops s δ γ ε κ ∧ is_std_sig s ⇒
  ε «bool» = δ «bool» ∧ ε «fun» = δ «fun» ∧ κ «=» = γ «=»
Proof
  simp[same_ops_def, is_std_sig_def, FLOOKUP_DEF] >> metis_tac[]
QED

Theorem rep_types_step:
  u updates ctxt ∧ theory_ok (thyof ctxt) ∧
  rep_types U (sigof ctxt) dst δ ∧ same_ops (sigof ctxt) δ γ ε κ ∧
  (∀n ar args. MEM (n,ar) (types_of_upd u) ∧ LENGTH args = ar ∧ EVERY U args ⇒
               U (ε n args)) ⇒
  rep_types U (sigof (u::ctxt)) dst ε
Proof
  strip_tac
  >> `is_std_sig (sigof (u::ctxt))` by metis_tac[updates_theory_ok, theory_ok_sig, FST]
  >> `is_std_sig (sigof ctxt)` by fs[rep_types_def]
  >> drule_all_then strip_assume_tac same_ops_std
  >> fs[rep_types_def] >> rpt strip_tac
  >> drule (PURE_REWRITE_RULE [alist_to_fmap_APPEND] lookup_step)
  >> strip_tac >- simp[]
  >> `ε n = δ n` by fs[same_ops_def, FLOOKUP_DEF]
  >> fs[]
QED

Theorem theory_lookup_ok:
  theory_ok thy ∧ FLOOKUP (tmsof thy) n = SOME ty ⇒ type_ok (tysof thy) ty
Proof
  simp[theory_ok_def, FRANGE_FLOOKUP] >> metis_tac[]
QED

Theorem rep_constants_step:
  theory_ok (thyof ctxt) ∧ rep_constants U (sigof ctxt) dst δ γ ∧
  same_ops (sigof ctxt) δ γ ε κ ∧
  (∀n ty ρ. MEM (n,ty) (consts_of_upd u) ∧ (∀x. U (ρ x)) ⇒
            represents dst (typesem ε ρ ty) (κ n (restrict_val ty ρ))) ⇒
  rep_constants U (sigof (u::ctxt)) dst ε κ
Proof
  strip_tac
  >> `is_std_sig (sigof ctxt)` by metis_tac[theory_ok_sig, FST]
  >> drule_all_then strip_assume_tac same_ops_std
  >> fs[rep_constants_def] >> rpt strip_tac
  >> drule (PURE_REWRITE_RULE [alist_to_fmap_APPEND] lookup_step)
  >> strip_tac >- simp[]
  >> `κ n = γ n` by fs[same_ops_def, FLOOKUP_DEF]
  >> `type_ok (tysof ctxt) ty` by (fs[theory_ok_def, FRANGE_FLOOKUP] >> metis_tac[])
  >> `typesem ε ρ ty = typesem δ ρ ty` by metis_tac[same_ops_typesem, FST]
  >> fs[]
QED

Theorem rep_model_old:
  u updates ctxt ∧ rep_model U (thyof ctxt) dst δ γ ∧
  same_ops (sigof ctxt) δ γ ε κ ∧ (∀x. U (ρ x)) ∧
  db_env (sigof (u::ctxt)) dst (typesem ε ρ) v ∧ p ∈ axsof ctxt ⇒
  dbproves dst {} (rep_term (sigof (u::ctxt)) ε κ ρ v p)
Proof
  strip_tac >> drule_then strip_assume_tac update_submaps
  >> `term_ok (sigof ctxt) p` by fs[rep_model_def, theory_ok_def]
  >> `db_env (sigof ctxt) dst (typesem δ ρ) v` by metis_tac[same_ops_env, FST]
  >> `rep_term (sigof (u::ctxt)) ε κ ρ v p = rep_term (sigof ctxt) δ γ ρ v p`
    by metis_tac[same_ops_term, SND]
  >> fs[rep_model_def]
QED

Theorem rep_model_step:
  u updates ctxt ∧ rep_model U (thyof ctxt) dst δ γ ∧
  same_ops (sigof ctxt) δ γ ε κ ∧
  (∀n ar args. MEM (n,ar) (types_of_upd u) ∧ LENGTH args = ar ∧ EVERY U args ⇒
               U (ε n args)) ∧
  (∀n ty ρ. MEM (n,ty) (consts_of_upd u) ∧ (∀x. U (ρ x)) ⇒
            represents dst (typesem ε ρ ty) (κ n (restrict_val ty ρ))) ∧
  (∀ρ v p. (∀x. U (ρ x)) ∧ db_env (sigof (u::ctxt)) dst (typesem ε ρ) v ∧
           MEM p (axioms_of_upd u) ∧
           rep_signature (sigof (u::ctxt)) dst (typesem ε ρ)
             (const_rep (sigof (u::ctxt)) (typesem ε ρ) κ) ⇒
           dbproves dst {} (rep_term (sigof (u::ctxt)) ε κ ρ v p)) ⇒
  rep_model U (thyof (u::ctxt)) dst ε κ
Proof
  strip_tac
  >> qpat_assum `rep_model _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [rep_model_def, FST, SND])
  >> drule_all_then assume_tac rep_types_step
  >> drule_all_then assume_tac rep_constants_step
  >> drule_then (drule_then assume_tac) updates_theory_ok
  >> PURE_REWRITE_TAC [rep_model_def, FST, SND]
  >> rpt (conj_tac THEN1 first_assum ACCEPT_TAC)
  >> rpt gen_tac >> strip_tac
  >> Cases_on `MEM p (axioms_of_upd u)`
  >- (
    first_x_assum irule >> rpt (conj_tac THEN1 first_assum ACCEPT_TAC)
    >> irule instance_signature >> qexistsl_tac [`U`,`κ`] >> simp[])
  >> `MEM p (axiom_list ctxt)` by fs[]
  >> drule_all_then ACCEPT_TAC rep_model_old
QED

Theorem rep_model_new_type:
  NewType n ar updates ctxt ∧ rep_model U (thyof ctxt) dst δ γ ∧
  (∀args. LENGTH args = ar ∧ EVERY U args ⇒ U (opn args)) ⇒
  rep_model U (thyof (NewType n ar::ctxt)) dst ((n =+ opn) δ) γ
Proof
  strip_tac >> irule rep_model_step
  >> simp[conexts_of_upd_def]
  >> qexistsl_tac [`γ`,`δ`] >> simp[same_ops_def, combinTheory.APPLY_UPDATE_THM]
  >> fs[updates_cases] >> metis_tac[]
QED

Theorem rep_model_new_const:
  NewConst n ty updates ctxt ∧ rep_model U (thyof ctxt) dst δ γ ∧
  (∀ρ. (∀x. U (ρ x)) ⇒ represents dst (typesem δ ρ ty) (opn (restrict_val ty ρ))) ⇒
  rep_model U (thyof (NewConst n ty::ctxt)) dst δ ((n =+ opn) γ)
Proof
  strip_tac >> irule rep_model_step >> simp[conexts_of_upd_def]
  >> qexistsl_tac [`γ`,`δ`] >> simp[same_ops_def, combinTheory.APPLY_UPDATE_THM]
  >> fs[updates_cases] >> metis_tac[]
QED

Theorem rep_model_axiom:
  NewAxiom p updates ctxt ∧ rep_model U (thyof ctxt) dst δ γ ∧
  (∀ρ v. (∀x. U (ρ x)) ∧ db_env (sigof ctxt) dst (typesem δ ρ) v ⇒
         dbproves dst {} (rep_term (sigof ctxt) δ γ ρ v p)) ⇒
  rep_model U (thyof (NewAxiom p::ctxt)) dst δ γ
Proof
  strip_tac >> irule rep_model_step >> simp[conexts_of_upd_def, same_ops_def]
  >> qexistsl_tac [`γ`,`δ`] >> simp[]
QED

Definition rep_base_def:
  rep_base U (dst:thy) ⇔
    theory_ok dst ∧ (∀a. U a ⇒ rep_ok dst a) ∧
    (∀a. type_ok (tysof dst) a ⇒ U (plain a)) ∧
    (∀a b. U a ∧ U b ⇒ U (arrow a b))
End

Definition initial_types_def:
  initial_types n args =
    if n = «fun» then arrow (HD args) (HD (TL args)) else plain Bool
End

Definition initial_constants_def:
  initial_constants (n:mlstring) (ρ:rep_val) = rep_equal (ρ «A»)
End

Theorem rep_initial_types:
  rep_base U dst ⇒ rep_types U (sigof init_ctxt) dst initial_types
Proof
  strip_tac >> mp_tac (MATCH_MP theory_ok_sig init_theory_ok)
  >> fs[rep_base_def, rep_types_def, initial_types_def]
  >> drule theory_ok_sig >> simp[term_ok_clauses]
  >> rpt strip_tac >> IF_CASES_TAC >> simp[term_ok_clauses]
  >> gvs[init_ctxt_def, LENGTH_EQ_NUM_compute]
QED

Theorem rep_initial_constants:
  rep_base U dst ⇒
  rep_constants U (sigof init_ctxt) dst initial_types initial_constants
Proof
  rw[rep_base_def, rep_constants_def, init_ctxt_def, initial_constants_def]
  >> gvs[FLOOKUP_UPDATE, AllCaseEqs(), typesem_def, initial_types_def, restrict_val_def, tyvars_def,
         MEM_FOLDR_LIST_UNION, rep_equal_ok]
QED

Theorem rep_model_initial:
  rep_base U dst ⇒ rep_model U (thyof init_ctxt) dst initial_types initial_constants
Proof
  simp[rep_model_def, init_theory_ok, rep_initial_types, rep_initial_constants]
  >> simp[init_ctxt_def, conexts_of_upd_def]
QED
