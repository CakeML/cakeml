(*
  Candle derivations modulo alpha equivalence, translation of terms between
  signatures, and transport of derivations along a syntactic model of one
  theory in another.
*)
Theory holPruneModel
Ancestors
  holSyntaxLib holSyntax holSyntaxExtra
Libs
  preamble

(* Derivability modulo alpha equivalence. The hypotheses are an upper bound
   on the assumptions used, so weakening needs no reasoning about sorted
   hypothesis lists. *)

Definition dbtyped_def:
  dbtyped sig b ty ⇔
    ∃t. db t = b ∧ term_ok sig t ∧ typeof t = ty
End

Definition dbproves_def:
  dbproves thy H b ⇔
    ∃h t. (thy,h) |- t ∧ db t = b ∧ IMAGE db (set h) ⊆ H
End

Definition dbeq_def:
  dbeq ty l r = dbComb (dbComb (db (Equal ty)) l) r
End

Definition dblam_def:
  dblam x ty t = dbAbs ty (bind (x,ty) 0 t)
End

Theorem db_equation:
  db (l === r) = dbeq (typeof l) (db l) (db r)
Proof
  simp[equation_def, dbeq_def]
QED

Theorem dbtyped_db:
  welltyped t ⇒ (dbtyped sig (db t) ty ⇔ term_ok sig t ∧ typeof t = ty)
Proof
  rw[dbtyped_def, EQ_IMP_THM]
  >> metis_tac[term_ok_welltyped, ACONV_db, term_ok_aconv, ACONV_TYPE]
QED

Theorem dbproves_db:
  hypset_ok h ∧ welltyped c ∧
  EVERY (λp. term_ok (sigof thy) p ∧ p has_type Bool) h ⇒
  (dbproves thy (IMAGE db (set h)) (db c) ⇔ (thy,h) |- c)
Proof
  strip_tac >> reverse eq_tac
  >- (rw[dbproves_def] >> qexistsl_tac [`h`,`c`] >> simp[])
  >> rw[dbproves_def]
  >> irule proves_ACONV >> first_assum $ irule_at Any
  >> drule_then assume_tac proves_term_ok
  >> fs[EVERY_MEM, EXISTS_MEM, SUBSET_DEF, PULL_EXISTS]
  >> metis_tac[ACONV_db, term_ok_welltyped]
QED

Theorem db_Comb_eq:
  db t = dbComb f x ⇔ ∃u v. t = Comb u v ∧ db u = f ∧ db v = x
Proof
  Cases_on `t` >> simp[]
QED

Theorem db_Const_eq:
  db t = dbConst n ty ⇔ t = Const n ty
Proof
  Cases_on `t` >> simp[]
QED

Theorem dbproves_eq:
  dbproves thy H (dbeq ty l r) ⇔
    ∃h s t. (thy,h) |- s === t ∧ IMAGE db (set h) ⊆ H ∧
            db s = l ∧ db t = r ∧ typeof s = ty ∧ typeof t = ty ∧
            term_ok (sigof thy) s ∧ term_ok (sigof thy) t
Proof
  simp[dbproves_def, dbeq_def, db_Comb_eq, db_Const_eq, equation_def]
  >> reverse eq_tac
  >- (strip_tac >> gvs[] >> first_assum $ irule_at (Pos hd) >> simp[])
  >> strip_tac >> gvs[]
  >> rename1 `(thy,h) |- Comb (Comb (Equal ty) a) b`
  >> qexistsl_tac [`h`,`a`,`b`]
  >> drule_then assume_tac proves_term_ok
  >> gvs[term_ok_def]
QED

Theorem dbproves_weaken:
  dbproves thy H c ∧ H ⊆ G ⇒ dbproves thy G c
Proof
  rw[dbproves_def] >> metis_tac[SUBSET_TRANS]
QED

Theorem dbproves_lift:
  dbproves thy {} p ⇒ dbproves thy H p
Proof
  metis_tac[dbproves_weaken, EMPTY_SUBSET]
QED

Theorem dbproves_refl:
  theory_ok thy ∧ dbtyped (sigof thy) t ty ⇒ dbproves thy H (dbeq ty t t)
Proof
  rw[dbtyped_def, dbproves_eq] >> irule_at Any proves_REFL >> simp[]
  >> first_assum $ irule_at Any >> simp[]
QED

Theorem dbproves_assume:
  theory_ok thy ∧ dbtyped (sigof thy) p Bool ∧ p ∈ H ⇒ dbproves thy H p
Proof
  rw[dbtyped_def, dbproves_def] >> irule_at Any proves_ASSUME
  >> first_assum $ irule_at Any >> simp[]
  >> metis_tac[term_ok_welltyped, WELLTYPED]
QED

Theorem dbproves_sym:
  dbproves thy H (dbeq ty l r) ⇒ dbproves thy H (dbeq ty r l)
Proof
  rw[dbproves_eq] >> metis_tac[sym_equation]
QED

Theorem db_TERM_UNION:
  IMAGE db (set h) ⊆ H ∧ IMAGE db (set k) ⊆ H ⇒
  IMAGE db (set (TERM_UNION h k)) ⊆ H
Proof
  simp[SUBSET_DEF, PULL_EXISTS] >> metis_tac[MEM_TERM_UNION_imp]
QED

Theorem dbproves_eq_mp:
  dbproves thy H (dbeq Bool p q) ∧ dbproves thy H p ⇒ dbproves thy H q
Proof
  simp[dbproves_eq] >> rw[dbproves_def]
  >> irule_at (Pos hd) proves_EQ_MP
  >> rpt (first_assum $ irule_at (Pos hd)) >> simp[]
  >> imp_res_tac proves_term_ok >> fs[]
  >> metis_tac[ACONV_db, term_ok_welltyped, db_TERM_UNION]
QED

Theorem dbproves_trans:
  dbproves thy H (dbeq ty l m) ∧ dbproves thy H (dbeq ty m r) ⇒
  dbproves thy H (dbeq ty l r)
Proof
  rw[dbproves_eq]
  >> irule_at (Pos hd) trans_equation
  >> rpt (first_x_assum $ irule_at (Pos hd)) >> simp[]
  >> metis_tac[ACONV_db, term_ok_welltyped, db_TERM_UNION]
QED

Theorem dbproves_comb:
  dbproves thy H (dbeq (Fun a b) f g) ∧ dbproves thy H (dbeq a x y) ⇒
  dbproves thy H (dbeq b (dbComb f x) (dbComb g y))
Proof
  rw[dbproves_eq]
  >> irule_at (Pos hd) proves_MK_COMB
  >> last_x_assum $ irule_at (Pos hd)
  >> first_assum $ irule_at (Pos hd)
  >> imp_res_tac term_ok_welltyped
  >> simp[term_ok_def, db_TERM_UNION]
QED

Theorem dbproves_abs:
  dbproves thy H (dbeq b l r) ∧ type_ok (tysof thy) a ∧
  (∀p. p ∈ H ⇒ ¬dbVFREE_IN (dbVar x a) p) ⇒
  dbproves thy H (dbeq (Fun a b) (dblam x a l) (dblam x a r))
Proof
  rw[dbproves_eq, dblam_def]
  >> irule_at (Pos hd) proves_ABS
  >> first_assum $ irule_at Any
  >> simp[term_ok_def, EXISTS_MEM]
  >> qexists_tac `x` >> qpat_assum `_ |- _` (irule_at Any) >> simp[EVERY_MEM]
  >> drule_then assume_tac proves_term_ok
  >> fs[EVERY_MEM, SUBSET_DEF, PULL_EXISTS]
  >> qx_gen_tac `p` >> strip_tac
  >> qspecl_then [`p`,`Var x a`] mp_tac dbVFREE_IN_VFREE_IN
  >> simp[] >> metis_tac[term_ok_welltyped]
QED

Theorem db_TERM_REMOVE:
  (thy,h) |- p ∧ welltyped q ∧ IMAGE db (set h) ⊆ db q INSERT H ⇒
  IMAGE db (set (TERM_REMOVE q h)) ⊆ H
Proof
  strip_tac >> drule_then assume_tac proves_term_ok
  >> fs[EVERY_MEM, SUBSET_DEF, PULL_EXISTS]
  >> metis_tac[MEM_TERM_REMOVE_imp, ACONV_db, term_ok_welltyped]
QED

Theorem dbproves_deduct:
  dbproves thy (q INSERT H) p ∧ dbproves thy (p INSERT H) q ⇒
  dbproves thy H (dbeq Bool p q)
Proof
  simp[dbproves_eq] >> rw[dbproves_def]
  >> irule_at (Pos hd) proves_DEDUCT_ANTISYM
  >> last_assum $ irule_at (Pos hd)
  >> first_assum $ irule_at (Pos hd)
  >> imp_res_tac proves_term_ok >> fs[]
  >> imp_res_tac WELLTYPED_LEMMA >> simp[]
  >> irule db_TERM_UNION >> metis_tac[db_TERM_REMOVE, term_ok_welltyped]
QED

Theorem dbtyped_var:
  dbtyped sig (dbVar x ty) a ⇔ type_ok (tysof sig) ty ∧ ty = a
Proof
  mp_tac (Q.INST [`t` |-> `Var x ty`, `ty` |-> `a`] dbtyped_db) >> simp[term_ok_def]
QED

Theorem dbtyped_const:
  dbtyped sig (dbConst x ty) a ⇔ term_ok sig (Const x ty) ∧ ty = a
Proof
  simp[dbtyped_def, db_Const_eq]
QED

Theorem dbtyped_comb:
  dbtyped sig (dbComb f x) b ⇔
  ∃a. dbtyped sig f (Fun a b) ∧ dbtyped sig x a
Proof
  rw[dbtyped_def, db_Comb_eq, EQ_IMP_THM] >> gvs[term_ok_def]
  >~ [`welltyped _`] >- metis_tac[]
  >> rename1 `typeof g = Fun (typeof y) _`
  >> qexists_tac `Comb g y` >> imp_res_tac term_ok_welltyped >> simp[term_ok_def]
QED

Theorem dbtyped_lam:
  type_ok (tysof sig) a ∧ dbtyped sig b ty ⇒
  dbtyped sig (dblam x a b) (Fun a ty)
Proof
  rw[dbtyped_def, dblam_def] >> rename1 `term_ok sig tm`
  >> qexists_tac `Abs (Var x a) tm` >> simp[term_ok_def]
QED

Theorem db_VSUBST:
  welltyped t ∧ welltyped u ⇒
  db (VSUBST [(u, Var x a)] t) = dbVSUBST [(db u, dbVar x a)] (db t)
Proof
  strip_tac >> qspecl_then [`t`,`[(u,Var x a)]`] mp_tac VSUBST_dbVSUBST >> simp[]
QED

Theorem dbproves_subst:
  dbproves thy H p ∧ dbtyped (sigof thy) u a ⇒
  dbproves thy (IMAGE (dbVSUBST [(u,dbVar x a)]) H)
               (dbVSUBST [(u,dbVar x a)] p)
Proof
  rw[dbtyped_def, dbproves_def]
  >> rename1 `term_ok (sigof thy) v`
  >> irule_at (Pos hd) proves_INST
  >> qexists_tac `[(v, Var x (typeof v))]`
  >> first_assum $ irule_at Any >> simp[]
  >> drule_then assume_tac proves_term_ok
  >> fs[EVERY_MEM, SUBSET_DEF, PULL_EXISTS]
  >> imp_res_tac term_ok_welltyped
  >> simp[db_VSUBST, GSYM WELLTYPED]
  >> rpt strip_tac >> drule_then strip_assume_tac MEM_TERM_IMAGE_imp
  >> gvs[] >> metis_tac[term_ok_welltyped, db_VSUBST]
QED

Theorem dbVSUBST_not_free:
  ¬dbVFREE_IN (dbVar x a) b ⇒ dbVSUBST [(v,dbVar x a)] b = b
Proof
  Induct_on `b` >> rw[REV_ASSOCD] >> fs[]
QED

Theorem dbproves_beta_var:
  theory_ok thy ∧ type_ok (tysof thy) a ∧ dbtyped (sigof thy) t b ⇒
  dbproves thy {} (dbeq b (dbComb (dblam x a t) (dbVar x a)) t)
Proof
  rw[dbtyped_def, dbproves_def, dblam_def]
  >> irule_at (Pos hd) proves_BETA
  >> qexists_tac `x` >> simp[db_equation]
  >> rpt (first_assum $ irule_at (Pos hd))
  >> simp[]
QED

Theorem dbtyped_type_ok:
  theory_ok thy ∧ dbtyped (sigof thy) t a ⇒ type_ok (tysof thy) a
Proof
  rw[dbtyped_def] >> metis_tac[term_ok_type_ok, theory_ok_sig]
QED

Theorem dbproves_beta:
  theory_ok thy ∧ dbtyped (sigof thy) t b ∧ dbtyped (sigof thy) v a ⇒
  dbproves thy H (dbeq b (dbComb (dblam x a t) v)
                         (dbVSUBST [(v,dbVar x a)] t))
Proof
  strip_tac
  >> `type_ok (tysof thy) a` by metis_tac[dbtyped_type_ok]
  >> `dbproves thy {} (dbeq b (dbComb (dblam x a t) (dbVar x a)) t)`
    by (irule dbproves_beta_var >> simp[])
  >> drule_all_then (qspec_then `x` mp_tac) dbproves_subst
  >> simp[dbeq_def, dblam_def, REV_ASSOCD, dbVSUBST_not_free, dbVFREE_IN_bind]
  >> metis_tac[dbproves_lift]
QED

Theorem dbproves_typed:
  dbproves thy H p ⇒ theory_ok thy ∧ dbtyped (sigof thy) p Bool
Proof
  rw[dbproves_def, dbtyped_def] >> imp_res_tac proves_term_ok
  >> imp_res_tac proves_theory_ok >> fs[] >> metis_tac[WELLTYPED_LEMMA]
QED

Theorem dbproves_eq_typed:
  dbproves thy H (dbeq ty l r) ⇒
  dbtyped (sigof thy) l ty ∧ dbtyped (sigof thy) r ty
Proof
  rw[dbproves_eq, dbtyped_def] >> metis_tac[]
QED

Theorem dbproves_inst_type:
  dbproves thy H p ∧ EVERY (type_ok (tysof thy)) (MAP FST i) ⇒
  dbproves thy (IMAGE (dbINST i) H) (dbINST i p)
Proof
  rw[dbproves_def]
  >> irule_at (Pos hd) proves_INST_TYPE
  >> qexists_tac `i` >> qpat_assum `_ |- _` (irule_at Any)
  >> drule_then assume_tac proves_term_ok
  >> fs[EVERY_MEM, SUBSET_DEF, PULL_EXISTS]
  >> imp_res_tac term_ok_welltyped >> simp[INST_dbINST]
  >> rpt strip_tac >> drule_then strip_assume_tac MEM_TERM_IMAGE_imp
  >> gvs[] >> metis_tac[term_ok_welltyped, INST_dbINST]
QED

Theorem dbproves_axiom:
  theory_ok thy ∧ p ∈ axsof thy ⇒ dbproves thy H (db p)
Proof
  rw[dbproves_def] >> qexistsl_tac [`[]`,`p`] >> simp[proves_axioms]
QED

(* Translation of terms. A type is represented by a carrier and an optional
   projection onto its intended elements. *)

Type representation = ``:type # dbterm option``

Overload carrier = ``FST : representation -> type``

Definition plain_def:
  plain ty = (ty,NONE) : representation
End

Definition project_def:
  project (d:representation) t =
    case SND d of NONE => t | SOME f => dbComb f t
End

Definition dbclosed_def:
  dbclosed t ⇔ ∀x ty. ¬dbVFREE_IN (dbVar x ty) t
End

Definition closed_proj_def:
  closed_proj (d:representation) ⇔ ∀f. SND d = SOME f ⇒ dbclosed f
End

(* env holds the representations of the enclosing binders, innermost first.
   Free variables are interpreted by v, bound ones by projection. *)
Definition dbtrans_def:
  dbtrans d k v env (dbVar x a) = v (x,a) ∧
  dbtrans d k v env (dbConst n a) = k n a ∧
  dbtrans d k v env (dbBound i) = project (EL i env) (dbBound i) ∧
  dbtrans d k v env (dbComb f x) =
    dbComb (dbtrans d k v env f) (dbtrans d k v env x) ∧
  dbtrans d k v env (dbAbs a t) =
    dbAbs (carrier (d a)) (dbtrans d k v (d a::env) t)
End

Overload translate_term = ``λd k v t. dbtrans d k v [] (db t)``

Definition scoped_def:
  scoped n (dbVar _ _) = T ∧
  scoped n (dbConst _ _) = T ∧
  scoped n (dbBound i) = (i < n) ∧
  scoped n (dbComb f x) = (scoped n f ∧ scoped n x) ∧
  scoped n (dbAbs _ t) = scoped (SUC n) t
End

Theorem project_plain:
  project (plain a) t = t ∧ carrier (plain a) = a ∧ closed_proj (plain a)
Proof
  simp[project_def, closed_proj_def, plain_def]
QED

Theorem bind_project:
  closed_proj d ⇒ bind v n (project d t) = project d (bind v n t)
Proof
  Cases_on `v` >> rw[project_def, closed_proj_def]
  >> TOP_CASE_TAC >> fs[dbclosed_def]
  >> simp[bind_not_free]
QED

Theorem dbVSUBST_project:
  closed_proj d ⇒
  dbVSUBST [(v,dbVar x a)] (project d t) =
  project d (dbVSUBST [(v,dbVar x a)] t)
Proof
  rw[project_def, closed_proj_def] >> TOP_CASE_TAC
  >> fs[dbclosed_def] >> simp[dbVSUBST_not_free]
QED

Theorem scoped_bind:
  ∀t n. scoped n t ⇒ scoped (SUC n) (bind v n t)
Proof
  Induct >> rw[scoped_def, GSYM ADD1] >> fs[scoped_def]
QED

Theorem scoped_db:
  ∀t. scoped 0 (db t)
Proof
  Induct >> simp[scoped_def] >> drule scoped_bind >> simp[]
QED

Theorem dbtrans_append:
  ∀t env. scoped (LENGTH env) t ⇒
    dbtrans d k v (env ++ more) t = dbtrans d k v env t
Proof
  Induct >> rw[scoped_def, dbtrans_def, EL_APPEND1]
  >> rename1 `dbtrans _ _ _ (rep::env) _`
  >> first_x_assum (qspec_then `rep::env` mp_tac) >> simp[]
QED

Theorem dbtrans_scoped:
  scoped 0 t ⇒ dbtrans d k v env t = dbtrans d k v [] t
Proof
  mp_tac (Q.SPECL [`t`,`[]`] (Q.INST [`more` |-> `env`] dbtrans_append)) >> simp[]
QED

Theorem dbtrans_dbINST:
  ∀t env.
    dbtrans d k v env (dbINST i t) =
    dbtrans (d o TYPE_SUBST i) (λn a. k n (TYPE_SUBST i a))
            (λ(x,a). v (x,TYPE_SUBST i a)) env t
Proof
  Induct >> simp[dbtrans_def]
QED

Theorem dbtrans_subst:
  (∀s t. MEM (s,t) ilist ⇒ welltyped s ∧ ∃x ty. t = Var x ty) ⇒
  ∀b env.
    dbtrans d k v env (dbVSUBST (MAP (λ(s,t). (db s, db t)) ilist) b) =
    dbtrans d k (λ(x,ty). translate_term d k v (VSUBST ilist (Var x ty))) env b
Proof
  strip_tac >> Induct >> simp[dbtrans_def]
  >> map_every qx_gen_tac [`x`,`a`,`env`]
  >> qspecl_then [`Var x a`,`ilist`] mp_tac VSUBST_dbVSUBST
  >> impl_tac >- metis_tac[WELLTYPED_CLAUSES]
  >> simp[] >> disch_then (SUBST1_TAC o SYM)
  >> irule dbtrans_scoped >> simp[scoped_db]
QED

Theorem translate_VSUBST:
  welltyped t ∧ (∀s u. MEM (s,u) i ⇒ welltyped s ∧ ∃x ty. u = Var x ty) ⇒
  translate_term d k v (VSUBST i t) =
  translate_term d k (λ(x,ty). translate_term d k v (VSUBST i (Var x ty))) t
Proof
  strip_tac
  >> qspecl_then [`t`,`i`] mp_tac VSUBST_dbVSUBST
  >> impl_tac >- metis_tac[]
  >> disch_then SUBST1_TAC >> irule dbtrans_subst >> first_assum ACCEPT_TAC
QED

Theorem dbtrans_bind:
  ∀b env.
    scoped (LENGTH env) b ∧ closed_proj (d a) ∧
    ¬dbVFREE_IN (dbVar z (carrier (d a))) (dbtrans d k v env b) ⇒
    dbtrans d k v (env ++ [d a]) (bind (x,a) (LENGTH env) b) =
    bind (z,carrier (d a)) (LENGTH env)
      (dbtrans d k
         (((x,a) =+ project (d a) (dbVar z (carrier (d a)))) v) env b)
Proof
  Induct >> rw[scoped_def, dbtrans_def, combinTheory.APPLY_UPDATE_THM,
               bind_project, bind_not_free, EL_APPEND1, GSYM ADD1]
  >~ [`project (EL _ _) _`] >- simp[EL_APPEND2]
  >> rename1 `dbtrans _ _ _ (rep::env) _`
  >> first_x_assum (qspec_then `rep::env` mp_tac) >> simp[]
QED

Theorem translate_Abs:
  closed_proj (d a) ∧
  ¬dbVFREE_IN (dbVar z (carrier (d a))) (translate_term d k v t) ⇒
  translate_term d k v (Abs (Var x a) t) =
  dblam z (carrier (d a))
    (translate_term d k
       (((x,a) =+ project (d a) (dbVar z (carrier (d a)))) v) t)
Proof
  strip_tac
  >> qspecl_then [`db t`,`[]`] mp_tac dbtrans_bind
  >> simp[scoped_db, dbtrans_def, dblam_def]
QED

Theorem dbtrans_frees:
  ∀b env.
    (∀x ty. dbVFREE_IN (dbVar x ty) b ⇒ v (x,ty) = w (x,ty)) ⇒
    dbtrans d k v env b = dbtrans d k w env b
Proof
  Induct >> rw[dbtrans_def] >> metis_tac[]
QED

Theorem translate_not_free:
  welltyped t ∧ ¬VFREE_IN (Var x a) t ⇒
  translate_term d k (((x,a) =+ u) v) t = translate_term d k v t
Proof
  strip_tac >> irule dbtrans_frees
  >> qspecl_then [`t`,`Var x a`] mp_tac dbVFREE_IN_VFREE_IN
  >> rw[combinTheory.APPLY_UPDATE_THM] >> fs[]
  >> IF_CASES_TAC >> gvs[]
QED

Theorem dbtrans_update:
  ∀b env.
    ¬dbVFREE_IN (dbVar z ty) (dbtrans d k v env b) ⇒
    dbVSUBST [(y,dbVar z ty)] (dbtrans d k ((key =+ u) v) env b) =
    dbtrans d k ((key =+ dbVSUBST [(y,dbVar z ty)] u) v) env b
Proof
  Induct >> rw[dbtrans_def, combinTheory.APPLY_UPDATE_THM, dbVSUBST_not_free]
QED

Theorem dbproves_subst_cong:
  dbproves thy H (dbeq a l r) ∧ dbtyped (sigof thy) t b ⇒
  dbproves thy H (dbeq b (dbVSUBST [(l,dbVar z a)] t)
                         (dbVSUBST [(r,dbVar z a)] t))
Proof
  strip_tac
  >> `theory_ok thy` by metis_tac[dbproves_typed]
  >> drule_then strip_assume_tac dbproves_eq_typed
  >> irule dbproves_trans >> qexists_tac `dbComb (dblam z a t) l`
  >> conj_tac >- (irule dbproves_sym >> irule dbproves_beta >> simp[])
  >> irule dbproves_trans >> qexists_tac `dbComb (dblam z a t) r`
  >> reverse conj_tac >- (irule dbproves_beta >> simp[])
  >> irule dbproves_comb >> first_assum $ irule_at Any
  >> irule dbproves_refl >> simp[] >> irule dbtyped_lam
  >> imp_res_tac dbtyped_type_ok >> fs[]
QED

Theorem dbtrans_update_cong:
  ¬dbVFREE_IN (dbVar z a) (dbtrans d k v env t) ∧
  dbtyped (sigof thy) (dbtrans d k ((key =+ dbVar z a) v) env t) b ∧
  dbproves thy H (dbeq a l r) ⇒
  dbproves thy H (dbeq b (dbtrans d k ((key =+ l) v) env t)
                         (dbtrans d k ((key =+ r) v) env t))
Proof
  strip_tac >> drule_all_then (qspec_then `z` mp_tac) dbproves_subst_cong
  >> simp[dbtrans_update, REV_ASSOCD]
QED

Theorem translate_beta:
  closed_proj (d a) ∧
  ¬dbVFREE_IN (dbVar z (carrier (d a))) (translate_term d k v t) ∧
  (∀w. dbtyped (sigof thy) w (carrier (d a)) ⇒
       dbtyped (sigof thy) (translate_term d k (((x,a) =+ w) v) t) b) ∧
  dbproves thy H (dbeq (carrier (d a)) (project (d a) (v (x,a))) (v (x,a))) ∧
  dbtyped (sigof thy) (project (d a) (dbVar z (carrier (d a)))) (carrier (d a)) ⇒
  dbproves thy H
    (dbeq b (dbComb (translate_term d k v (Abs (Var x a) t)) (v (x,a)))
            (translate_term d k v t))
Proof
  strip_tac
  >> drule_then strip_assume_tac dbproves_typed
  >> drule_then strip_assume_tac dbproves_eq_typed
  >> drule_all_then (qspec_then `x` SUBST1_TAC) translate_Abs
  >> irule dbproves_trans >> irule_at (Pos hd) dbproves_beta
  >> simp[dbtrans_update, dbVSUBST_project, REV_ASSOCD]
  >> `dbtyped (sigof thy)
        (translate_term d k (((x,a) =+ dbVar z (carrier (d a))) v) t) b`
    by (first_x_assum irule >> imp_res_tac dbtyped_type_ok >> fs[dbtyped_var])
  >> drule_all dbtrans_update_cong >> simp[combinTheory.APPLY_UPDATE_ID]
QED

Theorem dbtrans_identity:
  (∀ty. type_ok (tysof sig) ty ⇒ d ty = plain ty) ∧
  (∀n ty. term_ok sig (Const n ty) ⇒ k n ty = dbConst n ty) ⇒
  ∀t env. term_ok sig t ⇒
    dbtrans d k (UNCURRY dbVar) (MAP (plain o SND) env) (dbterm env t) =
    dbterm env t
Proof
  strip_tac >> Induct >> rpt gen_tac >> strip_tac >> simp[dbtrans_def]
  >> fs[term_ok_def] >> gvs[dbtrans_def, project_plain]
  >~ [`find_index _ _ _`] >- (
    TOP_CASE_TAC >> simp[dbtrans_def]
    >> drule miscTheory.find_index_LESS_LENGTH >> simp[]
    >> strip_tac >> simp[EL_MAP, project_plain])
  >> rename1 `dbterm ((name,a)::env) _`
  >> qpat_x_assum `∀env. dbtrans _ _ _ _ _ = _`
       (qspec_then `(name,a)::env` mp_tac)
  >> simp[]
QED

Theorem translate_identity:
  (∀ty. type_ok (tysof sig) ty ⇒ d ty = plain ty) ∧
  (∀n ty. term_ok sig (Const n ty) ⇒ k n ty = dbConst n ty) ∧
  term_ok sig t ⇒
  translate_term d k (UNCURRY dbVar) t = db t
Proof
  strip_tac >> mp_tac dbtrans_identity >> simp[]
  >> disch_then (qspecl_then [`t`,`[]`] mp_tac) >> simp[dbterm_db]
QED

Theorem finite_dbfree:
  ∀b. FINITE {x | dbVFREE_IN (dbVar x a) b}
Proof
  Induct >> simp[GSPEC_OR, GSPEC_AND, GSPEC_EQ2, GSPEC_F]
QED

Theorem db_fresh:
  ∀a H. FINITE H ⇒ ∃z. ∀b. b ∈ H ⇒ ¬dbVFREE_IN (dbVar z a) b
Proof
  rpt strip_tac
  >> qspecl_then [`UNIV:mlstring set`,
                  `BIGUNION (IMAGE (λb. {x | dbVFREE_IN (dbVar x a) b}) H)`]
       mp_tac INFINITE_DIFF_FINITE
  >> simp[mlstringTheory.INFINITE_mlstring, FINITE_BIGUNION, PULL_EXISTS,
          finite_dbfree]
  >> rewrite_tac[GSYM MEMBER_NOT_EMPTY] >> simp[PULL_EXISTS]
  >> metis_tac[]
QED

(* Even a non-projected argument must be well typed when reasoning by
   congruence about the two sides of a beta reduction. *)
Definition typed_env_def:
  typed_env (src:sig) dst d (v:mlstring # type -> dbterm) ⇔
    ∀x a. type_ok (tysof src) a ⇒ dbtyped dst (v (x,a)) (carrier (d a))
End

Definition typed_map_def:
  typed_map src dst d k ⇔
    (∀a b. carrier (d (Fun a b)) = Fun (carrier (d a)) (carrier (d b))) ∧
    (∀a. type_ok (tysof src) a ⇒
         type_ok (tysof dst) (carrier (d a)) ∧ closed_proj (d a) ∧
         ∀t. dbtyped dst t (carrier (d a)) ⇒
             dbtyped dst (project (d a) t) (carrier (d a))) ∧
    (∀n a. term_ok src (Const n a) ⇒ dbtyped dst (k n a) (carrier (d a)))
End

Theorem typed_env_update:
  typed_env src dst d v ∧ dbtyped dst t (carrier (d a)) ⇒
  typed_env src dst d (((x,a) =+ t) v)
Proof
  rw[typed_env_def, combinTheory.APPLY_UPDATE_THM] >> gvs[]
  >> IF_CASES_TAC >> gvs[]
QED

Theorem translate_typed:
  typed_map src dst d k ⇒
  ∀t v. term_ok src t ∧ typed_env src dst d v ⇒
        dbtyped dst (translate_term d k v t) (carrier (d (typeof t)))
Proof
  strip_tac >> Induct >> rpt gen_tac >> strip_tac >> fs[typed_map_def]
  >~ [`term_ok _ (Var _ _)`] >- fs[dbtrans_def, typed_env_def, term_ok_def]
  >~ [`term_ok _ (Const _ _)`] >- simp[dbtrans_def]
  >~ [`term_ok _ (Comb _ _)`] >- (
    fs[term_ok_def, dbtrans_def] >> gvs[dbtyped_comb]
    >> metis_tac[])
  >> gvs[term_ok_def]
  >> rename1 `dbAbs a (bind (x,a) 0 (db body))`
  >> qspecl_then [`carrier (d a)`,`{translate_term d k v body}`] mp_tac db_fresh
  >> simp[] >> disch_then (qx_choose_then `z` assume_tac)
  >> qspecl_then [`db body`,`[]`] mp_tac dbtrans_bind
  >> simp[scoped_db, dbtrans_def] >> strip_tac
  >> irule (REWRITE_RULE[dblam_def] dbtyped_lam) >> simp[]
  >> first_x_assum irule >> irule typed_env_update
  >> simp[dbtyped_var]
QED

Theorem dbproves_witness:
  dbproves thy {} (dbComb (db p) y) ∧ welltyped p ⇒
  ∃t. (thy,[]) |- Comb p t
Proof
  rw[dbproves_def, db_Comb_eq] >> gvs[]
  >> drule_then assume_tac proves_term_ok
  >> fs[term_ok_def]
  >> rename1 `_ |- Comb f arg`
  >> `typeof p = typeof f` by metis_tac[ACONV_db, ACONV_TYPE]
  >> qexists_tac `arg`
  >> irule proves_ACONV >> first_assum $ irule_at Any
  >> simp[ACONV_db]
QED

(* Syntactic models: values are terms of the target theory and equalities
   are derivable there. *)

Definition represents_def:
  represents thy rep t ⇔
    dbproves thy {} (dbeq (carrier rep) (project rep t) t)
End

Definition db_env_def:
  db_env (src:sig) dst d (v:mlstring # type -> dbterm) ⇔
    ∀x a. type_ok (tysof src) a ⇒ represents dst (d a) (v (x,a))
End

(* A translated equation need only be provably equivalent to the equation
   between the translations: bare equality is itself a higher-order value. *)
Definition db_model_def:
  db_model (src:thy) dst d k ⇔
    theory_ok dst ∧ typed_map (sigof src) (sigof dst) d k ∧
    d Bool = plain Bool ∧
    (∀a z. type_ok (tysof src) a ⇒
       represents dst (d a) (project (d a) (dbVar z (carrier (d a))))) ∧
    ∀v. db_env (sigof src) dst d v ⇒
      (∀t. term_ok (sigof src) t ⇒
         represents dst (d (typeof t)) (translate_term d k v t)) ∧
      (∀l r. term_ok (sigof src) (l === r) ⇒
         dbproves dst {}
           (dbeq Bool (translate_term d k v (l === r))
             (dbeq (carrier (d (typeof l)))
                   (translate_term d k v l) (translate_term d k v r)))) ∧
      (∀p. p ∈ axsof src ⇒ dbproves dst {} (translate_term d k v p))
End

(* Type instantiation changes the interpretation, so the model laws are
   required at every instance. *)
Definition db_models_def:
  db_models (src:thy) dst d k ⇔
    ∀i. EVERY (type_ok (tysof src)) (MAP FST i) ⇒
      db_model src dst (d o TYPE_SUBST i) (λn a. k n (TYPE_SUBST i a))
End

Overload tr_hyps = ``λd k v h. IMAGE (translate_term d k v) (set h)``

Definition transported_def:
  transported (src,h) c ⇔
    ∀dst d k v. db_models src dst d k ∧ db_env (sigof src) dst d v ⇒
      dbproves dst (tr_hyps d k v h) (translate_term d k v c)
End

Theorem represents_typed:
  represents thy rep t ⇒ dbtyped (sigof thy) t (carrier rep)
Proof
  rw[represents_def] >> metis_tac[dbproves_eq_typed]
QED

Theorem db_env_typed:
  db_env sig dst d v ⇒ typed_env sig (sigof dst) d v
Proof
  rw[db_env_def, typed_env_def] >> metis_tac[represents_typed]
QED

Theorem db_models_model:
  db_models src dst d k ⇒ db_model src dst d k
Proof
  rw[db_models_def] >> first_x_assum (qspec_then `[]` mp_tac)
  >> simp[combinTheory.o_DEF, SF ETA_ss]
QED

Theorem db_models_inst:
  db_models src dst d k ∧ EVERY (type_ok (tysof src)) (MAP FST i) ⇒
  db_models src dst (d o TYPE_SUBST i) (λn a. k n (TYPE_SUBST i a))
Proof
  rw[db_models_def, combinTheory.o_DEF, TYPE_SUBST_compose]
  >> first_x_assum irule >> simp[] >> simp[EVERY_MAP, EVERY_MEM, FORALL_PROD]
  >> rpt strip_tac >> irule type_ok_TYPE_SUBST
  >> fs[EVERY_MAP, EVERY_MEM, FORALL_PROD]
  >> metis_tac[]
QED

Theorem db_env_inst:
  db_env sig dst d v ∧ EVERY (type_ok (tysof sig)) (MAP FST i) ⇒
  db_env sig dst (d o TYPE_SUBST i) (λ(x,a). v (x,TYPE_SUBST i a))
Proof
  rw[db_env_def] >> first_x_assum irule >> irule type_ok_TYPE_SUBST >> simp[]
QED

Theorem db_model_term:
  db_model src dst d k ∧ db_env (sigof src) dst d v ∧ term_ok (sigof src) t ⇒
  represents dst (d (typeof t)) (translate_term d k v t)
Proof
  rw[db_model_def] >> metis_tac[]
QED

Overload subst_ok[local] = ``λsig i. ∀s t. MEM (t,s) i ⇒
  ∃x ty. s = Var x ty ∧ t has_type ty ∧ term_ok sig t``

Theorem db_env_subst:
  db_model src dst d k ∧ db_env (sigof src) dst d v ∧ subst_ok (sigof src) i ⇒
  db_env (sigof src) dst d (λ(x,a). translate_term d k v (VSUBST i (Var x a)))
Proof
  strip_tac >> simp[db_env_def] >> rpt strip_tac
  >> `term_ok (sigof src) (VSUBST i (Var x a))`
    by (irule term_ok_VSUBST >> simp[term_ok_def])
  >> `VSUBST i (Var x a) has_type a` by (
    irule VSUBST_HAS_TYPE >> simp[has_type_rules] >> metis_tac[])
  >> drule_all db_model_term
  >> imp_res_tac WELLTYPED_LEMMA >> simp[]
QED

Theorem db_env_update:
  db_env sig dst d v ∧ represents dst (d a) u ⇒
  db_env sig dst d (((x,a) =+ u) v)
Proof
  rw[db_env_def, combinTheory.APPLY_UPDATE_THM] >> IF_CASES_TAC >> gvs[]
QED

Theorem tr_hyps_union:
  hypset_ok h ∧ hypset_ok g ∧ EVERY welltyped h ∧ EVERY welltyped g ⇒
  tr_hyps d k v (TERM_UNION h g) = tr_hyps d k v h ∪ tr_hyps d k v g
Proof
  simp[EXTENSION, IN_IMAGE, EVERY_MEM] >> rpt strip_tac >> eq_tac
  >- metis_tac[MEM_TERM_UNION_imp]
  >> strip_tac >> gvs[] >> rename1 `MEM t _`
  >> mp_tac (Q.SPECL [`h`,`g`,`t`] MEM_TERM_UNION)
  >> simp[] >> disch_then (qx_choose_then `u` strip_assume_tac)
  >> qexists_tac `u` >> simp[] >> AP_TERM_TAC
  >> metis_tac[ACONV_db, MEM_TERM_UNION_imp]
QED

Theorem tr_hyps_image:
  hypset_ok h ∧ EVERY (welltyped o f) h ⇒
  tr_hyps d k v (TERM_IMAGE f h) = IMAGE (translate_term d k v o f) (set h)
Proof
  simp[EXTENSION, IN_IMAGE, EVERY_MEM] >> rpt strip_tac >> eq_tac
  >- metis_tac[MEM_TERM_IMAGE_imp]
  >> strip_tac >> gvs[] >> rename1 `MEM t h`
  >> mp_tac (Q.SPECL [`h`,`f`,`t`] MEM_TERM_IMAGE)
  >> simp[] >> disch_then (qx_choose_then `u` strip_assume_tac)
  >> qexists_tac `u` >> simp[] >> AP_TERM_TAC
  >> metis_tac[ACONV_db, MEM_TERM_IMAGE_imp]
QED

Theorem tr_hyps_remove:
  hypset_ok h ∧ EVERY welltyped h ∧ welltyped c ⇒
  tr_hyps d k v h ⊆ translate_term d k v c INSERT tr_hyps d k v (TERM_REMOVE c h)
Proof
  simp[SUBSET_DEF, IN_IMAGE, EVERY_MEM, PULL_EXISTS]
  >> rpt strip_tac >> rename1 `MEM t h` >> Cases_on `ACONV c t`
  >- (disj1_tac >> AP_TERM_TAC >> metis_tac[ACONV_db])
  >> disj2_tac >> qexists_tac `t` >> simp[MEM_TERM_REMOVE]
QED

Theorem transported_eq:
  (src,h) |- l === r ⇒
  (transported (src,h) (l === r) ⇔
   ∀dst d k v. db_models src dst d k ∧ db_env (sigof src) dst d v ⇒
     dbproves dst (tr_hyps d k v h)
       (dbeq (carrier (d (typeof l))) (translate_term d k v l)
                                     (translate_term d k v r)))
Proof
  strip_tac >> simp[transported_def] >> rpt (AP_TERM_TAC >> ABS_TAC)
  >> irule IMP_CONG >> simp[] >> strip_tac
  >> drule db_models_model >> simp[db_model_def] >> strip_tac
  >> drule proves_term_ok >> simp[] >> strip_tac
  >> first_x_assum (drule_then strip_assume_tac)
  >> first_x_assum (drule_then assume_tac)
  >> qpat_x_assum `dbproves _ _ _` mp_tac >> POP_ASSUM_LIST (K ALL_TAC)
  >> metis_tac[dbproves_eq_mp, dbproves_sym, dbproves_weaken, EMPTY_SUBSET]
QED

Theorem proves_wt:
  (thy,h) |- p ⇒
  hypset_ok h ∧ EVERY welltyped h ∧ welltyped p ∧ typeof p = Bool
Proof
  strip_tac >> drule proves_term_ok >> simp[EVERY_MEM]
  >> metis_tac[term_ok_welltyped, WELLTYPED_LEMMA]
QED

Theorem tr_hyps_update:
  EVERY welltyped h ∧ ¬EXISTS (VFREE_IN (Var x a)) h ⇒
  tr_hyps d k (((x,a) =+ u) v) h = tr_hyps d k v h
Proof
  simp[EVERY_MEM, EXISTS_MEM, EXTENSION, IN_IMAGE]
  >> metis_tac[translate_not_free]
QED

Theorem proves_transport:
  ∀lhs c. lhs |- c ⇒ transported lhs c
Proof
  ho_match_mp_tac proves_strongind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >> gs[transported_eq, proves_ABS, proves_BETA, proves_DEDUCT_ANTISYM,
        proves_MK_COMB, proves_REFL, Excl "db_def"]
  >> fs[transported_def, Excl "db_def"]
  >> rpt gen_tac >> strip_tac >> drule_then assume_tac db_models_model
  >- suspend "Abs"
  >- suspend "Assume"
  >- suspend "Beta"
  >- suspend "Deduct"
  >- suspend "EqMp"
  >- suspend "Inst"
  >- suspend "InstType"
  >- suspend "Comb"
  >- suspend "Refl"
  >- suspend "Axiom"
QED

Resume proves_transport[Abs]:
  imp_res_tac proves_wt
  >> qspecl_then [`carrier (d ty)`,
       `translate_term d k v l INSERT translate_term d k v r INSERT
        tr_hyps d k v h`] mp_tac db_fresh
  >> simp[DISJ_IMP_THM, FORALL_AND_THM, Excl "db_def"]
  >> disch_then (qx_choose_then `z` strip_assume_tac)
  >> fs[db_model_def, typed_map_def, Excl "db_def"]
  >> qpat_x_assum `∀a. type_ok _ _ ⇒ _` (drule_then strip_assume_tac)
  >> imp_res_tac translate_Abs >> simp[Excl "db_def"]
  >> irule dbproves_abs >> simp[]
  >> first_x_assum (qspecl_then [`dst`,`d`,`k`,
       `((x,ty) =+ project (d ty) (dbVar z (carrier (d ty)))) v`] mp_tac)
  >> simp[db_env_update, SRULE [] tr_hyps_update]
QED

Resume proves_transport[Assume]:
  drule_all db_model_term >> drule WELLTYPED_LEMMA
  >> strip_tac >> disch_then (assume_tac o MATCH_MP represents_typed)
  >> irule dbproves_assume >> gs[db_model_def, project_plain]
QED

Resume proves_transport[Beta]:
  PURE_REWRITE_TAC [cj 3 db_def, cj 1 db_def, dbtrans_def]
  >> irule translate_beta
  >> drule_then assume_tac db_env_typed
  >> fs[db_model_def, db_env_def, represents_def]
  >> drule_then assume_tac translate_typed >> fs[typed_map_def]
  >> first_x_assum (drule_then strip_assume_tac)
  >> simp[typed_env_update, dbtyped_var]
  >> qspecl_then [`carrier (d ty)`,`{translate_term d k v t}`] mp_tac db_fresh
  >> simp[]
QED

Resume proves_transport[Deduct]:
  imp_res_tac proves_wt
  >> simp[tr_hyps_union, EVERY_TERM_REMOVE]
  >> `d Bool = plain Bool` by fs[db_model_def]
  >> simp[project_plain] >> irule dbproves_deduct
  >> conj_tac >> irule dbproves_weaken
  >- (
    qexists_tac `tr_hyps d k v h2` >> simp[]
    >> irule SUBSET_TRANS
    >> qexists_tac `translate_term d k v c1 INSERT tr_hyps d k v (TERM_REMOVE c1 h2)`
    >> simp[tr_hyps_remove] >> SET_TAC[])
  >> qexists_tac `tr_hyps d k v h1` >> simp[]
  >> irule SUBSET_TRANS
  >> qexists_tac `translate_term d k v c2 INSERT tr_hyps d k v (TERM_REMOVE c2 h1)`
  >> simp[tr_hyps_remove] >> SET_TAC[]
QED

Resume proves_transport[EqMp]:
  imp_res_tac proves_wt
  >> `welltyped p` by fs[equation_def]
  >> `db p' = db p ∧ typeof p = Bool` by metis_tac[ACONV_db, ACONV_TYPE]
  >> `d Bool = plain Bool` by fs[db_model_def]
  >> gs[tr_hyps_union, project_plain]
  >> irule dbproves_eq_mp >> qexists_tac `translate_term d k v p`
  >> conj_tac >> irule dbproves_weaken
  >- (qexists_tac `tr_hyps d k v h2` >> simp[])
  >> qexists_tac `tr_hyps d k v h1`
  >> qpat_x_assum `∀_ _ _ _. _ ⇒ dbproves _ _ (dbeq _ _ _)`
       (qspecl_then [`dst`,`d`,`k`,`v`] mp_tac)
  >> simp[project_plain]
QED

Resume proves_transport[Inst]:
  imp_res_tac proves_wt
  >> `∀s u. MEM (s,u) ilist ⇒ welltyped s ∧ ∃x ty. u = Var x ty`
       by metis_tac[term_ok_welltyped]
  >> `EVERY (welltyped o VSUBST ilist) h` by (
    fs[EVERY_MEM] >> metis_tac[VSUBST_WELLTYPED])
  >> drule_all_then assume_tac db_env_subst
  >> drule_all_then (fn th => simp[Once th, tr_hyps_image]) translate_VSUBST
  >> irule dbproves_weaken
  >> qexists_tac `tr_hyps d k
       (λ(x,ty). translate_term d k v (VSUBST ilist (Var x ty))) h`
  >> fs[EVERY_MEM, SUBSET_DEF, IN_IMAGE, PULL_EXISTS]
  >> rpt strip_tac >> qexists_tac `t` >> simp[]
  >> irule EQ_SYM >> irule translate_VSUBST >> simp[]
  >> metis_tac[]
QED

Resume proves_transport[InstType]:
  imp_res_tac proves_wt
  >> `EVERY (welltyped o INST tyin) h` by (
    fs[EVERY_MEM] >> simp[INST_WELLTYPED])
  >> simp[tr_hyps_image, INST_dbINST, dbtrans_dbINST]
  >> drule_all_then assume_tac (SRULE [] db_models_inst)
  >> drule_all_then assume_tac db_env_inst
  >> irule dbproves_weaken
  >> qexists_tac `tr_hyps (d o TYPE_SUBST tyin)
       (λn a. k n (TYPE_SUBST tyin a)) (λ(x,a). v (x,TYPE_SUBST tyin a)) h`
  >> fs[EVERY_MEM, SUBSET_DEF, IN_IMAGE, PULL_EXISTS]
  >> rpt strip_tac >> qexists_tac `t` >> simp[INST_dbINST, dbtrans_dbINST]
QED

Resume proves_transport[Comb]:
  imp_res_tac proves_wt
  >> rpt (qpat_x_assum `∀_ _ _ _. _ ⇒ dbproves _ _ _`
       (qspecl_then [`dst`,`d`,`k`,`v`] mp_tac))
  >> simp[dbtrans_def, tr_hyps_union] >> rpt strip_tac
  >> irule dbproves_comb >> qexists_tac `carrier (d (typeof l2))`
  >> gs[db_model_def, typed_map_def]
  >> conj_tac >> irule dbproves_weaken
  >- (qexists_tac `tr_hyps d k v h2` >> simp[])
  >> qexists_tac `tr_hyps d k v h1` >> simp[]
QED

Resume proves_transport[Refl]:
  drule_all db_model_term
  >> disch_then (assume_tac o MATCH_MP represents_typed)
  >> irule dbproves_refl >> fs[db_model_def]
QED

Resume proves_transport[Axiom]:
  fs[db_model_def] >> first_x_assum (drule_then strip_assume_tac)
  >> simp[]
QED

Finalise proves_transport;
