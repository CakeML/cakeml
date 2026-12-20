(*
  Derived rules in a theory with the Boolean definitions and the eta and
  choice axioms. A subtype is represented by a retraction onto the values
  of its parent that satisfy the predicate.
*)
Theory holPruneChoice
Ancestors
  holSyntaxLib holSyntax holSyntaxExtra holBoolSyntax holAxiomsSyntax
  holSemantics holSemanticsExtra holPrune holPruneModel holPruneInterpret
  holPruneSimple
Libs
  preamble

(* Boolean rules derived from the definitions in the choice basis. *)

Overload boolop = ``Fun Bool (Fun Bool Bool)``

Overload truth = ``dbConst «T» Bool``

Overload conjunction[local] = ``dbConst «/\\» boolop``

Overload implication = ``dbConst «==>» boolop``

Overload dbapply2[local] = ``λf x y. dbComb (dbComb f x) y``

Overload dband[local] = ``dbapply2 conjunction``

Overload dbimp = ``dbapply2 implication``

Overload dbforall[local] = ``λa. dbConst «!» (Fun (Fun a Bool) Bool)``

Overload dbselect = ``λa. dbConst «@» (Fun (Fun a Bool) a)``

Definition choice_theory_def:
  choice_theory (thy:thy) ⇔
    theory_ok thy ∧ ∀u p. MEM u choice_basis ∧ MEM p (axioms_of_upd u) ⇒
                         p ∈ axsof thy
End

Theorem choice_theory_basis:
  theory_ok (thyof ctxt) ∧ has_basis ctxt ⇒ choice_theory (thyof ctxt)
Proof
  simp[choice_theory_def, has_basis_def, EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS]
  >> metis_tac[]
QED

Theorem choice_basis_axioms[local]:
  MAP db (axiom_list choice_basis) =
    [dbeq Bool truth (db TrueDef);
     dbeq boolop conjunction (db AndDef);
     dbeq boolop implication (db ImpliesDef);
     dbeq (Fun (Fun (Tyvar «A») Bool) Bool) (dbforall (Tyvar «A»)) (db ForallDef);
     db eta_prop; db select_prop]
Proof
  EVAL_TAC
QED

Theorem choice_definitions:
  choice_theory thy ⇒
  dbproves thy H (dbeq Bool truth (db TrueDef)) ∧
  dbproves thy H (dbeq boolop conjunction (db AndDef)) ∧
  dbproves thy H (dbeq boolop implication (db ImpliesDef)) ∧
  dbproves thy H (dbeq (Fun (Fun (Tyvar «A») Bool) Bool)
                         (dbforall (Tyvar «A»)) (db ForallDef)) ∧
  dbproves thy H (db eta_prop) ∧ dbproves thy H (db select_prop)
Proof
  strip_tac
  >> `EVERY (dbproves thy H) (MAP db (axiom_list choice_basis))`
    suffices_by simp[choice_basis_axioms]
  >> simp[EVERY_MEM, MEM_MAP, MEM_FLAT, PULL_EXISTS]
  >> fs[choice_theory_def] >> metis_tac[dbproves_axiom]
QED

Theorem choice_ok:
  choice_theory thy ⇒ theory_ok thy ∧ is_std_sig (sigof thy) ∧ type_ok (tysof thy) Bool
Proof
  simp[choice_theory_def] >> strip_tac >> drule theory_ok_sig >> simp[term_ok_clauses]
QED

Theorem choice_typed:
  choice_theory thy ⇒
  dbtyped (sigof thy) truth Bool ∧ dbtyped (sigof thy) conjunction boolop ∧
  dbtyped (sigof thy) implication boolop
Proof
  metis_tac[choice_definitions, dbproves_eq_typed]
QED

Theorem dbproves_truth:
  choice_theory thy ⇒ dbproves thy H truth
Proof
  strip_tac >> irule dbproves_eq_mp >> qexists_tac `db TrueDef` >> conj_tac
  >~ [`dbeq Bool _ truth`] >- metis_tac[choice_definitions, dbproves_sym]
  >> drule_then strip_assume_tac choice_ok
  >> simp[TrueDef_def, db_equation, Excl "db_def"]
  >> irule dbproves_refl >> simp[dbtyped_db, term_ok_clauses, WELLTYPED_CLAUSES]
QED

Definition dbpair_def:
  dbpair p q = dbAbs boolop (dbapply2 (dbBound 0) p q)
End

Theorem dbpair_lam:
  ¬dbVFREE_IN (dbVar z boolop) p ∧ ¬dbVFREE_IN (dbVar z boolop) q ⇒
  dbpair p q = dblam z boolop (dbapply2 (dbVar z boolop) p q)
Proof
  simp[dbpair_def, dblam_def, bind_not_free]
QED

Theorem dbtyped_apply:
  dbtyped s f (Fun a b) ∧ dbtyped s x a ⇒ dbtyped s (dbComb f x) b
Proof
  simp[dbtyped_comb] >> metis_tac[]
QED

Theorem dbtyped_binary:
  dbtyped s f (Fun a (Fun b c)) ∧ dbtyped s x a ∧ dbtyped s y b ⇒
  dbtyped s (dbapply2 f x y) c
Proof
  metis_tac[dbtyped_apply]
QED

Theorem dbpair_apply:
  theory_ok thy ∧ dbtyped (sigof thy) p Bool ∧ dbtyped (sigof thy) q Bool ∧
  dbtyped (sigof thy) f boolop ⇒
  dbproves thy H (dbeq Bool (dbComb (dbpair p q) f) (dbapply2 f p q))
Proof
  strip_tac >> drule_then assume_tac theory_ok_sig
  >> qspecl_then [`boolop`,`{p;q}`] mp_tac db_fresh
  >> simp[] >> disch_then (qx_choose_then `z` strip_assume_tac)
  >> `¬dbVFREE_IN (dbVar z boolop) p ∧ ¬dbVFREE_IN (dbVar z boolop) q` by simp[]
  >> mp_tac dbpair_lam >> simp[] >> disch_then SUBST1_TAC
  >> mp_tac (Q.INST [`t` |-> `dbapply2 (dbVar z boolop) p q`,`v` |-> `f`,
                    `x` |-> `z`,`a` |-> `boolop`,`b` |-> `Bool`] dbproves_beta)
  >> simp[dbVSUBST_not_free, REV_ASSOCD] >> disch_then irule
  >> irule dbtyped_binary >> qexistsl_tac [`Bool`,`Bool`]
  >> simp[dbtyped_var, term_ok_clauses]
QED

Theorem dbproves_head_beta:
  dbtyped (sigof thy) t b ∧
  dbproves thy H (dbeq (Fun a b) f (dblam x a t)) ∧ dbtyped (sigof thy) v a ⇒
  dbproves thy H (dbeq b (dbComb f v) (dbVSUBST [(v,dbVar x a)] t))
Proof
  strip_tac >> drule_then strip_assume_tac dbproves_typed
  >> irule dbproves_trans >> qexists_tac `dbComb (dblam x a t) v`
  >> simp[dbproves_beta] >> irule dbproves_comb >> qexists_tac `a`
  >> simp[dbproves_refl]
QED

Theorem dbtyped_pair:
  choice_theory thy ∧ dbtyped (sigof thy) p Bool ∧ dbtyped (sigof thy) q Bool ⇒
  dbtyped (sigof thy) (dbpair p q) (Fun boolop Bool)
Proof
  strip_tac >> drule_then strip_assume_tac choice_ok
  >> qspecl_then [`boolop`,`{p;q}`] mp_tac db_fresh
  >> simp[] >> disch_then (qx_choose_then `z` strip_assume_tac)
  >> mp_tac dbpair_lam >> simp[] >> disch_then SUBST1_TAC
  >> irule dbtyped_lam >> simp[term_ok_clauses]
  >> irule dbtyped_binary >> qexistsl_tac [`Bool`,`Bool`]
  >> simp[dbtyped_var, term_ok_clauses]
QED

Theorem dbtyped_eq:
  theory_ok thy ∧ dbtyped (sigof thy) p a ∧ dbtyped (sigof thy) q a ⇒
  dbtyped (sigof thy) (dbeq a p q) Bool
Proof
  PURE_REWRITE_TAC [dbeq_def]
  >> metis_tac[dbtyped_binary, dbtyped_equal, dbtyped_type_ok]
QED

Theorem dbproves_boolop:
  choice_theory thy ∧ dbtyped (sigof thy) p Bool ∧ dbtyped (sigof thy) q Bool ∧
  (∀s t. dbtyped (sigof thy) s Bool ∧ dbtyped (sigof thy) t Bool ⇒
         dbtyped (sigof thy) (body s t) Bool) ∧
  (∀z. ¬dbVFREE_IN (dbVar z Bool) p ⇒
     dbVSUBST [(q,dbVar z Bool)] (body p (dbVar z Bool)) = body p q ∧
     dbVSUBST [(p,dbVar «p» Bool)]
       (dblam «q» Bool (body (dbVar «p» Bool) (dbVar «q» Bool))) =
       dblam z Bool (body p (dbVar z Bool))) ∧
  dbproves thy H (dbeq boolop f
    (dblam «p» Bool (dblam «q» Bool (body (dbVar «p» Bool) (dbVar «q» Bool))))) ⇒
  dbproves thy H (dbeq Bool (dbapply2 f p q) (body p q))
Proof
  strip_tac >> drule_then strip_assume_tac choice_ok
  >> qspecl_then [`Bool`,`{p}`] mp_tac db_fresh >> simp[]
  >> disch_then (qx_choose_then `z` assume_tac)
  >> first_assum (drule_then strip_assume_tac)
  >> drule_at_then (Pat `dbproves _ _ _`) mp_tac dbproves_head_beta
  >> disch_then (qspec_then `p` mp_tac) >> simp[]
  >> impl_tac
  >- (irule dbtyped_lam >> simp[dbtyped_var, term_ok_clauses])
  >> strip_tac
  >> qpat_x_assum `dbVSUBST [(q,_)] _ = _` (SUBST1_TAC o SYM)
  >> irule dbproves_head_beta >> simp[dbtyped_var, term_ok_clauses]
QED

Theorem dband_eq:
  choice_theory thy ∧ dbtyped (sigof thy) p Bool ∧ dbtyped (sigof thy) q Bool ⇒
  dbproves thy H (dbeq Bool (dband p q)
    (dbeq (Fun boolop Bool) (dbpair p q) (dbpair truth truth)))
Proof
  strip_tac >> imp_res_tac choice_ok >> imp_res_tac choice_typed
  >> irule (BETA_RULE (Q.INST [`body` |-> `λs t. dbeq (Fun boolop Bool)
       (dbpair s t) (dbpair truth truth)`] dbproves_boolop))
  >> simp[dbtyped_eq, dbtyped_pair]
  >> conj_tac
  >- simp[dbeq_def, dbpair_def, dblam_def, dbVSUBST_not_free, bind_not_free, REV_ASSOCD]
  >> drule_then (mp_tac o cj 2) choice_definitions
  >> simp[AndDef_def, equation_def, dbeq_def, dbpair_def, dblam_def]
QED

Theorem dbimp_eq:
  choice_theory thy ∧ dbtyped (sigof thy) p Bool ∧ dbtyped (sigof thy) q Bool ⇒
  dbproves thy H (dbeq Bool (dbimp p q) (dbeq Bool (dband p q) p))
Proof
  strip_tac >> imp_res_tac choice_ok >> imp_res_tac choice_typed
  >> irule (BETA_RULE (Q.INST [`body` |-> `λs t. dbeq Bool (dband s t) s`]
       dbproves_boolop))
  >> simp[] >> rpt conj_tac
  >~ [`dbtyped _ (dbeq _ _ _) _`] >- (rpt strip_tac >> metis_tac[dbtyped_eq, dbtyped_binary])
  >~ [`dbVSUBST _ _`] >- simp[dbeq_def, dblam_def, dbVSUBST_not_free, bind_not_free, REV_ASSOCD]
  >> drule_then (mp_tac o cj 3) choice_definitions
  >> simp[ImpliesDef_def, equation_def, dbeq_def, dblam_def]
QED

Theorem dbproves_true_eq:
  choice_theory thy ∧ dbproves thy H p ⇒ dbproves thy H (dbeq Bool p truth)
Proof
  strip_tac >> irule dbproves_deduct >> simp[dbproves_truth]
  >> irule dbproves_weaken >> qexists_tac `H` >> simp[SUBSET_DEF]
QED

Theorem dbproves_and:
  choice_theory thy ∧ FINITE H ∧ dbproves thy H p ∧ dbproves thy H q ⇒
  dbproves thy H (dband p q)
Proof
  strip_tac >> imp_res_tac dbproves_typed >> imp_res_tac choice_ok
  >> irule dbproves_eq_mp
  >> qexists_tac `dbeq (Fun boolop Bool) (dbpair p q) (dbpair truth truth)`
  >> reverse conj_tac >- (irule dbproves_sym >> simp[dband_eq])
  >> qspecl_then [`boolop`,`p INSERT q INSERT H`] mp_tac db_fresh >> simp[]
  >> disch_then (qx_choose_then `z` assume_tac)
  >> mp_tac dbpair_lam >> mp_tac (Q.INST [`p` |-> `truth`,`q` |-> `truth`] dbpair_lam)
  >> simp[Excl "NORMEQ_CONV"] >> disch_then SUBST1_TAC >> disch_then SUBST1_TAC
  >> irule dbproves_abs >> simp[term_ok_clauses]
  >> irule dbproves_comb >> qexists_tac `Bool` >> simp[dbproves_true_eq]
  >> irule dbproves_comb >> qexists_tac `Bool`
  >> simp[dbproves_true_eq, dbproves_refl, dbtyped_var, term_ok_clauses]
QED

Definition dbpick_def:
  dbpick left = dblam «p» Bool (dblam «q» Bool
    (if left then dbVar «p» Bool else dbVar «q» Bool))
End

Theorem dbpick_typed:
  choice_theory thy ⇒ dbtyped (sigof thy) (dbpick left) boolop
Proof
  strip_tac >> imp_res_tac choice_ok >> Cases_on `left`
  >> simp[dbpick_def, dbtyped_lam, dbtyped_var, term_ok_clauses]
QED

Theorem dbpair_pick:
  choice_theory thy ∧ dbtyped (sigof thy) p Bool ∧ dbtyped (sigof thy) q Bool ⇒
  dbproves thy H (dbeq Bool (dbComb (dbpair p q) (dbpick left)) (if left then p else q))
Proof
  strip_tac >> imp_res_tac choice_ok
  >> irule dbproves_trans >> qexists_tac `dbapply2 (dbpick left) p q`
  >> conj_tac >- simp[dbpair_apply, dbpick_typed]
  >> irule (BETA_RULE (Q.INST [`body` |-> `λs t. if left then s else t`]
       dbproves_boolop))
  >> simp[GSYM dbpick_def, dbpick_typed, dbproves_refl]
  >> Cases_on `left` >> simp[dblam_def, REV_ASSOCD, bind_not_free, dbVSUBST_not_free]
QED

Theorem dbtyped_and:
  choice_theory thy ⇒
  (dbtyped (sigof thy) (dband p q) Bool ⇔
   dbtyped (sigof thy) p Bool ∧ dbtyped (sigof thy) q Bool)
Proof
  strip_tac >> drule choice_typed >> simp[dbtyped_const, dbtyped_comb]
QED

Theorem dbproves_pick:
  choice_theory thy ∧ dbproves thy H (dband p q) ⇒
  dbproves thy H (if left then p else q)
Proof
  strip_tac >> imp_res_tac dbproves_typed >> imp_res_tac choice_typed
  >> drule_then (fs o single) dbtyped_and
  >> `dbproves thy H (dbeq (Fun boolop Bool) (dbpair p q) (dbpair truth truth))` by (
    irule dbproves_eq_mp >> qexists_tac `dband p q` >> simp[dband_eq])
  >> irule dbproves_eq_mp >> qexists_tac `dbComb (dbpair p q) (dbpick left)`
  >> reverse conj_tac >- simp[dbpair_pick]
  >> irule dbproves_eq_mp >> qexists_tac `dbComb (dbpair truth truth) (dbpick left)`
  >> reverse conj_tac
  >- (
    irule dbproves_sym >> irule dbproves_comb >> qexists_tac `boolop`
    >> simp[dbproves_refl, dbpick_typed])
  >> irule dbproves_eq_mp >> qexists_tac `truth`
  >> simp[dbproves_truth] >> irule dbproves_sym >> Cases_on `left`
  >> metis_tac[dbpair_pick]
QED

Theorem dbproves_left = SRULE [] (Q.INST [`left` |-> `T`] dbproves_pick)

Theorem dbproves_right = SRULE [] (Q.INST [`left` |-> `F`] dbproves_pick)

Theorem dbtyped_imp:
  choice_theory thy ⇒
  (dbtyped (sigof thy) (dbimp p q) Bool ⇔
   dbtyped (sigof thy) p Bool ∧ dbtyped (sigof thy) q Bool)
Proof
  strip_tac >> drule choice_typed >> simp[dbtyped_const, dbtyped_comb]
QED

Theorem dbproves_imp:
  choice_theory thy ∧ FINITE H ∧ dbtyped (sigof thy) p Bool ∧
  dbproves thy (p INSERT H) q ⇒ dbproves thy H (dbimp p q)
Proof
  strip_tac >> imp_res_tac dbproves_typed >> irule dbproves_eq_mp
  >> qexists_tac `dbeq Bool (dband p q) p`
  >> reverse conj_tac >- (irule dbproves_sym >> simp[dbimp_eq])
  >> irule dbproves_deduct >> conj_tac
  >~ [`dbproves _ _ (dband p q)`] >- (irule dbproves_and >> simp[dbproves_assume])
  >> irule dbproves_left >> simp[] >> qexists_tac `q`
  >> irule dbproves_assume >> simp[dbtyped_and]
QED

Theorem dbproves_mp:
  choice_theory thy ∧ dbproves thy H (dbimp p q) ∧ dbproves thy H p ⇒
  dbproves thy H q
Proof
  strip_tac >> imp_res_tac dbproves_typed
  >> drule_then (fs o single) dbtyped_imp
  >> irule dbproves_right >> simp[] >> qexists_tac `p`
  >> irule dbproves_eq_mp >> qexists_tac `p` >> simp[]
  >> irule dbproves_sym >> irule dbproves_eq_mp
  >> qexists_tac `dbimp p q` >> simp[dbimp_eq]
QED

(* Instances of the eta and choice axioms for arbitrary typed terms. *)

Overload va[local] = ``Tyvar «A»``

Overload vb[local] = ``Tyvar «B»``

Overload dbtruefun = ``λa. dbAbs a truth``

Theorem dbforall_def_eq:
  choice_theory thy ∧ type_ok (tysof (sigof thy)) a ⇒
  dbproves thy {} (dbeq (Fun (Fun a Bool) Bool) (dbforall a)
    (dblam «P» (Fun a Bool) (dbeq (Fun a Bool) (dbVar «P» (Fun a Bool)) (dbtruefun a))))
Proof
  strip_tac >> drule_then (mp_tac o cj 4) choice_definitions
  >> disch_then (qspec_then `{}` assume_tac)
  >> drule_then (qspec_then `[(a,va)]` mp_tac) dbproves_inst_type
  >> simp[ForallDef_def, dbeq_def, dblam_def, equation_def, REV_ASSOCD]
QED

Theorem dbtruefun_lam:
  dbtruefun a = dblam «x» a truth
Proof
  simp[dblam_def]
QED

Theorem dbforall_eq:
  choice_theory thy ∧ type_ok (tysof (sigof thy)) a ∧
  dbtyped (sigof thy) p (Fun a Bool) ⇒
  dbproves thy {} (dbeq Bool (dbComb (dbforall a) p) (dbeq (Fun a Bool) p (dbtruefun a)))
Proof
  strip_tac >> imp_res_tac choice_ok >> imp_res_tac choice_typed
  >> drule_all_then assume_tac dbforall_def_eq
  >> drule_at_then (Pat `dbproves _ _ _`) (qspec_then `p` mp_tac) dbproves_head_beta
  >> simp[dbtyped_eq, dbtyped_var, term_ok_clauses, dbtruefun_lam, dbtyped_lam]
  >> simp[GSYM dbtruefun_lam, dbeq_def, REV_ASSOCD]
QED

Theorem dbproves_specialize:
  choice_theory thy ∧ dbtyped (sigof thy) v a ∧
  dbproves thy {} (dbComb (dbforall a) p) ⇒ dbproves thy {} (dbComb p v)
Proof
  strip_tac >> imp_res_tac choice_ok >> imp_res_tac choice_typed
  >> drule dbproves_typed >> simp[dbtyped_comb, dbtyped_const] >> strip_tac
  >> imp_res_tac dbtyped_type_ok
  >> `type_ok (tysof (sigof thy)) a` by (fs[combinTheory.o_THM])
  >> irule dbproves_eq_mp >> qexists_tac `truth` >> simp[dbproves_truth]
  >> irule dbproves_sym >> irule dbproves_trans >> qexists_tac `dbComb (dbtruefun a) v`
  >> reverse conj_tac
  >- (
    mp_tac (Q.INST [`x` |-> `«x»`, `t` |-> `truth`, `b` |-> `Bool`, `H` |-> `{}`]
              dbproves_beta)
    >> simp[dbtruefun_lam])
  >> irule dbproves_comb >> qexists_tac `a` >> simp[dbproves_refl]
  >> irule dbproves_eq_mp >> qexists_tac `dbComb (dbforall a) p` >> simp[dbforall_eq]
QED

Theorem proves_open_forall:
  choice_theory thy ∧ (thy,[]) |- Forall x a p ⇒ (thy,[]) |- p
Proof
  strip_tac >> drule proves_term_ok >> simp[term_ok_def] >> strip_tac
  >> imp_res_tac term_ok_welltyped
  >> mp_tac (Q.INST [`h` |-> `[]`,`c` |-> `p`] dbproves_db)
  >> simp[hypset_ok_def]
  >> disch_then (SUBST1_TAC o SYM)
  >> irule dbproves_eq_mp
  >> qexists_tac `dbComb (dblam x a (db p)) (dbVar x a)`
  >> reverse conj_tac
  >- (
    imp_res_tac choice_ok >> irule dbproves_beta_var
    >> fs[dbtyped_db, combinTheory.o_THM])
  >> irule dbproves_specialize >> simp[dbtyped_var]
  >> simp[dbproves_def, dblam_def] >> qexists_tac `Forall x a p` >> simp[]
QED

Theorem choice_open_axioms:
  choice_theory thy ⇒
  (thy,[]) |- Abs (Var «x» va) (Comb (Var «t» (Fun va vb)) (Var «x» va)) ===
              Var «t» (Fun va vb) ∧
  (thy,[]) |- Implies (Comb (Var «P» (Fun va Bool)) (Var «x» va))
               (Comb (Var «P» (Fun va Bool)) (Comb (Select va) (Var «P» (Fun va Bool))))
Proof
  strip_tac
  >> `(thy,[]) |- eta_prop ∧ (thy,[]) |- select_prop` by (
    fs[choice_theory_def] >> conj_tac >> irule proves_axioms >> simp[]
    >> first_assum irule >> simp[choice_basis_def] >> metis_tac[axexts_of_upd_def, MEM])
  >> fs[eta_prop_def, select_prop_def] >> metis_tac[proves_open_forall]
QED

Theorem dbproves_select_imp:
  choice_theory thy ∧ dbtyped (sigof thy) p (Fun a Bool) ∧ dbtyped (sigof thy) x a ⇒
  dbproves thy {} (dbimp (dbComb p x) (dbComb p (dbComb (dbselect a) p)))
Proof
  strip_tac >> imp_res_tac choice_ok
  >> drule_then (assume_tac o cj 2) choice_open_axioms
  >> drule plain_proves_free
  >> disch_then (qspecl_then [`λ(n,ty). if n = «x» then x else p`,`[(a,va)]`] mp_tac)
  >> simp[dbtrans_def, REV_ASSOCD] >> disch_then irule
  >> imp_res_tac dbtyped_type_ok >> fs[combinTheory.o_THM] >> rw[REV_ASSOCD]
QED

Theorem dbproves_select:
  choice_theory thy ∧ dbtyped (sigof thy) p (Fun a Bool) ∧ dbtyped (sigof thy) x a ∧
  dbproves thy H (dbComb p x) ⇒ dbproves thy H (dbComb p (dbComb (dbselect a) p))
Proof
  strip_tac >> irule dbproves_mp >> simp[]
  >> first_assum $ irule_at Any >> irule dbproves_lift >> simp[dbproves_select_imp]
QED

Theorem dbtyped_select:
  choice_theory thy ∧ type_ok (tysof (sigof thy)) a ⇒
  dbtyped (sigof thy) (dbselect a) (Fun (Fun a Bool) a)
Proof
  strip_tac >> imp_res_tac choice_ok
  >> mp_tac (Q.INST [`p` |-> `dbVar «P» (Fun a Bool)`, `x` |-> `dbVar «x» a`]
       dbproves_select_imp)
  >> simp[dbtyped_var, term_ok_clauses] >> strip_tac
  >> drule dbproves_typed >> simp[dbtyped_comb, dbtyped_const, dbtyped_var]
QED

Theorem dbproves_eta:
  choice_theory thy ∧ dbtyped (sigof thy) f (Fun a b) ⇒
  dbproves thy {} (dbeq (Fun a b) (dbAbs a (dbComb f (dbBound 0))) f)
Proof
  strip_tac >> imp_res_tac choice_ok
  >> drule_then (assume_tac o cj 1) choice_open_axioms
  >> drule plain_proves_free
  >> disch_then (qspecl_then [`λ_. f`,`[(a,va);(b,vb)]`] mp_tac)
  >> simp[dbtrans_def, REV_ASSOCD, project_plain, equation_def, dbeq_def]
  >> disch_then irule >> imp_res_tac dbtyped_type_ok
  >> fs[combinTheory.o_THM, type_ok_def] >> rw[REV_ASSOCD]
  >> simp[REV_ASSOCD]
QED

Theorem dbproves_ext:
  choice_theory thy ∧ dbtyped (sigof thy) f (Fun a b) ∧ dbtyped (sigof thy) g (Fun a b) ∧
  (∀x. dbtyped (sigof thy) x a ⇒ dbproves thy {} (dbeq b (dbComb f x) (dbComb g x))) ⇒
  dbproves thy {} (dbeq (Fun a b) f g)
Proof
  strip_tac >> imp_res_tac dbtyped_type_ok >> fs[type_ok_def, combinTheory.o_THM]
  >> qspecl_then [`a`,`{f;g}`] mp_tac db_fresh >> simp[]
  >> disch_then (qx_choose_then `z` assume_tac)
  >> imp_res_tac choice_ok
  >> qpat_x_assum `∀x. dbtyped _ _ _ ⇒ _` (qspec_then `dbVar z a` mp_tac)
  >> simp[dbtyped_var] >> strip_tac
  >> drule dbproves_abs
  >> disch_then (qspecl_then [`z`,`a`] mp_tac)
  >> simp[dblam_def, bind_not_free, combinTheory.o_THM]
  >> strip_tac >> imp_res_tac dbproves_eta >> metis_tac[dbproves_sym, dbproves_trans]
QED

(* Classical reasoning from choice. Choose y with ((y = t) ==> q) ==> q. This
   holds of t, and under q the predicate is the same for all t. So to prove
   q we may assume that q implies an arbitrary equation. *)

Definition dbpred_def:
  dbpred thy a f body ⇔
    dbtyped (sigof thy) f (Fun a Bool) ∧
    ∀x. dbtyped (sigof thy) x a ⇒
        dbproves thy {} (dbeq Bool (dbComb f x) (body x))
End

Overload pick_value = ``λa f. dbComb (dbselect a) f``

Theorem dbpred_beta:
  choice_theory thy ∧ type_ok (tysof (sigof thy)) a ∧
  (∀x. dbtyped (sigof thy) x a ⇒ dbtyped (sigof thy) (body x) Bool) ∧
  f = dblam z a (body (dbVar z a)) ∧
  (∀x. dbVSUBST [(x, dbVar z a)] (body (dbVar z a)) = body x) ⇒
  dbpred thy a f body
Proof
  strip_tac >> imp_res_tac choice_ok
  >> simp[dbpred_def, dbtyped_lam, dbtyped_var] >> qx_gen_tac `v` >> strip_tac
  >> mp_tac (Q.INST [`x` |-> `z`, `b` |-> `Bool`, `H` |-> `{}`,
                    `t` |-> `body (dbVar z a)`] dbproves_beta)
  >> simp[dbtyped_var]
QED

Theorem dbpred_choice:
  choice_theory thy ∧ dbpred thy a f body ⇒
  dbtyped (sigof thy) (pick_value a f) a ∧
  ∀v H. dbtyped (sigof thy) v a ∧ dbproves thy H (body v) ⇒
        dbproves thy H (body (pick_value a f))
Proof
  strip_tac >> fs[dbpred_def] >> imp_res_tac choice_ok
  >> imp_res_tac dbtyped_type_ok >> fs[type_ok_def, combinTheory.o_THM]
  >> conj_asm1_tac
  >- (irule dbtyped_apply >> qexists_tac `Fun a Bool` >> simp[dbtyped_select])
  >> rpt strip_tac >> irule dbproves_eq_mp
  >> qexists_tac `dbComb f (pick_value a f)`
  >> reverse conj_tac >- (irule dbproves_lift >> simp[])
  >> irule dbproves_select >> simp[] >> qexists_tac `v` >> simp[]
  >> irule dbproves_eq_mp >> qexists_tac `body v` >> simp[]
  >> irule dbproves_sym >> irule dbproves_lift >> simp[]
QED

Theorem dbpred_true:
  choice_theory thy ∧ dbpred thy a f body ∧ FINITE H ∧
  (∀x. dbtyped (sigof thy) x a ⇒ dbproves thy H (body x)) ⇒
  dbproves thy H (dbeq (Fun a Bool) f (dbtruefun a))
Proof
  strip_tac >> fs[dbpred_def] >> imp_res_tac choice_ok
  >> imp_res_tac dbtyped_type_ok >> fs[type_ok_def, combinTheory.o_THM]
  >> qspecl_then [`a`,`f INSERT H`] mp_tac db_fresh >> simp[]
  >> disch_then (qx_choose_then `z` assume_tac)
  >> irule dbproves_trans >> qexists_tac `dbAbs a (dbComb f (dbBound 0))`
  >> conj_tac >- (irule dbproves_sym >> irule dbproves_lift >> simp[dbproves_eta])
  >> `dbproves thy H (dbeq Bool (dbComb f (dbVar z a)) truth)` by (
    irule dbproves_true_eq >> simp[] >> irule dbproves_eq_mp
    >> qexists_tac `body (dbVar z a)` >> simp[dbtyped_var]
    >> irule dbproves_sym >> irule dbproves_lift >> simp[dbtyped_var])
  >> drule_then (qspecl_then [`z`,`a`] mp_tac) dbproves_abs
  >> simp[dblam_def, combinTheory.o_THM, bind_not_free]
QED

Overload possible[local] = ``λq p. dbimp (dbimp p q) q``

Definition test_pred_def:
  test_pred a t q = dbAbs a (possible q (dbeq a (dbBound 0) t))
End

Overload test_value[local] = ``λa t q. pick_value a (test_pred a t q)``

Theorem test_pred_ok:
  choice_theory thy ∧ dbtyped (sigof thy) t a ∧ dbtyped (sigof thy) q Bool ⇒
  dbpred thy a (test_pred a t q) (λx. possible q (dbeq a x t))
Proof
  strip_tac >> imp_res_tac choice_ok
  >> imp_res_tac dbtyped_type_ok >> fs[combinTheory.o_THM]
  >> qspecl_then [`a`,`{t;q}`] mp_tac db_fresh >> simp[]
  >> disch_then (qx_choose_then `z` assume_tac)
  >> irule dbpred_beta >> simp[dbtyped_imp, dbtyped_eq]
  >> qexists_tac `z`
  >> simp[test_pred_def, dblam_def, dbeq_def, REV_ASSOCD, bind_not_free, dbVSUBST_not_free]
QED

Theorem test_value_spec:
  choice_theory thy ∧ dbtyped (sigof thy) t a ∧ dbtyped (sigof thy) q Bool ⇒
  dbtyped (sigof thy) (test_value a t q) a ∧
  dbproves thy {} (possible q (dbeq a (test_value a t q) t))
Proof
  strip_tac >> imp_res_tac choice_ok
  >> mp_tac test_pred_ok >> simp[] >> strip_tac
  >> drule_all dbpred_choice >> simp[] >> strip_tac
  >> first_assum irule >> qexists_tac `t` >> simp[]
  >> irule dbproves_imp >> simp[dbtyped_imp, dbtyped_eq]
  >> irule dbproves_mp >> simp[] >> qexists_tac `dbeq a t t`
  >> simp[dbproves_refl, dbproves_assume, dbtyped_imp, dbtyped_eq]
QED

Theorem test_value_common:
  choice_theory thy ∧ dbtyped (sigof thy) t a ∧ dbtyped (sigof thy) q Bool ⇒
  dbproves thy {q} (dbeq a (test_value a t q) (pick_value a (dbtruefun a)))
Proof
  strip_tac >> imp_res_tac choice_ok
  >> imp_res_tac dbtyped_type_ok >> fs[combinTheory.o_THM]
  >> mp_tac test_pred_ok >> simp[] >> strip_tac
  >> irule dbproves_comb >> qexists_tac `Fun a Bool`
  >> simp[dbproves_refl, dbtyped_select]
  >> drule_at_then (Pat `dbpred _ _ _ _`) (qspec_then `{q}` mp_tac) dbpred_true
  >> simp[] >> disch_then irule >> rpt strip_tac
  >> irule dbproves_imp >> simp[dbtyped_imp, dbtyped_eq, dbproves_assume]
QED

Theorem possible_elim:
  choice_theory thy ∧ FINITE H ∧ dbproves thy {} (possible q p) ∧
  dbproves thy (p INSERT H) q ⇒ dbproves thy H q
Proof
  strip_tac >> imp_res_tac dbproves_typed
  >> drule_then (fs o single) dbtyped_imp
  >> irule dbproves_mp >> simp[] >> qexists_tac `dbimp p q`
  >> simp[dbproves_imp, dbproves_lift]
QED

Theorem dbproves_classical_eq:
  choice_theory thy ∧ dbtyped (sigof thy) s a ∧ dbtyped (sigof thy) t a ∧
  dbtyped (sigof thy) q Bool ∧ dbproves thy {dbimp q (dbeq a s t)} q ⇒
  dbproves thy {} q
Proof
  strip_tac >> imp_res_tac choice_ok
  >> mp_tac test_value_spec
  >> mp_tac (Q.INST [`t` |-> `s`] test_value_spec)
  >> simp[] >> rpt strip_tac
  >> irule possible_elim >> simp[] >> qexists_tac `dbeq a (test_value a t q) t` >> simp[]
  >> irule possible_elim >> simp[] >> qexists_tac `dbeq a (test_value a s q) s` >> simp[]
  >> irule dbproves_mp >> simp[] >> qexists_tac `dbimp q (dbeq a s t)` >> reverse conj_tac
  >- (
    irule dbproves_lift >> irule dbproves_imp >> simp[dbtyped_imp, dbtyped_eq])
  >> irule dbproves_imp >> simp[]
  >> irule dbproves_trans >> qexists_tac `test_value a s q`
  >> conj_tac >- (irule dbproves_sym >> simp[dbproves_assume, dbtyped_eq])
  >> irule dbproves_trans >> qexists_tac `test_value a t q`
  >> reverse conj_tac >- simp[dbproves_assume, dbtyped_eq]
  >> irule dbproves_weaken >> qexists_tac `{q}` >> simp[SUBSET_DEF]
  >> irule dbproves_trans >> qexists_tac `pick_value a (dbtruefun a)`
  >> simp[test_value_common] >> irule dbproves_sym >> simp[test_value_common]
QED

(* A subtype is represented by a retraction onto the values of its parent
   that satisfy the predicate. The witness of inhabitation need not be
   closed, since it does not occur in the retraction. *)

Definition sub_goal_def:
  sub_goal a p x = dband (dbeq (carrier a) (project a x) x) (dbComb p x)
End

Definition sub_test_def:
  sub_test a p x y =
    dband (sub_goal a p y) (dbimp (sub_goal a p x) (dbeq (carrier a) y x))
End

Definition choose_sub_def:
  choose_sub a p x = pick_value (carrier a)
    (dbAbs (carrier a) (sub_test a p x (dbBound 0)))
End

Definition sub_rep_def:
  sub_rep a p =
    (carrier a, SOME (dblam «x» (carrier a) (choose_sub a p (dbVar «x» (carrier a)))))
End

Definition sub_inhabited_def:
  sub_inhabited thy a p ⇔
    choice_theory thy ∧ rep_ok thy a ∧ dbclosed p ∧
    dbtyped (sigof thy) p (Fun (carrier a) Bool) ∧
    ∃w. represents thy a w ∧ dbproves thy {} (dbComb p w)
End

Theorem sub_goal_typed:
  sub_inhabited thy a p ∧ dbtyped (sigof thy) x (carrier a) ⇒
  dbtyped (sigof thy) (sub_goal a p x) Bool
Proof
  strip_tac >> fs[sub_inhabited_def] >> imp_res_tac choice_ok
  >> simp[sub_goal_def, dbtyped_and, dbtyped_eq, project_typed]
  >> irule dbtyped_apply >> qexists_tac `carrier a` >> simp[]
QED

Theorem sub_test_pred:
  sub_inhabited thy a p ∧ dbtyped (sigof thy) x (carrier a) ⇒
  dbpred thy (carrier a) (dbAbs (carrier a) (sub_test a p x (dbBound 0))) (sub_test a p x)
Proof
  strip_tac
  >> `choice_theory thy ∧ rep_ok thy a ∧ dbclosed p` by fs[sub_inhabited_def]
  >> imp_res_tac rep_ok_types >> qspecl_then [`carrier a`,`{x}`] mp_tac db_fresh
  >> simp[] >> disch_then (qx_choose_then `z` assume_tac)
  >> irule dbpred_beta
  >> simp[sub_test_def, dbtyped_and, dbtyped_imp, dbtyped_eq, sub_goal_typed]
  >> qexists_tac `z` >> fs[dbclosed_def]
  >> simp[sub_goal_def, dbeq_def, dblam_def, REV_ASSOCD, bind_project, bind_not_free,
          dbVSUBST_project, dbVSUBST_not_free]
QED

Theorem choose_sub_typed:
  sub_inhabited thy a p ∧ dbtyped (sigof thy) x (carrier a) ⇒
  dbtyped (sigof thy) (choose_sub a p x) (carrier a) ∧
  ∀v H. dbtyped (sigof thy) v (carrier a) ∧ dbproves thy H (sub_test a p x v) ⇒
        dbproves thy H (sub_test a p x (choose_sub a p x))
Proof
  strip_tac >> PURE_REWRITE_TAC [choose_sub_def]
  >> irule dbpred_choice >> simp[sub_test_pred] >> fs[sub_inhabited_def]
QED

Theorem sub_test_choose:
  sub_inhabited thy a p ∧ dbtyped (sigof thy) x (carrier a) ⇒
  dbproves thy {} (sub_test a p x (choose_sub a p x))
Proof
  strip_tac >> drule_all_then strip_assume_tac choose_sub_typed
  >> qpat_assum `sub_inhabited _ _ _` (strip_assume_tac o REWRITE_RULE [sub_inhabited_def])
  >> imp_res_tac choice_ok >> imp_res_tac represents_typed
  >> qabbrev_tac `q = sub_test a p x (choose_sub a p x)`
  >> `dbtyped (sigof thy) q Bool` by (
    simp[Abbr`q`, sub_test_def, dbtyped_and, dbtyped_imp, dbtyped_eq, sub_goal_typed])
  >> `dbproves thy {sub_goal a p x} q` by (
    qunabbrev_tac `q` >> first_assum irule >> qexists_tac `x` >> simp[sub_test_def]
    >> irule dbproves_and >> simp[dbproves_assume, sub_goal_typed]
    >> irule dbproves_imp >> simp[dbproves_refl, sub_goal_typed])
  >> irule dbproves_classical_eq >> simp[]
  >> qexistsl_tac [`carrier a`,`w`,`x`] >> simp[]
  >> first_assum irule >> qexists_tac `w` >> simp[sub_test_def]
  >> irule dbproves_and >> simp[] >> conj_tac
  >~ [`dbproves _ _ (sub_goal _ _ _)`] >- (
    irule dbproves_lift >> simp[sub_goal_def] >> irule dbproves_and
    >> fs[represents_def])
  >> irule dbproves_imp >> simp[sub_goal_typed]
  >> irule dbproves_mp >> simp[] >> qexists_tac `q`
  >> simp[dbproves_assume, dbtyped_imp, dbtyped_eq]
  >> irule dbproves_weaken >> qexists_tac `{sub_goal a p x}` >> simp[SUBSET_DEF]
QED

Theorem sub_rep_closed:
  sub_inhabited thy a p ⇒ closed_proj (sub_rep a p)
Proof
  strip_tac >> fs[sub_inhabited_def] >> imp_res_tac rep_ok_types
  >> simp[closed_proj_def, sub_rep_def, choose_sub_def, sub_test_def, sub_goal_def,
          dbeq_def, dbclosed_def, dbVFREE_IN_project, dblam_def, dbVFREE_IN_bind]
  >> fs[dbclosed_def]
QED

Theorem sub_rep_beta:
  sub_inhabited thy a p ∧ dbtyped (sigof thy) v (carrier a) ⇒
  dbproves thy {} (dbeq (carrier a) (project (sub_rep a p) v) (choose_sub a p v))
Proof
  strip_tac
  >> qpat_assum `sub_inhabited _ _ _` (strip_assume_tac o REWRITE_RULE [sub_inhabited_def])
  >> imp_res_tac rep_ok_types
  >> `dbVSUBST [(v, dbVar «x» (carrier a))] (choose_sub a p (dbVar «x» (carrier a))) =
      choose_sub a p v`
    by (
      fs[dbclosed_def] >> simp[choose_sub_def, sub_test_def, sub_goal_def,
        dbeq_def, dbVSUBST_project, REV_ASSOCD, dbVSUBST_not_free])
  >> pop_assum (SUBST1_TAC o SYM) >> simp[sub_rep_def, project_def]
  >> irule dbproves_beta >> simp[]
  >> irule (cj 1 choose_sub_typed) >> simp[dbtyped_var]
QED

Theorem dbproves_arg:
  theory_ok thy ∧ dbtyped (sigof thy) f (Fun a b) ∧ dbproves thy H (dbeq a x y) ⇒
  dbproves thy H (dbeq b (dbComb f x) (dbComb f y))
Proof
  strip_tac >> irule dbproves_comb >> qexists_tac `a` >> simp[dbproves_refl]
QED

Theorem sub_rep_range:
  sub_inhabited thy a p ∧ dbtyped (sigof thy) x (carrier a) ⇒
  represents thy a (project (sub_rep a p) x) ∧
  dbproves thy {} (dbComb p (project (sub_rep a p) x))
Proof
  strip_tac >> drule_all_then assume_tac sub_rep_beta
  >> drule_all_then assume_tac sub_test_choose
  >> fs[sub_inhabited_def, sub_test_def] >> imp_res_tac rep_ok_types
  >> drule_all_then assume_tac dbproves_left
  >> qpat_x_assum `dbproves _ _ (sub_goal _ _ _)` (assume_tac o REWRITE_RULE [sub_goal_def])
  >> conj_tac
  >- (
    irule represents_cong >> simp[] >> qexists_tac `choose_sub a p x`
    >> simp[represents_def] >> metis_tac[dbproves_left, dbproves_sym])
  >> irule dbproves_eq_mp >> qexists_tac `dbComb p (choose_sub a p x)`
  >> conj_tac >- metis_tac[dbproves_right]
  >> irule dbproves_arg >> simp[] >> qexists_tac `carrier a` >> simp[]
  >> irule dbproves_sym >> simp[]
QED

Theorem sub_rep_fixes:
  sub_inhabited thy a p ∧ represents thy a x ∧ FINITE H ∧ dbproves thy H (dbComb p x) ⇒
  dbproves thy H (dbeq (carrier a) (project (sub_rep a p) x) x)
Proof
  strip_tac >> imp_res_tac represents_typed
  >> `choice_theory thy` by fs[sub_inhabited_def]
  >> drule_all_then assume_tac sub_test_choose
  >> irule dbproves_trans >> qexists_tac `choose_sub a p x`
  >> conj_tac >- (irule dbproves_lift >> simp[sub_rep_beta])
  >> irule dbproves_mp >> simp[] >> qexists_tac `sub_goal a p x` >> conj_tac
  >~ [`dbproves _ _ (sub_goal _ _ _)`] >- (
    simp[sub_goal_def] >> irule dbproves_and >> simp[]
    >> irule dbproves_lift >> fs[represents_def])
  >> irule dbproves_lift >> fs[sub_test_def] >> metis_tac[dbproves_right]
QED

Theorem sub_rep_carrier:
  carrier (sub_rep a p) = carrier a
Proof
  simp[sub_rep_def]
QED

Theorem sub_rep_ok:
  sub_inhabited thy a p ⇒ rep_ok thy (sub_rep a p)
Proof
  strip_tac >> `rep_ok thy a` by fs[sub_inhabited_def]
  >> imp_res_tac rep_ok_types
  >> drule_then assume_tac sub_rep_closed
  >> simp[Once rep_ok_def, sub_rep_carrier, combinTheory.o_THM]
  >> conj_tac
  >- (
    simp[sub_rep_def] >> irule dbtyped_lam >> simp[]
    >> irule (cj 1 choose_sub_typed) >> simp[dbtyped_var])
  >> rpt strip_tac >> drule_all_then strip_assume_tac sub_rep_range
  >> simp[represents_def, sub_rep_carrier, sub_rep_fixes]
QED

Theorem sub_rep_iff:
  sub_inhabited thy a p ∧ represents thy a x ⇒
  dbproves thy {} (dbeq Bool (dbComb p x) (dbeq (carrier a) (project (sub_rep a p) x) x))
Proof
  strip_tac >> imp_res_tac represents_typed
  >> `rep_ok thy a ∧ dbtyped (sigof thy) p (Fun (carrier a) Bool)`
    by fs[sub_inhabited_def]
  >> imp_res_tac rep_ok_types >> drule_all_then strip_assume_tac sub_rep_range
  >> imp_res_tac represents_typed >> irule dbproves_deduct >> reverse conj_tac
  >- (
    irule dbproves_eq_mp >> qexists_tac `dbComb p (project (sub_rep a p) x)`
    >> conj_tac >- (irule dbproves_lift >> simp[])
    >> irule dbproves_arg >> simp[] >> qexists_tac `carrier a`
    >> simp[dbproves_assume, dbtyped_eq])
  >> irule sub_rep_fixes >> simp[] >> irule dbproves_assume >> simp[]
  >> irule dbtyped_apply >> qexists_tac `carrier a` >> simp[]
QED

(* Both the abstraction and the representation function are the projected
   identity, with source and target representations swapped. *)
Definition dbcast_def:
  dbcast a b = project (arrow a b) (dblam «x» (carrier a) (dbVar «x» (carrier a)))
End

Theorem dbcast_ok:
  rep_ok thy a ∧ rep_ok thy b ∧ carrier a = carrier b ⇒
  represents thy (arrow a b) (dbcast a b) ∧ dbclosed (dbcast a b)
Proof
  strip_tac >> `rep_ok thy (arrow a b)` by simp[rep_ok_arrow]
  >> imp_res_tac rep_ok_types >> simp[dbcast_def]
  >> conj_tac
  >- (
    irule (cj 1 rep_ok_project) >> simp[rep_ok_arrow]
    >> fs[arrow_carrier, dbtyped_lam, dbtyped_var])
  >> simp[dbclosed_def, dbVFREE_IN_project, dblam_def]
QED

Theorem dbcast_apply:
  rep_ok thy a ∧ rep_ok thy b ∧ carrier a = carrier b ∧ represents thy a x ⇒
  dbproves thy {} (dbeq (carrier b) (dbComb (dbcast a b) x) (project b x))
Proof
  strip_tac >> imp_res_tac rep_ok_types >> imp_res_tac represents_typed
  >> simp[dbcast_def] >> irule dbproves_trans
  >> qexists_tac `project b (dbComb (dblam «x» (carrier b) (dbVar «x» (carrier b))) x)`
  >> conj_tac
  >- (
    irule project_arrow_value >> simp[dbtyped_lam, dbtyped_var])
  >> irule project_cong >> simp[]
  >> drule dbproves_beta
  >> disch_then (qspecl_then [`«x»`,`x`,`dbVar «x» (carrier b)`,
                              `carrier b`,`carrier b`,`{}`] mp_tac)
  >> fs[dbtyped_var, REV_ASSOCD]
  >> disch_then irule >> metis_tac[]
QED

Theorem dbcast_round:
  rep_ok thy a ∧ rep_ok thy b ∧ carrier a = carrier b ∧ represents thy a x ⇒
  dbproves thy {} (dbeq (carrier a)
    (dbComb (dbcast b a) (dbComb (dbcast a b) x)) (project a (project b x)))
Proof
  strip_tac
  >> `represents thy b (dbComb (dbcast a b) x)` by (
    irule represents_comb >> simp[] >> qexists_tac `a` >> simp[dbcast_ok])
  >> irule dbproves_trans >> qexists_tac `project a (dbComb (dbcast a b) x)`
  >> conj_tac >- (irule dbcast_apply >> simp[])
  >> irule project_cong >> simp[] >> irule dbcast_apply >> simp[]
QED

Theorem sub_rep_abs_rep:
  sub_inhabited thy a p ∧ b = sub_rep a p ∧ represents thy b x ⇒
  dbproves thy {} (dbeq (carrier b) (dbComb (dbcast a b) (dbComb (dbcast b a) x)) x)
Proof
  strip_tac >> `rep_ok thy a` by fs[sub_inhabited_def]
  >> `rep_ok thy b ∧ carrier b = carrier a` by simp[sub_rep_ok, sub_rep_carrier]
  >> imp_res_tac represents_typed
  >> `represents thy a x` by (
    irule represents_cong >> simp[] >> qexists_tac `project (sub_rep a p) x`
    >> drule_then (qspec_then `x` mp_tac) sub_rep_range
    >> gvs[represents_def, sub_rep_carrier])
  >> irule dbproves_trans >> qexists_tac `project b (project a x)`
  >> conj_tac >- (irule dbcast_round >> simp[])
  >> irule dbproves_trans >> qexists_tac `project b x`
  >> reverse conj_tac >- metis_tac[represents_def]
  >> irule project_cong >> metis_tac[represents_def]
QED

Theorem dbeq_cong:
  theory_ok thy ∧ dbproves thy H (dbeq a x y) ∧ dbproves thy H (dbeq a s t) ⇒
  dbproves thy H (dbeq Bool (dbeq a x s) (dbeq a y t))
Proof
  strip_tac >> imp_res_tac dbproves_eq_typed >> imp_res_tac dbtyped_type_ok
  >> CONV_TAC (RAND_CONV (BINOP_CONV (REWR_CONV dbeq_def)))
  >> irule dbproves_comb >> qexists_tac `a` >> simp[]
  >> irule dbproves_comb >> qexists_tac `a`
  >> simp[] >> irule dbproves_refl >> simp[] >> irule (SRULE [] dbtyped_equal)
  >> fs[combinTheory.o_THM]
QED

Theorem sub_rep_rep_abs:
  sub_inhabited thy a p ∧ b = sub_rep a p ∧ represents thy a x ⇒
  dbproves thy {} (dbeq Bool (dbComb p x)
    (dbeq (carrier a) (dbComb (dbcast b a) (dbComb (dbcast a b) x)) x))
Proof
  strip_tac >> `rep_ok thy a` by fs[sub_inhabited_def]
  >> imp_res_tac rep_ok_types >> imp_res_tac represents_typed
  >> drule_all_then strip_assume_tac sub_rep_range
  >> irule dbproves_trans
  >> qexists_tac `dbeq (carrier a) (project (sub_rep a p) x) x`
  >> conj_tac >- simp[sub_rep_iff]
  >> irule dbeq_cong >> simp[dbproves_refl] >> irule dbproves_sym
  >> irule dbproves_trans >> qexists_tac `project a (project (sub_rep a p) x)`
  >> conj_tac >- (irule dbcast_round >> simp[sub_rep_ok, sub_rep_carrier])
  >> gvs[represents_def]
QED
