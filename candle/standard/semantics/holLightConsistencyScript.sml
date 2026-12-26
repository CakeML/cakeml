(*
  Consistency of the contexts that HOL Light sessions build.

  holConsistency proves consistency for extensions of init_ctxt, fhol_ctxt
  and hol_ctxt, subject to a condition on the axioms asserted. A HOL Light
  session extends neither of the last two: it interleaves definitions with
  the axioms, states ETA_AX and SELECT_AX in universally closed form, and
  declares ind before ONE_ONE and ONTO.

  Here a context is recognised by the axioms it asserts, each of which must
  come with the standard updates that give its symbols their meaning. Every
  recognised context that extends init_ctxt is consistent. This covers a full
  session, the pruned contexts of exported theorems, and any legal
  interleaving of other definitions. It is checked against the context that a
  Candle session prints after loading core HOL Light.
*)
Theory holLightConsistency
Ancestors
  setSpec setModel holSyntaxLib holSyntax holSyntaxExtra holBoolSyntax
  holAxiomsSyntax holSemantics holSemanticsExtra holSoundness
  holExtension holBool holAxioms holConsistency holReferenceModel
Libs
  preamble

val _ = temp_delsimps ["NORMEQ_CONV"]

val _ = Parse.hide "mem"

Overload A[local] = ``Tyvar «A»``
Overload B[local] = ``Tyvar «B»``
Overload x[local] = ``Var «x» A``
Overload P[local] = ``Var «P» (Fun A Bool)``
Overload tf[local] = ``Var «t» (Fun A B)``
Overload gf[local] = ``Var «f» (Fun A B)``
Overload x1[local] = ``Var «x1» A``
Overload x2[local] = ``Var «x2» A``
Overload y[local] = ``Var «y» B``
Overload h[local] = ``Var «f» (Fun Ind Ind)``

(* ------------------------------------------------------------------------
   The three axioms, in the form HOL Light states them.

   ETA_AX and SELECT_AX are the universal closures of the terms modelled in
   holAxiomsSyntax, so their blocks are restated here. HOL Light binds the
   definitions of ONE_ONE and ONTO with generated variables, so those two
   names are parameters.
   ------------------------------------------------------------------------ *)

Overload eta_ax =
  ``Forall «t» (Fun A B) (Abs x (Comb tf x) === tf)``

Overload select_ax =
  ``Forall «P» (Fun A Bool)
      (Forall «x» A (Implies (Comb P x) (Comb P (Comb (Select A) P))))``

Overload infinity_ax =
  ``Exists «f» (Fun Ind Ind) (And (One_One h) (Not (Onto h)))``

Overload OneOneDef =
  ``λb. Abs (Var b (Fun A B))
          (Forall «x1» A (Forall «x2» A
            (Implies (Comb (Var b (Fun A B)) x1 === Comb (Var b (Fun A B)) x2)
                     (x1 === x2))))``

Overload OntoDef =
  ``λb. Abs (Var b (Fun A B))
          (Forall «y» B (Exists «x» A (y === Comb (Var b (Fun A B)) x)))``

Definition mk_eta_ctxt_cl_def:
  mk_eta_ctxt_cl ctxt = NewAxiom eta_ax :: ctxt
End

Definition mk_select_ctxt_cl_def:
  mk_select_ctxt_cl ctxt =
    NewAxiom select_ax ::
    NewConst «@» (Fun (Fun A Bool) A) ::
    ctxt
End

val mem = ``mem:'U->'U->bool``

Overload axiom_free = ``λl. EVERY (λu. ∀p. u ≠ NewAxiom p) l``

Theorem extends_CONS_I[local]:
  ∀u ctxt base. ctxt extends base ∧ u updates ctxt ⇒ (u::ctxt) extends base
Proof
  rw[extends_def] >> simp[Once relationTheory.RTC_CASES1] >> metis_tac[]
QED

(* closing an axiom over a variable keeps it satisfied *)

Theorem satisfies_Forall:
  is_set_theory ^mem ⇒
  ∀i sig nm ty b.
    is_interpretation sig i ∧ is_std_interpretation i ∧
    type_ok (tysof sig) ty ∧ term_ok sig b ∧ typeof b = Bool ∧
    is_forall_sig (tmsof sig) ∧ is_forall_interpretation (tmaof i) ∧
    i satisfies (sig,[],b) ⇒
    i satisfies (sig,[],Forall nm ty b)
Proof
  rw[satisfies_def] >>
  qspecl_then[`sig`,`i`,`v`,`nm`,`ty`,`b`]mp_tac (UNDISCH termsem_forall) >>
  simp[] >> disch_then SUBST1_TAC >>
  simp[boolean_eq_true] >> rw[] >>
  first_x_assum irule >>
  gvs[is_valuation_def,is_term_valuation_def,combinTheory.APPLY_UPDATE_THM] >>
  rw[] >> rw[]
QED

(* ------------------------------------------------------------------------
   The blocks have models
   ------------------------------------------------------------------------ *)

Theorem welltyped_eta_ax[local]:
  ∀nm. welltyped
         (Forall nm (Fun A B)
            (Abs x (Comb (Var nm (Fun A B)) x) === Var nm (Fun A B)))
Proof
  rw[welltyped_def]
  >- (qexists_tac`Bool` >> simp[EQUATION_HAS_TYPE_BOOL]) >>
  simp[equation_def]
QED

Theorem ACONV_eta_ax[local]:
  ACONV (Forall «f» (Fun A B) (Abs x (Comb gf x) === gf))
        (Forall «t» (Fun A B) (Abs x (Comb tf x) === tf))
Proof
  simp[ACONV_def,RACONV,ALPHAVARS_def,equation_def]
QED

Theorem eta_cl_has_model:
  is_set_theory ^mem ⇒
  ∀ctxt i.
    theory_ok (thyof ctxt) ∧ is_bool_sig (sigof ctxt) ∧
    i models thyof ctxt ∧ is_bool_interpretation i ⇒
    i models thyof (mk_eta_ctxt_cl ctxt)
Proof
  rw[] >>
  `is_std_sig (sigof ctxt)` by metis_tac[is_bool_sig_std] >>
  drule_all (UNDISCH eta_has_model) >>
  PURE_REWRITE_TAC[mk_eta_ctxt_def,mk_eta_ctxt_cl_def,models_NewAxiom] >>
  strip_tac >> conj_tac >- simp[] >>
  irule (UNDISCH satisfies_ACONV) >>
  conj_tac >- simp[welltyped_eta_ax] >>
  qexists_tac`Forall «f» (Fun A B) (Abs x (Comb gf x) === gf)` >>
  conj_tac >- simp[welltyped_eta_ax] >>
  conj_tac >- simp[ACONV_eta_ax] >>
  irule (UNDISCH satisfies_Forall) >>
  rpt conj_tac
  >~ [`typeof _ = Bool`] >- simp[equation_def]
  >~ [`term_ok _ _`]
  >- (rw[term_ok_equation,term_ok_def,type_ok_def] >> fs[is_std_sig_def])
  >~ [`type_ok _ (Fun A B)`] >- (rw[type_ok_def] >> fs[is_std_sig_def]) >>
  gvs[is_bool_sig_def,is_bool_interpretation_def,models_def]
QED

Theorem equal_on_bool_interpretation[local]:
  ∀s j1 j2.
    equal_on s j1 j2 ∧ is_bool_interpretation j1 ∧ is_bool_sig s ∧
    is_std_interpretation j2 ⇒
    is_bool_interpretation j2
Proof
  rw[is_bool_interpretation_def,is_true_interpretation_def,
     is_and_interpretation_def,is_implies_interpretation_def,
     is_forall_interpretation_def,is_exists_interpretation_def,
     is_or_interpretation_def,is_false_interpretation_def,
     is_not_interpretation_def] >>
  irule equal_on_interprets >>
  qexistsl_tac[`j1`,`s`] >>
  fs[is_bool_sig_def,is_true_sig_def,is_and_sig_def,is_implies_sig_def,
     is_forall_sig_def,is_exists_sig_def,is_or_sig_def,is_false_sig_def,
     is_not_sig_def] >>
  simp[type_ok_def,tyvars_def] >>
  fs[is_std_sig_def]
QED

Theorem term_ok_Forall[local]:
  ∀sig nm ty p.
    is_std_sig sig ∧ is_forall_sig (tmsof sig) ∧ type_ok (tysof sig) ty ∧
    term_ok sig p ∧ typeof p = Bool ⇒
    term_ok sig (Forall nm ty p) ∧ typeof (Forall nm ty p) = Bool
Proof
  rw[] >> imp_res_tac term_ok_welltyped >>
  rw[term_ok_def,type_ok_def] >> fs[is_std_sig_def,is_forall_sig_def] >>
  qexists_tac`[(ty,Tyvar «A»)]` >> rw[holSyntaxLibTheory.REV_ASSOCD]
QED

Theorem models_close_axiom[local]:
  is_set_theory ^mem ⇒
  ∀i ctxt nm ty p.
    i models thyof (NewAxiom p::ctxt) ∧
    is_forall_sig (tmsof ctxt) ∧ is_forall_interpretation (tmaof i) ∧
    type_ok (tysof ctxt) ty ∧ term_ok (sigof ctxt) p ∧ typeof p = Bool ⇒
    i models thyof (NewAxiom (Forall nm ty p)::ctxt)
Proof
  rw[models_NewAxiom] >>
  irule (UNDISCH satisfies_Forall) >>
  gvs[models_def,models_NewAxiom]
QED

Theorem select_cl_has_model:
  is_set_theory ^mem ⇒
  ∀ctxt i.
    theory_ok (thyof ctxt) ∧ is_bool_sig (sigof ctxt) ∧
    «@» ∉ FDOM (tmsof ctxt) ∧
    i models thyof ctxt ∧ is_bool_interpretation i ⇒
    ∃i'. equal_on (sigof ctxt) i i' ∧ i' models thyof (mk_select_ctxt_cl ctxt)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `is_std_sig (sigof ctxt)` by metis_tac[is_bool_sig_std] >>
  `is_implies_sig (tmsof ctxt)` by fs[is_bool_sig_def] >>
  `is_implies_interpretation (tmaof i)` by fs[is_bool_interpretation_def] >>
  qspec_then`ctxt`mp_tac (UNDISCH select_has_model) >>
  impl_tac >- simp[] >>
  disch_then(qspec_then`i`mp_tac) >>
  impl_tac >- simp[] >>
  strip_tac >>
  qexists_tac`i'` >> simp[] >>
  `NewConst «@» (Fun (Fun A Bool) A)::ctxt extends ctxt` by
    (irule extends_CONS_I >>
     simp[extends_def,updates_cases,type_ok_def] >> fs[is_std_sig_def]) >>
  `theory_ok (thyof (mk_select_ctxt ctxt))` by
    (irule (MP_CANON extends_theory_ok) >> qexists_tac`ctxt` >> simp[] >>
     irule select_extends >> fs[is_std_sig_def,is_implies_sig_def]) >>
  qabbrev_tac`C = NewConst «@» (Fun (Fun A Bool) A)::ctxt` >>
  qabbrev_tac`op = Implies (Comb P x) (Comb P (Comb (Select A) P))` >>
  `mk_select_ctxt ctxt = NewAxiom op::C` by
    simp[Abbr`C`,Abbr`op`,mk_select_ctxt_def] >>
  `mk_select_ctxt_cl ctxt =
     NewAxiom (Forall «P» (Fun A Bool) (Forall «x» A op))::C` by
    simp[Abbr`C`,Abbr`op`,mk_select_ctxt_cl_def] >>
  `is_bool_sig (sigof C)` by metis_tac[is_bool_sig_extends] >>
  `is_std_sig (sigof C)` by metis_tac[is_bool_sig_std] >>
  `is_forall_sig (tmsof C)` by fs[is_bool_sig_def] >>
  `term_ok (sigof C) op ∧ typeof op = Bool` by
    (qpat_x_assum`theory_ok (thyof (mk_select_ctxt _))`mp_tac >>
     simp[theory_ok_def] >> strip_tac >>
     first_x_assum(qspec_then`op`mp_tac) >>
     simp[conexts_of_upd_def] >> metis_tac[WELLTYPED_LEMMA]) >>
  `is_std_interpretation i'` by
    (qpat_x_assum`i' models _`mp_tac >> simp[models_def]) >>
  `is_bool_interpretation i'` by metis_tac[equal_on_bool_interpretation] >>
  `is_forall_interpretation (tmaof i')` by fs[is_bool_interpretation_def] >>
  qpat_x_assum`mk_select_ctxt_cl _ = _`SUBST1_TAC >>
  qpat_x_assum`mk_select_ctxt _ = _`
    (fn th => qpat_x_assum`i' models _`(assume_tac o REWRITE_RULE[th])) >>
  `term_ok (sigof C) (Forall «x» A op) ∧ typeof (Forall «x» A op) = Bool` by
    (irule term_ok_Forall >> simp[type_ok_def]) >>
  `type_ok (tysof C) (Fun A Bool)` by (simp[type_ok_def] >> fs[is_std_sig_def]) >>
  irule (UNDISCH models_close_axiom) >>
  ntac 5 (conj_tac >- simp[]) >>
  irule (UNDISCH models_close_axiom) >>
  simp[type_ok_def]
QED

(* ------------------------------------------------------------------------
   The blocks extend a context
   ------------------------------------------------------------------------ *)

Theorem eta_cl_extends:
  ∀ctxt. is_bool_sig (sigof ctxt) ⇒ mk_eta_ctxt_cl ctxt extends ctxt
Proof
  rpt strip_tac >>
  `is_std_sig (sigof ctxt)` by fs[is_bool_sig_def] >>
  `type_ok (tysof (sigof ctxt)) (Fun A B)` by
    (simp[type_ok_def] >> fs[is_std_sig_def]) >>
  `term_ok (sigof ctxt) (Abs x (Comb tf x) === tf)` by
    (simp[term_ok_equation] >> simp[term_ok_def,type_ok_def] >>
     fs[is_std_sig_def]) >>
  `typeof (Abs x (Comb tf x) === tf) = Bool` by simp[equation_def] >>
  `term_ok (sigof ctxt) (Forall «t» (Fun A B) (Abs x (Comb tf x) === tf)) ∧
   typeof (Forall «t» (Fun A B) (Abs x (Comb tf x) === tf)) = Bool` by
    (irule term_ok_Forall >> fs[is_bool_sig_def]) >>
  simp[mk_eta_ctxt_cl_def] >>
  irule extends_CONS_I >>
  simp[extends_def,updates_cases] >>
  metis_tac[term_ok_welltyped,WELLTYPED]
QED

Theorem select_cl_extends:
  ∀ctxt. is_bool_sig (sigof ctxt) ∧ «@» ∉ FDOM (tmsof ctxt) ⇒
    mk_select_ctxt_cl ctxt extends ctxt
Proof
  rpt strip_tac >>
  `is_std_sig (sigof ctxt)` by fs[is_bool_sig_def] >>
  `(NewConst «@» (Fun (Fun A Bool) A)::ctxt) extends ctxt` by
    (irule extends_CONS_I >>
     simp[extends_def,updates_cases,type_ok_def] >> fs[is_std_sig_def]) >>
  `is_bool_sig (sigof (NewConst «@» (Fun (Fun A Bool) A)::ctxt))` by
    (drule is_bool_sig_extends >> simp[]) >>
  `is_std_sig (sigof (NewConst «@» (Fun (Fun A Bool) A)::ctxt))` by
    fs[is_bool_sig_def] >>
  `term_ok (sigof (NewConst «@» (Fun (Fun A Bool) A)::ctxt))
     (Implies (Comb P x) (Comb P (Comb (Select A) P))) ∧
   typeof (Implies (Comb P x) (Comb P (Comb (Select A) P))) = Bool` by
    (simp[term_ok_def,type_ok_def,FLOOKUP_UPDATE] >>
     fs[is_std_sig_def,is_bool_sig_def,is_implies_sig_def,FLOOKUP_UPDATE]) >>
  `term_ok (sigof (NewConst «@» (Fun (Fun A Bool) A)::ctxt))
     (Forall «x» A (Implies (Comb P x) (Comb P (Comb (Select A) P)))) ∧
   typeof (Forall «x» A (Implies (Comb P x) (Comb P (Comb (Select A) P)))) =
     Bool` by
    (irule term_ok_Forall >> fs[is_bool_sig_def] >> simp[type_ok_def] >>
     fs[is_std_sig_def]) >>
  `term_ok (sigof (NewConst «@» (Fun (Fun A Bool) A)::ctxt))
     (Forall «P» (Fun A Bool)
       (Forall «x» A (Implies (Comb P x) (Comb P (Comb (Select A) P))))) ∧
   typeof (Forall «P» (Fun A Bool)
       (Forall «x» A (Implies (Comb P x) (Comb P (Comb (Select A) P))))) =
     Bool` by
    (irule term_ok_Forall >> fs[is_bool_sig_def] >> simp[type_ok_def] >>
     fs[is_std_sig_def]) >>
  simp[mk_select_ctxt_cl_def] >>
  irule extends_CONS_I >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[Once updates_cases] >>
  fs[] >>
  rpt (simp[Once has_type_cases])
QED

Theorem bool_ctxt_has_model[local]:
  is_set_theory ^mem ⇒ ∃i. i models thyof (mk_bool_ctxt init_ctxt)
Proof
  strip_tac >>
  drule init_ctxt_has_model >> strip_tac >>
  qspecl_then[`init_ctxt`,`mk_bool_ctxt init_ctxt`]mp_tac
    (UNDISCH extends_consistent) >>
  simp[bool_extends_init] >> strip_tac >>
  qsuff_tac`∃i'. equal_on (sigof init_ctxt) i i' ∧
                 i' models thyof (mk_bool_ctxt init_ctxt)`
  >- metis_tac[] >>
  first_x_assum irule >>
  simp[init_theory_ok] >> EVAL_TAC >> simp[]
QED

(* ------------------------------------------------------------------------
   Recognising the foundations of a context

   Each axiom is listed with every standard update its statement relies on,
   directly or through other definitions, beyond the initial signature. A
   context is recognised by the axioms it asserts, up to the names of bound
   variables, and by those updates being present. Recognition does not check
   that the context is legal; the results below assume separately that it
   extends init_ctxt.
   ------------------------------------------------------------------------ *)

Definition fhol_light_axioms_def:
  fhol_light_axioms =
    [(eta_ax, [ConstDef «T» TrueDef; ConstDef «!» ForallDef]);
     (select_ax,
      [ConstDef «T» TrueDef; ConstDef «/\\» AndDef; ConstDef «==>» ImpliesDef;
       ConstDef «!» ForallDef; NewConst «@» (Fun (Fun A Bool) A)])]
End

Definition hol_light_axioms_def:
  hol_light_axioms =
    (infinity_ax,
     [ConstDef «T» TrueDef; ConstDef «/\\» AndDef; ConstDef «==>» ImpliesDef;
      ConstDef «!» ForallDef; ConstDef «?» ExistsDef; ConstDef «F» FalseDef;
      ConstDef «~» NotDef; NewType «ind» 0;
      ConstDef «ONE_ONE» (OneOneDef «f»); ConstDef «ONTO» (OntoDef «f»)]) ::
    fhol_light_axioms
End

Definition fhol_light_ctxt_def:
  fhol_light_ctxt ctxt ⇔ allowed_axioms fhol_light_axioms ctxt
End

Definition hol_light_ctxt_def:
  hol_light_ctxt ctxt ⇔ allowed_axioms hol_light_axioms ctxt
End

(* Declaring ind or defining ONE_ONE and ONTO does not count. *)
Definition asserts_infinity_def:
  asserts_infinity ctxt ⇔ EXISTS (ACONV infinity_ax) (axexts ctxt)
End

Theorem axiom_free_light_ctxt:
  ∀ctxt. axiom_free ctxt ⇒ fhol_light_ctxt ctxt ∧ hol_light_ctxt ctxt
Proof
  simp[fhol_light_ctxt_def,hol_light_ctxt_def,axiom_free_allowed]
QED

Theorem fhol_light_hol_light:
  ∀ctxt. fhol_light_ctxt ctxt ⇒ hol_light_ctxt ctxt
Proof
  rw[fhol_light_ctxt_def,hol_light_ctxt_def] >>
  irule allowed_axioms_mono >> first_assum (irule_at Any) >>
  simp[hol_light_axioms_def,SUBSET_DEF]
QED

Theorem hol_light_fhol_light:
  ∀ctxt. hol_light_ctxt ctxt ∧ ¬asserts_infinity ctxt ⇒ fhol_light_ctxt ctxt
Proof
  rw[fhol_light_ctxt_def,hol_light_ctxt_def,asserts_infinity_def,
     allowed_axioms_def,hol_light_axioms_def,EVERY_MEM] >>
  first_x_assum drule >> fs[EVERY_MEM] >> metis_tac[]
QED

(* ------------------------------------------------------------------------
   The reference contexts: the blocks with nothing in between
   ------------------------------------------------------------------------ *)

Theorem fhol_light_base_extends[local]:
  mk_select_ctxt_cl (mk_eta_ctxt_cl (mk_bool_ctxt init_ctxt)) extends
  init_ctxt ∧
  is_bool_sig (sigof (mk_select_ctxt_cl (mk_eta_ctxt_cl
    (mk_bool_ctxt init_ctxt))))
Proof
  `is_std_sig (sigof init_ctxt)` by EVAL_TAC >>
  `is_bool_sig (sigof (mk_bool_ctxt init_ctxt))` by
    metis_tac[bool_has_bool_sig] >>
  `mk_eta_ctxt_cl (mk_bool_ctxt init_ctxt) extends mk_bool_ctxt init_ctxt` by
    metis_tac[eta_cl_extends] >>
  `is_bool_sig (sigof (mk_eta_ctxt_cl (mk_bool_ctxt init_ctxt)))` by
    metis_tac[is_bool_sig_extends] >>
  `«@» ∉ FDOM (tmsof (mk_eta_ctxt_cl (mk_bool_ctxt init_ctxt)))` by EVAL_TAC >>
  `mk_select_ctxt_cl (mk_eta_ctxt_cl (mk_bool_ctxt init_ctxt)) extends
   mk_eta_ctxt_cl (mk_bool_ctxt init_ctxt)` by metis_tac[select_cl_extends] >>
  conj_asm1_tac
  >- metis_tac[extends_trans,bool_extends_init] >>
  metis_tac[is_bool_sig_extends,bool_extends_init,extends_trans]
QED

Theorem hol_light_base_extends[local]:
  mk_infinity_ctxt
    (mk_select_ctxt_cl (mk_eta_ctxt_cl (mk_bool_ctxt init_ctxt))) extends
  init_ctxt
Proof
  irule extends_trans >>
  strip_assume_tac fhol_light_base_extends >>
  first_assum (irule_at Any) >>
  irule infinity_extends >>
  `theory_ok (thyof (mk_select_ctxt_cl (mk_eta_ctxt_cl
     (mk_bool_ctxt init_ctxt))))` by
    metis_tac[extends_theory_ok,init_theory_ok] >>
  asm_rewrite_tac [] >> EVAL_TAC
QED

Theorem fhol_light_reference:
  reference_table fhol_light_axioms
    (mk_select_ctxt_cl (mk_eta_ctxt_cl (mk_bool_ctxt init_ctxt)))
Proof
  irule check_table_reference >> EVAL_TAC
QED

Theorem hol_light_reference:
  reference_table hol_light_axioms
    (mk_infinity_ctxt
      (mk_select_ctxt_cl (mk_eta_ctxt_cl (mk_bool_ctxt init_ctxt))))
Proof
  irule check_table_reference >> EVAL_TAC
QED

Theorem fhol_light_base_has_model[local]:
  is_set_theory ^mem ⇒
  ∃i. i models
      thyof (mk_select_ctxt_cl (mk_eta_ctxt_cl (mk_bool_ctxt init_ctxt))) ∧
      is_bool_interpretation i
Proof
  strip_tac >>
  drule bool_ctxt_has_model >> strip_tac >>
  `is_std_sig (sigof init_ctxt)` by EVAL_TAC >>
  `is_bool_sig (sigof (mk_bool_ctxt init_ctxt))` by
    metis_tac[bool_has_bool_sig] >>
  `«@» ∉ FDOM (tmsof (mk_eta_ctxt_cl (mk_bool_ctxt init_ctxt)))` by EVAL_TAC >>
  assume_tac bool_extends_init >>
  qabbrev_tac `b = mk_bool_ctxt init_ctxt` >>
  `b extends b` by simp[extends_def] >>
  `mk_eta_ctxt_cl b extends b` by metis_tac[eta_cl_extends] >>
  `is_bool_sig (sigof (mk_eta_ctxt_cl b))` by metis_tac[is_bool_sig_extends] >>
  `mk_select_ctxt_cl (mk_eta_ctxt_cl b) extends b` by
    metis_tac[select_cl_extends,extends_trans] >>
  `theory_ok (thyof b) ∧ theory_ok (thyof (mk_eta_ctxt_cl b))` by
    metis_tac[extends_theory_ok,init_theory_ok] >>
  `is_bool_interpretation i` by
    metis_tac[extends_is_bool_interpretation] >>
  `i models thyof (mk_eta_ctxt_cl b)` by metis_tac[eta_cl_has_model] >>
  drule_all (UNDISCH select_cl_has_model) >> strip_tac >>
  metis_tac[extends_is_bool_interpretation]
QED

Theorem hol_light_base_has_model[local]:
  is_set_theory ^mem ∧ (∃inf. is_infinite ^mem inf) ⇒
  ∃i. i models
      thyof (mk_infinity_ctxt
        (mk_select_ctxt_cl (mk_eta_ctxt_cl (mk_bool_ctxt init_ctxt))))
Proof
  strip_tac >>
  drule fhol_light_base_has_model >> strip_tac >>
  strip_assume_tac fhol_light_base_extends >>
  qspec_then
    `mk_select_ctxt_cl (mk_eta_ctxt_cl (mk_bool_ctxt init_ctxt))` mp_tac
    (infinity_has_model |> ONCE_REWRITE_RULE [GSYM AND_IMP_INTRO]
                        |> UNDISCH |> UNDISCH) >>
  impl_tac
  >- (
    assume_tac init_theory_ok >> imp_res_tac extends_theory_ok >>
    asm_rewrite_tac [] >> EVAL_TAC) >>
  disch_then (qspec_then `i` mp_tac) >>
  impl_tac >- fs[is_bool_interpretation_def] >>
  metis_tac[]
QED

Theorem fhol_light_has_model:
  is_set_theory ^mem ⇒
  ∀ctxt. ctxt extends init_ctxt ∧ fhol_light_ctxt ctxt ⇒
    theory_ok (thyof ctxt) ∧ ∃i. i models thyof ctxt
Proof
  strip_tac >> gen_tac >> strip_tac >>
  conj_tac >- metis_tac[extends_theory_ok,init_theory_ok] >>
  irule (MP_CANON reference_has_model) >> simp[] >>
  metis_tac[fhol_light_reference,fhol_light_base_extends,
            fhol_light_base_has_model,fhol_light_ctxt_def]
QED

Theorem hol_light_has_model:
  is_set_theory ^mem ∧ (∃inf. is_infinite ^mem inf) ⇒
  ∀ctxt. ctxt extends init_ctxt ∧ hol_light_ctxt ctxt ⇒
    theory_ok (thyof ctxt) ∧ ∃i. i models thyof ctxt
Proof
  strip_tac >> gen_tac >> strip_tac >>
  conj_tac >- metis_tac[extends_theory_ok,init_theory_ok] >>
  irule (MP_CANON reference_has_model) >> simp[] >>
  metis_tac[hol_light_reference,hol_light_base_extends,
            hol_light_base_has_model,hol_light_ctxt_def]
QED

Theorem init_light_consistent:
  ∀ctxt. ctxt extends init_ctxt ∧ axiom_free ctxt ⇒
    consistent_theory (thyof ctxt)
Proof
  rw[] >>
  mp_tac (Q.ISPEC`V_mem` (Q.GEN`mem` min_hol_consistent)) >>
  simp[is_set_theory_V] >>
  disch_then irule >> fs[EVERY_MEM] >> metis_tac[]
QED

Theorem fhol_light_consistent:
  ∀ctxt. ctxt extends init_ctxt ∧ fhol_light_ctxt ctxt ⇒
    consistent_theory (thyof ctxt)
Proof
  rw[] >>
  mp_tac (Q.ISPEC`V_mem` (Q.GEN`mem` proves_consistent)) >>
  simp[is_set_theory_V] >>
  disch_then irule >>
  mp_tac (Q.ISPEC`V_mem` (Q.GEN`mem` fhol_light_has_model)) >>
  simp[is_set_theory_V] >>
  disch_then(qspec_then`ctxt`mp_tac) >> simp[] >> metis_tac[]
QED

Theorem hol_light_consistent:
  (∃inf. is_infinite V_mem inf) ⇒
  ∀ctxt. ctxt extends init_ctxt ∧ hol_light_ctxt ctxt ⇒
    consistent_theory (thyof ctxt)
Proof
  rw[] >>
  mp_tac (Q.ISPEC`V_mem` (Q.GEN`mem` proves_consistent)) >>
  simp[is_set_theory_V] >>
  disch_then irule >>
  mp_tac (Q.ISPEC`V_mem` (Q.GEN`mem` hol_light_has_model)) >>
  simp[is_set_theory_V] >>
  impl_tac >- metis_tac[] >>
  disch_then(qspec_then`ctxt`mp_tac) >> simp[] >> metis_tac[]
QED

Theorem hol_light_no_infinity_consistent:
  ∀ctxt. ctxt extends init_ctxt ∧ hol_light_ctxt ctxt ∧
    ¬asserts_infinity ctxt ⇒
    consistent_theory (thyof ctxt)
Proof
  metis_tac[hol_light_fhol_light,fhol_light_consistent]
QED

(* ------------------------------------------------------------------------
   The hypotheses are satisfiable

   Each consistency result assumes that a context extends init_ctxt and is
   recognised. The reference contexts satisfy both.
   ------------------------------------------------------------------------ *)

Theorem init_light_nonempty:
  ∃ctxt. ctxt extends init_ctxt ∧ axiom_free ctxt
Proof
  qexists_tac`init_ctxt` >> simp[extends_def] >> EVAL_TAC >> simp[]
QED

Theorem fhol_light_nonempty:
  ∃ctxt. ctxt extends init_ctxt ∧ fhol_light_ctxt ctxt
Proof
  qexists_tac `mk_select_ctxt_cl (mk_eta_ctxt_cl (mk_bool_ctxt init_ctxt))` >>
  simp[fhol_light_base_extends] >> EVAL_TAC
QED

Theorem hol_light_nonempty:
  ∃ctxt. ctxt extends init_ctxt ∧ hol_light_ctxt ctxt
Proof
  qexists_tac `mk_infinity_ctxt
    (mk_select_ctxt_cl (mk_eta_ctxt_cl (mk_bool_ctxt init_ctxt)))` >>
  simp[hol_light_base_extends] >> EVAL_TAC
QED

(* ------------------------------------------------------------------------
   The measured context.

   What follows is the first 42 updates - newest first, so the oldest
   position 1 is last - of the record the Candle kernel printed for a
   session that loaded core HOL Light. It is a mechanical retranslation of
   that record's s-expressions through the grammar of print_thm. Beyond
   position 42 the session declares no further axiom.
   ------------------------------------------------------------------------ *)

Definition measured_prefix_def:
  measured_prefix =
    (* 42 *)
    [ NewAxiom (Comb (Const «?» (Tyapp «fun» [Tyapp «fun» [Tyapp «fun»
      [Tyapp «ind» []; Tyapp «ind» []]; Tyapp «bool» []]; Tyapp «bool» []]))
      (Abs (Var «f» (Tyapp «fun» [Tyapp «ind» []; Tyapp «ind» []])) (Comb
      (Comb (Const «/\\» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp
      «bool» []; Tyapp «bool» []]])) (Comb (Const «ONE_ONE» (Tyapp «fun»
      [Tyapp «fun» [Tyapp «ind» []; Tyapp «ind» []]; Tyapp «bool» []])) (Var
      «f» (Tyapp «fun» [Tyapp «ind» []; Tyapp «ind» []])))) (Comb (Const «~»
      (Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []])) (Comb (Const «ONTO»
      (Tyapp «fun» [Tyapp «fun» [Tyapp «ind» []; Tyapp «ind» []]; Tyapp
      «bool» []])) (Var «f» (Tyapp «fun» [Tyapp «ind» []; Tyapp «ind»
      []])))))))
    (* 41 *)
    ; ConstSpec [(«ONTO»,Abs (Var «_2045» (Tyapp «fun» [Tyvar «A»; Tyvar
      «B»])) (Comb (Const «!» (Tyapp «fun» [Tyapp «fun» [Tyvar «B»; Tyapp
      «bool» []]; Tyapp «bool» []])) (Abs (Var «y» (Tyvar «B»)) (Comb (Const
      «?» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]; Tyapp
      «bool» []])) (Abs (Var «x» (Tyvar «A»)) (Comb (Comb (Const «=» (Tyapp
      «fun» [Tyvar «B»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]])) (Var «y»
      (Tyvar «B»))) (Comb (Var «_2045» (Tyapp «fun» [Tyvar «A»; Tyvar «B»]))
      (Var «x» (Tyvar «A»)))))))))] (Comb (Comb (Const «=» (Tyapp «fun»
      [Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyvar «B»]; Tyapp «bool» []];
      Tyapp «fun» [Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyvar «B»]; Tyapp
      «bool» []]; Tyapp «bool» []]])) (Var «ONTO» (Tyapp «fun» [Tyapp «fun»
      [Tyvar «A»; Tyvar «B»]; Tyapp «bool» []]))) (Abs (Var «_2045» (Tyapp
      «fun» [Tyvar «A»; Tyvar «B»])) (Comb (Const «!» (Tyapp «fun» [Tyapp
      «fun» [Tyvar «B»; Tyapp «bool» []]; Tyapp «bool» []])) (Abs (Var «y»
      (Tyvar «B»)) (Comb (Const «?» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»;
      Tyapp «bool» []]; Tyapp «bool» []])) (Abs (Var «x» (Tyvar «A»)) (Comb
      (Comb (Const «=» (Tyapp «fun» [Tyvar «B»; Tyapp «fun» [Tyvar «B»;
      Tyapp «bool» []]])) (Var «y» (Tyvar «B»))) (Comb (Var «_2045» (Tyapp
      «fun» [Tyvar «A»; Tyvar «B»])) (Var «x» (Tyvar «A»))))))))))
    (* 40 *)
    ; ConstSpec [(«ONE_ONE»,Abs (Var «_2040» (Tyapp «fun» [Tyvar «A»; Tyvar
      «B»])) (Comb (Const «!» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp
      «bool» []]; Tyapp «bool» []])) (Abs (Var «x1» (Tyvar «A»)) (Comb
      (Const «!» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []];
      Tyapp «bool» []])) (Abs (Var «x2» (Tyvar «A»)) (Comb (Comb (Const
      «==>» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» [];
      Tyapp «bool» []]])) (Comb (Comb (Const «=» (Tyapp «fun» [Tyvar «B»;
      Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]])) (Comb (Var «_2040» (Tyapp
      «fun» [Tyvar «A»; Tyvar «B»])) (Var «x1» (Tyvar «A»)))) (Comb (Var
      «_2040» (Tyapp «fun» [Tyvar «A»; Tyvar «B»])) (Var «x2» (Tyvar
      «A»))))) (Comb (Comb (Const «=» (Tyapp «fun» [Tyvar «A»; Tyapp «fun»
      [Tyvar «A»; Tyapp «bool» []]])) (Var «x1» (Tyvar «A»))) (Var «x2»
      (Tyvar «A»)))))))))] (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «fun»
      [Tyapp «fun» [Tyvar «A»; Tyvar «B»]; Tyapp «bool» []]; Tyapp «fun»
      [Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyvar «B»]; Tyapp «bool» []];
      Tyapp «bool» []]])) (Var «ONE_ONE» (Tyapp «fun» [Tyapp «fun» [Tyvar
      «A»; Tyvar «B»]; Tyapp «bool» []]))) (Abs (Var «_2040» (Tyapp «fun»
      [Tyvar «A»; Tyvar «B»])) (Comb (Const «!» (Tyapp «fun» [Tyapp «fun»
      [Tyvar «A»; Tyapp «bool» []]; Tyapp «bool» []])) (Abs (Var «x1» (Tyvar
      «A»)) (Comb (Const «!» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp
      «bool» []]; Tyapp «bool» []])) (Abs (Var «x2» (Tyvar «A»)) (Comb (Comb
      (Const «==>» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool»
      []; Tyapp «bool» []]])) (Comb (Comb (Const «=» (Tyapp «fun» [Tyvar
      «B»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]])) (Comb (Var «_2040»
      (Tyapp «fun» [Tyvar «A»; Tyvar «B»])) (Var «x1» (Tyvar «A»)))) (Comb
      (Var «_2040» (Tyapp «fun» [Tyvar «A»; Tyvar «B»])) (Var «x2» (Tyvar
      «A»))))) (Comb (Comb (Const «=» (Tyapp «fun» [Tyvar «A»; Tyapp «fun»
      [Tyvar «A»; Tyapp «bool» []]])) (Var «x1» (Tyvar «A»))) (Var «x2»
      (Tyvar «A»))))))))))
    (* 39 *)
    ; NewType «ind» 0
    (* 38 *)
    ; ConstSpec [(«PASSOC»,Abs (Var «_1297» (Tyapp «fun» [Tyapp «prod»
      [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyvar «C»]; Tyvar «D»])) (Abs
      (Var «_1298» (Tyapp «prod» [Tyvar «A»; Tyapp «prod» [Tyvar «B»; Tyvar
      «C»]])) (Comb (Var «_1297» (Tyapp «fun» [Tyapp «prod» [Tyapp «prod»
      [Tyvar «A»; Tyvar «B»]; Tyvar «C»]; Tyvar «D»])) (Comb (Comb (Const
      «,» (Tyapp «fun» [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyapp «fun»
      [Tyvar «C»; Tyapp «prod» [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyvar
      «C»]]])) (Comb (Comb (Const «,» (Tyapp «fun» [Tyvar «A»; Tyapp «fun»
      [Tyvar «B»; Tyapp «prod» [Tyvar «A»; Tyvar «B»]]])) (Comb (Const «FST»
      (Tyapp «fun» [Tyapp «prod» [Tyvar «A»; Tyapp «prod» [Tyvar «B»; Tyvar
      «C»]]; Tyvar «A»])) (Var «_1298» (Tyapp «prod» [Tyvar «A»; Tyapp
      «prod» [Tyvar «B»; Tyvar «C»]])))) (Comb (Const «FST» (Tyapp «fun»
      [Tyapp «prod» [Tyvar «B»; Tyvar «C»]; Tyvar «B»])) (Comb (Const «SND»
      (Tyapp «fun» [Tyapp «prod» [Tyvar «A»; Tyapp «prod» [Tyvar «B»; Tyvar
      «C»]]; Tyapp «prod» [Tyvar «B»; Tyvar «C»]])) (Var «_1298» (Tyapp
      «prod» [Tyvar «A»; Tyapp «prod» [Tyvar «B»; Tyvar «C»]])))))) (Comb
      (Const «SND» (Tyapp «fun» [Tyapp «prod» [Tyvar «B»; Tyvar «C»]; Tyvar
      «C»])) (Comb (Const «SND» (Tyapp «fun» [Tyapp «prod» [Tyvar «A»; Tyapp
      «prod» [Tyvar «B»; Tyvar «C»]]; Tyapp «prod» [Tyvar «B»; Tyvar «C»]]))
      (Var «_1298» (Tyapp «prod» [Tyvar «A»; Tyapp «prod» [Tyvar «B»; Tyvar
      «C»]]))))))))] (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «fun» [Tyapp
      «fun» [Tyapp «prod» [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyvar «C»];
      Tyvar «D»]; Tyapp «fun» [Tyapp «prod» [Tyvar «A»; Tyapp «prod» [Tyvar
      «B»; Tyvar «C»]]; Tyvar «D»]]; Tyapp «fun» [Tyapp «fun» [Tyapp «fun»
      [Tyapp «prod» [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyvar «C»]; Tyvar
      «D»]; Tyapp «fun» [Tyapp «prod» [Tyvar «A»; Tyapp «prod» [Tyvar «B»;
      Tyvar «C»]]; Tyvar «D»]]; Tyapp «bool» []]])) (Var «PASSOC» (Tyapp
      «fun» [Tyapp «fun» [Tyapp «prod» [Tyapp «prod» [Tyvar «A»; Tyvar «B»];
      Tyvar «C»]; Tyvar «D»]; Tyapp «fun» [Tyapp «prod» [Tyvar «A»; Tyapp
      «prod» [Tyvar «B»; Tyvar «C»]]; Tyvar «D»]]))) (Abs (Var «_1297»
      (Tyapp «fun» [Tyapp «prod» [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyvar
      «C»]; Tyvar «D»])) (Abs (Var «_1298» (Tyapp «prod» [Tyvar «A»; Tyapp
      «prod» [Tyvar «B»; Tyvar «C»]])) (Comb (Var «_1297» (Tyapp «fun»
      [Tyapp «prod» [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyvar «C»]; Tyvar
      «D»])) (Comb (Comb (Const «,» (Tyapp «fun» [Tyapp «prod» [Tyvar «A»;
      Tyvar «B»]; Tyapp «fun» [Tyvar «C»; Tyapp «prod» [Tyapp «prod» [Tyvar
      «A»; Tyvar «B»]; Tyvar «C»]]])) (Comb (Comb (Const «,» (Tyapp «fun»
      [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «prod» [Tyvar «A»; Tyvar
      «B»]]])) (Comb (Const «FST» (Tyapp «fun» [Tyapp «prod» [Tyvar «A»;
      Tyapp «prod» [Tyvar «B»; Tyvar «C»]]; Tyvar «A»])) (Var «_1298» (Tyapp
      «prod» [Tyvar «A»; Tyapp «prod» [Tyvar «B»; Tyvar «C»]])))) (Comb
      (Const «FST» (Tyapp «fun» [Tyapp «prod» [Tyvar «B»; Tyvar «C»]; Tyvar
      «B»])) (Comb (Const «SND» (Tyapp «fun» [Tyapp «prod» [Tyvar «A»; Tyapp
      «prod» [Tyvar «B»; Tyvar «C»]]; Tyapp «prod» [Tyvar «B»; Tyvar «C»]]))
      (Var «_1298» (Tyapp «prod» [Tyvar «A»; Tyapp «prod» [Tyvar «B»; Tyvar
      «C»]])))))) (Comb (Const «SND» (Tyapp «fun» [Tyapp «prod» [Tyvar «B»;
      Tyvar «C»]; Tyvar «C»])) (Comb (Const «SND» (Tyapp «fun» [Tyapp «prod»
      [Tyvar «A»; Tyapp «prod» [Tyvar «B»; Tyvar «C»]]; Tyapp «prod» [Tyvar
      «B»; Tyvar «C»]])) (Var «_1298» (Tyapp «prod» [Tyvar «A»; Tyapp «prod»
      [Tyvar «B»; Tyvar «C»]])))))))))
    (* 37 *)
    ; ConstSpec [(«UNCURRY»,Abs (Var «_1280» (Tyapp «fun» [Tyvar «A»; Tyapp
      «fun» [Tyvar «B»; Tyvar «C»]])) (Abs (Var «_1281» (Tyapp «prod» [Tyvar
      «A»; Tyvar «B»])) (Comb (Comb (Var «_1280» (Tyapp «fun» [Tyvar «A»;
      Tyapp «fun» [Tyvar «B»; Tyvar «C»]])) (Comb (Const «FST» (Tyapp «fun»
      [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyvar «A»])) (Var «_1281» (Tyapp
      «prod» [Tyvar «A»; Tyvar «B»])))) (Comb (Const «SND» (Tyapp «fun»
      [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyvar «B»])) (Var «_1281» (Tyapp
      «prod» [Tyvar «A»; Tyvar «B»]))))))] (Comb (Comb (Const «=» (Tyapp
      «fun» [Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»;
      Tyvar «C»]]; Tyapp «fun» [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyvar
      «C»]]; Tyapp «fun» [Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «fun»
      [Tyvar «B»; Tyvar «C»]]; Tyapp «fun» [Tyapp «prod» [Tyvar «A»; Tyvar
      «B»]; Tyvar «C»]]; Tyapp «bool» []]])) (Var «UNCURRY» (Tyapp «fun»
      [Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyvar «C»]]; Tyapp
      «fun» [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyvar «C»]]))) (Abs (Var
      «_1280» (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyvar «C»]]))
      (Abs (Var «_1281» (Tyapp «prod» [Tyvar «A»; Tyvar «B»])) (Comb (Comb
      (Var «_1280» (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyvar
      «C»]])) (Comb (Const «FST» (Tyapp «fun» [Tyapp «prod» [Tyvar «A»;
      Tyvar «B»]; Tyvar «A»])) (Var «_1281» (Tyapp «prod» [Tyvar «A»; Tyvar
      «B»])))) (Comb (Const «SND» (Tyapp «fun» [Tyapp «prod» [Tyvar «A»;
      Tyvar «B»]; Tyvar «B»])) (Var «_1281» (Tyapp «prod» [Tyvar «A»; Tyvar
      «B»])))))))
    (* 36 *)
    ; ConstSpec [(«CURRY»,Abs (Var «_1259» (Tyapp «fun» [Tyapp «prod» [Tyvar
      «A»; Tyvar «B»]; Tyvar «C»])) (Abs (Var «_1260» (Tyvar «A»)) (Abs (Var
      «_1261» (Tyvar «B»)) (Comb (Var «_1259» (Tyapp «fun» [Tyapp «prod»
      [Tyvar «A»; Tyvar «B»]; Tyvar «C»])) (Comb (Comb (Const «,» (Tyapp
      «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «prod» [Tyvar «A»;
      Tyvar «B»]]])) (Var «_1260» (Tyvar «A»))) (Var «_1261» (Tyvar
      «B»)))))))] (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «fun» [Tyapp
      «fun» [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyvar «C»]; Tyapp «fun»
      [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyvar «C»]]]; Tyapp «fun» [Tyapp
      «fun» [Tyapp «fun» [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyvar «C»];
      Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyvar «C»]]]; Tyapp
      «bool» []]])) (Var «CURRY» (Tyapp «fun» [Tyapp «fun» [Tyapp «prod»
      [Tyvar «A»; Tyvar «B»]; Tyvar «C»]; Tyapp «fun» [Tyvar «A»; Tyapp
      «fun» [Tyvar «B»; Tyvar «C»]]]))) (Abs (Var «_1259» (Tyapp «fun»
      [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyvar «C»])) (Abs (Var «_1260»
      (Tyvar «A»)) (Abs (Var «_1261» (Tyvar «B»)) (Comb (Var «_1259» (Tyapp
      «fun» [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyvar «C»])) (Comb (Comb
      (Const «,» (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp
      «prod» [Tyvar «A»; Tyvar «B»]]])) (Var «_1260» (Tyvar «A»))) (Var
      «_1261» (Tyvar «B»))))))))
    (* 35 *)
    ; ConstSpec [(«SND»,Abs (Var «p» (Tyapp «prod» [Tyvar «A»; Tyvar «B»]))
      (Comb (Const «@» (Tyapp «fun» [Tyapp «fun» [Tyvar «B»; Tyapp «bool»
      []]; Tyvar «B»])) (Abs (Var «y» (Tyvar «B»)) (Comb (Const «?» (Tyapp
      «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]; Tyapp «bool» []]))
      (Abs (Var «x» (Tyvar «A»)) (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp
      «prod» [Tyvar «A»; Tyvar «B»]; Tyapp «fun» [Tyapp «prod» [Tyvar «A»;
      Tyvar «B»]; Tyapp «bool» []]])) (Var «p» (Tyapp «prod» [Tyvar «A»;
      Tyvar «B»]))) (Comb (Comb (Const «,» (Tyapp «fun» [Tyvar «A»; Tyapp
      «fun» [Tyvar «B»; Tyapp «prod» [Tyvar «A»; Tyvar «B»]]])) (Var «x»
      (Tyvar «A»))) (Var «y» (Tyvar «B»)))))))))] (Comb (Comb (Const «=»
      (Tyapp «fun» [Tyapp «fun» [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyvar
      «B»]; Tyapp «fun» [Tyapp «fun» [Tyapp «prod» [Tyvar «A»; Tyvar «B»];
      Tyvar «B»]; Tyapp «bool» []]])) (Var «SND» (Tyapp «fun» [Tyapp «prod»
      [Tyvar «A»; Tyvar «B»]; Tyvar «B»]))) (Abs (Var «p» (Tyapp «prod»
      [Tyvar «A»; Tyvar «B»])) (Comb (Const «@» (Tyapp «fun» [Tyapp «fun»
      [Tyvar «B»; Tyapp «bool» []]; Tyvar «B»])) (Abs (Var «y» (Tyvar «B»))
      (Comb (Const «?» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «bool»
      []]; Tyapp «bool» []])) (Abs (Var «x» (Tyvar «A»)) (Comb (Comb (Const
      «=» (Tyapp «fun» [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyapp «fun»
      [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyapp «bool» []]])) (Var «p»
      (Tyapp «prod» [Tyvar «A»; Tyvar «B»]))) (Comb (Comb (Const «,» (Tyapp
      «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «prod» [Tyvar «A»;
      Tyvar «B»]]])) (Var «x» (Tyvar «A»))) (Var «y» (Tyvar «B»))))))))))
    (* 34 *)
    ; ConstSpec [(«FST»,Abs (Var «p» (Tyapp «prod» [Tyvar «A»; Tyvar «B»]))
      (Comb (Const «@» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «bool»
      []]; Tyvar «A»])) (Abs (Var «x» (Tyvar «A»)) (Comb (Const «?» (Tyapp
      «fun» [Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]; Tyapp «bool» []]))
      (Abs (Var «y» (Tyvar «B»)) (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp
      «prod» [Tyvar «A»; Tyvar «B»]; Tyapp «fun» [Tyapp «prod» [Tyvar «A»;
      Tyvar «B»]; Tyapp «bool» []]])) (Var «p» (Tyapp «prod» [Tyvar «A»;
      Tyvar «B»]))) (Comb (Comb (Const «,» (Tyapp «fun» [Tyvar «A»; Tyapp
      «fun» [Tyvar «B»; Tyapp «prod» [Tyvar «A»; Tyvar «B»]]])) (Var «x»
      (Tyvar «A»))) (Var «y» (Tyvar «B»)))))))))] (Comb (Comb (Const «=»
      (Tyapp «fun» [Tyapp «fun» [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyvar
      «A»]; Tyapp «fun» [Tyapp «fun» [Tyapp «prod» [Tyvar «A»; Tyvar «B»];
      Tyvar «A»]; Tyapp «bool» []]])) (Var «FST» (Tyapp «fun» [Tyapp «prod»
      [Tyvar «A»; Tyvar «B»]; Tyvar «A»]))) (Abs (Var «p» (Tyapp «prod»
      [Tyvar «A»; Tyvar «B»])) (Comb (Const «@» (Tyapp «fun» [Tyapp «fun»
      [Tyvar «A»; Tyapp «bool» []]; Tyvar «A»])) (Abs (Var «x» (Tyvar «A»))
      (Comb (Const «?» (Tyapp «fun» [Tyapp «fun» [Tyvar «B»; Tyapp «bool»
      []]; Tyapp «bool» []])) (Abs (Var «y» (Tyvar «B»)) (Comb (Comb (Const
      «=» (Tyapp «fun» [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyapp «fun»
      [Tyapp «prod» [Tyvar «A»; Tyvar «B»]; Tyapp «bool» []]])) (Var «p»
      (Tyapp «prod» [Tyvar «A»; Tyvar «B»]))) (Comb (Comb (Const «,» (Tyapp
      «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «prod» [Tyvar «A»;
      Tyvar «B»]]])) (Var «x» (Tyvar «A»))) (Var «y» (Tyvar «B»))))))))))
    (* 33 *)
    ; ConstSpec [(«,»,Abs (Var «x» (Tyvar «A»)) (Abs (Var «y» (Tyvar «B»))
      (Comb (Const «ABS_prod» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp
      «fun» [Tyvar «B»; Tyapp «bool» []]]; Tyapp «prod» [Tyvar «A»; Tyvar
      «B»]])) (Comb (Comb (Const «mk_pair» (Tyapp «fun» [Tyvar «A»; Tyapp
      «fun» [Tyvar «B»; Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»;
      Tyapp «bool» []]]]])) (Var «x» (Tyvar «A»))) (Var «y» (Tyvar
      «B»))))))] (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «fun» [Tyvar
      «A»; Tyapp «fun» [Tyvar «B»; Tyapp «prod» [Tyvar «A»; Tyvar «B»]]];
      Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp
      «prod» [Tyvar «A»; Tyvar «B»]]]; Tyapp «bool» []]])) (Var «,» (Tyapp
      «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «prod» [Tyvar «A»;
      Tyvar «B»]]]))) (Abs (Var «x» (Tyvar «A»)) (Abs (Var «y» (Tyvar «B»))
      (Comb (Const «ABS_prod» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp
      «fun» [Tyvar «B»; Tyapp «bool» []]]; Tyapp «prod» [Tyvar «A»; Tyvar
      «B»]])) (Comb (Comb (Const «mk_pair» (Tyapp «fun» [Tyvar «A»; Tyapp
      «fun» [Tyvar «B»; Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»;
      Tyapp «bool» []]]]])) (Var «x» (Tyvar «A»))) (Var «y» (Tyvar
      «B»)))))))
    (* 32 *)
    ; TypeDefn «prod» (Abs (Var «x» (Tyapp «fun» [Tyvar «A»; Tyapp «fun»
      [Tyvar «B»; Tyapp «bool» []]])) (Comb (Const «?» (Tyapp «fun» [Tyapp
      «fun» [Tyvar «A»; Tyapp «bool» []]; Tyapp «bool» []])) (Abs (Var «a»
      (Tyvar «A»)) (Comb (Const «?» (Tyapp «fun» [Tyapp «fun» [Tyvar «B»;
      Tyapp «bool» []]; Tyapp «bool» []])) (Abs (Var «b» (Tyvar «B»)) (Comb
      (Comb (Const «=» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «fun»
      [Tyvar «B»; Tyapp «bool» []]]; Tyapp «fun» [Tyapp «fun» [Tyvar «A»;
      Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]]; Tyapp «bool» []]])) (Var
      «x» (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool»
      []]]))) (Comb (Comb (Const «mk_pair» (Tyapp «fun» [Tyvar «A»; Tyapp
      «fun» [Tyvar «B»; Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»;
      Tyapp «bool» []]]]])) (Var «a» (Tyvar «A»))) (Var «b» (Tyvar
      «B»))))))))) «ABS_prod» «REP_prod»
    (* 31 *)
    ; ConstSpec [(«mk_pair»,Abs (Var «x» (Tyvar «A»)) (Abs (Var «y» (Tyvar
      «B»)) (Abs (Var «a» (Tyvar «A»)) (Abs (Var «b» (Tyvar «B»)) (Comb
      (Comb (Const «/\\» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp
      «bool» []; Tyapp «bool» []]])) (Comb (Comb (Const «=» (Tyapp «fun»
      [Tyvar «A»; Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]])) (Var «a»
      (Tyvar «A»))) (Var «x» (Tyvar «A»)))) (Comb (Comb (Const «=» (Tyapp
      «fun» [Tyvar «B»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]])) (Var «b»
      (Tyvar «B»))) (Var «y» (Tyvar «B»))))))))] (Comb (Comb (Const «=»
      (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp
      «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]]]]; Tyapp
      «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «fun»
      [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]]]]; Tyapp «bool»
      []]])) (Var «mk_pair» (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»;
      Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]]]])))
      (Abs (Var «x» (Tyvar «A»)) (Abs (Var «y» (Tyvar «B»)) (Abs (Var «a»
      (Tyvar «A»)) (Abs (Var «b» (Tyvar «B»)) (Comb (Comb (Const «/\\»
      (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp
      «bool» []]])) (Comb (Comb (Const «=» (Tyapp «fun» [Tyvar «A»; Tyapp
      «fun» [Tyvar «A»; Tyapp «bool» []]])) (Var «a» (Tyvar «A»))) (Var «x»
      (Tyvar «A»)))) (Comb (Comb (Const «=» (Tyapp «fun» [Tyvar «B»; Tyapp
      «fun» [Tyvar «B»; Tyapp «bool» []]])) (Var «b» (Tyvar «B»))) (Var «y»
      (Tyvar «B»)))))))))
    (* 30 *)
    ; ConstSpec [(«_FUNCTION»,Abs (Var «r» (Tyapp «fun» [Tyvar «A»; Tyapp
      «fun» [Tyvar «B»; Tyapp «bool» []]])) (Abs (Var «x» (Tyvar «A»)) (Comb
      (Comb (Comb (Const «COND» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun»
      [Tyvar «B»; Tyapp «fun» [Tyvar «B»; Tyvar «B»]]])) (Comb (Const «?!»
      (Tyapp «fun» [Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]; Tyapp «bool»
      []])) (Comb (Var «r» (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»;
      Tyapp «bool» []]])) (Var «x» (Tyvar «A»))))) (Comb (Const «@» (Tyapp
      «fun» [Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]; Tyvar «B»])) (Comb
      (Var «r» (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool»
      []]])) (Var «x» (Tyvar «A»))))) (Comb (Const «@» (Tyapp «fun» [Tyapp
      «fun» [Tyvar «B»; Tyapp «bool» []]; Tyvar «B»])) (Abs (Var «z» (Tyvar
      «B»)) (Const «F» (Tyapp «bool» [])))))))] (Comb (Comb (Const «=»
      (Tyapp «fun» [Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar
      «B»; Tyapp «bool» []]]; Tyapp «fun» [Tyvar «A»; Tyvar «B»]]; Tyapp
      «fun» [Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»;
      Tyapp «bool» []]]; Tyapp «fun» [Tyvar «A»; Tyvar «B»]]; Tyapp «bool»
      []]])) (Var «_FUNCTION» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp
      «fun» [Tyvar «B»; Tyapp «bool» []]]; Tyapp «fun» [Tyvar «A»; Tyvar
      «B»]]))) (Abs (Var «r» (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar
      «B»; Tyapp «bool» []]])) (Abs (Var «x» (Tyvar «A»)) (Comb (Comb (Comb
      (Const «COND» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyvar «B»;
      Tyapp «fun» [Tyvar «B»; Tyvar «B»]]])) (Comb (Const «?!» (Tyapp «fun»
      [Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]; Tyapp «bool» []])) (Comb
      (Var «r» (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool»
      []]])) (Var «x» (Tyvar «A»))))) (Comb (Const «@» (Tyapp «fun» [Tyapp
      «fun» [Tyvar «B»; Tyapp «bool» []]; Tyvar «B»])) (Comb (Var «r» (Tyapp
      «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]])) (Var «x»
      (Tyvar «A»))))) (Comb (Const «@» (Tyapp «fun» [Tyapp «fun» [Tyvar «B»;
      Tyapp «bool» []]; Tyvar «B»])) (Abs (Var «z» (Tyvar «B»)) (Const «F»
      (Tyapp «bool» []))))))))
    (* 29 *)
    ; ConstSpec [(«_MATCH»,Abs (Var «e» (Tyvar «A»)) (Abs (Var «r» (Tyapp
      «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]])) (Comb
      (Comb (Comb (Const «COND» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun»
      [Tyvar «B»; Tyapp «fun» [Tyvar «B»; Tyvar «B»]]])) (Comb (Const «?!»
      (Tyapp «fun» [Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]; Tyapp «bool»
      []])) (Comb (Var «r» (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»;
      Tyapp «bool» []]])) (Var «e» (Tyvar «A»))))) (Comb (Const «@» (Tyapp
      «fun» [Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]; Tyvar «B»])) (Comb
      (Var «r» (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool»
      []]])) (Var «e» (Tyvar «A»))))) (Comb (Const «@» (Tyapp «fun» [Tyapp
      «fun» [Tyvar «B»; Tyapp «bool» []]; Tyvar «B»])) (Abs (Var «z» (Tyvar
      «B»)) (Const «F» (Tyapp «bool» [])))))))] (Comb (Comb (Const «=»
      (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyapp «fun» [Tyvar
      «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]]; Tyvar «B»]]; Tyapp
      «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyapp «fun» [Tyvar «A»;
      Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]]; Tyvar «B»]]; Tyapp «bool»
      []]])) (Var «_MATCH» (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyapp «fun»
      [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]]; Tyvar «B»]])))
      (Abs (Var «e» (Tyvar «A»)) (Abs (Var «r» (Tyapp «fun» [Tyvar «A»;
      Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]])) (Comb (Comb (Comb (Const
      «COND» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyvar «B»; Tyapp
      «fun» [Tyvar «B»; Tyvar «B»]]])) (Comb (Const «?!» (Tyapp «fun» [Tyapp
      «fun» [Tyvar «B»; Tyapp «bool» []]; Tyapp «bool» []])) (Comb (Var «r»
      (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]]))
      (Var «e» (Tyvar «A»))))) (Comb (Const «@» (Tyapp «fun» [Tyapp «fun»
      [Tyvar «B»; Tyapp «bool» []]; Tyvar «B»])) (Comb (Var «r» (Tyapp «fun»
      [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]])) (Var «e»
      (Tyvar «A»))))) (Comb (Const «@» (Tyapp «fun» [Tyapp «fun» [Tyvar «B»;
      Tyapp «bool» []]; Tyvar «B»])) (Abs (Var «z» (Tyvar «B»)) (Const «F»
      (Tyapp «bool» []))))))))
    (* 28 *)
    ; ConstSpec [(«_GUARDED_PATTERN»,Abs (Var «p» (Tyapp «bool» [])) (Abs
      (Var «g» (Tyapp «bool» [])) (Abs (Var «r» (Tyapp «bool» [])) (Comb
      (Comb (Const «/\\» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp
      «bool» []; Tyapp «bool» []]])) (Var «p» (Tyapp «bool» []))) (Comb
      (Comb (Const «/\\» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp
      «bool» []; Tyapp «bool» []]])) (Var «g» (Tyapp «bool» []))) (Var «r»
      (Tyapp «bool» [])))))))] (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp
      «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp «fun»
      [Tyapp «bool» []; Tyapp «bool» []]]]; Tyapp «fun» [Tyapp «fun» [Tyapp
      «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» [];
      Tyapp «bool» []]]]; Tyapp «bool» []]])) (Var «_GUARDED_PATTERN» (Tyapp
      «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp «fun»
      [Tyapp «bool» []; Tyapp «bool» []]]]))) (Abs (Var «p» (Tyapp «bool»
      [])) (Abs (Var «g» (Tyapp «bool» [])) (Abs (Var «r» (Tyapp «bool» []))
      (Comb (Comb (Const «/\\» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun»
      [Tyapp «bool» []; Tyapp «bool» []]])) (Var «p» (Tyapp «bool» [])))
      (Comb (Comb (Const «/\\» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun»
      [Tyapp «bool» []; Tyapp «bool» []]])) (Var «g» (Tyapp «bool» [])))
      (Var «r» (Tyapp «bool» []))))))))
    (* 27 *)
    ; ConstSpec [(«_UNGUARDED_PATTERN»,Abs (Var «p» (Tyapp «bool» [])) (Abs
      (Var «r» (Tyapp «bool» [])) (Comb (Comb (Const «/\\» (Tyapp «fun»
      [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]]))
      (Var «p» (Tyapp «bool» []))) (Var «r» (Tyapp «bool» [])))))] (Comb
      (Comb (Const «=» (Tyapp «fun» [Tyapp «fun» [Tyapp «bool» []; Tyapp
      «fun» [Tyapp «bool» []; Tyapp «bool» []]]; Tyapp «fun» [Tyapp «fun»
      [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]];
      Tyapp «bool» []]])) (Var «_UNGUARDED_PATTERN» (Tyapp «fun» [Tyapp
      «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]]))) (Abs
      (Var «p» (Tyapp «bool» [])) (Abs (Var «r» (Tyapp «bool» [])) (Comb
      (Comb (Const «/\\» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp
      «bool» []; Tyapp «bool» []]])) (Var «p» (Tyapp «bool» []))) (Var «r»
      (Tyapp «bool» []))))))
    (* 26 *)
    ; ConstSpec [(«_SEQPATTERN»,Abs (Var «r» (Tyapp «fun» [Tyvar «A»; Tyapp
      «fun» [Tyvar «B»; Tyapp «bool» []]])) (Abs (Var «s» (Tyapp «fun»
      [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]])) (Abs (Var «x»
      (Tyvar «A»)) (Comb (Comb (Comb (Const «COND» (Tyapp «fun» [Tyapp
      «bool» []; Tyapp «fun» [Tyapp «fun» [Tyvar «B»; Tyapp «bool» []];
      Tyapp «fun» [Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]; Tyapp «fun»
      [Tyvar «B»; Tyapp «bool» []]]]])) (Comb (Const «?» (Tyapp «fun» [Tyapp
      «fun» [Tyvar «B»; Tyapp «bool» []]; Tyapp «bool» []])) (Abs (Var «y»
      (Tyvar «B»)) (Comb (Comb (Var «r» (Tyapp «fun» [Tyvar «A»; Tyapp «fun»
      [Tyvar «B»; Tyapp «bool» []]])) (Var «x» (Tyvar «A»))) (Var «y» (Tyvar
      «B»)))))) (Comb (Var «r» (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar
      «B»; Tyapp «bool» []]])) (Var «x» (Tyvar «A»)))) (Comb (Var «s» (Tyapp
      «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]])) (Var «x»
      (Tyvar «A»)))))))] (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «fun»
      [Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]];
      Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp
      «bool» []]]; Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp
      «bool» []]]]]; Tyapp «fun» [Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp
      «fun» [Tyvar «B»; Tyapp «bool» []]]; Tyapp «fun» [Tyapp «fun» [Tyvar
      «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]]; Tyapp «fun» [Tyvar
      «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]]]]; Tyapp «bool» []]]))
      (Var «_SEQPATTERN» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «fun»
      [Tyvar «B»; Tyapp «bool» []]]; Tyapp «fun» [Tyapp «fun» [Tyvar «A»;
      Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]]; Tyapp «fun» [Tyvar «A»;
      Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]]]]))) (Abs (Var «r» (Tyapp
      «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]])) (Abs
      (Var «s» (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool»
      []]])) (Abs (Var «x» (Tyvar «A»)) (Comb (Comb (Comb (Const «COND»
      (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «fun» [Tyvar «B»;
      Tyapp «bool» []]; Tyapp «fun» [Tyapp «fun» [Tyvar «B»; Tyapp «bool»
      []]; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]]]])) (Comb (Const «?»
      (Tyapp «fun» [Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]; Tyapp «bool»
      []])) (Abs (Var «y» (Tyvar «B»)) (Comb (Comb (Var «r» (Tyapp «fun»
      [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]])) (Var «x»
      (Tyvar «A»))) (Var «y» (Tyvar «B»)))))) (Comb (Var «r» (Tyapp «fun»
      [Tyvar «A»; Tyapp «fun» [Tyvar «B»; Tyapp «bool» []]])) (Var «x»
      (Tyvar «A»)))) (Comb (Var «s» (Tyapp «fun» [Tyvar «A»; Tyapp «fun»
      [Tyvar «B»; Tyapp «bool» []]])) (Var «x» (Tyvar «A»))))))))
    (* 25 *)
    ; ConstSpec [(«GEQ»,Abs (Var «a» (Tyvar «A»)) (Abs (Var «b» (Tyvar «A»))
      (Comb (Comb (Const «=» (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar
      «A»; Tyapp «bool» []]])) (Var «a» (Tyvar «A»))) (Var «b» (Tyvar
      «A»)))))] (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»;
      Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]]; Tyapp «fun» [Tyapp «fun»
      [Tyvar «A»; Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]]; Tyapp «bool»
      []]])) (Var «GEQ» (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «A»;
      Tyapp «bool» []]]))) (Abs (Var «a» (Tyvar «A»)) (Abs (Var «b» (Tyvar
      «A»)) (Comb (Comb (Const «=» (Tyapp «fun» [Tyvar «A»; Tyapp «fun»
      [Tyvar «A»; Tyapp «bool» []]])) (Var «a» (Tyvar «A»))) (Var «b» (Tyvar
      «A»))))))
    (* 24 *)
    ; ConstSpec [(«GABS»,Abs (Var «P» (Tyapp «fun» [Tyvar «A»; Tyapp «bool»
      []])) (Comb (Const «@» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp
      «bool» []]; Tyvar «A»])) (Var «P» (Tyapp «fun» [Tyvar «A»; Tyapp
      «bool» []]))))] (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «fun»
      [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]; Tyvar «A»]; Tyapp «fun»
      [Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]; Tyvar «A»];
      Tyapp «bool» []]])) (Var «GABS» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»;
      Tyapp «bool» []]; Tyvar «A»]))) (Abs (Var «P» (Tyapp «fun» [Tyvar «A»;
      Tyapp «bool» []])) (Comb (Const «@» (Tyapp «fun» [Tyapp «fun» [Tyvar
      «A»; Tyapp «bool» []]; Tyvar «A»])) (Var «P» (Tyapp «fun» [Tyvar «A»;
      Tyapp «bool» []])))))
    (* 23 *)
    ; ConstSpec [(«LET_END»,Abs (Var «t» (Tyvar «A»)) (Var «t» (Tyvar
      «A»)))] (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»;
      Tyvar «A»]; Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyvar «A»]; Tyapp
      «bool» []]])) (Var «LET_END» (Tyapp «fun» [Tyvar «A»; Tyvar «A»])))
      (Abs (Var «t» (Tyvar «A»)) (Var «t» (Tyvar «A»))))
    (* 22 *)
    ; ConstSpec [(«LET»,Abs (Var «f» (Tyapp «fun» [Tyvar «A»; Tyvar «B»]))
      (Abs (Var «x» (Tyvar «A»)) (Comb (Var «f» (Tyapp «fun» [Tyvar «A»;
      Tyvar «B»])) (Var «x» (Tyvar «A»)))))] (Comb (Comb (Const «=» (Tyapp
      «fun» [Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyvar «B»]; Tyapp «fun»
      [Tyvar «A»; Tyvar «B»]]; Tyapp «fun» [Tyapp «fun» [Tyapp «fun» [Tyvar
      «A»; Tyvar «B»]; Tyapp «fun» [Tyvar «A»; Tyvar «B»]]; Tyapp «bool»
      []]])) (Var «LET» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyvar «B»];
      Tyapp «fun» [Tyvar «A»; Tyvar «B»]]))) (Abs (Var «f» (Tyapp «fun»
      [Tyvar «A»; Tyvar «B»])) (Abs (Var «x» (Tyvar «A»)) (Comb (Var «f»
      (Tyapp «fun» [Tyvar «A»; Tyvar «B»])) (Var «x» (Tyvar «A»))))))
    (* 21 *)
    ; ConstSpec [(«one»,Comb (Const «@» (Tyapp «fun» [Tyapp «fun» [Tyapp «1»
      []; Tyapp «bool» []]; Tyapp «1» []])) (Abs (Var «x» (Tyapp «1» []))
      (Const «T» (Tyapp «bool» []))))] (Comb (Comb (Const «=» (Tyapp «fun»
      [Tyapp «1» []; Tyapp «fun» [Tyapp «1» []; Tyapp «bool» []]])) (Var
      «one» (Tyapp «1» []))) (Comb (Const «@» (Tyapp «fun» [Tyapp «fun»
      [Tyapp «1» []; Tyapp «bool» []]; Tyapp «1» []])) (Abs (Var «x» (Tyapp
      «1» [])) (Const «T» (Tyapp «bool» [])))))
    (* 20 *)
    ; TypeDefn «1» (Abs (Var «b» (Tyapp «bool» [])) (Var «b» (Tyapp «bool»
      []))) «one_ABS» «one_REP»
    (* 19 *)
    ; ConstSpec [(«I»,Abs (Var «x» (Tyvar «A»)) (Var «x» (Tyvar «A»)))]
      (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyvar
      «A»]; Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyvar «A»]; Tyapp «bool»
      []]])) (Var «I» (Tyapp «fun» [Tyvar «A»; Tyvar «A»]))) (Abs (Var «x»
      (Tyvar «A»)) (Var «x» (Tyvar «A»))))
    (* 18 *)
    ; ConstSpec [(«o»,Abs (Var «f» (Tyapp «fun» [Tyvar «B»; Tyvar «C»]))
      (Abs (Var «g» (Tyapp «fun» [Tyvar «A»; Tyvar «B»])) (Abs (Var «x»
      (Tyvar «A»)) (Comb (Var «f» (Tyapp «fun» [Tyvar «B»; Tyvar «C»]))
      (Comb (Var «g» (Tyapp «fun» [Tyvar «A»; Tyvar «B»])) (Var «x» (Tyvar
      «A»)))))))] (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «fun» [Tyapp
      «fun» [Tyvar «B»; Tyvar «C»]; Tyapp «fun» [Tyapp «fun» [Tyvar «A»;
      Tyvar «B»]; Tyapp «fun» [Tyvar «A»; Tyvar «C»]]]; Tyapp «fun» [Tyapp
      «fun» [Tyapp «fun» [Tyvar «B»; Tyvar «C»]; Tyapp «fun» [Tyapp «fun»
      [Tyvar «A»; Tyvar «B»]; Tyapp «fun» [Tyvar «A»; Tyvar «C»]]]; Tyapp
      «bool» []]])) (Var «o» (Tyapp «fun» [Tyapp «fun» [Tyvar «B»; Tyvar
      «C»]; Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyvar «B»]; Tyapp «fun»
      [Tyvar «A»; Tyvar «C»]]]))) (Abs (Var «f» (Tyapp «fun» [Tyvar «B»;
      Tyvar «C»])) (Abs (Var «g» (Tyapp «fun» [Tyvar «A»; Tyvar «B»])) (Abs
      (Var «x» (Tyvar «A»)) (Comb (Var «f» (Tyapp «fun» [Tyvar «B»; Tyvar
      «C»])) (Comb (Var «g» (Tyapp «fun» [Tyvar «A»; Tyvar «B»])) (Var «x»
      (Tyvar «A»))))))))
    (* 17 *)
    ; ConstSpec [(«COND»,Abs (Var «t» (Tyapp «bool» [])) (Abs (Var «t1»
      (Tyvar «A»)) (Abs (Var «t2» (Tyvar «A»)) (Comb (Const «@» (Tyapp «fun»
      [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]; Tyvar «A»])) (Abs (Var «x»
      (Tyvar «A»)) (Comb (Comb (Const «/\\» (Tyapp «fun» [Tyapp «bool» [];
      Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]])) (Comb (Comb (Const
      «==>» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» [];
      Tyapp «bool» []]])) (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «bool»
      []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]])) (Var «t» (Tyapp
      «bool» []))) (Const «T» (Tyapp «bool» [])))) (Comb (Comb (Const «=»
      (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]]))
      (Var «x» (Tyvar «A»))) (Var «t1» (Tyvar «A»))))) (Comb (Comb (Const
      «==>» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» [];
      Tyapp «bool» []]])) (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «bool»
      []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]])) (Var «t» (Tyapp
      «bool» []))) (Const «F» (Tyapp «bool» [])))) (Comb (Comb (Const «=»
      (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]]))
      (Var «x» (Tyvar «A»))) (Var «t2» (Tyvar «A»))))))))))] (Comb (Comb
      (Const «=» (Tyapp «fun» [Tyapp «fun» [Tyapp «bool» []; Tyapp «fun»
      [Tyvar «A»; Tyapp «fun» [Tyvar «A»; Tyvar «A»]]]; Tyapp «fun» [Tyapp
      «fun» [Tyapp «bool» []; Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar
      «A»; Tyvar «A»]]]; Tyapp «bool» []]])) (Var «COND» (Tyapp «fun» [Tyapp
      «bool» []; Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «A»; Tyvar
      «A»]]]))) (Abs (Var «t» (Tyapp «bool» [])) (Abs (Var «t1» (Tyvar «A»))
      (Abs (Var «t2» (Tyvar «A»)) (Comb (Const «@» (Tyapp «fun» [Tyapp «fun»
      [Tyvar «A»; Tyapp «bool» []]; Tyvar «A»])) (Abs (Var «x» (Tyvar «A»))
      (Comb (Comb (Const «/\\» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun»
      [Tyapp «bool» []; Tyapp «bool» []]])) (Comb (Comb (Const «==>» (Tyapp
      «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool»
      []]])) (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «bool» []; Tyapp
      «fun» [Tyapp «bool» []; Tyapp «bool» []]])) (Var «t» (Tyapp «bool»
      []))) (Const «T» (Tyapp «bool» [])))) (Comb (Comb (Const «=» (Tyapp
      «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]])) (Var «x»
      (Tyvar «A»))) (Var «t1» (Tyvar «A»))))) (Comb (Comb (Const «==>»
      (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp
      «bool» []]])) (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «bool» [];
      Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]])) (Var «t» (Tyapp
      «bool» []))) (Const «F» (Tyapp «bool» [])))) (Comb (Comb (Const «=»
      (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]]))
      (Var «x» (Tyvar «A»))) (Var «t2» (Tyvar «A»)))))))))))
    (* 16 *)
    ; NewAxiom (Comb (Const «!» (Tyapp «fun» [Tyapp «fun» [Tyapp «fun»
      [Tyvar «A»; Tyapp «bool» []]; Tyapp «bool» []]; Tyapp «bool» []]))
      (Abs (Var «P» (Tyapp «fun» [Tyvar «A»; Tyapp «bool» []])) (Comb (Const
      «!» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]; Tyapp
      «bool» []])) (Abs (Var «x» (Tyvar «A»)) (Comb (Comb (Const «==>»
      (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp
      «bool» []]])) (Comb (Var «P» (Tyapp «fun» [Tyvar «A»; Tyapp «bool»
      []])) (Var «x» (Tyvar «A»)))) (Comb (Var «P» (Tyapp «fun» [Tyvar «A»;
      Tyapp «bool» []])) (Comb (Const «@» (Tyapp «fun» [Tyapp «fun» [Tyvar
      «A»; Tyapp «bool» []]; Tyvar «A»])) (Var «P» (Tyapp «fun» [Tyvar «A»;
      Tyapp «bool» []])))))))))
    (* 15 *)
    ; NewConst «@» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []];
      Tyvar «A»])
    (* 14 *)
    ; NewAxiom (Comb (Const «!» (Tyapp «fun» [Tyapp «fun» [Tyapp «fun»
      [Tyvar «A»; Tyvar «B»]; Tyapp «bool» []]; Tyapp «bool» []])) (Abs (Var
      «t» (Tyapp «fun» [Tyvar «A»; Tyvar «B»])) (Comb (Comb (Const «=»
      (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyvar «B»]; Tyapp «fun» [Tyapp
      «fun» [Tyvar «A»; Tyvar «B»]; Tyapp «bool» []]])) (Abs (Var «x» (Tyvar
      «A»)) (Comb (Var «t» (Tyapp «fun» [Tyvar «A»; Tyvar «B»])) (Var «x»
      (Tyvar «A»))))) (Var «t» (Tyapp «fun» [Tyvar «A»; Tyvar «B»])))))
    (* 13 *)
    ; ConstSpec [(«_FALSITY_»,Const «F» (Tyapp «bool» []))] (Comb (Comb
      (Const «=» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool»
      []; Tyapp «bool» []]])) (Var «_FALSITY_» (Tyapp «bool» []))) (Const
      «F» (Tyapp «bool» [])))
    (* 12 *)
    ; ConstSpec [(«?!»,Abs (Var «P» (Tyapp «fun» [Tyvar «A»; Tyapp «bool»
      []])) (Comb (Comb (Const «/\\» (Tyapp «fun» [Tyapp «bool» []; Tyapp
      «fun» [Tyapp «bool» []; Tyapp «bool» []]])) (Comb (Const «?» (Tyapp
      «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]; Tyapp «bool» []]))
      (Var «P» (Tyapp «fun» [Tyvar «A»; Tyapp «bool» []])))) (Comb (Const
      «!» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]; Tyapp
      «bool» []])) (Abs (Var «x» (Tyvar «A»)) (Comb (Const «!» (Tyapp «fun»
      [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]; Tyapp «bool» []])) (Abs
      (Var «y» (Tyvar «A»)) (Comb (Comb (Const «==>» (Tyapp «fun» [Tyapp
      «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]])) (Comb
      (Comb (Const «/\\» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp
      «bool» []; Tyapp «bool» []]])) (Comb (Var «P» (Tyapp «fun» [Tyvar «A»;
      Tyapp «bool» []])) (Var «x» (Tyvar «A»)))) (Comb (Var «P» (Tyapp «fun»
      [Tyvar «A»; Tyapp «bool» []])) (Var «y» (Tyvar «A»))))) (Comb (Comb
      (Const «=» (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «A»; Tyapp
      «bool» []]])) (Var «x» (Tyvar «A»))) (Var «y» (Tyvar «A»))))))))))]
      (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «fun» [Tyapp «fun» [Tyvar
      «A»; Tyapp «bool» []]; Tyapp «bool» []]; Tyapp «fun» [Tyapp «fun»
      [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]; Tyapp «bool» []]; Tyapp
      «bool» []]])) (Var «?!» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp
      «bool» []]; Tyapp «bool» []]))) (Abs (Var «P» (Tyapp «fun» [Tyvar «A»;
      Tyapp «bool» []])) (Comb (Comb (Const «/\\» (Tyapp «fun» [Tyapp «bool»
      []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]])) (Comb (Const «?»
      (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]; Tyapp «bool»
      []])) (Var «P» (Tyapp «fun» [Tyvar «A»; Tyapp «bool» []])))) (Comb
      (Const «!» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []];
      Tyapp «bool» []])) (Abs (Var «x» (Tyvar «A»)) (Comb (Const «!» (Tyapp
      «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]; Tyapp «bool» []]))
      (Abs (Var «y» (Tyvar «A»)) (Comb (Comb (Const «==>» (Tyapp «fun»
      [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]]))
      (Comb (Comb (Const «/\\» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun»
      [Tyapp «bool» []; Tyapp «bool» []]])) (Comb (Var «P» (Tyapp «fun»
      [Tyvar «A»; Tyapp «bool» []])) (Var «x» (Tyvar «A»)))) (Comb (Var «P»
      (Tyapp «fun» [Tyvar «A»; Tyapp «bool» []])) (Var «y» (Tyvar «A»)))))
      (Comb (Comb (Const «=» (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar
      «A»; Tyapp «bool» []]])) (Var «x» (Tyvar «A»))) (Var «y» (Tyvar
      «A»)))))))))))
    (* 11 *)
    ; ConstSpec [(«~»,Abs (Var «p» (Tyapp «bool» [])) (Comb (Comb (Const
      «==>» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» [];
      Tyapp «bool» []]])) (Var «p» (Tyapp «bool» []))) (Const «F» (Tyapp
      «bool» []))))] (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «fun» [Tyapp
      «bool» []; Tyapp «bool» []]; Tyapp «fun» [Tyapp «fun» [Tyapp «bool»
      []; Tyapp «bool» []]; Tyapp «bool» []]])) (Var «~» (Tyapp «fun» [Tyapp
      «bool» []; Tyapp «bool» []]))) (Abs (Var «p» (Tyapp «bool» [])) (Comb
      (Comb (Const «==>» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp
      «bool» []; Tyapp «bool» []]])) (Var «p» (Tyapp «bool» []))) (Const «F»
      (Tyapp «bool» [])))))
    (* 10 *)
    ; ConstSpec [(«F»,Comb (Const «!» (Tyapp «fun» [Tyapp «fun» [Tyapp
      «bool» []; Tyapp «bool» []]; Tyapp «bool» []])) (Abs (Var «p» (Tyapp
      «bool» [])) (Var «p» (Tyapp «bool» []))))] (Comb (Comb (Const «=»
      (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp
      «bool» []]])) (Var «F» (Tyapp «bool» []))) (Comb (Const «!» (Tyapp
      «fun» [Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]; Tyapp «bool»
      []])) (Abs (Var «p» (Tyapp «bool» [])) (Var «p» (Tyapp «bool» [])))))
    (*  9 *)
    ; ConstSpec [(«\\/»,Abs (Var «p» (Tyapp «bool» [])) (Abs (Var «q» (Tyapp
      «bool» [])) (Comb (Const «!» (Tyapp «fun» [Tyapp «fun» [Tyapp «bool»
      []; Tyapp «bool» []]; Tyapp «bool» []])) (Abs (Var «r» (Tyapp «bool»
      [])) (Comb (Comb (Const «==>» (Tyapp «fun» [Tyapp «bool» []; Tyapp
      «fun» [Tyapp «bool» []; Tyapp «bool» []]])) (Comb (Comb (Const «==>»
      (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp
      «bool» []]])) (Var «p» (Tyapp «bool» []))) (Var «r» (Tyapp «bool»
      [])))) (Comb (Comb (Const «==>» (Tyapp «fun» [Tyapp «bool» []; Tyapp
      «fun» [Tyapp «bool» []; Tyapp «bool» []]])) (Comb (Comb (Const «==>»
      (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp
      «bool» []]])) (Var «q» (Tyapp «bool» []))) (Var «r» (Tyapp «bool»
      [])))) (Var «r» (Tyapp «bool» []))))))))] (Comb (Comb (Const «=»
      (Tyapp «fun» [Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool»
      []; Tyapp «bool» []]]; Tyapp «fun» [Tyapp «fun» [Tyapp «bool» [];
      Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]]; Tyapp «bool» []]]))
      (Var «\\/» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool»
      []; Tyapp «bool» []]]))) (Abs (Var «p» (Tyapp «bool» [])) (Abs (Var
      «q» (Tyapp «bool» [])) (Comb (Const «!» (Tyapp «fun» [Tyapp «fun»
      [Tyapp «bool» []; Tyapp «bool» []]; Tyapp «bool» []])) (Abs (Var «r»
      (Tyapp «bool» [])) (Comb (Comb (Const «==>» (Tyapp «fun» [Tyapp «bool»
      []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]])) (Comb (Comb
      (Const «==>» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool»
      []; Tyapp «bool» []]])) (Var «p» (Tyapp «bool» []))) (Var «r» (Tyapp
      «bool» [])))) (Comb (Comb (Const «==>» (Tyapp «fun» [Tyapp «bool» [];
      Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]])) (Comb (Comb (Const
      «==>» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» [];
      Tyapp «bool» []]])) (Var «q» (Tyapp «bool» []))) (Var «r» (Tyapp
      «bool» [])))) (Var «r» (Tyapp «bool» [])))))))))
    (*  8 *)
    ; ConstSpec [(«?»,Abs (Var «P» (Tyapp «fun» [Tyvar «A»; Tyapp «bool»
      []])) (Comb (Const «!» (Tyapp «fun» [Tyapp «fun» [Tyapp «bool» [];
      Tyapp «bool» []]; Tyapp «bool» []])) (Abs (Var «q» (Tyapp «bool» []))
      (Comb (Comb (Const «==>» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun»
      [Tyapp «bool» []; Tyapp «bool» []]])) (Comb (Const «!» (Tyapp «fun»
      [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]; Tyapp «bool» []])) (Abs
      (Var «x» (Tyvar «A»)) (Comb (Comb (Const «==>» (Tyapp «fun» [Tyapp
      «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]])) (Comb
      (Var «P» (Tyapp «fun» [Tyvar «A»; Tyapp «bool» []])) (Var «x» (Tyvar
      «A»)))) (Var «q» (Tyapp «bool» [])))))) (Var «q» (Tyapp «bool»
      []))))))] (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «fun» [Tyapp
      «fun» [Tyvar «A»; Tyapp «bool» []]; Tyapp «bool» []]; Tyapp «fun»
      [Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]; Tyapp «bool»
      []]; Tyapp «bool» []]])) (Var «?» (Tyapp «fun» [Tyapp «fun» [Tyvar
      «A»; Tyapp «bool» []]; Tyapp «bool» []]))) (Abs (Var «P» (Tyapp «fun»
      [Tyvar «A»; Tyapp «bool» []])) (Comb (Const «!» (Tyapp «fun» [Tyapp
      «fun» [Tyapp «bool» []; Tyapp «bool» []]; Tyapp «bool» []])) (Abs (Var
      «q» (Tyapp «bool» [])) (Comb (Comb (Const «==>» (Tyapp «fun» [Tyapp
      «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]])) (Comb
      (Const «!» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []];
      Tyapp «bool» []])) (Abs (Var «x» (Tyvar «A»)) (Comb (Comb (Const «==>»
      (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp
      «bool» []]])) (Comb (Var «P» (Tyapp «fun» [Tyvar «A»; Tyapp «bool»
      []])) (Var «x» (Tyvar «A»)))) (Var «q» (Tyapp «bool» [])))))) (Var «q»
      (Tyapp «bool» [])))))))
    (*  7 *)
    ; ConstSpec [(«!»,Abs (Var «P» (Tyapp «fun» [Tyvar «A»; Tyapp «bool»
      []])) (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»;
      Tyapp «bool» []]; Tyapp «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «bool»
      []]; Tyapp «bool» []]])) (Var «P» (Tyapp «fun» [Tyvar «A»; Tyapp
      «bool» []]))) (Abs (Var «x» (Tyvar «A»)) (Const «T» (Tyapp «bool»
      [])))))] (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «fun» [Tyapp «fun»
      [Tyvar «A»; Tyapp «bool» []]; Tyapp «bool» []]; Tyapp «fun» [Tyapp
      «fun» [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]; Tyapp «bool» []];
      Tyapp «bool» []]])) (Var «!» (Tyapp «fun» [Tyapp «fun» [Tyvar «A»;
      Tyapp «bool» []]; Tyapp «bool» []]))) (Abs (Var «P» (Tyapp «fun»
      [Tyvar «A»; Tyapp «bool» []])) (Comb (Comb (Const «=» (Tyapp «fun»
      [Tyapp «fun» [Tyvar «A»; Tyapp «bool» []]; Tyapp «fun» [Tyapp «fun»
      [Tyvar «A»; Tyapp «bool» []]; Tyapp «bool» []]])) (Var «P» (Tyapp
      «fun» [Tyvar «A»; Tyapp «bool» []]))) (Abs (Var «x» (Tyvar «A»))
      (Const «T» (Tyapp «bool» []))))))
    (*  6 *)
    ; ConstSpec [(«==>»,Abs (Var «p» (Tyapp «bool» [])) (Abs (Var «q» (Tyapp
      «bool» [])) (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «bool» [];
      Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]])) (Comb (Comb (Const
      «/\\» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» [];
      Tyapp «bool» []]])) (Var «p» (Tyapp «bool» []))) (Var «q» (Tyapp
      «bool» [])))) (Var «p» (Tyapp «bool» [])))))] (Comb (Comb (Const «=»
      (Tyapp «fun» [Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool»
      []; Tyapp «bool» []]]; Tyapp «fun» [Tyapp «fun» [Tyapp «bool» [];
      Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]]; Tyapp «bool» []]]))
      (Var «==>» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool»
      []; Tyapp «bool» []]]))) (Abs (Var «p» (Tyapp «bool» [])) (Abs (Var
      «q» (Tyapp «bool» [])) (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp
      «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]])) (Comb
      (Comb (Const «/\\» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp
      «bool» []; Tyapp «bool» []]])) (Var «p» (Tyapp «bool» []))) (Var «q»
      (Tyapp «bool» [])))) (Var «p» (Tyapp «bool» []))))))
    (*  5 *)
    ; ConstSpec [(«/\\»,Abs (Var «p» (Tyapp «bool» [])) (Abs (Var «q» (Tyapp
      «bool» [])) (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «fun» [Tyapp
      «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool»
      []]]; Tyapp «bool» []]; Tyapp «fun» [Tyapp «fun» [Tyapp «fun» [Tyapp
      «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]]; Tyapp
      «bool» []]; Tyapp «bool» []]])) (Abs (Var «f» (Tyapp «fun» [Tyapp
      «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]])) (Comb
      (Comb (Var «f» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp
      «bool» []; Tyapp «bool» []]])) (Var «p» (Tyapp «bool» []))) (Var «q»
      (Tyapp «bool» []))))) (Abs (Var «f» (Tyapp «fun» [Tyapp «bool» [];
      Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]])) (Comb (Comb (Var «f»
      (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp
      «bool» []]])) (Const «T» (Tyapp «bool» []))) (Const «T» (Tyapp «bool»
      [])))))))] (Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «fun» [Tyapp
      «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]]; Tyapp
      «fun» [Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» [];
      Tyapp «bool» []]]; Tyapp «bool» []]])) (Var «/\\» (Tyapp «fun» [Tyapp
      «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]]))) (Abs
      (Var «p» (Tyapp «bool» [])) (Abs (Var «q» (Tyapp «bool» [])) (Comb
      (Comb (Const «=» (Tyapp «fun» [Tyapp «fun» [Tyapp «fun» [Tyapp «bool»
      []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]]; Tyapp «bool» []];
      Tyapp «fun» [Tyapp «fun» [Tyapp «fun» [Tyapp «bool» []; Tyapp «fun»
      [Tyapp «bool» []; Tyapp «bool» []]]; Tyapp «bool» []]; Tyapp «bool»
      []]])) (Abs (Var «f» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp
      «bool» []; Tyapp «bool» []]])) (Comb (Comb (Var «f» (Tyapp «fun»
      [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]]))
      (Var «p» (Tyapp «bool» []))) (Var «q» (Tyapp «bool» []))))) (Abs (Var
      «f» (Tyapp «fun» [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp
      «bool» []]])) (Comb (Comb (Var «f» (Tyapp «fun» [Tyapp «bool» [];
      Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]])) (Const «T» (Tyapp
      «bool» []))) (Const «T» (Tyapp «bool» []))))))))
    (*  4 *)
    ; ConstSpec [(«T»,Comb (Comb (Const «=» (Tyapp «fun» [Tyapp «fun» [Tyapp
      «bool» []; Tyapp «bool» []]; Tyapp «fun» [Tyapp «fun» [Tyapp «bool»
      []; Tyapp «bool» []]; Tyapp «bool» []]])) (Abs (Var «p» (Tyapp «bool»
      [])) (Var «p» (Tyapp «bool» [])))) (Abs (Var «p» (Tyapp «bool» []))
      (Var «p» (Tyapp «bool» []))))] (Comb (Comb (Const «=» (Tyapp «fun»
      [Tyapp «bool» []; Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]]))
      (Var «T» (Tyapp «bool» []))) (Comb (Comb (Const «=» (Tyapp «fun»
      [Tyapp «fun» [Tyapp «bool» []; Tyapp «bool» []]; Tyapp «fun» [Tyapp
      «fun» [Tyapp «bool» []; Tyapp «bool» []]; Tyapp «bool» []]])) (Abs
      (Var «p» (Tyapp «bool» [])) (Var «p» (Tyapp «bool» [])))) (Abs (Var
      «p» (Tyapp «bool» [])) (Var «p» (Tyapp «bool» [])))))
    (*  3 *)
    ; NewConst «=» (Tyapp «fun» [Tyvar «A»; Tyapp «fun» [Tyvar «A»; Tyapp
      «bool» []]])
    (*  2 *)
    ; NewType «bool» 0
    (*  1 *)
    ; NewType «fun» 2
    ]
End

(* The session's context is recognised, whatever it goes on to declare after
   position 42 short of a further axiom. *)

Theorem measured_prefix_hol_light_ctxt:
  ∀l. axiom_free l ⇒ hol_light_ctxt (l ++ measured_prefix)
Proof
  rw[hol_light_ctxt_def] >> irule allowed_axioms_APPEND >> simp[] >>
  EVAL_TAC
QED

(* ------------------------------------------------------------------------
   Recognition of small contexts
   ------------------------------------------------------------------------ *)

Theorem light_ctxt_examples:
  let true_def = ConstDef «T» TrueDef ;
      and_def = ConstDef «/\\» AndDef ;
      implies_def = ConstDef «==>» ImpliesDef ;
      forall_def = ConstDef «!» ForallDef ;
      select = NewConst «@» (Fun (Fun A Bool) A) ;
      ind = NewType «ind» 0 ;
      one_one = ConstDef «ONE_ONE» (OneOneDef «g») ;
      onto = ConstDef «ONTO» (OntoDef «g») ;
      logic = [forall_def; implies_def; and_def; true_def] ++ init_ctxt ;
      infinity_defs =
        [onto; one_one; ind; ConstDef «~» NotDef; ConstDef «F» FalseDef;
         ConstDef «?» ExistsDef] ;
      base = infinity_defs ++ [select] ++ logic ;
      eta = NewAxiom eta_ax ;
      choice = NewAxiom select_ax ;
      infinity = NewAxiom infinity_ax ;
      eta' = NewAxiom (Forall «g» (Fun A B)
        (Abs (Var «a» A) (Comb (Var «g» (Fun A B)) (Var «a» A)) ===
         Var «g» (Fun A B))) ;
      uses_select =
        ConstDef «c» (Comb (Select Bool) (Abs (Var «b» Bool) True)) ;
      uses_ind = ConstDef «i» (Abs (Var «n» Ind) (Var «n» Ind))
  in
    (* any subset of the axioms *)
    EVERY fhol_light_ctxt
      [base; eta::base; choice::base; eta::choice::base] ∧
    EVERY hol_light_ctxt
      [base; eta::base; choice::base; eta::choice::base;
       infinity::base; infinity::eta::base; infinity::choice::base;
       infinity::eta::choice::base] ∧
    (* each axiom alone, over its own requirements *)
    fhol_light_ctxt (eta::forall_def::true_def::init_ctxt) ∧
    fhol_light_ctxt (choice::select::logic) ∧
    hol_light_ctxt (infinity::infinity_defs ++ logic) ∧
    (* other orders, repetition, interleaving and renaming *)
    hol_light_ctxt (choice::eta::infinity::eta::base) ∧
    hol_light_ctxt
      ([infinity; uses_ind] ++ infinity_defs ++
       [choice; uses_select; select] ++ logic) ∧
    fhol_light_ctxt (eta'::base) ∧
    (* rejected *)
    ¬fhol_light_ctxt (infinity::base) ∧
    ¬hol_light_ctxt (NewAxiom (Forall «t» (Fun A A)
      (Abs x (Comb (Var «t» (Fun A A)) x) === Var «t» (Fun A A)))::base) ∧
    ¬hol_light_ctxt (NewAxiom False::eta::base)
Proof
  EVAL_TAC
QED

Theorem ConstDef_extends_init[local]:
  ∀n t ctxt.
    ctxt extends init_ctxt ∧ check_term (sigof ctxt) t ∧
    n ∉ FDOM (tmsof ctxt) ∧ CLOSED t ∧
    set (tvars t) ⊆ set (tyvars (typeof t)) ⇒
    ConstDef n t::ctxt extends init_ctxt
Proof
  rpt strip_tac >> irule extends_CONS_I >> simp_tac std_ss [] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule ConstDef_updates >>
  metis_tac[check_term_ok,extends_theory_ok,init_theory_ok]
QED

(* Legality alone is not enough. Here T is legally defined as falsehood, which
   also changes the meaning of ! and of ETA_AX. *)
Theorem false_true_rejected:
  let false_true = ConstDef «T» (Abs (Var «p» Bool) (Var «p» Bool) ===
                                 Abs (Var «p» Bool) TrueDef) ;
      ctxt = NewAxiom eta_ax::ConstDef «!» ForallDef::false_true::init_ctxt
  in
    ctxt extends init_ctxt ∧ ¬fhol_light_ctxt ctxt ∧ ¬hol_light_ctxt ctxt
Proof
  simp_tac std_ss [LET_THM] >> reverse conj_tac >- EVAL_TAC >>
  `ConstDef «T» (Abs (Var «p» Bool) (Var «p» Bool) ===
                 Abs (Var «p» Bool) TrueDef)::init_ctxt extends init_ctxt` by (
    irule ConstDef_extends_init >> rpt conj_tac
    >~ [`CLOSED _`] >- rw[CLOSED_def,TrueDef_def,vfree_in_equation]
    >~ [`check_term _ _`] >- EVAL_TAC
    >~ [`tvars _`] >- (EVAL_TAC >> simp[])
    >~ [`FDOM _`] >- EVAL_TAC >>
    simp[extends_def]) >>
  irule extends_CONS_I >> conj_tac
  >- (
    irule ConstDef_extends_init >> rpt conj_tac
    >~ [`CLOSED _`] >- rw[CLOSED_def,ForallDef_def,vfree_in_equation]
    >~ [`check_term _ _`] >- EVAL_TAC
    >~ [`tvars _`] >- (EVAL_TAC >> simp[])
    >~ [`FDOM _`] >- EVAL_TAC >>
    first_assum ACCEPT_TAC) >>
  irule (cj 1 updates_rules) >> conj_tac
  >~ [`term_ok _ _`] >- (irule check_term_ok >> EVAL_TAC) >>
  `typeof eta_ax = Bool` by EVAL_TAC >>
  metis_tac[welltyped_eta_ax,WELLTYPED]
QED
