(*
  Pruning preserves the recognition of a context's foundations.
  Regression tests on the recorded HOL Light session.
*)
Theory holLightPrune
Ancestors
  holSyntax holSyntaxExtra holBoolSyntax holReferenceModel
  holLightConsistency holPrune holPruneContext
Libs
  preamble

Theorem measured_pruning:
  good_axioms measured_prefix ∧
  LENGTH (prune_context measured_prefix (Sequent [] True)) = 17
Proof
  EVAL_TAC
QED

Theorem measured_subtypes:
  let one = Const «one» (Tyapp «1» []) ;
      pair = Const «,» (Fun Bool (Fun Bool (Tyapp «prod» [Bool;Bool]))) ;
      base = prune_context measured_prefix (Sequent [] True) ;
      with_one = prune_context measured_prefix (Sequent [one === one] True) ;
      with_pair = prune_context measured_prefix (Sequent [] (pair === pair))
  in axexts base = axexts measured_prefix ∧
     with_one = TAKE 4 base ++ TAKE 2 (DROP 21 measured_prefix) ++ DROP 4 base ∧
     with_pair = TAKE 4 base ++ TAKE 3 (DROP 9 measured_prefix) ++ DROP 4 base
Proof
  EVAL_TAC
QED

(* ------------------------------------------------------------------------
   Slices keep what retained updates depend on
   ------------------------------------------------------------------------ *)

Theorem RACONV_deps[local]:
  ∀env tp.
    RACONV env tp ⇒
    EVERY (λ(v,w). welltyped v ∧ welltyped w ∧ typeof v = typeof w) env ∧
    welltyped (FST tp) ∧ welltyped (SND tp) ⇒
    term_deps (FST tp) = term_deps (SND tp)
Proof
  ho_match_mp_tac RACONV_ind >> rw[term_deps_def] >> fs[term_deps_def] >>
  drule ALPHAVARS_TYPE >> simp[]
QED

Theorem ACONV_deps[local]:
  ACONV t t' ∧ welltyped t ∧ welltyped t' ⇒ term_deps t = term_deps t'
Proof
  rw[ACONV_def] >> imp_res_tac RACONV_deps >> fs[]
QED

Theorem std_update_deps[local]:
  std_update r u ∧ required_ok sig r ∧
  (∀n t p. u = ConstSpec [(n,t)] p ⇒ welltyped t) ⇒
  introduces u = introduces r ∧ update_deps u = update_deps r
Proof
  Cases_on `r` >> rw[std_update_ConstSpec] >>
  gvs[std_update_def,required_ok_def] >>
  imp_res_tac term_ok_welltyped >>
  imp_res_tac ACONV_TYPE >> imp_res_tac ACONV_deps >>
  simp[introduces_def,update_deps_def,equation_def,term_deps_def]
QED

Definition symbols_def[local]:
  symbols ctxt = IMAGE INL (FDOM (tysof ctxt)) ∪ IMAGE INR (FDOM (tmsof ctxt))
End

Theorem type_ok_deps[local]:
  ∀ty ctxt. type_ok (tysof ctxt) ty ⇒ set (type_deps ty) ⊆ symbols ctxt
Proof
  ho_match_mp_tac type_induction >>
  rw[type_ok_def,type_deps_def,EVERY_MEM,SUBSET_DEF,MEM_FLAT,MEM_MAP]
  >- (
    imp_res_tac ALOOKUP_MEM >> simp[symbols_def,MEM_MAP,EXISTS_PROD] >>
    metis_tac[]) >>
  metis_tac[]
QED

Theorem term_ok_deps[local]:
  ∀t ctxt. term_ok (sigof ctxt) t ⇒ set (term_deps t) ⊆ symbols ctxt
Proof
  Induct >> rw[term_ok_def,term_deps_def] >>
  imp_res_tac type_ok_deps >> fs[term_deps_def] >>
  imp_res_tac ALOOKUP_MEM >> simp[symbols_def,MEM_MAP,EXISTS_PROD] >>
  metis_tac[]
QED

Theorem updates_deps[local]:
  ∀u ctxt. u updates ctxt ⇒ set (update_deps u) ⊆ symbols ctxt
Proof
  ho_match_mp_tac updates_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  imp_res_tac term_ok_deps >> imp_res_tac type_ok_deps >>
  asm_rewrite_tac [update_deps_def]
  >- (
    drule_then assume_tac proves_term_ok >>
    drule_then (assume_tac o MATCH_MP theory_ok_sig) proves_theory_ok >>
    `∀n t. MEM (n,t) eqs ⇒ term_ok (sigof ctxt) t` by (
      qpat_x_assum `is_std_sig _` mp_tac >>
      qpat_x_assum `_ ∧ EVERY _ _` mp_tac >>
      rpt (pop_assum kall_tac) >>
      simp[EVERY_MEM,MEM_MAP,EXISTS_PROD,PULL_EXISTS] >> rw[] >>
      res_tac >> gvs[term_ok_equation]) >>
    fs[] >> imp_res_tac term_ok_deps >>
    simp[SUBSET_DEF,MEM_FLAT,MEM_MAP,PULL_EXISTS,FORALL_PROD] >>
    metis_tac[SUBSET_DEF,term_ok_deps])
  >- simp[] >>
  drule proves_term_ok >> rw[term_ok_def] >> metis_tac[term_ok_deps]
QED

(* No update depends on a symbol introduced later. *)
Definition ordered_deps_def[local]:
  (ordered_deps [] ⇔ T) ∧
  (ordered_deps (u::us) ⇔
     (∀v. MEM v us ⇒ DISJOINT (set (introduces u)) (set (update_deps v))) ∧
     ordered_deps us)
End

Theorem updates_symbols[local]:
  ∀u ctxt. u updates ctxt ⇒
    symbols ctxt ⊆ symbols (u::ctxt) ∧
    DISJOINT (set (introduces u)) (symbols ctxt)
Proof
  rpt gen_tac >> strip_tac >> drule updates_DISJOINT >>
  strip_tac >> conj_tac
  >- (simp[symbols_def,SUBSET_DEF] >> rw[] >> simp[]) >>
  fs[DISJOINT_ALT,symbols_def,introduces_eq,MEM_MAP,PULL_EXISTS] >>
  rw[] >> gvs[] >> metis_tac[]
QED

Theorem extends_ordered_deps[local]:
  ∀ctxt. ctxt extends init_ctxt ⇒ ordered_deps ctxt
Proof
  gen_tac >> strip_tac >>
  qspec_then `λctxt. ordered_deps ctxt ∧
    ∀v. MEM v ctxt ⇒ set (update_deps v) ⊆ symbols ctxt` mp_tac
    extends_ind >>
  BETA_TAC >> impl_tac
  >- (
    rpt gen_tac >> strip_tac >>
    drule updates_symbols >> drule updates_deps >> rpt strip_tac >>
    fs[ordered_deps_def] >>
    metis_tac[SUBSET_TRANS,DISJOINT_SUBSET]) >>
  disch_then drule >> impl_tac
  >- (
    simp[init_ctxt_def,ordered_deps_def,DISJ_IMP_THM,FORALL_AND_THM,
         update_deps_def,type_deps_def,introduces_def,symbols_def]) >>
  simp[]
QED

Theorem slice_closed[local]:
  ∀need ctxt small.
    slice need ctxt small ⇒ ordered_deps ctxt ⇒
    (∀u s. MEM u ctxt ∧ MEM s (introduces u) ∧ s ∈ need ⇒ MEM u small) ∧
    (∀v u s. MEM v small ∧ MEM s (update_deps v) ∧
             MEM u ctxt ∧ MEM s (introduces u) ⇒ MEM u small)
Proof
  ho_match_mp_tac slice_strongind >> rpt conj_tac
  >- simp[]
  >- (
    rpt gen_tac >> strip_tac >> rewrite_tac [ordered_deps_def] >> strip_tac >>
    first_x_assum drule >> strip_tac >>
    conj_tac >> rpt strip_tac >> fs[] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> rewrite_tac [ordered_deps_def] >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule slice_sublist >> strip_tac >>
  drule_then assume_tac (GEN_ALL rich_listTheory.sublist_mem) >>
  fs[IN_DISJOINT] >> metis_tac[]
QED

(* If every symbol in need is supplied by small, so are the updates that need
   leads to. *)
Theorem required_kept[local]:
  ∀rs need ctxt small.
    prune need rs = rs ∧
    (∀r. MEM r rs ⇒ ∃u. MEM u ctxt ∧ std_update r u ∧
       introduces u = introduces r ∧ update_deps u = update_deps r) ∧
    (∀s u. MEM s need ∧ MEM u ctxt ∧ MEM s (introduces u) ⇒ MEM u small) ∧
    (∀v u s. MEM v small ∧ MEM s (update_deps v) ∧
             MEM u ctxt ∧ MEM s (introduces u) ⇒ MEM u small) ⇒
    ∀r. MEM r rs ⇒ ∃u. MEM u small ∧ std_update r u
Proof
  Induct >- simp[] >>
  rpt gen_tac >> rename1 `prune need (r::rs)` >> strip_tac >>
  `∃u. MEM u ctxt ∧ std_update r u ∧
       introduces u = introduces r ∧ update_deps u = update_deps r` by
    (first_x_assum irule >> simp[]) >>
  `(∃s. MEM s need ∧ MEM s (introduces r)) ∧
   prune (update_deps r ++ need) rs = rs` by (
     qpat_x_assum `prune _ (_::_) = _` mp_tac >>
     rewrite_tac [prune_cons] >> IF_CASES_TAC
     >- (
       strip_tac >>
       `sublist (prune need rs) rs` by metis_tac[prune_slice,slice_sublist] >>
       imp_res_tac rich_listTheory.sublist_length >> gvs[]) >>
     simp[] >> strip_tac >>
     `∀p. r ≠ NewAxiom p` by (rpt strip_tac >> gvs[std_update_def]) >>
     fs[IN_DISJOINT] >> metis_tac[]) >>
  `MEM u small` by metis_tac[] >>
  qpat_x_assum `∀need. _`
    (qspecl_then [`update_deps r ++ need`,`ctxt`,`small`] mp_tac) >>
  impl_tac
  >- (simp[] >> metis_tac[]) >>
  simp[] >> metis_tac[]
QED

Theorem axiom_welltyped[local]:
  ctxt extends init_ctxt ∧ MEM p (axexts ctxt) ⇒ welltyped p
Proof
  strip_tac >>
  `p ∈ axsof ctxt` by (
    pop_assum mp_tac >> simp_tac std_ss [MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
    rw[] >> first_assum (irule_at Any) >> simp[]) >>
  qspecl_then [`init_ctxt`,`ctxt`] mp_tac extends_theory_ok >>
  asm_rewrite_tac [init_theory_ok] >>
  simp[theory_ok_def,welltyped_def] >> metis_tac[]
QED

(* Requirements are listed oldest first. Scanning from the newest, each one is
   needed by the axiom or by a requirement already kept. *)
Definition table_reachable_def:
  table_reachable table ⇔
    EVERY (λ(q,reqs). prune (term_deps q) (REVERSE reqs) = REVERSE reqs) table
End

Theorem slice_allowed_axioms:
  ctxt extends init_ctxt ∧ reference_table table ref ∧ table_reachable table ∧
  allowed_axioms table ctxt ∧ slice need ctxt small ⇒
  allowed_axioms table small
Proof
  rw[allowed_axioms_def] >> simp[EVERY_MEM] >> qx_gen_tac `p` >> strip_tac >>
  drule_all slice_axioms >> strip_tac >>
  `allowed_axioms table ctxt ∧ MEM p (axexts ctxt)` by
    fs[allowed_axioms_def] >>
  drule_all allowed_axioms_MEM >> strip_tac >>
  simp[EXISTS_MEM,EXISTS_PROD] >>
  qexistsl_tac [`q`,`reqs`] >> simp[] >>
  `MEM (NewAxiom p) small` by (
    qpat_x_assum `MEM p (axexts small)` mp_tac >>
    simp[MEM_FLAT,MEM_MAP] >> rw[] >>
    rename1 `MEM p (axexts_of_upd v)` >> Cases_on `v` >> gvs[]) >>
  drule_all axiom_welltyped >> strip_tac >>
  qpat_x_assum `reference_table _ _` mp_tac >>
  rewrite_tac [reference_table_def] >> disch_then drule >> strip_tac >>
  imp_res_tac term_ok_welltyped >>
  drule_all ACONV_deps >> strip_tac >>
  `prune (term_deps q) (REVERSE reqs) = REVERSE reqs` by (
    qpat_x_assum `table_reachable _` mp_tac >>
    rewrite_tac [table_reachable_def,EVERY_MEM] >>
    disch_then drule >> simp[]) >>
  drule_all extends_ordered_deps >> strip_tac >>
  drule_all slice_closed >> strip_tac >>
  qspecl_then [`REVERSE reqs`,`term_deps q`,`ctxt`,`small`] mp_tac
    required_kept >>
  impl_tac
  >- (
    conj_tac >- first_assum ACCEPT_TAC >>
    conj_tac >- (
      rewrite_tac [MEM_REVERSE] >> rpt strip_tac >>
      fs[EVERY_MEM,EXISTS_MEM] >> res_tac >>
      first_assum (irule_at Any) >> simp[] >>
      irule std_update_deps >> metis_tac[extends_ConstDef_welltyped]) >>
    conj_tac >- (
      rpt strip_tac >> first_x_assum irule >> simp[update_deps_def] >>
      qexistsl_tac [`s`,`NewAxiom p`] >> gvs[update_deps_def]) >>
    first_assum ACCEPT_TAC) >>
  simp[]
QED

Theorem slice_fhol_light_ctxt:
  ctxt extends init_ctxt ∧ fhol_light_ctxt ctxt ∧ slice need ctxt small ⇒
  fhol_light_ctxt small
Proof
  rw[fhol_light_ctxt_def] >> irule slice_allowed_axioms >>
  rpt (first_assum (irule_at Any)) >>
  irule_at Any fhol_light_reference >> EVAL_TAC
QED

Theorem slice_hol_light_ctxt:
  ctxt extends init_ctxt ∧ hol_light_ctxt ctxt ∧ slice need ctxt small ⇒
  hol_light_ctxt small
Proof
  rw[hol_light_ctxt_def] >> irule slice_allowed_axioms >>
  rpt (first_assum (irule_at Any)) >>
  irule_at Any hol_light_reference >> EVAL_TAC
QED

Theorem prune_context_slice[local]:
  prune_context ctxt th = ctxt ∨ ∃need. slice need ctxt (prune_context ctxt th)
Proof
  Cases_on `th` >> rw[prune_context_def,shrink_context_def] >>
  metis_tac[prune_slice]
QED

(* ------------------------------------------------------------------------
   Pruning preserves recognition
   ------------------------------------------------------------------------ *)

Theorem prune_fhol_light_ctxt:
  ctxt extends init_ctxt ∧ fhol_light_ctxt ctxt ⇒
  fhol_light_ctxt (prune_context ctxt th)
Proof
  metis_tac[prune_context_slice,slice_fhol_light_ctxt]
QED

Theorem prune_hol_light_ctxt:
  ctxt extends init_ctxt ∧ hol_light_ctxt ctxt ⇒
  hol_light_ctxt (prune_context ctxt th)
Proof
  metis_tac[prune_context_slice,slice_hol_light_ctxt]
QED

(* Disjunction is not required by any axiom. Of these two sequents, only the
   one that mentions it keeps it. *)
Theorem measured_recognition:
  let truth = prune_context measured_prefix (Sequent [] True) ;
      p = Var «p» Bool ;
      with_or = prune_context measured_prefix (Sequent [Or p p] True) in
    hol_light_ctxt measured_prefix ∧
    LENGTH truth = 17 ∧ hol_light_ctxt truth ∧
    LENGTH with_or = 18 ∧ hol_light_ctxt with_or
Proof
  EVAL_TAC
QED
