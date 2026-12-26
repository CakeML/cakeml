(*
  Recognises contexts by the axioms they assert and the standard updates
  those axioms rely on, in any legal order, and shows that a recognised
  context has a model whenever one reference context does.
*)
Theory holReferenceModel
Ancestors
  setSpec holSyntaxLib holSyntax holSyntaxExtra holSemantics
  holSemanticsExtra holSoundness holExtension
Libs
  preamble

val _ = temp_delsimps ["NORMEQ_CONV"]

val _ = Parse.hide "mem"

val mem = ``mem:'U->'U->bool``

Theorem RACONV_compute[compute] = RACONV

(* An update supplies a required one if it is the same declaration, or defines
   the same constant by the same term up to the names of bound variables. Only
   declarations and single definitions can be required. *)
Definition std_update_def:
  std_update (NewType n k) u = (u = NewType n k) ∧
  std_update (NewConst n ty) u = (u = NewConst n ty) ∧
  std_update (ConstSpec eqs p) u =
    (case (eqs,u) of
     | ([(n,t)], ConstSpec [(n',t')] p') =>
         n' = n ∧ ACONV t t' ∧
         p = (Var n (typeof t) === t) ∧ p' = (Var n (typeof t') === t')
     | _ => F) ∧
  std_update _ _ = F
End

(* A table pairs each allowed axiom with the updates it requires. Every axiom
   asserted by the context must be an allowed one whose requirements are met.
   Other updates are unconstrained.

   This is meant for legal contexts, those that extend init_ctxt. There each
   name is introduced once (extends_unique_consts, extends_unique_types), and
   before it is used, so a required update found anywhere in the context fixes
   the meaning of its symbol throughout. *)
Definition allowed_axioms_def:
  allowed_axioms table ctxt ⇔
    EVERY (λp. EXISTS (λ(q,reqs).
                 ACONV q p ∧ EVERY (λr. EXISTS (std_update r) ctxt) reqs) table)
      (axexts ctxt)
End

Definition required_ok_def:
  required_ok sig (NewType n k) = T ∧
  required_ok sig (NewConst n ty) = type_ok (tysof sig) ty ∧
  required_ok sig (ConstSpec eqs p) =
    (∃n t. eqs = [(n,t)] ∧ p = (Var n (typeof t) === t) ∧ term_ok sig t) ∧
  required_ok sig _ = F
End

(* The table describes the reference context: its axioms and requirements are
   updates of that context, and the requirements of an axiom, together with the
   initial signature, supply every symbol in the axiom and in themselves. *)
Definition reference_table_def:
  reference_table table ref ⇔
    ∀q reqs. MEM (q,reqs) table ⇒
      MEM (NewAxiom q) ref ∧
      (∀r. MEM r reqs ⇒ MEM r ref) ∧
      term_ok (sigof (reqs ++ init_ctxt)) q ∧
      EVERY (required_ok (sigof (reqs ++ init_ctxt))) reqs
End

(* An executable form of term_ok. Type instances are found by matching, which
   is only required to be sound. *)
Definition check_term_def:
  (check_term (sig:sig) (Var x ty) ⇔ type_ok (tysof sig) ty) ∧
  (check_term sig (Const name ty) ⇔
     type_ok (tysof sig) ty ∧
     case FLOOKUP (tmsof sig) name of
     | NONE => F
     | SOME ty0 =>
         case match_type ty0 ty of
         | NONE => F
         | SOME i => TYPE_SUBST i ty0 = ty) ∧
  (check_term sig (Comb t1 t2) ⇔
     check_term sig t1 ∧ check_term sig t2 ∧
     typeof t1 = Fun (typeof t2) (codomain (typeof t1))) ∧
  (check_term sig (Abs v t) ⇔
     check_term sig t ∧
     case v of Var x ty => type_ok (tysof sig) ty | _ => F)
End

Definition check_required_def:
  check_required (sig:sig) u ⇔
    case u of
    | NewType n k => T
    | NewConst n ty => type_ok (tysof sig) ty
    | ConstSpec [(n,t)] p => p = (Var n (typeof t) === t) ∧ check_term sig t
    | _ => F
End

Definition check_table_def:
  check_table table ref ⇔
    EVERY (λ(q,reqs).
      MEM (NewAxiom q) ref ∧ EVERY (λr. MEM r ref) reqs ∧
      check_term (sigof (reqs ++ init_ctxt)) q ∧
      EVERY (check_required (sigof (reqs ++ init_ctxt))) reqs) table
End

Theorem std_update_ConstSpec:
  std_update (ConstSpec eqs p) u ⇔
    ∃n t t'. eqs = [(n,t)] ∧ p = (Var n (typeof t) === t) ∧
             u = ConstDef n t' ∧ ACONV t t'
Proof
  simp[std_update_def] >>
  rpt (TOP_CASE_TAC >> simp[]) >> metis_tac[]
QED

Theorem check_term_ok:
  ∀sig t. check_term sig t ⇒ term_ok sig t
Proof
  Induct_on `t` >> rw[check_term_def,term_ok_def] >>
  rpt (FULL_CASE_TAC >> fs[]) >> metis_tac[term_ok_welltyped]
QED

Theorem check_required_ok[local]:
  ∀sig u. check_required sig u ⇒ required_ok sig u
Proof
  rw[check_required_def] >>
  rpt (FULL_CASE_TAC >> fs[]) >> fs[required_ok_def,check_term_ok]
QED

Theorem check_table_reference:
  ∀table ref. check_table table ref ⇒ reference_table table ref
Proof
  rw[check_table_def,reference_table_def,EVERY_MEM] >>
  first_x_assum drule >> rw[] >>
  metis_tac[check_term_ok,check_required_ok]
QED

Theorem axiom_free_allowed:
  ∀table ctxt. EVERY (λu. ∀p. u ≠ NewAxiom p) ctxt ⇒ allowed_axioms table ctxt
Proof
  rw[] >>
  `axexts ctxt = []` by (
    pop_assum mp_tac >> Induct_on `ctxt` >> simp[] >> Cases >> simp[]) >>
  simp[allowed_axioms_def]
QED

Theorem allowed_axioms_APPEND:
  ∀table l ctxt.
    EVERY (λu. ∀p. u ≠ NewAxiom p) l ∧ allowed_axioms table ctxt ⇒
    allowed_axioms table (l ++ ctxt)
Proof
  rw[] >>
  `axexts l = []` by (
    qpat_x_assum `EVERY _ l` mp_tac >>
    Induct_on `l` >> simp[] >> Cases >> simp[]) >>
  fs[allowed_axioms_def] >>
  irule MONO_EVERY >> first_assum (irule_at Any) >>
  simp[FORALL_PROD,EXISTS_MEM,EXISTS_PROD,EVERY_MEM] >> metis_tac[]
QED

Theorem allowed_axioms_mono:
  ∀t1 t2 ctxt.
    set t1 ⊆ set t2 ∧ allowed_axioms t1 ctxt ⇒ allowed_axioms t2 ctxt
Proof
  rw[allowed_axioms_def,EVERY_MEM,EXISTS_MEM,SUBSET_DEF] >> metis_tac[]
QED

(* ------------------------------------------------------------------------
   Names in a legal context
   ------------------------------------------------------------------------ *)

Theorem distinct_introduction[local]:
  ∀f l u v n x y.
    ALL_DISTINCT (MAP FST (FLAT (MAP f l))) ∧ MEM u l ∧ MEM v l ∧
    MEM (n,x) (f u) ∧ MEM (n,y) (f v) ⇒ u = v
Proof
  gen_tac >> Induct >> rw[ALL_DISTINCT_APPEND] >>
  fs[MEM_MAP,MEM_FLAT,PULL_EXISTS,FORALL_PROD] >> metis_tac[]
QED

Theorem extends_init_distinct[local]:
  ∀ctxt. ctxt extends init_ctxt ⇒
    ALL_DISTINCT (MAP FST (type_list ctxt)) ∧
    ALL_DISTINCT (MAP FST (const_list ctxt))
Proof
  metis_tac[extends_ALL_DISTINCT,init_ALL_DISTINCT]
QED

Theorem extends_unique_consts:
  ∀ctxt u v n ty ty'.
    ctxt extends init_ctxt ∧ MEM u ctxt ∧ MEM v ctxt ∧
    MEM (n,ty) (consts_of_upd u) ∧ MEM (n,ty') (consts_of_upd v) ⇒ u = v
Proof
  metis_tac[extends_init_distinct,distinct_introduction]
QED

Theorem extends_unique_types:
  ∀ctxt u v n k k'.
    ctxt extends init_ctxt ∧ MEM u ctxt ∧ MEM v ctxt ∧
    MEM (n,k) (types_of_upd u) ∧ MEM (n,k') (types_of_upd v) ⇒ u = v
Proof
  metis_tac[extends_init_distinct,distinct_introduction]
QED

Theorem extends_init_lookup[local]:
  ∀ctxt u n x y.
    ctxt extends init_ctxt ∧ MEM u ctxt ⇒
    (MEM (n,x) (types_of_upd u) ⇒ FLOOKUP (tysof ctxt) n = SOME x) ∧
    (MEM (n,y) (consts_of_upd u) ⇒ FLOOKUP (tmsof ctxt) n = SOME y)
Proof
  rpt gen_tac >> strip_tac >> imp_res_tac extends_init_distinct >>
  rw[] >> irule ALOOKUP_ALL_DISTINCT_MEM >>
  simp[MEM_FLAT,MEM_MAP,PULL_EXISTS] >> metis_tac[]
QED

Theorem ConstDef_updates_term_ok[local]:
  ∀n t p ctxt.
    ConstSpec [(n,t)] p updates ctxt ⇒ term_ok (sigof ctxt) t
Proof
  rw[updates_cases] >> imp_res_tac proves_term_ok >>
  imp_res_tac proves_theory_ok >> imp_res_tac theory_ok_sig >>
  gvs[term_ok_equation]
QED

Theorem extends_ConstDef_welltyped:
  ∀ctxt. ctxt extends init_ctxt ⇒
    ∀n t p. MEM (ConstSpec [(n,t)] p) ctxt ⇒ welltyped t
Proof
  gen_tac >> strip_tac >>
  qspec_then `λc. ∀n t p. MEM (ConstSpec [(n,t)] p) c ⇒ welltyped t` mp_tac
    extends_ind >>
  simp[] >> impl_tac
  >- (rw[] >> metis_tac[ConstDef_updates_term_ok,term_ok_welltyped]) >>
  disch_then drule >> simp[init_ctxt_def]
QED

Theorem std_update_names[local]:
  ∀r u.
    std_update r u ∧
    (∀n t p. r = ConstSpec [(n,t)] p ⇒ welltyped t) ∧
    (∀n t p. u = ConstSpec [(n,t)] p ⇒ welltyped t) ⇒
    types_of_upd u = types_of_upd r ∧ consts_of_upd u = consts_of_upd r
Proof
  Cases >> rw[std_update_ConstSpec] >> gvs[std_update_def] >>
  metis_tac[ACONV_TYPE]
QED

(* ------------------------------------------------------------------------
   Agreement on part of a signature
   ------------------------------------------------------------------------ *)

Definition restrict_sig_def:
  restrict_sig tyn tmn (sig:sig) =
    ((DRESTRICT (tysof sig) tyn, DRESTRICT (tmsof sig) tmn):sig)
End

Theorem type_ok_restrict[local]:
  ∀ty s s'.
    type_ok s ty ∧ type_ok s' ty ∧ FDOM s' ⊆ tyn ⇒
    type_ok (DRESTRICT s tyn) ty
Proof
  ho_match_mp_tac type_induction >>
  rw[type_ok_def,FLOOKUP_DRESTRICT,EVERY_MEM] >>
  metis_tac[SUBSET_DEF,FDOM_FLOOKUP]
QED

Theorem term_ok_restrict[local]:
  ∀t s s'.
    term_ok s t ∧ term_ok s' t ∧
    FDOM (tysof s') ⊆ tyn ∧ FDOM (tmsof s') ⊆ tmn ⇒
    term_ok (restrict_sig tyn tmn s) t
Proof
  Induct >> rw[term_ok_def,restrict_sig_def,FLOOKUP_DRESTRICT] >>
  metis_tac[type_ok_restrict,SUBSET_DEF,FDOM_FLOOKUP,restrict_sig_def,
            term_ok_def]
QED

Theorem satisfies_transfer[local]:
  is_set_theory ^mem ⇒
  ∀sig sig1 sig2 m i q.
    is_std_sig sig ∧ term_ok sig q ∧
    tysof sig ⊑ tysof sig1 ∧ tmsof sig ⊑ tmsof sig1 ∧
    tysof sig ⊑ tysof sig2 ∧ tmsof sig ⊑ tmsof sig2 ∧
    is_type_assignment (tysof sig1) (tyaof m) ∧ equal_on sig m i ∧
    m satisfies (sig1,[],q) ⇒
    i satisfies (sig2,[],q)
Proof
  strip_tac >> simp[FORALL_PROD] >> rpt strip_tac >>
  irule satisfies_extend >> simp[] >>
  rpt (first_assum (irule_at Any)) >>
  irule satisfies_sig >> simp[] >>
  first_assum (irule_at Any) >>
  irule (MP_CANON satisfies_reduce) >> simp[] >>
  metis_tac[]
QED

(* asserting an axiom leaves the signature alone *)

Theorem models_NewAxiom:
  ∀i p ctxt.
    i models thyof (NewAxiom p::ctxt) ⇔
    i models thyof ctxt ∧ i satisfies (sigof ctxt,[],p)
Proof
  rw[models_def,conexts_of_upd_def] >> metis_tac[]
QED

(* and a model does not see the names of bound variables *)

Theorem satisfies_ACONV:
  is_set_theory ^mem ⇒
  ∀i sig p q.
    ACONV p q ∧ welltyped p ∧ welltyped q ∧ i satisfies (sig,[],p) ⇒
    i satisfies (sig,[],q)
Proof
  rw[satisfies_def] >> metis_tac[termsem_aconv]
QED

Theorem equal_on_lookup[local]:
  ∀sig i i'.
    equal_on sig i i' ⇒
    (∀n k. FLOOKUP (tysof sig) n = SOME k ⇒ tyaof i' n = tyaof i n) ∧
    (∀n ty. FLOOKUP (tmsof sig) n = SOME ty ⇒ tmaof i' n = tmaof i n)
Proof
  rw[equal_on_def,FLOOKUP_DEF]
QED

(* An interpretation of the old symbols extends to a model of an update once it
   interprets the new symbols and satisfies the new axioms. *)
Theorem models_updates[local]:
  is_set_theory ^mem ⇒
  ∀upd ctxt i i'.
    upd updates ctxt ∧ theory_ok (thyof ctxt) ∧ i models thyof ctxt ∧
    equal_on (sigof ctxt) i i' ∧
    (∀n ls. MEM (n,LENGTH ls) (types_of_upd upd) ∧ EVERY inhabited ls ⇒
       inhabited (tyaof i' n ls)) ∧
    (∀n ty τ. MEM (n,ty) (consts_of_upd upd) ∧ is_type_valuation τ ⇒
       tmaof i' n (MAP τ (MAP implode (STRING_SORT (MAP explode (tyvars ty)))))
         <: typesem (tyaof i') τ ty) ∧
    (∀p. MEM p (axioms_of_upd upd) ⇒ i' satisfies (sigof (upd::ctxt),[],p)) ⇒
    i' models thyof (upd::ctxt)
Proof
  rpt strip_tac >>
  drule theory_ok_sig >> simp[] >> strip_tac >>
  drule updates_DISJOINT >> strip_tac >>
  imp_res_tac equal_on_lookup >>
  fs[models_def] >>
  rpt conj_tac
  >- (
    fs[is_interpretation_def] >> conj_tac
    >- (
      fs[is_type_assignment_def,FEVERY_ALL_FLOOKUP,FLOOKUP_FUNION] >>
      rw[AllCaseEqs()] >> imp_res_tac ALOOKUP_MEM
      >- (res_tac >> gvs[]) >>
      first_x_assum irule >> simp[]) >>
    fs[is_term_assignment_def,FEVERY_ALL_FLOOKUP,FLOOKUP_FUNION] >>
    rw[AllCaseEqs()]
    >- (
      rename1 `typesem (tyaof i') τ ty` >>
      `typesem (tyaof i') τ ty = typesem (tyaof i) τ ty` by (
        irule typesem_sig >> qexists_tac `tysof ctxt` >>
        conj_tac
        >- (rw[] >> fs[equal_on_def]) >>
        fs[theory_ok_def] >> first_x_assum irule >>
        simp[FRANGE_FLOOKUP] >> metis_tac[]) >>
      res_tac >> gvs[]) >>
    imp_res_tac ALOOKUP_MEM >> first_x_assum irule >> simp[])
  >- (
    fs[is_std_interpretation_def,is_std_type_assignment_def,interprets_def,
       is_std_sig_def] >>
    res_tac >> simp[]) >>
  rpt strip_tac
  >- simp[]
  >- simp[] >>
  irule satisfies_extend >>
  qexistsl_tac [`tmsof ctxt`,`tysof ctxt`] >>
  simp[SUBMAP_FUNION_ID] >>
  `term_ok (sigof ctxt) p` by fs[theory_ok_def] >>
  simp[] >> irule satisfies_sig >> simp[] >>
  metis_tac[]
QED

Theorem restrict_sig_types[local]:
  ∀tyn tmn upd ctxt n k.
    upd updates ctxt ∧ set (MAP FST (types_of_upd upd)) ⊆ tyn ∧
    MEM (n,k) (types_of_upd upd) ⇒
    FLOOKUP (tysof (restrict_sig tyn tmn (sigof (upd::ctxt)))) n = SOME k
Proof
  rw[restrict_sig_def,FLOOKUP_DRESTRICT,FLOOKUP_FUNION] >>
  imp_res_tac updates_upd_ALL_DISTINCT >>
  imp_res_tac ALOOKUP_ALL_DISTINCT_MEM >> simp[] >>
  fs[SUBSET_DEF,MEM_MAP,PULL_EXISTS] >> res_tac >> fs[]
QED

Theorem restrict_sig_consts[local]:
  ∀tyn tmn upd ctxt n ty.
    upd updates ctxt ∧ set (MAP FST (consts_of_upd upd)) ⊆ tmn ∧
    MEM (n,ty) (consts_of_upd upd) ⇒
    FLOOKUP (tmsof (restrict_sig tyn tmn (sigof (upd::ctxt)))) n = SOME ty
Proof
  rw[restrict_sig_def,FLOOKUP_DRESTRICT,FLOOKUP_FUNION] >>
  imp_res_tac updates_upd_ALL_DISTINCT >>
  imp_res_tac ALOOKUP_ALL_DISTINCT_MEM >> simp[] >>
  fs[SUBSET_DEF,MEM_MAP,PULL_EXISTS] >> res_tac >> fs[]
QED

(* Interpret the new symbols as the reference model does. *)
Theorem models_from_reference[local]:
  is_set_theory ^mem ⇒
  ∀tyn tmn upd ctxt ref m i.
    upd updates ctxt ∧ ctxt extends init_ctxt ∧ i models thyof ctxt ∧
    m models thyof ref ∧
    set (MAP FST (types_of_upd upd)) ⊆ tyn ∧
    set (MAP FST (consts_of_upd upd)) ⊆ tmn ∧
    is_std_sig (restrict_sig tyn tmn (sigof (upd::ctxt))) ∧
    tysof (restrict_sig tyn tmn (sigof (upd::ctxt))) ⊑ tysof ref ∧
    tmsof (restrict_sig tyn tmn (sigof (upd::ctxt))) ⊑ tmsof ref ∧
    equal_on (restrict_sig tyn tmn (sigof ctxt)) m i ∧
    (∀n ty. MEM (n,ty) (consts_of_upd upd) ⇒
       type_ok (tysof (restrict_sig tyn tmn (sigof (upd::ctxt)))) ty) ∧
    (∀p. MEM p (axioms_of_upd upd) ⇒
       ∃q. q ∈ axsof ref ∧ ACONV q p ∧
           term_ok (restrict_sig tyn tmn (sigof (upd::ctxt))) q) ⇒
    ∃i'. i' models thyof (upd::ctxt) ∧
         equal_on (restrict_sig tyn tmn (sigof (upd::ctxt))) m i'
Proof
  rpt strip_tac >>
  `theory_ok (thyof ctxt)` by metis_tac[extends_theory_ok,init_theory_ok] >>
  `theory_ok (thyof (upd::ctxt))` by metis_tac[updates_theory_ok] >>
  imp_res_tac updates_upd_DISJOINT >>
  imp_res_tac updates_upd_ALL_DISTINCT >>
  qabbrev_tac `sig = restrict_sig tyn tmn (sigof (upd::ctxt))` >>
  qabbrev_tac `i' =
    ((λn. if MEM n (MAP FST (types_of_upd upd)) then tyaof m n
          else tyaof i n),
     (λn. if MEM n (MAP FST (consts_of_upd upd)) then tmaof m n
          else tmaof i n))` >>
  `equal_on (sigof ctxt) i i'` by (
    rw[equal_on_def,Abbr`i'`] >> fs[IN_DISJOINT] >> metis_tac[]) >>
  `equal_on sig m i'` by (
    qpat_x_assum `equal_on _ m i` mp_tac >>
    rw[equal_on_def,Abbr`i'`,Abbr`sig`,restrict_sig_def,FDOM_DRESTRICT] >>
    rw[]) >>
  `is_interpretation (sigof ref) m` by fs[models_def] >>
  `∀τ ty. type_ok (tysof sig) ty ⇒
     typesem (tyaof i') τ ty = typesem (tyaof m) τ ty` by (
    rw[] >> irule typesem_sig >> qexists_tac `tysof sig` >>
    fs[equal_on_def]) >>
  `∀n k. MEM (n,k) (types_of_upd upd) ⇒ FLOOKUP (tysof ref) n = SOME k` by
    metis_tac[restrict_sig_types,FLOOKUP_SUBMAP] >>
  `∀n ty. MEM (n,ty) (consts_of_upd upd) ⇒ FLOOKUP (tmsof ref) n = SOME ty` by
    metis_tac[restrict_sig_consts,FLOOKUP_SUBMAP] >>
  qexists_tac `i'` >> reverse conj_tac >- first_assum ACCEPT_TAC >>
  irule (MP_CANON models_updates) >> simp[] >>
  first_assum (irule_at Any) >> simp[] >>
  rpt conj_tac
  >- (
    rpt strip_tac >>
    `tyaof i' n = tyaof m n` by (
      simp[Abbr`i'`,MEM_MAP,EXISTS_PROD] >> metis_tac[]) >>
    `is_type_assignment (tysof ref) (tyaof m)` by fs[is_interpretation_def] >>
    fs[is_type_assignment_def,FEVERY_ALL_FLOOKUP] >>
    res_tac >> fs[] >> metis_tac[])
  >- (
    rpt strip_tac >>
    `tmaof i' n = tmaof m n` by (
      simp[Abbr`i'`,MEM_MAP,EXISTS_PROD] >> metis_tac[]) >>
    `typesem (tyaof i') τ ty = typesem (tyaof m) τ ty` by metis_tac[] >>
    `is_term_assignment (tmsof ref) (tyaof m) (tmaof m)` by
      fs[is_interpretation_def] >>
    fs[is_term_assignment_def,FEVERY_ALL_FLOOKUP] >>
    res_tac >> fs[]) >>
  gen_tac >> disch_then assume_tac >>
  `∃q. MEM q (axiom_list ref) ∧ ACONV q p ∧ term_ok sig q` by
    (first_x_assum irule >> simp[]) >>
  irule (MP_CANON satisfies_ACONV) >> simp[] >>
  conj_tac
  >- (
    `term_ok (sigof (upd::ctxt)) p` by (
      qpat_x_assum `theory_ok (thyof (upd::ctxt))` mp_tac >>
      rewrite_tac [theory_ok_def] >> strip_tac >>
      qpat_x_assum `∀p. p ∈ _ ⇒ _` (qspec_then `p` mp_tac) >> simp[]) >>
    metis_tac[term_ok_welltyped]) >>
  qexists_tac `q` >> simp[] >>
  conj_tac >- metis_tac[term_ok_welltyped] >>
  irule (MP_CANON satisfies_transfer) >> simp[] >>
  qexistsl_tac [`m`,`sig`,`sigof ref`] >>
  fs[models_def,is_interpretation_def] >>
  simp[Abbr`sig`,restrict_sig_def,DRESTRICT_SUBMAP]
QED

Theorem extends_init_APPEND[local]:
  ∀ctxt. ctxt extends init_ctxt ⇒ ∃l. ctxt = l ++ init_ctxt
Proof
  gen_tac >> strip_tac >>
  qspec_then `λc. ∃l. c = l ++ init_ctxt` mp_tac extends_ind >>
  simp[] >> impl_tac
  >- (rw[] >> qexists_tac `upd::l` >> simp[]) >>
  disch_then drule >> simp[]
QED

Theorem extends_init_submap[local]:
  ∀ctxt l.
    ctxt extends init_ctxt ∧ (∀u. MEM u l ⇒ MEM u ctxt) ⇒
    tysof l ⊑ tysof ctxt ∧ tmsof l ⊑ tmsof ctxt
Proof
  rw[SUBMAP_FLOOKUP_EQN] >>
  imp_res_tac ALOOKUP_MEM >> fs[MEM_FLAT,MEM_MAP] >> gvs[] >>
  res_tac >> imp_res_tac extends_init_lookup >> fs[]
QED

Theorem submap_lookup[local]:
  ∀f g k v.
    k ∈ FDOM f ∧ f ⊑ g ∧ FLOOKUP g k = SOME v ⇒ FLOOKUP f k = SOME v
Proof
  rw[SUBMAP_DEF,FLOOKUP_DEF]
QED

Theorem requirements_sig[local]:
  ∀ref reqs.
    ref extends init_ctxt ∧ (∀r. MEM r reqs ⇒ MEM r ref) ⇒
    tysof (reqs ++ init_ctxt) ⊑ tysof ref ∧
    tmsof (reqs ++ init_ctxt) ⊑ tmsof ref ∧
    is_std_sig (sigof (reqs ++ init_ctxt))
Proof
  rpt gen_tac >> strip_tac >>
  `∀u. MEM u (reqs ++ init_ctxt) ⇒ MEM u ref` by (
    imp_res_tac extends_init_APPEND >> gvs[] >> metis_tac[]) >>
  drule_all extends_init_submap >> strip_tac >>
  `is_std_sig (sigof ref)` by
    metis_tac[is_std_sig_extends,init_theory_ok,theory_ok_sig,FST] >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC >>
  qpat_x_assum `is_std_sig _`
    (strip_assume_tac o REWRITE_RULE [is_std_sig_def,FST,SND]) >>
  rewrite_tac [is_std_sig_def,FST,SND] >>
  rpt conj_tac >> irule submap_lookup >>
  (conj_tac >- simp[init_ctxt_def]) >>
  metis_tac[]
QED

(* What a required update contributes to the signature and the axioms. *)
Theorem required_update_ok[local]:
  ∀ref reqs r upd ctxt.
    ref extends init_ctxt ∧ (∀r. MEM r reqs ⇒ MEM r ref) ∧
    EVERY (required_ok (sigof (reqs ++ init_ctxt))) reqs ∧
    MEM r reqs ∧ std_update r upd ∧ upd updates ctxt ⇒
    (∀n ty. MEM (n,ty) (consts_of_upd r) ⇒
       type_ok (tysof (reqs ++ init_ctxt)) ty) ∧
    (∀p. MEM p (axioms_of_upd upd) ⇒
       ∃q. MEM q (axioms_of_upd r) ∧ ACONV q p ∧
           term_ok (sigof (reqs ++ init_ctxt)) q)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all requirements_sig >> strip_tac >>
  `required_ok (sigof (reqs ++ init_ctxt)) r` by fs[EVERY_MEM] >>
  Cases_on `r`
  >~ [`TypeDefn`] >- fs[std_update_def]
  >~ [`NewAxiom`] >- fs[std_update_def]
  >~ [`NewType`] >- gvs[std_update_def,conexts_of_upd_def]
  >~ [`NewConst`] >- gvs[std_update_def,conexts_of_upd_def,required_ok_def] >>
  rename1 `ConstSpec eqs prop` >>
  `∀n ty. MEM (n,ty) (consts_of_upd (ConstSpec eqs prop)) ⇒
     FLOOKUP (tmsof (reqs ++ init_ctxt)) n = SOME ty` by (
    rpt strip_tac >> irule submap_lookup >>
    conj_tac
    >- (
      simp[MEM_MAP,MEM_FLAT,EXISTS_PROD,PULL_EXISTS] >> metis_tac[]) >>
    metis_tac[extends_init_lookup]) >>
  fs[required_ok_def,std_update_ConstSpec] >> gvs[] >>
  imp_res_tac ConstDef_updates_term_ok >>
  imp_res_tac term_ok_welltyped >>
  drule ACONV_TYPE >> impl_tac >- simp[] >> strip_tac >>
  conj_asm1_tac >- (imp_res_tac term_ok_type_ok >> fs[]) >>
  simp[conexts_of_upd_def] >>
  conj_tac
  >- (
    irule ACONV_VSUBST >>
    simp[welltyped_equation,EQUATION_HAS_TYPE_BOOL] >>
    conj_tac >- (rw[] >> simp[Once has_type_cases]) >>
    fs[ACONV_def] >>
    simp[equation_def,RACONV,ALPHAVARS_def]) >>
  irule term_ok_VSUBST >>
  conj_tac
  >- (
    rw[] >- simp[Once has_type_cases] >>
    gvs[term_ok_def,FLOOKUP_FUNION,ALOOKUP_APPEND] >>
    qexists_tac `[]` >> simp[]) >>
  gvs[term_ok_equation,term_ok_def]
QED

Theorem models_init[local]:
  is_set_theory ^mem ⇒
  ∀ref m.
    ref extends init_ctxt ∧ m models thyof ref ⇒ m models thyof init_ctxt
Proof
  rpt strip_tac >>
  qspecl_then [`ref`,`[]`] mp_tac requirements_sig >> simp[] >> strip_tac >>
  irule (MP_CANON models_reduce) >> simp[] >>
  `axiom_list init_ctxt = []` by simp[init_ctxt_def,conexts_of_upd_def] >>
  fs[] >> rpt (first_assum (irule_at Any)) >> simp[]
QED

Theorem is_std_sig_restrict[local]:
  ∀tyn tmn sig sig'.
    is_std_sig sig ∧ is_std_sig sig' ∧
    FDOM (tysof sig') ⊆ tyn ∧ FDOM (tmsof sig') ⊆ tmn ⇒
    is_std_sig (restrict_sig tyn tmn sig)
Proof
  rw[is_std_sig_def,restrict_sig_def,FLOOKUP_DRESTRICT] >>
  metis_tac[SUBSET_DEF,FDOM_FLOOKUP]
QED

Theorem updates_upd_ok[local]:
  ∀upd ctxt.
    upd updates ctxt ∧ theory_ok (thyof (upd::ctxt)) ⇒
    is_std_sig (sigof (upd::ctxt)) ∧
    (∀n ty. MEM (n,ty) (consts_of_upd upd) ⇒
       type_ok (tysof (upd::ctxt)) ty) ∧
    (∀p. MEM p (axioms_of_upd upd) ⇒ term_ok (sigof (upd::ctxt)) p)
Proof
  rpt gen_tac >> strip_tac >>
  imp_res_tac updates_upd_ALL_DISTINCT >>
  fs[theory_ok_def] >> rpt strip_tac >> res_tac >>
  first_x_assum irule >> simp[FRANGE_FLOOKUP,FLOOKUP_FUNION] >>
  qexists_tac `n` >> imp_res_tac ALOOKUP_ALL_DISTINCT_MEM >> simp[]
QED

Theorem allowed_axioms_MEM:
  ∀table ctxt p.
    allowed_axioms table ctxt ∧ MEM p (axexts ctxt) ⇒
    ∃q reqs. MEM (q,reqs) table ∧ ACONV q p ∧
             EVERY (λr. EXISTS (std_update r) ctxt) reqs
Proof
  rw[allowed_axioms_def] >>
  drule_all (iffLR EVERY_MEM) >>
  simp[Once EXISTS_MEM,EXISTS_PROD]
QED

Theorem updates_not_init[local]:
  ∀upd ctxt.
    upd updates ctxt ∧ ctxt extends init_ctxt ⇒ ¬MEM upd init_ctxt
Proof
  rpt strip_tac >>
  drule extends_init_APPEND >> strip_tac >>
  drule updates_upd_DISJOINT >> gvs[init_ctxt_def]
QED

Theorem covered_submap[local]:
  ∀tyn tmn ref c.
    ref extends init_ctxt ∧
    (∀u n x. MEM u c ∧ MEM (n,x) (types_of_upd u) ∧ n ∈ tyn ⇒
       ∃w. MEM w ref ∧ types_of_upd u = types_of_upd w) ∧
    (∀u n x. MEM u c ∧ MEM (n,x) (consts_of_upd u) ∧ n ∈ tmn ⇒
       ∃w. MEM w ref ∧ consts_of_upd u = consts_of_upd w) ⇒
    tysof (restrict_sig tyn tmn (sigof c)) ⊑ tysof ref ∧
    tmsof (restrict_sig tyn tmn (sigof c)) ⊑ tmsof ref
Proof
  rw[SUBMAP_FLOOKUP_EQN,restrict_sig_def,FLOOKUP_DRESTRICT] >>
  imp_res_tac ALOOKUP_MEM >> fs[MEM_FLAT,MEM_MAP] >> gvs[] >>
  first_x_assum drule_all >> strip_tac >> fs[] >>
  imp_res_tac extends_init_lookup >> fs[]
QED

Theorem reference_has_model:
  is_set_theory ^mem ⇒
  ∀table ref ctxt m.
    ref extends init_ctxt ∧ m models thyof ref ∧ reference_table table ref ∧
    ctxt extends init_ctxt ∧ allowed_axioms table ctxt ⇒
    ∃i. i models thyof ctxt
Proof
  rpt strip_tac >>
  qabbrev_tac `met = λreqs. reqs = [] ∨
    ∃q. MEM (q,reqs) table ∧ EVERY (λr. EXISTS (std_update r) ctxt) reqs` >>
  qabbrev_tac `tyn = {n | ∃reqs. met reqs ∧
    MEM n (MAP FST (type_list (reqs ++ init_ctxt)))}` >>
  qabbrev_tac `tmn = {n | ∃reqs. met reqs ∧
    MEM n (MAP FST (const_list (reqs ++ init_ctxt)))}` >>
  `∀reqs. met reqs ⇒
     (∀r. MEM r reqs ⇒ MEM r ref) ∧
     EVERY (required_ok (sigof (reqs ++ init_ctxt))) reqs ∧
     ∀r. MEM r reqs ⇒ ∃u. MEM u ctxt ∧ std_update r u ∧
       types_of_upd u = types_of_upd r ∧ consts_of_upd u = consts_of_upd r` by (
    gen_tac >> simp[Abbr`met`] >> strip_tac >- simp[] >>
    fs[reference_table_def] >> first_x_assum drule >> strip_tac >> simp[] >>
    rpt strip_tac >> fs[EVERY_MEM,EXISTS_MEM] >>
    `∃u. MEM u ctxt ∧ std_update r u` by metis_tac[] >>
    qexists_tac `u` >> simp[] >>
    irule std_update_names >> simp[] >>
    metis_tac[extends_ConstDef_welltyped]) >>
  `∀n. n ∈ tyn ⇔ ∃reqs w k. met reqs ∧ MEM w (reqs ++ init_ctxt) ∧
                            MEM (n,k) (types_of_upd w)` by (
    simp[Abbr`tyn`,MEM_MAP,MEM_FLAT,EXISTS_PROD,PULL_EXISTS] >> metis_tac[]) >>
  `∀n. n ∈ tmn ⇔ ∃reqs w ty. met reqs ∧ MEM w (reqs ++ init_ctxt) ∧
                             MEM (n,ty) (consts_of_upd w)` by (
    simp[Abbr`tmn`,MEM_MAP,MEM_FLAT,EXISTS_PROD,PULL_EXISTS] >> metis_tac[]) >>
  `met []` by simp[Abbr`met`] >>
  `∀rs. met rs ⇒ FDOM (tysof (rs ++ init_ctxt)) ⊆ tyn ∧
                 FDOM (tmsof (rs ++ init_ctxt)) ⊆ tmn` by (
    simp_tac std_ss [Abbr`tyn`,Abbr`tmn`,FDOM_alist_to_fmap,SUBSET_DEF,
                     GSPECIFICATION] >>
    metis_tac[]) >>
  `∀rs w. met rs ∧ MEM w rs ⇒
     set (MAP FST (types_of_upd w)) ⊆ tyn ∧
     set (MAP FST (consts_of_upd w)) ⊆ tmn` by (
    rpt gen_tac >> strip_tac >>
    asm_simp_tac std_ss [SUBSET_DEF,MEM_MAP,EXISTS_PROD,MEM_APPEND] >>
    metis_tac[]) >>
  qpat_x_assum `Abbrev (tyn = _)` kall_tac >>
  qpat_x_assum `Abbrev (tmn = _)` kall_tac >>
  `(∀u. MEM u init_ctxt ⇒ MEM u ctxt) ∧ (∀u. MEM u init_ctxt ⇒ MEM u ref)` by (
    imp_res_tac extends_init_APPEND >> simp[]) >>
  (* an update of ctxt that introduces a covered name is initial or required *)
  `∀u n x. MEM u ctxt ∧
     (MEM (n,x) (types_of_upd u) ∧ n ∈ tyn) ⇒
     MEM u init_ctxt ∨
     ∃reqs r. met reqs ∧ MEM r reqs ∧ std_update r u ∧
       types_of_upd u = types_of_upd r ∧ consts_of_upd u = consts_of_upd r` by (
    rpt strip_tac >>
    `∃reqs w k. met reqs ∧ MEM w (reqs ++ init_ctxt) ∧
                MEM (n,k) (types_of_upd w)` by metis_tac[] >>
    fs[] >> metis_tac[extends_unique_types]) >>
  `∀u n x. MEM u ctxt ∧
     (MEM (n,x) (consts_of_upd u) ∧ n ∈ tmn) ⇒
     MEM u init_ctxt ∨
     ∃reqs r. met reqs ∧ MEM r reqs ∧ std_update r u ∧
       types_of_upd u = types_of_upd r ∧ consts_of_upd u = consts_of_upd r` by (
    rpt strip_tac >>
    `∃reqs w ty. met reqs ∧ MEM w (reqs ++ init_ctxt) ∧
                 MEM (n,ty) (consts_of_upd w)` by metis_tac[] >>
    fs[] >> metis_tac[extends_unique_consts]) >>
  `∀c. (∃l. ctxt = l ++ c) ⇒
     tysof (restrict_sig tyn tmn (sigof c)) ⊑ tysof ref ∧
     tmsof (restrict_sig tyn tmn (sigof c)) ⊑ tmsof ref` by (
    gen_tac >> strip_tac >>
    match_mp_tac covered_submap >>
    conj_tac >- first_assum ACCEPT_TAC >>
    conj_tac >> rpt strip_tac >>
    `MEM u ctxt` by asm_simp_tac (srw_ss()) [] >>
    metis_tac[]) >>
  qspec_then `λc. c extends init_ctxt ∧ ((∃l. ctxt = l ++ c) ⇒
      ∃i. i models thyof c ∧
          equal_on (restrict_sig tyn tmn (sigof c)) m i)` mp_tac extends_ind >>
  impl_tac
  >- (
    rpt gen_tac >> BETA_TAC >> strip_tac >>
    rename1 `upd updates c` >>
    conj_asm1_tac
    >- (fs[extends_def] >> simp[Once RTC_CASES1]) >>
    strip_tac >>
    `MEM upd ctxt` by simp[] >>
    `∃l. ctxt = l ++ c` by (qexists_tac `l ++ [upd]` >> simp[]) >>
    `∃i. i models thyof c ∧
         equal_on (restrict_sig tyn tmn (sigof c)) m i` by metis_tac[] >>
    Cases_on `(∀p. upd ≠ NewAxiom p) ∧
              DISJOINT (set (MAP FST (types_of_upd upd))) tyn ∧
              DISJOINT (set (MAP FST (consts_of_upd upd))) tmn`
    >- (
      `theory_ok (thyof c)` by metis_tac[extends_theory_ok,init_theory_ok] >>
      `∃i'. equal_on (sigof c) i i' ∧ i' models thyof (upd::c)` by
        metis_tac[updates_consistent,sound_update_def] >>
      qexists_tac `i'` >> conj_tac >- first_assum ACCEPT_TAC >>
      qpat_x_assum `_ ∧ _ ∧ _` mp_tac >>
      ntac 2 (qpat_x_assum `equal_on _ _ _` mp_tac) >>
      rpt (pop_assum kall_tac) >>
      rw[equal_on_def,restrict_sig_def,FDOM_DRESTRICT,IN_DISJOINT] >>
      metis_tac[]) >>
    `∃reqs. met reqs ∧
       set (MAP FST (types_of_upd upd)) ⊆ tyn ∧
       set (MAP FST (consts_of_upd upd)) ⊆ tmn ∧
       (∀n ty. MEM (n,ty) (consts_of_upd upd) ⇒
          type_ok (tysof (reqs ++ init_ctxt)) ty) ∧
       (∀p. MEM p (axioms_of_upd upd) ⇒
          ∃q. q ∈ axsof ref ∧ ACONV q p ∧
              term_ok (sigof (reqs ++ init_ctxt)) q)` by (
      Cases_on `∃p. upd = NewAxiom p`
      >- (
        pop_assum strip_assume_tac >>
        `∃q reqs. MEM (q,reqs) table ∧ ACONV q p ∧ met reqs` by (
          `MEM p (axexts ctxt)` by (
            simp_tac std_ss [MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
            qexists_tac `upd` >> simp[]) >>
          drule_all allowed_axioms_MEM >> strip_tac >>
          qexistsl_tac [`q`,`reqs`] >> simp_tac std_ss [Abbr`met`] >>
          metis_tac[]) >>
        qpat_x_assum `reference_table _ _` mp_tac >>
        rewrite_tac [reference_table_def] >> disch_then drule >> strip_tac >>
        qexists_tac `reqs` >> asm_simp_tac std_ss [] >>
        simp[MEM_FLAT,MEM_MAP,PULL_EXISTS,conexts_of_upd_def] >>
        qexistsl_tac [`q`,`NewAxiom q`] >> fs[]) >>
      `∃reqs r. met reqs ∧ MEM r reqs ∧ std_update r upd ∧
         types_of_upd upd = types_of_upd r ∧
         consts_of_upd upd = consts_of_upd r` by (
        `¬MEM upd init_ctxt` by metis_tac[updates_not_init] >>
        qpat_x_assum `¬(_ ∧ _ ∧ _)` mp_tac >>
        asm_simp_tac std_ss [IN_DISJOINT,MEM_MAP,EXISTS_PROD] >>
        metis_tac[]) >>
      qpat_x_assum `∀reqs. met reqs ⇒ _ ∧ EVERY _ _ ∧ _` drule >> strip_tac >>
      qpat_x_assum `∀rs w. met rs ∧ _ ⇒ _` drule_all >> strip_tac >>
      drule_all required_update_ok >> strip_tac >>
      qexists_tac `reqs` >>
      qpat_assum `types_of_upd upd = _` SUBST1_TAC >>
      qpat_assum `consts_of_upd upd = _` SUBST1_TAC >>
      ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >>
      rpt strip_tac >> first_x_assum drule >> strip_tac >>
      qexists_tac `q` >> rpt conj_tac
      >- (
        `MEM r ref` by (first_x_assum irule >> first_assum ACCEPT_TAC) >>
        qpat_x_assum `MEM q _` mp_tac >>
        simp_tac std_ss [MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
        pop_assum mp_tac >> rpt (pop_assum kall_tac) >> metis_tac[]) >>
      first_assum ACCEPT_TAC) >>
    `theory_ok (thyof (upd::c))` by
      metis_tac[extends_theory_ok,init_theory_ok] >>
    drule models_from_reference >>
    disch_then (qspecl_then [`tyn`,`tmn`,`upd`,`c`,`ref`,`m`,`i`] mp_tac) >>
    impl_tac
    >- (
      qpat_x_assum `∀c. _ ⇒ _ ⊑ _ ∧ _` (qspec_then `upd::c` mp_tac) >>
      impl_tac >- (qexists_tac `l` >> first_assum ACCEPT_TAC) >> strip_tac >>
      qpat_x_assum `∀rs. met rs ⇒ _` drule >> strip_tac >>
      qpat_x_assum `∀reqs. met reqs ⇒ _` drule >> strip_tac >>
      `is_std_sig (sigof (reqs ++ init_ctxt))` by (
        irule (cj 3 requirements_sig) >> qexists_tac `ref` >>
        asm_rewrite_tac []) >>
      drule_all updates_upd_ok >> strip_tac >>
      asm_rewrite_tac [] >> rpt conj_tac
      >- (
        irule is_std_sig_restrict >> asm_rewrite_tac [] >>
        qexists_tac `sigof (reqs ++ init_ctxt)` >> asm_rewrite_tac [FST,SND])
      >- (
        rpt strip_tac >> rewrite_tac [restrict_sig_def,FST] >>
        irule type_ok_restrict >> conj_tac >- metis_tac[] >>
        qexists_tac `tysof (reqs ++ init_ctxt)` >> metis_tac[]) >>
      rpt strip_tac >>
      qpat_x_assum `∀p. _ ⇒ ∃q. _` drule >> strip_tac >>
      qexists_tac `q` >> asm_rewrite_tac [] >>
      irule term_ok_restrict >>
      conj_tac
      >- metis_tac[term_ok_aconv,term_ok_welltyped,ACONV_SYM] >>
      qexists_tac `sigof (reqs ++ init_ctxt)` >> asm_rewrite_tac [FST,SND]) >>
    disch_then ACCEPT_TAC) >>
  disch_then drule >> BETA_TAC >> impl_tac
  >- (
    conj_tac >- simp[extends_def] >>
    strip_tac >> qexists_tac `m` >> rewrite_tac [equal_on_refl] >>
    irule (MP_CANON models_init) >> metis_tac[]) >>
  strip_tac >> pop_assum mp_tac >> impl_tac
  >- (qexists_tac `[]` >> rewrite_tac [APPEND]) >>
  strip_tac >> qexists_tac `i` >> first_assum ACCEPT_TAC
QED
