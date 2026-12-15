(*
  Pruning the context printed with a Candle sequent: the dependency scan,
  the guard that decides whether the pruned context is used, and the
  reduction of its soundness to conservativity of the removed updates.
*)
Theory holPrune
Ancestors
  holSyntax holSyntaxExtra holBoolSyntax holAxiomsSyntax
Libs
  preamble

Type symbol = ``:mlstring + mlstring``

Definition type_deps_def:
  type_deps (Tyvar _) = ([] : symbol list) ∧
  type_deps (Tyapp n args) = INL n :: FLAT (MAP type_deps args)
End

Definition term_deps_def:
  term_deps (Var _ ty) = type_deps ty ∧
  term_deps (Const n ty) = INR n :: type_deps ty ∧
  term_deps (Comb f x) = term_deps f ++ term_deps x ∧
  term_deps (Abs v b) = term_deps v ++ term_deps b
End

Definition update_deps_def:
  update_deps (NewAxiom p) = term_deps p ∧
  update_deps (NewType _ _) = [] ∧
  update_deps (NewConst _ ty) = type_deps ty ∧
  update_deps (ConstSpec eqs p) =
    term_deps p ++ FLAT (MAP (λeq. term_deps (SND eq)) eqs) ∧
  update_deps (TypeDefn _ pred _ _) = term_deps pred
End

Definition introduces_def:
  introduces (NewAxiom _) = ([] : symbol list) ∧
  introduces (NewType n _) = [INL n] ∧
  introduces (NewConst n _) = [INR n] ∧
  introduces (ConstSpec eqs _) = MAP (λeq. INR (FST eq)) eqs ∧
  introduces (TypeDefn n _ a r) = [INL n; INR a; INR r]
End

(* Updates are stored newest first. By freshness, a dependency of a retained
   update can only be supplied further down. *)
Definition prune_def:
  prune needed [] = [] ∧
  prune needed (u::us) =
    if (case u of NewAxiom _ => T | _ => F) ∨
       EXISTS (λs. MEM s needed) (introduces u)
    then u :: prune (update_deps u ++ needed) us
    else prune needed us
End

Definition sequent_deps_def:
  sequent_deps h c =
    [INL «bool»; INL «fun»; INR «=»] ++ FLAT (MAP term_deps (c::h))
End


Inductive slice:
[~nil:]
  slice need [] []
[~keep:]
  slice (set (update_deps u) ∪ need) us rest ⇒
  slice need (u::us) (u::rest)
[~drop:]
  (∀p. u ≠ NewAxiom p) ∧ DISJOINT (set (introduces u)) need ∧
  slice need us rest ⇒
  slice need (u::us) rest
End

Theorem introduces_eq:
  ∀u. introduces u =
    MAP (INL o FST) (types_of_upd u) ++ MAP (INR o FST) (consts_of_upd u)
Proof
  Cases >> simp[introduces_def, MAP_MAP_o, combinTheory.o_DEF, LAMBDA_PROD]
QED

Theorem prune_cons:
  prune needed (u::us) =
    if (∀p. u ≠ NewAxiom p) ∧ DISJOINT (set (introduces u)) (set needed)
    then prune needed us
    else u :: prune (update_deps u ++ needed) us
Proof
  Cases_on `u` >> rw[prune_def, EXISTS_MEM, IN_DISJOINT] >> metis_tac[]
QED

Theorem prune_slice:
  ∀ctxt needed. slice (set needed) ctxt (prune needed ctxt)
Proof
  Induct >- simp[prune_def, Once slice_cases]
  >> rw[prune_cons] >> simp[Once slice_cases]
  >> disj1_tac >> rewrite_tac[GSYM LIST_TO_SET_APPEND]
  >> first_assum irule
QED

Theorem slice_sublist:
  ∀need ctxt small. slice need ctxt small ⇒ sublist small ctxt
Proof
  ho_match_mp_tac slice_ind
  >> simp[rich_listTheory.sublist_refl, GSYM rich_listTheory.sublist_cons,
          rich_listTheory.sublist_cons_include]
QED

Theorem prune_minimal:
  ∀need ctxt small. slice need ctxt small ⇒
    ∀needed. set needed ⊆ need ⇒ sublist (prune needed ctxt) small
Proof
  ho_match_mp_tac slice_ind
  >> conj_tac >- simp[prune_def, rich_listTheory.sublist_refl]
  >> rw[prune_cons]
  >~ [`sublist _ (_::_)`] >- (
    IF_CASES_TAC
    >- (
      irule rich_listTheory.sublist_cons_include >> first_x_assum irule
      >> fs[SUBSET_DEF] >> metis_tac[])
    >> rewrite_tac[GSYM rich_listTheory.sublist_cons]
    >> first_x_assum irule >> fs[SUBSET_DEF] >> metis_tac[])
  >> drule_all DISJOINT_SUBSET >> simp[]
QED

Theorem slice_axioms:
  ∀need ctxt small. slice need ctxt small ⇒ axexts small = axexts ctxt
Proof
  ho_match_mp_tac slice_ind >> rw[]
  >> Cases_on `u` >> fs[]
QED

Definition agrees_def:
  agrees need (s:sig) (t:sig) ⇔
    (∀n. INL n ∈ need ⇒ FLOOKUP (tysof s) n = FLOOKUP (tysof t) n) ∧
    (∀n. INR n ∈ need ⇒ FLOOKUP (tmsof s) n = FLOOKUP (tmsof t) n)
End

Theorem slice_agrees:
  ∀need ctxt small.
    slice need ctxt small ⇒ agrees need (sigof small) (sigof ctxt)
Proof
  ho_match_mp_tac slice_ind
  >> rw[agrees_def, FLOOKUP_FUNION, introduces_eq, IN_DISJOINT, MEM_MAP,
        FORALL_PROD, EXISTS_PROD]
  >> TOP_CASE_TAC >> imp_res_tac ALOOKUP_MEM >> metis_tac[]
QED

Theorem agrees_type_ok:
  ∀ty. set (type_deps ty) ⊆ need ∧ agrees need s t ⇒
    (type_ok (tysof s) ty ⇔ type_ok (tysof t) ty)
Proof
  ho_match_mp_tac type_induction
  >> rw[type_deps_def, type_ok_def, agrees_def, EVERY_MEM]
  >> fs[SUBSET_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS]
  >> metis_tac[]
QED

Theorem agrees_term_ok:
  ∀tm. set (term_deps tm) ⊆ need ∧ agrees need s t ⇒
    (term_ok s tm ⇔ term_ok t tm)
Proof
  Induct >> rw[term_deps_def, term_ok_def]
  >> imp_res_tac agrees_type_ok >> fs[agrees_def]
  >> metis_tac[term_deps_def, term_ok_def]
QED

Theorem slice_sequent_ok:
  slice (set (sequent_deps h c)) ctxt small ∧ (thyof ctxt,h) |- c ⇒
  EVERY (term_ok (sigof small)) (c::h)
Proof
  strip_tac >> drule_then assume_tac slice_agrees
  >> drule_then assume_tac proves_term_ok
  >> rewrite_tac[EVERY_MEM] >> gen_tac >> strip_tac
  >> rename1 `term_ok _ tm`
  >> `set (term_deps tm) ⊆ set (sequent_deps h c)` by (
    simp[sequent_deps_def, SUBSET_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS]
    >> fs[] >> metis_tac[])
  >> drule_all agrees_term_ok >> fs[EVERY_MEM] >> metis_tac[]
QED

Theorem slice_domains:
  slice need ctxt small ⇒
    FDOM (tysof small) ⊆ FDOM (tysof ctxt) ∧
    FDOM (tmsof small) ⊆ FDOM (tmsof ctxt)
Proof
  strip_tac >> drule_then assume_tac slice_sublist
  >> simp[SUBSET_DEF, MEM_MAP, MEM_FLAT, PULL_EXISTS]
  >> metis_tac[rich_listTheory.sublist_mem]
QED

(* A type definition records its predicate but not the witness used to
   introduce it, and that witness can use symbols absent from the slice. *)
Definition conservative_def:
  conservative ctxt small ⇔
    (∀h c. (thyof ctxt,h) |- c ∧ EVERY (term_ok (sigof small)) (c::h) ⇒
           (thyof small,h) |- c) ∧
    (∀p x. (thyof ctxt,[]) |- Comb p x ∧ CLOSED p ∧ term_ok (sigof small) p ⇒
           ∃y. (thyof small,[]) |- Comb p y)
End

Theorem slice_updates:
  ∀u ctxt. u updates ctxt ⇒
    ∀small need.
      slice (set (update_deps u) ∪ need) ctxt small ∧
      small extends init_ctxt ∧ conservative ctxt small ⇒
      u updates small
Proof
  ho_match_mp_tac updates_ind
  >> rpt conj_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >> drule_then assume_tac slice_domains
  >> drule_then assume_tac slice_agrees
  >> fs[update_deps_def, SUBSET_DEF]
  >> simp[updates_cases]
  >~ [`term_ok _ _`] >- metis_tac[agrees_term_ok, SUBSET_UNION]
  >~ [`_ ∧ type_ok _ _`] >- (
    conj_tac >- metis_tac[]
    >> drule_at Any (GEN_ALL agrees_type_ok)
    >> disch_then (qspec_then `ty` mp_tac) >> simp[])
  >~ [`¬MEM _ (MAP FST (type_list _))`] >- metis_tac[]
  >~ [`∃y. _ |- Comb pred y ∧ _`] >- (
    drule_then assume_tac proves_term_ok
    >> fs[conservative_def, term_ok_def]
    >> `term_ok (sigof small) pred` by metis_tac[agrees_term_ok, SUBSET_UNION]
    >> metis_tac[])
  >> reverse conj_tac >- metis_tac[]
  >> drule_then assume_tac proves_term_ok
  >> drule_then (assume_tac o MATCH_MP theory_ok_sig) proves_theory_ok
  >> `is_std_sig (sigof small)`
    by metis_tac[is_std_sig_extends, init_theory_ok, theory_ok_sig, FST]
  >> fs[conservative_def]
  >> first_x_assum irule >> simp[]
  >> fs[EVERY_MAP, EVERY_MEM, FORALL_PROD, term_ok_equation]
  >> drule_at Any (GEN_ALL agrees_term_ok)
  >> simp[SUBSET_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS, EXISTS_PROD]
  >> strip_tac >> map_every qx_gen_tac [`n`,`tm`] >> strip_tac
  >> first_x_assum (qspec_then `tm` mp_tac)
  >> impl_tac >- metis_tac[]
  >> strip_tac >> reverse conj_asm2_tac >- metis_tac[]
  >> simp[term_ok_def] >> metis_tac[term_ok_type_ok, FST]
QED

Theorem slice_init:
  slice need init_ctxt small ∧ {INL «bool»; INL «fun»; INR «=»} ⊆ need ⇒
  small = init_ctxt
Proof
  simp[init_ctxt_def]
  >> ntac 4 (simp[Once slice_cases, introduces_def])
  >> rw[] >> fs[]
QED

Theorem prune_example[local]:
  let flag = Const «flag» Bool ;
      tag = Tyapp «tag» [] ;
      point = Const «point» tag ;
      ax = NewAxiom (point === point) ;
      def = TypeDefn «unit» (Comb (Equal Bool) flag) «abs» «rep» ;
      one = Tyapp «unit» [] ;
      rep = Const «rep» (Fun one Bool) ;
      keep = [ax; NewConst «point» tag; NewType «tag» 0;
              def; NewConst «flag» Bool] ;
      ctxt = NewConst «tag» Bool :: NewType «flag» 0 ::
             TypeDefn «other» (Comb (Equal Bool) flag) «i» «j» ::
             ConstDef «copy» flag :: keep ++ init_ctxt
  in
    prune (sequent_deps [rep === rep] (Var «p» Bool === Var «p» Bool)) ctxt =
    keep ++ init_ctxt
Proof
  EVAL_TAC
QED

(* The guard for removing subtypes. The choice basis consists of the Boolean
   definitions and HOL Light's universally closed eta and choice axioms. *)

Overload A[local] = ``Tyvar «A»``
Overload B[local] = ``Tyvar «B»``

Definition eta_prop_def:
  eta_prop =
    Forall «t» (Fun A B)
      (Abs (Var «x» A) (Comb (Var «t» (Fun A B)) (Var «x» A)) === Var «t» (Fun A B))
End

Definition select_prop_def:
  select_prop =
    Forall «P» (Fun A Bool) (Forall «x» A
      (Implies (Comb (Var «P» (Fun A Bool)) (Var «x» A))
         (Comb (Var «P» (Fun A Bool)) (Comb (Select A) (Var «P» (Fun A Bool))))))
End

Definition choice_basis_def:
  choice_basis =
    [ConstDef «T» TrueDef; ConstDef «/\\» AndDef; ConstDef «==>» ImpliesDef;
     ConstDef «!» ForallDef; NewConst «@» (Fun (Fun A Bool) A);
     NewAxiom eta_prop; NewAxiom select_prop]
End

Definition ground_type_def:
  ground_type (Tyvar _) = F ∧
  ground_type (Tyapp _ args) = EVERY ground_type args
End

Definition ground_term_def:
  ground_term (Var _ ty) = ground_type ty ∧
  ground_term (Const _ ty) = ground_type ty ∧
  ground_term (Comb f a) = (ground_term f ∧ ground_term a) ∧
  ground_term (Abs v b) = (ground_term v ∧ ground_term b)
End

(* The type parameters of a definition can be recovered from the type of
   the constant. General simultaneous specifications lack this property. *)
Definition supported_def:
  supported (NewAxiom p) = (ground_term p ∨ p = eta_prop ∨ p = select_prop) ∧
  supported (ConstSpec eqs p) =
    (case eqs of [(n,t)] => p = (Var n (typeof t) === t) | _ => F) ∧
  supported _ = T
End

Definition non_subtype_def:
  non_subtype (TypeDefn _ _ _ _) = F ∧
  non_subtype _ = T
End

Definition has_basis_def:
  has_basis ctxt ⇔ EVERY (λu. MEM u ctxt) choice_basis
End

Definition before_subtypes_def:
  before_subtypes [] = [] ∧
  before_subtypes (u::us) =
    if non_subtype u then u :: before_subtypes us else []
End

Definition good_axioms_def:
  good_axioms ctxt ⇔
    EVERY supported ctxt ∧ has_basis (before_subtypes (REVERSE ctxt))
End

Definition may_drop_def:
  may_drop u ⇔ (case u of NewAxiom _ => F | _ => ¬MEM u choice_basis)
End

Theorem ground_type_tyvars:
  ∀ty. ground_type ty ⇔ tyvars ty = []
Proof
  ho_match_mp_tac type_induction >> simp[ground_type_def, tyvars_def]
  >> PURE_REWRITE_TAC [EVERY_MEM, GSYM listTheory.LIST_TO_SET_EQ_EMPTY, EXTENSION]
  >> simp[holSyntaxLibTheory.MEM_FOLDR_LIST_UNION]
  >> metis_tac[]
QED

Theorem ground_term_tvars:
  ∀p. ground_term p ⇔ tvars p = []
Proof
  Induct >> simp[ground_term_def, ground_type_tyvars, tvars_def]
  >> PURE_REWRITE_TAC [GSYM listTheory.LIST_TO_SET_EQ_EMPTY, holSyntaxLibTheory.MEM_LIST_UNION]
  >> simp[]
QED

Theorem before_subtypes_prefix:
  ∀xs. ¬EVERY non_subtype xs ⇒
    before_subtypes (xs ++ ys) = before_subtypes xs
Proof
  Induct >> simp[before_subtypes_def] >> gen_tac >> IF_CASES_TAC >> simp[]
QED

Theorem before_subtypes_mem:
  ∀xs. MEM u (before_subtypes xs) ⇒ MEM u xs
Proof
  Induct >> simp[before_subtypes_def] >> gen_tac >> IF_CASES_TAC >> simp[]
  >> metis_tac[]
QED

Theorem good_axioms_suffix:
  good_axioms ctxt ∧ ctxt extends us ∧ ¬EVERY non_subtype us ⇒
  EVERY supported us ∧ has_basis us
Proof
  strip_tac
  >> `∃xs. ctxt = xs ++ us` by (
    irule (BETA_RULE (Q.SPEC `λc. ∃xs. c = xs ++ us` extends_ind))
    >> reverse conj_tac >- (first_assum $ irule_at Any >> qexists_tac `[]` >> simp[])
    >> simp[PULL_EXISTS] >> rpt strip_tac >> qexists_tac `upd::xs` >> simp[])
  >> gvs[good_axioms_def, has_basis_def, before_subtypes_prefix]
  >> fs[EVERY_MEM, EXISTS_MEM, REVERSE_APPEND]
  >> rpt strip_tac
  >> qpat_x_assum `∀u. MEM u choice_basis ⇒ _` (drule_then mp_tac)
  >> qmatch_goalsub_abbrev_tac `REVERSE us ++ more`
  >> mp_tac (Q.INST [`ys` |-> `more`] (Q.SPEC `REVERSE us` before_subtypes_prefix))
  >> impl_tac >- (simp[EXISTS_MEM] >> metis_tac[])
  >> disch_then SUBST1_TAC >> strip_tac >> drule before_subtypes_mem >> simp[]
QED

Theorem good_axioms_example[local]:
  let b = Var «b» Bool ;
      d = TypeDefn «unit» (Abs b b) «abs» «rep» ;
      base = REVERSE choice_basis ++ init_ctxt in
    good_axioms (d::base) ∧ ¬good_axioms (base ++ [d]) ∧
    ¬good_axioms (NewAxiom (Var «x» A === Var «x» A)::d::base) ∧
    has_basis (prune (sequent_deps [] True) (d::base))
Proof
  EVAL_TAC
QED

Theorem update_submaps:
  u updates ctxt ⇒
  tysof ctxt ⊑ tysof (u::ctxt) ∧ tmsof ctxt ⊑ tmsof (u::ctxt)
Proof
  strip_tac >> drule updates_DISJOINT >> simp[SUBMAP_FUNION_ID]
QED

(* Updates that can be removed whatever the axioms are. *)
Definition simple_drop_def:
  simple_drop (NewType _ _) = T ∧
  simple_drop (NewConst _ _) = T ∧
  simple_drop (ConstSpec _ _) = T ∧
  simple_drop _ = F
End

(* Context pairs built together from the initial theory. A retained update
   must be legal in both contexts. *)
Inductive aligned:
[~init:]
  aligned allow init_ctxt init_ctxt
[~keep:]
  aligned allow ctxt small ∧ u updates ctxt ∧ u updates small ⇒
  aligned allow (u::ctxt) (u::small)
[~drop:]
  aligned allow ctxt small ∧ u updates ctxt ∧ allow u ⇒
  aligned allow (u::ctxt) small
End

Theorem updates_extends:
  u updates ctxt ⇒ (u::ctxt) extends ctxt
Proof
  rw[extends_def] >> irule RTC_SINGLE >> simp[]
QED

Theorem aligned_extends:
  ∀allow ctxt small. aligned allow ctxt small ⇒
    ctxt extends init_ctxt ∧ small extends init_ctxt
Proof
  gen_tac >> ho_match_mp_tac aligned_ind
  >> simp[extends_def] >> rpt strip_tac
  >> simp[Once RTC_CASES1] >> metis_tac[]
QED

Theorem submap_prefix:
  s ⊑ t ⇒ p ⊌ s ⊑ p ⊌ t
Proof
  simp[SUBMAP_FLOOKUP_EQN, FLOOKUP_FUNION] >> rpt gen_tac >> strip_tac
  >> rpt gen_tac >> CASE_TAC >> simp[]
QED

Theorem aligned_sub:
  ∀allow ctxt small. aligned allow ctxt small ⇒
    tmsof small ⊑ tmsof ctxt ∧ tysof small ⊑ tysof ctxt
Proof
  gen_tac >> ho_match_mp_tac aligned_ind
  >> conj_tac >- simp[]
  >> conj_tac >- simp[submap_prefix]
  >> rpt strip_tac >> drule_then strip_assume_tac update_submaps
  >> metis_tac[SUBMAP_TRANS]
QED

Theorem aligned_without_subtypes:
  ∀ctxt small. aligned may_drop ctxt small ⇒
    EVERY non_subtype ctxt ⇒ aligned simple_drop ctxt small
Proof
  ho_match_mp_tac aligned_ind >> simp[aligned_init] >> rpt strip_tac
  >- metis_tac[aligned_keep]
  >> irule aligned_drop >> simp[] >> Cases_on `u`
  >> fs[non_subtype_def, may_drop_def, simple_drop_def]
QED

Definition protected_count_def:
  protected_count allow [] = 0 ∧
  protected_count allow (u::us) =
    if allow u then protected_count allow us else SUC (protected_count allow us)
End

Theorem protected_count_prune:
  ∀ctxt needed. protected_count allow (prune needed ctxt) ≤ protected_count allow ctxt
Proof
  Induct >> simp[prune_def, protected_count_def]
  >> gen_tac >> gen_tac >> IF_CASES_TAC
  >> simp[protected_count_def] >> IF_CASES_TAC >> simp[]
  >> first_x_assum (qspec_then `needed` mp_tac) >> decide_tac
QED

Definition safe_drops_def:
  safe_drops allow ctxt ⇔
    ∀full small. ctxt extends full ∧ aligned allow full small ⇒ conservative full small
End

Theorem protected_prune:
  ∀ctxt needed.
    ctxt extends init_ctxt ∧ safe_drops allow ctxt ∧
    {INL «bool»; INL «fun»; INR «=»} ⊆ set needed ∧
    protected_count allow (prune needed ctxt) = protected_count allow ctxt ⇒
    aligned allow ctxt (prune needed ctxt)
Proof
  Induct >- simp[extends_def, Once RTC_CASES1, init_ctxt_def]
  >> map_every qx_gen_tac [`u`,`needed`] >> strip_tac
  >> Cases_on `u::ctxt = init_ctxt`
  >- metis_tac[prune_slice, slice_init, aligned_init]
  >> qpat_x_assum `_ extends _` (mp_tac o REWRITE_RULE [extends_def])
  >> simp[Once RTC_CASES1] >> simp[GSYM extends_def] >> strip_tac
  >> `(u::ctxt) extends ctxt` by simp[updates_extends]
  >> `safe_drops allow ctxt` by (fs[safe_drops_def] >> metis_tac[extends_trans])
  >> fs[prune_cons] >> IF_CASES_TAC
  >- (
    Cases_on `allow u` >> gs[protected_count_def, aligned_drop]
    >> mp_tac (Q.SPECL [`ctxt`,`needed`] protected_count_prune)
    >> simp[])
  >> `aligned allow ctxt (prune (update_deps u ++ needed) ctxt)` by (
    first_x_assum irule >> Cases_on `allow u` >> gs[protected_count_def])
  >> irule aligned_keep >> simp[]
  >> drule_then strip_assume_tac aligned_extends
  >> `conservative ctxt (prune (update_deps u ++ needed) ctxt)`
    by (fs[safe_drops_def] >> metis_tac[])
  >> drule slice_updates
  >> disch_then (qspecl_then [`prune (update_deps u ++ needed) ctxt`,`set needed`] irule)
  >> mp_tac (Q.SPECL [`ctxt`,`update_deps u ++ needed`] prune_slice) >> simp[]
QED

Theorem prune_when_safe:
  safe_drops allow ctxt ∧ ctxt extends init_ctxt ∧ (thyof ctxt,h) |- c ∧
  protected_count allow (prune (sequent_deps h c) ctxt) = protected_count allow ctxt ⇒
  let small = prune (sequent_deps h c) ctxt in
    small extends init_ctxt ∧ (thyof small,h) |- c
Proof
  strip_tac >> simp[LET_THM]
  >> `aligned allow ctxt (prune (sequent_deps h c) ctxt)`
    by (irule protected_prune >> simp[sequent_deps_def])
  >> drule_then strip_assume_tac aligned_extends
  >> qspecl_then [`ctxt`,`sequent_deps h c`] assume_tac prune_slice
  >> drule_all_then assume_tac slice_sequent_ok
  >> `ctxt extends ctxt` by simp[extends_def]
  >> fs[safe_drops_def, conservative_def] >> metis_tac[]
QED

Definition print_context_def:
  print_context ctxt h c =
    let small = prune (sequent_deps h c) ctxt in
      if protected_count simple_drop small = protected_count simple_drop ctxt ∨
         (good_axioms ctxt ∧ protected_count may_drop small = protected_count may_drop ctxt)
      then small else ctxt
End

Theorem print_context_example[local]:
  let a = Var «a» (Tyapp «unit» []) ;
      d = TypeDefn «unit» (Comb (Equal Bool) True) «abs» «rep» ;
      base = REVERSE choice_basis ++ init_ctxt ;
      ctxt = d::base ;
      bad = NewAxiom (Var «x» (Tyvar «A») === Var «x» (Tyvar «A»)) :: ctxt
  in print_context ctxt [] True = base ∧
     print_context ctxt [] (a === a) = ctxt ∧
     print_context bad [] True = bad
Proof
  EVAL_TAC
QED
