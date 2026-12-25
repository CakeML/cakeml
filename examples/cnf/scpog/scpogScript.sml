(*
  Defines the syntax and semantics of SCPOG over the CNF semantics of
  ccnf, and the projected problem it represents
*)
Theory scpog
Ancestors
  misc cnf ccnf dimacs mlvector
Libs
  preamble

Definition match_lit_def:
  match_lit l b =
  if l > 0i then b else ¬b
End

(* The shared literal semantics phrased with match_lit *)
Theorem satisfies_ilit_match_lit:
  l ≠ 0 ⇒
  (satisfies_ilit w l ⇔ match_lit l (w (var_ilit l)))
Proof
  rw[satisfies_ilit_ABS,match_lit_def,var_ilit_def]
QED

(* This is the raw type for SCPOG nodes *)
Datatype:
  scpn =
  | Pro (int vector)
  | Sum (int vector)
  | Sko (int vector)
End

(* An SCPOG is represented by an indexed list of nodes, where
  the index num is the node's "name" *)
Type scp = ``:(num # scpn) list``

(* Basic syntactic well-formedness condition for an SCP
  is defined wrt three sets:
  D - data variables
  Y - forget variables
  E - extension variables

  1. Pro/Sum nodes must point down the list (positively)
    or point to data literals.

  2. Names of each node must be extension variables

  3. Forget literals occur only in the Skolem nodes
*)
Definition is_data_ext_lit_def:
  is_data_ext_lit D ls l ⇔
    var_ilit l ∈ D ∨
    var_ilit l ∈ set (MAP FST ls) ∧ l > 0
End

Definition dir_scp_def:
  (dir_scp D Y E [] = T) ∧
  (dir_scp D Y E ((v,n)::ns) =
    (v ∈ E ∧
    dir_scp D Y E ns ∧
    case n of
      Pro (Vector ls) =>
        EVERY (is_data_ext_lit D ns) ls
    | Sum (Vector ls) =>
        EVERY (is_data_ext_lit D ns) ls
    | Sko (Vector ls) => EVERY (λl. var_ilit l ∈ Y) ls))
End

(* Well-formedness of a circuit with root r for the input variables 1 to nv, of
  which D are the data variables: the root is a data literal or an unnegated
  node, Skolem nodes are over the other input variables, and the nodes have
  distinct names that are not input variables *)
Definition wf_scp_def:
  wf_scp nv D r ns ⇔
    is_data_ext_lit D ns r ∧
    dir_scp D (count (nv + 1) DELETE 0 DIFF D) (set (MAP FST ns)) ns ∧
    ALL_DISTINCT (MAP FST ns) ∧
    DISJOINT (count (nv + 1)) (set (MAP FST ns))
End

(*
  The semantics of an SCPOG is defined recursively from a root node.
  The flag "sko" controls whether the Skolem literals are in play or not.
*)
Definition sat_scp_def:
  (sat_scp sko (r:int) [] w = satisfies_ilit w r) ∧
  (sat_scp sko r ((v,n)::ns) w =
    if v = var_ilit r then
      match_lit r
        (case n of
          Pro (Vector ls) => EVERY (λi. sat_scp sko i ns w) ls
        | Sum (Vector ls) => EXISTS (λi. sat_scp sko i ns w) ls
        | Sko (Vector ls) =>
          (sko ⇒ EVERY (λi. sat_scp sko i ns w) ls)
        )
    else
      sat_scp sko r ns w)
End

Definition vars_scp_def:
  (vars_scp sko (r:int) [] = {var_ilit r}) ∧
  (vars_scp sko (r:int) ((v,n)::ns) =
    if v = var_ilit r then
      (case n of
        Pro (Vector ls) =>
          BIGUNION (IMAGE (λi. vars_scp sko i ns) (set ls))
      | Sum (Vector ls) =>
          BIGUNION (IMAGE (λi. vars_scp sko i ns) (set ls))
      | Sko (Vector ls) =>
        (if sko then
          BIGUNION (IMAGE (λi. vars_scp sko i ns) (set ls))
        else {}))
    else
      vars_scp sko r ns)
End

Definition all_disjoint_def:
  all_disjoint ls ⇔
  (∀i j.
    i < LENGTH ls ∧ j < LENGTH ls ∧ i ≠ j ⇒
    DISJOINT (EL i ls) (EL j ls))
End

(* We will define partitioning separately for products and sums and both
  controlled by a flag determining whether Skolem nodes are in play. *)

(* Decomposable products *)
Definition decomposable_scp_def:
  (decomposable_scp sko (r:int) [] = T) ∧
  (decomposable_scp sko (r:int) ((v,n)::ns) =
    if v = var_ilit r then
      (case n of
        Pro (Vector ls) =>
          all_disjoint (MAP (λi. vars_scp sko i ns) ls) ∧
          EVERY (λi. decomposable_scp sko i ns) ls
      | Sum (Vector ls) =>
          EVERY (λi. decomposable_scp sko i ns) ls
      | Sko (Vector ls) =>
          sko ⇒
            all_disjoint (MAP (λi. vars_scp sko i ns) ls) ∧
            EVERY (λi. decomposable_scp sko i ns) ls
      )
    else
      decomposable_scp sko r ns
  )
End

(* Deterministic sums *)
Definition deterministic_scp_def:
  (deterministic_scp sko (r:int) [] = T) ∧
  (deterministic_scp sko (r:int) ((v,n)::ns) =
    if v = var_ilit r then
      (case n of
        Pro (Vector ls) =>
          EVERY (λi. deterministic_scp sko i ns) ls
      | Sum (Vector ls) =>
          all_disjoint (MAP (λi. sat_scp sko i ns) ls) ∧
          EVERY (λi. deterministic_scp sko i ns) ls
      | Sko (Vector ls) =>
          (sko ⇒ EVERY (λi. deterministic_scp sko i ns) ls))
    else
      deterministic_scp sko r ns
  )
End

Theorem vars_scp_F_to_T:
  ∀ns r.
  vars_scp F r ns ⊆
  vars_scp T r ns
Proof
  Induct
  >-
    rw[vars_scp_def]>>
  Cases>>
  rw[vars_scp_def]>>
  ntac 2 TOP_CASE_TAC>>
  gvs[SUBSET_DEF]>>
  metis_tac[]
QED

Theorem all_disjoint_CONS:
  all_disjoint (x::ys) ⇔
  ((∀y. MEM y ys ⇒ DISJOINT x y) ∧
  all_disjoint ys)
Proof
  rw[all_disjoint_def]>>eq_tac>>rw[]
  >- (
    gvs[MEM_EL]>>
    first_x_assum(qspecl_then[`0`,`SUC n`] mp_tac)>>
    simp[])
  >- (
    first_x_assum(qspecl_then[`SUC i`,`SUC j`] mp_tac)>>
    simp[])>>
  rw[EL_CONS_IF]>>gvs[]
  >- (
    first_x_assum match_mp_tac>>
    simp[MEM_EL]>>
    Cases_on`j`>>fs[]>>
    metis_tac[])
  >- (
    simp[Once DISJOINT_SYM]>>
    first_x_assum match_mp_tac>>
    simp[MEM_EL]>>
    Cases_on`i`>>fs[]>>
    metis_tac[]) >>
  first_x_assum match_mp_tac>>
  simp[]>>
  Cases_on`i`>>Cases_on`j`>>gvs[]
QED

Theorem all_disjoint_SUBSET:
  LIST_REL (λx y. y ⊆ x) xs ys ∧
  all_disjoint xs ⇒
  all_disjoint ys
Proof
  rw[all_disjoint_def,LIST_REL_EL_EQN]>>
  metis_tac[DISJOINT_SYM,DISJOINT_SUBSET]
QED

(* Skolem decomposable implies non-Skolem decomposable but not vice-versa *)
Theorem decomposable_scp_T_to_F:
  ∀ns r.
  decomposable_scp T r ns ⇒
  decomposable_scp F r ns
Proof
  Induct
  >-
    rw[decomposable_scp_def]>>
  Cases>>
  rw[decomposable_scp_def]>>
  gvs[AllCasePreds(),EVERY_MEM]>>
  drule_at Any all_disjoint_SUBSET>>
  disch_then irule>>
  simp[EVERY2_MAP,LIST_REL_EL_EQN]>>
  simp[vars_scp_F_to_T]
QED

Theorem deterministic_scp_ALOOKUP_NONE:
  ∀ns.
  ALOOKUP ns (var_ilit n) = NONE ⇒
  deterministic_scp sko n ns
Proof
  Induct>-rw[deterministic_scp_def]>>
  Cases>>rw[deterministic_scp_def]
QED

Theorem dir_scp_MAP_FST:
  ∀D Y E ns.
  dir_scp D Y E ns ⇒
  set (MAP FST ns) ⊆ E
Proof
  ho_match_mp_tac dir_scp_ind>>
  rw[dir_scp_def]
QED

Theorem dir_scp_more_E[simp]:
  ∀ns.
  dir_scp D Y E ns ⇒
  dir_scp D Y (x INSERT E) ns
Proof
  Induct>-rw[dir_scp_def]>>
  Cases>>rw[dir_scp_def]
QED

Theorem is_data_ext_lit_more_ls[simp]:
  is_data_ext_lit D ls l ⇒
  is_data_ext_lit D (n::ls) l
Proof
  rw[is_data_ext_lit_def]>>
  metis_tac[]
QED

Definition agree_on_def:
  agree_on D w w' ⇔
  ∀x. x ∈ D ⇒ w x = w' x
End

Theorem agree_on_refl[simp]:
  agree_on D X X
Proof
  rw[agree_on_def]
QED

Theorem agree_on_sat_scp_F:
  agree_on D w w' ⇒
  ∀ns r.
  is_data_ext_lit D ns r ∧
  dir_scp D Y E ns ⇒
  (sat_scp F r ns w ⇔ sat_scp F r ns w')
Proof
  strip_tac>>
  Induct>>rw[sat_scp_def]
  >- (
    gvs[is_data_ext_lit_def,agree_on_def]>>
    irule satisfies_ilit_eq>>
    simp[])>>
  Cases_on`h`>>
  gvs[dir_scp_def]>>
  reverse (rw[sat_scp_def])
  >- (
    first_x_assum match_mp_tac>>
    gvs[is_data_ext_lit_def,dir_scp_def])>>
  ntac 2 TOP_CASE_TAC>>gvs[]>>
  AP_TERM_TAC>>
  gvs[EVERY_MEM,EXISTS_MEM]>>
  metis_tac[]
QED

Theorem agree_on_sat_scp_T_to_F:
  D ∩ E = {} ⇒
  ∀ns r w.
  is_data_ext_lit D ns r ∧
  dir_scp D Y E ns ∧
  sat_scp T r ns w ⇒
  sat_scp F r ns w
Proof
  strip_tac>>
  Induct
  >- (
    rw[sat_scp_def]>>
    metis_tac[agree_on_refl])>>
  Cases>>
  rw[]>>
  reverse(gvs[sat_scp_def,AllCasePreds(),SF DNF_ss])
  >- (
    first_x_assum (irule_at Any)>>
    gvs[dir_scp_def,is_data_ext_lit_def] )>>
  rename1`match_lit rr`>>
  `rr > 0` by (
    gvs[dir_scp_def,is_data_ext_lit_def,EXTENSION]>>
    metis_tac[])>>
  gvs[match_lit_def,dir_scp_def,EVERY_MEM,EXISTS_MEM]>>
  metis_tac[]
QED

Theorem agree_on_SUBSET:
  agree_on s w w' ∧
  t ⊆ s ⇒
  agree_on t w w'
Proof
  rw[agree_on_def,SUBSET_DEF]
QED

Theorem sat_scp_vars_scp:
  ∀sko r ns w w'.
  agree_on (vars_scp sko r ns) w w' ⇒
  (sat_scp sko r ns w ⇔ sat_scp sko r ns w')
Proof
  ho_match_mp_tac sat_scp_ind>>
  rw[sat_scp_def,vars_scp_def]
  >- (
    gvs[agree_on_def]>>
    irule satisfies_ilit_eq>>
    simp[])>>
  ntac 2 TOP_CASE_TAC>>gvs[PULL_FORALL,AND_IMP_INTRO]
  >- (
    AP_TERM_TAC>>
    match_mp_tac EVERY_CONG>>
    rw[]>>
    first_x_assum match_mp_tac>>gvs[]>>
    irule agree_on_SUBSET>>
    first_x_assum (irule_at Any)>>
    simp[SUBSET_DEF]>>
    metis_tac[])
  >- (
    AP_TERM_TAC>>
    match_mp_tac EXISTS_CONG>>
    rw[]>>
    first_x_assum match_mp_tac>>gvs[]>>
    irule agree_on_SUBSET>>
    first_x_assum (irule_at Any)>>
    simp[]>>
    match_mp_tac SUBSET_BIGUNION_I>>
    simp[]>>metis_tac[])
  >- (
    Cases_on`sko`>>gvs[]>>
    AP_TERM_TAC>>
    match_mp_tac EVERY_CONG>>
    rw[]>>
    first_x_assum match_mp_tac>>gvs[]>>
    irule agree_on_SUBSET>>
    first_x_assum (irule_at Any)>>
    simp[SUBSET_DEF]>>
    metis_tac[])
QED

Theorem sat_scp_ALOOKUP_NONE:
  ∀ns.
  ALOOKUP ns (var_ilit n) = NONE ⇒
  (sat_scp sko n ns w ⇔ satisfies_ilit w n)
Proof
  Induct>-rw[sat_scp_def]>>
  Cases>>
  rw[sat_scp_def]
QED

(* quantifier alternation *)
Theorem agree_on_list_sat_scp_alternate:
  ∀ls.
  all_disjoint (MAP (λi. vars_scp sko i ns) ls) ∧
  (∀x. MEM x ls ⇒
    ∃w'. agree_on D w w' ∧ sat_scp sko x ns w') ⇒
  ∃w'.
    agree_on D w w' ∧
    (EVERY (λx. sat_scp sko x ns w') ls)
Proof
  Induct>>rw[EVERY_MEM]
  >-
    metis_tac[agree_on_refl]>>
  gvs[SF DNF_ss,all_disjoint_CONS,EVERY_MEM]>>
  rename1`sat_scp sko h ns w'`>>
  rename1`∀x. MEM x ls ⇒ sat_scp sko x ns w''`>>
  qabbrev_tac` ww =
    λx.
      if x ∈ D then w x
      else if x ∈ vars_scp sko h ns then w' x
      else w'' x`>>
  qexists_tac`ww`>>
  rw[]
  >- simp[agree_on_def,Abbr`ww`]
  >- (
    `agree_on (vars_scp sko h ns) w' ww` by (
      gvs[agree_on_def]>>rw[Abbr`ww`])>>
    metis_tac[sat_scp_vars_scp])
  >- (
    rename1`MEM x ls`>>
    `agree_on (vars_scp sko x ns) w'' ww` by (
      gvs[agree_on_def]>>rw[Abbr`ww`]>>
      gvs[MEM_MAP,SF DNF_ss]>>
      gvs[DISJOINT_DEF,EXTENSION]>>
      metis_tac[]
    )>>
    metis_tac[sat_scp_vars_scp]
  )
QED

Theorem agree_on_sat_scp_F_to_T:
  D ∩ E = {} ∧ D ∩ Y = {} ∧ Y ∩ E = {} ∧ 0 ∉ Y ⇒
  ∀ns r w.
  is_data_ext_lit D ns r ∧
  dir_scp D Y E ns ∧
  decomposable_scp T r ns ∧
  sat_scp F r ns w ⇒
  ∃w'. agree_on D w w' ∧ sat_scp T r ns w'
Proof
  strip_tac>>
  Induct
  >- (
    rw[sat_scp_def]>>
    metis_tac[agree_on_refl])>>
  Cases>>
  rw[]>>
  reverse(gvs[sat_scp_def,AllCasePreds(),SF DNF_ss])
  >- (
    first_x_assum (irule_at Any)>>
    gvs[dir_scp_def,is_data_ext_lit_def,decomposable_scp_def])>>
  rename1`match_lit rr`>>
  `rr > 0` by (
    gvs[dir_scp_def,is_data_ext_lit_def,EXTENSION]>>
    metis_tac[])>>
  gvs[match_lit_def,dir_scp_def,decomposable_scp_def]
  >- (
    `∀x. MEM x ls ⇒
     ∃w'.
       agree_on D w w' ∧ sat_scp T x ns w'` by gvs[EVERY_MEM]>>
    match_mp_tac agree_on_list_sat_scp_alternate>>
    simp[])
  >- (
    gvs[EXISTS_MEM,EVERY_MEM]>>
    first_x_assum drule>>
    strip_tac>>
    first_x_assum drule_all>>
    metis_tac[])
  >- (
    rename1`EVERY _ ls`>>
    `∀x. MEM x ls ⇒
     ∃w'.
       agree_on D w w' ∧ sat_scp T x ns w'` by (
      rw[]>>
      gvs[EVERY_MEM]>>
      last_x_assum drule>>
      strip_tac>>
      rename1`MEM yy ls`>>
      qexists_tac`λy. if y = var_ilit yy then yy > 0 else w y`>>
      CONJ_TAC >- (
         rw[agree_on_def] >>
         `y ∉ Y` by (gvs[EXTENSION]>>metis_tac[])>>
         IF_CASES_TAC>> gvs[])>>
      DEP_REWRITE_TAC[sat_scp_ALOOKUP_NONE]>>
      `yy ≠ 0` by (strip_tac>>gvs[var_ilit_def])>>
      simp[satisfies_ilit_match_lit,match_lit_def]>>
      simp[ALOOKUP_NONE]>>
      drule dir_scp_MAP_FST>>
      gvs[EXTENSION,SUBSET_DEF,MEM_MAP]>>
      metis_tac[])>>
    match_mp_tac agree_on_list_sat_scp_alternate>>
    simp[]
  )
QED

(* Non-Skolem deterministic implies Skolem deterministic but not vice-versa*)
Theorem deterministic_scp_F_to_T:
  D ∩ E = {} ∧ Y ∩ E = {} ⇒
  ∀ns r.
  is_data_ext_lit D ns r ∧
  dir_scp D Y E ns ∧
  deterministic_scp F r ns ⇒
  deterministic_scp T r ns
Proof
  strip_tac>>
  Induct
  >-
    rw[deterministic_scp_def]>>
  Cases>>
  rw[]>>
  gvs[deterministic_scp_def]>>
  reverse (rw[])>>gvs[]
  >- (
    first_x_assum irule>>
    gvs[is_data_ext_lit_def,dir_scp_def])>>
  gvs[AllCasePreds(),EVERY_MEM,dir_scp_def,EVERY_MEM]
  >- (
    drule_at Any all_disjoint_SUBSET>>
    disch_then irule>>
    simp[LIST_REL_EL_EQN,EL_MAP,SUBSET_DEF]>>
    rw[IN_DEF]>>
    irule agree_on_sat_scp_T_to_F>>
    simp[]>>
    first_x_assum (irule_at Any)>>
    first_x_assum (irule_at Any)>>
    simp[MEM_EL]>>
    metis_tac[])
  >- (
    rw[]>>irule deterministic_scp_ALOOKUP_NONE>>
    simp[ALOOKUP_NONE]>>
    drule dir_scp_MAP_FST>>
    rw[]>>
    last_x_assum drule>>
    gvs[EXTENSION,SUBSET_DEF,MEM_MAP]>>
    metis_tac[])
QED

Theorem vars_scp_SUBSET:
  ∀ns r.
  dir_scp D Y E ns ∧
  (var_ilit r ∈ D ∪ Y ∨ MEM (var_ilit r) (MAP FST ns)) ⇒
  vars_scp T r ns ⊆ D ∪ Y
Proof
  Induct
  >- (rw[vars_scp_def]>>gvs[])>>
  Cases>>
  rw[]>>
  gvs[vars_scp_def,dir_scp_def]>>
  rw[]>>
  gvs[]>>
  ntac 2 TOP_CASE_TAC>>
  gvs[EVERY_MEM,is_data_ext_lit_def,BIGUNION_SUBSET,PULL_EXISTS]>>
  metis_tac[IN_UNION]
QED

(* Without its Skolem nodes, a circuit has only data variables *)
Theorem vars_scp_F_SUBSET:
  ∀ns r.
  dir_scp D Y E ns ∧
  is_data_ext_lit D ns r ⇒
  vars_scp F r ns ⊆ D
Proof
  Induct
  >- rw[vars_scp_def,is_data_ext_lit_def]>>
  Cases>>
  rename1`(v,n)::ns`>>
  rw[]>>
  gvs[dir_scp_def]>>
  reverse (rw[vars_scp_def])
  >- gvs[is_data_ext_lit_def]>>
  ntac 2 TOP_CASE_TAC>>
  gvs[EVERY_MEM,BIGUNION_SUBSET,PULL_EXISTS]
QED

Theorem all_disjoint_FILTER:
  ∀ls.
  (∀x. LENGTH (FILTER (λi. x ∈ f i) ls) ≤ 1) ⇒
  all_disjoint (MAP f ls)
Proof
  Induct
  >- rw[all_disjoint_def]>>
  rw[all_disjoint_CONS,MEM_MAP]
  >- (
    rw[DISJOINT_ALT]>>
    strip_tac>>
    first_x_assum(qspec_then`x` mp_tac)>>
    simp[DECIDE``1 ≤ n ⇔ n ≠ 0n``,FILTER_EQ_NIL,EXISTS_MEM]>>
    metis_tac[])>>
  first_x_assum irule>>
  rw[]>>
  first_x_assum(qspec_then`x` mp_tac)>>
  rw[]
QED
