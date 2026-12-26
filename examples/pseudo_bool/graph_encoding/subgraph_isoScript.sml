(*
  Formalization of the subgraph isomorphism encoder (non-induced)
*)
Theory subgraph_iso
Ancestors
  graph_basic pbc pbc_normalise count_stmt count_stmt_enc
Libs
  preamble

Definition has_subgraph_iso_def:
  has_subgraph_iso ((vp,ep):graph) ((vt,et):graph) ⇔
  ∃f.
    INJ f (count vp) (count vt) ∧
    (∀a b. is_edge ep a b ⇒ is_edge et (f a) (f b))
End

(* The subgraph isomorphisms, each represented by its graph on the pattern vertices *)
Definition subgraph_isos_def:
  subgraph_isos ((vp,ep):graph) ((vt,et):graph) =
  { IMAGE (λa. (a, f a)) (count vp) | f |
      INJ f (count vp) (count vt) ∧
      ∀a b. is_edge ep a b ⇒ is_edge et (f a) (f b) }
End

Theorem has_subgraph_iso_subgraph_isos:
  has_subgraph_iso gp gt ⇔ subgraph_isos gp gt ≠ {}
Proof
  PairCases_on`gp`>>PairCases_on`gt`>>
  simp[has_subgraph_iso_def,subgraph_isos_def,GSYM MEMBER_NOT_EMPTY]
QED

(* tuple (p,t) represents variable x_{p,t} *)
Type map_var = ``:num # num``

(* For a in vp, vp is mapped to exactly 1 target in vt *)
Definition has_mapping_al1_def:
  has_mapping_al1 (a:num) vt =
  ((«al1» ^ toString a)
  ,(PGe, (GENLIST (λv. (1, Pos (a,v))) vt), 1):map_var pbc)
End

Definition has_mapping_am1_def:
  has_mapping_am1 (a:num) vt =
  ((«am1» ^ toString a)
  ,(PLe, (GENLIST (λv. (1, Pos (a,v))) vt), 1):map_var pbc)
End

Definition one_one_def:
  one_one u vp =
  ((«inj» ^ toString u)
  ,(PGe, GENLIST (λb. (1, Neg (b,u))) vp, &vp-1): map_var pbc)
End

Definition edge_map_def:
  edge_map (a:num,b:num) (u:num) et =
  (
  concat [«adj»; toString a; «_»; toString u; «_»; toString b]
  ,(PGe,
    (1,Neg (a,u)) ::
      MAP (λv. (1,Pos (b,v))) (neighbours et u),
    1): map_var pbc)
End

Definition all_has_mapping_def:
  all_has_mapping vp vt =
  GENLIST (λa. has_mapping_al1 a vt) vp ++
  GENLIST (λa. has_mapping_am1 a vt) vp
End

Definition all_one_one_def:
  all_one_one vp vt =
  GENLIST (λu. one_one u vp) vt
End

Definition all_edge_map_def:
  all_edge_map (vp,ep) (vt,et) =
  FLAT
  (FLAT (GENLIST (λu.
    (GENLIST (λa.
      MAP (λb. edge_map (a,b) u et) (neighbours ep a)) vp)) vt))
End

Definition encode_def:
  encode (vp,ep) (vt,et) =
  all_has_mapping vp vt ++
  all_one_one vp vt ++
  all_edge_map (vp,ep) (vt,et)
End

Theorem iSUM_zero:
  (∀x. MEM x ls ⇒ x ≥ 0) ⇒
  iSUM ls ≥ 0
Proof
  Induct_on`ls`>> rw[iSUM_def]>>
  fs[]>>
  first_x_assum(qspec_then`h` assume_tac)>>
  fs[]>>
  intLib.ARITH_TAC
QED

Theorem b2i_eq_1[simp]:
  b2i b = 1 ⇔ b
Proof
  Cases_on`b`>>fs[]
QED

Theorem b2i_eq_0[simp]:
  b2i b = 0 ⇔ ¬b
Proof
  Cases_on`b`>>fs[]
QED

Theorem b2i_geq_zero[simp]:
  b2i b ≥ 0
Proof
  Cases_on`b`>>simp[]
QED

Theorem b2i_iSUM_eq_0:
  (∀x. MEM x ls ⇒ ∃y. x = b2i y) ⇒
  (iSUM ls = 0 ⇔
  ∀j. j < LENGTH ls ⇒ EL j ls = 0)
Proof
  Induct_on`ls`>>rw[iSUM_def]>>fs[]>>
  first_assum(qspec_then`h` assume_tac)>>fs[]>>
  Cases_on`y`>>fs[]
  >- (
    `iSUM ls ≥ 0` by (
      match_mp_tac iSUM_zero>>
      rw[]>>res_tac>>
      rw[])>>
    rw[EQ_IMP_THM]
    >- (
      last_x_assum kall_tac>>
      intLib.COOPER_TAC)>>
    pop_assum(qspec_then`0` mp_tac)>>simp[])
  >>
  rw[EQ_IMP_THM]
  >-
    (Cases_on`j`>>fs[])>>
  first_x_assum (qspec_then`SUC j` mp_tac)>>fs[]
QED

Theorem iSUM_eq_1:
  (∀x. MEM x ls ⇒ ∃y. x = b2i y) ⇒
  (iSUM ls = 1 ⇔
  ∃i. i < LENGTH ls ∧ EL i ls  = 1 ∧
  ∀j. i ≠ j ∧ j < LENGTH ls ⇒ EL j ls = 0)
Proof
  Induct_on`ls`>>rw[iSUM_def]>>fs[]>>
  first_assum(qspec_then`h` assume_tac)>>fs[]>>
  Cases_on`y`>>fs[]>>
  simp[]
  >-(
    DEP_REWRITE_TAC[b2i_iSUM_eq_0]>>
    CONJ_TAC >- metis_tac[]>>
    rw[EQ_IMP_THM]
    >- (
      qexists_tac`0`>>rw[]>>
      Cases_on`j`>>fs[])>>
    `i = 0` by
      (CCONTR_TAC>>
      first_x_assum drule>>fs[])>>
    first_x_assum(qspec_then`SUC j` assume_tac)>>rfs[]>>
    Cases_on`i`>>fs[])
  >>
  rw[EQ_IMP_THM]
  >- (
    qexists_tac`SUC i`>>rw[]>>
    Cases_on`j`>>fs[])>>
  Cases_on`i`>>fs[]>>
  qexists_tac`n`>>rw[]>>
  first_x_assum(qspec_then`SUC j` assume_tac)>>fs[]
QED

Theorem iSUM_sub_b2i_geq_0:
  (∀x. MEM x ls ⇒ ∃y. x = 1 - b2i y) ⇒
  iSUM ls ≤ &(LENGTH ls)
Proof
  Induct_on`ls`>>fs[iSUM_def]>>rw[]>>
  first_assum(qspec_then`h` assume_tac)>>fs[]>>
  Cases_on`y`>>fs[ADD1]>>
  intLib.ARITH_TAC
QED

Theorem iSUM_sub_b2i_geq_0_all:
  (∀x. MEM x ls ⇒ ∃y. x = 1 - b2i y) ⇒
  (iSUM ls ≥ &(LENGTH ls) ⇔
   ∀i. i < LENGTH ls ⇒ EL i ls = 1)
Proof
  Induct_on`ls`>>
  fs[iSUM_def]>>rw[]>>
  first_assum(qspec_then`h` assume_tac)>>fs[]>>
  Cases_on`y`>>fs[]
  >- (
    `iSUM ls ≤ &(LENGTH ls)` by
      metis_tac[iSUM_sub_b2i_geq_0]>>
    rw[EQ_IMP_THM]
    >-
      (last_x_assum kall_tac>>intLib.ARITH_TAC)>>
    first_x_assum(qspec_then`0` assume_tac)>>fs[])>>
  simp[ADD1,GSYM integerTheory.INT_ADD,intLib.COOPER_PROVE``!n:int. 1 + n ≥ m + 1 ⇔ n ≥ m``]>>
  rw[EQ_IMP_THM]
  >-
    (Cases_on`i`>>fs[])>>
  first_x_assum(qspec_then`SUC i` assume_tac)>>fs[]
QED

Theorem iSUM_sub_b2i_geq:
  (∀x. MEM x ls ⇒ ∃y. x = 1 - b2i y) ⇒
  (iSUM ls ≥ &(LENGTH ls) − 1 ⇔
   ∀i. i < LENGTH ls ∧ EL i ls = 0 ⇒
   ∀j. i ≠ j ∧ j < LENGTH ls ⇒ EL j ls = 1)
Proof
  Induct_on`ls`>>fs[iSUM_def]>>rw[]>>
  simp[ADD1]>>
  first_assum(qspec_then`h` assume_tac)>>fs[]>>
  Cases_on`y`>>fs[]>>
  simp[GSYM integerTheory.INT_ADD,intLib.COOPER_PROVE``!n:int. n +1 -1 = n``]
  >- (
    DEP_REWRITE_TAC[iSUM_sub_b2i_geq_0_all] >>
    CONJ_TAC >- metis_tac[]>>
    rw[EQ_IMP_THM]
    >- (
      Cases_on`j`>>fs[]>>
      Cases_on`i`>>fs[ADD1]>>
      first_x_assum drule>>fs[])>>
    first_x_assum(qspec_then`0` assume_tac)>>gs[]>>
    first_x_assum(qspec_then`SUC i` assume_tac)>>gs[])>>
  simp[intLib.COOPER_PROVE``!n:int. 1 + n ≥ m ⇔ n ≥ m - 1``]>>
  rw[EQ_IMP_THM]
  >- (
    Cases_on`i`>>fs[ADD1]>>
    first_x_assum drule>>simp[]>>
    Cases_on`j`>>fs[])>>
  first_x_assum(qspec_then`SUC i` assume_tac)>>gs[]>>
  first_x_assum(qspec_then`SUC j` assume_tac)>>gs[]
QED

Theorem iSUM_geq:
  ∀ls.
  (∀x. MEM x ls ⇒ x ≥ 0) ∧
  (∃x. MEM x ls ∧ x ≥ n)
  ⇒
  iSUM ls ≥ n
Proof
  Induct>>rw[iSUM_def]
  >- (
    `iSUM ls ≥ 0` by
      (irule iSUM_zero>>
      metis_tac[])>>
    intLib.ARITH_TAC)>>
  gs[]>>
  last_x_assum mp_tac>>
  impl_tac >- metis_tac[]>>
  first_x_assum(qspec_then`h` assume_tac)>>
  fs[]>>
  intLib.ARITH_TAC
QED

Theorem iSUM_geq_1:
  iSUM ls ≥ 1 /\
  (∀x. MEM x ls ⇒ ∃y. x = b2i y) ⇒
    ∃i. i < LENGTH ls ∧ EL i ls  = 1
Proof
  Induct_on`ls`>>rw[iSUM_def]>>fs[]>>
  first_assum(qspec_then`h` assume_tac)>>fs[]>>
  Cases_on`y`>>fs[]>>
  simp[]
  >- (qexists_tac`0`>>rw[])>>
  qexists_tac`SUC i`>>rw[]
QED

Theorem b2i_1_minus:
  b2i (¬b) = 1 − b2i b
Proof
  Cases_on ‘b’>>
  simp[]
QED

Theorem iso_satisfies_encode:
  good_graph (vp,ep) ∧
  INJ f (count vp) (count vt) ∧
  (∀a b. is_edge ep a b ⇒ is_edge et (f a) (f b)) ⇒
  satisfies (λ(a,u). f a = u) (set (MAP SND (encode (vp,ep) (vt,et))))
Proof
  rw[encode_def]
  >- (
    rename1`all_has_mapping`>>
    simp[all_has_mapping_def,satisfies_def,MEM_GENLIST,MEM_MAP,PULL_EXISTS]>>
    `∀a. a < vp ⇒
      iSUM (GENLIST (λv. b2i (f a = v)) vt) = 1` by (
      rw[]>>
      DEP_REWRITE_TAC[iSUM_eq_1,eval_lin_term_def]>>
      CONJ_TAC>-
        (simp[MEM_GENLIST]>>metis_tac[])>>
      qexists_tac`f a`>>
      CONJ_ASM1_TAC>>fs[EL_GENLIST,INJ_DEF])>>
    rw[]>>first_x_assum drule>>
      simp[satisfies_pbc_def,has_mapping_al1_def,eval_lin_term_def,MAP_GENLIST,o_DEF,has_mapping_am1_def])
  >- (
    rename1`all_one_one`>>
    simp[all_one_one_def,satisfies_def,MEM_GENLIST,one_one_def,MEM_MAP,PULL_EXISTS]>>
    rw[]>>
    simp[satisfies_pbc_def,MAP_GENLIST,o_DEF,eval_lin_term_def]>>
    fs[INJ_DEF]>>
    qmatch_goalsub_abbrev_tac`iSUM ls`>>
    `vp = LENGTH ls` by
      simp[Abbr`ls`]>>
    simp[]>>
    DEP_REWRITE_TAC[iSUM_sub_b2i_geq]>>
    simp[Abbr`ls`]>>
    CONJ_TAC
    >- (
      simp[MEM_GENLIST]>>
      simp[b2i_1_minus]>>
      metis_tac[])>>
    rw[]>>
    gs[EL_GENLIST]>>
    `(f j ≠ u)` by
      metis_tac[]>>
    simp[])
  >- (
    rename1 `all_edge_map` >>
    simp[all_edge_map_def,satisfies_def,MEM_GENLIST,MEM_FLAT,
      edge_map_def,MEM_MAP,PULL_EXISTS]>>
    rw[]>>
    gvs[MEM_FLAT,MEM_GENLIST,MEM_MAP]>>
    fs[MEM_neighbours]>>
    simp[satisfies_pbc_def,MAP_MAP_o,o_DEF,eval_lin_term_def]>>
    `b < vp` by
      (fs[good_graph_eq,is_edge_thm]>>
      metis_tac[MEM_neighbours])>>
    reverse (Cases_on`f a = u`>>rw[]>>simp[iSUM_def])
    >- (
      simp[intLib.COOPER_PROVE``!n:int. 1 + n ≥ 1 ⇔ n ≥ 0``]>>
      match_mp_tac iSUM_zero>>
      simp[MEM_MAP,MEM_neighbours]>>
      rw[]>>
      simp[])>>
    simp[intLib.COOPER_PROVE``!n:int. 1 + n ≥ 1 ⇔ n ≥ 0``]>>
    match_mp_tac iSUM_geq>>rw[]
    >-
      (fs[MEM_MAP]>>pairarg_tac>>simp[])>>
    simp[MEM_MAP,MEM_FILTER,LAMBDA_PROD,PULL_EXISTS,EXISTS_PROD]>>
    qexists_tac`f b`>>simp[]>>
    simp[MEM_neighbours])
QED

Theorem encode_satisfies_iso:
  good_graph (vp,ep) ∧
  good_graph (vt,et) ∧
  satisfies w (set (MAP SND (encode (vp,ep) (vt,et)))) ⇒
  ∃f.
    INJ f (count vp) (count vt) ∧
    (∀a b. is_edge ep a b ⇒ is_edge et (f a) (f b)) ∧
    ∀a u. a < vp ∧ u < vt ⇒ (w (a,u) ⇔ f a = u)
Proof
  rw[]>>
  qexists_tac`λn. @m. m < vt ∧ w (n,m)`>>
  fs[satisfies_def,encode_def,SF DNF_ss]>>
  `∀n. n < vp ⇒
    ∃m. m < vt ∧ w (n,m) ∧
    ∀m'. m' < vt ∧ w (n,m') ⇔ m = m'` by (
    fs[all_has_mapping_def,MEM_GENLIST,has_mapping_al1_def,
      has_mapping_am1_def,PULL_EXISTS,MEM_MAP,PULL_EXISTS,SF DNF_ss]>>
    rw[]>>
    first_x_assum drule>>
    first_x_assum drule>>
    simp[satisfies_pbc_def,MAP_GENLIST,o_DEF,eval_lin_term_def]>>
    rw[]>>
    `iSUM (GENLIST (λv. b2i (w (n,v))) vt) = 1` by intLib.ARITH_TAC>>
    pop_assum mp_tac>>
    DEP_REWRITE_TAC[iSUM_eq_1]>>
    CONJ_TAC>- (
      simp[MEM_GENLIST]>>metis_tac[])>>
    rw[]>>gs[EL_GENLIST]>>
    asm_exists_tac>>fs[]>>
    CCONTR_TAC>>gs[]>>
    Cases_on`i=m'`>>gs[]>>
    first_x_assum drule>>
    fs[])>>
  fs[MEM_MAP,PULL_EXISTS]>>
  rw[]
  >- (
    rw[INJ_DEF]
    >- (
      first_x_assum drule>>strip_tac>>
      fs[])>>
    fs[all_one_one_def,MEM_GENLIST,PULL_EXISTS,one_one_def]>>
    res_tac>>
    gvs[]>>
    last_x_assum drule>>
    simp[satisfies_pbc_def,MAP_GENLIST,o_DEF,eval_lin_term_def]>>
    qmatch_goalsub_abbrev_tac`iSUM ls`>>
    `vp = LENGTH ls` by
      simp[Abbr`ls`]>>
    simp[]>>
    DEP_REWRITE_TAC[iSUM_sub_b2i_geq]>>
    simp[Abbr`ls`]>>
    CONJ_TAC>- (
      simp[MEM_GENLIST]>>
      simp[b2i_1_minus]>>
      metis_tac[])>>
    rw[]>>
    first_x_assum drule>>
    simp[EL_GENLIST]>>
    disch_then(qspec_then`n` mp_tac)>>
    simp[])
  >- (
    fs[good_graph_eq]>>
    `a < vp ∧ b < vp` by
      (fs[is_edge_thm]>>
      metis_tac[])>>
    first_assum(qspec_then`a` mp_tac)>>
    first_x_assum(qspec_then`b` drule)>>
    simp[]>>
    rw[]>>
    gvs[]>>
    fs[all_edge_map_def,satisfies_def,MEM_GENLIST,MEM_FLAT,edge_map_def,PULL_EXISTS,MEM_MAP,FORALL_PROD]>>
    `is_edge ep b a` by
      fs[is_edge_thm]>>
    first_x_assum (drule_at (Pos (el 2)))>>
    disch_then (qspec_then`m` mp_tac)>>
    simp[satisfies_pbc_def,iSUM_def,MAP_MAP_o,o_DEF,LAMBDA_PROD,MEM_neighbours,eval_lin_term_def]>>
    disch_then drule>>
    strip_tac>>
    gs[]>>
    drule iSUM_geq_1>>
    simp[MEM_MAP,PULL_EXISTS,MEM_FILTER,FORALL_PROD]>>
    impl_tac >- metis_tac[]>>
    strip_tac>>
    gs[EL_MAP]>>
    qmatch_asmsub_abbrev_tac`(a,ee)`>>
    `m' = ee` by (
      unabbrev_all_tac>>
      metis_tac[MEM_EL,MEM_neighbours,is_edge_thm])>>
    rw[]>>
    `MEM ee (neighbours et m)` by
      metis_tac[EL_MEM,Abbr`ee`]>>
    fs[MEM_neighbours]>>
    metis_tac[is_edge_thm])>>
  qpat_x_assum`∀n. n < vp ⇒ _` (drule_then strip_assume_tac)>>
  SELECT_ELIM_TAC>>
  metis_tac[]
QED

Theorem encode_correct:
  good_graph (vp,ep) ∧
  good_graph (vt,et) ∧
  encode (vp,ep) (vt,et) = constraints ⇒
  (has_subgraph_iso (vp,ep) (vt,et) ⇔
    satisfiable (set (MAP SND constraints)))
Proof
  rw[EQ_IMP_THM,has_subgraph_iso_def,satisfiable_def]
  >- (
    qexists_tac`λ(a,u). f a = u`>>
    irule iso_satisfies_encode>>
    simp[])>>
  drule_all encode_satisfies_iso>>
  strip_tac>>
  first_assum (irule_at Any)>>
  simp[]
QED

Theorem encode_proj_pres:
  good_graph (vp,ep) ∧
  good_graph (vt,et) ⇒
  proj_pres {(a,u) | a < vp ∧ u < vt}
    {w | satisfies w (set (MAP SND (encode (vp,ep) (vt,et))))} =
  subgraph_isos (vp,ep) (vt,et)
Proof
  rw[proj_pres_def,subgraph_isos_def,EXTENSION,PULL_EXISTS]>>
  eq_tac>>rw[]
  >- (
    drule_all encode_satisfies_iso>>
    strip_tac>>
    qexists_tac`f`>>
    simp[FORALL_PROD,IN_DEF]>>
    rw[EQ_IMP_THM]>>
    gvs[INJ_DEF])>>
  qexists_tac`λ(a,u). f a = u`>>
  simp[iso_satisfies_encode]>>
  simp[FORALL_PROD,IN_DEF]>>
  rw[EQ_IMP_THM]>>
  gvs[INJ_DEF]
QED

(* Encode the variables as strings
  and normalize to ≥ only *)
Definition enc_string_def:
  (enc_string (xp,xt) =
    concat [«x»;toString xp;«_»;toString xt])
End

Theorem enc_string_INJ:
  INJ enc_string UNIV UNIV
Proof
  rw [INJ_DEF]
  \\ Cases_on`x` \\ Cases_on`y`
  \\ fs [enc_string_def]
  \\ fs [mlstringTheory.concat_def]
  \\ every_case_tac \\ fs []
  \\ full_simp_tac std_ss [GSYM APPEND_ASSOC,APPEND]
  \\ drule mlintTheory.num_to_str_APPEND_11 \\ simp []
  \\ disch_then drule
  \\ disch_then drule
  \\ rw [] \\ gvs []
  \\ rpt (qpat_x_assum ‘_ = strlit _’ (assume_tac o GSYM))
  \\ fs [mlintTheory.num_to_str_11]
QED

Theorem enc_string_goodString:
  goodString (enc_string (xp,xt))
Proof
  gvs [enc_string_def,mlstringTheory.concat_def,goodString_eq_EVERY_goodChar]
  \\ gvs [goodChar_toString]
  \\ EVAL_TAC
QED

(* The variables x_{a,u} of the encoding, pattern-major *)
Definition iso_vars_def:
  iso_vars vp vt = FLAT (GENLIST (λa. GENLIST (λu. (a,u)) vt) vp)
End

Theorem pres_set_list_iso_vars:
  pres_set_list (SOME (iso_vars vp vt)) = {(a,u) | a < vp ∧ u < vt}
Proof
  rw[pres_set_list_def,iso_vars_def,EXTENSION,MEM_FLAT,MEM_GENLIST,PULL_EXISTS]>>
  metis_tac[]
QED

Definition full_encode_def:
  full_encode gp gt =
  (SOME (MAP enc_string (iso_vars (FST gp) (FST gt))),
    MAP ((λa. [a]) ## map_pbc enc_string) (encode gp gt))
End

(* The theorem relating to sem_concl *)
Theorem full_encode_sem_concl:
  good_graph gp ∧
  good_graph gt ∧
  full_encode gp gt = (pres,pbf) ∧
  sem_concl (set (MAP SND pbf)) NONE (pres_set_list pres) concl
  ⇒
  case concl of
    DSat => has_subgraph_iso gp gt
  | DUnsat => ¬ has_subgraph_iso gp gt
  | EEnum n b =>
    n ≤ CARD (subgraph_isos gp gt) ∧
    (b ⇒ CARD (subgraph_isos gp gt) = n)
  | _ => T
Proof
  strip_tac>>
  gvs[full_encode_def]>>
  qpat_x_assum`sem_concl _ _ _ _` mp_tac>>
  simp[LIST_TO_SET_MAP,IMAGE_IMAGE]>>
  simp[GSYM IMAGE_IMAGE, GSYM (Once LIST_TO_SET_MAP)]>>
  qmatch_goalsub_abbrev_tac`sem_concl _ obj pres`>>
  `obj = map_obj enc_string NONE` by fs[map_obj_def]>>
  `pres = IMAGE enc_string (pres_set_list (SOME (iso_vars (FST gp) (FST gt))))` by
    fs[pres_set_list_def,Abbr`pres`,LIST_TO_SET_MAP]>>
  pop_assum SUBST1_TAC>>
  pop_assum SUBST1_TAC>>
  pop_assum kall_tac>>
  pop_assum kall_tac>>
  DEP_REWRITE_TAC[GSYM concl_INJ_iff]>>
  CONJ_TAC >- (
    simp[FINITE_pres_set_list]>>
    assume_tac enc_string_INJ>>
    rw[]
    >- (
      drule_then irule INJ_SUBSET>>
      simp[])>>
    fs[INJ_DEF])>>
  PairCases_on`gp`>>PairCases_on`gt`>>
  simp[pres_set_list_iso_vars]>>
  `has_subgraph_iso (gp0,gp1) (gt0,gt1) ⇔
    satisfiable (set (MAP SND (encode (gp0,gp1) (gt0,gt1))))` by (
    irule encode_correct>>
    simp[])>>
  Cases_on`concl`>>
  simp[sem_concl_def,unsatisfiable_def,encode_proj_pres]>>
  rw[]>>
  gvs[]
QED

(* A proof that the encoding is equisolvable with a counting statement's
  tagged formula counts the subgraph isomorphisms *)
Theorem full_encode_count_cstmt:
  good_graph gp ∧
  good_graph gt ∧
  full_encode gp gt = (pres,pbf) ∧
  parse_cstmt s = INR (k,bnd,xs,r,c) ∧
  full_encode_cstmt k bnd xs r = (pres',obj',pbf') ∧
  sem_output (set (MAP SND pbf)) NONE (pres_set_list pres) NONE
    (set pbf') obj' (pres_set_list pres') Equisolvable ⇒
  CARD (subgraph_isos gp gt) = c
Proof
  strip_tac>>
  drule parse_cstmt_wf>>
  strip_tac>>
  drule_all full_encode_cstmt_sound>>
  strip_tac>>
  ‘sem_concl (set (MAP SND pbf)) NONE (pres_set_list pres) (EEnum c T)’
    by gvs[sem_concl_def]>>
  drule_all full_encode_sem_concl>>
  simp[]
QED

Theorem full_encode_eq =
  full_encode_def
  |> SIMP_RULE (srw_ss()) [FORALL_PROD,encode_def]
  |> SIMP_RULE (srw_ss()) [all_has_mapping_def,all_one_one_def,all_edge_map_def,has_mapping_al1_def,has_mapping_am1_def,one_one_def,edge_map_def]
  |> SIMP_RULE (srw_ss()) [MAP_FLAT,MAP_GENLIST,MAP_APPEND,o_DEF,MAP_MAP_o,map_pbc_def,FLAT_FLAT,FLAT_MAP_SING,map_lit_def]
  |> SIMP_RULE (srw_ss()) [FLAT_GENLIST_FOLDN,FOLDN_APPEND,FOLDN_APPEND_op]
  |> PURE_ONCE_REWRITE_RULE [APPEND_OP_DEF]
  |> SIMP_RULE (srw_ss()) [];

