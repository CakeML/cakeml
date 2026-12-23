(*
  This refines the SCPOG checker to a list-based implementation over the
  shared clause array, with a parallel array of structural tags.
*)
Theory scpog_list
Ancestors
  scpog_cnf scpog cnf ccnf ccnf_dm ccnf_list mlvector
Libs
  preamble basis

(* tgls marks the ids of the structural clauses *)
Definition tg_rel_def:
  tg_rel tg tgls ⇔ ∀n. n ∈ tg ⇔ any_el n tgls F
End

Definition is_rup_tag_list_def:
  is_rup_tag_list is_struct fmlls tgls dml b (C:int list) is =
  if is_struct ⇒ EVERY (λi. any_el i tgls F) is
  then is_rup_list fmlls dml b (Vector C) is
  else (F,dml,b)
End

Definition insert_one_list_def:
  insert_one_list tag fmlls tgls i (c:int list) =
  if any_el i fmlls vcc_none = vcc_none
  then SOME (insert_vcc_list fmlls i (Vector c), update_resize tgls F tag i)
  else NONE
End

Definition insert_list_list_def:
  (insert_list_list tag fmlls tgls i [] = SOME (fmlls,tgls)) ∧
  (insert_list_list tag fmlls tgls i (c::cs) =
    case insert_one_list tag fmlls tgls i c of
      NONE => NONE
    | SOME (fmlls',tgls') => insert_list_list tag fmlls' tgls' (i+1) cs)
End

(* Resize the assignment array for each of the clauses *)
Definition resize_dm_cls_def:
  (resize_dm_cls dml b [] = (dml,b)) ∧
  (resize_dm_cls dml b ((c:int list)::cs) =
    let (dml',b') = resize_dm dml b (Vector c) in
    resize_dm_cls dml' b' cs)
End

Definition arb_delete_list_def:
  (arb_delete_list nc tgls [] fmlls = SOME fmlls) ∧
  (arb_delete_list nc tgls (i::is) fmlls =
    if i ≤ nc:num then NONE
    else if any_el i fmlls vcc_none = vcc_none then NONE
    else if any_el i tgls F then NONE
    else arb_delete_list nc tgls is (delete_list vcc_none fmlls i))
End

Definition check_scpstep_list_def:
  check_scpstep_list scpstep pc fmlls tgls sc dml b =
  case scpstep of
    Skip => SOME (fmlls, tgls, sc, dml, b)
  | Root l =>
    OPTION_MAP (λsc'. (fmlls, tgls, sc', dml, b)) (declare_root sc l)
  | RupAdd is_struct n c i0 =>
    (case is_rup_tag_list is_struct fmlls tgls dml b c i0 of
      (T, dml', b') =>
      if EVERY (λi. ¬is_fresh pc sc (var_ilit i) ∧ i ≠ 0) c
      then
        (case insert_one_list is_struct fmlls tgls n c of
          NONE => NONE
        | SOME (fmlls', tgls') => SOME (fmlls', tgls', sc, dml', b'))
      else NONE
    | _ => NONE)
  | ArbDel ls =>
    OPTION_MAP (λfmlls'. (fmlls', tgls, sc, dml, b))
      (arb_delete_list pc.nc tgls ls fmlls)
  | DeclPro n v ls =>
    (case declare_pro pc sc v ls of
      SOME (cs, sc') =>
        (case insert_list_list T fmlls tgls n cs of
          NONE => NONE
        | SOME (fmlls', tgls') =>
          let (dml', b') = resize_dm_cls dml b cs in
          SOME (fmlls', tgls', sc', dml', b'))
    | NONE => NONE)
  | DeclSum n v l1 l2 i0 =>
    (case is_rup_tag_list T fmlls tgls dml b [-l1;-l2] i0 of
      (T, dml', b') =>
      (case declare_sum pc sc v l1 l2 of
        SOME (cs, sc') =>
          (case insert_list_list T fmlls tgls n cs of
            NONE => NONE
          | SOME (fmlls', tgls') =>
            let (dml'', b'') = resize_dm_cls dml' b' cs in
            SOME (fmlls', tgls', sc', dml'', b''))
      | NONE => NONE)
    | _ => NONE)
  | DeclSko n v ls =>
    (case declare_sko pc sc v ls of
      SOME (cT, sc') =>
        (case insert_one_list T fmlls tgls n cT of
          NONE => NONE
        | SOME (fmlls', tgls') =>
          let (dml', b') = resize_dm dml b (Vector cT) in
          SOME (fmlls', tgls', sc', dml', b'))
    | NONE => NONE)
End

Definition check_scpsteps_list_def:
  (check_scpsteps_list [] pc fmlls tgls sc dml b =
    SOME (fmlls, tgls, sc, dml, b)) ∧
  (check_scpsteps_list (x::xs) pc fmlls tgls sc dml b =
    case check_scpstep_list x pc fmlls tgls sc dml b of
      NONE => NONE
    | SOME (fmlls', tgls', sc', dml', b') =>
      check_scpsteps_list xs pc fmlls' tgls' sc' dml' b')
End

(* Every stored clause is free of the literal 0 *)
Definition wf_fml_def:
  wf_fml fml ⇔
  ∀C. C ∈ FRANGE fml ⇒ wf_clause (toList C)
End

(* A stored clause is never the sentinel for an absent clause *)
Theorem wf_fml_any_el_vcc_none:
  wf_fml fml ∧ fml_rel fml fmlls ⇒
  (any_el i fmlls vcc_none = vcc_none ⇔ FLOOKUP fml i = NONE)
Proof
  rw[fml_rel_def,wf_fml_def]>>
  first_x_assum(qspec_then`i` mp_tac)>>
  TOP_CASE_TAC>>rw[]>>
  strip_tac>>gvs[]>>
  first_x_assum(qspec_then`vcc_none` mp_tac)>>
  simp[FRANGE_FLOOKUP,wf_clause_def,vcc_none_def,toList_thm]>>
  qexists_tac`i`>>gvs[vcc_none_def]
QED

Theorem tg_rel_REPLICATE_F:
  tg_rel {} (REPLICATE m F)
Proof
  rw[tg_rel_def,any_el_ALT]>>
  Cases_on`n < m`>>
  simp[EL_REPLICATE]
QED

Theorem tg_rel_update_resize:
  tg_rel tg tgls ⇒
  tg_rel (if tag then i INSERT tg else tg DELETE i)
    (update_resize tgls F tag i)
Proof
  rw[tg_rel_def,any_el_update_resize]>>
  rw[]>>
  metis_tac[]
QED

Theorem is_rup_tag_list:
  fml_rel fml fmlls ∧ tg_rel tg tgls ∧
  dm_rel dm dml b ∧
  is_rup_tag_list is_struct fmlls tgls dml b C is = (T,dml',b') ⇒
  is_rup_tag is_struct fml tg is C ∧
  ∃dm'. dm_rel dm' dml' b'
Proof
  rw[is_rup_tag_list_def,is_rup_tag_def]>>
  drule_all is_rup_list>>
  gvs[tg_rel_def,EVERY_MEM]
QED

Theorem insert_one_list:
  fml_rel fml fmlls ∧ tg_rel tg tgls ∧ wf_fml fml ∧
  insert_one_list tag fmlls tgls i c = SOME (fmlls',tgls') ⇒
  ∃fml' tg'.
    insert_one tag fml tg i c = SOME (fml',tg') ∧
    fml_rel fml' fmlls' ∧ tg_rel tg' tgls'
Proof
  rw[insert_one_list_def,insert_one_def]>>
  `FLOOKUP fml i = NONE` by metis_tac[wf_fml_any_el_vcc_none]>>
  gvs[]>>
  metis_tac[fml_rel_insert_vcc_list,insert_vcc_def,tg_rel_update_resize]
QED

Theorem wf_fml_insert_one:
  wf_fml fml ∧
  insert_one b fml tg n C = SOME (fml',tg') ∧
  wf_clause C ⇒
  wf_fml fml'
Proof
  rw[wf_fml_def,insert_one_def]>>
  gvs[AllCaseEqs(),FRANGE_FLOOKUP,FLOOKUP_UPDATE,toList_thm]>>
  metis_tac[]
QED

Theorem insert_list_list:
  ∀cs fml fmlls tg tgls i.
  fml_rel fml fmlls ∧ tg_rel tg tgls ∧ wf_fml fml ∧
  EVERY wf_clause cs ∧
  insert_list_list tag fmlls tgls i cs = SOME (fmlls',tgls') ⇒
  ∃fml' tg'.
    insert_list tag fml tg i cs = SOME (fml',tg') ∧
    fml_rel fml' fmlls' ∧ tg_rel tg' tgls'
Proof
  Induct>>rw[insert_list_def,insert_list_list_def]>>
  gvs[AllCaseEqs()]>>
  drule_all insert_one_list>>
  strip_tac>>simp[]>>
  first_x_assum irule>>
  metis_tac[wf_fml_insert_one]
QED

Theorem resize_dm_cls:
  ∀cs dml b dm.
  dm_rel dm dml b ∧
  resize_dm_cls dml b cs = (dml',b') ⇒
  ∃dm'. dm_rel dm' dml' b'
Proof
  Induct>>rw[resize_dm_cls_def]
  >- metis_tac[]>>
  pairarg_tac>>gvs[resize_dm_def]>>
  drule_all dm_rel_reset_dm_list>>
  strip_tac>>
  first_x_assum drule_all>>
  simp[]
QED

Theorem arb_delete_list:
  ∀ls fml fmlls.
  fml_rel fml fmlls ∧ tg_rel tg tgls ∧ wf_fml fml ∧
  arb_delete_list nc tgls ls fmlls = SOME fmlls' ⇒
  ∃fml'.
    arb_delete nc tg ls fml = SOME fml' ∧
    fml_rel fml' fmlls'
Proof
  Induct>>rw[arb_delete_def,arb_delete_list_def]
  >- metis_tac[]>>
  qmatch_asmsub_rename_tac`any_el i tgls F`>>
  `FLOOKUP fml i ≠ NONE` by metis_tac[wf_fml_any_el_vcc_none]>>
  `i ∉ tg` by gvs[tg_rel_def]>>
  Cases_on`FLOOKUP fml i`>>gvs[]>>
  first_x_assum irule>>
  first_x_assum (irule_at Any)>>
  simp[fml_rel_delete_list]>>
  gvs[wf_fml_def]>>
  metis_tac[FRANGE_DOMSUB_SUBSET,SUBSET_DEF]
QED

Theorem wf_fml_insert_list:
  ∀cs n fml tg.
  wf_fml fml ∧
  insert_list b fml tg n cs = SOME (fml',tg') ∧
  EVERY wf_clause cs ⇒
  wf_fml fml'
Proof
  Induct>>rw[insert_list_def]>>
  gvs[AllCaseEqs()]>>
  first_x_assum irule>>
  first_x_assum (irule_at Any)>>
  metis_tac[wf_fml_insert_one]
QED

Theorem wf_fml_arb_delete:
  ∀l fml.
  wf_fml fml ∧
  arb_delete nc tg l fml = SOME fml' ⇒
  wf_fml fml'
Proof
  Induct>>rw[arb_delete_def]>>
  gvs[AllCaseEqs()]>>
  first_x_assum irule>>
  first_x_assum (irule_at Any)>>
  gvs[wf_fml_def]>>
  metis_tac[FRANGE_DOMSUB_SUBSET,SUBSET_DEF]
QED

Theorem check_scpstep_wf_fml:
  wf_fml fml ∧
  check_scpstep pc fml tg sc h = SOME (fml',tg',sc') ⇒
  wf_fml fml'
Proof
  rw[check_scpstep_def]>>
  gvs[AllCaseEqs()]
  >- (
    irule wf_fml_insert_one>>
    first_x_assum (irule_at Any)>>
    fs[wf_clause_def,EVERY_MEM]>>
    metis_tac[])
  >- metis_tac[wf_fml_arb_delete]
  >- (
    irule wf_fml_insert_list>>
    first_x_assum (irule_at Any)>>
    gvs[declare_pro_def,mk_pro_def,check_pro_def,mk_sko_def,EVERY_MEM,MEM_MAP,wf_clause_def,PULL_EXISTS])
  >- (
    irule wf_fml_insert_list>>
    first_x_assum (irule_at Any)>>
    gvs[declare_sum_def,mk_sum_def,check_sum_def,wf_clause_def])
  >- (
    irule wf_fml_insert_one>>
    first_x_assum (irule_at Any)>>
    gvs[declare_sko_def,check_sko_def,wf_clause_def])
QED

Theorem check_scpstep_list:
  fml_rel fml fmlls ∧ tg_rel tg tgls ∧ wf_fml fml ∧
  dm_rel dm dml b ∧
  check_scpstep_list scpstep pc fmlls tgls sc dml b =
    SOME (fmlls',tgls',sc',dml',b') ⇒
  ∃fml' tg' dm'.
    check_scpstep pc fml tg sc scpstep = SOME (fml',tg',sc') ∧
    fml_rel fml' fmlls' ∧ tg_rel tg' tgls' ∧
    dm_rel dm' dml' b'
Proof
  strip_tac>>
  Cases_on`scpstep`>>
  gvs[check_scpstep_list_def,check_scpstep_def,AllCaseEqs(),SF SFY_ss]
  >- ( (* RupAdd *)
    drule_all is_rup_tag_list>>strip_tac>>
    drule_all insert_one_list>>strip_tac>>
    simp[]>>metis_tac[])
  >- ( (* ArbDel *)
    drule_all arb_delete_list>>strip_tac>>
    simp[]>>metis_tac[])
  >- ( (* DeclPro *)
    pairarg_tac>>gvs[]>>
    `EVERY wf_clause cs` by
      gvs[declare_pro_def,mk_pro_def,check_pro_def,mk_sko_def,EVERY_MEM,
        MEM_MAP,wf_clause_def,PULL_EXISTS]>>
    drule_all insert_list_list>>strip_tac>>
    drule_at (Pos last) resize_dm_cls>>
    disch_then drule>>strip_tac>>
    simp[]>>metis_tac[])
  >- ( (* DeclSum *)
    pairarg_tac>>gvs[]>>
    drule_all is_rup_tag_list>>strip_tac>>
    `EVERY wf_clause cs` by
      gvs[declare_sum_def,mk_sum_def,check_sum_def,wf_clause_def]>>
    drule_all insert_list_list>>strip_tac>>
    drule_at (Pos last) resize_dm_cls>>
    disch_then drule>>strip_tac>>
    simp[]>>metis_tac[])
  >- ( (* DeclSko *)
    pairarg_tac>>gvs[]>>
    drule_all insert_one_list>>strip_tac>>
    gvs[resize_dm_def]>>
    drule_all dm_rel_reset_dm_list>>strip_tac>>
    simp[]>>metis_tac[])
QED

Theorem bnd_fml_insert_one_list:
  bnd_fml fmlls sz ∧ bnd_clause (Vector c) sz ∧
  insert_one_list tag fmlls tgls i c = SOME (fmlls',tgls') ⇒
  bnd_fml fmlls' sz
Proof
  rw[insert_one_list_def]>>
  metis_tac[bnd_fml_insert_vcc_list]
QED

Theorem bnd_fml_insert_list_list:
  ∀cs fmlls tgls i.
  bnd_fml fmlls sz ∧ EVERY (λc. bnd_clause (Vector c) sz) cs ∧
  insert_list_list tag fmlls tgls i cs = SOME (fmlls',tgls') ⇒
  bnd_fml fmlls' sz
Proof
  Induct>>rw[insert_list_list_def]>>
  gvs[AllCaseEqs()]>>
  first_x_assum irule>>
  first_x_assum (irule_at Any)>>
  metis_tac[bnd_fml_insert_one_list]
QED

Theorem resize_dm_cls_bnd:
  ∀cs dml b.
  resize_dm_cls dml b cs = (dml',b') ⇒
  LENGTH dml ≤ LENGTH dml' ∧
  EVERY (λc. bnd_clause (Vector c) (LENGTH dml')) cs ∧
  (stamps_ok dml b ⇒ stamps_ok dml' b')
Proof
  Induct>>rw[resize_dm_cls_def]>>
  pairarg_tac>>gvs[]>>
  first_x_assum drule>>
  strip_tac>>
  imp_res_tac resize_dm_LENGTH>>
  imp_res_tac bnd_clause_resize_dm>>
  gvs[]>>
  metis_tac[bnd_clause_le,stamps_ok_resize_dm]
QED

Theorem bnd_fml_arb_delete_list:
  ∀ls fmlls.
  bnd_fml fmlls sz ∧
  arb_delete_list nc tgls ls fmlls = SOME fmlls' ⇒
  bnd_fml fmlls' sz
Proof
  Induct>>rw[arb_delete_list_def]>>
  first_x_assum irule>>
  first_x_assum (irule_at Any)>>
  gvs[bnd_fml_def,any_el_delete_list]>>
  rw[]
QED

Theorem check_scpstep_list_dm_ok:
  dm_ok fmlls dml b ∧
  check_scpstep_list scpstep pc fmlls tgls sc dml b =
    SOME (fmlls',tgls',sc',dml',b') ⇒
  dm_ok fmlls' dml' b'
Proof
  strip_tac>>
  Cases_on`scpstep`>>
  gvs[check_scpstep_list_def,AllCaseEqs(),is_rup_tag_list_def]
  >- ( (* RupAdd *)
    drule_all dm_ok_is_rup_list>>
    strip_tac>>
    gvs[dm_ok_def]>>
    metis_tac[bnd_fml_insert_one_list])
  >- ( (* ArbDel *)
    gvs[dm_ok_def]>>
    metis_tac[bnd_fml_arb_delete_list])
  >- ( (* DeclPro *)
    pairarg_tac>>gvs[]>>
    drule resize_dm_cls_bnd>>
    strip_tac>>
    gvs[dm_ok_def]>>
    irule bnd_fml_insert_list_list>>
    first_x_assum (irule_at Any)>>
    metis_tac[bnd_fml_le])
  >- ( (* DeclSum *)
    pairarg_tac>>gvs[]>>
    drule_all dm_ok_is_rup_list>>
    strip_tac>>
    drule resize_dm_cls_bnd>>
    strip_tac>>
    gvs[dm_ok_def]>>
    irule bnd_fml_insert_list_list>>
    first_x_assum (irule_at Any)>>
    metis_tac[bnd_fml_le])>>
  (* DeclSko *)
  pairarg_tac>>gvs[]>>
  imp_res_tac resize_dm_LENGTH>>
  imp_res_tac bnd_clause_resize_dm>>
  gvs[dm_ok_def]>>
  drule_all stamps_ok_resize_dm>>
  simp[]>>
  strip_tac>>
  irule bnd_fml_insert_one_list>>
  first_x_assum (irule_at Any)>>
  metis_tac[bnd_fml_le]
QED

Theorem check_scpsteps_list:
  ∀scpsteps fml fmlls tg tgls sc dm dml b.
  fml_rel fml fmlls ∧ tg_rel tg tgls ∧ wf_fml fml ∧
  dm_rel dm dml b ∧
  check_scpsteps_list scpsteps pc fmlls tgls sc dml b =
    SOME (fmlls',tgls',sc',dml',b') ⇒
  ∃fml' tg'.
    check_scpsteps pc fml tg sc scpsteps = SOME (fml',tg',sc') ∧
    fml_rel fml' fmlls' ∧ wf_fml fml'
Proof
  Induct>>rw[check_scpsteps_list_def,check_scpsteps_def]>>
  gvs[AllCaseEqs()]>>
  drule_all check_scpstep_list>>
  strip_tac>>simp[]>>
  first_x_assum irule>>
  metis_tac[check_scpstep_wf_fml]
QED

(* The final checks *)

Theorem fml_rel_MEM:
  fml_rel fml fmlls ∧ v ≠ vcc_none ⇒
  (MEM v fmlls ⇔ v ∈ FRANGE fml)
Proof
  rw[fml_rel_def,MEM_EL,FRANGE_FLOOKUP]>>
  eq_tac>>rw[]
  >- (
    rename1`EL n fmlls`>>
    first_x_assum(qspec_then`n` mp_tac)>>
    simp[any_el_ALT]>>
    TOP_CASE_TAC>>rw[]>>
    metis_tac[])>>
  rename1`FLOOKUP fml k = SOME v`>>
  first_x_assum(qspec_then`k` mp_tac)>>
  rw[any_el_ALT]>>
  metis_tac[]
QED

Definition is_unit_def:
  is_unit (r:int) v ⇔ length v = 1 ∧ sub v 0 = r
End

Theorem is_unit_eq:
  is_unit r v ⇔ v = Vector [r]
Proof
  namedCases_on`v` ["l"]>>
  simp[is_unit_def,length_def,sub_def]>>
  Cases_on`l`>>simp[]>>
  simp[Once CONJ_COMM]
QED

Definition contains_unit_list_aux_def:
  contains_unit_list_aux fml r i =
  if i = 0 then F
  else
    let i1 = i - 1 in
    if is_unit r (any_el i1 fml vcc_none) then T
    else contains_unit_list_aux fml r i1
End

Definition contains_unit_list_def:
  contains_unit_list fml r =
  contains_unit_list_aux fml r (LENGTH fml)
End

Theorem contains_unit_list_aux:
  ∀n.
  n ≤ LENGTH fml ⇒
  (contains_unit_list_aux fml r n ⇔
  MEM (Vector [r]) (TAKE n fml))
Proof
  Induct>>rw[Once contains_unit_list_aux_def,is_unit_eq]>>
  `n < LENGTH fml` by fs[]>>
  drule SNOC_EL_TAKE>>
  disch_then sym_sub_tac>>
  gvs[any_el_ALT]>>
  metis_tac[]
QED

Theorem contains_unit_list:
  contains_unit_list fml r ⇔ MEM (Vector [r]) fml
Proof
  simp[contains_unit_list_def,contains_unit_list_aux]
QED

Definition iter_input_fml_def:
  iter_input_fml i n fmlls P =
    if n < i then T
    else
      let v = any_el i fmlls vcc_none in
      (v = vcc_none ∨ P (toList v)) ∧
      iter_input_fml (i+1) n fmlls P
Termination
  WF_REL_TAC`measure (λ(a,b,_). b+1-a)`
End

Theorem fml_rel_iter_input_fml:
  ∀i nc fmlls P.
  fml_rel fml fmlls ∧ wf_fml fml ⇒
  (iter_input_fml i nc fmlls P ⇔
  ∀v n. i ≤ n ∧ n ≤ nc ∧ FLOOKUP fml n = SOME v ⇒ P (toList v))
Proof
  ho_match_mp_tac iter_input_fml_ind>>
  rw[]>>
  simp[Once iter_input_fml_def]>>
  Cases_on`nc < i`>>gvs[]
  >- (
    rpt strip_tac>>
    `F` by decide_tac)>>
  Cases_on`FLOOKUP fml i`
  >- (
    `any_el i fmlls vcc_none = vcc_none` by metis_tac[wf_fml_any_el_vcc_none]>>
    simp[]>>
    eq_tac>>rw[]
    >- (
      `n ≠ i` by (strip_tac>>gvs[])>>
      qpat_x_assum`∀v n. i + 1 ≤ n ∧ _ ⇒ _` irule>>
      qexists_tac`n`>>simp[])>>
    qpat_x_assum`∀v n. i ≤ n ∧ _ ⇒ _` irule>>
    qexists_tac`n`>>simp[])>>
  rename1`FLOOKUP fml i = SOME v`>>
  `any_el i fmlls vcc_none = v` by (
    gvs[fml_rel_def]>>
    first_x_assum(qspec_then`i` mp_tac)>>
    simp[])>>
  `v ≠ vcc_none` by metis_tac[wf_fml_any_el_vcc_none,NOT_SOME_NONE]>>
  simp[]>>
  eq_tac>>rw[]
  >- (
    Cases_on`n = i`
    >- gvs[]>>
    qpat_x_assum`∀v n. i + 1 ≤ n ∧ _ ⇒ _` irule>>
    qexists_tac`n`>>simp[])
  >- (
    qpat_x_assum`∀v n. i ≤ n ∧ _ ⇒ _` irule>>
    qexists_tac`i`>>simp[])>>
  qpat_x_assum`∀v n. i ≤ n ∧ _ ⇒ _` irule>>
  qexists_tac`n`>>simp[]
QED

Definition clean_list_def:
  clean_list i fmlls =
  if LENGTH fmlls <= i
  then fmlls
  else
    clean_list (i+1) (LUPDATE vcc_none i fmlls)
Termination
  WF_REL_TAC`measure (λ(i,f). LENGTH f - i)`>>rw[]
End

Definition check_inputs_scp_list_def:
  check_inputs_scp_list r pc scp fmlls =
  let fmlls = clean_list (pc.nc+1) fmlls in
  if ISL (check_dec scp) then NONE
  else
  if is_data_var pc (var_ilit r)
  then
    if iter_input_fml 0 pc.nc fmlls (MEM r)
    then SOME (INR (r,scp))
    else NONE
  else
    let ns = map_scpnv pc scp in
    let ov = alist_to_vec ns in
    let iter = LENGTH scp in
    if iter_input_fml 0 pc.nc fmlls
      (falsify_top pc iter (var_ilit r) ov)
    then SOME (INR (r,scp))
    else NONE
End

Definition check_final_list_def:
  check_final_list pc sc fmlls =
  case sc.root of
    NONE => NONE
  | SOME r =>
    if r = 0
    then
      if contains_emp_list fmlls
      then SOME (INL())
      else NONE
    else
      if is_data_ext_lit_run pc sc.Ev r ∧
         contains_unit_list fmlls r
      then
        check_inputs_scp_list r pc sc.scp fmlls
      else
        NONE
End

Theorem any_el_clean_list:
  ∀j fmlls.
  k < j ⇒
  any_el k (clean_list j fmlls) vcc_none = any_el k fmlls vcc_none
Proof
  ho_match_mp_tac clean_list_ind>>
  rw[]>>
  simp[Once clean_list_def]>>
  rw[]>>
  simp[any_el_ALT,EL_LUPDATE]
QED

Theorem iter_input_fml_cong:
  ∀i n fmlls P.
  (∀k. i ≤ k ∧ k ≤ n ⇒
    any_el k fmlls vcc_none = any_el k fmlls' vcc_none) ⇒
  (iter_input_fml i n fmlls P ⇔ iter_input_fml i n fmlls' P)
Proof
  ho_match_mp_tac iter_input_fml_ind>>
  rw[]>>
  once_rewrite_tac[iter_input_fml_def]>>
  Cases_on`n < i`>>simp[]>>
  `any_el i fmlls vcc_none = any_el i fmlls' vcc_none` by simp[]>>
  `iter_input_fml (i + 1) n fmlls P ⇔ iter_input_fml (i + 1) n fmlls' P` by (
    qpat_x_assum`¬(n < i) ⇒ _` irule>>
    simp[])>>
  simp[]
QED

Theorem iter_input_fml_clean_list:
  iter_input_fml i nc (clean_list (nc + 1) fmlls) P =
  iter_input_fml i nc fmlls P
Proof
  irule iter_input_fml_cong>>
  simp[any_el_clean_list]
QED

Theorem fml_rel_check_inputs_scp_list:
  fml_rel fml fmlls ∧ wf_fml fml ⇒
  check_inputs_scp_list r pc sc fmlls =
  check_inputs_scp r pc sc fml
Proof
  strip_tac>>
  drule_all fml_rel_iter_input_fml>>
  strip_tac>>
  simp[check_inputs_scp_list_def,check_inputs_scp_def,
    iter_input_fml_clean_list,get_input_fml_def,PULL_EXISTS]
QED

Theorem fml_rel_check_final_list:
  fml_rel fml fmlls ∧ wf_fml fml ⇒
  check_final_list pc sc fmlls =
  check_final pc sc fml
Proof
  strip_tac>>
  `∀c. c ≠ [0] ⇒ (MEM (Vector c) fmlls ⇔ Vector c ∈ FRANGE fml)` by (
    rw[]>>
    irule fml_rel_MEM>>
    simp[vcc_none_def])>>
  simp[check_final_list_def,check_final_def,contains_unit_list,
    contains_emp_list_def,contains_emp_list_aux]>>
  TOP_CASE_TAC>>
  rw[]>>
  irule fml_rel_check_inputs_scp_list>>
  simp[]
QED

Definition check_scp_final_list_def:
  check_scp_final_list ls pc fmlls tgls sc dml b =
  case check_scpsteps_list ls pc fmlls tgls sc dml b of
    NONE => NONE
  | SOME (fmlls', tgls', sc', dml', b') =>
    check_final_list pc sc' fmlls'
End

Theorem check_scp_final_list_sound:
  good_pc pc ∧ pc.nc = LENGTH fml ∧
  EVERY wf_clause fml ∧
  EVERY (λC. vars_clause C ⊆ count (pc.nv + 1)) fml ∧
  check_scp_final_list ls pc
    (build_cfml_list 1 (MAP Vector fml) nc) (REPLICATE m F)
    init_sc (REPLICATE n 0) 1 = SOME res ⇒
  case res of
    INL () => {w | satisfies_cfml w (set fml)} = {}
  | INR (r,scp) =>
    circuit_of ls = (SOME r, scp) ∧
    models (get_data_vars pc) (sat_scp F r scp) =
      models (get_data_vars pc) {w | satisfies_cfml w (set fml)} ∧
    decomposable_scp F r scp ∧
    deterministic_scp F r scp
Proof
  strip_tac>>
  gvs[check_scp_final_list_def,AllCaseEqs()]>>
  rename1`check_scpsteps_list _ _ _ _ _ _ _ = SOME (fmlls',tgls',sc',dmb)`>>
  namedCases_on`dmb` ["dml' b'"]>>
  drule_at (Pos last) check_scpsteps_list>>
  disch_then(qspecl_then
    [`build_cfml 1 (MAP Vector fml)`,`{}`,`FEMPTY`] mp_tac)>>
  simp[fml_rel_build_cfml_list,dm_rel_FEMPTY_REPLICATE,tg_rel_REPLICATE_F]>>
  impl_tac >- (
    simp[wf_fml_def,range_build_cfml,MEM_MAP,PULL_EXISTS,toList_thm]>>
    gvs[EVERY_MEM])>>
  strip_tac>>
  drule_all fml_rel_check_final_list>>
  strip_tac>>
  gvs[]>>
  namedCases_on`res` ["u","rs"]
  >- (
    gvs[]>>
    drule_all scpog_soundness_special>>
    simp[])>>
  namedCases_on`rs` ["r scp"]>>
  drule_all scpog_soundness>>
  strip_tac>>
  drule check_scpsteps_circuit_of>>
  `sc'.root = SOME r ∧ sc'.scp = scp` by
    gvs[check_final_def,check_inputs_scp_def,AllCaseEqs()]>>
  simp[]
QED

(* The same guarantee for DIMACS clauses, passed in the checker's
  representation *)
Theorem check_scp_final_list_conv_sound:
  good_pc pc ∧ pc.nc = LENGTH cfml ∧
  EVERY (EVERY nz_lit) cfml ∧
  EVERY (EVERY (λl. var_lit l ≤ pc.nv)) cfml ∧
  check_scp_final_list ls pc
    (build_cfml_list 1 (conv_cfml cfml) nc) (REPLICATE m F)
    init_sc (REPLICATE n 0) 1 = SOME res ⇒
  case res of
    INL () => unsatisfiable_cnf (set cfml)
  | INR (r,scp) =>
    circuit_of ls = (SOME r, scp) ∧
    models (get_data_vars pc) (sat_scp F r scp) =
      models (get_data_vars pc) {w | satisfies_cnf w (set cfml)} ∧
    decomposable_scp F r scp ∧
    deterministic_scp F r scp
Proof
  strip_tac>>
  qpat_x_assum`check_scp_final_list _ _ _ _ _ _ _ = _` mp_tac>>
  simp[conv_cfml_def,GSYM MAP_MAP_o]>>
  strip_tac>>
  `∀w. satisfies_cfml w (set (MAP to_cclause cfml)) ⇔
     satisfies_cnf w (set cfml)` by (
    rw[satisfies_cfml_def,satisfies_cnf_def,satisfies_fml_gen_def,
      MEM_MAP,PULL_EXISTS]>>
    simp[GSYM EVERY_MEM]>>
    match_mp_tac EVERY_CONG>>rw[]>>
    match_mp_tac satisfies_cclause_to_cclause>>
    gvs[EVERY_MEM,clause_vars_def,MEM_MAP]>>
    metis_tac[])>>
  drule_at (Pos last) check_scp_final_list_sound>>
  impl_tac >- (
    gvs[EVERY_MAP,EVERY_MEM,wf_clause_def,to_cclause_def,vars_clause_def,
      MEM_MAP,SUBSET_DEF,PULL_EXISTS]>>
    rw[]>>
    res_tac>>
    qmatch_asmsub_rename_tac`to_ilit l`>>
    Cases_on`l`>>
    gvs[syntax_helperTheory.to_ilit_def,var_ilit_def]>>
    strip_tac>>
    first_x_assum drule>>
    simp[])>>
  Cases_on`res`>>
  simp[unsatisfiable_cnf_def,satisfiable_cnf_def,EXTENSION]
QED
