(*
  This refines the SCPOG checker to a list-based implementation over the
  shared clause array, with a parallel array of structural tags.
*)
Theory scpog_list
Ancestors
  scpog scpog_check scpog_sweep cnf ccnf ccnf_dm ccnf_list mlvector
Libs
  preamble basis

(* The tag of an id. The clauses of a product are not stored: their ids share
  one value, with the first id, the node and its arguments. *)
Datatype:
  tag = Plain | Struct | Product num num (int vector)
End

(* The negated literals from position i on *)
(* TMC *)
Definition neg_lits_def:
  neg_lits ls i =
  if i < length ls then -sub ls i::neg_lits ls (i+1)
  else []
Termination
  WF_REL_TAC`measure (λ(ls,i). length ls - i)`
End

(* The clause with id i of the product v of ls, whose first id is n *)
Definition pro_clause_def:
  pro_clause n v ls i =
  if i = n then Vector (&v::neg_lits ls 0)
  else Vector [-&v; sub ls (i - (n+1))]
End

(* Between two steps, the clause list holds no clause of a product *)
Definition store_rel_def:
  store_rel fml tg fmlls tgls ⇔
  ∀i.
    case any_el i tgls Plain of
      Product n v ls =>
        n ≤ i ∧ i ≤ n + length ls ∧ 0 < length ls ∧ i ∈ tg ∧
        FLOOKUP fml i = SOME (pro_clause n v ls i) ∧
        any_el i fmlls vcc_none = vcc_none
    | t =>
        (i ∈ tg ⇔ t = Struct) ∧
        case FLOOKUP fml i of
          NONE => any_el i fmlls vcc_none = vcc_none
        | SOME C => any_el i fmlls vcc_none = C
End

(* Store the hints that are clauses of a product, and collect their ids *)
Definition load_hints_def:
  (load_hints fmlls tgls [] loaded = (fmlls,loaded)) ∧
  (load_hints fmlls tgls (i::is) loaded =
    case any_el i tgls Plain of
      Product n v ls =>
        load_hints (insert_vcc_list fmlls i (pro_clause n v ls i)) tgls is
          (i::loaded)
    | _ => load_hints fmlls tgls is loaded)
End

Definition is_rup_tag_list_def:
  is_rup_tag_list is_struct fmlls tgls dml b (C:int list) is =
  if is_struct ⇒ EVERY (λi. any_el i tgls Plain ≠ Plain) is
  then
    let (fmlls1,loaded) = load_hints fmlls tgls is [] in
    let (res,dml',b') = is_rup_list fmlls1 dml b (Vector C) is in
      (res,delete_ids_list vcc_none fmlls1 loaded,dml',b')
  else (F,fmlls,dml,b)
End

Definition is_free_def:
  is_free fmlls tgls i ⇔
  any_el i tgls Plain = Plain ∧ any_el i fmlls vcc_none = vcc_none
End

Definition insert_one_list_def:
  insert_one_list tag fmlls tgls i (c:int list) =
  if is_free fmlls tgls i
  then
    SOME (insert_vcc_list fmlls i (Vector c), update_resize tgls Plain tag i)
  else NONE
End

Definition insert_list_list_def:
  (insert_list_list tag fmlls tgls i [] = SOME (fmlls,tgls)) ∧
  (insert_list_list tag fmlls tgls i (c::cs) =
    case insert_one_list tag fmlls tgls i c of
      NONE => NONE
    | SOME (fmlls',tgls') => insert_list_list tag fmlls' tgls' (i+1) cs)
End

(* Give the ids from i to m the tag, if they are free *)
Definition tag_ids_list_def:
  tag_ids_list tag fmlls tgls i m =
  if m < i:num then SOME tgls
  else if is_free fmlls tgls i
  then tag_ids_list tag fmlls (update_resize tgls Plain tag i) (i+1) m
  else NONE
Termination
  WF_REL_TAC`measure (λ(tag,fmlls,tgls,i,m). m + 1 - i)`
End

(* A product without arguments has only the clause [v]. It is stored, because
  the final check looks for the clause of the root. *)
Definition insert_pro_list_def:
  insert_pro_list fmlls tgls n v ls =
  if length ls = 0 then insert_one_list Struct fmlls tgls n [&v]
  else
    OPTION_MAP (λtgls'. (fmlls,tgls'))
      (tag_ids_list (Product n v ls) fmlls tgls n (n + length ls))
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
    else if any_el i tgls Plain ≠ Plain then NONE
    else if any_el i fmlls vcc_none = vcc_none then NONE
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
      (T, fmlls1, dml', b') =>
      if EVERY (λi. ¬is_fresh pc sc (var_ilit i) ∧ i ≠ 0) c
      then
        (case
          insert_one_list (if is_struct then Struct else Plain) fmlls1 tgls n c
        of
          NONE => NONE
        | SOME (fmlls', tgls') => SOME (fmlls', tgls', sc, dml', b'))
      else NONE
    | _ => NONE)
  | ArbDel ls =>
    OPTION_MAP (λfmlls'. (fmlls', tgls, sc, dml, b))
      (arb_delete_list pc.nc tgls ls fmlls)
  | DeclPro n v ls =>
    if check_pro pc sc v ls
    then
      let vec = Vector ls in
      (case insert_pro_list fmlls tgls n v vec of
        NONE => NONE
      | SOME (fmlls', tgls') =>
        let (dml', b') = resize_dm dml b vec in
        let (dml'', b'') = resize_dm dml' b' (Vector [&v]) in
        SOME (fmlls', tgls', add_node sc v (Pro vec), dml'', b''))
    else NONE
  | DeclSum n v l1 l2 i0 =>
    (case is_rup_tag_list T fmlls tgls dml b [-l1;-l2] i0 of
      (T, fmlls1, dml', b') =>
      (case declare_sum pc sc v l1 l2 of
        SOME (cs, sc') =>
          (case insert_list_list Struct fmlls1 tgls n cs of
            NONE => NONE
          | SOME (fmlls', tgls') =>
            let (dml'', b'') = resize_dm_cls dml' b' cs in
            SOME (fmlls', tgls', sc', dml'', b''))
      | NONE => NONE)
    | _ => NONE)
  | DeclSko n v ls =>
    (case declare_sko pc sc v ls of
      SOME (cT, sc') =>
        (case insert_one_list Struct fmlls tgls n cT of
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

Theorem neg_lits_thm:
  ∀ls i. neg_lits ls i = MAP (λl. -l) (DROP i (toList ls))
Proof
  ho_match_mp_tac neg_lits_ind>>
  rpt gen_tac>>
  strip_tac>>
  once_rewrite_tac[neg_lits_def]>>
  reverse IF_CASES_TAC
  >- simp[DROP_LENGTH_TOO_LONG,length_toList]>>
  gvs[DROP_EL_CONS,length_toList,EL_toList]
QED

Theorem mk_pro_pro_clause:
  n ≤ i ∧ i ≤ n + length ls ⇒
  Vector (EL (i-n) (mk_pro v (toList ls))) = pro_clause n v ls i
Proof
  strip_tac>>
  `∃k. i = n + k` by metis_tac[LESS_EQ_EXISTS]>>
  Cases_on`k`>>
  gvs[mk_pro_def,mk_sko_def,pro_clause_def,neg_lits_thm,EL_MAP,length_toList,
    EL_toList]
QED

Theorem wf_clause_mk_pro:
  check_pro pc sc v ls ⇒
  EVERY wf_clause (mk_pro v ls)
Proof
  rw[check_pro_def,mk_pro_def,mk_sko_def,wf_clause_def,EVERY_MEM,MEM_MAP]>>
  rw[MEM_MAP]>>
  strip_tac>>
  gvs[]
QED

Theorem LENGTH_pro_clause:
  0 < length ls ⇒
  1 < LENGTH (toList (pro_clause n v ls i))
Proof
  rw[pro_clause_def,length_def,neg_lits_thm,length_toList]
QED

Theorem store_rel_Plain:
  fml_rel fml fmlls ⇒
  store_rel fml {} fmlls (REPLICATE m Plain)
Proof
  rw[store_rel_def,fml_rel_def]>>
  `any_el i (REPLICATE m Plain) Plain = Plain` by
    rw[any_el_ALT,EL_REPLICATE]>>
  first_x_assum (qspec_then`i` mp_tac)>>
  simp[]
QED

Theorem store_rel_not_tagged:
  store_rel fml tg fmlls tgls ∧ i ∉ tg ⇒
  any_el i tgls Plain = Plain
Proof
  rw[store_rel_def]>>
  first_x_assum (qspec_then`i` mp_tac)>>
  Cases_on`any_el i tgls Plain`>>
  simp[]
QED

Theorem store_rel_untagged:
  store_rel fml tg fmlls tgls ∧ any_el i tgls Plain = Plain ⇒
  i ∉ tg ∧
  any_el i fmlls vcc_none =
    case FLOOKUP fml i of NONE => vcc_none | SOME C => C
Proof
  rw[store_rel_def]>>
  first_x_assum (qspec_then`i` mp_tac)>>
  Cases_on`FLOOKUP fml i`>>
  simp[]
QED

Theorem is_free_NONE:
  store_rel fml tg fmlls tgls ∧ wf_fml fml ∧
  is_free fmlls tgls i ⇒
  FLOOKUP fml i = NONE
Proof
  rw[store_rel_def,is_free_def]>>
  first_x_assum (qspec_then`i` mp_tac)>>
  rw[]>>
  Cases_on`FLOOKUP fml i`>>
  gvs[wf_fml_def,FRANGE_FLOOKUP,PULL_EXISTS]>>
  first_x_assum drule>>
  simp[wf_clause_def,vcc_none_def,toList_thm]
QED

Theorem any_el_load_hints:
  ∀is fmlls loaded fmlls' loaded'.
  load_hints fmlls tgls is loaded = (fmlls',loaded') ⇒
  (∀i. any_el i fmlls' vcc_none =
    case any_el i tgls Plain of
      Product n v ls =>
        if MEM i is then pro_clause n v ls i else any_el i fmlls vcc_none
    | _ => any_el i fmlls vcc_none) ∧
  (∀i. MEM i loaded' ⇔
    MEM i loaded ∨ MEM i is ∧ ∃n v ls. any_el i tgls Plain = Product n v ls)
Proof
  Induct
  >- (
    rw[load_hints_def]>>
    TOP_CASE_TAC>>
    simp[])>>
  rpt gen_tac>>
  qmatch_goalsub_rename_tac`load_hints fmlls tgls (k::ks) loaded`>>
  simp[load_hints_def]>>
  Cases_on`any_el k tgls Plain`>>
  simp[]>>
  strip_tac>>
  first_x_assum drule>>
  strip_tac>>
  CONJ_TAC>>
  qx_gen_tac`i`>>
  Cases_on`i = k`>>
  gvs[insert_vcc_list_def,any_el_update_resize]
QED

(* The clause list has all clauses but those of products *)
Theorem store_rel_fml_rel:
  store_rel fml tg fmlls tgls ⇒
  fml_rel
    (DRESTRICT fml {i | ∀n v ls. any_el i tgls Plain ≠ Product n v ls})
    fmlls
Proof
  rw[store_rel_def,fml_rel_def]>>
  rename1`FLOOKUP _ i`>>
  first_x_assum (qspec_then`i` mp_tac)>>
  Cases_on`any_el i tgls Plain`>>
  rw[FLOOKUP_DRESTRICT]
QED

(* The clauses for the hints are in the list after loading *)
Theorem fml_rel_load_hints:
  store_rel fml tg fmlls tgls ∧
  load_hints fmlls tgls is [] = (fmlls',loaded) ⇒
  fml_rel
    (DRESTRICT fml
      {i | MEM i is ∨ ∀n v ls. any_el i tgls Plain ≠ Product n v ls})
    fmlls'
Proof
  rw[store_rel_def,fml_rel_def]>>
  drule any_el_load_hints>>
  rw[]>>
  rename1`FLOOKUP _ i`>>
  last_x_assum (qspec_then`i` mp_tac)>>
  Cases_on`any_el i tgls Plain`>>
  rw[FLOOKUP_DRESTRICT]>>
  gvs[]
QED

Theorem store_rel_unload:
  store_rel fml tg fmlls tgls ∧
  load_hints fmlls tgls is [] = (fmlls',loaded) ⇒
  store_rel fml tg (delete_ids_list vcc_none fmlls' loaded) tgls
Proof
  rw[store_rel_def]>>
  drule any_el_load_hints>>
  rw[any_el_delete_ids_list]>>
  last_x_assum (qspec_then`i` mp_tac)>>
  Cases_on`any_el i tgls Plain`>>
  rw[]
QED

Theorem is_rup_tag_list:
  store_rel fml tg fmlls tgls ∧
  dm_rel dm dml b ∧
  is_rup_tag_list is_struct fmlls tgls dml b C is = (T,fmlls',dml',b') ⇒
  is_rup_tag is_struct fml tg is C ∧
  store_rel fml tg fmlls' tgls ∧
  ∃dm'. dm_rel dm' dml' b'
Proof
  simp[is_rup_tag_list_def]>>
  IF_CASES_TAC>>
  simp[]>>
  strip_tac>>
  rpt (pairarg_tac>>gvs[])>>
  drule_all fml_rel_load_hints>>
  strip_tac>>
  drule_all store_rel_unload>>
  strip_tac>>
  drule_all is_rup_list>>
  strip_tac>>
  rw[is_rup_tag_def]
  >- (
    gvs[EVERY_MEM]>>
    rw[]>>
    rename1`MEM i is`>>
    first_x_assum drule>>
    qpat_x_assum`store_rel fml tg fmlls tgls` mp_tac>>
    rw[store_rel_def]>>
    first_x_assum (qspec_then`i` mp_tac)>>
    Cases_on`any_el i tgls Plain`>>
    gvs[])
  >- (
    qpat_x_assum`is_rup _ _ _` mp_tac>>
    DEP_REWRITE_TAC[is_rup_DRESTRICT]>>
    simp[EVERY_MEM])>>
  metis_tac[]
QED

Theorem insert_one_list:
  store_rel fml tg fmlls tgls ∧ wf_fml fml ∧
  insert_one_list (if tag then Struct else Plain) fmlls tgls i c =
    SOME (fmlls',tgls') ⇒
  ∃fml' tg'.
    insert_one tag fml tg i c = SOME (fml',tg') ∧
    store_rel fml' tg' fmlls' tgls'
Proof
  strip_tac>>
  gvs[insert_one_list_def,insert_one_def]>>
  drule_all is_free_NONE>>
  simp[]>>
  strip_tac>>
  fs[store_rel_def,insert_vcc_list_def,any_el_update_resize,FLOOKUP_UPDATE]>>
  qx_gen_tac`k`>>
  Cases_on`k = i`>>
  gvs[]
  >- (Cases_on`tag`>>simp[])>>
  first_x_assum (qspec_then`k` mp_tac)>>
  Cases_on`any_el k tgls Plain`>>
  rw[]
QED

Theorem wf_fml_FUPDATE:
  wf_fml fml ∧ wf_clause (toList c) ⇒
  wf_fml (fml |+ (i,c))
Proof
  rw[wf_fml_def,FRANGE_FLOOKUP,FLOOKUP_UPDATE]>>
  gvs[AllCaseEqs()]>>
  metis_tac[]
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

Theorem insert_one_list_Struct =
  insert_one_list |> Q.GEN`tag` |> Q.SPEC`T` |> SIMP_RULE std_ss [];

Theorem insert_list_list:
  ∀cs fml fmlls tg tgls i.
  store_rel fml tg fmlls tgls ∧ wf_fml fml ∧
  EVERY wf_clause cs ∧
  insert_list_list Struct fmlls tgls i cs = SOME (fmlls',tgls') ⇒
  ∃fml' tg'.
    insert_list T fml tg i cs = SOME (fml',tg') ∧
    store_rel fml' tg' fmlls' tgls'
Proof
  Induct>>rw[insert_list_def,insert_list_list_def]>>
  gvs[AllCaseEqs()]>>
  drule_all insert_one_list_Struct>>
  strip_tac>>simp[]>>
  first_x_assum irule>>
  metis_tac[wf_fml_insert_one]
QED

Theorem store_rel_Product:
  store_rel fml tg fmlls tgls ∧ is_free fmlls tgls i ∧
  n ≤ i ∧ i ≤ n + length ls ∧ 0 < length ls ⇒
  store_rel (fml |+ (i,pro_clause n v ls i)) (i INSERT tg) fmlls
    (update_resize tgls Plain (Product n v ls) i)
Proof
  strip_tac>>
  fs[store_rel_def,any_el_update_resize,FLOOKUP_UPDATE]>>
  qx_gen_tac`k`>>
  Cases_on`k = i`>>
  gvs[is_free_def]>>
  first_x_assum (qspec_then`k` mp_tac)>>
  Cases_on`any_el k tgls Plain`>>
  rw[]
QED

Theorem tag_ids_list:
  ∀i fml tg tgls.
  store_rel fml tg fmlls tgls ∧ wf_fml fml ∧
  n ≤ i ∧ i ≤ n + length ls + 1 ∧ 0 < length ls ∧
  EVERY wf_clause (mk_pro v (toList ls)) ∧
  tag_ids_list (Product n v ls) fmlls tgls i (n + length ls) = SOME tgls' ⇒
  ∃fml' tg'.
    insert_list T fml tg i (DROP (i-n) (mk_pro v (toList ls))) =
      SOME (fml',tg') ∧
    store_rel fml' tg' fmlls tgls'
Proof
  Induct_on`n + length ls + 1 - i`>>
  rw[]>>
  `LENGTH (mk_pro v (toList ls)) = length ls + 1` by
    simp[mk_pro_def,mk_sko_def,length_toList]>>
  qpat_x_assum`tag_ids_list _ _ _ _ _ = _` mp_tac>>
  simp[Once tag_ids_list_def]
  >- (
    rw[]>>
    simp[DROP_LENGTH_TOO_LONG,insert_list_def])>>
  strip_tac>>
  drule_all is_free_NONE>>
  strip_tac>>
  `Vector (EL (i-n) (mk_pro v (toList ls))) = pro_clause n v ls i` by
    simp[mk_pro_pro_clause]>>
  `wf_clause (EL (i-n) (mk_pro v (toList ls)))` by gvs[EVERY_EL]>>
  simp[DROP_EL_CONS,insert_list_def,insert_one_def]>>
  `wf_fml (fml |+ (i,pro_clause n v ls i))` by
    metis_tac[wf_fml_FUPDATE,toList_thm]>>
  `store_rel (fml |+ (i,pro_clause n v ls i)) (i INSERT tg) fmlls
    (update_resize tgls Plain (Product n v ls) i)` by
    (irule store_rel_Product>>simp[])>>
  first_x_assum (qspecl_then[`n`,`ls`,`i+1`] mp_tac)>>
  impl_tac >- simp[]>>
  disch_then drule>>
  simp[]
QED

Theorem insert_pro_list:
  store_rel fml tg fmlls tgls ∧ wf_fml fml ∧
  EVERY wf_clause (mk_pro v ls) ∧
  insert_pro_list fmlls tgls n v (Vector ls) = SOME (fmlls',tgls') ⇒
  ∃fml' tg'.
    insert_list T fml tg n (mk_pro v ls) = SOME (fml',tg') ∧
    store_rel fml' tg' fmlls' tgls'
Proof
  rw[insert_pro_list_def]
  >- (
    gvs[length_def,mk_pro_def,mk_sko_def]>>
    drule_all insert_one_list_Struct>>
    strip_tac>>
    simp[insert_list_def])>>
  drule_at (Pos last) tag_ids_list>>
  gvs[length_def,toList_thm]>>
  `0 < LENGTH ls` by simp[LENGTH_NON_NIL]>>
  disch_then drule>>
  simp[]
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

Theorem store_rel_delete_list:
  store_rel fml tg fmlls tgls ∧ any_el i tgls Plain = Plain ⇒
  store_rel (fml \\ i) tg (delete_list vcc_none fmlls i) tgls
Proof
  rw[store_rel_def]>>
  rename1`any_el k tgls Plain`>>
  first_x_assum (qspec_then`k` mp_tac)>>
  Cases_on`i = k`>>
  gvs[DOMSUB_FLOOKUP_THM,any_el_delete_list]
QED

Theorem arb_delete_list:
  ∀ls fml fmlls.
  store_rel fml tg fmlls tgls ∧
  arb_delete_list nc tgls ls fmlls = SOME fmlls' ⇒
  ∃fml'.
    arb_delete nc tg ls fml = SOME fml' ∧
    store_rel fml' tg fmlls' tgls
Proof
  Induct>>rw[arb_delete_def,arb_delete_list_def]
  >- simp[]>>
  qmatch_asmsub_rename_tac`any_el i tgls Plain`>>
  drule_all store_rel_untagged>>
  strip_tac>>
  Cases_on`FLOOKUP fml i`>>gvs[]>>
  metis_tac[store_rel_delete_list]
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
    gvs[declare_pro_def]>>
    metis_tac[wf_clause_mk_pro])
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
  store_rel fml tg fmlls tgls ∧ wf_fml fml ∧
  dm_rel dm dml b ∧
  check_scpstep_list scpstep pc fmlls tgls sc dml b =
    SOME (fmlls',tgls',sc',dml',b') ⇒
  ∃fml' tg' dm'.
    check_scpstep pc fml tg sc scpstep = SOME (fml',tg',sc') ∧
    store_rel fml' tg' fmlls' tgls' ∧
    dm_rel dm' dml' b'
Proof
  strip_tac>>
  Cases_on`scpstep`>>
  gvs[check_scpstep_list_def,check_scpstep_def,AllCaseEqs(),SF SFY_ss]
  >- ( (* RupAdd *)
    drule_all is_rup_tag_list>>strip_tac>>
    qpat_x_assum`store_rel _ _ fmlls tgls` kall_tac>>
    drule_all insert_one_list>>strip_tac>>
    simp[]>>metis_tac[])
  >- ( (* ArbDel *)
    drule_all arb_delete_list>>strip_tac>>
    simp[]>>metis_tac[])
  >- ( (* DeclPro *)
    rpt (pairarg_tac>>gvs[])>>
    rename1`check_pro pc sc v ls`>>
    drule wf_clause_mk_pro>>strip_tac>>
    drule_all insert_pro_list>>strip_tac>>
    gvs[declare_pro_def,resize_dm_def]>>
    drule_all dm_rel_reset_dm_list>>strip_tac>>
    qpat_x_assum`dm_rel dm dml b` kall_tac>>
    drule_all dm_rel_reset_dm_list>>
    metis_tac[])
  >- ( (* DeclSum *)
    pairarg_tac>>gvs[]>>
    drule_all is_rup_tag_list>>strip_tac>>
    qpat_x_assum`store_rel _ _ fmlls tgls` kall_tac>>
    `EVERY wf_clause cs` by
      gvs[declare_sum_def,mk_sum_def,check_sum_def,wf_clause_def]>>
    drule_all insert_list_list>>strip_tac>>
    drule_at (Pos last) resize_dm_cls>>
    disch_then drule>>strip_tac>>
    simp[]>>metis_tac[])
  >- ( (* DeclSko *)
    pairarg_tac>>gvs[]>>
    drule_all insert_one_list_Struct>>strip_tac>>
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

(* The entries of a product are in range, and its literals are below sz *)
Definition tgs_ok_def:
  tgs_ok tgls sz ⇔
  ∀i.
    case any_el i tgls Plain of
      Product n v ls =>
        n ≤ i ∧ i ≤ n + length ls ∧ v < sz ∧ bnd_clause ls sz
    | _ => T
End

Definition store_ok_def:
  store_ok fmlls tgls dml b ⇔
  dm_ok fmlls dml b ∧ tgs_ok tgls (LENGTH dml)
End

Theorem tgs_ok_REPLICATE[simp]:
  tgs_ok (REPLICATE m Plain) sz
Proof
  rw[tgs_ok_def,any_el_ALT,EL_REPLICATE]>>
  rw[]
QED

Theorem tgs_ok_le:
  tgs_ok tgls n ∧ n ≤ n' ⇒
  tgs_ok tgls n'
Proof
  rw[tgs_ok_def]>>
  first_x_assum (qspec_then`i` mp_tac)>>
  Cases_on`any_el i tgls Plain`>>
  rw[]>>
  metis_tac[bnd_clause_le]
QED

Theorem tgs_ok_update_resize:
  tgs_ok tgls sz ∧
  (∀n v ls. t = Product n v ls ⇒
    n ≤ i ∧ i ≤ n + length ls ∧ v < sz ∧ bnd_clause ls sz) ⇒
  tgs_ok (update_resize tgls Plain t i) sz
Proof
  rw[tgs_ok_def,any_el_update_resize]>>
  rw[]>>
  Cases_on`t`>>
  gvs[]
QED

Theorem bnd_clause_pro_clause:
  n ≤ i ∧ i ≤ n + length ls ∧ v < sz ∧ bnd_clause ls sz ⇒
  bnd_clause (pro_clause n v ls i) sz
Proof
  rw[pro_clause_def]
  >- (
    gvs[bnd_clause_EVERY,toList_thm,neg_lits_thm,EVERY_MAP,integerTheory.INT_ABS_NEG])>>
  gvs[bnd_clause_def]>>
  rw[length_def,NUMERAL_LESS_THM]>>
  simp[sub_def,integerTheory.INT_ABS_NEG]
QED

Theorem bnd_fml_load_hints:
  ∀is fmlls loaded.
  bnd_fml fmlls sz ∧ tgs_ok tgls sz ∧
  load_hints fmlls tgls is loaded = (fmlls',loaded') ⇒
  bnd_fml fmlls' sz
Proof
  Induct>>
  rw[load_hints_def]
  >- simp[]>>
  gvs[AllCaseEqs()]>>
  first_x_assum irule>>
  first_x_assum (irule_at Any)>>
  simp[]>>
  irule bnd_fml_insert_vcc_list>>
  simp[]>>
  irule bnd_clause_pro_clause>>
  rename1`any_el i tgls Plain`>>
  fs[tgs_ok_def]>>
  first_x_assum (qspec_then`i` mp_tac)>>
  simp[]
QED

Theorem store_ok_is_rup_tag_list:
  store_ok fmlls tgls dml b ∧
  is_rup_tag_list is_struct fmlls tgls dml b C is = (T,fmlls',dml',b') ⇒
  store_ok fmlls' tgls dml' b' ∧
  bnd_clause (Vector C) (LENGTH dml')
Proof
  simp[is_rup_tag_list_def]>>
  IF_CASES_TAC>>
  simp[]>>
  strip_tac>>
  rpt (pairarg_tac>>gvs[])>>
  gvs[store_ok_def]>>
  `dm_ok fmlls1 dml b` by (
    gvs[dm_ok_def]>>
    metis_tac[bnd_fml_load_hints])>>
  drule_all dm_ok_is_rup_list>>
  `LENGTH dml ≤ LENGTH dml'` by
    metis_tac[dm_ok_def,bnd_fml_is_rup_list]>>
  strip_tac>>
  gvs[dm_ok_def,bnd_fml_delete_ids_list]>>
  metis_tac[tgs_ok_le]
QED

Theorem tgs_ok_tag_ids_list:
  ∀tag fmlls tgls i m.
  tag = Product n v ls ∧ m = n + length ls ∧
  n ≤ i ∧ v < sz ∧ bnd_clause ls sz ∧ tgs_ok tgls sz ∧
  tag_ids_list tag fmlls tgls i m = SOME tgls' ⇒
  tgs_ok tgls' sz
Proof
  ho_match_mp_tac tag_ids_list_ind>>
  rpt gen_tac>>
  strip_tac>>
  once_rewrite_tac[tag_ids_list_def]>>
  rw[]>>
  gvs[]>>
  first_x_assum irule>>
  simp[tgs_ok_update_resize]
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

Theorem store_ok_insert_one_list:
  store_ok fmlls tgls dml b ∧ bnd_clause (Vector c) (LENGTH dml) ∧
  insert_one_list (if tag then Struct else Plain) fmlls tgls i c =
    SOME (fmlls',tgls') ⇒
  store_ok fmlls' tgls' dml b
Proof
  simp[store_ok_def,dm_ok_def]>>
  strip_tac>>
  conj_tac
  >- metis_tac[bnd_fml_insert_one_list]>>
  gvs[insert_one_list_def]>>
  irule tgs_ok_update_resize>>
  rw[]
QED

Theorem store_ok_insert_one_list_Struct =
  store_ok_insert_one_list |> Q.GEN`tag` |> Q.SPEC`T` |> SIMP_RULE std_ss [];

Theorem store_ok_insert_list_list:
  ∀cs fmlls tgls i.
  store_ok fmlls tgls dml b ∧
  EVERY (λc. bnd_clause (Vector c) (LENGTH dml)) cs ∧
  insert_list_list Struct fmlls tgls i cs = SOME (fmlls',tgls') ⇒
  store_ok fmlls' tgls' dml b
Proof
  Induct>>rw[insert_list_list_def]>>
  gvs[AllCaseEqs()]>>
  metis_tac[store_ok_insert_one_list_Struct]
QED

Theorem store_ok_insert_pro_list:
  store_ok fmlls tgls dml b ∧
  bnd_clause ls (LENGTH dml) ∧ bnd_clause (Vector [&v]) (LENGTH dml) ∧
  insert_pro_list fmlls tgls n v ls = SOME (fmlls',tgls') ⇒
  store_ok fmlls' tgls' dml b
Proof
  rw[insert_pro_list_def]
  >- metis_tac[store_ok_insert_one_list_Struct]>>
  gvs[store_ok_def]>>
  irule tgs_ok_tag_ids_list>>
  first_x_assum (irule_at Any)>>
  gvs[bnd_clause_EVERY,toList_thm]
QED

Theorem store_ok_resize_dm:
  store_ok fmlls tgls dml b ∧
  resize_dm dml b v = (dml',b') ⇒
  store_ok fmlls tgls dml' b' ∧
  bnd_clause v (LENGTH dml') ∧ LENGTH dml ≤ LENGTH dml'
Proof
  strip_tac>>
  imp_res_tac resize_dm_LENGTH>>
  imp_res_tac bnd_clause_resize_dm>>
  gvs[store_ok_def,dm_ok_def]>>
  metis_tac[stamps_ok_resize_dm,bnd_fml_le,tgs_ok_le]
QED

Theorem store_ok_resize_dm_cls:
  store_ok fmlls tgls dml b ∧
  resize_dm_cls dml b cs = (dml',b') ⇒
  store_ok fmlls tgls dml' b' ∧
  EVERY (λc. bnd_clause (Vector c) (LENGTH dml')) cs
Proof
  strip_tac>>
  drule resize_dm_cls_bnd>>
  strip_tac>>
  gvs[store_ok_def,dm_ok_def]>>
  metis_tac[bnd_fml_le,tgs_ok_le]
QED

Theorem check_scpstep_list_store_ok:
  store_ok fmlls tgls dml b ∧
  check_scpstep_list scpstep pc fmlls tgls sc dml b =
    SOME (fmlls',tgls',sc',dml',b') ⇒
  store_ok fmlls' tgls' dml' b'
Proof
  strip_tac>>
  Cases_on`scpstep`>>
  gvs[check_scpstep_list_def,AllCaseEqs()]
  >- ( (* RupAdd *)
    drule_all store_ok_is_rup_tag_list>>
    strip_tac>>
    drule_all store_ok_insert_one_list>>
    simp[])
  >- ( (* ArbDel *)
    gvs[store_ok_def,dm_ok_def]>>
    metis_tac[bnd_fml_arb_delete_list])
  >- ( (* DeclPro *)
    rpt (pairarg_tac>>gvs[])>>
    drule_all store_ok_resize_dm>>strip_tac>>
    qpat_x_assum`store_ok _ _ dml b` kall_tac>>
    drule_all store_ok_resize_dm>>strip_tac>>
    irule store_ok_insert_pro_list>>
    first_x_assum (irule_at (Pos last))>>
    metis_tac[bnd_clause_le])
  >- ( (* DeclSum *)
    pairarg_tac>>gvs[]>>
    drule_all store_ok_is_rup_tag_list>>strip_tac>>
    qpat_x_assum`store_ok _ _ dml b` kall_tac>>
    drule_all store_ok_resize_dm_cls>>strip_tac>>
    metis_tac[store_ok_insert_list_list])>>
  (* DeclSko *)
  pairarg_tac>>gvs[]>>
  drule_all store_ok_resize_dm>>strip_tac>>
  metis_tac[store_ok_insert_one_list_Struct]
QED

(* The input clauses stay, and are not structural *)
Definition inputs_ok_def:
  inputs_ok nc fml tg ⇔
  ∀i. 1 ≤ i ∧ i ≤ nc:num ⇒ FLOOKUP fml i ≠ NONE ∧ i ∉ tg
End

Theorem inputs_ok_build_cfml:
  inputs_ok (LENGTH fml) (build_cfml 1 (MAP Vector fml)) {}
Proof
  rw[inputs_ok_def,build_cfml_def,lookup_build_fml]
QED

Theorem inputs_ok_insert_one:
  inputs_ok nc fml tg ∧
  insert_one b fml tg n C = SOME (fml',tg') ⇒
  inputs_ok nc fml' tg'
Proof
  rw[inputs_ok_def,insert_one_def]>>
  gvs[AllCaseEqs(),FLOOKUP_UPDATE]>>
  rw[]>>
  metis_tac[]
QED

Theorem inputs_ok_insert_list:
  ∀cs n fml tg.
  inputs_ok nc fml tg ∧
  insert_list b fml tg n cs = SOME (fml',tg') ⇒
  inputs_ok nc fml' tg'
Proof
  Induct>>rw[insert_list_def]>>
  gvs[AllCaseEqs()]>>
  metis_tac[inputs_ok_insert_one]
QED

Theorem inputs_ok_arb_delete:
  ∀ls fml.
  inputs_ok nc fml tg ∧
  arb_delete nc tg ls fml = SOME fml' ⇒
  inputs_ok nc fml' tg
Proof
  Induct>>rw[arb_delete_def]>>
  gvs[AllCaseEqs()]>>
  first_x_assum irule>>
  first_x_assum (irule_at Any)>>
  gvs[inputs_ok_def,DOMSUB_FLOOKUP_THM]>>
  rw[]>>
  gvs[]
QED

Theorem check_scpstep_inputs_ok:
  inputs_ok pc.nc fml tg ∧
  check_scpstep pc fml tg sc scpstep = SOME (fml',tg',sc') ⇒
  inputs_ok pc.nc fml' tg'
Proof
  strip_tac>>
  Cases_on`scpstep`>>
  gvs[check_scpstep_def,AllCaseEqs()]>>
  metis_tac[inputs_ok_insert_one,inputs_ok_insert_list,inputs_ok_arb_delete]
QED

Theorem check_scpsteps_list:
  ∀scpsteps fml fmlls tg tgls sc dm dml b.
  store_rel fml tg fmlls tgls ∧ wf_fml fml ∧ inputs_ok pc.nc fml tg ∧
  dm_rel dm dml b ∧
  check_scpsteps_list scpsteps pc fmlls tgls sc dml b =
    SOME (fmlls',tgls',sc',dml',b') ⇒
  ∃fml' tg'.
    check_scpsteps pc fml tg sc scpsteps = SOME (fml',tg',sc') ∧
    store_rel fml' tg' fmlls' tgls' ∧ wf_fml fml' ∧
    inputs_ok pc.nc fml' tg'
Proof
  Induct>>rw[check_scpsteps_list_def,check_scpsteps_def]>>
  gvs[AllCaseEqs()]>>
  drule_all check_scpstep_list>>
  strip_tac>>simp[]>>
  first_x_assum irule>>
  metis_tac[check_scpstep_wf_fml,check_scpstep_inputs_ok]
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

(* The final check looks only for the empty clause and for a unit clause. They
  are never clauses of a product, as those have at least two literals. *)
Theorem store_rel_MEM:
  store_rel fml tg fmlls tgls ∧
  LENGTH (toList C) ≤ 1 ∧ C ≠ vcc_none ⇒
  (MEM C fmlls ⇔ C ∈ FRANGE fml)
Proof
  strip_tac>>
  drule store_rel_fml_rel>>
  strip_tac>>
  drule_all fml_rel_MEM>>
  rw[FRANGE_FLOOKUP,FLOOKUP_DRESTRICT]>>
  eq_tac>>
  rw[]
  >- metis_tac[]>>
  first_assum (irule_at Any)>>
  rpt strip_tac>>
  qpat_x_assum`store_rel _ _ _ _`
    (qspec_then`k` mp_tac o REWRITE_RULE[store_rel_def])>>
  simp[]>>
  strip_tac>>
  `¬(0 < length ls)` by metis_tac[LENGTH_pro_clause,NOT_LESS]>>
  gvs[]
QED

Definition is_unit_def:
  is_unit (r:int) v ⇔ length v = 1 ∧ sub_unsafe v 0 = r
End

Theorem is_unit_eq:
  is_unit r v ⇔ v = Vector [r]
Proof
  namedCases_on`v` ["l"]>>
  simp[is_unit_def,length_def,sub_unsafe_def]>>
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

(* The clauses with an id from i to n *)
(* TMC *)
Definition input_clauses_def:
  input_clauses i n fmlls =
    if n < i then []
    else
      let v = any_el i fmlls vcc_none in
      if v = vcc_none then input_clauses (i+1) n fmlls
      else v::input_clauses (i+1) n fmlls
Termination
  WF_REL_TAC`measure (λ(a,b,_). b+1-a)`
End

Theorem MEM_input_clauses:
  ∀i n fmlls.
  MEM v (input_clauses i n fmlls) ⇔
  ∃k. i ≤ k ∧ k ≤ n ∧ any_el k fmlls vcc_none = v ∧ v ≠ vcc_none
Proof
  ho_match_mp_tac input_clauses_ind>>
  rw[]>>
  once_rewrite_tac[input_clauses_def]>>
  Cases_on`n < i`
  >- (
    simp[]>>
    metis_tac[NOT_LESS,LESS_EQ_TRANS])>>
  `∀k. i ≤ k ⇔ k = i ∨ i + 1 ≤ k` by simp[]>>
  rw[]>>
  metis_tac[NOT_LESS]
QED

Theorem store_rel_input_clauses:
  store_rel fml tg fmlls tgls ∧ wf_fml fml ∧ inputs_ok nc fml tg ⇒
  set (MAP toList (input_clauses 1 nc fmlls)) = get_input_fml nc fml
Proof
  rw[EXTENSION,MEM_MAP,MEM_input_clauses,get_input_fml_def]>>
  `∀k v. 1 ≤ k ∧ k ≤ nc ⇒
    (any_el k fmlls vcc_none = v ∧ v ≠ vcc_none ⇔ FLOOKUP fml k = SOME v)` by (
    rpt strip_tac>>
    `FLOOKUP fml k ≠ NONE ∧ k ∉ tg` by fs[inputs_ok_def]>>
    drule_all store_rel_not_tagged>>
    strip_tac>>
    drule_all store_rel_untagged>>
    Cases_on`FLOOKUP fml k`>>
    gvs[]>>
    rename1`FLOOKUP fml k = SOME c`>>
    `c ≠ vcc_none` by (
      strip_tac>>
      gvs[wf_fml_def,FRANGE_FLOOKUP,PULL_EXISTS]>>
      first_x_assum drule>>
      simp[wf_clause_def,vcc_none_def,toList_thm])>>
    metis_tac[])>>
  metis_tac[]
QED

Definition check_inputs_scp_list_def:
  check_inputs_scp_list r pc scp fmlls =
  if check_circuit r pc.nv scp (input_clauses 1 pc.nc fmlls)
  then SOME (INR r)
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

Theorem store_rel_check_inputs_scp_list:
  store_rel fml tg fmlls tgls ∧ wf_fml fml ∧ inputs_ok pc.nc fml tg ∧
  good_pc pc ∧ conf_inv pc sc ∧ r ≠ 0 ∧
  is_data_ext_lit_run pc sc.Ev r ⇒
  check_inputs_scp_list r pc sc.scp fmlls =
  check_inputs_scp r pc sc.scp fml
Proof
  strip_tac>>
  drule_all check_circuit_thm>>
  drule_all store_rel_input_clauses>>
  disch_then (assume_tac o SYM)>>
  strip_tac>>
  simp[check_inputs_scp_list_def,check_inputs_scp_def,
    EVERY_MEM,MEM_MAP,PULL_EXISTS]
QED

Theorem store_rel_check_final_list:
  store_rel fml tg fmlls tgls ∧ wf_fml fml ∧ inputs_ok pc.nc fml tg ∧
  good_pc pc ∧ conf_inv pc sc ⇒
  check_final_list pc sc fmlls =
  check_final pc sc fml
Proof
  strip_tac>>
  `∀c. LENGTH c ≤ 1 ∧ c ≠ [0] ⇒
    (MEM (Vector c) fmlls ⇔ Vector c ∈ FRANGE fml)` by (
    rw[]>>
    irule store_rel_MEM>>
    simp[vcc_none_def,toList_thm]>>
    metis_tac[])>>
  simp[check_final_list_def,check_final_def,contains_unit_list,
    contains_emp_list_def,contains_emp_list_aux]>>
  TOP_CASE_TAC>>
  rw[]>>
  irule store_rel_check_inputs_scp_list>>
  metis_tac[]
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
    (build_cfml_list 1 (MAP Vector fml) nc) (REPLICATE m Plain)
    init_sc (REPLICATE n 0) 1 = SOME res ⇒
  case res of
    INL () => {w | satisfies_cfml w (set fml)} = {}
  | INR r =>
    ∃scp.
    circuit_of ls = (SOME r, scp) ∧
    models (get_data_vars pc) (sat_scp F r scp) =
      models (get_data_vars pc) {w | satisfies_cfml w (set fml)} ∧
    vars_scp F r scp ⊆ get_data_vars pc ∧
    wf_scp pc.nv (get_data_vars pc) r scp ∧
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
  simp[fml_rel_build_cfml_list,dm_rel_FEMPTY_REPLICATE,store_rel_Plain]>>
  impl_tac >- (
    simp[wf_fml_def,range_build_cfml,MEM_MAP,PULL_EXISTS,toList_thm,
      inputs_ok_build_cfml]>>
    gvs[EVERY_MEM])>>
  strip_tac>>
  drule_all check_scpsteps_init_conf_inv>>
  strip_tac>>
  `inputs_ok pc.nc fml' tg'` by simp[]>>
  drule_all store_rel_check_final_list>>
  strip_tac>>
  gvs[]>>
  namedCases_on`res` ["u","r"]
  >- (
    gvs[]>>
    drule_all scpog_soundness_special>>
    simp[])>>
  drule_all scpog_soundness>>
  strip_tac>>
  drule check_scpsteps_circuit_of>>
  `sc'.root = SOME r` by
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
    (build_cfml_list 1 (conv_cfml cfml) nc) (REPLICATE m Plain)
    init_sc (REPLICATE n 0) 1 = SOME res ⇒
  case res of
    INL () => unsatisfiable_cnf (set cfml)
  | INR r =>
    ∃scp.
    circuit_of ls = (SOME r, scp) ∧
    models (get_data_vars pc) (sat_scp F r scp) =
      models (get_data_vars pc) {w | satisfies_cnf w (set cfml)} ∧
    vars_scp F r scp ⊆ get_data_vars pc ∧
    wf_scp pc.nv (get_data_vars pc) r scp ∧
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
