(*
  This refines scpog_list to use arrays
*)
Theory scpog_arrayProg
Ancestors
  misc mllist UnsafeProof array_ofProof ccnf_arith ccnf_arrayProg ccnf_parseProg
  cnf ccnf ccnf_list ccnf_dm syntax_helper input_lex input_lexProg
  scpog_cnf scpog scpog_sweep scpog_list scpog_parsing
  mlint mlvector sptree
Libs
  preamble basis

val _ = hide_environments true;

val _ = translation_extends "ccnf_parseProg";

val _ = register_type``:scpstep``;
val _ = register_type``:'a spt``;
val _ = register_type``:scpog_conf``;
val _ = register_type``:prob_conf``;

(*** The pure parts of a step ***)

val res = cml_trans declare_root_def;

Definition every_not_is_fresh_def:
  every_not_is_fresh pc sc c =
    EVERY (λi. ¬is_fresh pc sc (var_ilit i) ∧ i ≠ 0) c
End

val res = cml_trans is_fresh_def;
val res = cml_trans var_ilit_def;
val res = cml_trans every_not_is_fresh_def;

val res = cml_trans is_data_var_def;
val res = cml_trans is_data_ext_lit_run_def;
val res = cml_trans add_node_def;
val res = cml_trans check_pro_def;
val res = cml_trans one_input_def;
val res = cml_trans check_sum_def;
val res = cml_trans mk_sum_def;
val res = cml_trans declare_sum_def;
val res = cml_trans is_forget_lit_run_def;
val res = cml_trans check_sko_def;
val res = cml_trans declare_sko_def;

Definition mk_cl_def:
  mk_cl l1 (l2:int) = [-l1;-l2]
End

val res = cml_trans mk_cl_def;

Definition unit_cl_def:
  unit_cl (v:num) = [(&v):int]
End

val res = cml_trans unit_cl_def;

Definition get_nc_def:
  get_nc pc = pc.nc
End

val res = cml_trans get_nc_def;

Definition get_nv_def:
  get_nv pc = pc.nv
End

val res = cml_trans get_nv_def;

(*** The clause store: the shared clause array and the tag array ***)

Definition is_plain_def:
  (is_plain Plain ⇔ T) ∧
  (is_plain _ ⇔ F)
End

Theorem is_plain_eq[simp]:
  is_plain t ⇔ t = Plain
Proof
  Cases_on`t`>>simp[is_plain_def]
QED

val res = cml_trans is_plain_def;
val SCPOG_LIST_TAG_TYPE_def = fetch "-" "SCPOG_LIST_TAG_TYPE_def";

Overload tag_TYPE = ``SCPOG_LIST_TAG_TYPE``

val res = cml_trans neg_lits_def;
val res = cml_trans_pre "pro_clause_pre" pro_clause_def;

Theorem pro_clause_pre_thm:
  n ≤ i ∧ i ≤ n + length ls ⇒
  pro_clause_pre n v ls i
Proof
  rw[Once (fetch "-" "pro_clause_pre_def")]
QED

Quote add_cakeml:
  fun tag_arr tgs i = Array.lookup tgs Plain i
End

Theorem tag_arr_spec:
  NUM i iv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "tag_arr" (get_ml_prog_state()))
    [tgv; iv]
    (ARRAY_OF tag_TYPE tgv tgls)
    (POSTv v.
      ARRAY_OF tag_TYPE tgv tgls *
      &tag_TYPE (any_el i tgls Plain) v)
Proof
  rw[]>>
  xcf "tag_arr" (get_ml_prog_state ())>>
  xlet`POSTv pv. ARRAY_OF tag_TYPE tgv tgls * &tag_TYPE Plain pv`
  >- (xcon>>xsimpl>>simp[SCPOG_LIST_TAG_TYPE_def])>>
  xapp_spec (Q.ISPEC`tag_TYPE` ARRAY_OF_lookup_spec)>>
  qexistsl_tac [`emp`,`tgls`,`i`,`Plain`]>>
  xsimpl
QED

Quote add_cakeml:
  fun all_tagged_arr tgs is =
    case is of
      [] => True
    | (i::is) =>
      if is_plain (tag_arr tgs i) then False
      else all_tagged_arr tgs is
End

Theorem all_tagged_arr_spec:
  ∀is isv.
  LIST_TYPE NUM is isv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "all_tagged_arr" (get_ml_prog_state()))
    [tgv; isv]
    (ARRAY_OF tag_TYPE tgv tgls)
    (POSTv v.
      ARRAY_OF tag_TYPE tgv tgls *
      &BOOL (EVERY (λi. any_el i tgls Plain ≠ Plain) is) v)
Proof
  Induct>>rw[]>>
  xcf "all_tagged_arr" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (xcon>>xsimpl)>>
  qmatch_goalsub_rename_tac`any_el i tgls Plain`>>
  xlet`POSTv v. ARRAY_OF tag_TYPE tgv tgls * &tag_TYPE (any_el i tgls Plain) v`
  >- (xapp>>simp[])>>
  xlet_autop>>
  gvs[]>>
  xif
  >- (xcon>>xsimpl>>simp[])>>
  xapp>>xsimpl>>
  simp[]
QED

Quote add_cakeml:
  fun load_hints_arr fml tgs is loaded =
    case is of
      [] => (fml, loaded)
    | (i::is) =>
      (case tag_arr tgs i of
        Product n v ls =>
          load_hints_arr (insert_clause_arr fml i (pro_clause n v ls i)) tgs is
            (i::loaded)
      | _ => load_hints_arr fml tgs is loaded)
End

Theorem load_hints_arr_spec:
  ∀is isv fmlv fmlls loaded loadedv.
  LIST_TYPE NUM is isv ∧
  LIST_TYPE NUM loaded loadedv ∧
  tgs_ok tgls sz
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "load_hints_arr" (get_ml_prog_state()))
    [fmlv; tgv; isv; loadedv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls)
    (POSTv v.
      SEP_EXISTS v1 v2 fmlls' loaded'.
        &(v = Conv NONE [v1; v2]) *
        ARRAY_OF vcclause_TYPE v1 fmlls' *
        ARRAY_OF tag_TYPE tgv tgls *
        &(load_hints fmlls tgls is loaded = (fmlls',loaded') ∧
          LIST_TYPE NUM loaded' v2))
Proof
  Induct>>rw[]>>
  xcf "load_hints_arr" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (
    simp[load_hints_def]>>
    xcon>>xsimpl)>>
  simp[load_hints_def]>>
  qmatch_goalsub_rename_tac`any_el i tgls Plain`>>
  xlet`POSTv v. ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
    &tag_TYPE (any_el i tgls Plain) v`
  >- (
    xapp>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls`,`tgls`,`i`]>>
    xsimpl)>>
  namedCases_on`any_el i tgls Plain` ["","","n x ls"]>>
  gvs[SCPOG_LIST_TAG_TYPE_def]>>
  xmatch
  >- (
    xapp>>xsimpl>>
    first_assum (irule_at Any)>>
    simp[])
  >- (
    xapp>>xsimpl>>
    first_assum (irule_at Any)>>
    simp[])>>
  `pro_clause_pre n x ls i` by (
    irule pro_clause_pre_thm>>
    fs[tgs_ok_def]>>
    first_x_assum (qspec_then`i` mp_tac)>>
    simp[])>>
  xlet_autop>>
  xlet_autop>>
  xlet`POSTv fv. ARRAY_OF tag_TYPE tgv tgls *
    ARRAY_OF vcclause_TYPE fv (insert_vcc_list fmlls i (pro_clause n x ls i))`
  >- (
    xapp>>
    qexistsl_tac [`ARRAY_OF tag_TYPE tgv tgls`,`pro_clause n x ls i`,`i`,
      `fmlls`]>>
    xsimpl)>>
  xapp>>
  qexistsl_tac [`emp`,`i::loaded`,
    `insert_vcc_list fmlls i (pro_clause n x ls i)`]>>
  simp[LIST_TYPE_def]>>
  xsimpl
QED

Quote add_cakeml:
  fun is_rup_tag_arr lno is_struct fml tgs carr b c is =
    if (if is_struct then all_tagged_arr tgs is else True)
    then
      (case load_hints_arr fml tgs is [] of (fml', loaded) =>
        (case is_rup_arr lno fml' carr b (Vector.fromList c) is of (carr', b') =>
          (delete_ids_arr vcc_none fml' loaded; (fml', carr', b'))))
    else
      raise Fail (format_failure lno
        "structural RUP step uses a non-structural hint")
End

Theorem is_rup_tag_arr_spec:
  NUM lno lnov ∧
  BOOL is_struct is_structv ∧
  NUM b bv ∧
  LIST_TYPE INT c cv ∧
  LIST_TYPE NUM is isv ∧
  store_ok fmlls tgls Clist b
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "is_rup_tag_arr" (get_ml_prog_state()))
    [lnov; is_structv; fmlv; tgv; Carrv; bv; cv; isv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
      ARRAY_OF NUM Carrv Clist)
    (POSTve
      (λres.
        SEP_EXISTS v1 v2 v3 fmlls' Clist' b'.
        &(res = Conv NONE [v1; v2; v3]) *
        ARRAY_OF vcclause_TYPE v1 fmlls' * ARRAY_OF tag_TYPE tgv tgls *
        ARRAY_OF NUM v2 Clist' *
        &(NUM b' v3 ∧
          is_rup_tag_list is_struct fmlls tgls Clist b c is =
            (T,fmlls',Clist',b')))
      (λe.
        &(Fail_exn e ∧
          FST (is_rup_tag_list is_struct fmlls tgls Clist b c is) = F)))
Proof
  rw[]>>
  xcf "is_rup_tag_arr" (get_ml_prog_state ())>>
  xlet`POSTv tv.
    ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
    ARRAY_OF NUM Carrv Clist *
    &BOOL (is_struct ⇒ EVERY (λi. any_el i tgls Plain ≠ Plain) is) tv`
  >- (
    xif
    >- (
      xapp>>
      qexistsl_tac [
        `ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF NUM Carrv Clist`,
        `tgls`,`is`]>>
      xsimpl)>>
    xcon>>xsimpl)>>
  simp[is_rup_tag_list_def]>>
  reverse xif
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    first_assum (irule_at Any))>>
  fs[store_ok_def]>>
  xlet`POSTv nv.
    ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
    ARRAY_OF NUM Carrv Clist * &LIST_TYPE NUM [] nv`
  >- (xcon>>xsimpl>>simp[LIST_TYPE_def])>>
  xlet`POSTv v.
    SEP_EXISTS v1 v2 fmlls1 loaded.
      &(v = Conv NONE [v1; v2]) *
      ARRAY_OF vcclause_TYPE v1 fmlls1 *
      ARRAY_OF tag_TYPE tgv tgls *
      ARRAY_OF NUM Carrv Clist *
      &(load_hints fmlls tgls is [] = (fmlls1,loaded) ∧
        LIST_TYPE NUM loaded v2)`
  >- (
    xapp>>xsimpl>>
    rpt (first_assum (irule_at Any))>>
    qexistsl_tac [`fmlls`,`ARRAY_OF NUM Carrv Clist`]>>
    xsimpl)>>
  gvs[]>>
  xmatch>>
  `dm_ok fmlls1 Clist b` by (
    fs[dm_ok_def]>>
    metis_tac[bnd_fml_load_hints])>>
  xlet_autop>>
  xlet`POSTve
    (λres.
      ARRAY_OF vcclause_TYPE v1 fmlls1 * ARRAY_OF tag_TYPE tgv tgls *
      SEP_EXISTS b' Carrv' Clist'.
      ARRAY_OF NUM Carrv' Clist' *
      &(PAIR_TYPE ($=) NUM (Carrv', b') res ∧
        is_rup_list fmlls1 Clist b (Vector c) is = (T,(Clist',b'))))
    (λe.
      &(Fail_exn e ∧
        FST (is_rup_list fmlls1 Clist b (Vector c) is) = F))`
  >- (
    xapp>>
    qexistsl_tac [`ARRAY_OF tag_TYPE tgv tgls`,`Vector c`,`is`,`fmlls1`,`b`,
      `Clist`]>>
    xsimpl>>
    first_assum (irule_at Any)>>
    rw[]>>
    first_assum (irule_at Any)>>
    xsimpl)
  >- (
    xsimpl>>rw[]>>
    pairarg_tac>>gvs[])>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  xlet`POSTv uv.
    ARRAY_OF vcclause_TYPE v1 (delete_ids_list vcc_none fmlls1 loaded) *
    ARRAY_OF tag_TYPE tgv tgls * ARRAY_OF NUM Carrv' Clist'`
  >- (
    xapp_spec (INST_TYPE [alpha |-> ``:int vector``] delete_ids_arr_spec)>>
    qexistsl_tac [`ARRAY_OF tag_TYPE tgv tgls * ARRAY_OF NUM Carrv' Clist'`,
      `loaded`,`fmlls1`,`vcc_none`,`vcclause_TYPE`]>>
    xsimpl>>
    simp[vcc_none_v_thm])>>
  xcon>>xsimpl
QED

Quote add_cakeml:
  fun is_free_arr fml tgs i =
    is_plain (tag_arr tgs i) andalso
    is_vcc_none_arr (Array.lookup fml vcc_none i)
End

Theorem is_free_arr_spec:
  NUM i iv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "is_free_arr" (get_ml_prog_state()))
    [fmlv; tgv; iv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls)
    (POSTv v.
      ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
      &BOOL (is_free fmlls tgls i) v)
Proof
  rw[]>>
  xcf "is_free_arr" (get_ml_prog_state ())>>
  simp[is_free_def]>>
  xlet`POSTv v. ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
    &tag_TYPE (any_el i tgls Plain) v`
  >- (
    xapp>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls`,`tgls`,`i`]>>
    xsimpl)>>
  xlet_autop>>
  gvs[]>>
  xlog>>
  reverse IF_CASES_TAC>>
  gvs[]
  >- xsimpl>>
  xlet`POSTv cv'.
    ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
    &vcclause_TYPE (any_el i fmlls vcc_none) cv'`
  >- (
    xapp_spec (Q.ISPEC`vcclause_TYPE` ARRAY_OF_lookup_spec)>>
    qexistsl_tac [`ARRAY_OF tag_TYPE tgv tgls`,`fmlls`,`i`,`vcc_none`]>>
    xsimpl>>
    simp[vcc_none_v_thm])>>
  xapp>>
  xsimpl>>
  metis_tac[]
QED

Quote add_cakeml:
  fun insert_one_arr lno tag fml tgs i c =
    if is_free_arr fml tgs i
    then
      (insert_clause_arr fml i (Vector.fromList c),
       Array.updateResize tgs Plain i tag)
    else
      raise Fail (format_failure lno
        ("cannot overwrite existing clause at id: " ^ Int.toString i))
End

Theorem insert_one_arr_spec:
  NUM lno lnov ∧
  tag_TYPE tag tagv ∧
  NUM i iv ∧
  LIST_TYPE INT c cv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "insert_one_arr" (get_ml_prog_state()))
    [lnov; tagv; fmlv; tgv; iv; cv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls)
    (POSTve
      (λv.
        SEP_EXISTS v1 v2 fmlls' tgls'.
          &(v = Conv NONE [v1; v2]) *
          ARRAY_OF vcclause_TYPE v1 fmlls' *
          ARRAY_OF tag_TYPE v2 tgls' *
          &(insert_one_list tag fmlls tgls i c = SOME (fmlls',tgls')))
      (λe.
        &(Fail_exn e ∧ insert_one_list tag fmlls tgls i c = NONE)))
Proof
  rw[]>>
  xcf "insert_one_arr" (get_ml_prog_state ())>>
  simp[insert_one_list_def]>>
  xlet`POSTv fv. ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
    &BOOL (is_free fmlls tgls i) fv`
  >- (xapp>>simp[])>>
  xif
  >- (
    xlet`POSTv pv. ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
      &tag_TYPE Plain pv`
    >- (xcon>>xsimpl>>simp[SCPOG_LIST_TAG_TYPE_def])>>
    xlet`POSTv tgv'. ARRAY_OF vcclause_TYPE fmlv fmlls *
      ARRAY_OF tag_TYPE tgv' (update_resize tgls Plain tag i)`
    >- (
      xapp_spec (Q.ISPEC`tag_TYPE` ARRAY_OF_updateResize_spec)>>
      qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls`,`tgls`,`tag`,`i`,`Plain`]>>
      xsimpl)>>
    xlet_autop>>
    xlet_autop>>
    xcon>>xsimpl)>>
  rpt xlet_autop>>
  xraise>>xsimpl>>
  simp[Fail_exn_def]>>
  first_assum (irule_at Any)
QED

Quote add_cakeml:
  fun insert_list_arr lno tag fml tgs i cs =
    case cs of
      [] => (fml, tgs)
    | (c::cs) =>
      (case insert_one_arr lno tag fml tgs i c of (fml', tgs') =>
        insert_list_arr lno tag fml' tgs' (i+1) cs)
End

Theorem insert_list_arr_spec:
  ∀cs csv i iv fmlv fmlls tgv tgls.
  NUM lno lnov ∧
  tag_TYPE tag tagv ∧
  NUM i iv ∧
  LIST_TYPE (LIST_TYPE INT) cs csv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "insert_list_arr" (get_ml_prog_state()))
    [lnov; tagv; fmlv; tgv; iv; csv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls)
    (POSTve
      (λv.
        SEP_EXISTS v1 v2 fmlls' tgls'.
          &(v = Conv NONE [v1; v2]) *
          ARRAY_OF vcclause_TYPE v1 fmlls' *
          ARRAY_OF tag_TYPE v2 tgls' *
          &(insert_list_list tag fmlls tgls i cs = SOME (fmlls',tgls')))
      (λe.
        &(Fail_exn e ∧ insert_list_list tag fmlls tgls i cs = NONE)))
Proof
  Induct>>rw[]>>
  xcf "insert_list_arr" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (
    simp[insert_list_list_def]>>
    xcon>>xsimpl)>>
  simp[insert_list_list_def]>>
  qmatch_goalsub_rename_tac`insert_one_list tag fmlls tgls i c`>>
  xlet`POSTve
    (λv. SEP_EXISTS v1 v2 fmlls' tgls'.
      &(v = Conv NONE [v1; v2]) *
      ARRAY_OF vcclause_TYPE v1 fmlls' * ARRAY_OF tag_TYPE v2 tgls' *
      &(insert_one_list tag fmlls tgls i c = SOME (fmlls',tgls')))
    (λe. &(Fail_exn e ∧ insert_one_list tag fmlls tgls i c = NONE))`
  >- (
    xapp>>xsimpl>>
    first_assum (irule_at Any))
  >- (xsimpl>>simp[])>>
  gvs[]>>
  xmatch>>
  xlet_autop>>
  xapp>>xsimpl
QED

Quote add_cakeml:
  fun tag_ids_arr lno tag fml tgs i m =
    if m < i then tgs
    else if is_free_arr fml tgs i
    then tag_ids_arr lno tag fml (Array.updateResize tgs Plain i tag) (i+1) m
    else
      raise Fail (format_failure lno
        ("cannot overwrite existing clause at id: " ^ Int.toString i))
End

Theorem tag_ids_arr_spec:
  ∀tag fmlls tgls i m iv mv tgv tagv.
  NUM lno lnov ∧
  tag_TYPE tag tagv ∧
  NUM i iv ∧
  NUM m mv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "tag_ids_arr" (get_ml_prog_state()))
    [lnov; tagv; fmlv; tgv; iv; mv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls)
    (POSTve
      (λv.
        SEP_EXISTS tgls'.
          ARRAY_OF vcclause_TYPE fmlv fmlls *
          ARRAY_OF tag_TYPE v tgls' *
          &(tag_ids_list tag fmlls tgls i m = SOME tgls'))
      (λe.
        &(Fail_exn e ∧ tag_ids_list tag fmlls tgls i m = NONE)))
Proof
  ho_match_mp_tac tag_ids_list_ind>>
  rw[]>>
  xcf "tag_ids_arr" (get_ml_prog_state ())>>
  simp[Once tag_ids_list_def]>>
  xlet_autop>>
  xif
  >- (xvar>>xsimpl>>simp[Once tag_ids_list_def])>>
  xlet`POSTv fv. ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
    &BOOL (is_free fmlls tgls i) fv`
  >- (xapp>>simp[])>>
  xif
  >- (
    xlet_autop>>
    xlet`POSTv pv. ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
      &tag_TYPE Plain pv`
    >- (xcon>>xsimpl>>simp[SCPOG_LIST_TAG_TYPE_def])>>
    xlet`POSTv tgv'. ARRAY_OF vcclause_TYPE fmlv fmlls *
      ARRAY_OF tag_TYPE tgv' (update_resize tgls Plain tag i)`
    >- (
      xapp_spec (Q.ISPEC`tag_TYPE` ARRAY_OF_updateResize_spec)>>
      qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls`,`tgls`,`tag`,`i`,`Plain`]>>
      xsimpl)>>
    xapp>>xsimpl>>
    rw[]>>
    simp[Once tag_ids_list_def])>>
  rpt xlet_autop>>
  xraise>>xsimpl>>
  simp[Once tag_ids_list_def,Fail_exn_def]>>
  first_assum (irule_at Any)
QED

Quote add_cakeml:
  fun insert_pro_arr lno fml tgs n v ls =
    let val len = Vector.length ls in
      if len = 0 then insert_one_arr lno Struct fml tgs n (unit_cl v)
      else (fml, tag_ids_arr lno (Product n v ls) fml tgs n (n + len))
    end
End

Theorem insert_pro_arr_spec:
  NUM lno lnov ∧
  NUM n nv ∧
  NUM v vv ∧
  vcclause_TYPE ls lsv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "insert_pro_arr" (get_ml_prog_state()))
    [lnov; fmlv; tgv; nv; vv; lsv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls)
    (POSTve
      (λv'.
        SEP_EXISTS v1 v2 fmlls' tgls'.
          &(v' = Conv NONE [v1; v2]) *
          ARRAY_OF vcclause_TYPE v1 fmlls' *
          ARRAY_OF tag_TYPE v2 tgls' *
          &(insert_pro_list fmlls tgls n v ls = SOME (fmlls',tgls')))
      (λe.
        &(Fail_exn e ∧ insert_pro_list fmlls tgls n v ls = NONE)))
Proof
  rw[]>>
  xcf "insert_pro_arr" (get_ml_prog_state ())>>
  simp[insert_pro_list_def]>>
  xlet_autop>>
  xlet_autop>>
  xif
  >- (
    xlet_autop>>
    xlet`POSTv sv. ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
      &tag_TYPE Struct sv`
    >- (xcon>>xsimpl>>simp[SCPOG_LIST_TAG_TYPE_def])>>
    gvs[unit_cl_def]>>
    xapp>>xsimpl>>
    first_assum (irule_at Any)>>
    simp[])>>
  xlet_autop>>
  xlet`POSTv pv. ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
    &tag_TYPE (Product n v ls) pv`
  >- (xcon>>xsimpl>>simp[SCPOG_LIST_TAG_TYPE_def])>>
  xlet`POSTve
    (λv'.
      SEP_EXISTS tgls'.
        ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE v' tgls' *
        &(tag_ids_list (Product n v ls) fmlls tgls n (n + length ls) =
          SOME tgls'))
    (λe.
      &(Fail_exn e ∧
        tag_ids_list (Product n v ls) fmlls tgls n (n + length ls) = NONE))`
  >- (
    xapp>>xsimpl>>
    first_assum (irule_at Any)>>
    simp[])
  >- (xsimpl>>simp[])>>
  xcon>>xsimpl
QED

Quote add_cakeml:
  fun resize_dm_cls_arr carr b cs =
    case cs of
      [] => (carr, b)
    | (c::cs) =>
      (case resize_dm carr b (Vector.fromList c) of (carr', b') =>
        resize_dm_cls_arr carr' b' cs)
End

Theorem resize_dm_cls_arr_spec:
  ∀cs csv Carrv Clist b bv.
  NUM b bv ∧ stamps_ok Clist b ∧
  LIST_TYPE (LIST_TYPE INT) cs csv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "resize_dm_cls_arr" (get_ml_prog_state()))
    [Carrv; bv; csv]
    (ARRAY_OF NUM Carrv Clist)
    (POSTv v.
      SEP_EXISTS Carrv' b' Clist'.
      ARRAY_OF NUM Carrv' Clist' *
      &(PAIR_TYPE ($=) NUM (Carrv', b') v ∧
        resize_dm_cls Clist b cs = (Clist',b')))
Proof
  Induct>>rw[]>>
  xcf "resize_dm_cls_arr" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (
    simp[resize_dm_cls_def]>>
    xcon>>xsimpl>>
    qexists_tac`Carrv`>>
    simp[PAIR_TYPE_def]>>
    xsimpl)>>
  simp[resize_dm_cls_def]>>
  rpt xlet_autop>>
  qmatch_asmsub_rename_tac`resize_dm Clist b _ = (Clist1,b1)`>>
  drule_all stamps_ok_resize_dm>>
  strip_tac>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  xapp>>
  qexistsl_tac [`emp`,`b1`,`Clist1`]>>
  xsimpl>>
  rw[]>>
  first_assum (irule_at Any)>>
  xsimpl
QED

Quote add_cakeml:
  fun arb_delete_arr lno nc tgs is fml =
    case is of
      [] => ()
    | (i::is) =>
      if i <= nc then
        raise Fail (format_failure lno
          ("unable to delete an input clause index: " ^ Int.toString i))
      else if is_plain (tag_arr tgs i) then
        if is_vcc_none_arr (Array.lookup fml vcc_none i) then
          raise Fail (format_failure lno
            ("missing id for arbitrary deletion: " ^ Int.toString i))
        else
          (delete_arr vcc_none fml i; arb_delete_arr lno nc tgs is fml)
      else
        raise Fail (format_failure lno
          ("invalid arbitrary deletion of structural clause at id: " ^
            Int.toString i))
End

Theorem arb_delete_arr_spec:
  ∀is isv fmlls.
  NUM lno lnov ∧
  NUM nc ncv ∧
  LIST_TYPE NUM is isv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "arb_delete_arr" (get_ml_prog_state()))
    [lnov; ncv; tgv; isv; fmlv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls)
    (POSTve
      (λv.
        &UNIT_TYPE () v *
        SEP_EXISTS fmlls'.
          ARRAY_OF vcclause_TYPE fmlv fmlls' *
          ARRAY_OF tag_TYPE tgv tgls *
          &(arb_delete_list nc tgls is fmlls = SOME fmlls'))
      (λe.
        &(Fail_exn e ∧ arb_delete_list nc tgls is fmlls = NONE)))
Proof
  Induct>>rw[]>>
  xcf "arb_delete_arr" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (
    simp[arb_delete_list_def]>>
    xcon>>xsimpl)>>
  simp[arb_delete_list_def]>>
  qmatch_goalsub_rename_tac`delete_list vcc_none fmlls i`>>
  xlet_autop>>
  xif
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    first_assum (irule_at Any))>>
  xlet`POSTv v. ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
    &tag_TYPE (any_el i tgls Plain) v`
  >- (
    xapp>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls`,`tgls`,`i`]>>
    xsimpl)>>
  xlet_autop>>
  gvs[]>>
  reverse xif
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    first_assum (irule_at Any))>>
  xlet`POSTv cv'.
    ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
    &vcclause_TYPE (any_el i fmlls vcc_none) cv'`
  >- (
    xapp_spec (Q.ISPEC`vcclause_TYPE` ARRAY_OF_lookup_spec)>>
    qexistsl_tac [`ARRAY_OF tag_TYPE tgv tgls`,`fmlls`,`i`,`vcc_none`]>>
    xsimpl>>
    simp[vcc_none_v_thm])>>
  xlet_autop>>
  xif
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    first_assum (irule_at Any))>>
  xlet`POSTv uv. &UNIT_TYPE () uv *
    ARRAY_OF vcclause_TYPE fmlv (delete_list vcc_none fmlls i) *
    ARRAY_OF tag_TYPE tgv tgls`
  >- (
    xapp_spec (INST_TYPE [alpha |-> ``:int vector``] delete_arr_spec)>>
    qexistsl_tac [`ARRAY_OF tag_TYPE tgv tgls`,`i`,`fmlls`,`vcc_none`,
      `vcclause_TYPE`]>>
    xsimpl>>
    simp[vcc_none_v_thm])>>
  xapp>>xsimpl
QED

(*** A step ***)

Quote add_cakeml:
  fun check_scpstep_arr lno step pc fml tgs sc carr b =
  case step of
    Skip => (fml, tgs, sc, carr, b)
  | Root l =>
    (case declare_root sc l of
      None => raise Fail (format_failure lno "invalid root declaration")
    | Some sc' => (fml, tgs, sc', carr, b))
  | Rupadd is_struct n c i0 =>
    (case is_rup_tag_arr lno is_struct fml tgs carr b c i0 of
      (fml1, carr', b') =>
      if every_not_is_fresh pc sc c
      then
        (case
          insert_one_arr lno (if is_struct then Struct else Plain) fml1 tgs n c
        of
          (fml', tgs') => (fml', tgs', sc, carr', b'))
      else raise Fail (format_failure lno "clause has fresh variable"))
  | Arbdel ls =>
    (arb_delete_arr lno (get_nc pc) tgs ls fml; (fml, tgs, sc, carr, b))
  | Declpro n v ls =>
    if check_pro pc sc v ls
    then
      let val vec = Vector.fromList ls in
        (case insert_pro_arr lno fml tgs n v vec of (fml', tgs') =>
          (case resize_dm carr b vec of (carr', b') =>
            (case resize_dm carr' b' (Vector.fromList (unit_cl v)) of
              (carr'', b'') =>
              (fml', tgs', add_node sc v (Pro vec), carr'', b''))))
      end
    else
      raise Fail (format_failure lno
        "Product node freshness/variable checks failed")
  | Declsum n v l1 l2 i0 =>
    (case is_rup_tag_arr lno True fml tgs carr b (mk_cl l1 l2) i0 of
      (fml1, carr', b') =>
      (case declare_sum pc sc v l1 l2 of
        Some (cs, sc') =>
          (case insert_list_arr lno Struct fml1 tgs n cs of (fml', tgs') =>
            (case resize_dm_cls_arr carr' b' cs of (carr'', b'') =>
              (fml', tgs', sc', carr'', b'')))
      | None =>
        raise Fail (format_failure lno
          "Sum node freshness/variable checks failed")))
  | Declsko n v ls =>
    (case declare_sko pc sc v ls of
      Some (ct, sc') =>
        (case insert_one_arr lno Struct fml tgs n ct of (fml', tgs') =>
          (case resize_dm carr b (Vector.fromList ct) of (carr', b') =>
            (fml', tgs', sc', carr', b')))
    | None =>
      raise Fail (format_failure lno
        "Skolem node freshness/variable checks failed"))
End

val SCPOG_SCPSTEP_TYPE_def = fetch "-" "SCPOG_SCPSTEP_TYPE_def";
val SCPOG_CNF_SCPN_TYPE_def = fetch "-" "SCPOG_CNF_SCPN_TYPE_def";

Theorem check_scpstep_arr_spec:
  NUM lno lnov ∧
  SCPOG_SCPSTEP_TYPE step stepv ∧
  SCPOG_PROB_CONF_TYPE pc pcv ∧
  SCPOG_SCPOG_CONF_TYPE sc scv ∧
  NUM b bv ∧
  store_ok fmlls tgls Clist b
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_scpstep_arr" (get_ml_prog_state()))
    [lnov; stepv; pcv; fmlv; tgv; scv; Carrv; bv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
      ARRAY_OF NUM Carrv Clist)
    (POSTve
      (λv.
        SEP_EXISTS v1 v2 v3 v4 v5 fmlls' tgls' sc' Clist' b'.
          &(v = Conv NONE [v1; v2; v3; v4; v5]) *
          ARRAY_OF vcclause_TYPE v1 fmlls' *
          ARRAY_OF tag_TYPE v2 tgls' *
          ARRAY_OF NUM v4 Clist' *
          &(check_scpstep_list step pc fmlls tgls sc Clist b =
              SOME (fmlls',tgls',sc',Clist',b') ∧
            store_ok fmlls' tgls' Clist' b' ∧
            SCPOG_SCPOG_CONF_TYPE sc' v3 ∧ NUM b' v5))
      (λe.
        &(Fail_exn e ∧
          check_scpstep_list step pc fmlls tgls sc Clist b = NONE)))
Proof
  strip_tac>>
  `∀fmlls' tgls' sc' Clist' b'.
    check_scpstep_list step pc fmlls tgls sc Clist b =
      SOME (fmlls',tgls',sc',Clist',b') ⇒ store_ok fmlls' tgls' Clist' b'` by (
    rw[]>>
    drule_all check_scpstep_list_store_ok>>
    simp[])>>
  xcf "check_scpstep_arr" (get_ml_prog_state ())>>
  Cases_on`step`>>
  gvs[SCPOG_SCPSTEP_TYPE_def]>>
  xmatch
  >- suspend "Skip"
  >- suspend "Root"
  >- suspend "RupAdd"
  >- suspend "ArbDel"
  >- suspend "DeclPro"
  >- suspend "DeclSum"
  >- suspend "DeclSko"
QED

Resume check_scpstep_arr_spec[Skip]:
  simp[check_scpstep_list_def]>>
  xcon>>xsimpl
QED

Resume check_scpstep_arr_spec[Root]:
  simp[check_scpstep_list_def]>>
  xlet_autop>>
  qmatch_goalsub_rename_tac`declare_root sc l`>>
  Cases_on`declare_root sc l`>>
  gvs[OPTION_TYPE_def]>>
  xmatch
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    first_assum (irule_at Any))>>
  xcon>>xsimpl
QED

Resume check_scpstep_arr_spec[RupAdd]:
  qmatch_goalsub_rename_tac`check_scpstep_list (RupAdd s n c hs) _ _ _ _ _ _`>>
  simp[check_scpstep_list_def]>>
  xlet`POSTve
    (λres.
      SEP_EXISTS v1 v2 v3 fmlls1 Clist' b'.
      &(res = Conv NONE [v1; v2; v3]) *
      ARRAY_OF vcclause_TYPE v1 fmlls1 * ARRAY_OF tag_TYPE tgv tgls *
      ARRAY_OF NUM v2 Clist' *
      &(NUM b' v3 ∧
        is_rup_tag_list s fmlls tgls Clist b c hs = (T,fmlls1,Clist',b')))
    (λe.
      &(Fail_exn e ∧ FST (is_rup_tag_list s fmlls tgls Clist b c hs) = F))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac [`emp`,`tgls`,`s`,`hs`,`fmlls`,`c`,`b`,`Clist`,`lno`]>>
    xsimpl)
  >- (
    xsimpl>>
    Cases_on`is_rup_tag_list s fmlls tgls Clist b c hs`>>
    simp[])>>
  gvs[]>>
  xmatch>>
  xlet_autop>>
  gvs[every_not_is_fresh_def]>>
  xif
  >- (
    xlet`POSTv tv. ARRAY_OF vcclause_TYPE v1 fmlls1 * ARRAY_OF tag_TYPE tgv tgls *
      ARRAY_OF NUM v2 Clist' *
      &tag_TYPE (if s then Struct else Plain) tv`
    >- (xif>>xcon>>xsimpl>>simp[SCPOG_LIST_TAG_TYPE_def])>>
    xlet`POSTve
      (λv. SEP_EXISTS fv' tv' fmlls' tgls'.
        &(v = Conv NONE [fv'; tv']) *
        ARRAY_OF vcclause_TYPE fv' fmlls' * ARRAY_OF tag_TYPE tv' tgls' *
        ARRAY_OF NUM v2 Clist' *
        &(insert_one_list (if s then Struct else Plain) fmlls1 tgls n c =
            SOME (fmlls',tgls')))
      (λe. &(Fail_exn e ∧
        insert_one_list (if s then Struct else Plain) fmlls1 tgls n c = NONE))`
    >- (
      xapp>>xsimpl>>
      qexistsl_tac [`ARRAY_OF NUM v2 Clist'`,`tgls`,
        `if s then Struct else Plain`,`n`,`fmlls1`,`c`,`lno`]>>
      xsimpl)
    >- (xsimpl>>simp[])>>
    gvs[]>>
    xmatch>>
    xcon>>xsimpl>>
    first_x_assum irule>>
    simp[check_scpstep_list_def])>>
  rpt xlet_autop>>
  xraise>>xsimpl>>
  simp[Fail_exn_def]>>
  first_assum (irule_at Any)
QED

Resume check_scpstep_arr_spec[ArbDel]:
  simp[check_scpstep_list_def]>>
  xlet_autop>>
  gvs[get_nc_def]>>
  xlet`POSTve
    (λv. &UNIT_TYPE () v *
      SEP_EXISTS fmlls'.
      ARRAY_OF vcclause_TYPE fmlv fmlls' * ARRAY_OF tag_TYPE tgv tgls *
      ARRAY_OF NUM Carrv Clist *
      &(arb_delete_list pc.nc tgls l fmlls = SOME fmlls'))
    (λe. &(Fail_exn e ∧ arb_delete_list pc.nc tgls l fmlls = NONE))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac [`ARRAY_OF NUM Carrv Clist`,`tgls`,`pc.nc`,`l`,`fmlls`,
      `lno`]>>
    xsimpl)
  >- (xsimpl>>simp[])>>
  xcon>>xsimpl>>
  first_x_assum irule>>
  simp[check_scpstep_list_def]
QED

Resume check_scpstep_arr_spec[DeclPro]:
  qmatch_goalsub_rename_tac`check_scpstep_list (DeclPro n x ls) _ _ _ _ _ _`>>
  simp[check_scpstep_list_def]>>
  xlet_autop>>
  reverse xif
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    first_assum (irule_at Any))>>
  xlet_autop>>
  xlet`POSTve
    (λv. SEP_EXISTS v1 v2 fmlls' tgls'.
      &(v = Conv NONE [v1; v2]) *
      ARRAY_OF vcclause_TYPE v1 fmlls' * ARRAY_OF tag_TYPE v2 tgls' *
      ARRAY_OF NUM Carrv Clist *
      &(insert_pro_list fmlls tgls n x (Vector ls) = SOME (fmlls',tgls')))
    (λe. &(Fail_exn e ∧ insert_pro_list fmlls tgls n x (Vector ls) = NONE))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac [`ARRAY_OF NUM Carrv Clist`,`x`,`tgls`,`n`,`Vector ls`,
      `fmlls`,`lno`]>>
    xsimpl)
  >- (xsimpl>>simp[])>>
  gvs[]>>
  xmatch>>
  `stamps_ok Clist b` by gvs[store_ok_def,dm_ok_def]>>
  qmatch_goalsub_rename_tac`ARRAY_OF vcclause_TYPE fmlv1 fmlls1 *
    ARRAY_OF tag_TYPE tgv1 tgls1`>>
  xlet`POSTv rv. SEP_EXISTS Carrv1 b1 Clist1.
    ARRAY_OF vcclause_TYPE fmlv1 fmlls1 * ARRAY_OF tag_TYPE tgv1 tgls1 *
    ARRAY_OF NUM Carrv1 Clist1 *
    &(PAIR_TYPE ($=) NUM (Carrv1, b1) rv ∧
      resize_dm Clist b (Vector ls) = (Clist1,b1))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv1 fmlls1 *
      ARRAY_OF tag_TYPE tgv1 tgls1`,`Vector ls`,`b`,`Clist`]>>
    xsimpl>>
    rw[]>>
    rpt (first_assum (irule_at Any))>>
    xsimpl)>>
  drule_all stamps_ok_resize_dm>>
  strip_tac>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  xlet_autop>>
  gvs[unit_cl_def]>>
  xlet`POSTv rv. SEP_EXISTS Carrv2 b2 Clist2.
    ARRAY_OF vcclause_TYPE fmlv1 fmlls1 * ARRAY_OF tag_TYPE tgv1 tgls1 *
    ARRAY_OF NUM Carrv2 Clist2 *
    &(PAIR_TYPE ($=) NUM (Carrv2, b2) rv ∧
      resize_dm Clist1 b1 (Vector [&x]) = (Clist2,b2))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv1 fmlls1 *
      ARRAY_OF tag_TYPE tgv1 tgls1`,`Vector [&x]`,`b1`,`Clist1`]>>
    xsimpl>>
    rw[]>>
    rpt (first_assum (irule_at Any))>>
    xsimpl)>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  xlet`POSTv nv. ARRAY_OF vcclause_TYPE fmlv1 fmlls1 *
    ARRAY_OF tag_TYPE tgv1 tgls1 * ARRAY_OF NUM Carrv2 Clist2 *
    &SCPOG_CNF_SCPN_TYPE (Pro (Vector ls)) nv`
  >- (xcon>>xsimpl>>simp[SCPOG_CNF_SCPN_TYPE_def])>>
  xlet_autop>>
  xcon>>xsimpl>>
  first_x_assum irule>>
  simp[check_scpstep_list_def]
QED

Resume check_scpstep_arr_spec[DeclSum]:
  qmatch_goalsub_rename_tac`check_scpstep_list (DeclSum n x l1 l2 hs) _ _ _ _ _ _`>>
  simp[check_scpstep_list_def]>>
  xlet_autop>>
  gvs[mk_cl_def]>>
  xlet`POSTv tv. ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
    ARRAY_OF NUM Carrv Clist * &BOOL T tv`
  >- (xcon>>xsimpl>>EVAL_TAC)>>
  xlet`POSTve
    (λres.
      SEP_EXISTS fmlv0 Carrv' bv' fmlls0 Clist' b'.
      &(res = Conv NONE [fmlv0; Carrv'; bv']) *
      ARRAY_OF vcclause_TYPE fmlv0 fmlls0 * ARRAY_OF tag_TYPE tgv tgls *
      ARRAY_OF NUM Carrv' Clist' *
      &(NUM b' bv' ∧
        is_rup_tag_list T fmlls tgls Clist b [-l1;-l2] hs =
          (T,fmlls0,Clist',b')))
    (λe.
      &(Fail_exn e ∧
        FST (is_rup_tag_list T fmlls tgls Clist b [-l1;-l2] hs) = F))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac [`emp`,`tgls`,`T`,`hs`,`fmlls`,`[-l1;-l2]`,`b`,`Clist`,
      `lno`]>>
    xsimpl)
  >- (
    xsimpl>>rw[]>>
    Cases_on`is_rup_tag_list T fmlls tgls Clist b [-l1;-l2] hs`>>
    gvs[])>>
  gvs[]>>
  xmatch>>
  `stamps_ok Clist' b'` by
    metis_tac[store_ok_is_rup_tag_list,store_ok_def,dm_ok_def]>>
  xlet_autop>>
  qmatch_asmsub_rename_tac`declare_sum pc sc x l1 l2`>>
  Cases_on`declare_sum pc sc x l1 l2`
  >- (
    gvs[OPTION_TYPE_def]>>
    xmatch>>
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    first_assum (irule_at Any))>>
  qmatch_asmsub_rename_tac`declare_sum pc sc x l1 l2 = SOME csc`>>
  Cases_on`csc`>>
  qmatch_asmsub_rename_tac`declare_sum pc sc x l1 l2 = SOME (cs,sc')`>>
  gvs[OPTION_TYPE_def,PAIR_TYPE_def]>>
  xmatch>>
  xlet`POSTv tv. ARRAY_OF vcclause_TYPE fmlv0 fmlls0 * ARRAY_OF tag_TYPE tgv tgls *
    ARRAY_OF NUM Carrv' Clist' * &tag_TYPE Struct tv`
  >- (xcon>>xsimpl>>simp[SCPOG_LIST_TAG_TYPE_def])>>
  xlet`POSTve
    (λv. SEP_EXISTS v1 v2 fmlls' tgls'.
      &(v = Conv NONE [v1; v2]) *
      ARRAY_OF vcclause_TYPE v1 fmlls' * ARRAY_OF tag_TYPE v2 tgls' *
      ARRAY_OF NUM Carrv' Clist' *
      &(insert_list_list Struct fmlls0 tgls n cs = SOME (fmlls',tgls')))
    (λe. &(Fail_exn e ∧ insert_list_list Struct fmlls0 tgls n cs = NONE))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac [`ARRAY_OF NUM Carrv' Clist'`,`tgls`,`Struct`,`n`,`fmlls0`,`cs`,
      `lno`]>>
    xsimpl)
  >- (xsimpl>>simp[])>>
  gvs[]>>
  xmatch>>
  qmatch_goalsub_rename_tac`ARRAY_OF vcclause_TYPE fmlv1 fmlls1 *
    ARRAY_OF tag_TYPE tgv1 tgls1`>>
  xlet`POSTv rv. SEP_EXISTS Carrv'' b'' Clist''.
    ARRAY_OF vcclause_TYPE fmlv1 fmlls1 * ARRAY_OF tag_TYPE tgv1 tgls1 *
    ARRAY_OF NUM Carrv'' Clist'' *
    &(PAIR_TYPE ($=) NUM (Carrv'', b'') rv ∧
      resize_dm_cls Clist' b' cs = (Clist'',b''))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv1 fmlls1 * ARRAY_OF tag_TYPE tgv1 tgls1`,
      `cs`,`b'`,`Clist'`]>>
    xsimpl>>
    rw[]>>
    rpt (first_assum (irule_at Any))>>
    xsimpl)>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  xcon>>xsimpl>>
  first_x_assum irule>>
  simp[check_scpstep_list_def]
QED

Resume check_scpstep_arr_spec[DeclSko]:
  simp[check_scpstep_list_def]>>
  xlet_autop>>
  qmatch_asmsub_rename_tac`declare_sko pc sc x ls`>>
  Cases_on`declare_sko pc sc x ls`
  >- (
    gvs[OPTION_TYPE_def]>>
    xmatch>>
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    first_assum (irule_at Any))>>
  qmatch_asmsub_rename_tac`declare_sko pc sc x ls = SOME csc`>>
  Cases_on`csc`>>
  qmatch_asmsub_rename_tac`declare_sko pc sc x ls = SOME (ct,sc')`>>
  gvs[OPTION_TYPE_def,PAIR_TYPE_def]>>
  xmatch>>
  xlet`POSTv tv. ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
    ARRAY_OF NUM Carrv Clist * &tag_TYPE Struct tv`
  >- (xcon>>xsimpl>>simp[SCPOG_LIST_TAG_TYPE_def])>>
  xlet`POSTve
    (λv. SEP_EXISTS v1 v2 fmlls' tgls'.
      &(v = Conv NONE [v1; v2]) *
      ARRAY_OF vcclause_TYPE v1 fmlls' * ARRAY_OF tag_TYPE v2 tgls' *
      ARRAY_OF NUM Carrv Clist *
      &(insert_one_list Struct fmlls tgls n ct = SOME (fmlls',tgls')))
    (λe. &(Fail_exn e ∧ insert_one_list Struct fmlls tgls n ct = NONE))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac [`ARRAY_OF NUM Carrv Clist`,`tgls`,`Struct`,`n`,`fmlls`,`ct`,
      `lno`]>>
    xsimpl)
  >- (xsimpl>>simp[])>>
  gvs[]>>
  xmatch>>
  `stamps_ok Clist b` by gvs[store_ok_def,dm_ok_def]>>
  xlet_autop>>
  qmatch_goalsub_rename_tac`ARRAY_OF vcclause_TYPE fmlv1 fmlls1 *
    ARRAY_OF tag_TYPE tgv1 tgls1`>>
  xlet`POSTv rv. SEP_EXISTS Carrv' b' Clist'.
    ARRAY_OF vcclause_TYPE fmlv1 fmlls1 * ARRAY_OF tag_TYPE tgv1 tgls1 *
    ARRAY_OF NUM Carrv' Clist' *
    &(PAIR_TYPE ($=) NUM (Carrv', b') rv ∧
      resize_dm Clist b (Vector ct) = (Clist',b'))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv1 fmlls1 * ARRAY_OF tag_TYPE tgv1 tgls1`,
      `Vector ct`,`b`,`Clist`]>>
    xsimpl>>
    rw[]>>
    rpt (first_assum (irule_at Any))>>
    xsimpl)>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  xcon>>xsimpl>>
  first_x_assum irule>>
  simp[check_scpstep_list_def]
QED

Finalise check_scpstep_arr_spec;

(*** Reading and checking a proof file, line by line ***)

val res = cml_trans parse_nat_until_zero_def;
val res = cml_trans parse_root_def;
val res = cml_trans parse_rup_add_def;
val res = cml_trans parse_arb_del_def;
val res = cml_trans parse_pro_aux_def;
val res = cml_trans parse_pro_def;
val res = cml_trans parse_sko_def;
val res = cml_trans parse_sum_def;
val res = cml_trans parse_scpstep_def;

Definition parse_and_run_list_def:
  parse_and_run_list pc fmlls tgls sc Clist b l =
  case parse_scpstep l of
    NONE => NONE
  | SOME step => check_scpstep_list step pc fmlls tgls sc Clist b
End

Quote add_cakeml:
  fun parse_and_run_arr lno pc fml tgs sc carr b l =
  case parse_scpstep l of
    None => raise Fail (format_failure lno "failed to parse line")
  | Some step => check_scpstep_arr lno step pc fml tgs sc carr b
End

Theorem parse_and_run_arr_spec:
  NUM lno lnov ∧
  LIST_TYPE (SUM_TYPE STRING_TYPE INT) l lv ∧
  SCPOG_PROB_CONF_TYPE pc pcv ∧
  SCPOG_SCPOG_CONF_TYPE sc scv ∧
  NUM b bv ∧
  store_ok fmlls tgls Clist b
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "parse_and_run_arr" (get_ml_prog_state()))
    [lnov; pcv; fmlv; tgv; scv; Carrv; bv; lv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
      ARRAY_OF NUM Carrv Clist)
    (POSTve
      (λv.
        SEP_EXISTS v1 v2 v3 v4 v5 fmlls' tgls' sc' Clist' b'.
          &(v = Conv NONE [v1; v2; v3; v4; v5]) *
          ARRAY_OF vcclause_TYPE v1 fmlls' *
          ARRAY_OF tag_TYPE v2 tgls' *
          ARRAY_OF NUM v4 Clist' *
          &(parse_and_run_list pc fmlls tgls sc Clist b l =
              SOME (fmlls',tgls',sc',Clist',b') ∧
            store_ok fmlls' tgls' Clist' b' ∧
            SCPOG_SCPOG_CONF_TYPE sc' v3 ∧ NUM b' v5))
      (λe.
        &(Fail_exn e ∧
          parse_and_run_list pc fmlls tgls sc Clist b l = NONE)))
Proof
  rw[parse_and_run_list_def]>>
  xcf "parse_and_run_arr" (get_ml_prog_state ())>>
  xlet_autop>>
  Cases_on`parse_scpstep l`>>
  gvs[OPTION_TYPE_def]>>
  xmatch
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    first_assum (irule_at Any))>>
  xapp>>xsimpl>>
  first_assum (irule_at Any)
QED

Quote add_cakeml:
  fun check_unsat'' fd lno pc fml tgs sc carr b =
    case input_toks fd of
      None => (fml, sc)
    | Some l =>
      (case parse_and_run_arr lno pc fml tgs sc carr b l of
        (fml', tgs', sc', carr', b') =>
        check_unsat'' fd (lno+1) pc fml' tgs' sc' carr' b')
End

Definition parse_and_run_file_list_def:
  (parse_and_run_file_list [] pc fmlls tgls sc Clist b =
    SOME (fmlls, sc)) ∧
  (parse_and_run_file_list (x::xs) pc fmlls tgls sc Clist b =
    case parse_and_run_list pc fmlls tgls sc Clist b (toks x) of
      NONE => NONE
    | SOME (fmlls', tgls', sc', Clist', b') =>
      parse_and_run_file_list xs pc fmlls' tgls' sc' Clist' b')
End

Theorem parse_and_run_file_list_eq:
  ∀ls pc fmlls tgls sc Clist b.
  parse_and_run_file_list ls pc fmlls tgls sc Clist b =
  case parse_scpsteps ls of
    NONE => NONE
  | SOME stps =>
    OPTION_MAP (λ(fmlls,tgls,sc,rest). (fmlls,sc))
      (check_scpsteps_list stps pc fmlls tgls sc Clist b)
Proof
  Induct
  >- simp[parse_and_run_file_list_def,parse_scpsteps_def,
      check_scpsteps_list_def]>>
  simp[parse_and_run_file_list_def,parse_scpsteps_def,parse_and_run_list_def]>>
  rw[]>>
  qmatch_goalsub_rename_tac`parse_scpstep (toks l)`>>
  Cases_on`parse_scpstep (toks l)`>>
  simp[]>>
  qmatch_goalsub_rename_tac`check_scpstep_list stp pc fmlls tgls sc Clist b`>>
  Cases_on`parse_scpsteps ls`>>
  simp[check_scpsteps_list_def]>>
  Cases_on`check_scpstep_list stp pc fmlls tgls sc Clist b`>>
  simp[]>>
  qmatch_asmsub_rename_tac`check_scpstep_list stp pc fmlls tgls sc Clist b =
    SOME res`>>
  PairCases_on`res`>>
  simp[]
QED

Theorem check_unsat''_spec:
  ∀lines fs fmlv fmlls tgv tgls Clist Carrv lno lnov pc pcv sc scv b bv.
  NUM lno lnov ∧
  SCPOG_PROB_CONF_TYPE pc pcv ∧
  SCPOG_SCPOG_CONF_TYPE sc scv ∧
  NUM b bv ∧
  store_ok fmlls tgls Clist b
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_unsat''" (get_ml_prog_state()))
    [fdv; lnov; pcv; fmlv; tgv; scv; Carrv; bv]
    (STDIO fs * ARRAY_OF vcclause_TYPE fmlv fmlls *
      ARRAY_OF tag_TYPE tgv tgls * ARRAY_OF NUM Carrv Clist *
      INSTREAM_LINES #"\n" fd fdv lines fs)
    (POSTve
      (λv.
        SEP_EXISTS k v1 v2 fmlls' sc'.
          STDIO (forwardFD fs fd k) *
          INSTREAM_LINES #"\n" fd fdv [] (forwardFD fs fd k) *
          &(v = Conv NONE [v1; v2]) *
          ARRAY_OF vcclause_TYPE v1 fmlls' *
          &(parse_and_run_file_list lines pc fmlls tgls sc Clist b =
              SOME (fmlls',sc') ∧
            SCPOG_SCPOG_CONF_TYPE sc' v2))
      (λe.
        SEP_EXISTS k lines'.
          STDIO (forwardFD fs fd k) *
          INSTREAM_LINES #"\n" fd fdv lines' (forwardFD fs fd k) *
          &(Fail_exn e ∧
            parse_and_run_file_list lines pc fmlls tgls sc Clist b = NONE)))
Proof
  Induct>>rw[]>>
  xcf "check_unsat''" (get_ml_prog_state ())
  >- (
    xlet`POSTv v. SEP_EXISTS k.
      ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
      ARRAY_OF NUM Carrv Clist *
      STDIO (forwardFD fs fd k) *
      INSTREAM_LINES #"\n" fd fdv [] (forwardFD fs fd k) *
      &OPTION_TYPE (LIST_TYPE (SUM_TYPE STRING_TYPE INT)) NONE v`
    >- (
      xapp_spec input_toks_spec>>
      qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
        ARRAY_OF NUM Carrv Clist`,`[]`,`fs`,`fd`]>>
      xsimpl>>
      rpt strip_tac>>
      qmatch_goalsub_rename_tac`STDIO (forwardFD fs fd k) * _ ==>> _`>>
      qexists_tac`k`>>
      xsimpl)>>
    gvs[OPTION_TYPE_def]>>
    xmatch>>
    xcon>>xsimpl>>
    simp[parse_and_run_file_list_def]>>
    qexists_tac`k`>>
    xsimpl)>>
  qmatch_goalsub_rename_tac`INSTREAM_LINES _ fd fdv (ln::lines) fs`>>
  xlet`POSTv v. SEP_EXISTS k.
    ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
    ARRAY_OF NUM Carrv Clist *
    STDIO (forwardFD fs fd k) *
    INSTREAM_LINES #"\n" fd fdv lines (forwardFD fs fd k) *
    &OPTION_TYPE (LIST_TYPE (SUM_TYPE STRING_TYPE INT)) (SOME (toks ln)) v`
  >- (
    xapp_spec input_toks_spec>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF tag_TYPE tgv tgls *
      ARRAY_OF NUM Carrv Clist`,`ln::lines`,`fs`,`fd`]>>
    xsimpl>>
    rpt strip_tac>>
    qmatch_goalsub_rename_tac`STDIO (forwardFD fs fd k) * _ ==>> _`>>
    qexists_tac`k`>>
    xsimpl)>>
  gvs[OPTION_TYPE_def]>>
  xmatch>>
  xlet`POSTve
    (λv. SEP_EXISTS v1 v2 v3 v4 v5 fmlls' tgls' sc' Clist' b'.
      STDIO (forwardFD fs fd k) *
      INSTREAM_LINES #"\n" fd fdv lines (forwardFD fs fd k) *
      &(v = Conv NONE [v1; v2; v3; v4; v5]) *
      ARRAY_OF vcclause_TYPE v1 fmlls' * ARRAY_OF tag_TYPE v2 tgls' *
      ARRAY_OF NUM v4 Clist' *
      &(parse_and_run_list pc fmlls tgls sc Clist b (toks ln) =
          SOME (fmlls',tgls',sc',Clist',b') ∧
        store_ok fmlls' tgls' Clist' b' ∧
        SCPOG_SCPOG_CONF_TYPE sc' v3 ∧ NUM b' v5))
    (λe.
      STDIO (forwardFD fs fd k) *
      INSTREAM_LINES #"\n" fd fdv lines (forwardFD fs fd k) *
      &(Fail_exn e ∧
        parse_and_run_list pc fmlls tgls sc Clist b (toks ln) = NONE))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac [`STDIO (forwardFD fs fd k) *
        INSTREAM_LINES #"\n" fd fdv lines (forwardFD fs fd k)`,
      `tgls`,`sc`,`pc`,`toks ln`,`fmlls`,`b`,`Clist`,`lno`]>>
    xsimpl>>
    rw[]>>
    xsimpl)
  >- (
    xsimpl>>
    simp[parse_and_run_file_list_def]>>
    rw[]>>
    qexistsl_tac [`k`,`lines`]>>
    xsimpl)>>
  gvs[]>>
  xmatch>>
  xlet_autop>>
  xapp>>
  qexistsl_tac [`emp`,`tgls'`,`sc'`,`pc`,`forwardFD fs fd k`,`fmlls'`,`b'`,
    `Clist'`]>>
  xsimpl>>
  first_assum (irule_at Any)>>
  simp[parse_and_run_file_list_def,forwardFD_o]>>
  rw[]
  >- (
    qmatch_goalsub_rename_tac`forwardFD fs fd (k + j)`>>
    qexists_tac`k + j`>>
    xsimpl)>>
  qmatch_goalsub_rename_tac`INSTREAM_LINES _ fd fdv rest (forwardFD fs fd (k + j))`>>
  qexistsl_tac [`k + j`,`rest`]>>
  xsimpl
QED

(*** The final check ***)

(* TMC *)
Quote add_cakeml:
  fun input_clauses_arr i n fml =
    if n < i then []
    else
      let val v = Array.lookup fml vcc_none i in
        if is_vcc_none_arr v then input_clauses_arr (i+1) n fml
        else v :: input_clauses_arr (i+1) n fml
      end
End

Theorem input_clauses_arr_spec:
  ∀i n fmlls iv nv.
  NUM i iv ∧
  NUM n nv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "input_clauses_arr" (get_ml_prog_state()))
    [iv; nv; fmlv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls)
    (POSTv v.
      ARRAY_OF vcclause_TYPE fmlv fmlls *
      &LIST_TYPE vcclause_TYPE (input_clauses i n fmlls) v)
Proof
  ho_match_mp_tac input_clauses_ind>>
  rw[]>>
  xcf "input_clauses_arr" (get_ml_prog_state ())>>
  xlet_autop>>
  simp[Once input_clauses_def]>>
  xif
  >- (
    xcon>>xsimpl>>
    simp[LIST_TYPE_def])>>
  xlet`POSTv v.
    ARRAY_OF vcclause_TYPE fmlv fmlls *
    &vcclause_TYPE (any_el i fmlls vcc_none) v`
  >- (
    xapp_spec (Q.ISPEC`vcclause_TYPE` ARRAY_OF_lookup_spec)>>
    qexistsl_tac [`emp`,`fmlls`,`i`,`vcc_none`]>>
    xsimpl>>
    simp[vcc_none_v_thm])>>
  xlet_autop>>
  xif
  >- (
    xlet_autop>>
    xapp>>xsimpl)>>
  fs[]>>
  xlet_autop>>
  xlet_auto>>
  xcon>>xsimpl>>
  simp[LIST_TYPE_def]
QED

val res = cml_trans is_unit_def;

Quote add_cakeml:
  fun contains_unit_arr_aux fml r i =
  if i = 0 then False
  else
    let val i1 = Unsafe.Arith.subWitness i 1 fml in
    is_unit r (Unsafe.sub fml i1) orelse
    contains_unit_arr_aux fml r i1
    end
End

Theorem contains_unit_arr_aux_spec:
  ∀fmlls r i rv iv.
  INT r rv ∧
  NUM i iv ∧
  i ≤ LENGTH fmlls
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "contains_unit_arr_aux" (get_ml_prog_state()))
    [fmlv; rv; iv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls)
    (POSTv resv.
      &BOOL (contains_unit_list_aux fmlls r i) resv *
      ARRAY_OF vcclause_TYPE fmlv fmlls)
Proof
  ho_match_mp_tac contains_unit_list_aux_ind>>rw[]>>
  xcf "contains_unit_arr_aux" (get_ml_prog_state ())>>
  xlet_autop>>
  xif
  >- (
    xcon>>xsimpl>>
    simp[Once contains_unit_list_aux_def]>>
    EVAL_TAC)>>
  xlet_auto_spec (SOME (Q.ISPEC`vcclause_TYPE` num_sub_arr_spec))
  >- xsimpl>>
  simp[Once contains_unit_list_aux_def]>>
  xlet_auto_spec
    (SOME (Q.SPEC`fmlls` (Q.ISPEC`vcclause_TYPE` ARRAY_OF_unsafe_sub_spec)))
  >- xsimpl>>
  xlet_autop>>
  simp[any_el_ALT]>>
  xlog>>
  IF_CASES_TAC
  >- (xsimpl>>gvs[])>>
  gvs[any_el_ALT]>>
  xapp>>
  xsimpl
QED

Quote add_cakeml:
  fun contains_unit_arr fml r =
  contains_unit_arr_aux fml r (Array.length fml)
End

Theorem contains_unit_arr_spec:
  INT r rv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "contains_unit_arr" (get_ml_prog_state()))
    [fmlv; rv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls)
    (POSTv resv.
      &BOOL (contains_unit_list fmlls r) resv *
      ARRAY_OF vcclause_TYPE fmlv fmlls)
Proof
  rw[]>>
  xcf "contains_unit_arr" (get_ml_prog_state ())>>
  xlet_auto_spec (SOME (Q.ISPEC`vcclause_TYPE` ARRAY_OF_length_spec))
  >- (qrefinel [`_`,`fmlls`]>>xsimpl)>>
  xapp>>
  qrefinel [`_`,`r`,`LENGTH fmlls`,`fmlls`]>>
  simp[contains_unit_list_def]>>
  xsimpl
QED

val res = cml_trans child_nodes_def;
val res = cml_trans to_scpnv_def;
val SCPOG_SWEEP_SCPNV_TYPE_def = fetch "-" "SCPOG_SWEEP_SCPNV_TYPE_def";
val res = cml_trans to_nodes_def;
val res = cml_trans scpnv_args_def;
val res = cml_trans max_num_def;
val res = cml_trans max_node_def;
val res = cml_trans scpn_vec_def;
val res = cml_trans var_clauses_def;
val res = cml_trans (all_contain_def |> REWRITE_RULE [MEMBER_INTRO]);
val res = cml_trans all_ones_def;
val res = cml_trans batch_mask_def;

Definition bit_or_def[simp]:
  bit_or x y = smallnum_or x y
End

val res = cml_trans_pre "bit_or_pre" bit_or_def;

Theorem bit_or_pre[local]:
  bit_or_pre x y ⇔ x < 2 ** 30 ∧ y < 2 ** 30
Proof
  `x < 2 ** 30 ∧ y < 2 ** 30 ⇒ smallnum_or x y < 2 ** 30` by
    metis_tac[smallnum_or_lt]>>
  fs[fetch "-" "bit_or_pre_def",int_or_smallnum_or,
    semanticPrimitivesTheory.index_in_bounds_def]
QED

val _ = update_precondition bit_or_pre;

Definition bit_and_def[simp]:
  bit_and x y = smallnum_and x y
End

val res = cml_trans_pre "bit_and_pre" bit_and_def;

Theorem bit_and_pre[local]:
  bit_and_pre x y ⇔ x < 2 ** 30 ∧ y < 2 ** 30
Proof
  `x < 2 ** 30 ∧ y < 2 ** 30 ⇒ smallnum_and x y < 2 ** 30` by
    metis_tac[smallnum_and_lt]>>
  fs[fetch "-" "bit_and_pre_def",int_and_smallnum_and,
    semanticPrimitivesTheory.index_in_bounds_def]
QED

val _ = update_precondition bit_and_pre;

Quote add_cakeml:
  fun index_lits_arr nv v ls i pos neg =
  if Vector.length ls <= i then ()
  else
    let val l = Vector.sub ls i
        val x = var_ilit l in
      (if nv < x then ()
       else if l > 0 then Array.update pos x (v :: Array.sub pos x)
       else Array.update neg x (v :: Array.sub neg x);
       index_lits_arr nv v ls (i+1) pos neg)
    end
End

Theorem index_lits_arr_spec:
  ∀i iv ps qs.
  NUM nv nvv ∧ NUM v vv ∧
  VECTOR_TYPE INT (Vector ls) lsv ∧ NUM i iv ∧
  LENGTH ps = nv + 1 ∧ LENGTH qs = nv + 1
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "index_lits_arr" (get_ml_prog_state()))
    [nvv; vv; lsv; iv; psv; qsv]
    (ARRAY_OF (LIST_TYPE NUM) psv ps * ARRAY_OF (LIST_TYPE NUM) qsv qs)
    (POSTv uv. &UNIT_TYPE () uv *
      ARRAY_OF (LIST_TYPE NUM) psv (FST (index_lits nv v (DROP i ls) ps qs)) *
      ARRAY_OF (LIST_TYPE NUM) qsv (SND (index_lits nv v (DROP i ls) ps qs)))
Proof
  completeInduct_on`LENGTH ls - i`>>
  rw[]>>
  xcf "index_lits_arr" (get_ml_prog_state ())>>
  xlet_autop>>
  xlet_autop>>
  xif
  >- (
    gvs[length_def,DROP_LENGTH_TOO_LONG,index_lits_def]>>
    xcon>>xsimpl)>>
  gvs[length_def,NOT_LESS_EQUAL]>>
  xlet_auto
  >- (
    xsimpl>>
    simp[length_def])>>
  gvs[sub_def,DROP_EL_CONS]>>
  rpt xlet_autop>>
  xlet`POSTv uv.
    ARRAY_OF (LIST_TYPE NUM) psv
      (if ¬(nv < var_ilit (EL i ls)) ∧ EL i ls > 0
       then LUPDATE (v::EL (var_ilit (EL i ls)) ps) (var_ilit (EL i ls)) ps
       else ps) *
    ARRAY_OF (LIST_TYPE NUM) qsv
      (if ¬(nv < var_ilit (EL i ls)) ∧ ¬(EL i ls > 0)
       then LUPDATE (v::EL (var_ilit (EL i ls)) qs) (var_ilit (EL i ls)) qs
       else qs)`
  >- (
    xif
    >- (xcon>>xsimpl)>>
    xlet_autop>>
    xif
    >- (
      xlet_auto_spec (SOME (Q.ISPEC`LIST_TYPE NUM` ARRAY_OF_sub_spec))
      >- xsimpl>>
      xlet_autop>>
      xapp_spec (Q.ISPEC`LIST_TYPE NUM` ARRAY_OF_update_spec)>>
      qexistsl_tac [`ARRAY_OF (LIST_TYPE NUM) qsv qs`,`ps`,
        `v::EL (var_ilit (EL i ls)) ps`,`var_ilit (EL i ls)`]>>
      xsimpl>>
      simp[LIST_TYPE_def])>>
    xlet_auto_spec (SOME (Q.ISPEC`LIST_TYPE NUM` ARRAY_OF_sub_spec))
    >- xsimpl>>
    xlet_autop>>
    xapp_spec (Q.ISPEC`LIST_TYPE NUM` ARRAY_OF_update_spec)>>
    qexistsl_tac [`ARRAY_OF (LIST_TYPE NUM) psv ps`,`qs`,
      `v::EL (var_ilit (EL i ls)) qs`,`var_ilit (EL i ls)`]>>
    xsimpl>>
    simp[LIST_TYPE_def])>>
  qmatch_goalsub_abbrev_tac`ARRAY_OF _ psv ps1 * ARRAY_OF _ qsv qs1`>>
  `index_lits nv v (EL i ls::DROP (i+1) ls) ps qs =
      index_lits nv v (DROP (i+1) ls) ps1 qs1 ∧
    LENGTH ps1 = nv + 1 ∧ LENGTH qs1 = nv + 1` by (
    Cases_on`nv < var_ilit (EL i ls)`>>
    Cases_on`EL i ls > 0`>>
    simp[index_lits_def,Abbr`ps1`,Abbr`qs1`])>>
  simp[]>>
  xlet_autop>>
  xapp>>
  xsimpl>>
  qexistsl_tac [`qs1`,`ps1`,`i+1`]>>
  simp[]
QED

Quote add_cakeml:
  fun index_scp_arr nv scp pos neg =
  case scp of
    [] => ()
  | ((v,n)::ns) =>
    (index_lits_arr nv v (scpn_vec n) 0 pos neg;
     index_scp_arr nv ns pos neg)
End

Theorem index_scp_arr_spec:
  ∀ns nsv ps qs.
  NUM nv nvv ∧
  LIST_TYPE (PAIR_TYPE NUM SCPOG_CNF_SCPN_TYPE) ns nsv ∧
  LENGTH ps = nv + 1 ∧ LENGTH qs = nv + 1
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "index_scp_arr" (get_ml_prog_state()))
    [nvv; nsv; psv; qsv]
    (ARRAY_OF (LIST_TYPE NUM) psv ps * ARRAY_OF (LIST_TYPE NUM) qsv qs)
    (POSTv uv. &UNIT_TYPE () uv *
      ARRAY_OF (LIST_TYPE NUM) psv (FST (index_scp nv ns ps qs)) *
      ARRAY_OF (LIST_TYPE NUM) qsv (SND (index_scp nv ns ps qs)))
Proof
  Induct
  >- (
    rw[]>>
    xcf "index_scp_arr" (get_ml_prog_state ())>>
    gvs[LIST_TYPE_def]>>
    xmatch>>
    simp[index_scp_def]>>
    xcon>>xsimpl)>>
  Cases>>
  rename1`(v,n)::ns`>>
  rw[]>>
  xcf "index_scp_arr" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def,PAIR_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  namedCases_on`scpn_vec n` ["ls"]>>
  xlet_autop>>
  namedCases_on`index_lits nv v ls ps qs` ["ps1 qs1"]>>
  drule index_lits_thm>>
  rw[]>>
  simp[index_scp_def,scpn_args_def,toList_thm]>>
  xapp>>
  qexistsl_tac [`emp`,`qs1`,`ps1`]>>
  xsimpl
QED

(* b becomes the array of the first i lists of a, as vectors. Each list is
  removed from a, so that it does not stay in memory with its copy. *)
Quote add_cakeml:
  fun freeze_arr a b i =
  if i = 0 then ()
  else
    let val i = i - 1 in
      (Array.update b i (Vector.fromList (Array.sub a i));
       Array.update a i [];
       freeze_arr a b i)
    end
End

Theorem freeze_arr_spec:
  ∀i iv xs ys.
  NUM i iv ∧
  i ≤ LENGTH xs ∧ LENGTH ys = LENGTH xs
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "freeze_arr" (get_ml_prog_state()))
    [av; bv; iv]
    (ARRAY_OF (LIST_TYPE NUM) av xs * ARRAY_OF (VECTOR_TYPE NUM) bv ys)
    (POSTv uv. &UNIT_TYPE () uv *
      ARRAY_OF (LIST_TYPE NUM) av (REPLICATE i [] ++ DROP i xs) *
      ARRAY_OF (VECTOR_TYPE NUM) bv (MAP Vector (TAKE i xs) ++ DROP i ys))
Proof
  completeInduct_on`i`>>
  rw[]>>
  xcf "freeze_arr" (get_ml_prog_state ())>>
  xlet_autop>>
  xif
  >- (xcon>>xsimpl)>>
  xlet_autop>>
  xlet_auto_spec (SOME (Q.ISPEC`LIST_TYPE NUM` ARRAY_OF_sub_spec))
  >- xsimpl>>
  xlet_autop>>
  xlet_auto_spec (SOME (Q.ISPEC`VECTOR_TYPE NUM` ARRAY_OF_update_spec))
  >- xsimpl>>
  xlet_autop>>
  qabbrev_tac`xs1 = LUPDATE [] (i-1) xs`>>
  qabbrev_tac`ys1 = LUPDATE (Vector (EL (i-1) xs)) (i-1) ys`>>
  xlet`POSTv uv.
    ARRAY_OF (LIST_TYPE NUM) av xs1 * ARRAY_OF (VECTOR_TYPE NUM) bv ys1`
  >- (
    xapp_spec (Q.ISPEC`LIST_TYPE NUM` ARRAY_OF_update_spec)>>
    qexistsl_tac [`ARRAY_OF (VECTOR_TYPE NUM) bv ys1`,`xs`,`[]`,`i-1`]>>
    simp[LIST_TYPE_def]>>
    xsimpl)>>
  `MAP Vector (TAKE i xs) ++ DROP i ys =
      MAP Vector (TAKE (i-1) xs1) ++ DROP (i-1) ys1 ∧
    REPLICATE i [] ++ DROP i xs = REPLICATE (i-1) [] ++ DROP (i-1) xs1` by (
    simp[Abbr`xs1`,Abbr`ys1`,LIST_EQ_REWRITE]>>
    rpt strip_tac>>
    `x < i - 1 ∨ x = i - 1 ∨ i ≤ x` by simp[]>>
    simp[EL_APPEND_EQN,EL_MAP,EL_TAKE,EL_DROP,EL_LUPDATE,EL_REPLICATE])>>
  xapp>>
  qexistsl_tac [`emp`,`ys1`,`xs1`,`i-1`]>>
  simp[Abbr`xs1`,Abbr`ys1`]>>
  xsimpl
QED

val res = cml_trans no_input_def;

Quote add_cakeml:
  fun blank_sums_arr nv scp vals =
  case scp of
    [] => ()
  | ((v,n)::ns) =>
    (if no_input nv n then Array.update vals v all_ones else ();
     blank_sums_arr nv ns vals)
End

Theorem blank_sums_arr_spec:
  ∀ns nsv vals.
  NUM nv nvv ∧
  LIST_TYPE (PAIR_TYPE NUM SCPOG_CNF_SCPN_TYPE) ns nsv ∧
  EVERY (λv. v < LENGTH vals) (MAP FST ns)
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "blank_sums_arr" (get_ml_prog_state()))
    [nvv; nsv; valsv]
    (ARRAY_OF NUM valsv vals)
    (POSTv uv. &UNIT_TYPE () uv *
      ARRAY_OF NUM valsv (blank_sums nv ns vals))
Proof
  Induct
  >- (
    rw[]>>
    xcf "blank_sums_arr" (get_ml_prog_state ())>>
    gvs[LIST_TYPE_def]>>
    xmatch>>
    simp[blank_sums_def]>>
    xcon>>xsimpl)>>
  Cases>>
  rename1`(v,n)::ns`>>
  rw[]>>
  xcf "blank_sums_arr" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def,PAIR_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  xlet`POSTv uv.
    ARRAY_OF NUM valsv
      (if no_input nv n then LUPDATE all_ones v vals else vals)`
  >- (
    xif
    >- (
      xapp_spec (Q.ISPEC`NUM` ARRAY_OF_update_spec)>>
      qexistsl_tac [`emp`,`vals`,`all_ones`,`v`]>>
      xsimpl>>
      simp[fetch "-" "all_ones_v_thm"])>>
    xcon>>xsimpl)>>
  simp[blank_sums_def]>>
  xapp>>
  xsimpl>>
  rw[]
QED

Quote add_cakeml:
  fun set_nodes_arr b vs i vals clash =
  if Vector.length vs <= i then clash
  else
    let val v = Vector.sub vs i
        val x = Array.sub vals v in
      (Array.update vals v (bit_or x b);
       set_nodes_arr b vs (i+1) vals (bit_or clash (bit_and x b)))
    end
End

Theorem set_nodes_arr_spec:
  ∀i vals clash iv cv.
  NUM b bv ∧ VECTOR_TYPE NUM (Vector vs) vsv ∧
  NUM i iv ∧ NUM clash cv ∧
  b < 2 ** 30 ∧ clash < 2 ** 30 ∧
  vals_ok n vals ∧ EVERY (λv. v < n) vs ∧
  set_nodes b (DROP i vs) vals clash = (vals1,clash1)
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "set_nodes_arr" (get_ml_prog_state()))
    [bv; vsv; iv; valsv; cv]
    (ARRAY_OF NUM valsv vals)
    (POSTv cv'.
      ARRAY_OF NUM valsv vals1 *
      &(NUM clash1 cv' ∧ vals_ok n vals1 ∧ clash1 < 2 ** 30))
Proof
  completeInduct_on`LENGTH vs - i`>>
  rw[]>>
  xcf "set_nodes_arr" (get_ml_prog_state ())>>
  xlet_autop>>
  xlet_autop>>
  xif
  >- (
    gvs[length_def,DROP_LENGTH_TOO_LONG,set_nodes_def]>>
    xvar>>xsimpl)>>
  gvs[length_def,NOT_LESS_EQUAL]>>
  `EL i vs < n` by fs[EVERY_EL]>>
  drule_all vals_ok_EL>>
  strip_tac>>
  xlet_auto
  >- (
    xsimpl>>
    simp[length_def])>>
  gvs[sub_def,DROP_EL_CONS,set_nodes_def]>>
  qmatch_asmsub_abbrev_tac`LUPDATE (smallnum_or x b) v vals`>>
  `smallnum_or x b < 2 ** 30 ∧ smallnum_and x b < 2 ** 30 ∧
    smallnum_or clash (smallnum_and x b) < 2 ** 30` by
    simp[smallnum_or_lt,smallnum_and_lt]>>
  `vals_ok n (LUPDATE (smallnum_or x b) v vals)` by
    simp[vals_ok_LUPDATE]>>
  fs[]>>
  xlet`POSTv xv. ARRAY_OF NUM valsv vals * &NUM x xv`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_sub_spec)>>
    qexistsl_tac [`emp`,`vals`,`v`]>>
    xsimpl)>>
  xlet_autop>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_update_spec))
  >- xsimpl>>
  rpt xlet_autop>>
  xapp>>
  xsimpl>>
  qexistsl_tac [`smallnum_or clash (smallnum_and x b)`,`i+1`,`vs`]>>
  unabbrev_all_tac>>
  simp[]
QED

(* The literal index: for every variable, the nodes that have it as a positive
  and as a negative argument *)
Overload "INDEX" = ``λpsv qsv ps qs.
  ARRAY_OF (VECTOR_TYPE NUM) psv (MAP Vector ps) *
  ARRAY_OF (VECTOR_TYPE NUM) qsv (MAP Vector qs)``

Quote add_cakeml:
  fun set_lits_arr nv pos neg b ls vals clash =
  case ls of
    [] => clash
  | (l::ls) =>
    let val x = var_ilit l in
      if nv < x then set_lits_arr nv pos neg b ls vals clash
      else
        let val vs = if l > 0 then Array.sub pos x else Array.sub neg x
            val clash = set_nodes_arr b vs 0 vals clash in
          set_lits_arr nv pos neg b ls vals clash
        end
    end
End

Theorem set_lits_arr_spec:
  ∀ls lsv vals clash cv.
  NUM nv nvv ∧ NUM b bv ∧
  LIST_TYPE INT ls lsv ∧ NUM clash cv ∧
  b < 2 ** 30 ∧ clash < 2 ** 30 ∧
  vals_ok n vals ∧ index_bnd nv n ps qs ∧
  set_lits nv ps qs b ls vals clash = (vals1,clash1)
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "set_lits_arr" (get_ml_prog_state()))
    [nvv; psv; qsv; bv; lsv; valsv; cv]
    (INDEX psv qsv ps qs * ARRAY_OF NUM valsv vals)
    (POSTv cv'.
      INDEX psv qsv ps qs * ARRAY_OF NUM valsv vals1 *
      &(NUM clash1 cv' ∧ vals_ok n vals1 ∧ clash1 < 2 ** 30))
Proof
  Induct>>
  rw[]>>
  xcf "set_lits_arr" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (
    gvs[set_lits_def]>>
    xvar>>xsimpl)>>
  rename1`INT l lv`>>
  rpt xlet_autop>>
  gvs[set_lits_def]>>
  xif
  >- (
    gvs[]>>
    xapp>>
    xsimpl>>
    qexists_tac`clash`>>
    simp[])>>
  gvs[]>>
  pairarg_tac>>
  gvs[]>>
  rename1`set_nodes _ _ _ _ = (vals2,clash2)`>>
  xlet_autop>>
  xlet`POSTv vsv.
    INDEX psv qsv ps qs * ARRAY_OF NUM valsv vals *
    &VECTOR_TYPE NUM
      (Vector (if l > 0 then EL (var_ilit l) ps else EL (var_ilit l) qs)) vsv`
  >- (
    gvs[index_bnd_def]>>
    xif>>
    xapp_spec (Q.ISPEC`VECTOR_TYPE NUM` ARRAY_OF_sub_spec)
    >- (
      qexistsl_tac [`ARRAY_OF (VECTOR_TYPE NUM) qsv (MAP Vector qs) *
        ARRAY_OF NUM valsv vals`,`MAP Vector ps`,`var_ilit l`]>>
      xsimpl>>
      simp[EL_MAP])>>
    qexistsl_tac [`ARRAY_OF (VECTOR_TYPE NUM) psv (MAP Vector ps) *
      ARRAY_OF NUM valsv vals`,`MAP Vector qs`,`var_ilit l`]>>
    xsimpl>>
    simp[EL_MAP])>>
  qmatch_asmsub_abbrev_tac`VECTOR_TYPE NUM (Vector vs)`>>
  `EVERY (λv. v < n) vs` by (
    gvs[index_bnd_def,Abbr`vs`]>>
    rw[]>>
    fs[EVERY_EL])>>
  xlet`POSTv cv1.
    INDEX psv qsv ps qs * ARRAY_OF NUM valsv vals2 *
    &(NUM clash2 cv1 ∧ vals_ok n vals2 ∧ clash2 < 2 ** 30)`
  >- (
    xapp>>
    xsimpl>>
    qexistsl_tac [`INDEX psv qsv ps qs`,`vals2`,`vals`,`n`,`clash2`,`b`,
      `clash`,`vs`]>>
    xsimpl)>>
  xapp>>
  xsimpl>>
  qexists_tac`clash2`>>
  simp[]
QED

Quote add_cakeml:
  fun fill_arr nv pos neg b cs vals clash =
  case cs of
    [] => clash
  | (c::cs) =>
    let val clash =
          set_lits_arr nv pos neg b (Vector.toList c) vals clash in
      fill_arr nv pos neg (2 * b) cs vals clash
    end
End

Theorem fill_arr_spec:
  ∀cs csv b bv vals clash cv.
  NUM nv nvv ∧ NUM b bv ∧
  VCFML_TYPE cs csv ∧ NUM clash cv ∧
  b * 2 ** LENGTH cs ≤ 2 ** 30 ∧ clash < 2 ** 30 ∧
  vals_ok n vals ∧ index_bnd nv n ps qs ∧
  fill nv ps qs b cs vals clash = (vals1,clash1)
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "fill_arr" (get_ml_prog_state()))
    [nvv; psv; qsv; bv; csv; valsv; cv]
    (INDEX psv qsv ps qs * ARRAY_OF NUM valsv vals)
    (POSTv cv'.
      INDEX psv qsv ps qs * ARRAY_OF NUM valsv vals1 *
      &(NUM clash1 cv' ∧ vals_ok n vals1 ∧ clash1 < 2 ** 30))
Proof
  Induct>>
  rw[]>>
  xcf "fill_arr" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (
    gvs[fill_def]>>
    xvar>>xsimpl)>>
  gvs[fill_def]>>
  pairarg_tac>>
  gvs[]>>
  rename1`set_lits _ _ _ _ _ _ _ = (vals2,clash2)`>>
  rename1`toList c`>>
  `2 * b * 2 ** LENGTH cs ≤ 2 ** 30` by gvs[EXP]>>
  `2 * b ≤ 2 ** 30` by (
    irule LESS_EQ_TRANS>>
    first_assum (irule_at Any)>>
    simp[])>>
  `b < 2 ** 30` by fs[]>>
  xlet_autop>>
  xlet`POSTv cv1.
    INDEX psv qsv ps qs * ARRAY_OF NUM valsv vals2 *
    &(NUM clash2 cv1 ∧ vals_ok n vals2 ∧ clash2 < 2 ** 30)`
  >- (
    xapp>>
    qexistsl_tac [`emp`,`vals2`,`vals`,`qs`,`ps`,`n`,`clash2`]>>
    xsimpl>>
    qexistsl_tac [`b`,`clash`,`toList c`,`nv`]>>
    fs[])>>
  xlet_autop>>
  xapp>>
  xsimpl>>
  qexistsl_tac [`2 * b`,`clash2`]>>
  fs[]
QED

Quote add_cakeml:
  fun sweep_and_arr v ns vals clash =
  case ns of
    [] => clash
  | (n::ns) =>
    let val x = Array.sub vals v
        val y = Array.sub vals n in
      (Array.update vals v (bit_or x y);
       sweep_and_arr v ns vals (bit_or clash (bit_and x y)))
    end
End

Theorem sweep_and_arr_spec:
  ∀ns nsv vals clash cv.
  NUM v vv ∧ LIST_TYPE NUM ns nsv ∧ NUM clash cv ∧
  clash < 2 ** 30 ∧ vals_ok n vals ∧
  v < n ∧ EVERY (λu. u < n) ns ∧
  sweep_and v ns vals clash = (vals1,clash1)
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "sweep_and_arr" (get_ml_prog_state()))
    [vv; nsv; valsv; cv]
    (ARRAY_OF NUM valsv vals)
    (POSTv cv'.
      ARRAY_OF NUM valsv vals1 *
      &(NUM clash1 cv' ∧ vals_ok n vals1 ∧ clash1 < 2 ** 30))
Proof
  Induct>>
  rw[]>>
  xcf "sweep_and_arr" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (
    gvs[sweep_and_def]>>
    xvar>>xsimpl)>>
  rename1`u < n`>>
  gvs[sweep_and_def]>>
  drule vals_ok_EL>>
  disch_then (fn th =>
    qspec_then`v` mp_tac th>>
    qspec_then`u` mp_tac th)>>
  rw[]>>
  qmatch_asmsub_abbrev_tac`LUPDATE (smallnum_or x y) v vals`>>
  `smallnum_or x y < 2 ** 30 ∧ smallnum_and x y < 2 ** 30 ∧
    smallnum_or clash (smallnum_and x y) < 2 ** 30` by
    simp[smallnum_or_lt,smallnum_and_lt]>>
  `vals_ok n (LUPDATE (smallnum_or x y) v vals)` by
    simp[vals_ok_LUPDATE]>>
  fs[]>>
  xlet`POSTv xv. ARRAY_OF NUM valsv vals * &NUM x xv`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_sub_spec)>>
    qexistsl_tac [`emp`,`vals`,`v`]>>
    xsimpl)>>
  xlet`POSTv yv. ARRAY_OF NUM valsv vals * &NUM y yv`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_sub_spec)>>
    qexistsl_tac [`emp`,`vals`,`u`]>>
    xsimpl)>>
  xlet_autop>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_update_spec))
  >- xsimpl>>
  rpt xlet_autop>>
  xapp>>
  xsimpl>>
  qexists_tac`smallnum_or clash (smallnum_and x y)`>>
  unabbrev_all_tac>>
  simp[]
QED

Quote add_cakeml:
  fun sweep_or_arr conj v ns vals =
  case ns of
    [] => ()
  | (n::ns) =>
    let val x = Array.sub vals v
        val y = Array.sub vals n in
      (Array.update vals v (if conj then bit_and x y else bit_or x y);
       sweep_or_arr conj v ns vals)
    end
End

Theorem sweep_or_arr_spec:
  ∀ns nsv vals.
  BOOL conj conjv ∧ NUM v vv ∧ LIST_TYPE NUM ns nsv ∧
  vals_ok n vals ∧ v < n ∧ EVERY (λu. u < n) ns
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "sweep_or_arr" (get_ml_prog_state()))
    [conjv; vv; nsv; valsv]
    (ARRAY_OF NUM valsv vals)
    (POSTv uv.
      ARRAY_OF NUM valsv (sweep_or conj v ns vals) *
      &(UNIT_TYPE () uv ∧ vals_ok n (sweep_or conj v ns vals)))
Proof
  Induct>>
  rw[]>>
  xcf "sweep_or_arr" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (
    gvs[sweep_or_def]>>
    xcon>>xsimpl)>>
  rename1`u < n`>>
  simp[sweep_or_def]>>
  drule vals_ok_EL>>
  disch_then (fn th =>
    qspec_then`v` mp_tac th>>
    qspec_then`u` mp_tac th)>>
  ntac 2 (impl_tac >- simp[]>>strip_tac)>>
  fs[]>>
  qmatch_goalsub_abbrev_tac`if conj then smallnum_and x y else _`>>
  qmatch_goalsub_abbrev_tac`LUPDATE z v vals`>>
  `z < 2 ** 30` by (
    `x < 2 ** 30 ∧ y < 2 ** 30` by simp[]>>
    `smallnum_or x y < 2 ** 30 ∧ smallnum_and x y < 2 ** 30` by
      metis_tac[smallnum_or_lt,smallnum_and_lt]>>
    fs[Abbr`z`]>>
    rw[])>>
  `vals_ok n (LUPDATE z v vals)` by simp[vals_ok_LUPDATE]>>
  xlet`POSTv xv. ARRAY_OF NUM valsv vals * &NUM x xv`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_sub_spec)>>
    qexistsl_tac [`emp`,`vals`,`v`]>>
    xsimpl)>>
  xlet`POSTv yv. ARRAY_OF NUM valsv vals * &NUM y yv`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_sub_spec)>>
    qexistsl_tac [`emp`,`vals`,`u`]>>
    xsimpl)>>
  xlet`POSTv zv. ARRAY_OF NUM valsv vals * &NUM z zv`
  >- (
    xif>>
    xapp>>
    qexistsl_tac [`ARRAY_OF NUM valsv vals`,`y`,`x`]>>
    simp[Abbr`z`]>>
    xsimpl)>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_update_spec))
  >- xsimpl>>
  xapp>>
  qexistsl_tac [`emp`,`LUPDATE z v vals`]>>
  xsimpl
QED

Quote add_cakeml:
  fun sweep_arr conj nodes vals clash =
  case nodes of
    [] => clash
  | ((v,n)::ns) =>
    (case n of
      Andv ls => sweep_arr conj ns vals (sweep_and_arr v ls vals clash)
    | Orv ls =>
      (sweep_or_arr conj v ls vals;
       sweep_arr conj ns vals clash))
End

Theorem sweep_arr_spec:
  ∀nodes nodesv vals clash cv.
  BOOL conj conjv ∧
  LIST_TYPE (PAIR_TYPE NUM SCPOG_SWEEP_SCPNV_TYPE) nodes nodesv ∧
  NUM clash cv ∧
  clash < 2 ** 30 ∧ vals_ok n vals ∧ nodes_bnd n nodes ∧
  sweep conj nodes vals clash = (vals1,clash1)
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "sweep_arr" (get_ml_prog_state()))
    [conjv; nodesv; valsv; cv]
    (ARRAY_OF NUM valsv vals)
    (POSTv cv'.
      ARRAY_OF NUM valsv vals1 *
      &(NUM clash1 cv' ∧ vals_ok n vals1 ∧ clash1 < 2 ** 30))
Proof
  Induct
  >- (
    rw[]>>
    xcf "sweep_arr" (get_ml_prog_state ())>>
    gvs[LIST_TYPE_def]>>
    xmatch>>
    gvs[sweep_def]>>
    xvar>>xsimpl)>>
  Cases>>
  rename1`(v,node)::nodes`>>
  rw[nodes_bnd_CONS]>>
  xcf "sweep_arr" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def,PAIR_TYPE_def]>>
  xmatch>>
  Cases_on`node`>>
  gvs[sweep_def,scpnv_args_def,SCPOG_SWEEP_SCPNV_TYPE_def]>>
  xmatch
  >- (
    pairarg_tac>>
    gvs[]>>
    rename1`sweep_and _ _ _ _ = (vals2,clash2)`>>
    xlet`POSTv cv1.
      ARRAY_OF NUM valsv vals2 *
      &(NUM clash2 cv1 ∧ vals_ok n vals2 ∧ clash2 < 2 ** 30)`
    >- (
      xapp>>
      qexistsl_tac [`emp`,`vals2`,`vals`,`n`,`clash2`]>>
      xsimpl>>
      qexistsl_tac [`clash`,`l`,`v`]>>
      simp[])>>
    xapp>>
    xsimpl>>
    qexists_tac`clash2`>>
    simp[])>>
  xlet_autop>>
  xapp>>
  xsimpl>>
  qexists_tac`clash`>>
  simp[]
QED

Quote add_cakeml:
  fun run_arr conj root nodes nv pos neg blank cs vals =
  if List.null cs then None
  else
    let
      val batch = List.take cs 30
      val u = Array.copyVec blank vals 0
      val clash = fill_arr nv pos neg 1 batch vals 0
      val clash = sweep_arr conj nodes vals clash
      val bad =
        if conj then
          let val mask = batch_mask batch in
            mask - bit_and mask (Array.sub vals root)
          end
        else clash
    in
      if bad = 0 then
        run_arr conj root nodes nv pos neg blank (List.drop cs 30) vals
      else Some (bad,batch)
    end
End

Theorem run_arr_spec:
  ∀cs csv vals.
  BOOL conj conjv ∧ NUM root rootv ∧
  LIST_TYPE (PAIR_TYPE NUM SCPOG_SWEEP_SCPNV_TYPE) nodes nodesv ∧
  NUM nv nvv ∧ VECTOR_TYPE NUM (Vector blank) blankv ∧
  VCFML_TYPE cs csv ∧
  vals_ok n blank ∧ LENGTH vals = n ∧
  root < n ∧ nodes_bnd n nodes ∧ index_bnd nv n ps qs
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "run_arr" (get_ml_prog_state()))
    [conjv; rootv; nodesv; nvv; psv; qsv; blankv; csv; valsv]
    (INDEX psv qsv ps qs * ARRAY_OF NUM valsv vals)
    (POSTv v. SEP_EXISTS vals1.
      INDEX psv qsv ps qs * ARRAY_OF NUM valsv vals1 *
      &(LENGTH vals1 = n ∧
        OPTION_TYPE (PAIR_TYPE NUM VCFML_TYPE)
          (run conj root nodes nv ps qs blank cs) v))
Proof
  gen_tac>>
  completeInduct_on`LENGTH cs`>>
  rw[]>>
  xcf "run_arr" (get_ml_prog_state ())>>
  xlet_autop>>
  xif
  >- (
    gvs[NULL_EQ]>>
    simp[Once run_def]>>
    xcon>>xsimpl>>
    qexists_tac`vals`>>
    simp[OPTION_TYPE_def]>>
    xsimpl)>>
  gvs[NULL_EQ]>>
  xlet_autop>>
  fs[mllistTheory.take_def]>>
  xlet`POSTv uv. INDEX psv qsv ps qs * ARRAY_OF NUM valsv blank`
  >- (
    `LENGTH blank = LENGTH vals` by fs[vals_ok_def]>>
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_copyVec_spec)>>
    qexistsl_tac [`INDEX psv qsv ps qs`,`vals`,`blank`,`0`]>>
    simp[DROP_LENGTH_TOO_LONG]>>
    xsimpl)>>
  simp[Once run_def]>>
  qabbrev_tac`batch = TAKE 30 cs`>>
  `LENGTH batch ≤ 30` by simp[Abbr`batch`,LENGTH_TAKE_EQ]>>
  qpat_x_assum`Abbrev (batch = _)` kall_tac>>
  pairarg_tac>>
  simp[]>>
  rename1`fill _ _ _ _ _ _ _ = (vals1,clash1)`>>
  pairarg_tac>>
  simp[]>>
  rename1`sweep _ _ _ _ = (vals2,clash2)`>>
  xlet`POSTv cv1.
    INDEX psv qsv ps qs * ARRAY_OF NUM valsv vals1 *
    &(NUM clash1 cv1 ∧ vals_ok (LENGTH vals) vals1 ∧ clash1 < 2 ** 30)`
  >- (
    xapp>>
    qexistsl_tac [`emp`,`vals1`,`blank`,`qs`,`ps`,`LENGTH vals`,`clash1`]>>
    xsimpl>>
    qexistsl_tac [`batch`,`nv`]>>
    `2 ** LENGTH batch ≤ 2 ** 30` by simp[]>>
    fs[])>>
  xlet`POSTv cv2.
    INDEX psv qsv ps qs * ARRAY_OF NUM valsv vals2 *
    &(NUM clash2 cv2 ∧ vals_ok (LENGTH vals) vals2 ∧ clash2 < 2 ** 30)`
  >- (
    xapp>>
    qexistsl_tac [`INDEX psv qsv ps qs`,`vals2`,`vals1`,`LENGTH vals`,
      `clash2`]>>
    xsimpl>>
    qexistsl_tac [`clash1`,`conj`,`nodes`]>>
    simp[])>>
  qmatch_goalsub_abbrev_tac`if bad = 0 then _ else SOME _`>>
  xlet`POSTv badv.
    INDEX psv qsv ps qs * ARRAY_OF NUM valsv vals2 * &NUM bad badv`
  >- (
    xif
    >- (
      drule batch_mask_bounds>>
      disch_then (qspec_then`EL root vals2` strip_assume_tac)>>
      drule_all vals_ok_EL>>
      strip_tac>>
      xlet_autop>>
      xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_sub_spec))
      >- xsimpl>>
      xlet_autop>>
      xapp>>
      qexistsl_tac [`INDEX psv qsv ps qs * ARRAY_OF NUM valsv vals2`,
        `&(smallnum_and (batch_mask batch) (EL root vals2))`,
        `&(batch_mask batch)`]>>
      fs[NUM_def,integerTheory.INT_SUB,Abbr`bad`]>>
      xsimpl)>>
    xvar>>
    xsimpl>>
    fs[Abbr`bad`])>>
  qpat_x_assum`Abbrev (bad = _)` kall_tac>>
  xlet_autop>>
  xif
  >- (
    xlet_autop>>
    fs[mllistTheory.drop_def]>>
    xapp>>
    fs[vals_ok_def]>>
    Cases_on`cs`>>
    fs[])>>
  xlet_autop>>
  xcon>>
  xsimpl>>
  qexists_tac`vals2`>>
  fs[OPTION_TYPE_def,PAIR_TYPE_def,vals_ok_def]>>
  xsimpl
QED

val res = cml_trans bad_var_def;

val res = cml_trans overlap_str_def;

Quote add_cakeml:
  fun check_circuit_arr r nv scp cs =
  let
    val nodes = to_nodes nv scp []
    val root = var_ilit r
    val size = max_node nodes root + 1
    val posl = Array.array (nv+1) []
    val negl = Array.array (nv+1) []
    val u = index_scp_arr nv scp posl negl
    val pos = Array.array (nv+1) (Vector.fromList [])
    val neg = Array.array (nv+1) (Vector.fromList [])
    val u = freeze_arr posl pos (nv+1)
    val u = freeze_arr negl neg (nv+1)
    val vals = Array.array size 0
    val zeros = Array.subvector vals 0 size
    val u = blank_sums_arr nv scp vals
    val blank = Array.subvector vals 0 size
  in
    case
      run_arr False root nodes nv pos neg zeros (var_clauses 1 nv) vals
    of
      Some bad => Inl (overlap_str bad)
    | None =>
      if
        (if root <= nv then all_contain r cs
        else
          case run_arr True root nodes nv pos neg blank cs vals of
            None => True
          | Some bad => False)
      then Inr (Inr r)
      else Inl ("final condition check failed: could not delete all input clauses using POG\n")
  end
End

Overload "res_TYPE" = ``SUM_TYPE UNIT_TYPE INT``

Theorem check_circuit_arr_spec:
  INT r rv ∧ NUM nv nvv ∧
  LIST_TYPE (PAIR_TYPE NUM SCPOG_CNF_SCPN_TYPE) scp scpv ∧
  VCFML_TYPE cs csv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_circuit_arr" (get_ml_prog_state()))
    [rv; nvv; scpv; csv]
    emp
    (POSTv v.
      &(∃err.
        SUM_TYPE STRING_TYPE res_TYPE
        (if check_circuit r nv scp cs then INR (INR r) else INL err) v))
Proof
  rw[]>>
  xcf "check_circuit_arr" (get_ml_prog_state ())>>
  xlet`POSTv v.
    &LIST_TYPE (PAIR_TYPE NUM SCPOG_SWEEP_SCPNV_TYPE) [] v`
  >- (xcon>>xsimpl>>simp[LIST_TYPE_def])>>
  xlet_autop>>
  xlet_autop>>
  xlet_autop>>
  xlet_autop>>
  xlet_autop>>
  xlet_autop>>
  simp[check_circuit_def]>>
  pairarg_tac>>
  rename1`index_scp _ _ _ _ = (ps,qs)`>>
  simp[]>>
  qabbrev_tac`nodes = to_nodes nv scp []`>>
  qabbrev_tac`root = var_ilit r`>>
  qabbrev_tac`sz = max_node nodes root + 1`>>
  `root < sz ∧ nodes_bnd sz nodes ∧
    EVERY (λv. v < sz) (MAP FST scp)` by (
    qspecl_then [`nodes`,`root`] strip_assume_tac max_node_thm>>
    `∀v. MEM v (MAP FST scp) ⇔ MEM v (MAP FST nodes)` by
      simp[Abbr`nodes`,MEM_to_nodes]>>
    fs[Abbr`sz`,nodes_bnd_def,EVERY_MEM,MEM_MAP,FORALL_PROD,PULL_EXISTS,
      GSYM LE_LT1]>>
    metis_tac[])>>
  `index_bnd nv sz ps qs` by (
    drule_at (Pos last) index_scp_bnd>>
    disch_then irule>>
    simp[index_bnd_def,EVERY_REPLICATE])>>
  `vals_ok sz (REPLICATE sz 0)` by simp[vals_ok_def,EVERY_REPLICATE]>>
  xlet`POSTv plv. ARRAY_OF (LIST_TYPE NUM) plv (REPLICATE (nv+1) [])`
  >- (
    xapp_spec (Q.ISPEC`LIST_TYPE NUM` ARRAY_OF_alloc_spec)>>
    simp[LIST_TYPE_def])>>
  xlet_autop>>
  xlet_autop>>
  xlet`POSTv nlv.
    ARRAY_OF (LIST_TYPE NUM) plv (REPLICATE (nv+1) []) *
    ARRAY_OF (LIST_TYPE NUM) nlv (REPLICATE (nv+1) [])`
  >- (
    xapp_spec (Q.ISPEC`LIST_TYPE NUM` ARRAY_OF_alloc_spec)>>
    qexistsl_tac [`ARRAY_OF (LIST_TYPE NUM) plv (REPLICATE (nv+1) [])`,
      `[]`,`nv+1`]>>
    xsimpl>>
    simp[LIST_TYPE_def])>>
  xlet`POSTv uv.
    ARRAY_OF (LIST_TYPE NUM) plv ps * ARRAY_OF (LIST_TYPE NUM) nlv qs`
  >- (
    xapp>>
    qexistsl_tac [`emp`,`REPLICATE (nv+1) []`,`REPLICATE (nv+1) []`,`nv`,
      `scp`]>>
    xsimpl)>>
  qabbrev_tac`LISTS = ARRAY_OF (LIST_TYPE NUM) plv ps *
    ARRAY_OF (LIST_TYPE NUM) nlv qs`>>
  qabbrev_tac`es = REPLICATE (nv+1) (Vector []:num vector)`>>
  xlet_autop>>
  xlet`POSTv ev. LISTS * &VECTOR_TYPE NUM (Vector []) ev`
  >- (
    xapp_spec (INST_TYPE [alpha |-> ``:num``]
      VectorProgTheory.vector_fromlist_v_thm)>>
    xsimpl>>
    qexistsl_tac [`[]`,`NUM`]>>
    simp[LIST_TYPE_def])>>
  xlet_autop>>
  xlet`POSTv psv. LISTS * ARRAY_OF (VECTOR_TYPE NUM) psv es`
  >- (
    xapp_spec (Q.ISPEC`VECTOR_TYPE NUM` ARRAY_OF_alloc_spec)>>
    qexistsl_tac [`LISTS`,`Vector []`,`nv+1`]>>
    simp[Abbr`es`]>>
    xsimpl)>>
  xlet_autop>>
  xlet`POSTv ev.
    LISTS * ARRAY_OF (VECTOR_TYPE NUM) psv es * &VECTOR_TYPE NUM (Vector []) ev`
  >- (
    xapp_spec (INST_TYPE [alpha |-> ``:num``]
      VectorProgTheory.vector_fromlist_v_thm)>>
    xsimpl>>
    qexistsl_tac [`[]`,`NUM`]>>
    simp[LIST_TYPE_def])>>
  xlet_autop>>
  xlet`POSTv qsv.
    LISTS * ARRAY_OF (VECTOR_TYPE NUM) psv es *
    ARRAY_OF (VECTOR_TYPE NUM) qsv es`
  >- (
    xapp_spec (Q.ISPEC`VECTOR_TYPE NUM` ARRAY_OF_alloc_spec)>>
    qexistsl_tac [`LISTS * ARRAY_OF (VECTOR_TYPE NUM) psv es`,`Vector []`,
      `nv+1`]>>
    simp[Abbr`es`]>>
    xsimpl)>>
  `LENGTH ps = nv + 1 ∧ LENGTH qs = nv + 1` by fs[index_bnd_def]>>
  simp[Abbr`LISTS`]>>
  xlet_autop>>
  xlet`POSTv uv.
    ARRAY_OF (LIST_TYPE NUM) nlv qs *
    ARRAY_OF (VECTOR_TYPE NUM) psv (MAP Vector ps) *
    ARRAY_OF (VECTOR_TYPE NUM) qsv es`
  >- (
    xapp>>
    qexistsl_tac [`ARRAY_OF (LIST_TYPE NUM) nlv qs *
      ARRAY_OF (VECTOR_TYPE NUM) qsv es`,`es`,`ps`,`nv+1`]>>
    simp[Abbr`es`,TAKE_LENGTH_TOO_LONG,DROP_LENGTH_TOO_LONG]>>
    xsimpl)>>
  xlet_autop>>
  xlet`POSTv uv. INDEX psv qsv ps qs`
  >- (
    xapp>>
    qexistsl_tac [`ARRAY_OF (VECTOR_TYPE NUM) psv (MAP Vector ps)`,`es`,`qs`,
      `nv+1`]>>
    simp[Abbr`es`,TAKE_LENGTH_TOO_LONG,DROP_LENGTH_TOO_LONG]>>
    xsimpl)>>
  xlet`POSTv valsv.
    INDEX psv qsv ps qs * ARRAY_OF NUM valsv (REPLICATE sz 0)`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_alloc_spec)>>
    qexistsl_tac [`INDEX psv qsv ps qs`,`0`,`sz`]>>
    xsimpl)>>
  xlet`POSTv zerosv.
    INDEX psv qsv ps qs * ARRAY_OF NUM valsv (REPLICATE sz 0) *
    &VECTOR_TYPE NUM (Vector (REPLICATE sz 0)) zerosv`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_subvector_spec)>>
    qexistsl_tac [`INDEX psv qsv ps qs`,`REPLICATE sz 0`,`0`,`sz`]>>
    simp[TAKE_LENGTH_TOO_LONG]>>
    xsimpl)>>
  xlet`POSTv uv.
    INDEX psv qsv ps qs *
    ARRAY_OF NUM valsv (blank_sums nv scp (REPLICATE sz 0))`
  >- (
    xapp>>
    qexistsl_tac [`INDEX psv qsv ps qs`,`REPLICATE sz 0`,`nv`,`scp`]>>
    simp[]>>
    xsimpl)>>
  xlet`POSTv blankv.
    INDEX psv qsv ps qs *
    ARRAY_OF NUM valsv (blank_sums nv scp (REPLICATE sz 0)) *
    &VECTOR_TYPE NUM (Vector (blank_sums nv scp (REPLICATE sz 0))) blankv`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_subvector_spec)>>
    qexistsl_tac [`INDEX psv qsv ps qs`,
      `blank_sums nv scp (REPLICATE sz 0)`,`0`,`sz`]>>
    simp[TAKE_LENGTH_TOO_LONG]>>
    xsimpl)>>
  `vals_ok sz (blank_sums nv scp (REPLICATE sz 0))` by
    simp[blank_sums_vals_ok]>>
  qabbrev_tac`zeros = REPLICATE sz 0n`>>
  qabbrev_tac`blank = blank_sums nv scp zeros`>>
  xlet_autop>>
  xlet`POSTv fv. INDEX psv qsv ps qs * ARRAY_OF NUM valsv blank * &BOOL F fv`
  >- (xcon>>xsimpl>>EVAL_TAC)>>
  xlet`POSTv ov. SEP_EXISTS vals1.
    INDEX psv qsv ps qs * ARRAY_OF NUM valsv vals1 *
    &(LENGTH vals1 = sz ∧
      OPTION_TYPE (PAIR_TYPE NUM VCFML_TYPE)
        (run F root nodes nv ps qs zeros (var_clauses 1 nv)) ov)`
  >- (
    xapp>>
    fs[vals_ok_def])>>
  Cases_on`run F root nodes nv ps qs zeros (var_clauses 1 nv)`>>
  gvs[OPTION_TYPE_def]
  >- (
    xmatch>>
    xlet_autop>>
    xlet`POSTv bv.
      &BOOL (if root ≤ nv then all_contain r cs
        else run T root nodes nv ps qs blank cs = NONE) bv`
    >- (
      xif
      >- (
        xapp_spec (INST_TYPE [alpha |-> ``:int``]
          (fetch "-" "all_contain_v_thm"))>>
        qexistsl_tac [`INDEX psv qsv ps qs * ARRAY_OF NUM valsv vals1`,
          `cs`,`r`]>>
        xsimpl>>
        qexists_tac`INT`>>
        simp[EqualityType_NUM_BOOL])>>
      xlet`POSTv tv.
        INDEX psv qsv ps qs * ARRAY_OF NUM valsv vals1 * &BOOL T tv`
      >- (xcon>>xsimpl>>EVAL_TAC)>>
      xlet`POSTv ov.
        &OPTION_TYPE (PAIR_TYPE NUM VCFML_TYPE)
          (run T root nodes nv ps qs blank cs) ov`
      >- (
        xapp>>
        xsimpl>>
        qexistsl_tac [`emp`,`vals1`,`root`,`qs`,`ps`,`nv`,`nodes`,`cs`,`T`,
          `blank`]>>
        simp[]>>
        xsimpl)>>
      Cases_on`run T root nodes nv ps qs blank cs`>>
      gvs[OPTION_TYPE_def]>>
      xmatch>>
      xcon>>
      xsimpl>>
      EVAL_TAC)>>
    xif
    >- (
      xlet_autop>>
      xcon>>
      xsimpl>>
      simp[SUM_TYPE_def])>>
    xcon>>
    xsimpl>>
    simp[SUM_TYPE_def,STRING_TYPE_def])>>
  xmatch>>
  xlet_autop>>
  xcon>>
  xsimpl>>
  qexists_tac`overlap_str x`>>
  simp[SUM_TYPE_def]
QED

Quote add_cakeml:
  fun check_inputs_scp_arr r pc scp fml =
  check_circuit_arr r (get_nv pc) scp
    (input_clauses_arr 1 (get_nc pc) fml)
End

Theorem check_inputs_scp_arr_spec:
  INT r rv ∧
  SCPOG_PROB_CONF_TYPE pc pcv ∧
  LIST_TYPE (PAIR_TYPE NUM SCPOG_CNF_SCPN_TYPE) scp scpv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_inputs_scp_arr" (get_ml_prog_state()))
    [rv; pcv; scpv; fmlv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls)
    (POSTv v.
      ARRAY_OF vcclause_TYPE fmlv fmlls *
      &(∃err.
        SUM_TYPE STRING_TYPE res_TYPE
        (case check_inputs_scp_list r pc scp fmlls of
          NONE => INL err
        | SOME res => INR res) v))
Proof
  rw[]>>
  xcf "check_inputs_scp_arr" (get_ml_prog_state ())>>
  xlet_autop>>
  xlet`POSTv v. ARRAY_OF vcclause_TYPE fmlv fmlls *
    &VCFML_TYPE (input_clauses 1 (get_nc pc) fmlls) v`
  >- (
    xapp>>
    xsimpl)>>
  xlet_autop>>
  xapp>>
  qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls`,`scp`,`r`,`get_nv pc`,
    `input_clauses 1 (get_nc pc) fmlls`]>>
  simp[check_inputs_scp_list_def,get_nv_def,get_nc_def]>>
  xsimpl>>
  rw[]>>
  metis_tac[]
QED

Definition get_root_def:
  get_root sc = sc.root
End

val r = cml_trans get_root_def;

Definition get_scp_def:
  get_scp sc = sc.scp
End

val r = cml_trans get_scp_def;

Definition is_data_ext_lit_run_Ev_def:
  is_data_ext_lit_run_Ev pc sc r =
    is_data_ext_lit_run pc sc.Ev r
End

val r = cml_trans is_data_ext_lit_run_Ev_def;

Quote add_cakeml:
  fun check_final_arr pc sc fml =
  case get_root sc of
    None => Inl ("root not declared")
  | Some r =>
    if r = 0
    then
      if contains_emp_arr fml
      then Inr (Inl ())
      else Inl ("did not find empty clause for UNSAT proof")
    else
      if contains_unit_arr fml r
      then
        if is_data_ext_lit_run_ev pc sc r
        then
          check_inputs_scp_arr r pc (get_scp sc) fml
        else Inl ("final condition check failed: invalid root declared\n")
      else Inl ("final condition check failed: root unit clause not found\n")
End

Theorem check_final_arr_spec:
  SCPOG_PROB_CONF_TYPE pc pcv ∧
  SCPOG_SCPOG_CONF_TYPE sc scv
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"check_final_arr"(get_ml_prog_state()))
  [pcv; scv; fmlv]
  (ARRAY_OF vcclause_TYPE fmlv fmlls)
  (POSTv v.
    ARRAY_OF vcclause_TYPE fmlv fmlls *
    &(∃err.
      SUM_TYPE STRING_TYPE res_TYPE
      (case check_final_list pc sc fmlls of
        NONE => INL err
      | SOME res => INR res) v))
Proof
  rw[]>>
  xcf "check_final_arr" (get_ml_prog_state ())>>
  xlet_autop>>
  gvs[get_root_def,check_final_list_def,OPTION_TYPE_SPLIT]>>
  xmatch
  >- (
    xcon>>xsimpl>>
    simp[SUM_TYPE_def,STRING_TYPE_def])>>
  qmatch_asmsub_rename_tac`sc.root = SOME r`>>
  xlet_autop>>
  xif
  >- (
    xlet`POSTv ev. ARRAY_OF vcclause_TYPE fmlv fmlls *
      &BOOL (contains_emp_list fmlls) ev`
    >- (
      xapp>>
      qexistsl_tac [`emp`,`fmlls`]>>
      xsimpl)>>
    xif
    >- (
      rpt xlet_autop>>
      xcon>>xsimpl>>
        simp[SUM_TYPE_def])>>
    xcon>>xsimpl>>
    simp[SUM_TYPE_def,STRING_TYPE_def])>>
  xlet`POSTv uv. ARRAY_OF vcclause_TYPE fmlv fmlls *
    &BOOL (contains_unit_list fmlls r) uv`
  >- (
    xapp>>
    qexistsl_tac [`emp`,`r`,`fmlls`]>>
    xsimpl)>>
  reverse xif
  >- (
    xcon>>xsimpl>>
    simp[SUM_TYPE_def,STRING_TYPE_def])>>
  xlet_autop>>
  gvs[is_data_ext_lit_run_Ev_def]>>
  reverse xif
  >- (
    xcon>>xsimpl>>
    simp[SUM_TYPE_def,STRING_TYPE_def])>>
  xlet_autop>>
  gvs[get_scp_def]>>
  xapp>>
  simp[]
QED

(*** The file-level entry point ***)

Quote add_cakeml:
  fun check_unsat' pc vcfml sc fname n nc =
  let
    val fd = TextIO.openInSetBufferSize fname proof_buffer_size
    val fml = build_cfml_arr nc 1 vcfml
    val tgs = Array.array nc Plain
    val carr = Array.array n 0
    val chk = Inr (check_unsat'' fd 1 pc fml tgs sc carr 1)
      handle Fail s => Inl s
    val close = TextIO.closeIn fd;
  in
    case chk of
      Inl s => Inl s
    | Inr res =>
      (case res of (fml', sc') => check_final_arr pc sc' fml')
  end
  handle TextIO.BadFileName => Inl (notfound_string fname)
End

Theorem check_unsat'_spec:
  NUM n nv ∧
  NUM nc ncv ∧
  LIST_TYPE vcclause_TYPE vcfml vcfmlv ∧
  SCPOG_PROB_CONF_TYPE pc pcv ∧
  SCPOG_SCPOG_CONF_TYPE sc scv ∧
  FILENAME f fv ∧
  hasFreeFD fs ∧
  EVERY (λv. bnd_clause v n) vcfml
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"check_unsat'"(get_ml_prog_state()))
  [pcv; vcfmlv; scv; fv; nv; ncv]
  (STDIO fs)
  (POSTv v.
    STDIO fs *
    SEP_EXISTS err.
      &(SUM_TYPE STRING_TYPE res_TYPE
        (if inFS_fname fs f then
          (case parse_scpsteps (all_lines_file fs f) of
            NONE => INL err
          | SOME stps =>
            (case check_scp_final_list stps pc
                (build_cfml_list 1 vcfml nc) (REPLICATE nc Plain)
                sc (REPLICATE n 0) 1 of
              NONE => INL err
            | SOME res => INR res))
        else INL err) v))
Proof
  rw[]>>
  xcf"check_unsat'"(get_ml_prog_state ())>>
  assume_tac proof_buffer_size_v_thm>>
  reverse (Cases_on `STD_streams fs`)
  >- (fs [TextIOProofTheory.STDIO_def]>>xpull)>>
  reverse (Cases_on`consistentFS fs`)
  >- (fs [STDIO_def,IOFS_def,wfFS_def,consistentFS_def]>>xpull>>metis_tac[])>>
  reverse (Cases_on `inFS_fname fs f`)>>simp[]
  >- (
    xhandle`POSTe ev.
      &BadFileName_exn ev *
      &(~inFS_fname fs f) *
      STDIO fs`
    >- (xlet_auto_spec (SOME openInSetBufferSize_STDIO_spec)>>xsimpl)>>
    fs[BadFileName_exn_def]>>
    xcases>>rw[]>>
    xlet_auto>>xsimpl>>
    xcon>>xsimpl>>
    simp[SUM_TYPE_def]>>
    first_assum (irule_at Any))>>
  qmatch_goalsub_abbrev_tac`$POSTv Qval`>>
  xhandle`$POSTv Qval`>>xsimpl>>
  qunabbrev_tac`Qval`>>
  xlet_auto_spec
    (SOME (openInSetBufferSize_spec_lines |> Q.GEN `c0` |> Q.SPEC `#"\n"`))>>
  xsimpl>>
  qmatch_goalsub_abbrev_tac`STDIO fss`>>
  xlet_autop>>
  xlet`POSTv fv0. ARRAY_OF vcclause_TYPE resv (build_cfml_list 1 vcfml nc) *
    INSTREAM_LINES #"\n" (nextFD fs) is (all_lines_file fs f) fss *
    STDIO fss * &tag_TYPE Plain fv0`
  >- (xcon>>xsimpl>>simp[SCPOG_LIST_TAG_TYPE_def])>>
  xlet`POSTv tgv. ARRAY_OF vcclause_TYPE resv (build_cfml_list 1 vcfml nc) *
    INSTREAM_LINES #"\n" (nextFD fs) is (all_lines_file fs f) fss *
    STDIO fss * ARRAY_OF tag_TYPE tgv (REPLICATE nc Plain)`
  >- (
    xapp_spec (Q.ISPEC`tag_TYPE` ARRAY_OF_alloc_spec)>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE resv (build_cfml_list 1 vcfml nc) *
      INSTREAM_LINES #"\n" (nextFD fs) is (all_lines_file fs f) fss *
      STDIO fss`,`Plain`,`nc`]>>
    xsimpl)>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_alloc_spec))
  >- xsimpl>>
  qabbrev_tac`fmlls = build_cfml_list 1 vcfml nc`>>
  qabbrev_tac`Clist = REPLICATE n (0:num)`>>
  qabbrev_tac`lines = all_lines_file fs f`>>
  qabbrev_tac`tgls = REPLICATE nc Plain`>>
  `store_ok fmlls tgls Clist 1` by (
    simp[Abbr`fmlls`,Abbr`Clist`,Abbr`tgls`,store_ok_def]>>
    irule dm_ok_REPLICATE>>
    irule bnd_fml_build_cfml_list>>
    simp[])>>
  Cases_on`parse_and_run_file_list lines pc fmlls tgls sc Clist 1`
  >- (
    xlet`POSTv chkv. SEP_EXISTS k rest.
      STDIO (forwardFD fss (nextFD fs) k) *
      INSTREAM_LINES #"\n" (nextFD fs) is rest (forwardFD fss (nextFD fs) k) *
      &(∃s. SUM_TYPE STRING_TYPE (PAIR_TYPE $= SCPOG_SCPOG_CONF_TYPE)
        (INL s) chkv)`
    >- (
      xhandle`POSTe e. SEP_EXISTS k rest.
        STDIO (forwardFD fss (nextFD fs) k) *
        INSTREAM_LINES #"\n" (nextFD fs) is rest (forwardFD fss (nextFD fs) k) *
        &Fail_exn e`
      >- (
        xlet`POSTe e. SEP_EXISTS k rest.
          STDIO (forwardFD fss (nextFD fs) k) *
          INSTREAM_LINES #"\n" (nextFD fs) is rest (forwardFD fss (nextFD fs) k) *
          &Fail_exn e`
        >- (
          xapp_spec check_unsat''_spec>>
          qexistsl_tac [`emp`,`tgls`,`sc`,`pc`,`lines`,`fss`,`fmlls`,
            `nextFD fs`,`1`,`Clist`]>>
          simp[NUM_def,INT_def]>>
          xsimpl)>>
        xsimpl)>>
      fs[Fail_exn_def]>>
      xcases>>
      xcon>>xsimpl>>
      simp[SUM_TYPE_def]>>
      first_assum (irule_at Any)>>
      qexistsl_tac [`rest`,`k`]>>
      xsimpl)>>
    xlet `POSTv v. STDIO fs`
    >- (
      xapp_spec closeIn_spec_lines>>
      qexistsl_tac [`emp`,`rest`,
        `forwardFD fss (nextFD fs) k`,
        `nextFD fs`,`#"\n"`]>>
      conj_tac >- (
        fs [forwardFD_def,Abbr`fss`]>>
        imp_res_tac fsFFIPropsTheory.nextFD_ltX>>fs []>>
        imp_res_tac fsFFIPropsTheory.STD_streams_nextFD>>fs [])>>
      `validFileFD (nextFD fs) (forwardFD fss (nextFD fs) k).infds` by (
        simp[validFileFD_forwardFD]>>simp[Abbr`fss`]>>
        imp_res_tac fsFFIPropsTheory.nextFD_ltX>>fs []>>
        match_mp_tac validFileFD_nextFD>>fs [])>>
      xsimpl>>rw []>>
      imp_res_tac (DECIDE ``n<m:num ==> n <= m``)>>
      imp_res_tac fsFFIPropsTheory.nextFD_leX>>fs []>>
      drule fsFFIPropsTheory.openFileFS_ADELKEY_nextFD>>
      fs [Abbr`fss`]>>xsimpl)>>
    gvs[SUM_TYPE_def]>>
    xmatch>>
    xcon>>xsimpl>>
    qpat_x_assum`parse_and_run_file_list _ _ _ _ _ _ _ = NONE` mp_tac>>
    simp[parse_and_run_file_list_eq,check_scp_final_list_def]>>
    Cases_on`parse_scpsteps lines`>>
    rw[SUM_TYPE_def]>>
    first_assum (irule_at Any))>>
  qmatch_asmsub_rename_tac`_ = SOME res`>>
  PairCases_on`res`>>
  qmatch_asmsub_rename_tac`_ = SOME (fmlls',sc')`>>
  xlet`POSTv chkv. SEP_EXISTS k fmlv'.
    STDIO (forwardFD fss (nextFD fs) k) *
    INSTREAM_LINES #"\n" (nextFD fs) is [] (forwardFD fss (nextFD fs) k) *
    ARRAY_OF vcclause_TYPE fmlv' fmlls' *
    &SUM_TYPE STRING_TYPE (PAIR_TYPE $= SCPOG_SCPOG_CONF_TYPE)
      (INR (fmlv',sc')) chkv`
  >- (
    xhandle`POSTv chkv. SEP_EXISTS k fmlv'.
      STDIO (forwardFD fss (nextFD fs) k) *
      INSTREAM_LINES #"\n" (nextFD fs) is [] (forwardFD fss (nextFD fs) k) *
      ARRAY_OF vcclause_TYPE fmlv' fmlls' *
      &SUM_TYPE STRING_TYPE (PAIR_TYPE $= SCPOG_SCPOG_CONF_TYPE)
        (INR (fmlv',sc')) chkv`
    >- (
      xlet`POSTv v. SEP_EXISTS k fmlv'.
        STDIO (forwardFD fss (nextFD fs) k) *
        INSTREAM_LINES #"\n" (nextFD fs) is [] (forwardFD fss (nextFD fs) k) *
        ARRAY_OF vcclause_TYPE fmlv' fmlls' *
        &PAIR_TYPE $= SCPOG_SCPOG_CONF_TYPE (fmlv',sc') v`
      >- (
        xapp_spec check_unsat''_spec>>
        qexistsl_tac [`emp`,`tgls`,`sc`,`pc`,`lines`,`fss`,`fmlls`,
          `nextFD fs`,`1`,`Clist`]>>
        simp[NUM_def,INT_def]>>
        xsimpl>>
        simp[PAIR_TYPE_def]>>
        rpt strip_tac>>
        qmatch_goalsub_rename_tac`STDIO (forwardFD fss (nextFD fs) j) * _ * _ ==>> _`>>
        qexists_tac`j`>>
        xsimpl)>>
      xcon>>xsimpl>>
      qexistsl_tac [`k`,`fmlv'`]>>
      simp[SUM_TYPE_def]>>
      xsimpl)>>
    xsimpl)>>
  xlet `POSTv v. STDIO fs * ARRAY_OF vcclause_TYPE fmlv' fmlls'`
  >- (
    xapp_spec closeIn_spec_lines>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv' fmlls'`,`[]`,
      `forwardFD fss (nextFD fs) k`,
      `nextFD fs`,`#"\n"`]>>
    conj_tac >- (
      fs [forwardFD_def,Abbr`fss`]>>
      imp_res_tac fsFFIPropsTheory.nextFD_ltX>>fs []>>
      imp_res_tac fsFFIPropsTheory.STD_streams_nextFD>>fs [])>>
    `validFileFD (nextFD fs) (forwardFD fss (nextFD fs) k).infds` by (
      simp[validFileFD_forwardFD]>>simp[Abbr`fss`]>>
      imp_res_tac fsFFIPropsTheory.nextFD_ltX>>fs []>>
      match_mp_tac validFileFD_nextFD>>fs [])>>
    xsimpl>>rw []>>
    imp_res_tac (DECIDE ``n<m:num ==> n <= m``)>>
    imp_res_tac fsFFIPropsTheory.nextFD_leX>>fs []>>
    drule fsFFIPropsTheory.openFileFS_ADELKEY_nextFD>>
    fs [Abbr`fss`]>>xsimpl)>>
  gvs[SUM_TYPE_def,PAIR_TYPE_def]>>
  xmatch>>
  xmatch>>
  `∃stps. parse_scpsteps lines = SOME stps ∧
    check_scp_final_list stps pc fmlls tgls sc Clist 1 =
    check_final_list pc sc' fmlls'` by (
    qpat_x_assum`parse_and_run_file_list _ _ _ _ _ _ _ = _` mp_tac>>
    simp[parse_and_run_file_list_eq,AllCaseEqs(),PULL_EXISTS]>>
    rpt strip_tac>>
    PairCases_on`z`>>
    gvs[check_scp_final_list_def])>>
  xapp>>
  qexistsl_tac [`STDIO fs`,`sc'`,`pc`,`fmlls'`]>>
  xsimpl
QED
