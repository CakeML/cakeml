(*
  This refines scpog_list to use arrays
*)
Theory scpog_arrayProg
Ancestors
  misc mllist UnsafeProof array_ofProof ccnf_arith ccnf_arrayProg ccnf_parseProg
  cnf ccnf ccnf_list ccnf_dm syntax_helper input_lex input_lexProg
  scpog_cnf scpog scpog_list scpog_parsing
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
val res = cml_trans check_pro_def;
val res = cml_trans mk_sko_def;
val res = cml_trans mk_pro_def;
val res = cml_trans declare_pro_def;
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

Definition get_nc_def:
  get_nc pc = pc.nc
End

val res = cml_trans get_nc_def;

(*** The clause store: the shared clause array and the tag array ***)

Quote add_cakeml:
  fun all_tagged_arr tgs is =
    case is of
      [] => True
    | (i::is) => Array.lookup tgs False i andalso all_tagged_arr tgs is
End

Theorem all_tagged_arr_spec:
  ∀is isv.
  LIST_TYPE NUM is isv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "all_tagged_arr" (get_ml_prog_state()))
    [tgv; isv]
    (ARRAY_OF BOOL tgv tgls)
    (POSTv v.
      ARRAY_OF BOOL tgv tgls *
      &BOOL (EVERY (λi. any_el i tgls F) is) v)
Proof
  Induct>>rw[]>>
  xcf "all_tagged_arr" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (xcon>>xsimpl)>>
  qmatch_goalsub_rename_tac`any_el i tgls F ∧ _`>>
  xlet`POSTv fv. ARRAY_OF BOOL tgv tgls * &BOOL F fv`
  >- (xcon>>xsimpl>>EVAL_TAC)>>
  xlet`POSTv bv. ARRAY_OF BOOL tgv tgls * &BOOL (any_el i tgls F) bv`
  >- (
    xapp_spec (Q.ISPEC`BOOL` ARRAY_OF_lookup_spec)>>
    qexistsl_tac [`emp`,`tgls`,`i`,`F`]>>
    xsimpl)>>
  xlog>>xsimpl>>
  rw[]>>gvs[]>>
  xapp>>xsimpl
QED

Quote add_cakeml:
  fun is_rup_tag_arr lno is_struct fml tgs carr b c is =
    if (if is_struct then all_tagged_arr tgs is else True)
    then is_rup_arr lno fml carr b (Vector.fromList c) is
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
  dm_ok fmlls Clist b
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "is_rup_tag_arr" (get_ml_prog_state()))
    [lnov; is_structv; fmlv; tgv; Carrv; bv; cv; isv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
      ARRAY_OF NUM Carrv Clist)
    (POSTve
      (λres.
        ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
        SEP_EXISTS b' Carrv' Clist'.
        ARRAY_OF NUM Carrv' Clist' *
        &(PAIR_TYPE ($=) NUM (Carrv', b') res ∧
          is_rup_tag_list is_struct fmlls tgls Clist b c is =
            (T,(Clist',b'))))
      (λe.
        &(Fail_exn e ∧
          FST (is_rup_tag_list is_struct fmlls tgls Clist b c is) = F)))
Proof
  rw[]>>
  xcf "is_rup_tag_arr" (get_ml_prog_state ())>>
  xlet`POSTv tv.
    ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
    ARRAY_OF NUM Carrv Clist *
    &BOOL (is_struct ⇒ EVERY (λi. any_el i tgls F) is) tv`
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
  xif
  >- (
    xlet_autop>>
    xapp>>
    qexistsl_tac [`ARRAY_OF BOOL tgv tgls`,`Vector c`,`is`,`fmlls`,`b`,
      `Clist`]>>
    xsimpl>>
    first_assum (irule_at Any)>>
    rw[]>>
    first_assum (irule_at Any)>>
    xsimpl)>>
  rpt xlet_autop>>
  xraise>>xsimpl>>
  simp[Fail_exn_def]>>
  first_assum (irule_at Any)
QED

Quote add_cakeml:
  fun insert_one_arr lno tag fml tgs i c =
    if is_vcc_none_arr (Array.lookup fml vcc_none i)
    then
      (insert_clause_arr fml i (Vector.fromList c),
       Array.updateResize tgs False i tag)
    else
      raise Fail (format_failure lno
        ("cannot overwrite existing clause at id: " ^ Int.toString i))
End

Theorem insert_one_arr_spec:
  NUM lno lnov ∧
  BOOL tag tagv ∧
  NUM i iv ∧
  LIST_TYPE INT c cv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "insert_one_arr" (get_ml_prog_state()))
    [lnov; tagv; fmlv; tgv; iv; cv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls)
    (POSTve
      (λv.
        SEP_EXISTS v1 v2 fmlls' tgls'.
          &(v = Conv NONE [v1; v2]) *
          ARRAY_OF vcclause_TYPE v1 fmlls' *
          ARRAY_OF BOOL v2 tgls' *
          &(insert_one_list tag fmlls tgls i c = SOME (fmlls',tgls')))
      (λe.
        &(Fail_exn e ∧ insert_one_list tag fmlls tgls i c = NONE)))
Proof
  rw[]>>
  xcf "insert_one_arr" (get_ml_prog_state ())>>
  simp[insert_one_list_def]>>
  xlet`POSTv cv'.
    ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
    &vcclause_TYPE (any_el i fmlls vcc_none) cv'`
  >- (
    xapp_spec (Q.ISPEC`vcclause_TYPE` ARRAY_OF_lookup_spec)>>
    qexistsl_tac [`ARRAY_OF BOOL tgv tgls`,`fmlls`,`i`,`vcc_none`]>>
    xsimpl>>
    simp[vcc_none_v_thm])>>
  xlet_autop>>
  xif
  >- (
    xlet`POSTv fv. ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
      &BOOL F fv`
    >- (xcon>>xsimpl>>EVAL_TAC)>>
    xlet`POSTv tgv'. ARRAY_OF vcclause_TYPE fmlv fmlls *
      ARRAY_OF BOOL tgv' (update_resize tgls F tag i)`
    >- (
      xapp_spec (Q.ISPEC`BOOL` ARRAY_OF_updateResize_spec)>>
      qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls`,`tgls`,`tag`,`i`,`F`]>>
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
  BOOL tag tagv ∧
  NUM i iv ∧
  LIST_TYPE (LIST_TYPE INT) cs csv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "insert_list_arr" (get_ml_prog_state()))
    [lnov; tagv; fmlv; tgv; iv; csv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls)
    (POSTve
      (λv.
        SEP_EXISTS v1 v2 fmlls' tgls'.
          &(v = Conv NONE [v1; v2]) *
          ARRAY_OF vcclause_TYPE v1 fmlls' *
          ARRAY_OF BOOL v2 tgls' *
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
      ARRAY_OF vcclause_TYPE v1 fmlls' * ARRAY_OF BOOL v2 tgls' *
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
      else if is_vcc_none_arr (Array.lookup fml vcc_none i) then
        raise Fail (format_failure lno
          ("missing id for arbitrary deletion: " ^ Int.toString i))
      else if Array.lookup tgs False i then
        raise Fail (format_failure lno
          ("invalid arbitrary deletion of structural clause at id: " ^
            Int.toString i))
      else
        (delete_arr vcc_none fml i; arb_delete_arr lno nc tgs is fml)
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
    (ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls)
    (POSTve
      (λv.
        &UNIT_TYPE () v *
        SEP_EXISTS fmlls'.
          ARRAY_OF vcclause_TYPE fmlv fmlls' *
          ARRAY_OF BOOL tgv tgls *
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
  xlet`POSTv cv'.
    ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
    &vcclause_TYPE (any_el i fmlls vcc_none) cv'`
  >- (
    xapp_spec (Q.ISPEC`vcclause_TYPE` ARRAY_OF_lookup_spec)>>
    qexistsl_tac [`ARRAY_OF BOOL tgv tgls`,`fmlls`,`i`,`vcc_none`]>>
    xsimpl>>
    simp[vcc_none_v_thm])>>
  xlet_autop>>
  xif
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    first_assum (irule_at Any))>>
  xlet`POSTv fv. ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
    &BOOL F fv`
  >- (xcon>>xsimpl>>EVAL_TAC)>>
  xlet`POSTv bv'. ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
    &BOOL (any_el i tgls F) bv'`
  >- (
    xapp_spec (Q.ISPEC`BOOL` ARRAY_OF_lookup_spec)>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls`,`tgls`,`i`,`F`]>>
    xsimpl)>>
  xif
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    first_assum (irule_at Any))>>
  xlet`POSTv uv. &UNIT_TYPE () uv *
    ARRAY_OF vcclause_TYPE fmlv (delete_list vcc_none fmlls i) *
    ARRAY_OF BOOL tgv tgls`
  >- (
    xapp_spec (INST_TYPE [alpha |-> ``:int vector``] delete_arr_spec)>>
    qexistsl_tac [`ARRAY_OF BOOL tgv tgls`,`i`,`fmlls`,`vcc_none`,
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
    (case is_rup_tag_arr lno is_struct fml tgs carr b c i0 of (carr', b') =>
      if every_not_is_fresh pc sc c
      then
        (case insert_one_arr lno is_struct fml tgs n c of (fml', tgs') =>
          (fml', tgs', sc, carr', b'))
      else raise Fail (format_failure lno "clause has fresh variable"))
  | Arbdel ls =>
    (arb_delete_arr lno (get_nc pc) tgs ls fml; (fml, tgs, sc, carr, b))
  | Declpro n v ls =>
    (case declare_pro pc sc v ls of
      Some (cs, sc') =>
        (case insert_list_arr lno True fml tgs n cs of (fml', tgs') =>
          (case resize_dm_cls_arr carr b cs of (carr', b') =>
            (fml', tgs', sc', carr', b')))
    | None =>
      raise Fail (format_failure lno
        "Product node freshness/variable checks failed"))
  | Declsum n v l1 l2 i0 =>
    (case is_rup_tag_arr lno True fml tgs carr b (mk_cl l1 l2) i0 of
      (carr', b') =>
      (case declare_sum pc sc v l1 l2 of
        Some (cs, sc') =>
          (case insert_list_arr lno True fml tgs n cs of (fml', tgs') =>
            (case resize_dm_cls_arr carr' b' cs of (carr'', b'') =>
              (fml', tgs', sc', carr'', b'')))
      | None =>
        raise Fail (format_failure lno
          "Sum node freshness/variable checks failed")))
  | Declsko n v ls =>
    (case declare_sko pc sc v ls of
      Some (ct, sc') =>
        (case insert_one_arr lno True fml tgs n ct of (fml', tgs') =>
          (case resize_dm carr b (Vector.fromList ct) of (carr', b') =>
            (fml', tgs', sc', carr', b')))
    | None =>
      raise Fail (format_failure lno
        "Skolem node freshness/variable checks failed"))
End

val SCPOG_SCPSTEP_TYPE_def = fetch "-" "SCPOG_SCPSTEP_TYPE_def";

Theorem check_scpstep_arr_spec:
  NUM lno lnov ∧
  SCPOG_SCPSTEP_TYPE step stepv ∧
  SCPOG_PROB_CONF_TYPE pc pcv ∧
  SCPOG_SCPOG_CONF_TYPE sc scv ∧
  NUM b bv ∧
  dm_ok fmlls Clist b
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_scpstep_arr" (get_ml_prog_state()))
    [lnov; stepv; pcv; fmlv; tgv; scv; Carrv; bv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
      ARRAY_OF NUM Carrv Clist)
    (POSTve
      (λv.
        SEP_EXISTS v1 v2 v3 v4 v5 fmlls' tgls' sc' Clist' b'.
          &(v = Conv NONE [v1; v2; v3; v4; v5]) *
          ARRAY_OF vcclause_TYPE v1 fmlls' *
          ARRAY_OF BOOL v2 tgls' *
          ARRAY_OF NUM v4 Clist' *
          &(check_scpstep_list step pc fmlls tgls sc Clist b =
              SOME (fmlls',tgls',sc',Clist',b') ∧
            dm_ok fmlls' Clist' b' ∧
            SCPOG_SCPOG_CONF_TYPE sc' v3 ∧ NUM b' v5))
      (λe.
        &(Fail_exn e ∧
          check_scpstep_list step pc fmlls tgls sc Clist b = NONE)))
Proof
  strip_tac>>
  `∀fmlls' tgls' sc' Clist' b'.
    check_scpstep_list step pc fmlls tgls sc Clist b =
      SOME (fmlls',tgls',sc',Clist',b') ⇒ dm_ok fmlls' Clist' b'` by (
    rw[]>>
    drule_all check_scpstep_list_dm_ok>>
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
      ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
      SEP_EXISTS b' Carrv' Clist'.
      ARRAY_OF NUM Carrv' Clist' *
      &(PAIR_TYPE ($=) NUM (Carrv', b') res ∧
        is_rup_tag_list s fmlls tgls Clist b c hs = (T,(Clist',b'))))
    (λe.
      &(Fail_exn e ∧ FST (is_rup_tag_list s fmlls tgls Clist b c hs) = F))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac [`emp`,`tgls`,`s`,`hs`,`fmlls`,`c`,`b`,`Clist`,`lno`]>>
    xsimpl>>
    rw[]>>
    first_assum (irule_at Any)>>
    xsimpl)
  >- (
    xsimpl>>rw[]>>
    Cases_on`is_rup_tag_list s fmlls tgls Clist b c hs`>>
    gvs[])>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  gvs[every_not_is_fresh_def]>>
  xif
  >- (
    xlet`POSTve
      (λv. SEP_EXISTS v1 v2 fmlls' tgls'.
        &(v = Conv NONE [v1; v2]) *
        ARRAY_OF vcclause_TYPE v1 fmlls' * ARRAY_OF BOOL v2 tgls' *
        ARRAY_OF NUM Carrv' Clist' *
        &(insert_one_list s fmlls tgls n c = SOME (fmlls',tgls')))
      (λe. &(Fail_exn e ∧ insert_one_list s fmlls tgls n c = NONE))`
    >- (
      xapp>>xsimpl>>
      qexistsl_tac [`ARRAY_OF NUM Carrv' Clist'`,`tgls`,`s`,`n`,`fmlls`,`c`,
        `lno`]>>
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
      ARRAY_OF vcclause_TYPE fmlv fmlls' * ARRAY_OF BOOL tgv tgls *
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
  simp[check_scpstep_list_def]>>
  xlet_autop>>
  qmatch_asmsub_rename_tac`declare_pro pc sc x ls`>>
  Cases_on`declare_pro pc sc x ls`
  >- (
    gvs[OPTION_TYPE_def]>>
    xmatch>>
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    first_assum (irule_at Any))>>
  qmatch_asmsub_rename_tac`declare_pro pc sc x ls = SOME csc`>>
  Cases_on`csc`>>
  qmatch_asmsub_rename_tac`declare_pro pc sc x ls = SOME (cs,sc')`>>
  gvs[OPTION_TYPE_def,PAIR_TYPE_def]>>
  xmatch>>
  xlet`POSTv tv. ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
    ARRAY_OF NUM Carrv Clist * &BOOL T tv`
  >- (xcon>>xsimpl>>EVAL_TAC)>>
  xlet`POSTve
    (λv. SEP_EXISTS v1 v2 fmlls' tgls'.
      &(v = Conv NONE [v1; v2]) *
      ARRAY_OF vcclause_TYPE v1 fmlls' * ARRAY_OF BOOL v2 tgls' *
      ARRAY_OF NUM Carrv Clist *
      &(insert_list_list T fmlls tgls n cs = SOME (fmlls',tgls')))
    (λe. &(Fail_exn e ∧ insert_list_list T fmlls tgls n cs = NONE))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac [`ARRAY_OF NUM Carrv Clist`,`tgls`,`T`,`n`,`fmlls`,`cs`,
      `lno`]>>
    xsimpl)
  >- (xsimpl>>simp[])>>
  gvs[]>>
  xmatch>>
  `stamps_ok Clist b` by gvs[dm_ok_def]>>
  qmatch_goalsub_rename_tac`ARRAY_OF vcclause_TYPE fmlv1 fmlls1 *
    ARRAY_OF BOOL tgv1 tgls1`>>
  xlet`POSTv rv. SEP_EXISTS Carrv' b' Clist'.
    ARRAY_OF vcclause_TYPE fmlv1 fmlls1 * ARRAY_OF BOOL tgv1 tgls1 *
    ARRAY_OF NUM Carrv' Clist' *
    &(PAIR_TYPE ($=) NUM (Carrv', b') rv ∧
      resize_dm_cls Clist b cs = (Clist',b'))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv1 fmlls1 * ARRAY_OF BOOL tgv1 tgls1`,
      `cs`,`b`,`Clist`]>>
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

Resume check_scpstep_arr_spec[DeclSum]:
  qmatch_goalsub_rename_tac`check_scpstep_list (DeclSum n x l1 l2 hs) _ _ _ _ _ _`>>
  simp[check_scpstep_list_def]>>
  xlet_autop>>
  gvs[mk_cl_def]>>
  xlet`POSTv tv. ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
    ARRAY_OF NUM Carrv Clist * &BOOL T tv`
  >- (xcon>>xsimpl>>EVAL_TAC)>>
  xlet`POSTve
    (λres.
      ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
      SEP_EXISTS b' Carrv' Clist'.
      ARRAY_OF NUM Carrv' Clist' *
      &(PAIR_TYPE ($=) NUM (Carrv', b') res ∧
        is_rup_tag_list T fmlls tgls Clist b [-l1;-l2] hs = (T,(Clist',b'))))
    (λe.
      &(Fail_exn e ∧
        FST (is_rup_tag_list T fmlls tgls Clist b [-l1;-l2] hs) = F))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac [`emp`,`tgls`,`T`,`hs`,`fmlls`,`[-l1;-l2]`,`b`,`Clist`,
      `lno`]>>
    xsimpl>>
    rw[]>>
    first_assum (irule_at Any)>>
    xsimpl)
  >- (
    xsimpl>>rw[]>>
    Cases_on`is_rup_tag_list T fmlls tgls Clist b [-l1;-l2] hs`>>
    gvs[])>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  `stamps_ok Clist' b'` by (
    qpat_x_assum`is_rup_tag_list _ _ _ _ _ _ _ = _` mp_tac>>
    rw[is_rup_tag_list_def]>>
    drule_all dm_ok_is_rup_list>>
    simp[dm_ok_def])>>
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
  xlet`POSTv tv. ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
    ARRAY_OF NUM Carrv' Clist' * &BOOL T tv`
  >- (xcon>>xsimpl>>EVAL_TAC)>>
  xlet`POSTve
    (λv. SEP_EXISTS v1 v2 fmlls' tgls'.
      &(v = Conv NONE [v1; v2]) *
      ARRAY_OF vcclause_TYPE v1 fmlls' * ARRAY_OF BOOL v2 tgls' *
      ARRAY_OF NUM Carrv' Clist' *
      &(insert_list_list T fmlls tgls n cs = SOME (fmlls',tgls')))
    (λe. &(Fail_exn e ∧ insert_list_list T fmlls tgls n cs = NONE))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac [`ARRAY_OF NUM Carrv' Clist'`,`tgls`,`T`,`n`,`fmlls`,`cs`,
      `lno`]>>
    xsimpl)
  >- (xsimpl>>simp[])>>
  gvs[]>>
  xmatch>>
  qmatch_goalsub_rename_tac`ARRAY_OF vcclause_TYPE fmlv1 fmlls1 *
    ARRAY_OF BOOL tgv1 tgls1`>>
  xlet`POSTv rv. SEP_EXISTS Carrv'' b'' Clist''.
    ARRAY_OF vcclause_TYPE fmlv1 fmlls1 * ARRAY_OF BOOL tgv1 tgls1 *
    ARRAY_OF NUM Carrv'' Clist'' *
    &(PAIR_TYPE ($=) NUM (Carrv'', b'') rv ∧
      resize_dm_cls Clist' b' cs = (Clist'',b''))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv1 fmlls1 * ARRAY_OF BOOL tgv1 tgls1`,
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
  xlet`POSTv tv. ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
    ARRAY_OF NUM Carrv Clist * &BOOL T tv`
  >- (xcon>>xsimpl>>EVAL_TAC)>>
  xlet`POSTve
    (λv. SEP_EXISTS v1 v2 fmlls' tgls'.
      &(v = Conv NONE [v1; v2]) *
      ARRAY_OF vcclause_TYPE v1 fmlls' * ARRAY_OF BOOL v2 tgls' *
      ARRAY_OF NUM Carrv Clist *
      &(insert_one_list T fmlls tgls n ct = SOME (fmlls',tgls')))
    (λe. &(Fail_exn e ∧ insert_one_list T fmlls tgls n ct = NONE))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac [`ARRAY_OF NUM Carrv Clist`,`tgls`,`T`,`n`,`fmlls`,`ct`,
      `lno`]>>
    xsimpl)
  >- (xsimpl>>simp[])>>
  gvs[]>>
  xmatch>>
  `stamps_ok Clist b` by gvs[dm_ok_def]>>
  xlet_autop>>
  qmatch_goalsub_rename_tac`ARRAY_OF vcclause_TYPE fmlv1 fmlls1 *
    ARRAY_OF BOOL tgv1 tgls1`>>
  xlet`POSTv rv. SEP_EXISTS Carrv' b' Clist'.
    ARRAY_OF vcclause_TYPE fmlv1 fmlls1 * ARRAY_OF BOOL tgv1 tgls1 *
    ARRAY_OF NUM Carrv' Clist' *
    &(PAIR_TYPE ($=) NUM (Carrv', b') rv ∧
      resize_dm Clist b (Vector ct) = (Clist',b'))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv1 fmlls1 * ARRAY_OF BOOL tgv1 tgls1`,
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
  dm_ok fmlls Clist b
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "parse_and_run_arr" (get_ml_prog_state()))
    [lnov; pcv; fmlv; tgv; scv; Carrv; bv; lv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
      ARRAY_OF NUM Carrv Clist)
    (POSTve
      (λv.
        SEP_EXISTS v1 v2 v3 v4 v5 fmlls' tgls' sc' Clist' b'.
          &(v = Conv NONE [v1; v2; v3; v4; v5]) *
          ARRAY_OF vcclause_TYPE v1 fmlls' *
          ARRAY_OF BOOL v2 tgls' *
          ARRAY_OF NUM v4 Clist' *
          &(parse_and_run_list pc fmlls tgls sc Clist b l =
              SOME (fmlls',tgls',sc',Clist',b') ∧
            dm_ok fmlls' Clist' b' ∧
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
  dm_ok fmlls Clist b
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_unsat''" (get_ml_prog_state()))
    [fdv; lnov; pcv; fmlv; tgv; scv; Carrv; bv]
    (STDIO fs * ARRAY_OF vcclause_TYPE fmlv fmlls *
      ARRAY_OF BOOL tgv tgls * ARRAY_OF NUM Carrv Clist *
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
      ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
      ARRAY_OF NUM Carrv Clist *
      STDIO (forwardFD fs fd k) *
      INSTREAM_LINES #"\n" fd fdv [] (forwardFD fs fd k) *
      &OPTION_TYPE (LIST_TYPE (SUM_TYPE STRING_TYPE INT)) NONE v`
    >- (
      xapp_spec input_toks_spec>>
      qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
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
    ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
    ARRAY_OF NUM Carrv Clist *
    STDIO (forwardFD fs fd k) *
    INSTREAM_LINES #"\n" fd fdv lines (forwardFD fs fd k) *
    &OPTION_TYPE (LIST_TYPE (SUM_TYPE STRING_TYPE INT)) (SOME (toks ln)) v`
  >- (
    xapp_spec input_toks_spec>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls * ARRAY_OF BOOL tgv tgls *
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
      ARRAY_OF vcclause_TYPE v1 fmlls' * ARRAY_OF BOOL v2 tgls' *
      ARRAY_OF NUM v4 Clist' *
      &(parse_and_run_list pc fmlls tgls sc Clist b (toks ln) =
          SOME (fmlls',tgls',sc',Clist',b') ∧
        dm_ok fmlls' Clist' b' ∧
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

Quote add_cakeml:
  fun iter_input_fml_arr i n fml p =
    if n < i then True
    else
      let val v = Array.lookup fml vcc_none i in
        (is_vcc_none_arr v orelse p (Vector.toList v)) andalso
        iter_input_fml_arr (i+1) n fml p
      end
End

Theorem iter_input_fml_arr_spec:
  ∀i n fmlls P iv nv Pv.
  NUM i iv ∧
  NUM n nv ∧
  (LIST_TYPE INT --> BOOL) P Pv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "iter_input_fml_arr" (get_ml_prog_state()))
    [iv; nv; fmlv; Pv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls)
    (POSTv v.
      ARRAY_OF vcclause_TYPE fmlv fmlls *
      &BOOL (iter_input_fml i n fmlls P) v)
Proof
  ho_match_mp_tac iter_input_fml_ind>>rw[]>>
  simp[Once iter_input_fml_def]>>
  xcf "iter_input_fml_arr" (get_ml_prog_state ())>>
  xlet_autop>>
  xif
  >- (xcon>>xsimpl)>>
  xlet`POSTv cv. ARRAY_OF vcclause_TYPE fmlv fmlls *
    &vcclause_TYPE (any_el i fmlls vcc_none) cv`
  >- (
    xapp_spec (Q.ISPEC`vcclause_TYPE` ARRAY_OF_lookup_spec)>>
    qexistsl_tac [`emp`,`fmlls`,`i`,`vcc_none`]>>
    xsimpl>>
    simp[vcc_none_v_thm])>>
  xlet_autop>>
  xlet`POSTv ov. ARRAY_OF vcclause_TYPE fmlv fmlls *
    &BOOL (any_el i fmlls vcc_none = vcc_none ∨
      P (toList (any_el i fmlls vcc_none))) ov`
  >- (
    xlog>>
    rw[]
    >- (xsimpl>>gvs[])>>
    xlet_autop>>
    xapp>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE fmlv fmlls`,
      `toList (any_el i fmlls vcc_none)`,`P`]>>
    xsimpl)>>
  xlog>>
  IF_CASES_TAC
  >- (
    xlet_autop>>
    xapp>>
    xsimpl)>>
  xsimpl>>
  gvs[]
QED

Quote add_cakeml:
  fun clean_arr i fml =
    if Array.length fml <= i then ()
    else (Unsafe.update fml i vcc_none; clean_arr (i+1) fml)
End

Theorem clean_arr_spec:
  ∀i fmlls iv.
  NUM i iv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "clean_arr" (get_ml_prog_state()))
    [iv; fmlv]
    (ARRAY_OF vcclause_TYPE fmlv fmlls)
    (POSTv v.
      &UNIT_TYPE () v *
      ARRAY_OF vcclause_TYPE fmlv (clean_list i fmlls))
Proof
  ho_match_mp_tac clean_list_ind>>rw[]>>
  xcf "clean_arr" (get_ml_prog_state ())>>
  simp[Once clean_list_def]>>
  xlet_auto_spec (SOME (Q.ISPEC`vcclause_TYPE` ARRAY_OF_length_spec))
  >- xsimpl>>
  xlet_autop>>
  xif
  >- (xcon>>xsimpl)>>
  xlet`POSTv uv. &UNIT_TYPE () uv *
    ARRAY_OF vcclause_TYPE fmlv (LUPDATE vcc_none i fmlls)`
  >- (
    xapp_spec (Q.ISPEC`vcclause_TYPE` ARRAY_OF_unsafe_update_spec)>>
    xsimpl>>
    simp[vcc_none_v_thm])>>
  xlet_autop>>
  xapp>>
  xsimpl
QED

Quote add_cakeml:
  fun is_unit_arr r v =
    Vector.length v = 1 andalso Unsafe.vsub v 0 = r
End

Theorem is_unit_arr_spec:
  INT r rv ∧
  vcclause_TYPE v vv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "is_unit_arr" (get_ml_prog_state()))
    [rv; vv]
    emp
    (POSTv bv. &BOOL (is_unit r v) bv)
Proof
  rw[]>>
  xcf "is_unit_arr" (get_ml_prog_state ())>>
  rpt xlet_autop>>
  xlog>>
  simp[is_unit_def]>>
  IF_CASES_TAC
  >- (
    xlet_autop>>
    xapp>>
    qexists_tac`INT`>>
    simp[EqualityType_NUM_BOOL])>>
  xsimpl>>
  gvs[]
QED

Quote add_cakeml:
  fun contains_unit_arr_aux fml r i =
  if i = 0 then False
  else
    let val i1 = Unsafe.Arith.subWitness i 1 fml in
    is_unit_arr r (Unsafe.sub fml i1) orelse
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

val r = cml_trans mergesortTheory.sort2_def;
val r = cml_trans mergesortTheory.sort3_def;
val r = cml_trans mergesortTheory.merge_def;

val res = cml_trans split_lit_def;
val res = cml_trans split_lits_def;
val res = cml_trans mk_strict_aux_def;
val res = cml_trans mk_strict_def;
val res = cml_trans mk_strict_sorted_def;
val res = cml_trans opt_hd_def;

val res = cml_trans prepend_def;

val r = cml_trans_pre "to_flat_pre"
          (to_flat_def |> REWRITE_RULE [GSYM ml_translatorTheory.sub_check_def])

Theorem to_flat_pre[local]:
  ∀n l acc. to_flat_pre n l acc
Proof
  ho_match_mp_tac (latest_ind ())>>
  rpt strip_tac>>
  once_rewrite_tac [fetch "-" "to_flat_pre_def"]>>
  rpt strip_tac>>
  gvs [FORALL_PROD,sub_check_def]
QED

val _ = to_flat_pre |> update_precondition;

val r = cml_trans_pre "to_flat_chr_pre"
          (to_flat_chr_def |> REWRITE_RULE [GSYM ml_translatorTheory.sub_check_def])

Theorem to_flat_chr_pre[local]:
  ∀n l acc. to_flat_chr_pre n l acc
Proof
  ho_match_mp_tac (latest_ind ())>>
  rpt strip_tac>>
  once_rewrite_tac [fetch "-" "to_flat_chr_pre_def"]>>
  rpt strip_tac>>
  gvs [FORALL_PROD,sub_check_def]
QED

val _ = to_flat_chr_pre |> update_precondition;

val res = cml_trans_pre "to_lit_string_pre" to_lit_string_def;

Theorem to_lit_string_pre[local]:
  to_lit_string_pre x ⇔ T
Proof
  rw[fetch "-" "to_lit_string_pre_def"]>>
  drule (EVERY_opt_hd_mk_strict_sorted |> SIMP_RULE std_ss [EVERY_MEM])>>
  intLib.ARITH_TAC
QED

val _ = to_lit_string_pre |> update_precondition;

val res = cml_trans scpn_to_scpnv_def;
val res = cml_trans map_scpnv_def;

val res = cml_trans alist_to_vec_def;
val res = cml_trans vec_lookup_def;
val res = cml_trans_pre "falsify_lit_pre" falsify_lit_def;

Theorem falsify_lit_pre[local]:
  falsify_lit_pre obs i ⇔ T
Proof
  Cases_on`obs`>>
  rw[fetch "-" "falsify_lit_pre_def"]>>
  intLib.ARITH_TAC
QED

val _ = falsify_lit_pre |> update_precondition;

val res = cml_trans falsify_vec_def;

val res = cml_trans PART_DEF;
val res = cml_trans PARTITION_DEF;
val res = cml_trans clean_vec_def;
val res = cml_trans (falsify_vec_sat_scpv_def |> REWRITE_RULE [MEMBER_INTRO]);
val res = cml_trans falsify_top_def;

val res = cml_trans get_node_vars_def;
val res = cml_trans big_union_def;
val res = cml_trans SORTED_DEF;
val res = cml_trans mk_pro_vm_def;
val res = cml_trans mk_strict_sorted_num_def;
val res = cml_trans mk_sum_vm_def;
val res = cml_trans mk_sko_vm_def;
val res = cml_trans check_dec_def;

Definition dec_fail_str_def:
  dec_fail_str (v:num) =
  «final condition check failed: input is not decomposable at » ^
  toString v ^ «\n»
End

val res = cml_trans dec_fail_str_def;

Definition check_dec_top_def:
  check_dec_top scp =
  case check_dec scp of
    INL v => INL (dec_fail_str v)
  | INR vs => INR ()
End

val res = cml_trans check_dec_top_def;

Quote add_cakeml:
  fun check_inputs_scp_arr r pc scp fml =
  let val u = clean_arr (get_nc pc + 1) fml in
  case check_dec_top scp of
    Inl v => Inl v
  | Inr res =>
  if is_data_var pc (var_ilit r)
  then
    if iter_input_fml_arr 0 (get_nc pc) fml (List.member r)
    then Inr (Inr (r,scp))
    else Inl ("final condition check failed: could not delete all input clauses using POG\n")
  else
    let
      val ns = map_scpnv pc scp
      val ov = alist_to_vec ns
      val iter = List.length scp
    in
      if iter_input_fml_arr 0 (get_nc pc) fml
        (falsify_top pc iter (var_ilit r) ov)
      then Inr (Inr (r,scp))
      else Inl ("final condition check failed: could not delete all input clauses using POG\n")
    end
  end
End

Theorem EqualityType_INT[local]:
  EqualityType INT
Proof
  simp[EqualityType_NUM_BOOL]
QED

Theorem app_falsify_top_v:
  SCPOG_PROB_CONF_TYPE u uv ∧
  NUM w wv ∧
  NUM x xv ∧
  VECTOR_TYPE (OPTION_TYPE SCPOG_SCPNV_TYPE) y yv ⇒
  app (p : 'ffi ffi_proj) falsify_top_v [uv;wv;xv;yv] emp
    (POSTv v.
       &(LIST_TYPE INT --> BOOL)
         (falsify_top u w x y) v)
Proof
  rw[]>>
  simp[app_def]>>
  `app_basic p falsify_top_v uv emp
    (POSTv g. &app_basic p g wv emp
        (POSTv g. &app_basic p g xv emp
        (POSTv g. &app_basic p g yv emp
          (POSTv v. &(LIST_TYPE INT --> BOOL)
          (falsify_top u w x y) v))))` by (
    assume_tac (fetch "-" "falsify_top_v_thm")>>
    drule Arrow_IMP_app_basic>>
    disch_then drule>>
    disch_then(qspec_then`p` mp_tac)>>
    ho_match_mp_tac app_basic_weaken>>
    rw[cfAppTheory.POSTv_cond]>>
    qpat_x_assum`NUM w wv` assume_tac>>
    drule Arrow_IMP_app_basic>>
    disch_then drule>>
    disch_then(qspec_then`p` mp_tac)>>
    ho_match_mp_tac app_basic_weaken>>
    rw[cfAppTheory.POSTv_cond]>>
    drule Arrow_IMP_app_basic>>
    qpat_x_assum`NUM x xv` assume_tac>>
    disch_then drule>>
    disch_then(qspec_then`p` mp_tac)>>
    ho_match_mp_tac app_basic_weaken>>
    rw[cfAppTheory.POSTv_cond]>>
    drule Arrow_IMP_app_basic>>
    disch_then drule>>
    disch_then(qspec_then`p` mp_tac)>>
    ho_match_mp_tac app_basic_weaken>>
    rw[cfAppTheory.POSTv_cond])>>
  gvs[GSYM app_def]>>
  drule_then irule app_weaken>>
  xsimpl>> rw[]>>
  qexists_tac`emp`>>xsimpl>>
  drule_then irule app_weaken>>
  xsimpl>> rw[]>>
  qexists_tac`emp`>>xsimpl>>
  drule_then irule app_weaken>>
  xsimpl>> rw[]>>
  qexists_tac`emp`>>xsimpl
QED

Overload "res_TYPE" = ``SUM_TYPE UNIT_TYPE (PAIR_TYPE INT (LIST_TYPE (PAIR_TYPE NUM SCPOG_CNF_SCPN_TYPE)))``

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
      SEP_EXISTS fmlls'.
      ARRAY_OF vcclause_TYPE fmlv fmlls' *
      &(∃err.
        SUM_TYPE STRING_TYPE res_TYPE
        (case check_inputs_scp_list r pc scp fmlls of
          NONE => INL err
        | SOME res => INR res) v))
Proof
  rw[]>>
  xcf "check_inputs_scp_arr" (get_ml_prog_state ())>>
  simp[check_inputs_scp_list_def]>>
  rpt xlet_autop>>
  gvs[get_nc_def]>>
  xlet`POSTv uv. &UNIT_TYPE () uv *
    ARRAY_OF vcclause_TYPE fmlv (clean_list (pc.nc + 1) fmlls)`
  >- (xapp>>xsimpl)>>
  xlet_autop>>
  qabbrev_tac`cfml = clean_list (pc.nc + 1) fmlls`>>
  Cases_on`check_dec_top scp`>>
  gvs[SUM_TYPE_def,check_dec_top_def,AllCaseEqs()]>>
  xmatch
  >- (
    xcon>>xsimpl>>
    first_assum (irule_at Any)>>
    qexists_tac`cfml`>>
    xsimpl)>>
  rpt xlet_autop>>
  xif
  >- (
    xlet`POSTv v. ARRAY_OF vcclause_TYPE fmlv cfml *
      &((LIST_TYPE INT --> BOOL) (MEM r) v)`
    >- (
      assume_tac ((ListProgTheory.member_v_thm |> DISCH_ALL |> MATCH_MP)
        EqualityType_INT)>>
      drule Arrow_IMP_app_basic>>
      disch_then drule>>
      simp[GSYM app_def]>>
      rw[]>>
      xapp>>xsimpl>>
      simp[MEMBER_INTRO])>>
    rpt xlet_autop>>
    gvs[get_nc_def]>>
    xif
    >- (
      rpt xlet_autop>>
      xcon>>xsimpl>>
      qexists_tac`cfml`>>
      simp[SUM_TYPE_def,PAIR_TYPE_def]>>
      xsimpl)>>
    xcon>>xsimpl>>
    qexists_tac`cfml`>>
    simp[SUM_TYPE_def,STRING_TYPE_def]>>
    xsimpl)>>
  rpt xlet_autop>>
  gvs[get_nc_def]>>
  xif
  >- (
    rpt xlet_autop>>
    xcon>>xsimpl>>
    qexists_tac`cfml`>>
    simp[SUM_TYPE_def,PAIR_TYPE_def]>>
    xsimpl)>>
  xcon>>xsimpl>>
  qexists_tac`cfml`>>
  simp[SUM_TYPE_def,STRING_TYPE_def]>>
  xsimpl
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
    SEP_EXISTS fmlls'.
    ARRAY_OF vcclause_TYPE fmlv fmlls' *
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
    qexists_tac`fmlls`>>
    simp[SUM_TYPE_def,STRING_TYPE_def]>>
    xsimpl)>>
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
      qexists_tac`fmlls`>>
      simp[SUM_TYPE_def]>>
      xsimpl)>>
    xcon>>xsimpl>>
    qexists_tac`fmlls`>>
    simp[SUM_TYPE_def,STRING_TYPE_def]>>
    xsimpl)>>
  xlet`POSTv uv. ARRAY_OF vcclause_TYPE fmlv fmlls *
    &BOOL (contains_unit_list fmlls r) uv`
  >- (
    xapp>>
    qexistsl_tac [`emp`,`r`,`fmlls`]>>
    xsimpl)>>
  reverse xif
  >- (
    xcon>>xsimpl>>
    qexists_tac`fmlls`>>
    simp[SUM_TYPE_def,STRING_TYPE_def]>>
    xsimpl)>>
  xlet_autop>>
  gvs[is_data_ext_lit_run_Ev_def]>>
  reverse xif
  >- (
    xcon>>xsimpl>>
    qexists_tac`fmlls`>>
    simp[SUM_TYPE_def,STRING_TYPE_def]>>
    xsimpl)>>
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
    val tgs = Array.array nc False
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
                (build_cfml_list 1 vcfml nc) (REPLICATE nc F)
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
    STDIO fss * &BOOL F fv0`
  >- (xcon>>xsimpl>>EVAL_TAC)>>
  xlet`POSTv tgv. ARRAY_OF vcclause_TYPE resv (build_cfml_list 1 vcfml nc) *
    INSTREAM_LINES #"\n" (nextFD fs) is (all_lines_file fs f) fss *
    STDIO fss * ARRAY_OF BOOL tgv (REPLICATE nc F)`
  >- (
    xapp_spec (Q.ISPEC`BOOL` ARRAY_OF_alloc_spec)>>
    qexistsl_tac [`ARRAY_OF vcclause_TYPE resv (build_cfml_list 1 vcfml nc) *
      INSTREAM_LINES #"\n" (nextFD fs) is (all_lines_file fs f) fss *
      STDIO fss`,`F`,`nc`]>>
    xsimpl)>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_alloc_spec))
  >- xsimpl>>
  qabbrev_tac`fmlls = build_cfml_list 1 vcfml nc`>>
  qabbrev_tac`Clist = REPLICATE n (0:num)`>>
  qabbrev_tac`lines = all_lines_file fs f`>>
  `dm_ok fmlls Clist 1` by (
    simp[Abbr`fmlls`,Abbr`Clist`]>>
    irule dm_ok_REPLICATE>>
    irule bnd_fml_build_cfml_list>>
    simp[])>>
  qabbrev_tac`tgls = REPLICATE nc F`>>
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
