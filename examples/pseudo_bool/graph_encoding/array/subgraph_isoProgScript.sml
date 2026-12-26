(*
  Subgraph isomorphism encoder and checker
*)
Theory subgraph_isoProg
Ancestors
  basis_ffi pbc_normalise graphProg count_stmtProg subgraph_iso graph_basic
  count_stmt count_stmt_enc result_monad
Libs
  preamble basis

val _ = translation_extends "count_stmtProg";

(* The encoder *)

(* Translate the string converter *)
val res = cml_trans enc_string_def;
val res = cml_trans FOLDN_def;

val res = cml_trans iso_vars_def;
val res = cml_trans full_encode_eq;

(* parse input from f1 f2 and run encoder *)
Quote add_cakeml:
  fun parse_and_enc f1 f2 =
  case parse_lad f1 of
    Inl err => Inl err
  | Inr pattern =>
  (case parse_lad f2 of
    Inl err => Inl err
  | Inr target =>
    Inr (full_encode pattern target))
End

Theorem parse_and_enc_spec:
  STRING_TYPE f1 f1v ∧
  STRING_TYPE f2 f2v ∧
  validArg f1 ∧
  validArg f2 ∧
  hasFreeFD fs
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"parse_and_enc"(get_ml_prog_state()))
    [f1v;f2v]
    (STDIO fs)
    (POSTv v.
    STDIO fs *
    & ∃res.
     SUM_TYPE STRING_TYPE
       (PAIR_TYPE
          (OPTION_TYPE (LIST_TYPE STRING_TYPE))
          (LIST_TYPE
            (PAIR_TYPE
            (LIST_TYPE STRING_TYPE)
             (PAIR_TYPE (PBC_PBHD_TYPE STRING_TYPE)
                (PAIR_TYPE (LIST_TYPE (PAIR_TYPE INT (PBC_LIT_TYPE STRING_TYPE))) INT))))) res v ∧
      case res of
        INL err =>
        get_graph_lad fs f1 = NONE ∨ get_graph_lad fs f2 = NONE
      | INR presf =>
        ∃g1 g2.
        get_graph_lad fs f1 = SOME g1 ∧
        get_graph_lad fs f2 = SOME g2 ∧
        full_encode g1 g2 = presf)
Proof
  rw[]>>
  xcf"parse_and_enc"(get_ml_prog_state())>>
  xlet_autop>>
  every_case_tac>>fs[SUM_TYPE_def]>>xmatch
  >- (
    xcon>>xsimpl>>
    qexists_tac`INL err`>>simp[SUM_TYPE_def])>>
  xlet_autop>>
  every_case_tac>>fs[SUM_TYPE_def]>>xmatch
  >- (
    xcon>>xsimpl>>
    qexists_tac`INL err`>>simp[SUM_TYPE_def])>>
  rpt xlet_autop>>
  xcon>>xsimpl >>
  rename1`_ (full_encode gpp gtt)`>>
  qexists_tac`INR (full_encode gpp gtt)`>>
  simp[SUM_TYPE_def,PAIR_TYPE_def]
QED

Definition UNSAT_string_def:
  UNSAT_string = «s VERIFIED NOT SUBGRAPH ISOMORPHIC\n»
End

Definition SAT_string_def:
  SAT_string = «s VERIFIED SUBGRAPH ISOMORPHIC\n»
End

Definition iso_eq_str_def:
  iso_eq_str (n:num) =
  «s VERIFIED COMPLETE ENUMERATION OF » ^ toString n ^ « SUBGRAPH ISOMORPHISMS\n»
End

Definition iso_bound_str_def:
  iso_bound_str (n:num) =
  «s VERIFIED PARTIAL ENUMERATION OF » ^ toString n ^ « SUBGRAPH ISOMORPHISMS\n»
End

Definition check_unsat_3_sem_def:
  check_unsat_3_sem fs f1 f2 out ⇔
  (out ≠ «» ⇒
  ∃gp gt.
    get_graph_lad fs f1 = SOME gp ∧
    get_graph_lad fs f2 = SOME gt ∧
    (
    out = UNSAT_string ∧ ¬ has_subgraph_iso gp gt ∨
    out = SAT_string ∧ has_subgraph_iso gp gt ∨
    out = iso_eq_str (CARD (subgraph_isos gp gt)) ∨
    ∃n. out = iso_bound_str n ∧ n ≤ CARD (subgraph_isos gp gt)
    ))
End

(* Turn result into string *)
Definition res_to_string_def:
  (res_to_string (INL s) = INL s) ∧
  (res_to_string (INR (out,bnd,h)) =
    case h of
      DUnsat => INR UNSAT_string
    | DSat => INR SAT_string
    | EEnum n b => INR (if b then iso_eq_str n else iso_bound_str n)
    | _ => INL «c Unexpected conclusion for subgraph isomorphism problem.\n»)
End

val res = cml_trans iso_eq_str_def;
val res = cml_trans iso_bound_str_def;
val res = cml_trans (res_to_string_def |> SIMP_RULE std_ss [UNSAT_string_def,SAT_string_def]);

Definition mk_prob_def:
  mk_prob (pres,fml) = (pres,NONE,fml):mlstring list option #
    mlstring pbobj option #
    (mlstring list #
      (mlstring pbhd # (int # mlstring pbc$lit) list # int)) list
End

val res = cml_trans mk_prob_def;

Quote add_cakeml:
  fun check_unsat_3 f1 f2 f3 =
  case parse_and_enc f1 f2 of
    Inl err => TextIO.output TextIO.stdErr err
  | Inr presf =>
    let val probt = default_prob
        val prob = mk_prob presf
        val prob = strip_annot_prob prob in
    (case
      res_to_string (check_unsat_top_norm False prob probt f3) of
      Inl err => TextIO.output TextIO.stdErr err
    | Inr s => TextIO.print s)
    end
End

Theorem check_unsat_3_spec:
  STRING_TYPE f1 f1v ∧ validArg f1 ∧
  STRING_TYPE f2 f2v ∧ validArg f2 ∧
  STRING_TYPE f3 f3v ∧ validArg f3 ∧
  hasFreeFD fs
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"check_unsat_3"(get_ml_prog_state()))
    [f1v; f2v; f3v]
    (STDIO fs)
    (POSTv uv. &UNIT_TYPE () uv *
    SEP_EXISTS out err.
      STDIO (add_stdout (add_stderr fs err) out) *
      &(check_unsat_3_sem fs f1 f2 out))
Proof
  rw[check_unsat_3_sem_def]>>
  xcf "check_unsat_3" (get_ml_prog_state ())>>
  reverse (Cases_on `STD_streams fs`) >- (fs [TextIOProofTheory.STDIO_def] \\ xpull) >>
  xlet_autop>>
  Cases_on`res`>>fs[SUM_TYPE_def]
  >- (
    xmatch>>
    xapp_spec output_stderr_spec \\ xsimpl>>
    asm_exists_tac>>xsimpl>>
    qexists_tac`emp`>>xsimpl>>
    qexists_tac`fs`>>xsimpl>>
    rw[]>>
    qexists_tac`x`>>xsimpl>>rw[]>>
    fs[STD_streams_add_stderr, STD_streams_stdout,add_stdo_nil]>>
    xsimpl)
  >- (
    xmatch>>
    xapp_spec output_stderr_spec \\ xsimpl>>
    asm_exists_tac>>xsimpl>>
    qexists_tac`emp`>>xsimpl>>
    qexists_tac`fs`>>xsimpl>>
    rw[]>>
    qexists_tac`x`>>xsimpl>>rw[]>>
    fs[STD_streams_add_stderr, STD_streams_stdout,add_stdo_nil]>>
    xsimpl)>>
  Cases_on`y`>>fs[PAIR_TYPE_def]>>
  xmatch>>
  assume_tac npbc_parseProgTheory.default_prob_v_thm>>
  xlet`POSTv v.
    STDIO fs *
    &prob_TYPE default_prob v`
  >-
    (xvar>>xsimpl)>>
  xlet`POSTv v. STDIO fs * &(
    annot_prob_TYPE (mk_prob (q,r)) v)`
  >- (
    xapp>>xsimpl>>
    qexists_tac`(q,r)`>>simp[PAIR_TYPE_def])>>
  xlet_autop>>
  xlet`POSTv v. STDIO fs * &BOOL F v`
  >-
    (xcon>>xsimpl)>>
  drule npbc_parseProgTheory.check_unsat_top_norm_spec>>
  disch_then drule>>
  qpat_x_assum`prob_TYPE default_prob _`assume_tac>>
  disch_then drule>>
  strip_tac>>
  xlet_auto
  >- (
    xsimpl>>
    fs[validArg_def]>>
    metis_tac[])>>
  xlet_autop>>
  fs[mk_prob_def]>>
  every_case_tac>>gvs[SUM_TYPE_def]
  >- (
    fs[res_to_string_def,SUM_TYPE_def]>>
    xmatch>>
    xapp_spec output_stderr_spec \\ xsimpl>>
    asm_exists_tac>>xsimpl>>
    qexists_tac`emp`>>xsimpl>>
    qexists_tac`fs`>>xsimpl>>
    rw[]>>
    qexists_tac`«»`>>
    rename1`add_stderr _ err`>>
    qexists_tac`err`>>xsimpl>>rw[]>>
    fs[STD_streams_add_stderr, STD_streams_stdout,add_stdo_nil]>>
    xsimpl)>>
  fs[pb_parseTheory.strip_annot_prob_def]>>
  `good_graph g1 ∧ good_graph g2` by
    (fs[get_graph_lad_def]>>every_case_tac>>gvs[])>>
  drule_at (Pos (el 3)) full_encode_sem_concl>>
  simp[]>>
  strip_tac>>
  first_x_assum drule>>
  strip_tac>>
  Cases_on`res_to_string (INR (q',q'',r''))`>>fs[SUM_TYPE_def]>>xmatch
  >- (
    xapp_spec output_stderr_spec \\ xsimpl>>
    asm_exists_tac>>xsimpl>>
    qexists_tac`emp`>>xsimpl>>
    qexists_tac`fs`>>xsimpl>>
    rw[]>>
    qexists_tac`«»`>>
    rename1`add_stderr _ err`>>
    qexists_tac`err`>>xsimpl>>rw[]>>
    fs[STD_streams_add_stderr, STD_streams_stdout,add_stdo_nil]>>
    xsimpl)>>
  xapp>>xsimpl>>
  asm_exists_tac>>simp[]>>
  qexistsl_tac[`emp`,`fs`]>>xsimpl>>
  rw[]>>
  qexistsl_tac[`y`,`«»`]>>
  simp[STD_streams_stderr,add_stdo_nil]>>
  xsimpl>>
  gvs[res_to_string_def,AllCaseEqs()]>>
  strip_tac>>
  rpt disj2_tac>>
  qexists_tac`n`>>
  simp[]
QED

Definition check_unsat_2_sem_def:
  check_unsat_2_sem fs f1 f2 out ⇔
  case get_graph_lad fs f1 of
    NONE => out = «»
  | SOME gpp =>
  case get_graph_lad fs f2 of
    NONE => out = «»
  | SOME gtt =>
    out = concat (print_annot_prob (mk_prob (full_encode gpp gtt)))
End

Quote add_cakeml:
  fun check_unsat_2 f1 f2 =
  case parse_and_enc f1 f2 of
    Inl err => TextIO.output TextIO.stdErr err
  | Inr presf =>
    TextIO.print_list (print_annot_prob (mk_prob presf))
End

Theorem check_unsat_2_spec:
  STRING_TYPE f1 f1v ∧ validArg f1 ∧
  STRING_TYPE f2 f2v ∧ validArg f2 ∧
  hasFreeFD fs
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"check_unsat_2"(get_ml_prog_state()))
    [f1v;f2v]
    (STDIO fs)
    (POSTv uv. &UNIT_TYPE () uv *
    SEP_EXISTS out err.
      STDIO (add_stdout (add_stderr fs err) out) *
      &(check_unsat_2_sem fs f1 f2 out))
Proof
  rw[check_unsat_2_sem_def]>>
  xcf "check_unsat_2" (get_ml_prog_state ())>>
  reverse (Cases_on `STD_streams fs`) >- (fs [TextIOProofTheory.STDIO_def] \\ xpull) >>
  xlet_autop>>
  Cases_on`res`>>fs[SUM_TYPE_def]
  >- (
    xmatch>>
    xapp_spec output_stderr_spec \\ xsimpl>>
    asm_exists_tac>>xsimpl>>
    qexists_tac`emp`>>qexists_tac`fs`>>xsimpl>>
    fs[STD_streams_add_stderr, STD_streams_stdout,add_stdo_nil]>>
    rw[]>>
    qexists_tac`x`>>xsimpl)
  >- (
    xmatch>>
    xapp_spec output_stderr_spec \\ xsimpl>>
    asm_exists_tac>>xsimpl>>
    qexists_tac`emp`>>qexists_tac`fs`>>xsimpl>>
    every_case_tac>>xsimpl>>
    fs[STD_streams_add_stderr, STD_streams_stdout,add_stdo_nil]>>
    rw[]>>
    qexists_tac`x`>>xsimpl)>>
  xmatch>>
  xlet_autop>>
  xlet_autop>>
  xapp_spec print_list_spec>>xsimpl>>
  asm_exists_tac>>xsimpl>>
  qexists_tac`emp`>>qexists_tac`fs`>>xsimpl>>
  rw[]>>
  qexists_tac`«»`>>
  simp[STD_streams_stderr,add_stdo_nil]>>
  xsimpl
QED

(* Counting statements *)

Definition iso_count_str_def:
  iso_count_str (n:num) =
  «s VERIFIED COUNT OF » ^ toString n ^ « SUBGRAPH ISOMORPHISMS\n»
End

(* Turn result into string, given the statement's count *)
Definition res_to_count_string_def:
  (res_to_count_string n (INL s) = INL s) ∧
  (res_to_count_string n (INR (out,bnd,h)) =
    if out = Equisolvable ∧ bnd = NONE then INR (iso_count_str n)
    else INL «c Expected an equisolvable output and no bound.\n»)
End

val res = cml_trans iso_count_str_def;
val res = cml_trans res_to_count_string_def;

Definition check_unsat_4_sem_def:
  check_unsat_4_sem fs f1 f2 out ⇔
  (out ≠ «» ⇒
  ∃gp gt.
    get_graph_lad fs f1 = SOME gp ∧
    get_graph_lad fs f2 = SOME gt ∧
    out = iso_count_str (CARD (subgraph_isos gp gt)))
End

Quote add_cakeml:
  fun check_unsat_4 f1 f2 f3 f4 =
  case parse_and_enc f1 f2 of
    Inl err => TextIO.output TextIO.stdErr err
  | Inr presf =>
  (case parse_stmt_file f4 of
    Inl err => TextIO.output TextIO.stdErr err
  | Inr (k,(bnd,(xs,(r,c)))) =>
    let val probt = full_encode_cstmt k bnd xs r
        val prob = mk_prob presf
        val prob = strip_annot_prob prob in
    (case
      res_to_count_string c (check_unsat_top_norm False prob probt f3) of
      Inl err => TextIO.output TextIO.stdErr err
    | Inr s => TextIO.print s)
    end)
End

Theorem check_unsat_4_spec:
  STRING_TYPE f1 f1v ∧ validArg f1 ∧
  STRING_TYPE f2 f2v ∧ validArg f2 ∧
  STRING_TYPE f3 f3v ∧ validArg f3 ∧
  STRING_TYPE f4 f4v ∧ validArg f4 ∧
  hasFreeFD fs
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"check_unsat_4"(get_ml_prog_state()))
    [f1v; f2v; f3v; f4v]
    (STDIO fs)
    (POSTv uv. &UNIT_TYPE () uv *
    SEP_EXISTS out err.
      STDIO (add_stdout (add_stderr fs err) out) *
      &(check_unsat_4_sem fs f1 f2 out))
Proof
  rw[check_unsat_4_sem_def]>>
  xcf "check_unsat_4" (get_ml_prog_state ())>>
  reverse (Cases_on `STD_streams fs`) >- (fs [TextIOProofTheory.STDIO_def] \\ xpull) >>
  xlet_autop>>
  Cases_on`res`>>fs[SUM_TYPE_def]
  >- (
    xmatch>>
    xapp_spec output_stderr_spec \\ xsimpl>>
    asm_exists_tac>>xsimpl>>
    qexistsl_tac[`emp`,`fs`]>>xsimpl>>
    rw[]>>
    qexists_tac`x`>>xsimpl>>rw[]>>
    fs[STD_streams_add_stderr, STD_streams_stdout,add_stdo_nil]>>
    xsimpl)
  >- (
    xmatch>>
    xapp_spec output_stderr_spec \\ xsimpl>>
    asm_exists_tac>>xsimpl>>
    qexistsl_tac[`emp`,`fs`]>>xsimpl>>
    rw[]>>
    qexists_tac`x`>>xsimpl>>rw[]>>
    fs[STD_streams_add_stderr, STD_streams_stdout,add_stdo_nil]>>
    xsimpl)>>
  xmatch>>
  xlet_autop>>
  Cases_on`res`>>fs[SUM_TYPE_def]
  >- (
    xmatch>>
    xapp_spec output_stderr_spec \\ xsimpl>>
    asm_exists_tac>>xsimpl>>
    qexistsl_tac[`emp`,`fs`]>>xsimpl>>
    rw[]>>
    qexists_tac`«»`>>
    rename1`add_stderr _ err`>>
    qexists_tac`err`>>xsimpl>>rw[]>>
    fs[STD_streams_add_stderr, STD_streams_stdout,add_stdo_nil]>>
    xsimpl)>>
  rename1 ‘get_cstmt fs f4 = SOME cst’>>
  PairCases_on ‘cst’>>
  fs[PAIR_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  xlet`POSTv v. STDIO fs * &(annot_prob_TYPE (mk_prob (full_encode g1 g2)) v)`
  >- (
    xapp>>xsimpl>>
    qexists_tac`full_encode g1 g2`>>simp[])>>
  xlet_autop>>
  xlet`POSTv v. STDIO fs * &BOOL F v`
  >- (xcon>>xsimpl)>>
  drule npbc_parseProgTheory.check_unsat_top_norm_spec>>
  disch_then drule>>
  qpat_x_assum ‘prob_TYPE (full_encode_cstmt _ _ _ _) _’ assume_tac>>
  disch_then drule>>
  strip_tac>>
  xlet_auto
  >- (
    xsimpl>>
    fs[validArg_def]>>
    metis_tac[])>>
  xlet ‘POSTv v. STDIO fs *
    &SUM_TYPE STRING_TYPE STRING_TYPE (res_to_count_string cst4 res) v’
  >- (
    xapp_spec (theorem "res_to_count_string_v_thm"
      |> INST_TYPE [alpha |-> “:int”, beta |-> “:pbc$concl”])>>
    xsimpl>>
    qexistsl_tac [‘res’,‘cst4’,‘INT’,‘PBC_CONCL_TYPE’]>>
    simp[EqualityType_NUM_BOOL])>>
  Cases_on ‘res_to_count_string cst4 res’>>
  fs[SUM_TYPE_def]>>
  xmatch
  >- (
    xapp_spec output_stderr_spec \\ xsimpl>>
    asm_exists_tac>>xsimpl>>
    qexistsl_tac[`emp`,`fs`]>>xsimpl>>
    rw[]>>
    qexists_tac`«»`>>
    rename1`add_stderr _ err`>>
    qexists_tac`err`>>xsimpl>>rw[]>>
    fs[STD_streams_add_stderr, STD_streams_stdout,add_stdo_nil]>>
    xsimpl)>>
  gvs[oneline res_to_count_string_def,AllCaseEqs()]>>
  ‘good_graph g1 ∧ good_graph g2’ by
    (fs[get_graph_lad_def]>>every_case_tac>>gvs[])>>
  ‘CARD (subgraph_isos g1 g2) = cst4’ by (
    gvs[get_cstmt_def,AllCaseEqs()]>>
    Cases_on ‘full_encode g1 g2’>>
    ‘∃pres' obj' pbf'. full_encode_cstmt cst0 cst1 cst2 cst3 = (pres',obj',pbf')’
      by metis_tac[PAIR]>>
    gvs[mk_prob_def,pb_parseTheory.strip_annot_prob_def]>>
    drule_at (Pos (el 3)) full_encode_count_cstmt>>
    simp[]>>
    disch_then drule_all>>
    simp[])>>
  xapp>>xsimpl>>
  asm_exists_tac>>simp[]>>
  qexistsl_tac[`emp`,`fs`]>>xsimpl>>
  rw[]>>
  qexistsl_tac[`iso_count_str (CARD (subgraph_isos g1 g2))`,`«»`]>>
  simp[STD_streams_stderr,add_stdo_nil]>>
  xsimpl
QED

Definition usage_string_def:
  usage_string = «Usage: cake_pb_iso <LAD file (pattern)> <LAD file (target)> <optional: PB proof file> <optional: counting statement file>\n»
End

val r = cml_trans usage_string_def;

Quote add_cakeml:
  fun main u =
  case CommandLine.arguments () of
    [f1,f2] => check_unsat_2 f1 f2
  | [f1,f2,f3] => check_unsat_3 f1 f2 f3
  | [f1,f2,f3,f4] => check_unsat_4 f1 f2 f3 f4
  | _ => TextIO.output TextIO.stdErr (mk_usage_string usage_string)
End

Definition main_sem_def:
  main_sem fs cl out =
  if LENGTH cl = 3 then
    check_unsat_2_sem fs (EL 1 cl) (EL 2 cl) out
  else if LENGTH cl = 4 then
    check_unsat_3_sem fs (EL 1 cl) (EL 2 cl) out
  else if LENGTH cl = 5 then
    check_unsat_4_sem fs (EL 1 cl) (EL 2 cl) out
  else out = «»
End

Theorem STDIO_refl:
  STDIO A ==>>
  STDIO A * GC
Proof
  xsimpl
QED

Theorem main_spec:
  hasFreeFD fs
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"main"(get_ml_prog_state()))
    [Conv NONE []]
    (COMMANDLINE cl * STDIO fs)
    (POSTv uv. &UNIT_TYPE () uv *
    COMMANDLINE cl *
    SEP_EXISTS out err.
      STDIO (add_stdout (add_stderr fs err) out) *
      &(main_sem fs cl out))
Proof
  rw[main_sem_def]>>
  xcf"main"(get_ml_prog_state())>>
  reverse (Cases_on `STD_streams fs`) >- (fs [TextIOProofTheory.STDIO_def] \\ xpull) >>
  reverse(Cases_on`wfcl cl`) >- (fs[COMMANDLINE_def] \\ xpull)>>
  rpt xlet_autop >>
  Cases_on ‘LENGTH cl ∈ {3;4;5}’
  >- (
    gvs[LENGTH_EQ_NUM_compute,LIST_TYPE_def]>>
    xmatch>>
    xapp>>rw[]>>
    rpt(first_x_assum (irule_at Any)>>xsimpl)>>
    fs[wfcl_def]>>
    rw[]>>metis_tac[STDIO_refl])>>
  Cases_on `cl` >- fs[wfcl_def] >>
  Cases_on`t`>>fs[LIST_TYPE_def]
  >- (
    xmatch>>
    assume_tac (theorem "usage_string_v_thm")>>
    xlet_autop>>
    xapp_spec output_stderr_spec \\ xsimpl>>
    rename1`COMMANDLINE cl`>>
    qexists_tac`COMMANDLINE cl`>>xsimpl>>
    qexists_tac `mk_usage_string usage_string` >>
    simp [] >>
    qexists_tac`fs`>>xsimpl>>
    rw[]>>
    fs[STD_streams_add_stderr, STD_streams_stdout,add_stdo_nil]>>
    metis_tac[STDIO_refl])>>
  Cases_on`t'`>>fs[LIST_TYPE_def]
  >- (
    xmatch>>
    assume_tac (theorem "usage_string_v_thm")>>
    xlet_autop>>
    xapp_spec output_stderr_spec \\ xsimpl>>
    rename1`COMMANDLINE cl`>>
    qexists_tac`COMMANDLINE cl`>>xsimpl>>
    qexists_tac `mk_usage_string usage_string` >>
    simp [] >>
    qexists_tac`fs`>>xsimpl>>
    rw[]>>
    fs[STD_streams_add_stderr, STD_streams_stdout,add_stdo_nil]>>
    metis_tac[STDIO_refl])>>
  Cases_on`t`>>fs[LIST_TYPE_def]>>
  Cases_on`t'`>>fs[LIST_TYPE_def]>>
  Cases_on`t`>>fs[LIST_TYPE_def]>>
  xmatch>>
  assume_tac (theorem "usage_string_v_thm")>>
  xlet_autop>>
  xapp_spec output_stderr_spec \\ xsimpl>>
  rename1`COMMANDLINE cl`>>
  qexists_tac`COMMANDLINE cl`>>xsimpl>>
  qexists_tac `mk_usage_string usage_string` >>
  simp [] >>
  qexists_tac`fs`>>xsimpl>>
  rw[]>>
  fs[STD_streams_add_stderr, STD_streams_stdout,add_stdo_nil]>>
  metis_tac[STDIO_refl]
QED

Theorem main_whole_prog_spec2:
   hasFreeFD fs ⇒
   whole_prog_spec2 main_v cl fs NONE
     (λfs'. ∃out err.
        fs' = add_stdout (add_stderr fs err) out ∧
        main_sem fs cl out)
Proof
  rw[basis_ffiTheory.whole_prog_spec2_def]
  \\ match_mp_tac (MP_CANON (DISCH_ALL (MATCH_MP app_wgframe (UNDISCH main_spec))))
  \\ xsimpl
  \\ rw[PULL_EXISTS]
  \\ qexists_tac`add_stdout (add_stderr fs x') x`
  \\ xsimpl
  \\ qexists_tac`x`
  \\ qexists_tac`x'`
  \\ xsimpl
  \\ simp[GSYM add_stdo_with_numchars,with_same_numchars]
QED

Theorem main_semantics =
  prove_sem_thm "main"
                "main_prog"
                main_whole_prog_spec2;
