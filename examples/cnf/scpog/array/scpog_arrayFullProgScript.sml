(*
  This builds the cake_scpog proof checker
*)
Theory scpog_arrayFullProg
Ancestors
  misc UnsafeProof cnf ccnf ccnf_list ccnf_arrayProg ccnf_parseProg
  syntax_helper dimacs scpog_cnf scpog scpog_list scpog_parsing
  scpog_arrayProg basis_ffi
Libs
  preamble basis

val _ = translation_extends"scpog_arrayProg";

val usage_string = ‘

Usage:  cake_scpog <projected CNF formula file> <SCPOG file>

Run SCPOG proof checking

’

fun drop_until p [] = []
  | drop_until p (x::xs) = if p x then x::xs else drop_until p xs;

val usage_string_tm =
  usage_string |> hd |> (fn QUOTE s => s) |> explode
  |> drop_until (fn c => c = #"\n") |> tl |> implode
  |> stringSyntax.fromMLstring;

Definition usage_string_def:
  usage_string = strlit ^usage_string_tm
End

val r = cml_trans usage_string_def;

(* == Build info =========================================================== *)

val current_version_tm = mlstring_from_proc "git" ["rev-parse", "HEAD"]
val poly_version_tm = mlstring_from_proc "poly" ["-v"]
val hol_version_tm = mlstring_from_proc "git" ["-C", Globals.HOLDIR, "rev-parse", "HEAD"]

val date_str = Date.toString (Date.fromTimeUniv (Time.now ())) ^ " UTC\n"
val date_tm = Term `strlit^(stringSyntax.fromMLstring date_str)`

Definition print_option_def:
  print_option h x =
    case x of
      NONE => «»
    | SOME y => h ^ « » ^ y ^ «\n»
End

val current_build_info_str_tm = EVAL ``
    let commit = print_option «CakeML:» ^current_version_tm in
    let hol    = print_option «HOL4:  » ^hol_version_tm in
    let poly   = print_option «PolyML:» ^poly_version_tm in
      concat
        [ «cake_scpog\n\n»
        ; «Version details:\n»
        ; ^date_tm; «\n»
        ; commit; hol; poly ]``
  |> concl |> rhs

Definition current_build_info_str_def:
  current_build_info_str = ^current_build_info_str_tm
End

val res = cml_trans current_build_info_str_def;

Definition mk_usage_string_def:
  mk_usage_string s = current_build_info_str ^ «\n\n» ^ s
End

val res = cml_trans mk_usage_string_def;

Definition mk_pc_def:
  mk_pc nv nc D =
    <| D := OPTION_MAP list_to_num_set D ; nv := nv ; nc := nc |>
End

val r = cml_trans mk_pc_def;
val r = cml_trans init_sc_def;

Definition print_result_def:
  (print_result (INL ()) = «s VERIFIED UNSAT\n») ∧
  (print_result (INR (r,scp)) =
    «s VERIFIED CPOG REPRESENTATION\n»)
End

val r = cml_trans print_result_def;

Definition bad_proj_string_def:
  bad_proj_string =
    «c Input file: malformed show line or undeclared shown variable\n»
End

val r = cml_trans bad_proj_string_def;

(*
  The stamp array is indexed by variable, so nv+1 slots suffice for the
  input formula. The clause and tag arrays grow on demand.
*)
Quote add_cakeml:
  fun check_unsat_2 f1 f2 =
  case parse_pcnf_full f1 of
    Inl err => TextIO.output TextIO.stdErr err
  | Inr (nv,(ncl,(pr,vcfml))) =>
    (case check_proj nv pr of
      None => TextIO.output TextIO.stdErr bad_proj_string
    | Some d =>
      let val nc = List.length vcfml in
      case check_unsat' (mk_pc nv nc d) vcfml init_sc f2 (nv+1) (2*nc) of
        Inl err => TextIO.output TextIO.stdErr err
      | Inr res => TextIO.print (print_result res)
      end)
End

Quote add_cakeml:
  fun check_unsat u =
  case CommandLine.arguments () of
    [f1,f2] => check_unsat_2 f1 f2
  | _ => TextIO.output TextIO.stdErr (mk_usage_string usage_string)
End

(* The projected formula a run of the checker is about: the contents of the
  input file, when it exists and parses *)
Definition get_pcnf_def:
  get_pcnf fs f =
  if inFS_fname fs f
  then parse_pcnf (all_lines_file fs f)
  else NONE
End

(* The SCPOG steps of the proof file, when it exists and parses *)
Definition get_scpog_def:
  get_scpog fs f =
  if inFS_fname fs f
  then parse_scpsteps (all_lines_file fs f)
  else NONE
End

(* An UNSAT verdict means the formula is unsatisfiable. A CPOG verdict means
  the circuit the proof declares has the formula's models on the data
  variables, and is decomposable and deterministic. *)
Definition check_unsat_2_sem_def:
  check_unsat_2_sem fs f1 f2 out ⇔
  (out ≠ «» ⇒
    ∃nv D fml.
      get_pcnf fs f1 = SOME (nv,D,fml) ∧
      (out = «s VERIFIED UNSAT\n» ∧ unsatisfiable_cnf (set fml) ∨
       out = «s VERIFIED CPOG REPRESENTATION\n» ∧
       ∃stps r scp.
         get_scpog fs f2 = SOME stps ∧
         circuit_of stps = (SOME r, scp) ∧
         models (data_vars nv D) (sat_scp F r scp) =
           models (data_vars nv D) {w | satisfies_cnf w (set fml)} ∧
         decomposable_scp F r scp ∧
         deterministic_scp F r scp))
End

Theorem get_data_vars_mk_pc[local]:
  get_data_vars (mk_pc nv nc D) = data_vars nv D
Proof
  Cases_on`D`>>
  rw[get_data_vars_def,mk_pc_def,data_vars_def,EXTENSION,
    domain_list_to_num_set]
QED

(* Every failure path prints nothing on stdout and reports err on stderr.
  out_tac supplies the empty stdout witness on the paths where the output
  predicate does not already pin it. *)
fun err_tac out_tac =
  xapp_spec output_stderr_spec>>xsimpl>>
  asm_exists_tac>>xsimpl>>
  qexists_tac`emp`>>qexists_tac`fs`>>xsimpl>>
  rw[]>>out_tac>>
  qexists_tac`err`>>
  fs[STD_streams_add_stderr,STD_streams_stdout,add_stdo_nil]>>
  xsimpl;

val no_out = qexists_tac`«»`;

Theorem check_unsat_2_spec:
  STRING_TYPE f1 f1v ∧ validArg f1 ∧
  STRING_TYPE f2 f2v ∧ validArg f2 ∧
  hasFreeFD fs
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"check_unsat_2"(get_ml_prog_state()))
    [f1v; f2v]
    (STDIO fs)
    (POSTv uv. &UNIT_TYPE () uv *
    SEP_EXISTS out err.
      STDIO (add_stdout (add_stderr fs err) out) *
      &(check_unsat_2_sem fs f1 f2 out))
Proof
  rw[]>>
  xcf "check_unsat_2" (get_ml_prog_state ())>>
  reverse (Cases_on `STD_streams fs`)
  >- (fs [TextIOProofTheory.STDIO_def]>>xpull)>>
  xlet_autop>>
  simp[check_unsat_2_sem_def,get_pcnf_def,parse_pcnf_def]>>
  reverse (Cases_on`inFS_fname fs f1`)>>fs[SUM_TYPE_def,parse_vcnf_toks]
  >- (xmatch>>err_tac all_tac)>>
  namedCases_on`parse_cnf_toks (MAP toks (all_lines_file fs f1))` ["","res"]>>
  fs[SUM_TYPE_def,parse_pcnf_toks_def]
  >- (xmatch>>err_tac all_tac)>>
  PairCases_on`res`>>
  gvs[SUM_TYPE_def,PAIR_TYPE_def]>>
  rename1`parse_cnf_toks _ = SOME (nv,ncl,cfml)`>>
  xmatch>>
  xlet_autop>>
  qmatch_asmsub_abbrev_tac`check_proj nv P`>>
  namedCases_on`check_proj nv P` ["","D"]>>
  fs[OPTION_TYPE_def]
  >- (
    xmatch>>
    assume_tac (fetch "-" "bad_proj_string_v_thm")>>
    xapp_spec output_stderr_spec>>xsimpl>>
    asm_exists_tac>>xsimpl>>
    qexists_tac`emp`>>qexists_tac`fs`>>xsimpl>>
    rw[]>>
    qexists_tac`bad_proj_string`>>
    fs[STD_streams_add_stderr,STD_streams_stdout,add_stdo_nil]>>
    xsimpl)>>
  `parse_pcnf_toks (MAP toks (all_lines_file fs f1)) = SOME (nv,D,cfml)` by
    simp[parse_pcnf_toks_def]>>
  xmatch>>
  rpt xlet_autop>>
  qabbrev_tac`pc = mk_pc nv (LENGTH (conv_cfml cfml)) D`>>
  xlet`POSTv v. STDIO fs * SEP_EXISTS res.
    &(SUM_TYPE STRING_TYPE res_TYPE res v ∧
      ∀rv. res = INR rv ⇒
        ∃stps.
          get_scpog fs f2 = SOME stps ∧
          check_scp_final_list stps pc
            (build_cfml_list 1 (conv_cfml cfml) (2 * LENGTH (conv_cfml cfml)))
            (REPLICATE (2 * LENGTH (conv_cfml cfml)) F)
            init_sc (REPLICATE (nv + 1) 0) 1 = SOME rv)`
  >- (
    assume_tac (fetch "-" "init_sc_v_thm")>>
    xapp>>
    qexistsl_tac [`emp`,`conv_cfml cfml`,`init_sc`,`pc`,
      `2 * LENGTH (conv_cfml cfml)`,`nv + 1`,`fs`,`f2`]>>
    xsimpl>>
    conj_tac >- (
      conj_tac >- (
        irule bnd_clause_conv_cfml>>
        drule parse_pcnf_toks_bound>>
        rw[EVERY_MEM]>>
        res_tac>>
        simp[])>>
      fs[FILENAME_def,validArg_def])>>
    rpt strip_tac>>
    first_assum (irule_at Any)>>
    rw[get_scpog_def]>>
    gvs[AllCaseEqs()])>>
  namedCases_on`res` ["err","rv"]>>
  fs[SUM_TYPE_def]
  >- (xmatch>>err_tac no_out)>>
  xmatch>>
  drule_at (Pos last) check_scp_final_list_conv_sound>>
  impl_tac >- (
    drule parse_pcnf_toks_bound>>
    drule parse_pcnf_toks_nz_lit>>
    simp[Abbr`pc`,good_pc_def,get_data_vars_mk_pc,mk_pc_def,conv_cfml_def])>>
  simp[Abbr`pc`,get_data_vars_mk_pc]>>
  strip_tac>>
  xlet_autop>>
  xapp_spec print_spec>>xsimpl>>
  qexistsl_tac [`emp`,`print_result rv`,`fs`]>>xsimpl>>
  rw[]>>
  qexistsl_tac [`print_result rv`,`«»`]>>
  simp[STD_streams_stderr,add_stdo_nil]>>
  reverse conj_tac >- xsimpl>>
  namedCases_on`rv` ["u","rs"]
  >- (Cases_on`u`>>gvs[print_result_def])>>
  namedCases_on`rs` ["r scp"]>>
  gvs[print_result_def]
QED

Definition check_unsat_sem_def:
  check_unsat_sem fs cl out ⇔
  if LENGTH cl = 3 then check_unsat_2_sem fs (EL 1 cl) (EL 2 cl) out
  else out = «»
End

Theorem check_unsat_spec:
   hasFreeFD fs
   ⇒
   app (p:'ffi ffi_proj) ^(fetch_v"check_unsat"(get_ml_prog_state()))
     [Conv NONE []]
     (COMMANDLINE cl * STDIO fs)
     (POSTv uv. &UNIT_TYPE () uv *
     COMMANDLINE cl *
     SEP_EXISTS out err.
       STDIO (add_stdout (add_stderr fs err) out) *
       &(check_unsat_sem fs cl out))
Proof
  rw[check_unsat_sem_def]>>
  xcf"check_unsat"(get_ml_prog_state())>>
  reverse (Cases_on `STD_streams fs`)
  >- (fs [TextIOProofTheory.STDIO_def]>>xpull)>>
  reverse(Cases_on`wfcl cl`) >- (fs[COMMANDLINE_def]>>xpull)>>
  rpt xlet_autop >>
  namedCases_on`cl` ["","prog args"] >- fs[wfcl_def]>>
  `args = [] ∨ (∃f1. args = [f1]) ∨ (∃f1 f2. args = [f1; f2]) ∨
   (∃f1 f2 f3 rest. args = f1::f2::f3::rest)` by (
    namedCases_on`args` ["","f1 t1"]>>simp[]>>
    namedCases_on`t1` ["","f2 t2"]>>simp[]>>
    namedCases_on`t2` ["","f3 t3"]>>simp[])>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >~ [`check_unsat_2_sem`]
  >- (
    xapp>>rw[]>>
    rpt(first_x_assum (irule_at Any)>>xsimpl)>>
    fs[wfcl_def]>>
    rw[]>>metis_tac[STDIO_refl])>>
  assume_tac (theorem "usage_string_v_thm")>>
  xlet_autop>>
  xapp_spec output_stderr_spec>>xsimpl>>
  rename1`COMMANDLINE cl`>>
  qexists_tac`COMMANDLINE cl`>>xsimpl>>
  qexistsl_tac [`mk_usage_string usage_string`,`fs`]>>
  simp[]>>xsimpl>>
  rw[]>>
  fs[STD_streams_add_stderr,STD_streams_stdout,add_stdo_nil]>>
  metis_tac[STDIO_refl]
QED

Theorem check_unsat_whole_prog_spec2:
   hasFreeFD fs ⇒
   whole_prog_spec2 check_unsat_v cl fs NONE
     (λfs'. ∃out err.
        fs' = add_stdout (add_stderr fs err) out ∧
        check_unsat_sem fs cl out)
Proof
  rw[basis_ffiTheory.whole_prog_spec2_def]>>
  match_mp_tac (MP_CANON (DISCH_ALL (MATCH_MP app_wgframe (UNDISCH check_unsat_spec))))>>
  xsimpl>>
  rw[PULL_EXISTS]>>
  qexists_tac`add_stdout (add_stderr fs x') x`>>
  xsimpl>>
  qexistsl_tac [`x`,`x'`]>>
  xsimpl>>
  simp[GSYM add_stdo_with_numchars,with_same_numchars]
QED

Theorem check_unsat_semantics =
  prove_sem_thm "check_unsat"
                "check_unsat_prog"
                check_unsat_whole_prog_spec2;
