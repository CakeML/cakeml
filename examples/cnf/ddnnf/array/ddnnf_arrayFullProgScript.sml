(*
  This builds the cake_ddnnf checker
*)
Theory ddnnf_arrayFullProg
Ancestors
  misc mlstring mlint mlvector UnsafeProof fsFFI fsFFIProps TextIOProof
  array_ofProof cnf ccnf ccnf_list ccnf_arrayProg input_lexProg ccnf_parseProg
  syntax_helper dimacs ddnnf ddnnf_check ddnnf_parsing ddnnf_parseProg
  ddnnf_arrayProg basis_ffi
Libs
  preamble basis

val _ = translation_extends "ddnnf_arrayProg";

val usage_string = ‘

Usage:  cake_ddnnf [--] <CNF file> <BDNNF file> <proof file>
        cake_ddnnf --forward [--] <CNF file> <BDNNF file> <proof file>
        cake_ddnnf --backward [--] <CNF file> <BDNNF file>

Checks a d-DNNF circuit in BDNNF format against a CNF formula, projected to
the variables of its "c p show" lines if it has any, and prints the number
of models.

At most one of --forward and --backward can be given:
--forward checks only the proof that the circuit has every model of the
  formula, provided that it is decomposable.
--backward checks only the circuit: that it is a d-DNNF, and that all its
  models are models of the formula. It prints the count of the circuit.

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
        [ «cake_ddnnf\n\n»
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

(* == What a run guarantees ================================================= *)

(*** Input files ***)

(* The circuit file with the given name, when it exists and parses *)
Definition get_bdnnf_def:
  get_bdnnf fs f =
  case file_content fs f of
    NONE => NONE
  | SOME cs => parse_bdnnf cs
End

(*** Models ***)

(* The models of the circuit of a file: the assignments that satisfy its
  root *)
Definition circuit_models_def:
  circuit_models b = {w | sat w (bdnnf_dag b) b.root}
End

Definition formula_models_def:
  formula_models fml = {w | satisfies_cnf w (set fml)}
End

(* The number of assignments to the data variables that extend to a model in
  ws *)
Definition count_models_def:
  count_models nv D ws = CARD (models (data_vars nv D) ws)
End

(*** The three kinds of run. Each says what it means that out was printed on
  the standard output, for a formula file f and a circuit file c. ***)

Definition count_msg_def:
  count_msg n = «s VERIFIED DDNNF, MODEL COUNT » ^ toString (&n:int) ^ «\n»
End

Definition forward_msg_def:
  forward_msg = «s VERIFIED FORWARD PASS\n»
End

Definition backward_msg_def:
  backward_msg n =
    «s VERIFIED BACKWARD PASS, CIRCUIT COUNT » ^ toString (&n:int) ^ «\n»
End

(* A full run: the circuit is a d-DNNF over the variables of the formula, it
  has the models of the formula on the data variables, and their number is
  printed. The projection, the properties and the count that the circuit file
  itself may claim, and the definitions it may have, play no role. *)
Definition full_sem_def:
  full_sem fs f c out ⇔
  ∃nv D fml b.
    get_pcnf fs f = SOME (nv,D,fml) ∧
    get_bdnnf fs c = SOME b ∧
    b.nvars = nv ∧
    ddnnf (data_vars nv D) (bdnnf_dag b) b.root ∧
    models (data_vars nv D) (circuit_models b) =
      models (data_vars nv D) (formula_models fml) ∧
    out = count_msg (count_models nv D (formula_models fml))
End

(* A forward run: the circuit has every model of the formula on the data
  variables, if it is decomposable. A forward run does not check that. *)
Definition forward_sem_def:
  forward_sem fs f c out ⇔
  ∃nv D fml b.
    get_pcnf fs f = SOME (nv,D,fml) ∧
    get_bdnnf fs c = SOME b ∧
    b.nvars = nv ∧
    (decomposable (bdnnf_dag b) b.root ⇒
      models (data_vars nv D) (formula_models fml) ⊆
      models (data_vars nv D) (circuit_models b)) ∧
    out = forward_msg
End

(* A backward run: the circuit is a d-DNNF, all its models are models of the
  formula, and the number of its models on the data variables is printed *)
Definition backward_sem_def:
  backward_sem fs f c out ⇔
  ∃nv D fml b.
    get_pcnf fs f = SOME (nv,D,fml) ∧
    get_bdnnf fs c = SOME b ∧
    b.nvars = nv ∧
    ddnnf (data_vars nv D) (bdnnf_dag b) b.root ∧
    circuit_models b ⊆ formula_models fml ∧
    out = backward_msg (count_models nv D (circuit_models b))
End

(*** The command line ***)

Datatype:
  mode = Full | Forward | Backward
End

(* Separates the flag from the file names. At most one of --forward and
  --backward can be given; without one the run is a full one. A bare -- ends
  the flags; any other argument starting with -- before it is unknown and
  gives NONE, and so does a second flag. *)
Definition split_flags_def:
  split_flags m [] = (SOME m, []) ∧
  split_flags m (a::as) =
    if a = «--» then (SOME m, as)
    else if a = «--forward» ∧ m = Full then split_flags Forward as
    else if a = «--backward» ∧ m = Full then split_flags Backward as
    else if isPrefix «--» a then (NONE, [])
    else
      case split_flags m as of (r, ps) => (r, a::ps)
End

(* The guarantee for a command line cl *)
Definition check_ddnnf_sem_def:
  check_ddnnf_sem fs cl out ⇔
  case split_flags Full (TL cl) of
    (SOME Full, [f; c; p]) => (out ≠ «» ⇒ full_sem fs f c out)
  | (SOME Forward, [f; c; p]) => (out ≠ «» ⇒ forward_sem fs f c out)
  | (SOME Backward, [f; c]) => (out ≠ «» ⇒ backward_sem fs f c out)
  | _ => out = «»
End

(* Two more files can be opened: a forward run reads the proof and the circuit
  side by side *)
Definition two_free_fds_def:
  two_free_fds fs ⇔
  CARD (set (MAP FST fs.infds)) + 1 < MIN fs.maxFD (256 ** 8)
End

(* A forward and a backward run on the same files are as good as a full one,
  with the count that the backward run printed *)
Theorem forward_backward_full:
  forward_sem fs f c out1 ∧ backward_sem fs f c out2 ⇒
  ∃n. out2 = backward_msg n ∧ full_sem fs f c (count_msg n)
Proof
  rw[forward_sem_def,backward_sem_def,full_sem_def]>>
  gvs[ddnnf_def]>>
  irule_at Any EQ_REFL>>
  qmatch_goalsub_abbrev_tac`models X cs = models X ms`>>
  `models X cs = models X ms` by (
    irule SUBSET_ANTISYM>>
    gvs[models_def,IMAGE_SUBSET])>>
  simp[count_models_def]>>
  simp[]
QED

(* == The command line and the output ====================================== *)

val _ = register_type``:mode``;

val res = cml_trans split_flags_def;
val res = cml_trans count_msg_def;
val res = cml_trans forward_msg_def;
val res = cml_trans backward_msg_def;

(* A line that gives the projection in the other way that is in use *)
Definition is_ind_line_def:
  (is_ind_line (INL c::INL i::rest) ⇔ c = «c» ∧ i = «ind») ∧
  (is_ind_line (_:(mlstring + int) list) ⇔ F)
End

val res = cml_trans is_ind_line_def;

Definition ind_string_def:
  ind_string =
    «c Input file: lines starting with c ind are not supported, use c p show\n»
End

val res = cml_trans ind_string_def;

(* == Opening and closing the streams ======================================= *)

Theorem file_content_SOME[local]:
  consistentFS fs ∧ inFS_fname fs f ⇒ ∃cs. file_content fs f = SOME cs
Proof
  strip_tac>>
  drule_all inFS_fname_ALOOKUP_EXISTS>>
  rw[file_content_def]>>
  simp[]
QED

Theorem validFileFD_opened[local]:
  file_content fs f = SOME cs ∧ hasFreeFD fs ⇒
  validFileFD (nextFD fs) (openFileFS f fs md off).infds
Proof
  strip_tac>>
  drule nextFD_maxFD>>
  gvs[file_content_def,AllCaseEqs(),openFileFS_def,openFile_def,
    validFileFD_def]
QED

Theorem closeIn_READ_spec:
  3 ≤ fd ∧ fd ≤ fs.maxFD ∧ validFileFD fd fs.infds
  ⇒
  app (p:'ffi ffi_proj) TextIO_closeIn_v [is]
    (READ fs fd is posv s)
    (POSTv u. &UNIT_TYPE () u * STDIO (fs with infds updated_by ADELKEY fd))
Proof
  rw[READ_def]>>
  xpull>>
  xapp_spec closeIn_spec_str>>
  qexistsl_tac [`REF posv iv`,`SND s`,`forwardFD fs fd k`,`fd`]>>
  simp[validFileFD_forwardFD,forwardFD_ADELKEY_same]>>
  xsimpl
QED

(* The only open file *)
Theorem closeIn_READ1_spec:
  STD_streams fs ∧ hasFreeFD fs ∧ file_content fs f = SOME cs
  ⇒
  app (p:'ffi ffi_proj) TextIO_closeIn_v [is]
    (READ (openFileFS f fs ReadMode 0) (nextFD fs) is posv s)
    (POSTv u. &UNIT_TYPE () u * STDIO fs)
Proof
  strip_tac>>
  drule STD_streams_nextFD>>
  drule nextFD_maxFD>>
  ntac 2 strip_tac>>
  xapp_spec closeIn_READ_spec>>
  qexistsl_tac [`emp`,`s`,`posv`,`openFileFS f fs ReadMode 0`,`nextFD fs`]>>
  drule_all validFileFD_opened>>
  simp[openFileFS_ADELKEY_nextFD]>>
  xsimpl
QED

(* Opening file c next to the stream on file descriptor fd *)
Theorem HELD_openFileFS[local]:
  fd ≠ nextFD fs ⇒
  HELD (openFileFS c fs md off) k fd is posv s = HELD fs k fd is posv s
Proof
  strip_tac>>
  drule ALOOKUP_openFileFS_other>>
  strip_tac>>
  simp[HELD_def,INSTREAM_STR_def,get_fd_content_def,get_mode_def]
QED

(* The second of two open files. What is held of the first one does not
  change. *)
Theorem openIn_READ_spec:
  FILENAME c cv ∧ NUM bsize bsizev ∧ hasFreeFD fs ∧ fd ≠ nextFD fs ∧
  file_content fs c = SOME cs
  ⇒
  app (p:'ffi ffi_proj) TextIO_openInSetBufferSize_v [cv; bsizev]
    (READ fs fd is posv s)
    (POSTv cis. SEP_EXISTS k.
      STDIO (forwardFD (openFileFS c fs ReadMode 0) fd k) *
      HELD (openFileFS c fs ReadMode 0) k fd is posv s *
      INSTREAM_STR (nextFD fs) cis cs
        (forwardFD (openFileFS c fs ReadMode 0) fd k))
Proof
  rw[READ_HELD]>>
  xpull>>
  xapp_spec openInSetBufferSize_spec_str>>
  qexistsl_tac [`HELD fs k fd is posv s`,`cs`,`c`,`forwardFD fs fd k`]>>
  simp[openFileFS_forwardFD,HELD_openFileFS,file_content_forwardFD]>>
  xsimpl>>
  first_assum (irule_at Any)>>
  strip_tac>>
  qexists_tac`k`>>
  xsimpl
QED

Theorem closeIn_READ2_spec:
  STD_streams fs ∧ hasFreeFD fs ∧ fd ≠ nextFD fs ∧
  file_content fs c = SOME cs
  ⇒
  app (p:'ffi ffi_proj) TextIO_closeIn_v [cis]
    (READ2 (openFileFS c fs ReadMode 0) fd is posv s
      (nextFD fs) cis cposv t)
    (POSTv u. &UNIT_TYPE () u * READ fs fd is posv s)
Proof
  strip_tac>>
  drule STD_streams_nextFD>>
  drule nextFD_maxFD>>
  ntac 2 strip_tac>>
  simp[READ2_snd]>>
  xpull>>
  xapp_spec closeIn_READ_spec>>
  qexistsl_tac [`HELD (openFileFS c fs ReadMode 0) k fd is posv s`,`t`,
    `cposv`,`forwardFD (openFileFS c fs ReadMode 0) fd k`,`nextFD fs`]>>
  drule_all validFileFD_opened>>
  simp[validFileFD_forwardFD]>>
  strip_tac>>
  simp[GSYM openFileFS_forwardFD]>>
  `openFileFS c (forwardFD fs fd k) ReadMode 0 with
     infds updated_by ADELKEY (nextFD fs) = forwardFD fs fd k` by (
    qspecl_then [`0`,`ReadMode`,`forwardFD fs fd k`,`c`] mp_tac
      (Q.GENL [`off`,`md`,`fs`,`f`] openFileFS_ADELKEY_nextFD)>>
    simp[])>>
  simp[READ_HELD,HELD_openFileFS]>>
  xsimpl>>
  rw[]>>
  qexists_tac`k`>>
  xsimpl
QED

Theorem two_free_fds_hasFreeFD:
  two_free_fds fs ⇒ hasFreeFD fs
Proof
  rw[two_free_fds_def]
QED

Theorem two_free_fds_opened:
  two_free_fds fs ∧ file_content fs f = SOME cs ⇒
  hasFreeFD (openFileFS f fs md off) ∧
  nextFD (openFileFS f fs md off) ≠ nextFD fs
Proof
  strip_tac>>
  drule two_free_fds_hasFreeFD>>
  strip_tac>>
  drule nextFD_maxFD>>
  strip_tac>>
  `∃i. (openFileFS f fs md off).infds = (nextFD fs,i)::fs.infds` by
    gvs[file_content_def,AllCaseEqs(),openFileFS_def,openFile_def]>>
  conj_tac
  >- (
    fs[two_free_fds_def]>>
    rw[CARD_INSERT])>>
  metis_tac[NOT_MEM_nextFD,MEM,MAP,FST]
QED

(* A pass returns an error message, or a value with what Q says *)
Overload RES = ``λH Q.
  POSTv v. SEP_EXISTS r.
    H * &(SUM_TYPE STRING_TYPE $= r v) *
    (case r of INL (err:mlstring) => emp | INR (w:v) => Q w)``

(* == The passes ============================================================ *)

Quote add_cakeml:
  fun has_ind_line is =
    case input_toks is of
      None => False
    | Some l => if is_ind_line l then True else has_ind_line is
End

Theorem has_ind_line_spec:
  ∀lines fs.
  app (p:'ffi ffi_proj) ^(fetch_v"has_ind_line"(get_ml_prog_state()))
    [is]
    (STDIO fs * INSTREAM_LINES #"\n" fd is lines fs)
    (POSTv v. SEP_EXISTS b k lines'.
      STDIO (forwardFD fs fd k) *
      INSTREAM_LINES #"\n" fd is lines' (forwardFD fs fd k) *
      &BOOL b v)
Proof
  Induct>>
  rw[]>>
  xcf "has_ind_line" (get_ml_prog_state ())
  >- (
    xlet`POSTv v. SEP_EXISTS k.
      STDIO (forwardFD fs fd k) *
      INSTREAM_LINES #"\n" fd is [] (forwardFD fs fd k) *
      &OPTION_TYPE (LIST_TYPE (SUM_TYPE STRING_TYPE INT)) NONE v`
    >- (
      xapp_spec input_toks_spec>>
      qexistsl_tac [`emp`,`[]`,`fs`,`fd`]>>
      xsimpl>>
      rw[]>>
      qexists_tac`x`>>
      xsimpl)>>
    gvs[OPTION_TYPE_def]>>
    xmatch>>
    xcon>>
    xsimpl>>
    qexistsl_tac [`F`,`k`,`[]`]>>
    conj_tac
    >- EVAL_TAC>>
    xsimpl)>>
  xlet`POSTv v. SEP_EXISTS k.
    STDIO (forwardFD fs fd k) *
    INSTREAM_LINES #"\n" fd is lines (forwardFD fs fd k) *
    &OPTION_TYPE (LIST_TYPE (SUM_TYPE STRING_TYPE INT)) (SOME (toks h)) v`
  >- (
    xapp_spec input_toks_spec>>
    qexistsl_tac [`emp`,`h::lines`,`fs`,`fd`]>>
    xsimpl>>
    rw[]>>
    qexists_tac`x`>>
    xsimpl)>>
  gvs[OPTION_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  xif
  >- (
    xcon>>
    xsimpl>>
    qexistsl_tac [`T`,`k`,`lines`]>>
    conj_tac
    >- EVAL_TAC>>
    xsimpl)>>
  xapp>>
  xsimpl>>
  qexistsl_tac [`emp`,`forwardFD fs fd k`]>>
  xsimpl>>
  qx_genl_tac [`v`,`b`,`k2`,`ls`]>>
  strip_tac>>
  qexistsl_tac [`b`,`k + k2`,`ls`]>>
  simp[forwardFD_o]>>
  xsimpl
QED

(* The number of variables, the shown ones, and the clauses *)
Quote add_cakeml:
  fun read_formula f =
    let val is = TextIO.openIn f
        val ind = has_ind_line is
        val close = TextIO.closeIn is in
      if ind then Inl ind_string
      else
        case parse_pcnf_full f of
          Inl err => Inl err
        | Inr (nv,(ncl,(pr,cs))) =>
          (case check_proj nv pr of
            None => Inl bad_proj_string
          | Some d => Inr (nv,(d,cs)))
    end
    handle TextIO.BadFileName => Inl (notfound_string f)
End

Theorem read_formula_spec:
  STRING_TYPE f fv ∧ validArg f ∧ hasFreeFD fs
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"read_formula"(get_ml_prog_state()))
    [fv]
    (STDIO fs)
    (POSTv v. STDIO fs *
      &(∃r. SUM_TYPE STRING_TYPE
          (PAIR_TYPE NUM (PAIR_TYPE (OPTION_TYPE (LIST_TYPE NUM))
            (LIST_TYPE vcclause_TYPE))) r v ∧
        ∀nv d cs. r = INR (nv,d,cs) ⇒
          ∃fml. get_pcnf fs f = SOME (nv,d,fml) ∧ cs = conv_cfml fml))
Proof
  rw[]>>
  xcf"read_formula"(get_ml_prog_state()) >>
  `FILENAME f fv` by fs[FILENAME_def,validArg_def]>>
  reverse (Cases_on `STD_streams fs`)
  >- (fs [STDIO_def]>>xpull) >>
  reverse (Cases_on`consistentFS fs`)
  >- (fs [STDIO_def,IOFS_def,wfFS_def,consistentFS_def]>>xpull>>metis_tac[]) >>
  reverse (Cases_on `inFS_fname fs f`)
  >- (
    xhandle`POSTe ev.
      &BadFileName_exn ev *
      &(~inFS_fname fs f) *
      STDIO fs`
    >- (xlet_auto_spec (SOME openIn_STDIO_spec)>>xsimpl)>>
    fs[BadFileName_exn_def]>>
    xcases>>rw[]>>
    xlet_auto>>xsimpl>>
    xcon>>xsimpl>>
    qexists_tac`INL (notfound_string f)`>>
    simp[SUM_TYPE_def])>>
  qmatch_goalsub_abbrev_tac`$POSTv Qval`>>
  xhandle`$POSTv Qval`>>
  xsimpl>>
  qunabbrev_tac`Qval`>>
  xlet_auto_spec (SOME (openIn_spec_lines |> Q.GEN `c0` |> Q.SPEC `#"\n"`))>>
  xsimpl>>
  qmatch_goalsub_abbrev_tac`STDIO fss`>>
  qmatch_goalsub_abbrev_tac`INSTREAM_LINES _ fd is lines fss`>>
  xlet`POSTv v. SEP_EXISTS b k lines'.
    STDIO (forwardFD fss fd k) *
    INSTREAM_LINES #"\n" fd is lines' (forwardFD fss fd k) *
    &BOOL b v`
  >- (
    xapp>>
    qexistsl_tac [`emp`,`lines`,`fss`,`fd`]>>
    xsimpl)>>
  xlet`POSTv v. STDIO fs`
  >- (
    xapp_spec closeIn_spec_lines >>
    qexistsl_tac [`emp`,`lines'`,`forwardFD fss fd k`,`fd`,`#"\n"`]>>
    `3 ≤ fd ∧ fd ≤ fs.maxFD` by (
      unabbrev_all_tac>>
      simp[STD_streams_nextFD]>>
      irule nextFD_maxFD>>
      simp[])>>
    `validFileFD fd fss.infds ∧ fss with infds updated_by ADELKEY fd = fs` by (
      unabbrev_all_tac>>
      simp[validFileFD_nextFD,openFileFS_ADELKEY_nextFD])>>
    conj_tac
    >- simp[Abbr`fss`]>>
    simp[validFileFD_forwardFD,forwardFD_ADELKEY_same]>>
    xsimpl)>>
  xif
  >- (
    assume_tac (fetch "-" "ind_string_v_thm")>>
    xcon>>
    xsimpl>>
    qexists_tac`INL ind_string`>>
    simp[SUM_TYPE_def])>>
  xlet_autop>>
  unabbrev_all_tac>>
  simp[get_pcnf_def,parse_pcnf_def]>>
  gvs[parse_vcnf_toks]>>
  namedCases_on`parse_cnf_toks (MAP toks (all_lines_file fs f))` ["","res"]>>
  fs[SUM_TYPE_def,parse_pcnf_toks_def]
  >- (
    xmatch>>
    xcon>>
    xsimpl>>
    qexists_tac`INL err`>>
    simp[SUM_TYPE_def])>>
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
    assume_tac (fetch "ccnf_parseProg" "bad_proj_string_v_thm")>>
    xcon>>
    xsimpl>>
    qexists_tac`INL bad_proj_string`>>
    simp[SUM_TYPE_def])>>
  xmatch>>
  rpt xlet_autop>>
  xcon>>
  xsimpl>>
  qexists_tac`INR (nv,D,conv_cfml cfml)`>>
  simp[SUM_TYPE_def,PAIR_TYPE_def]
QED

(* The last uses, the root and the bound on nodes of circuit file c *)
Quote add_cakeml:
  fun read_uses nv c =
    let val is = TextIO.openInSetBufferSize c proof_buffer_size
        val pos = Ref 0
        val res =
          (let val nxt = rd_start nv is pos in
             Inr (last_uses_loop nv nxt (Array.array 1024 0) is pos)
           end)
          handle Fail s =>
            Inl (s ^ "c (while reading the circuit file)\n")
        val close = TextIO.closeIn is in
      res
    end
    handle TextIO.BadFileName => Inl (notfound_string c)
End

Theorem read_uses_spec:
  FILENAME c cv ∧ NUM nv nvv ∧ hasFreeFD fs
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"read_uses"(get_ml_prog_state()))
    [nvv; cv]
    (STDIO fs)
    (RES (STDIO fs) (λw. SEP_EXISTS lastv ls rootv topv b.
      ARRAY_OF NUM lastv ls *
      &(w = Conv NONE [lastv; Conv NONE [rootv; topv]] ∧
        get_bdnnf fs c = SOME b ∧ b.nvars = nv ∧
        NUM b.root rootv ∧ NUM (LENGTH b.nodes + 2) topv)))
Proof
  rw[]>>
  xcf"read_uses"(get_ml_prog_state ())>>
  assume_tac proof_buffer_size_v_thm>>
  reverse (Cases_on `STD_streams fs`)
  >- (fs [STDIO_def]>>xpull)>>
  reverse (Cases_on`consistentFS fs`)
  >- (fs [STDIO_def,IOFS_def,wfFS_def,consistentFS_def]>>xpull>>metis_tac[])>>
  reverse (Cases_on `inFS_fname fs c`)
  >- (
    xhandle`POSTe ev.
      &BadFileName_exn ev *
      &(~inFS_fname fs c) *
      STDIO fs`
    >- (xlet_auto_spec (SOME openInSetBufferSize_STDIO_spec)>>xsimpl)>>
    fs[BadFileName_exn_def]>>
    xcases>>rw[]>>
    xlet_auto>>xsimpl>>
    xcon>>xsimpl>>
    qexists_tac`INL (notfound_string c)`>>
    simp[SUM_TYPE_def]>>
    xsimpl)>>
  drule_all file_content_SOME>>
  strip_tac>>
  qmatch_goalsub_abbrev_tac`$POSTv Qval`>>
  xhandle`$POSTv Qval`>>
  xsimpl>>
  qunabbrev_tac`Qval`>>
  xlet`POSTv is.
    STDIO (openFileFS c fs ReadMode 0) *
    INSTREAM_STR (nextFD fs) is cs (openFileFS c fs ReadMode 0)`
  >- (
    xapp_spec openInSetBufferSize_spec_str>>
    simp[]>>
    metis_tac[])>>
  qmatch_goalsub_abbrev_tac`STDIO fss`>>
  qabbrev_tac`fd = nextFD fs`>>
  xlet`POSTv posv. READ fss fd is posv (0,cs)`
  >- (
    xref>>
    simp[READ_def]>>
    xsimpl>>
    rw[]>>
    qexists_tac`0`>>
    simp[]>>
    xsimpl)>>
  xlet`RES (SEP_EXISTS s. READ fss fd is posv s)
    (λw. SEP_EXISTS lastv ls rootv topv b.
      ARRAY_OF NUM lastv ls *
      &(w = Conv NONE [lastv; Conv NONE [rootv; topv]] ∧
        parse_bdnnf cs = SOME b ∧ b.nvars = nv ∧
        NUM b.root rootv ∧ NUM (LENGTH b.nodes + 2) topv))`
  >- (
    xhandle`POSTve
      (λv. SEP_EXISTS s w lastv ls rootv topv b.
        READ fss fd is posv s * ARRAY_OF NUM lastv ls *
        &(SUM_TYPE STRING_TYPE $= (INR w) v ∧
          w = Conv NONE [lastv; Conv NONE [rootv; topv]] ∧
          parse_bdnnf cs = SOME b ∧ b.nvars = nv ∧
          NUM b.root rootv ∧ NUM (LENGTH b.nodes + 2) topv))
      (λe. SEP_EXISTS s. READ fss fd is posv s * &Fail_exn e)`
    >- (
      xlet`POSTve
        (λv. SEP_EXISTS nxt s.
          READ fss fd is posv s *
          &(DDNNF_PARSING_RDNEXT_TYPE nxt v ∧ rd_at nv cs [] nxt s))
        (λe. SEP_EXISTS s. READ fss fd is posv s * &Fail_exn e)`
      >- (xapp>>simp[])
      >- (xsimpl>>rw[]>>qexists_tac`x`>>xsimpl)>>
      xlet`POSTv lastv. ARRAY_OF NUM lastv (REPLICATE 1024 0) *
        READ fss fd is posv s`
      >- (
        xapp_spec (Q.ISPEC`NUM` ARRAY_OF_alloc_spec)>>
        qexistsl_tac [`READ fss fd is posv s`,`0`,`1024`]>>
        conj_tac
        >- simp[NUM_def,INT_def]>>
        xsimpl)>>
      xlet`POSTve
        (λv. SEP_EXISTS lastv ls rootv topv s2 b.
          ARRAY_OF NUM lastv ls * READ fss fd is posv s2 *
          &(v = Conv NONE [lastv; Conv NONE [rootv; topv]] ∧
            parse_bdnnf cs = SOME b ∧ b.nvars = nv ∧
            NUM b.root rootv ∧ NUM (LENGTH b.nodes + 2) topv))
        (λe. SEP_EXISTS s. READ fss fd is posv s * &Fail_exn e)`
      >- (
        xapp>>
        first_assum (irule_at Any)>>
        simp[])
      >- (xsimpl>>rw[]>>qexists_tac`x`>>xsimpl)>>
      xcon>>
      xsimpl>>
      simp[SUM_TYPE_def]>>
      qexistsl_tac [`s2`,`ls`]>>
      xsimpl)
    >- (
      xsimpl>>
      qx_genl_tac [`v`,`s`,`lastv`,`ls`,`rootv`,`topv`,`b`]>>
      strip_tac>>
      first_assum (irule_at Any)>>
      qexists_tac`s`>>
      simp[]>>
      xsimpl>>
      qexists_tac`ls`>>
      xsimpl)>>
    qpat_x_assum`Fail_exn _`
      (qx_choosel_then [`msg`,`msgv`] strip_assume_tac o
        REWRITE_RULE [Fail_exn_def])>>
    xcases>>
    xlet_autop>>
    xcon>>
    xsimpl>>
    qexistsl_tac [`INL (msg ^ «c (while reading the circuit file)\n»)`,`s`]>>
    simp[SUM_TYPE_def]>>
    xsimpl)>>
  xlet`POSTv u. STDIO fs *
    (case r of INL err => emp | INR w =>
      SEP_EXISTS lastv ls rootv topv b.
      ARRAY_OF NUM lastv ls *
      &(w = Conv NONE [lastv; Conv NONE [rootv; topv]] ∧
        parse_bdnnf cs = SOME b ∧ b.nvars = nv ∧
        NUM b.root rootv ∧ NUM (LENGTH b.nodes + 2) topv))`
  >- (
    xapp_spec closeIn_READ1_spec>>
    simp[Abbr`fss`,Abbr`fd`]>>
    qmatch_goalsub_abbrev_tac`READ _ _ _ _ _ * Hr ==>> _`>>
    qexistsl_tac [`Hr`,`s`,`posv`,`fs`,`c`]>>
    simp[]>>
    xsimpl)>>
  xvar>>
  xsimpl>>
  qexists_tac`r`>>
  simp[get_bdnnf_def]>>
  Cases_on`r`>>
  simp[]>>
  xsimpl>>
  qx_genl_tac [`lastv`,`ls`,`rootv`,`topv`,`b`]>>
  strip_tac>>
  qexists_tac`ls`>>
  xsimpl
QED

(* The count of circuit file c *)
Quote add_cakeml:
  fun run_backward nv d cs last root top c =
    let val is = TextIO.openInSetBufferSize c proof_buffer_size
        val pos = Ref 0
        val res =
          Inr (sweep_stream nv d cs last root top is pos)
          handle Fail s => Inl s
        val close = TextIO.closeIn is in
      res
    end
    handle TextIO.BadFileName => Inl (notfound_string c)
End

Theorem run_backward_spec:
  FILENAME c cv ∧ NUM nv nvv ∧ hasFreeFD fs ∧
  OPTION_TYPE (LIST_TYPE NUM) d dv ∧
  LIST_TYPE (VECTOR_TYPE INT) fml fmlv ∧
  data_vars nv d ⊆ count (nv + 1) ∧ 0 ∉ data_vars nv d ∧
  EVERY (λc. EVERY (λl. l ≠ 0 ∧ var_ilit l ≤ nv) (toList c)) fml ∧
  get_bdnnf fs c = SOME b ∧ b.nvars = nv ∧
  NUM b.root rootv ∧ NUM (LENGTH b.nodes + 2) topv
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"run_backward"(get_ml_prog_state()))
    [nvv; dv; fmlv; lastv; rootv; topv; cv]
    (STDIO fs * ARRAY_OF NUM lastv ls)
    (RES (STDIO fs) (λw.
      &(NUM (count_models nv d (circuit_models b)) w ∧
        ddnnf (data_vars nv d) (bdnnf_dag b) b.root ∧
        ∀w. sat w (bdnnf_dag b) b.root ⇒ EVERY (satisfies_vcclause w) fml)))
Proof
  strip_tac>>
  xcf"run_backward"(get_ml_prog_state ())>>
  assume_tac proof_buffer_size_v_thm>>
  reverse (Cases_on `STD_streams fs`)
  >- (fs [STDIO_def]>>xpull)>>
  `∃cs. file_content fs c = SOME cs ∧ parse_bdnnf cs = SOME b` by
    gvs[get_bdnnf_def,AllCaseEqs()]>>
  qmatch_goalsub_abbrev_tac`$POSTv Qval`>>
  xhandle`$POSTv Qval`>>
  xsimpl>>
  qunabbrev_tac`Qval`>>
  xlet`POSTv is. ARRAY_OF NUM lastv ls *
    STDIO (openFileFS c fs ReadMode 0) *
    INSTREAM_STR (nextFD fs) is cs (openFileFS c fs ReadMode 0)`
  >- (
    xapp_spec openInSetBufferSize_spec_str>>
    qexistsl_tac [`ARRAY_OF NUM lastv ls`,`cs`,`c`,`fs`]>>
    conj_tac
    >- (
      simp[]>>
      metis_tac[])>>
    xsimpl)>>
  qmatch_goalsub_abbrev_tac`STDIO fss`>>
  qabbrev_tac`fd = nextFD fs`>>
  xlet`POSTv posv. ARRAY_OF NUM lastv ls * READ fss fd is posv (0,cs)`
  >- (
    xref>>
    simp[READ_def]>>
    xsimpl>>
    rw[]>>
    qexists_tac`0`>>
    simp[]>>
    xsimpl)>>
  xlet`RES (SEP_EXISTS s. READ fss fd is posv s) (λw.
    &(NUM (count_models nv d (circuit_models b)) w ∧
      ddnnf (data_vars nv d) (bdnnf_dag b) b.root ∧
      ∀w. sat w (bdnnf_dag b) b.root ⇒ EVERY (satisfies_vcclause w) fml))`
  >- (
    xhandle`POSTve
      (λv. SEP_EXISTS s w.
        READ fss fd is posv s *
        &(SUM_TYPE STRING_TYPE $= (INR w) v ∧
          NUM (count_models nv d (circuit_models b)) w ∧
          ddnnf (data_vars nv d) (bdnnf_dag b) b.root ∧
          ∀w. sat w (bdnnf_dag b) b.root ⇒ EVERY (satisfies_vcclause w) fml))
      (λe. SEP_EXISTS s. READ fss fd is posv s * &Fail_exn e)`
    >- (
      xlet`POSTve
        (λw. SEP_EXISTS s.
          READ fss fd is posv s *
          &(NUM (count_models nv d (circuit_models b)) w ∧
            ddnnf (data_vars nv d) (bdnnf_dag b) b.root ∧
            ∀w. sat w (bdnnf_dag b) b.root ⇒
              EVERY (satisfies_vcclause w) fml))
        (λe. SEP_EXISTS s. READ fss fd is posv s * &Fail_exn e)`
      >- (
        xapp>>
        qexistsl_tac [`emp`,`nv`,`ls`,`fss`,`fml`,`fd`,`cs`,`d`,`b`]>>
        simp[count_models_def,circuit_models_def]>>
        xsimpl)
      >- (xsimpl>>rw[]>>qexists_tac`x`>>xsimpl)>>
      xcon>>
      xsimpl>>
      simp[SUM_TYPE_def]>>
      qexists_tac`s`>>
      xsimpl)
    >- (
      xsimpl>>
      qx_genl_tac [`v`,`s`,`w`]>>
      strip_tac>>
      first_assum (irule_at Any)>>
      qexists_tac`s`>>
      simp[]>>
      xsimpl)>>
    qpat_x_assum`Fail_exn _`
      (qx_choosel_then [`msg`,`msgv`] strip_assume_tac o
        REWRITE_RULE [Fail_exn_def])>>
    xcases>>
    xcon>>
    xsimpl>>
    qexistsl_tac [`INL msg`,`s`]>>
    simp[SUM_TYPE_def]>>
    xsimpl)>>
  xlet`POSTv u. STDIO fs *
    (case r of INL err => emp | INR w =>
      &(NUM (count_models nv d (circuit_models b)) w ∧
        ddnnf (data_vars nv d) (bdnnf_dag b) b.root ∧
        ∀w. sat w (bdnnf_dag b) b.root ⇒ EVERY (satisfies_vcclause w) fml))`
  >- (
    xapp_spec closeIn_READ1_spec>>
    simp[Abbr`fss`,Abbr`fd`]>>
    qmatch_goalsub_abbrev_tac`READ _ _ _ _ _ * Hr ==>> _`>>
    qexistsl_tac [`Hr`,`s`,`posv`,`fs`,`c`]>>
    fs[]>>
    xsimpl)>>
  xvar>>
  xsimpl>>
  qexists_tac`r`>>
  Cases_on`r`>>
  simp[]>>
  xsimpl
QED

(* The last use of each clause of proof file p, and the last clause *)
Quote add_cakeml:
  fun read_proof_uses nv m top p =
    let val is = TextIO.openInSetBufferSize p proof_buffer_size
        val pos = Ref 0
        val res =
          (let val u = rd_proof_start nv m is pos in
             Inr (proof_uses nv m top 0 (m+1) (Array.array 1024 0) is pos)
           end)
          handle Fail s =>
            Inl (s ^ "c (while reading the proof file, up to its empty clause)\n")
        val close = TextIO.closeIn is in
      res
    end
    handle TextIO.BadFileName => Inl (notfound_string p)
End

Theorem read_proof_uses_spec:
  FILENAME f fv ∧ NUM nv nvv ∧ NUM m mv ∧ NUM tp topv ∧ hasFreeFD fs
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"read_proof_uses"(get_ml_prog_state()))
    [nvv; mv; topv; fv]
    (STDIO fs)
    (RES (STDIO fs) (λw. SEP_EXISTS lastv ls sizev len.
      ARRAY_OF NUM lastv ls *
      &(w = Conv NONE [lastv; sizev] ∧ NUM len sizev)))
Proof
  rw[]>>
  xcf"read_proof_uses"(get_ml_prog_state ())>>
  assume_tac proof_buffer_size_v_thm>>
  reverse (Cases_on `STD_streams fs`)
  >- (fs [STDIO_def]>>xpull)>>
  reverse (Cases_on`consistentFS fs`)
  >- (fs [STDIO_def,IOFS_def,wfFS_def,consistentFS_def]>>xpull>>metis_tac[])>>
  reverse (Cases_on `inFS_fname fs f`)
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
    qexists_tac`INL (notfound_string f)`>>
    simp[SUM_TYPE_def]>>
    xsimpl)>>
  drule_all file_content_SOME>>
  strip_tac>>
  qmatch_goalsub_abbrev_tac`$POSTv Qval`>>
  xhandle`$POSTv Qval`>>
  xsimpl>>
  qunabbrev_tac`Qval`>>
  xlet`POSTv is.
    STDIO (openFileFS f fs ReadMode 0) *
    INSTREAM_STR (nextFD fs) is cs (openFileFS f fs ReadMode 0)`
  >- (
    xapp_spec openInSetBufferSize_spec_str>>
    simp[]>>
    metis_tac[])>>
  qmatch_goalsub_abbrev_tac`STDIO fss`>>
  qabbrev_tac`fd = nextFD fs`>>
  xlet`POSTv posv. READ fss fd is posv (0,cs)`
  >- (
    xref>>
    simp[READ_def]>>
    xsimpl>>
    rw[]>>
    qexists_tac`0`>>
    simp[]>>
    xsimpl)>>
  xlet`RES (SEP_EXISTS s. READ fss fd is posv s)
    (λw. SEP_EXISTS lastv ls sizev len.
      ARRAY_OF NUM lastv ls *
      &(w = Conv NONE [lastv; sizev] ∧ NUM len sizev))`
  >- (
    xhandle`POSTve
      (λv. SEP_EXISTS s w lastv ls sizev len.
        READ fss fd is posv s * ARRAY_OF NUM lastv ls *
        &(SUM_TYPE STRING_TYPE $= (INR w) v ∧
          w = Conv NONE [lastv; sizev] ∧ NUM len sizev))
      (λe. SEP_EXISTS s. READ fss fd is posv s * &Fail_exn e)`
    >- (
      xlet`POSTve
        (λv. SEP_EXISTS s. READ fss fd is posv s * &UNIT_TYPE () v)
        (λe. SEP_EXISTS s. READ fss fd is posv s * &Fail_exn e)`
      >- (
        xapp>>
        qexistsl_tac [`emp`,`(0,cs)`,`fss`,`fd`]>>
        conj_tac
        >- metis_tac[]>>
        xsimpl>>
        rw[]>>
        qexists_tac`x`>>
        xsimpl)
      >- (xsimpl>>rw[]>>qexists_tac`x`>>xsimpl)>>
      xlet`POSTv lastv. ARRAY_OF NUM lastv (REPLICATE 1024 0) *
        READ fss fd is posv s`
      >- (
        xapp_spec (Q.ISPEC`NUM` ARRAY_OF_alloc_spec)>>
        qexistsl_tac [`READ fss fd is posv s`,`0`,`1024`]>>
        conj_tac
        >- simp[NUM_def,INT_def]>>
        xsimpl)>>
      xlet_autop>>
      xlet`POSTve
        (λv. SEP_EXISTS lastv ls sizev len s2.
          ARRAY_OF NUM lastv ls * READ fss fd is posv s2 *
          &(v = Conv NONE [lastv; sizev] ∧ NUM len sizev))
        (λe. SEP_EXISTS s. READ fss fd is posv s * &Fail_exn e)`
      >- (
        xapp>>
        `NUM 0 (Litv (IntLit 0))` by simp[NUM_def,INT_def]>>
        metis_tac[])
      >- (xsimpl>>rw[]>>qexists_tac`x`>>xsimpl)>>
      xcon>>
      xsimpl>>
      simp[SUM_TYPE_def]>>
      qexistsl_tac [`s2`,`ls`]>>
      xsimpl>>
      metis_tac[])
    >- (
      xsimpl>>
      qx_genl_tac [`v`,`s`,`lastv`,`ls`,`sizev`,`len`]>>
      strip_tac>>
      first_assum (irule_at Any)>>
      qexists_tac`s`>>
      simp[]>>
      xsimpl>>
      qexists_tac`ls`>>
      xsimpl>>
      metis_tac[])>>
    qpat_x_assum`Fail_exn _`
      (qx_choosel_then [`msg`,`msgv`] strip_assume_tac o
        REWRITE_RULE [Fail_exn_def])>>
    xcases>>
    xlet_autop>>
    xcon>>
    xsimpl>>
    qexistsl_tac [`INL (msg ^ «c (while reading the proof file, up to its empty clause)\n»)`,`s`]>>
    simp[SUM_TYPE_def]>>
    xsimpl)>>
  xlet`POSTv u. STDIO fs *
    (case r of INL err => emp | INR w =>
      SEP_EXISTS lastv ls sizev len.
      ARRAY_OF NUM lastv ls *
      &(w = Conv NONE [lastv; sizev] ∧ NUM len sizev))`
  >- (
    xapp_spec closeIn_READ1_spec>>
    simp[Abbr`fss`,Abbr`fd`]>>
    qmatch_goalsub_abbrev_tac`READ _ _ _ _ _ * Hr ==>> _`>>
    qexistsl_tac [`Hr`,`s`,`posv`,`fs`,`f`]>>
    simp[]>>
    xsimpl)>>
  xvar>>
  xsimpl>>
  qexists_tac`r`>>
  Cases_on`r`>>
  simp[]>>
  xsimpl>>
  qx_genl_tac [`lastv`,`ls`,`sizev`,`len`]>>
  strip_tac>>
  qexists_tac`ls`>>
  xsimpl>>
  metis_tac[]
QED

(* Checks proof file p, with circuit file c opened next to it *)
Quote add_cakeml:
  fun check_proof_files nv m d cs root top last size c p =
    let val is = TextIO.openInSetBufferSize p proof_buffer_size
        val pos = Ref 0
        val res =
          (let val cis = TextIO.openInSetBufferSize c proof_buffer_size
               val cpos = Ref 0
               val res =
                 Inr (check_streams nv m d cs root top last size
                   cis cpos is pos)
                 handle Fail s => Inl s
               val close = TextIO.closeIn cis in
             res
           end)
          handle TextIO.BadFileName => Inl (notfound_string c)
        val close = TextIO.closeIn is in
      res
    end
    handle TextIO.BadFileName => Inl (notfound_string p)
End

Theorem check_proof_files_spec:
  FILENAME c cv ∧ FILENAME f fv ∧ two_free_fds fs ∧
  NUM nv nvv ∧ NUM (LENGTH fml) mv ∧ OPTION_TYPE (LIST_TYPE NUM) d dv ∧
  LIST_TYPE vcclause_TYPE fml fmlv ∧
  data_vars nv d ⊆ count (nv + 1) ∧
  EVERY (λc. EVERY (λl. l ≠ 0 ∧ var_ilit l ≤ nv) (toList c)) fml ∧
  get_bdnnf fs c = SOME b ∧ b.nvars = nv ∧
  NUM b.root rootv ∧ NUM (LENGTH b.nodes + 2) topv ∧ NUM len sizev
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"check_proof_files"(get_ml_prog_state()))
    [nvv; mv; dv; fmlv; rootv; topv; lastv; sizev; cv; fv]
    (STDIO fs * ARRAY_OF NUM lastv ls)
    (RES (STDIO fs) (λw.
      &(UNIT_TYPE () w ∧
        ∀w. EVERY (satisfies_vcclause w) fml ⇒
          shown_sat (data_vars nv d) w (bdnnf_dag b) b.root)))
Proof
  strip_tac>>
  qmatch_goalsub_abbrev_tac`RES _ (λw. &(UNIT_TYPE () w ∧ P))`>>
  xcf"check_proof_files"(get_ml_prog_state ())>>
  assume_tac proof_buffer_size_v_thm>>
  drule two_free_fds_hasFreeFD>>
  strip_tac>>
  reverse (Cases_on `STD_streams fs`)
  >- (fs [STDIO_def]>>xpull)>>
  reverse (Cases_on`consistentFS fs`)
  >- (fs [STDIO_def,IOFS_def,wfFS_def,consistentFS_def]>>xpull>>metis_tac[])>>
  `∃cs. file_content fs c = SOME cs ∧ parse_bdnnf cs = SOME b` by
    gvs[get_bdnnf_def,AllCaseEqs()]>>
  reverse (Cases_on `inFS_fname fs f`)
  >- (
    xhandle`POSTe ev.
      &BadFileName_exn ev *
      &(~inFS_fname fs f) *
      ARRAY_OF NUM lastv ls *
      STDIO fs`
    >- (xlet_auto_spec (SOME openInSetBufferSize_STDIO_spec)>>xsimpl)>>
    fs[BadFileName_exn_def]>>
    xcases>>rw[]>>
    xlet_auto>>xsimpl>>
    xcon>>xsimpl>>
    qexists_tac`INL (notfound_string f)`>>
    simp[SUM_TYPE_def]>>
    xsimpl)>>
  `∃ps. file_content fs f = SOME ps` by metis_tac[file_content_SOME]>>
  qmatch_goalsub_abbrev_tac`$POSTv Qval`>>
  xhandle`$POSTv Qval`>>
  xsimpl>>
  qunabbrev_tac`Qval`>>
  xlet`POSTv is. ARRAY_OF NUM lastv ls *
    STDIO (openFileFS f fs ReadMode 0) *
    INSTREAM_STR (nextFD fs) is ps (openFileFS f fs ReadMode 0)`
  >- (
    xapp_spec openInSetBufferSize_spec_str>>
    qexistsl_tac [`ARRAY_OF NUM lastv ls`,`ps`,`f`,`fs`]>>
    conj_tac
    >- (
      simp[]>>
      metis_tac[])>>
    xsimpl)>>
  qmatch_goalsub_abbrev_tac`STDIO fss`>>
  `hasFreeFD fss ∧ nextFD fss ≠ nextFD fs ∧ STD_streams fss ∧
    file_content fss c = SOME cs` by (
    drule_all two_free_fds_opened>>
    simp[Abbr`fss`,STD_streams_openFileFS])>>
  qabbrev_tac`fd = nextFD fs`>>
  xlet`POSTv posv. ARRAY_OF NUM lastv ls * READ fss fd is posv (0,ps)`
  >- (
    xref>>
    simp[READ_def]>>
    xsimpl>>
    rw[]>>
    qexists_tac`0`>>
    simp[]>>
    xsimpl)>>
  xlet`RES (SEP_EXISTS s. READ fss fd is posv s)
    (λw. &(UNIT_TYPE () w ∧ P))`
  >- (
    qmatch_goalsub_abbrev_tac`$POSTv Qval`>>
    xhandle`$POSTv Qval`>>
    xsimpl>>
    qunabbrev_tac`Qval`>>
    xlet`POSTv cis. SEP_EXISTS k.
      ARRAY_OF NUM lastv ls *
      STDIO (forwardFD (openFileFS c fss ReadMode 0) fd k) *
      HELD (openFileFS c fss ReadMode 0) k fd is posv (0,ps) *
      INSTREAM_STR (nextFD fss) cis cs
        (forwardFD (openFileFS c fss ReadMode 0) fd k)`
    >- (
      xapp_spec openIn_READ_spec>>
      qexistsl_tac [`ARRAY_OF NUM lastv ls`,`(0,ps)`,`posv`,`is`,`fss`,`fd`,
        `cs`,`c`]>>
      conj_tac
      >- (
        simp[]>>
        metis_tac[])>>
      xsimpl>>
      qx_genl_tac [`cis`,`k`]>>
      qexists_tac`k`>>
      xsimpl)>>
    qmatch_goalsub_abbrev_tac`STDIO (forwardFD fst fd k)`>>
    qabbrev_tac`cfd = nextFD fss`>>
    xlet`POSTv cposv. ARRAY_OF NUM lastv ls *
      READ2 fst fd is posv (0,ps) cfd cis cposv (0,cs)`
    >- (
      xref>>
      simp[READ2_snd,READ_def]>>
      xsimpl>>
      rw[]>>
      qexistsl_tac [`k`,`0`]>>
      simp[]>>
      xsimpl)>>
    xlet`RES (SEP_EXISTS s t. READ2 fst fd is posv s cfd cis cposv t)
      (λw. &(UNIT_TYPE () w ∧ P))`
    >- (
      xhandle`POSTve
        (λv. SEP_EXISTS s t w.
          READ2 fst fd is posv s cfd cis cposv t *
          &(SUM_TYPE STRING_TYPE $= (INR w) v ∧ UNIT_TYPE () w ∧ P))
        (λe. SEP_EXISTS s t.
          READ2 fst fd is posv s cfd cis cposv t * &Fail_exn e)`
      >- (
        xlet`POSTve
          (λw. SEP_EXISTS s t.
            READ2 fst fd is posv s cfd cis cposv t * &(UNIT_TYPE () w ∧ P))
          (λe. SEP_EXISTS s t.
            READ2 fst fd is posv s cfd cis cposv t * &Fail_exn e)`
        >- (
          xapp>>
          qexistsl_tac [`emp`,`(0,ps)`,`nv`,`ls`,`fst`,`fml`,`cfd`,`fd`,
            `cs`,`d`,`b`]>>
          conj_tac
          >- (
            simp[]>>
            metis_tac[])>>
          simp[]>>
          xsimpl)
        >- xsimpl>>
        xcon>>
        xsimpl>>
        simp[SUM_TYPE_def]>>
        qexistsl_tac [`s`,`t`]>>
        xsimpl)
      >- (
        xsimpl>>
        qx_genl_tac [`v`,`s`,`t`,`w`]>>
        strip_tac>>
        first_assum (irule_at Any)>>
        qexistsl_tac [`t`,`s`]>>
        simp[]>>
        xsimpl)>>
      qpat_x_assum`Fail_exn _`
        (qx_choosel_then [`msg`,`msgv`] strip_assume_tac o
          REWRITE_RULE [Fail_exn_def])>>
      xcases>>
      xcon>>
      xsimpl>>
      qexistsl_tac [`INL msg`,`s`,`t`]>>
      simp[SUM_TYPE_def]>>
      xsimpl)>>
    xlet`POSTv u. READ fss fd is posv s *
      (case r of INL err => emp | INR w => &(UNIT_TYPE () w ∧ P))`
    >- (
      xapp_spec closeIn_READ2_spec>>
      qmatch_goalsub_abbrev_tac`READ2 _ _ _ _ _ _ _ _ _ * Hr ==>> _`>>
      qexistsl_tac [`Hr`,`t`,`s`,`posv`,`is`,`fss`,`fd`,`cposv`,`c`]>>
      conj_tac
      >- metis_tac[]>>
      simp[]>>
      xsimpl)>>
    xvar>>
    xsimpl>>
    qexistsl_tac [`r`,`s`]>>
    simp[]>>
    xsimpl)>>
  xlet`POSTv u. STDIO fs *
    (case r of INL err => emp | INR w => &(UNIT_TYPE () w ∧ P))`
  >- (
    xapp_spec closeIn_READ1_spec>>
    simp[Abbr`fss`,Abbr`fd`]>>
    qmatch_goalsub_abbrev_tac`READ _ _ _ _ _ * Hr ==>> _`>>
    qexistsl_tac [`Hr`,`s`,`posv`,`fs`,`f`]>>
    fs[]>>
    xsimpl)>>
  xvar>>
  xsimpl>>
  qexists_tac`r`>>
  Cases_on`r`>>
  simp[]>>
  xsimpl
QED

(* == What the passes say about the files =================================== *)

(* The clauses that a run works with *)
Theorem get_pcnf_conv:
  get_pcnf fs f = SOME (nv,d,fml) ⇒
  data_vars nv d ⊆ count (nv + 1) ∧ 0 ∉ data_vars nv d ∧
  EVERY (λc. EVERY (λl. l ≠ 0 ∧ var_ilit l ≤ nv) (toList c))
    (conv_cfml fml) ∧
  ∀w. EVERY (satisfies_vcclause w) (conv_cfml fml) ⇔
    satisfies_cnf w (set fml)
Proof
  rw[get_pcnf_def,parse_pcnf_def]>>
  drule parse_pcnf_toks_bound>>
  drule parse_pcnf_toks_nz_var>>
  drule parse_pcnf_toks_nz_lit>>
  rw[]
  >- (
    fs[EVERY_MEM,conv_cfml_def,MEM_MAP,PULL_EXISTS,to_cclause_def]>>
    simp[toList_thm,MEM_MAP,PULL_EXISTS]>>
    rpt gen_tac>>
    strip_tac>>
    res_tac>>
    Cases>>
    strip_tac>>
    res_tac>>
    fs[to_ilit_def,var_ilit_def])>>
  simp[GSYM conv_cfml_sound]>>
  simp[satisfies_vcfml_def,satisfies_fml_gen_def,EVERY_MEM]
QED

Theorem forward_sem_intro:
  get_pcnf fs f = SOME (nv,d,fml) ∧ get_bdnnf fs c = SOME b ∧ b.nvars = nv ∧
  (∀w. EVERY (satisfies_vcclause w) (conv_cfml fml) ⇒
    shown_sat (data_vars nv d) w (bdnnf_dag b) b.root) ⇒
  forward_sem fs f c forward_msg
Proof
  rw[forward_sem_def,circuit_models_def,formula_models_def]>>
  drule get_pcnf_conv>>
  rw[]>>
  irule shown_sat_models>>
  simp[]
QED

Theorem backward_sem_intro:
  get_pcnf fs f = SOME (nv,d,fml) ∧ get_bdnnf fs c = SOME b ∧ b.nvars = nv ∧
  ddnnf (data_vars nv d) (bdnnf_dag b) b.root ∧
  (∀w. sat w (bdnnf_dag b) b.root ⇒
    EVERY (satisfies_vcclause w) (conv_cfml fml)) ⇒
  backward_sem fs f c (backward_msg (count_models nv d (circuit_models b)))
Proof
  rw[backward_sem_def,circuit_models_def,formula_models_def,SUBSET_DEF]>>
  metis_tac[get_pcnf_conv]
QED

Theorem full_sem_intro:
  forward_sem fs f c out ∧ backward_sem fs f c (backward_msg n) ⇒
  full_sem fs f c (count_msg n)
Proof
  strip_tac>>
  drule_all forward_backward_full>>
  rw[backward_msg_def]>>
  gvs[count_msg_def]
QED

(* == The three kinds of run ================================================ *)

(* A circuit that is always true needs no proof *)
Quote add_cakeml:
  fun run_forward nv d cs root top c p =
    if root = 1 then Inr ()
    else
      let val m = List.length cs in
        case read_proof_uses nv m top p of
          Inl err => Inl err
        | Inr (last,size) =>
          check_proof_files nv m d cs root top last size c p
      end
End

Theorem run_forward_spec:
  FILENAME c cv ∧ FILENAME f fv ∧ two_free_fds fs ∧
  NUM nv nvv ∧ OPTION_TYPE (LIST_TYPE NUM) d dv ∧
  LIST_TYPE vcclause_TYPE fml fmlv ∧
  data_vars nv d ⊆ count (nv + 1) ∧
  EVERY (λc. EVERY (λl. l ≠ 0 ∧ var_ilit l ≤ nv) (toList c)) fml ∧
  get_bdnnf fs c = SOME b ∧ b.nvars = nv ∧
  NUM b.root rootv ∧ NUM (LENGTH b.nodes + 2) topv
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"run_forward"(get_ml_prog_state()))
    [nvv; dv; fmlv; rootv; topv; cv; fv]
    (STDIO fs)
    (RES (STDIO fs) (λw.
      &(UNIT_TYPE () w ∧
        ∀w. EVERY (satisfies_vcclause w) fml ⇒
          shown_sat (data_vars nv d) w (bdnnf_dag b) b.root)))
Proof
  strip_tac>>
  xcf"run_forward"(get_ml_prog_state ())>>
  xlet_autop>>
  xif
  >- (
    xlet_autop>>
    xcon>>
    xsimpl>>
    qexists_tac`INR uv`>>
    simp[SUM_TYPE_def]>>
    xsimpl>>
    rw[]>>
    irule shown_sat_true>>
    gvs[get_bdnnf_def,AllCaseEqs()]>>
    metis_tac[parse_bdnnf_ok])>>
  xlet_autop>>
  xlet`RES (STDIO fs) (λw. SEP_EXISTS lastv ls sizev len.
      ARRAY_OF NUM lastv ls *
      &(w = Conv NONE [lastv; sizev] ∧ NUM len sizev))`
  >- (
    xapp>>
    qexistsl_tac [`emp`,`fs`]>>
    conj_tac
    >- metis_tac[two_free_fds_hasFreeFD]>>
    xsimpl>>
    qx_genl_tac [`v`,`r`]>>
    strip_tac>>
    qexists_tac`r`>>
    simp[]>>
    xsimpl)>>
  namedCases_on`r` ["err","w"]>>
  fs[SUM_TYPE_def]
  >- (
    xmatch>>
    xcon>>
    xsimpl>>
    qexists_tac`INL err`>>
    simp[SUM_TYPE_def]>>
    xsimpl)>>
  xpull>>
  gvs[]>>
  xmatch>>
  xapp>>
  qexistsl_tac [`emp`,`b.nvars`,`ls`,`fs`,`fml`,`d`,`b`]>>
  conj_tac
  >- (
    simp[]>>
    metis_tac[])>>
  xsimpl>>
  qx_genl_tac [`v`,`r`]>>
  strip_tac>>
  qexists_tac`r`>>
  Cases_on`r`>>
  simp[]>>
  xsimpl>>
  metis_tac[]
QED

(* The output of a run on formula file f, circuit file c and proof file p *)
Quote add_cakeml:
  fun check_files mode f c p =
    case read_formula f of
      Inl err => Inl err
    | Inr (nv,(d,cs)) =>
      case read_uses nv c of
        Inl err => Inl err
      | Inr (last,(root,top)) =>
        case mode of
          Forward =>
            (case run_forward nv d cs root top c p of
              Inl err => Inl err
            | Inr u => Inr forward_msg)
        | Backward =>
            (case run_backward nv d cs last root top c of
              Inl err => Inl err
            | Inr n => Inr (backward_msg n))
        | Full =>
            (case run_backward nv d cs last root top c of
              Inl err => Inl err
            | Inr n =>
              case run_forward nv d cs root top c p of
                Inl err => Inl err
              | Inr u => Inr (count_msg n))
End

(* What a run guarantees when it succeeds with output out *)
Definition mode_sem_def:
  mode_sem mode fs f c out =
  case mode of
    Full => full_sem fs f c out
  | Forward => forward_sem fs f c out
  | Backward => backward_sem fs f c out
End

Theorem check_files_spec:
  DDNNF_ARRAYFULLPROG_MODE_TYPE mode modev ∧
  STRING_TYPE f fv ∧ validArg f ∧ FILENAME c cv ∧ FILENAME q qv ∧
  two_free_fds fs
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"check_files"(get_ml_prog_state()))
    [modev; fv; cv; qv]
    (STDIO fs)
    (POSTv v. STDIO fs *
      &(∃r. SUM_TYPE STRING_TYPE STRING_TYPE r v ∧
        ∀out. r = INR out ⇒ mode_sem mode fs f c out))
Proof
  strip_tac>>
  xcf"check_files"(get_ml_prog_state ())>>
  drule two_free_fds_hasFreeFD>>
  strip_tac>>
  xlet`POSTv v. STDIO fs *
    &(∃r. SUM_TYPE STRING_TYPE
        (PAIR_TYPE NUM (PAIR_TYPE (OPTION_TYPE (LIST_TYPE NUM))
          (LIST_TYPE vcclause_TYPE))) r v ∧
      ∀nv d cs. r = INR (nv,d,cs) ⇒
        ∃fml. get_pcnf fs f = SOME (nv,d,fml) ∧ cs = conv_cfml fml)`
  >- (
    xapp>>
    fs[])>>
  namedCases_on`r` ["err","res"]>>
  fs[SUM_TYPE_def]
  >- (
    xmatch>>
    xcon>>
    xsimpl>>
    qexists_tac`INL err`>>
    simp[SUM_TYPE_def])>>
  PairCases_on`res`>>
  gvs[PAIR_TYPE_def]>>
  rename1`get_pcnf fs f = SOME (nv,d,fml)`>>
  rename1`NUM nv nvv`>>
  rename1`LIST_TYPE vcclause_TYPE (conv_cfml fml) fmlv`>>
  rename1`OPTION_TYPE _ d dv`>>
  drule get_pcnf_conv>>
  strip_tac>>
  xmatch>>
  xlet`RES (STDIO fs) (λw. SEP_EXISTS lastv ls rootv topv b.
    ARRAY_OF NUM lastv ls *
    &(w = Conv NONE [lastv; Conv NONE [rootv; topv]] ∧
      get_bdnnf fs c = SOME b ∧ b.nvars = nv ∧
      NUM b.root rootv ∧ NUM (LENGTH b.nodes + 2) topv))`
  >- (
    xapp>>
    qexistsl_tac [`emp`,`nv`,`fs`,`c`]>>
    simp[]>>
    xsimpl>>
    qx_genl_tac [`v`,`r`]>>
    strip_tac>>
    qexists_tac`r`>>
    Cases_on`r`>>
    simp[]>>
    xsimpl>>
    qx_genl_tac [`lastv`,`ls`,`rootv`,`topv`,`b`]>>
    strip_tac>>
    qexists_tac`ls`>>
    xsimpl)>>
  namedCases_on`r` ["err","w"]>>
  fs[SUM_TYPE_def]
  >- (
    xmatch>>
    xcon>>
    xsimpl>>
    qexists_tac`INL err`>>
    simp[SUM_TYPE_def])>>
  xpull>>
  qpat_x_assum`w = _` SUBST_ALL_TAC>>
  xmatch>>
  Cases_on`mode`>>
  fs[fetch "-" "DDNNF_ARRAYFULLPROG_MODE_TYPE_def",mode_sem_def]
  >~ [`forward_sem`]
  >- (
    xmatch>>
    xlet`RES (STDIO fs) (λw.
      &(UNIT_TYPE () w ∧
        ∀w. EVERY (satisfies_vcclause w) (conv_cfml fml) ⇒
          shown_sat (data_vars nv d) w (bdnnf_dag b) b.root))`
    >- (
      xapp>>
      qexistsl_tac [`ARRAY_OF NUM lastv ls`,`nv`,`fs`,`conv_cfml fml`,`d`,`b`]>>
      conj_tac
      >- (
        simp[]>>
        metis_tac[])>>
      xsimpl>>
      qx_genl_tac [`v`,`r`]>>
      strip_tac>>
      qexists_tac`r`>>
      Cases_on`r`>>
      simp[]>>
      xsimpl>>
      metis_tac[])>>
    namedCases_on`r` ["err","w"]>>
    fs[SUM_TYPE_def]
    >- (
      xmatch>>
      xcon>>
      xsimpl>>
      qexists_tac`INL err`>>
      simp[SUM_TYPE_def])>>
    xpull>>
    `forward_sem fs f c forward_msg` by metis_tac[forward_sem_intro]>>
    xmatch>>
    assume_tac (fetch "-" "forward_msg_v_thm")>>
    xcon>>
    xsimpl>>
    qexists_tac`INR forward_msg`>>
    simp[SUM_TYPE_def])
  >~ [`backward_sem`]
  >- (
    xmatch>>
    xlet`RES (STDIO fs) (λw.
      &(NUM (count_models nv d (circuit_models b)) w ∧
        ddnnf (data_vars nv d) (bdnnf_dag b) b.root ∧
        ∀w. sat w (bdnnf_dag b) b.root ⇒
          EVERY (satisfies_vcclause w) (conv_cfml fml)))`
    >- (
      xapp>>
      qexistsl_tac [`emp`,`nv`,`ls`,`fs`,`conv_cfml fml`,`d`,`b`]>>
      conj_tac
      >- (
        simp[]>>
        metis_tac[])>>
      xsimpl>>
      qx_genl_tac [`v`,`r`]>>
      strip_tac>>
      qexists_tac`r`>>
      Cases_on`r`>>
      simp[]>>
      xsimpl)>>
    namedCases_on`r` ["err","w"]>>
    fs[SUM_TYPE_def]
    >- (
      xmatch>>
      xcon>>
      xsimpl>>
      qexists_tac`INL err`>>
      simp[SUM_TYPE_def])>>
    xpull>>
    qabbrev_tac`n = count_models nv d (circuit_models b)`>>
    `backward_sem fs f c (backward_msg n)` by
      metis_tac[backward_sem_intro]>>
    xmatch>>
    xlet_autop>>
    xcon>>
    xsimpl>>
    qexists_tac`INR (backward_msg n)`>>
    simp[SUM_TYPE_def,Abbr`n`])
  >- (
    xmatch>>
    xlet`RES (STDIO fs) (λw.
      &(NUM (count_models nv d (circuit_models b)) w ∧
        ddnnf (data_vars nv d) (bdnnf_dag b) b.root ∧
        ∀w. sat w (bdnnf_dag b) b.root ⇒
          EVERY (satisfies_vcclause w) (conv_cfml fml)))`
    >- (
      xapp>>
      qexistsl_tac [`emp`,`nv`,`ls`,`fs`,`conv_cfml fml`,`d`,`b`]>>
      conj_tac
      >- (
        simp[]>>
        metis_tac[])>>
      xsimpl>>
      qx_genl_tac [`v`,`r`]>>
      strip_tac>>
      qexists_tac`r`>>
      Cases_on`r`>>
      simp[]>>
      xsimpl)>>
    namedCases_on`r` ["err","w"]>>
    fs[SUM_TYPE_def]
    >- (
      xmatch>>
      xcon>>
      xsimpl>>
      qexists_tac`INL err`>>
      simp[SUM_TYPE_def])>>
    xpull>>
    qabbrev_tac`n = count_models nv d (circuit_models b)`>>
    `backward_sem fs f c (backward_msg n)` by
      metis_tac[backward_sem_intro]>>
    xmatch>>
    xlet`RES (STDIO fs) (λw.
      &(UNIT_TYPE () w ∧
        ∀w. EVERY (satisfies_vcclause w) (conv_cfml fml) ⇒
          shown_sat (data_vars nv d) w (bdnnf_dag b) b.root))`
    >- (
      xapp>>
      qexistsl_tac [`emp`,`nv`,`fs`,`conv_cfml fml`,`d`,`b`]>>
      conj_tac
      >- (
        simp[]>>
        metis_tac[])>>
      xsimpl>>
      qx_genl_tac [`v`,`r`]>>
      strip_tac>>
      qexists_tac`r`>>
      Cases_on`r`>>
      simp[]>>
      xsimpl>>
      metis_tac[])>>
    namedCases_on`r` ["err","w"]>>
    fs[SUM_TYPE_def]
    >- (
      xmatch>>
      xcon>>
      xsimpl>>
      qexists_tac`INL err`>>
      simp[SUM_TYPE_def])>>
    xpull>>
    `forward_sem fs f c forward_msg` by metis_tac[forward_sem_intro]>>
    xmatch>>
    `full_sem fs f c (count_msg n)` by metis_tac[full_sem_intro]>>
    xlet_autop>>
    xcon>>
    xsimpl>>
    qexists_tac`INR (count_msg n)`>>
    simp[SUM_TYPE_def,Abbr`n`])
QED

Quote add_cakeml:
  fun print_check mode f c p =
    case check_files mode f c p of
      Inl err => TextIO.output TextIO.stdErr err
    | Inr s => TextIO.print s
End

Theorem print_check_spec:
  DDNNF_ARRAYFULLPROG_MODE_TYPE mode modev ∧
  STRING_TYPE f fv ∧ validArg f ∧ FILENAME c cv ∧ FILENAME q qv ∧
  two_free_fds fs
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"print_check"(get_ml_prog_state()))
    [modev; fv; cv; qv]
    (STDIO fs)
    (POSTv uv. &UNIT_TYPE () uv *
    SEP_EXISTS out err.
      STDIO (add_stdout (add_stderr fs err) out) *
      &(out ≠ «» ⇒ mode_sem mode fs f c out))
Proof
  strip_tac>>
  xcf"print_check"(get_ml_prog_state ())>>
  reverse (Cases_on `STD_streams fs`)
  >- (fs [STDIO_def]>>xpull)>>
  xlet`POSTv v. STDIO fs *
    &(∃r. SUM_TYPE STRING_TYPE STRING_TYPE r v ∧
      ∀out. r = INR out ⇒ mode_sem mode fs f c out)`
  >- (
    xapp>>
    metis_tac[])>>
  namedCases_on`r` ["err","out"]>>
  fs[SUM_TYPE_def]
  >- (
    xmatch>>
    xapp_spec output_stderr_spec>>
    xsimpl>>
    first_assum (irule_at Any)>>
    qexistsl_tac [`fs`,`emp`]>>
    xsimpl>>
    rw[]>>
    qexistsl_tac [`«»`,`err`]>>
    fs[STD_streams_add_stderr,STD_streams_stdout,add_stdo_nil]>>
    xsimpl)>>
  xmatch>>
  xapp_spec print_spec>>
  xsimpl>>
  qexistsl_tac [`emp`,`out`,`fs`]>>
  xsimpl>>
  rw[]>>
  qexistsl_tac [`out`,`«»`]>>
  simp[STD_streams_stderr,add_stdo_nil]>>
  xsimpl
QED

Quote add_cakeml:
  fun check_ddnnf u =
    case split_flags Full (CommandLine.arguments ()) of
      (Some Full, [f,c,p]) => print_check Full f c p
    | (Some Forward, [f,c,p]) => print_check Forward f c p
    | (Some Backward, [f,c]) => print_check Backward f c ""
    | _ => TextIO.output TextIO.stdErr (mk_usage_string usage_string)
End

Theorem split_flags_MEM:
  ∀as m r ps. split_flags m as = (r,ps) ⇒ ∀x. MEM x ps ⇒ MEM x as
Proof
  Induct>>
  rw[split_flags_def]>>
  every_case_tac>>
  gvs[]>>
  metis_tac[]
QED

Theorem check_ddnnf_spec:
   two_free_fds fs
   ⇒
   app (p:'ffi ffi_proj) ^(fetch_v"check_ddnnf"(get_ml_prog_state()))
     [Conv NONE []]
     (COMMANDLINE cl * STDIO fs)
     (POSTv uv. &UNIT_TYPE () uv *
     COMMANDLINE cl *
     SEP_EXISTS out err.
       STDIO (add_stdout (add_stderr fs err) out) *
       &(check_ddnnf_sem fs cl out))
Proof
  strip_tac>>
  xcf"check_ddnnf"(get_ml_prog_state())>>
  reverse (Cases_on `STD_streams fs`)
  >- (fs [STDIO_def]>>xpull)>>
  reverse (Cases_on`wfcl cl`)
  >- (fs[COMMANDLINE_def]>>xpull)>>
  ntac 3 xlet_autop>>
  `DDNNF_ARRAYFULLPROG_MODE_TYPE Full v` by simp[fetch "-" "DDNNF_ARRAYFULLPROG_MODE_TYPE_def"]>>
  xlet`POSTv v. COMMANDLINE cl * STDIO fs *
    &PAIR_TYPE (OPTION_TYPE DDNNF_ARRAYFULLPROG_MODE_TYPE) (LIST_TYPE STRING_TYPE)
      (split_flags Full (TL cl)) v`
  >- (
    xapp>>
    qexistsl_tac [`COMMANDLINE cl * STDIO fs`,`TL cl`,`Full`]>>
    simp[]>>
    xsimpl)>>
  simp[check_ddnnf_sem_def]>>
  namedCases_on`split_flags Full (TL cl)` ["mo args"]>>
  `∀a. MEM a args ⇒ validArg a` by (
    drule split_flags_MEM>>
    fs[wfcl_def,EVERY_MEM]>>
    metis_tac[MEM_TL])>>
  `args = [] ∨ (∃a1. args = [a1]) ∨ (∃a1 a2. args = [a1; a2]) ∨
   (∃a1 a2 a3. args = [a1; a2; a3]) ∨
   (∃a1 a2 a3 a4 rest. args = a1::a2::a3::a4::rest)` by (
    namedCases_on`args` ["","a1 t1"]>>simp[]>>
    namedCases_on`t1` ["","a2 t2"]>>simp[]>>
    namedCases_on`t2` ["","a3 t3"]>>simp[]>>
    namedCases_on`t3` ["","a4 t4"]>>simp[])>>
  `mo = NONE ∨ mo = SOME Full ∨ mo = SOME Forward ∨ mo = SOME Backward` by (
    namedCases_on`mo` ["","m"]>>simp[]>>
    Cases_on`m`>>simp[])>>
  gvs[PAIR_TYPE_def,LIST_TYPE_def,OPTION_TYPE_def,
    fetch "-" "DDNNF_ARRAYFULLPROG_MODE_TYPE_def"]>>
  xmatch
  >~ [`full_sem`]
  >- (
    xlet_autop>>
    xapp>>
    qexistsl_tac [`COMMANDLINE cl`,`Full`,`fs`,`a1`,`a2`]>>
    conj_tac
    >- (
      simp[FILENAME_def]>>
      fs[fetch "-" "DDNNF_ARRAYFULLPROG_MODE_TYPE_def",validArg_def]>>
      metis_tac[])>>
    simp[mode_sem_def]>>
    xsimpl>>
    qx_genl_tac [`u`,`out`,`err`]>>
    rpt strip_tac>>
    qexistsl_tac [`out`,`err`]>>
    simp[]>>
    xsimpl)
  >~ [`forward_sem`]
  >- (
    xlet_autop>>
    xapp>>
    qexistsl_tac [`COMMANDLINE cl`,`Forward`,`fs`,`a1`,`a2`]>>
    conj_tac
    >- (
      simp[FILENAME_def]>>
      fs[fetch "-" "DDNNF_ARRAYFULLPROG_MODE_TYPE_def",validArg_def]>>
      metis_tac[])>>
    simp[mode_sem_def]>>
    xsimpl>>
    qx_genl_tac [`u`,`out`,`err`]>>
    rpt strip_tac>>
    qexistsl_tac [`out`,`err`]>>
    simp[]>>
    xsimpl)
  >~ [`backward_sem`]
  >- (
    xlet_autop>>
    xapp>>
    qexistsl_tac [`COMMANDLINE cl`,`Backward`,`fs`,`a1`,`a2`]>>
    conj_tac
    >- (
      simp[FILENAME_def]>>
      fs[fetch "-" "DDNNF_ARRAYFULLPROG_MODE_TYPE_def",validArg_def]>>
      qexists_tac`«»`>>
      EVAL_TAC)>>
    simp[mode_sem_def]>>
    xsimpl>>
    qx_genl_tac [`u`,`out`,`err`]>>
    rpt strip_tac>>
    qexistsl_tac [`out`,`err`]>>
    simp[]>>
    xsimpl)>>
  assume_tac (theorem "usage_string_v_thm")>>
  xlet_autop>>
  xapp_spec output_stderr_spec>>
  xsimpl>>
  qexistsl_tac [`COMMANDLINE cl`,`mk_usage_string usage_string`,`fs`]>>
  simp[]>>
  xsimpl>>
  rw[]>>
  qexists_tac`mk_usage_string usage_string`>>
  fs[STD_streams_add_stderr,STD_streams_stdout,add_stdo_nil]>>
  xsimpl
QED

Theorem check_ddnnf_whole_prog_spec2:
   two_free_fds fs ⇒
   whole_prog_spec2 check_ddnnf_v cl fs NONE
     (λfs'. ∃out err.
        fs' = add_stdout (add_stderr fs err) out ∧
        check_ddnnf_sem fs cl out)
Proof
  rw[basis_ffiTheory.whole_prog_spec2_def]>>
  match_mp_tac (MP_CANON
    (DISCH_ALL (MATCH_MP app_wgframe (UNDISCH check_ddnnf_spec))))>>
  xsimpl>>
  qx_genl_tac [`v`,`out`,`err`]>>
  rpt strip_tac>>
  qexists_tac`add_stdout (add_stderr fs err) out`>>
  xsimpl>>
  qexistsl_tac [`out`,`err`]>>
  xsimpl>>
  simp[GSYM add_stdo_with_numchars,with_same_numchars]
QED

Theorem check_ddnnf_semantics =
  prove_sem_thm "check_ddnnf"
                "check_ddnnf_prog"
                check_ddnnf_whole_prog_spec2;
