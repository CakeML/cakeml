(*
  Translation of the counting statement parser, checker and encoder,
  and reading a counting statement from a file
*)
Theory count_stmtProg
Ancestors
  graphProg count_stmt count_stmt_enc pb_misc mergesort result_monad
  combinatorics
Libs
  preamble basis

val _ = translation_extends "graphProg";

(* Generic helpers *)
val res = cml_trans result_monadTheory.bind_def;
val res = cml_trans result_monadTheory.result_mmap_def;
val res = cml_trans OPT_MMAP_def;
val res = cml_trans sortingTheory.SORTED_DEF;
val res = cml_trans combinatoricsTheory.PROD;

Theorem merge_eq:
  merge R l1 l2 = REVERSE (merge_tail F R l1 l2 [])
Proof
  simp[merge_tail_correct1]
QED

val res = cml_trans mergesortTheory.merge_tail_def;
val res = cml_trans merge_eq;
val res = cml_trans bal_round_def;
val res = cml_trans bal_def;

val res = cml_trans (alistTheory.alist_to_fmap_def
  |> REWRITE_RULE [GSYM fmap_update_def] |> INST_TYPE [alpha |-> “:num”]);
val res = cml_trans (flookup_default_def |> INST_TYPE [beta |-> “:num”]);

(* Parser and checker *)
val res = cml_trans sexp_num_def;
val res = cml_trans sexp_nums_def;
val res = cml_trans sexp_pair_def;
val res = cml_trans sexp_node_kind_def;
val res = cml_trans sexp_node_def;

val res = cml_trans falling_def;
val res = cml_trans vals_bound_def;
val res = cml_trans node_scope_def;
val res = cml_trans (check_nodes_def |> REWRITE_RULE [GSYM fmap_update_def]);
val res = cml_trans check_cstmt_def;
val res = cml_trans sexp_cstmt_def;
val res = cml_trans parse_cstmt_def;

(* Encoder *)
val res = cml_trans clause_def;
val res = cml_trans at_most_one_def;
val res = cml_trans exactly_one_def;
val res = cml_trans yvars_def;
val res = cml_trans or_tags_def;
val res = cml_trans tvars_def;
val res = cml_trans cube_rows_def;
val res = cml_trans or_rows_def;
val res = cml_trans distinct_rows_def;
val res = cml_trans node_rows_def;
val res = cml_trans activation_rows_def;
val res = cml_trans (add_sel_def |> REWRITE_RULE [GSYM fmap_update_def]);
val res = cml_trans and_sels_def;
val res = cml_trans or_sels_def;
val res = cml_trans child_sels_def;
val res = cml_trans encode_nodes_def;
val res = cml_trans domain_rows_def;
val res = cml_trans encode_cstmt_def;
val res = cml_trans cstmt_pres_def;
val res = cml_trans format_var_def;
val res = cml_trans full_encode_cstmt_def;

(* Reading a counting statement file *)
Definition get_cstmt_def:
  get_cstmt fs f =
  case file_content fs f of
    SOME s =>
    (case parse_cstmt (implode s) of
      INL _ => NONE
    | INR x => SOME x)
  | NONE => NONE
End

Quote add_cakeml:
  fun parse_stmt_file f =
    case TextIO.inputAllFrom (Some f) of
      None => Inl (notfound_string f)
    | Some l => parse_cstmt l
End

Overload "cstmt_res_TYPE" = ``
  PAIR_TYPE NUM
    (PAIR_TYPE (FMAP_TYPE num_cmp NUM NUM)
      (PAIR_TYPE
        (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM (COUNT_STMT_NODE_TYPE NUM NUM NUM))))
        (PAIR_TYPE NUM NUM)))``

Theorem parse_stmt_file_spec:
  STRING_TYPE f fv ∧
  validArg f ∧
  hasFreeFD fs
  ⇒
  app (p:'ffi ffi_proj) ^(fetch_v"parse_stmt_file"(get_ml_prog_state()))
    [fv]
    (STDIO fs)
    (POSTv v.
    STDIO fs *
    & ∃res.
       SUM_TYPE STRING_TYPE cstmt_res_TYPE res v ∧
       case res of
        INL err =>
          get_cstmt fs f = NONE
      | INR x =>
          get_cstmt fs f = SOME x)
Proof
  rw[]>>
  xcf"parse_stmt_file"(get_ml_prog_state())>>
  reverse (Cases_on `STD_streams fs`)
  >- (fs [TextIOProofTheory.STDIO_def] \\ xpull) >>
  reverse (Cases_on`consistentFS fs`)
  >- (fs [STDIO_def,IOFS_def,wfFS_def,consistentFS_def] \\ xpull \\ metis_tac[]) >>
  xlet_autop>>
  xlet `POSTv sv.
             &OPTION_TYPE STRING_TYPE
               (OPTION_BIND (file_content fs f) (SOME ∘ implode)) sv *
             STDIO fs`
  >- (
    xapp_spec inputAllFrom_SOME_spec>>
    fs[OPTION_TYPE_def,FILENAME_def,validArg_def])>>
  Cases_on`file_content fs f`>>
  gvs[OPTION_TYPE_def]>>
  xmatch
  >- (
    xlet_autop>>
    xcon>>xsimpl>>
    qexists_tac`INL (notfound_string f)`>>
    simp[SUM_TYPE_def,get_cstmt_def]>>
    gvs[file_content_def,inFS_fname_def,AllCaseEqs()]>>
    gvs[consistentFS_def]>>
    metis_tac[ALOOKUP_NONE])>>
  xapp>>
  xsimpl>>
  first_x_assum $ irule_at Any>>
  rw[]>>
  first_x_assum $ irule_at Any>>
  simp[get_cstmt_def]>>
  TOP_CASE_TAC>>simp[]
QED
