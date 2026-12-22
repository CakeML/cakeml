(*
  Produces a verified CakeML program that checks VIPR proofs
*)
Theory viprProg
Libs
  preamble basis cfLib basisFunctionsLib ml_sptreeLib
Ancestors
  basisProg vipr_checker milp basis_ffi

val _ = translation_extends "basisProg";

(* ----------------------------------------------------------------- *
    translation of definitions from background theories
 * ----------------------------------------------------------------- *)

val _ = ml_sptreeLib.translate_sptree_funs
  ["insert","lookup","toAList","mk_BS","mk_BN","map","toSortedAList"];
val r = cml_trans sptree_unionWithTheory.unionWith_def;

(* ----------------------------------------------------------------- *
    translation of definitions from milp
 * ----------------------------------------------------------------- *)

val r = cml_trans check_dom_def;
val r = cml_trans mk_sol_def;
val r = cml_trans do_op_def;
val r = cml_trans rSUM_def;
val r = cml_trans eval_real_term_def;
val r = cml_trans eval_lhs_eq;
val r = cml_trans satisfies_lc_def;
val r = cml_trans check_lcs_def;
val r = cml_trans check_sol_def;
val r = cml_trans absurdity_def;
val r = cml_trans dominates_def;
val r = cml_trans (check_last_def |> REWRITE_RULE [GSYM sub_check_def]);
val r = cml_trans get_obj_def;
val r = cml_trans le_inf_def;
val r = cml_trans inf_le_def;
val r = cml_trans check_rtp_bound_def;
val r = cml_trans build_fml_def;
val r = cml_trans (nub_def |> REWRITE_RULE [MEMBER_INTRO]);

val r = cml_trans id_not_in_def;
val r = cml_trans lookup_all_lhs_def;
val r = cml_trans slop_def;
val r = cml_trans compat_def;
val r = cml_trans add_r_def;
val r = cml_trans cmul_def;
val r = cml_trans add_def;

val r = cml_trans op_str_def;
val r = cml_trans print_coeff_var_def;
val r = cml_trans print_lc_def;
val r = cml_trans lin_comb_def;
val r = cml_trans do_lin_def;
val r = cml_trans int_valued_def;
val r = cml_trans round_lc_def;
val r = cml_trans lookup_2_def;
val r = cml_trans resolvable_aux_def;
val r = cml_trans resolvable_def;
val r = cml_trans delete_mem_def;
val r = cml_trans assum_err_def;
val r = cml_trans resolv_dom_err_def;
val r = cml_trans (unsplit_def |> REWRITE_RULE [MEMBER_INTRO]);
val r = cml_trans check_vipr_def;

(* ----------------------------------------------------------------- *
    translation of definitions from vipr_checker
 * ----------------------------------------------------------------- *)

val r = cml_trans empty_conf_def;
val r = cml_trans (is_white_space_def |> REWRITE_RULE [MEMBER_INTRO]);
val r = cml_trans tokens_spaces_def;
val r = cml_trans read_n_strings_def;
val r = cml_trans read_n_nums_def;
val r = cml_trans (str_to_real_def |> SIMP_RULE std_ss [MEM]);
val r = cml_trans read_num_def;
val r = cml_trans read_lin_def;
val r = cml_trans read_lin_term_simple_def;
val r = cml_trans read_lin_term_def;
val r = cml_trans read_linop_def;
val r = cml_trans read_real_def;
val r = cml_trans read_lc_def;
val r = cml_trans read_n_constraints_def;
val r = cml_trans read_n_solutions_def;
val r = cml_trans read_bound_def;
val r = cml_trans read_goal_def;
val r = cml_trans read_sol_def;
val r = cml_trans read_rtp_def;
val r = cml_trans read_con_def;
val r = cml_trans (read_obj_def |> SIMP_RULE std_ss [MEM]);
val r = cml_trans read_int_def;
val r = cml_trans read_problem_def;
val r = cml_trans read_end_def;
val r = cml_trans read_vipr_lin_aux_def;
val r = cml_trans read_vipr_lin_def;
val r = cml_trans read_vipr_def;
val r = cml_trans read_der_line_def;

val init_state_v_thm = cml_trans init_state_def;
val checker_step_v_thm = cml_trans (checker_step_def |> REWRITE_RULE [GSYM sub_check_def]);
val print_outcome_v_thm = cml_trans print_outcome_def;

(* ---- *)

Definition usage_message_def:
  usage_message = concat [«Usage:\n»;
                          «to read from stdin:   cake_vipr\n»;
                          «to read from a file:  cake_vipr FILE\n»]
End

val r = cml_trans (usage_message_def |> CONV_RULE (RAND_CONV EVAL));
val r = cml_trans oHD_def;

Quote add_cakeml:
  fun main u =
    let
      val cl = CommandLine.arguments ()
      val r = TextIO.foldLines #"\n" checker_step init_state (ohd cl)
    in print (print_outcome (Option.valOf r)) end
    handle e => TextIO.output TextIO.stdErr usage_message
End

val main_v_def = fetch "-" "main_v_def";

Theorem lines_of_gen_lines_of:
  lines_of_gen #"\n" xs =
  lines_of xs
Proof
  rw[lines_of_def,lines_of_gen_def,splitlines_at_def,splitlines_def,chr_to_str_def]
QED

Theorem main_spec_stdin:
   hasFreeFD fs ∧ stdin_content fs = SOME text ∧ LENGTH cl < 2
   ⇒
   app (p:'ffi ffi_proj) main_v
     [Conv NONE []]
     (STDIO fs * COMMANDLINE cl)
     (POSTv uv. &UNIT_TYPE () uv *
                STDIO (add_stdout (fastForwardFD fs 0) $
                         run_vipr (lines_of (implode text))) *
                COMMANDLINE cl)
Proof
  strip_tac
  \\ xcf_with_def main_v_def
  \\ reverse $ xhandle ‘(POSTv uv. &UNIT_TYPE () uv *
                STDIO (add_stdout (fastForwardFD fs 0) $
                         run_vipr (lines_of (implode text))) *
                COMMANDLINE cl)’
  >- xsimpl
  \\ xlet_auto >- (xcon \\ xsimpl)
  \\ reverse(Cases_on`wfcl cl`) >- (fs[COMMANDLINE_def] \\ xpull)
  \\ fs[wfcl_def]
  \\ xlet_auto >- xsimpl
  \\ xlet_auto >- xsimpl
  \\ assume_tac checker_step_v_thm
  \\ assume_tac init_state_v_thm
  \\ drule_at Any foldLines_NONE
  \\ disch_then $ drule_at $ Pos last
  \\ disch_then $ drule_at $ Any
  \\ rename [‘OPTION_TYPE STRING_TYPE (oHD (TL cl)) vvv’]
  \\ ‘OPTION_TYPE FILENAME NONE vvv’ by
    (Cases_on ‘cl’ \\ fs [] \\ Cases_on ‘t’ \\ fs [std_preludeTheory.OPTION_TYPE_def])
  \\ disch_then $ qspec_then ‘p’ mp_tac
  \\ disch_then $ drule_at $ Any
  \\ strip_tac
  \\ xlet ‘(POSTv retv.
             STDIO (fastForwardFD fs 0) * COMMANDLINE cl *
             &OPTION_TYPE VIPR_CHECKER_READER_STATE_TYPE
               (SOME
                  (foldl checker_step init_state (lines_of (implode text))))
               retv)’
  >- (
    xapp \\ xsimpl \\
    simp[lines_of_gen_lines_of]
  )
  \\ xlet_auto >- xsimpl
  \\ xlet_auto >- xsimpl
  \\ xapp
  \\ xsimpl
  \\ pop_assum $ irule_at $ Pos hd
  \\ fs [GSYM run_vipr_def]
  \\ qexists_tac ‘fastForwardFD fs 0’
  \\ xsimpl
QED

Definition filename_ok_def:
  filename_ok name ⇔
    ¬MEM #"\^@" (explode name) ∧ strlen name < 256 * 256
End

Theorem main_spec_file:
   hasFreeFD fs ∧ file_content fs (EL 1 cl) = SOME text ∧ 1 < LENGTH cl ∧
   filename_ok (EL 1 cl)
   ⇒
   app (p:'ffi ffi_proj) main_v
     [Conv NONE []]
     (STDIO fs * COMMANDLINE cl)
     (POSTv uv. &UNIT_TYPE () uv *
                STDIO (add_stdout fs $
                         run_vipr (lines_of (implode text))) *
                COMMANDLINE cl)
Proof
  strip_tac
  \\ xcf_with_def main_v_def
  \\ reverse $ xhandle ‘(POSTv uv. &UNIT_TYPE () uv *
                STDIO (add_stdout fs $
                         run_vipr (lines_of (implode text))) *
                COMMANDLINE cl)’
  >- xsimpl
  \\ xlet_auto >- (xcon \\ xsimpl)
  \\ reverse(Cases_on`wfcl cl`) >- (fs[COMMANDLINE_def] \\ xpull)
  \\ fs[wfcl_def]
  \\ xlet_auto >- xsimpl
  \\ xlet_auto >- xsimpl
  \\ assume_tac checker_step_v_thm
  \\ assume_tac init_state_v_thm
  \\ drule_at Any foldLines_SOME
  \\ disch_then (drule_at Any)
  \\ fs []
  \\ disch_then $ drule_at $ Pos last \\ fs []
  \\ rename [‘OPTION_TYPE STRING_TYPE (oHD (TL cl)) vvv’]
  \\ ‘OPTION_TYPE FILENAME (SOME (EL 1 cl)) vvv’ by
    (Cases_on ‘cl’ \\ fs [] \\ Cases_on ‘t’ \\ fs [std_preludeTheory.OPTION_TYPE_def]
     \\ fs [FILENAME_def,filename_ok_def])
  \\ disch_then (drule_at Any)
  \\ disch_then $ qspec_then ‘p’ mp_tac
  \\ strip_tac
  \\ xlet ‘(POSTv retv.
             STDIO fs * COMMANDLINE cl *
             &OPTION_TYPE VIPR_CHECKER_READER_STATE_TYPE
               (SOME
                  (foldl checker_step init_state (lines_of (implode text))))
               retv)’
  >- (
    xapp \\ xsimpl \\
    simp[lines_of_gen_lines_of]
  )
  \\ xlet_auto >- xsimpl
  \\ xlet_auto >- xsimpl
  \\ xapp
  \\ xsimpl
  \\ pop_assum $ irule_at $ Pos hd
  \\ fs [GSYM run_vipr_def]
  \\ qexists_tac ‘fs’
  \\ xsimpl
QED

Theorem vipr_stdin_whole_prog_spec:
   hasFreeFD fs ∧ stdin_content fs = SOME text ∧ LENGTH cl < 2 ⇒
   whole_prog_spec main_v cl fs NONE ((=) $ add_stdout (fastForwardFD fs 0) $
                                              run_vipr (lines_of (implode text)))
Proof
  rw[whole_prog_spec_def]
  \\ irule_at Any app_wgframe
  \\ irule_at Any main_spec_stdin
  \\ fs []
  \\ rpt $ first_assum $ irule_at Any
  \\ xsimpl
  \\ qexists_tac ‘(add_stdout (fastForwardFD fs 0)
               (run_vipr (lines_of (implode text))))’
  \\ gvs [] \\ xsimpl
  \\ gvs [GSYM add_stdo_with_numchars,with_same_numchars]
  \\ rpt (AP_THM_TAC ORELSE AP_TERM_TAC)
  \\ gvs [IO_fs_component_equality]
QED

Theorem vipr_file_whole_prog_spec:
   hasFreeFD fs ∧ file_content fs (EL 1 cl) = SOME text ∧ 1 < LENGTH cl ∧
   filename_ok (EL 1 cl) ⇒
   whole_prog_spec main_v cl fs NONE ((=) $ add_stdout fs $
                                              run_vipr (lines_of (implode text)))
Proof
  rw[whole_prog_spec_def]
  \\ irule_at Any app_wgframe
  \\ irule_at Any main_spec_file
  \\ fs []
  \\ rpt $ first_assum $ irule_at Any
  \\ xsimpl
  \\ qexists_tac ‘(add_stdout fs
               (run_vipr (lines_of (implode text))))’
  \\ gvs [] \\ xsimpl
  \\ gvs [GSYM add_stdo_with_numchars,with_same_numchars]
QED

Theorem vipr_sudin_or_file_whole_prog_spec:
   hasFreeFD fs ∧
   (if from_file then
      file_content fs (EL 1 cl) = SOME text ∧ 1 < LENGTH cl ∧ filename_ok (EL 1 cl)
    else stdin_content fs = SOME text ∧ LENGTH cl < 2)
  ⇒
   whole_prog_spec main_v cl fs NONE ((=) $ if from_file then
                                              (add_stdout fs $
                                                run_vipr (lines_of (implode text)))
                                            else
                                              (add_stdout (fastForwardFD fs 0) $
                                                 run_vipr (lines_of (implode text))))
Proof
  Cases_on ‘from_file’ \\ rewrite_tac [] \\ rpt strip_tac
  >- (drule_all vipr_file_whole_prog_spec \\ fs [])
  >- (drule_all vipr_stdin_whole_prog_spec \\ fs [])
QED

val sem_thm =
  prove_sem_thm "main" "vipr_prog" vipr_sudin_or_file_whole_prog_spec;

Theorem clean_up[local]:
  (b' ⇒ c) ⇒ ∀b. (b ⇒ b') ⇒ b ⇒ c
Proof
  fs []
QED

Theorem vipr_stdin_semantics =
  sem_thm
  |> Q.INST [‘from_file’|->‘F’]
  |> REWRITE_RULE []
  |> DISCH_ALL
  |> SIMP_RULE(srw_ss())[GSYM CONJ_ASSOC,AND_IMP_INTRO]
  |> MATCH_MP clean_up
  |> Q.SPEC ‘stdin_content fs = SOME text ∧ LENGTH cl < 2 ∧ wfcl cl ∧
             wfFS fs ∧ STD_streams fs ∧ hasFreeFD fs’
  |> CONV_RULE ((RATOR_CONV o RAND_CONV) (SIMP_CONV (srw_ss()) []))
  |> (fn th => MATCH_MP th TRUTH);

Theorem vipr_file_semantics =
  sem_thm
  |> Q.INST [‘from_file’|->‘T’]
  |> DISCH_ALL
  |> SIMP_RULE(srw_ss())[GSYM CONJ_ASSOC,AND_IMP_INTRO]
  |> MATCH_MP clean_up
  |> Q.SPEC ‘hasFreeFD fs ∧ file_content fs (EL 1 cl) = SOME text ∧ 1 < LENGTH cl ∧
             filename_ok (EL 1 cl) ∧ wfcl cl ∧ wfFS fs ∧ STD_streams fs’
  |> CONV_RULE ((RATOR_CONV o RAND_CONV) (SIMP_CONV (srw_ss()) []))
  |> (fn th => MATCH_MP th TRUTH);
