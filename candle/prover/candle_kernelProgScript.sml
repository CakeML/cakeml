(*
  Adds Candle specific functions to the kernel module from ml_hol_kernel_funsProg
*)
Theory candle_kernelProg
Libs
  preamble ml_translatorLib ml_monad_translatorLib ml_progLib
  basisFunctionsLib runtime_checkLib
Ancestors
  ml_hol_kernel_funsProg compute print_thm
  holPrune holPruneContext
  (* compute: *) compute_syntax compute_eval compute_pmatch
  runtime_check

val _ = m_translation_extends "ml_hol_kernel_funsProg"

val _ = (use_long_names := false);

val _ = ml_prog_update open_local_block;

val r = cml_trans ty_to_v_def;
val r = cml_trans term_to_v_def;
val r = cml_trans thm_to_v_def;
val r = cml_trans update_to_v_def;
val r = cml_trans is_binder_def;
val r = cml_trans infix_prec_def;
val r = cml_trans name_text_def;
val r = cml_trans paren_def;
val r = cml_trans infix_text_def;
val r = cml_trans term_to_text_def;
val r = cml_trans commas_def;
val r = cml_trans type_to_text_def;
val r = cml_trans type_decl_text_def;
val r = cml_trans type_params_def;
val r = cml_trans hyps_text_def;
val r = cml_trans thm_to_text_def;
val r = cml_trans is_def_def;
val r = cml_trans set_text_def;
val r = cml_trans update_to_text_def;
val r = cml_trans wrap_words_def;
val r = cml_trans wrap_def;
val r = cml_trans one_line_def;
val r = cml_trans comment_def;
val r = cml_trans thm_to_string_def;

val r = cml_trans type_deps_def;
val r = cml_trans term_deps_def;
val r = cml_trans update_deps_def;
val r = cml_trans introduces_def;
val r = cml_trans sequent_deps_def;
val r = cml_trans (prune_def |> REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO]);

val r = cml_trans simple_drop_def;
val r = cml_trans protected_count_def;
val r = cml_trans (eta_prop_def |> CONV_RULE (RAND_CONV EVAL));
val r = cml_trans (select_prop_def |> CONV_RULE (RAND_CONV EVAL));
val r = cml_trans (choice_basis_def |> CONV_RULE (RAND_CONV EVAL));
val r = cml_trans ground_type_def;
val r = cml_trans ground_term_def;
val r = cml_trans (supported_def |> REWRITE_RULE [holSyntaxTheory.equation_def]);
val r = cml_trans non_subtype_def;
val r = cml_trans before_subtypes_def;
val r = cml_trans (has_basis_def |> REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO]);
val r = cml_trans good_axioms_def;
val r = cml_trans (may_drop_def |> REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO]);
val r = cml_trans shrink_context_def;
val r = cml_trans prune_context_def;

val _ = ml_prog_update open_local_in_block;

Quote add_cakeml:
  val print_thm = fn th => case th of Sequent tms c =>
    let
      val ctxt = !the_context
      val str = thm_to_string (prune_context ctxt th) th
      val arr = Word8Array.array 0 (Word8.fromInt 0)
    in
      #(kernel_ffi) str arr
    end;
End
(* compute primitive *)

val _ = ml_prog_update open_local_block;

val r = cml_trans dest_num_PMATCH;
val r = cml_m_trans dest_numeral_PMATCH;
val r = cml_trans dest_numeral_opt_PMATCH;
val r = cml_trans list_dest_comb_def;
val r = cml_trans mapOption_def;
val r = cml_trans app_type_def;
val r = cml_trans_pre "dest_cexp_pre" dest_cexp_def;

Theorem dest_cexp_pre[local]:
  ∀x. dest_cexp_pre x
Proof
  ho_match_mp_tac dest_cexp_ind \\ rw []
  \\ once_rewrite_tac [fetch "-" "dest_cexp_pre_def"] \\ rw []
QED

val _ = update_precondition dest_cexp_pre;

val r = cml_m_trans option_def;
val r = cml_m_trans check_def;
val r = cml_trans SAFEMOD_def;
val r = cml_trans SAFEDIV_def;
val r = cml_trans num2bit_def;
val r = cml_trans compute_execTheory.cv2term_def

val r = compute_thms_def |> EVAL_RULE |> cml_trans;

val r = cml_m_trans dest_binary_PMATCH;

val r = assert_check [‘ths’] compute_init_def |> cml_trans;

val r = cml_m_trans check_var_def;

val _ = use_mem_intro := true;
val res = cml_trans_pre "check_cexp_closed_pre" check_cexp_closed_def;

Theorem check_cexp_closed_pre[local]:
  ∀bvs x. check_cexp_closed_pre bvs x
Proof
  ho_match_mp_tac (latest_ind ())
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "check_cexp_closed_pre_def"]
  \\ rpt strip_tac
  \\ fs [FORALL_PROD, GSYM ml_translatorTheory.MEMBER_INTRO]
  \\ qpat_x_assum ‘_ = _ ++ [x] ++ _’ (assume_tac o Q.AP_TERM ‘MEM x’)
  \\ gvs []
QED

val _ = check_cexp_closed_pre |> update_precondition;

val _ = use_mem_intro := false;

val r = cml_trans var_list_def;

val r = cml_trans const_list_def;
val r = cml_m_trans map_def;

val _ = use_mem_intro := true;
val r = cml_m_trans check_consts_def;
val r = cml_m_trans check_eqn_def;
val _ = use_mem_intro := false;

val r = cml_trans compute_default_clock; (* TODO _def *)
val r = cml_trans indexedListsTheory.findi_def
val r = cml_trans compute_execTheory.monop_fst_def
val r = cml_trans compute_execTheory.monop_snd_def
val r = cml_trans compute_execTheory.monop_ispair_def
val r = cml_trans compute_execTheory.monop_def
val r = cml_trans compute_execTheory.to_num_def
val r = cml_trans compute_execTheory.cv_T_def
val r = cml_trans compute_execTheory.cv_F_def
val r = cml_trans compute_execTheory.binop_add_def
val r = cml_trans (compute_execTheory.binop_sub_def |> REWRITE_RULE [GSYM ml_translatorTheory.sub_check_def]);
val r = cml_trans compute_execTheory.binop_mul_def
val r = cml_trans compute_execTheory.binop_div_def
val r = cml_trans compute_execTheory.binop_mod_def
val r = cml_trans compute_execTheory.binop_eq_def
val r = cml_trans compute_execTheory.binop_less_def
val r = cml_trans compute_execTheory.binop_def
val r = cml_trans compute_execTheory.to_ce_def
val r = cml_trans compute_execTheory.compile_to_ce_def
val r = cml_trans compute_execTheory.build_funs_def
val r = cml_trans compute_execTheory.env_lookup_def

val r = cml_m_trans compute_execTheory.get_code_def
val r = cml_m_trans compute_execTheory.exec_def

val _ = ml_prog_update open_local_in_block;

val r = assert_check [‘ths’,‘tm’] compute_add_def |> cml_m_trans;
val r = compute_def
        |> SIMP_RULE(srw_ss()) [combinTheory.C_DEF]
        |> assert_check [‘ths’,‘ceqs’,‘tm’]
        |> cml_m_trans;

val _ = ml_prog_update close_local_blocks;
val _ = ml_prog_update (close_module NONE);

(* extract the interesting theorem *)

val _ = Globals.max_print_depth := 10;

fun define_abbrev_conv name tm = let
  val def = define_abbrev true name tm
  in GSYM def |> SPEC_ALL end

Theorem candle_prog_thm =
  get_Decls_thm (get_ml_prog_state())
  |> CONV_RULE ((RATOR_CONV o RATOR_CONV o RAND_CONV)
                (EVAL THENC define_abbrev_conv "candle_code"))
  |> CONV_RULE ((RATOR_CONV o RAND_CONV)
                (EVAL THENC define_abbrev_conv "candle_init_env"))
  |> CONV_RULE ((RAND_CONV)
                (EVAL THENC define_abbrev_conv "candle_init_state"));

(* extract some other other theorems *)

Theorem EqualityType_TYPE_TYPE = EqualityType_rule [] “:type”;

Theorem EqualityType_TERM_TYPE = EqualityType_rule [] “:term”;

Theorem EqualityType_THM_TYPE = EqualityType_rule [] “:thm”;

Theorem EqualityType_UPDATE_TYPE = EqualityType_rule [] “:update”;
