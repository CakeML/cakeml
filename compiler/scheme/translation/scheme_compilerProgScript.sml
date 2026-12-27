(*
  Build a CakeML program implementing Scheme-to-Cake compiler
*)
Theory scheme_compilerProg
Ancestors
  basisProg scheme_ast scheme_parsing scheme_to_cake
  scheme_compiler
Libs
  preamble basis

val _ = translation_extends "basisProg";

(* parsing *)

val r = cml_trans (delimits_next_def |> SRULE [MEMBER_INTRO]);
val r = cml_trans (read_bool_def |> SRULE [MEMBER_INTRO]);
val r = cml_trans_pre "read_num_pre" read_num_def;
val r = cml_trans_pre "read_word_pre" read_word_def;
val r = cml_trans end_line_def;
val r = cml_trans_pre "lex_pre" (lex_def |> SRULE [MEMBER_INTRO]);
val r = cml_trans_pre "lexer_pre" lexer_def;
(*val r = cml_trans scheme_valuesTheory.list_def;*)
(*val r = cml_trans scheme_valuesTheory.name_def;*)
val r = cml_trans scheme_valuesTheory.head_def;
(*val r = cml_trans quote_def;*)
val r = cml_trans (IN_UNION |> SIMP_RULE bool_ss [SPECIFICATION]);
val list_to_set_pre_def =
  cml_trans_pre "list_to_set_pre" (INST_TYPE [beta |-> alpha] LIST_TO_SET_DEF);

Theorem list_to_set_pre[local]:
  ∀l x. list_to_set_pre l x
Proof
  Induct
  \\ once_rewrite_tac [list_to_set_pre_def]
  \\ gvs []
QED

val _ = list_to_set_pre |> update_precondition;

val r = cml_trans static_scope_def;
val r = cml_trans_pre "parse_pre" parse_def;
val r = cml_trans pair_to_list_def;
val r = cml_trans cons_formals_def;
val r = cml_trans_pre "cons_ast_pre cons_ast_list_pre cons_ast_bindings_pre" cons_ast_def;
val r = cml_trans EMPTY_DEF;
val r = cml_trans static_scope_check_def;
val r = cml_trans_pre "parse_to_ast_pre" parse_to_ast_def;

(* codegen *)

val r = cml_trans lit_to_ml_val_def;
val r = cml_trans cake_print_def;
val r = cml_trans cons_list_def;
val r = cml_trans proc_ml_def;
val r = cml_trans letpreinit_ml_def;
val r = cml_trans refunc_set_def;
val r = cml_trans letinit_ml_def;
val cps_transform_pre_def =
  cml_trans_pre ("cps_transform_pre cps_transform_app_pre " ^
                 "cps_transform_letinit_pre cps_transform_seq_pre")
    cps_transform_def;

Theorem cps_transform_pre[local]:
  (∀e k. cps_transform_pre e k) ∧
  (∀tfn ts es k. cps_transform_app_pre tfn ts es k) ∧
  (∀xts bs e k. cps_transform_letinit_pre xts bs e k) ∧
  (∀k es e. cps_transform_seq_pre k es e)
Proof
  ho_match_mp_tac cps_transform_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [cps_transform_pre_def]
  \\ rpt strip_tac
  \\ gvs []
  \\ ‘(λx. pair_CASE x Set) = UNCURRY Set’ by simp [FUN_EQ_THM, FORALL_PROD]
  \\ gvs []
QED

val _ = cps_transform_pre |> update_precondition;
val r = cml_trans compile_scheme_prog_def;
val r = cml_trans scheme_basis_types_def;
val r = cml_trans scheme_basis_def;
val r = cml_trans scheme_basis_list_def;
val r = cml_trans (scheme_basis_app_def |> CONV_RULE (RHS_CONV EVAL));
val r = cml_trans codegen_def;

(* top-level compiler *)

val r = cml_trans cake_prog_to_string_def;
val r = cml_trans cake_for_err_def;
val r = cml_trans_pre "compile_pre" compile_def;
val r = cml_trans_pre "main_function_pre" main_function_def;

(* main function *)

val _ = type_of “main_function” = “:mlstring -> mlstring”
        orelse failwith "The main_function has the wrong type.";

Quote main = cakeml:
  print (main_function (TextIO.inputAll (TextIO.openStdIn ())));
End

val prog =
  get_ml_prog_state ()
  |> ml_progLib.clean_state
  |> ml_progLib.remove_snocs
  |> ml_progLib.get_thm
  |> REWRITE_RULE [ml_progTheory.ML_code_def]
  |> concl |> rator |> rator |> rand
  |> (fn tm => “^tm ++ ^main”)
  |> EVAL |> concl |> rand;

Definition scheme_compiler_prog_def:
  scheme_compiler_prog = ^prog
End
