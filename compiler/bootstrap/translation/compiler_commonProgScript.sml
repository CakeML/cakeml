(*
  Shared CakeML compiler translation for the native entry points.
*)
Theory compiler_commonProg[no_sig_docs]
Ancestors
  printingProg compiler compiler_common export ml_translator basis_ffi[qualified]
Libs
  preamble ml_translatorLib cfLib basis

val _ = temp_delsimps ["NORMEQ_CONV", "lift_disj_eq", "lift_imp_disj"]

val _ = translation_extends "printingProg";

val _ = ml_translatorLib.ml_prog_update (ml_progLib.open_module "compilerProg");
val _ = ml_translatorLib.use_sub_check true;

val _ = (ml_translatorLib.trace_timing_to
         := SOME "compiler_commonProg_translate_timing.txt")

val () = Globals.max_print_depth := 15;

val () = use_long_names := true;

val r = cml_trans presLangTheory.default_tap_config_def;


val r = backend_passesTheory.to_flat_all_def |> cml_trans;
val r = backend_passesTheory.to_clos_all_def |> cml_trans;
val r = backend_passesTheory.to_bvl_all_def |> cml_trans;
val r = backend_passesTheory.to_bvi_all_def |> cml_trans_pre "backend_passes_to_bvi_all_pre";

Theorem backend_passes_to_bvi_all_pre[local]:
  backend_passes_to_bvi_all_pre c p
Proof
  fs [fetch "-" "backend_passes_to_bvi_all_pre_def"]
  \\ rewrite_tac [GSYM LENGTH_NIL,bvl_inlineTheory.LENGTH_remove_ticks]
  \\ fs []
QED

val _ = update_precondition backend_passes_to_bvi_all_pre

val r = backend_passesTheory.to_data_all_def |> cml_trans;

val r = backend_passesTheory.to_word_all_def
          |> REWRITE_RULE [data_to_wordTheory.stubs_md_def,
                           data_to_wordTheory.stubs_def,APPEND] |> cml_trans;

val r = backend_passesTheory.to_stack_all_def |> cml_trans;

val r = backend_passesTheory.to_lab_all_def |> cml_trans;

val r = backendTheory.data_to_word_err_def
          |> REWRITE_RULE [GSYM backend_passesTheory.to_data_thm] |> cml_trans;

val r = backend_passesTheory.to_target_all_def |> cml_trans;

val r = backend_passesTheory.any_prog_lang_def |> cml_trans;
val r = backend_passesTheory.any_prog_has_funs_def |> cml_trans;
val r = backend_passesTheory.keep_pass_def
          |> REWRITE_RULE [MEMBER_INTRO] |> cml_trans;
val r = backend_passesTheory.explore_pp_def |> cml_trans;

val r = backend_passesTheory.compile_tap_def |> cml_trans;

val _ = r |> hyp |> null orelse
        failwith ("Unproved precondition in the translation of " ^
                  "backend_passesTheory.compile_tap_def.");

(* compilerTheory *)

val _ = cml_trans compilerTheory.ast_locs_to_string_def;
val _ = cml_trans compilerTheory.type_error_to_string_def;
val _ = cml_trans compiler_commonTheory.parse_error_to_string_def;
val _ = cml_trans compilerTheory.parse_cml_input_def;

val _ = cml_auto_trans_pre "sexp_string_impl_pre"
          sexp_implTheory.sexp_string_impl_def;

Theorem sexp_string_impl_pre[local]:
  ∀s k i acc. k ≤ i ∧ i ≤ strlen s ⇒ sexp_string_impl_pre s k i acc
Proof
  ho_match_mp_tac sexp_implTheory.sexp_string_impl_ind \\ rw []
  \\ simp [Once (fetch "-" "sexp_string_impl_pre_def")]
  \\ rw [] \\ gvs [lexerProgTheory.join_chunks_pre]
QED

val _ = cml_auto_trans_pre "parse_sexp_aux_pre"
          sexp_implTheory.parse_sexp_aux_def;

Theorem parse_sexp_aux_pre[local]:
  ∀s i xs st. parse_sexp_aux_pre s i xs st
Proof
  ho_match_mp_tac sexp_implTheory.parse_sexp_aux_ind \\ rw []
  \\ simp [Once (fetch "-" "parse_sexp_aux_pre_def")]
  \\ rw [] \\ gvs [sexp_string_impl_pre]
  \\ qspecl_then [‘not_symbol_end’,‘s’,‘i+1’] mp_tac
       lexer_implTheory.scan_while_strlen
  \\ qspecl_then [‘not_symbol_end’,‘s’,‘i+1’] mp_tac
       lexer_implTheory.scan_while_LESS_EQ
  \\ simp []
QED

val _ = update_precondition parse_sexp_aux_pre;

val _ = cml_trans sexp_implTheory.parse_sexp_impl_def;
val _ = cml_trans compilerTheory.parse_sexp_input_def;

val res = cml_trans compilerTheory.compile_def;

val res = cml_trans (primTypesTheory.prim_tenv_def
                       |> CONV_RULE (RAND_CONV EVAL));

(* top-level vals must not call functions (no_ptr_eq), so evaluate the
   projections from prim_tenv *)
val res = cml_trans (inferTheory.init_config_def
                     |> CONV_RULE (RAND_CONV EVAL));

val res = cml_trans error_to_str_def;

val res = cml_trans (parse_top_config_def |> SIMP_RULE (srw_ss()) []);

(* Leave the module now, so that key things are available in the toplevel
   namespace for main. *)
val _ = ml_translatorLib.ml_prog_update (ml_progLib.close_module NONE);

(* Rest of the translation *)

val res = format_compiler_result_def
            |> Q.GENL[`bytes`,`c`]
            |> Q.ISPECL[`bytes:word8 list`,`c:backend$config`]

            |> cml_trans;


val res = cml_trans compile_main_def;

val _ = res |> hyp |> null orelse
        failwith ("Unproved precondition in the translation of " ^
                  "compile_main_def.");

val res = cml_trans current_build_info_str_def
val res = cml_trans compilerTheory.help_string_def;

Definition nonzero_exit_code_for_error_msg_def:
  nonzero_exit_code_for_error_msg e =
  if compiler_common$is_error_msg e then
    (let a = empty_ffi «nonzero_exit» in
       ml_translator$force_out_of_memory_error ())
  else ()
End

val res = cml_trans nonzero_exit_code_for_error_msg_def;
