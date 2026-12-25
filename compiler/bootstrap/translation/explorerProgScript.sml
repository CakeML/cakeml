(*
  Translate the compiler explorer parts of the compiler.
*)
Theory explorerProg[no_sig_docs]
Ancestors
  decProg jsonLang displayLang presLang
Libs
  preamble ml_translatorLib

val _ = temp_delsimps ["NORMEQ_CONV"]

val _ = translation_extends "decProg";

val _ = ml_translatorLib.ml_prog_update (ml_progLib.open_module "explorerProg");
val _ = ml_translatorLib.use_sub_check true;

(* TODO: this is copied in many bootstrap translation files - should be in a lib? *)
fun def_of_const tm = let
  val res = dest_thy_const tm handle HOL_ERR _ =>
              failwith ("Unable to translate: " ^ term_to_string tm)
  val name = (#Name res)
  fun def_from_thy thy name =
    DB.fetch thy (name ^ "_pmatch") handle HOL_ERR _ =>
    DB.fetch thy (name ^ "_def") handle HOL_ERR _ =>
    DB.fetch thy (name ^ "_DEF") handle HOL_ERR _ =>
    DB.fetch thy name
  val def = def_from_thy "termination" name handle HOL_ERR _ =>
            def_from_thy (#Thy res) name handle HOL_ERR _ =>
            failwith ("Unable to find definition of " ^ name)
  val def = def |> CONV_RULE (DEPTH_CONV BETA_CONV)
  in def end

val _ = (find_def_for_const := def_of_const);

val res = cml_trans jsonLangTheory.num_to_hex_digit_def;

val res = cml_auto_trans jsonLangTheory.encode_str_def;
val res = cml_trans jsonLangTheory.concat_with_def;

val json_to_mlstring_pre_def =
  cml_trans_pre "json_to_mlstring_pre mem_to_string_pre" jsonLangTheory.json_to_mlstring_def;

Theorem json_to_mlstring_pre[local]:
  (∀obj. json_to_mlstring_pre obj) ∧ (∀n_obj. mem_to_string_pre n_obj)
Proof
  ho_match_mp_tac jsonLangTheory.json_to_mlstring_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [json_to_mlstring_pre_def]
  \\ rpt strip_tac
  \\ gvs []
QED

val _ = json_to_mlstring_pre |> update_precondition;

(* displayLang *)

val r = cml_trans displayLangTheory.display_to_str_tree_def;

(* presLang *)

val res = cml_trans presLangTheory.num_to_hex_def;
val res = cml_auto_trans presLangTheory.word_to_display_def;

val res = cml_auto_trans presLangTheory.source_to_strs_def;

val res = cml_auto_trans presLangTheory.flat_to_strs_def;
val res = cml_auto_trans presLangTheory.clos_op_to_display_def;

val r = cml_trans_pre "num_to_varn_aux_pre" presLangTheory.num_to_varn_aux_def

Theorem num_to_varn_aux_pre[local]:
  ∀n. num_to_varn_aux_pre n
Proof
  recInduct presLangTheory.num_to_varn_aux_ind
  \\ rw []
  \\ qmatch_goalsub_rename_tac `num_to_varn_aux_pre index`
  \\ rw [Once (fetch "-" "num_to_varn_aux_pre_def")]
  \\ `index MOD 26 < 26` by simp []
  \\ decide_tac
QED

val _ = update_precondition num_to_varn_aux_pre;

val r = cml_trans presLangTheory.num_to_varn_def

val r = presLangTheory.display_num_as_varn_def
          |> REWRITE_RULE [presLangTheory.string_imp_def]
          |> cml_trans;

val r = cml_auto_trans presLangTheory.data_prog_to_display_def;
val r = cml_trans presLangTheory.data_fun_to_display_def;
val r = cml_auto_trans presLangTheory.data_to_strs_def;

val r = cml_trans presLangTheory.bvl_to_display_def;
val r = cml_trans presLangTheory.bvl_fun_to_display_def;
val r = cml_trans presLangTheory.bvl_to_strs_def;

val r = cml_trans presLangTheory.bvi_to_display_def;
val r = cml_trans presLangTheory.bvi_fun_to_display_def;
val r = cml_trans presLangTheory.bvi_to_strs_def;

Theorem string_imp_thm[local]:
  string_imp = λs. String s
Proof
  fs [FUN_EQ_THM,presLangTheory.string_imp_def]
QED

val r = presLangTheory.clos_to_display_def
          |> REWRITE_RULE [string_imp_thm]
          |> cml_auto_trans

val r = cml_trans presLangTheory.clos_dec_to_display_def;
val r = cml_auto_trans presLangTheory.clos_to_strs_def;

val _ = ml_translatorLib.ml_prog_update (ml_progLib.close_module NONE);

val _ = (ml_translatorLib.clean_on_exit := true);
