(*
  Module about the option type.
*)
Theory OptionProg
Libs
  preamble ml_translatorLib ml_progLib
Ancestors
  RuntimeProg mloption

val _ = translation_extends "RuntimeProg"

val _ = ml_prog_update (open_module "Option");

val _ = ml_prog_update (add_dec
  ``Dtabbrev NoLocs [«'a»] «option» (Atapp [Atvar «'a»] (Short «option»))`` I);

val () = next_ml_names := ["getOpt"];
val result = cml_trans getOpt_def;

val () = next_ml_names := ["isSome"];
val result = cml_trans IS_SOME_DEF;

val result = next_ml_names := ["valOf"];
val result = cml_trans_pre "the_pre" THE_DEF;
val the_pre_def = Q.prove(
  `the_pre = IS_SOME`,
  FULL_SIMP_TAC std_ss [FUN_EQ_THM] THEN Cases
  THEN FULL_SIMP_TAC (srw_ss()) [fetch "-" "the_pre_def"])
  |> update_precondition;

val result = next_ml_names := ["join"];
val result = cml_trans OPTION_JOIN_DEF;

val result = next_ml_names := ["map"];
val result = cml_trans_ho_pre "option_map_pre" OPTION_MAP_DEF;

Theorem option_map_pre_thm:
  option_map_pre f_pre f x <=> !y. x = SOME y ==> f_pre y
Proof
  Cases_on `x` \\ simp [fetch "-" "option_map_pre_def"]
QED

val _ = update_precondition option_map_pre_thm;

val () = next_ml_names := ["mapPartial"];
val result = cml_trans (OPTION_BIND_def |> REWRITE_RULE[GSYM mapPartial_def]);

val result = cml_trans compose_def;

val () = next_ml_names := ["composePartial"];
val result = cml_trans composePartial_def;

val () = next_ml_names := ["isNone"];
val res = cml_trans IS_NONE_DEF;

val () = next_ml_names := ["map2"];
val res = cml_trans OPTION_MAP2_DEF;

val () = next_ml_names := ["compare"];
val res = cml_trans mloptionTheory.compare_def;

val () = next_ml_names := ["filter"];
val res = cml_trans mloptionTheory.filter_def;

val _ = ml_prog_update (close_module NONE);
