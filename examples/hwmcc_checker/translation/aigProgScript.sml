(*
  Translates aig and xaig.
*)
Theory aigProg
Ancestors
  aig xaig basisProg
Libs
  preamble ml_translatorLib

val _ = translation_extends "basisProg";

val r = register_type “:('i, 'l) bvar”;
val r = register_type “:('a, 'i, 'l) var”;
val r = register_type “:('a, 'i, 'l) gty”;

val r = cml_trans aigTheory.not_def;

val r = cml_trans aigTheory.bvar_map_def;
val r = cml_trans aigTheory.var_map_def;
val r = cml_trans aigTheory.lit_map_def;

val r = cml_trans xaigTheory.gty_lits_def;
val r = cml_trans xaigTheory.gty_map_def;
val r = cml_trans xaigTheory.gate_map_def;
val r = cml_trans xaigTheory.aig_to_xaig_def;
