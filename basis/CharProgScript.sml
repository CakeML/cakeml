(*
  A module about the char type for the CakeML standard basis library.
*)
Theory CharProg
Ancestors
  RatProg mlstring
Libs
  preamble ml_translatorLib ml_progLib basisFunctionsLib

val _ = translation_extends "RatProg";

(* Char module -- translated *)

val _ = ml_prog_update (open_module "Char");

val () = generate_sigs := true;

val _ = ml_prog_update (add_dec
  ``Dtabbrev NoLocs [] «char» (Atapp [] (Short «char»))`` I);

val _ = trans "ord" stringSyntax.ord_tm;
val _ = trans "chr" stringSyntax.chr_tm;
val _ = trans "=" “(=):char->char->bool”;
val _ = trans "<" stringSyntax.char_lt_tm;
val _ = trans ">" stringSyntax.char_gt_tm;
val _ = trans "<=" stringSyntax.char_le_tm;
val _ = trans ">=" stringSyntax.char_ge_tm;

val _ = next_ml_names := ["isSpace"];
val res = cml_trans stringTheory.isSpace_def;
val _ = next_ml_names := ["isLower"];
val res = cml_trans stringTheory.isLower_def;
val _ = next_ml_names := ["isUpper"];
val res = cml_trans stringTheory.isUpper_def;
val _ = next_ml_names := ["isDigit"];
val res = cml_trans stringTheory.isDigit_def;
val _ = next_ml_names := ["isAlpha"];
val res = cml_trans stringTheory.isAlpha_def;
val _ = next_ml_names := ["isAlphaNum"];
val res = cml_trans stringTheory.isAlphaNum_def;

val _ = trans "fromByte" “mlstring$word8_to_char”;

Definition some_chars_vector_def:
  some_chars_vector = Vector (GENLIST (λn. SOME (CHR n)) 256)
End

Definition some_char_def:
  some_char c = regexp_compiler$sub some_chars_vector (ORD c)
End

Theorem some_char_thm:
  some_char c = SOME c
Proof
  Cases_on ‘c’
  \\ rewrite_tac [some_chars_vector_def,some_char_def,regexp_compilerTheory.sub_def]
  \\ full_simp_tac std_ss [ORD_CHR]
  \\ full_simp_tac std_ss [GSYM ORD_CHR]
  \\ full_simp_tac std_ss [EL_GENLIST]
QED

val _ = ml_prog_update open_local_block;

val res = cml_trans (EVAL “some_chars_vector”);

val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["some"];
val res = cml_trans_pre "some_char_pre" some_char_def;

Theorem some_char_pre_thm[local]:
  some_char_pre v = T
Proof
  fs [fetch "-" "some_char_pre_def"] \\ EVAL_TAC \\ fs [ORD_BOUND]
QED

val _ = update_precondition some_char_pre_thm;

val _ = ml_prog_update close_local_blocks;

Theorem contains_scanEq[local]:
  contains s c = (scan_eq 0 (strlen s) c s < strlen s)
Proof
  namedCases_on ‘s’ ["chars"]
  \\ simp [contains_thm,scan_eq_def]
  \\ Induct_on ‘chars’
  >- simp [SPLITP]
  \\ qx_gen_tac ‘head’
  \\ Cases_on ‘head = c’
  >- simp [Once SPLITP]
  \\ simp [Once SPLITP]
  \\ Cases_on ‘chars = []’ \\ simp []
QED

val _ = next_ml_names := ["contains"];
val res = cml_trans contains_scanEq;

val _ = ml_prog_update (close_module NONE);
