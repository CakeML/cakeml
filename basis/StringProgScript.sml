(*
  Module about the built-in string type.
*)
Theory StringProg
Ancestors
  ml_translator mlstring VectorProg
Libs
  preamble ml_translatorLib ml_progLib basisFunctionsLib

val _ = translation_extends "VectorProg";
val _ = ml_translatorLib.use_string_type false;

val _ = ml_prog_update (open_module "String");

val () = generate_sigs := true;

val _ = ml_prog_update (add_dec
  ``Dtabbrev NoLocs [] «string» (Atapp [] (Short «string»))`` I);

val _ = trans "<"  “mlstring_lt”;
val _ = trans "<=" “mlstring_le”;
val _ = trans ">"  “mlstring_gt”;
val _ = trans ">=" “mlstring_ge”;

val _ = ml_prog_update (open_module "Fast");
val _ = trans "<"  “fast_lt”;
val _ = trans "<=" “fast_le”;
val _ = trans ">"  “fast_gt”;
val _ = trans ">=" “fast_ge”;
val _ = next_ml_names := ["compare"];
val _ = cml_trans fast_compare_def;
val _ = ml_prog_update (close_module NONE);

val _ = trans "sub" mlstringSyntax.strsub_tm;
val _ = trans "scanEq" mlstringSyntax.scan_eq_tm;
val _ = trans "scanNeq" mlstringSyntax.scan_neq_tm;
val _ = trans "implode" mlstringSyntax.implode_tm;
val _ = trans "explode" mlstringSyntax.explode_tm;
val _ = trans "size" mlstringSyntax.strlen_tm;
val _ = trans "concat" mlstringSyntax.concat_tm;
val _ = trans "substring" mlstringSyntax.substring_tm;
val result = cml_trans strcat_def;
val _ = trans "^" mlstringSyntax.strcat_tm;
val _ = trans "=" “((=):mlstring -> mlstring -> bool)”;

val result = cml_trans_pre "extract_pre" extract_def;

val extract_pre_def = definition"extract_pre_def";
val extract_pre_thm = Q.prove(
  `!s i opt. extract_pre s i opt`,
  rw [extract_pre_def, arithmeticTheory.MIN_DEF] ) |> update_precondition

val _ = next_ml_names := ["concatWith"];
val result = cml_trans concatWith_def;

val _ = next_ml_names := ["str"];
val result = cml_trans chr_to_str_def;

val _ = ml_prog_update open_local_block;
val result = cml_trans_pre "translate_aux_pre" translate_aux_def;
val translate_aux_pre_def = theorem"translate_aux_pre_def";
val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["translate"];
val result = cml_trans_pre "translate_pre" translate_def;
val translate_pre_def = definition"translate_pre_def";

Theorem translate_aux_pre_thm[local]:
  !f s n len. n + len = strlen s ==> translate_aux_pre f s n len
Proof
  Induct_on `len` \\ rw[Once translate_aux_pre_def]
QED

val translate_pre_thm = Q.prove (
  `!f s. translate_pre f s`,
  rw [translate_pre_def, translate_aux_pre_thm] ) |> update_precondition

val _ = ml_prog_update open_local_block;
val r = cml_trans splitl_aux_def;
val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["split"];
val r = cml_trans splitl_def;

val _ = ml_prog_update open_local_block;

val res = cml_trans_pre "tokens_alt_aux_pre" tokens_alt_aux_def;

val tokens_alt_aux_pre_def = theorem"tokens_alt_aux_pre_def";

val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["tokens"];
val result = cml_trans_pre "tokens_pre" tokens_alt;
val tokens_pre_def = definition"tokens_pre_def";

Theorem tokens_alt_aux_pre_thm[local]:
  !f s i j k. i ≤ j ∧ j ≤ k ∧ k ≤ strlen s ⇒ tokens_alt_aux_pre f s i j k
Proof
  ho_match_mp_tac tokens_alt_aux_ind>>
  rw[]>>
  rw [Once tokens_alt_aux_pre_def]
QED

val tokens_pre_thm = Q.prove (
  `!f s. tokens_pre f s`,
  rw [tokens_pre_def, tokens_alt_aux_pre_thm] ) |> update_precondition

val _ = ml_prog_update open_local_block;

val result = cml_trans_pre "fields_alt_aux_pre" fields_alt_aux_def;
val fields_alt_aux_pre_def = theorem"fields_alt_aux_pre_def";

val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["fields"];
val result = cml_trans_pre "fields_pre" fields_alt;
val fields_pre_def = definition"fields_pre_def";

Theorem fields_alt_aux_pre_thm[local]:
  !f s i j k. i ≤ j ∧ j ≤ k ∧ k ≤ strlen s ⇒ fields_alt_aux_pre f s i j k
Proof
  ho_match_mp_tac fields_alt_aux_ind>>
  rw[]>>
  rw [Once fields_alt_aux_pre_def]
QED

val fields_pre_thm = Q.prove (
  `!f s. fields_pre f s`,
  rw [fields_pre_def, fields_alt_aux_pre_thm] ) |> update_precondition

val _ = next_ml_names := ["findi"];
val result = cml_trans str_findi_def;

val _ = ml_prog_update open_local_block;
val result = cml_trans_pre "isstringthere_aux_pre" isStringThere_aux_def;
val isStringThere_aux_pre_def = theorem"isstringthere_aux_pre_def";
val _ = ml_prog_update open_local_in_block;

Theorem isStringThere_aux_pre_thm[local]:
  !s1 s2 s1i s2i len.
     s1i + len ≤ strlen s1 ∧ s2i + len <= strlen s2 ==>
     isstringthere_aux_pre s1 s2 s1i s2i len
Proof
  Induct_on `len` \\ rw [Once isStringThere_aux_pre_def]
QED

val _ = next_ml_names := ["isSubstring"];
val result = cml_trans_pre "issubstring_aux_pre" isSubstring_aux_def;
val isSubstring_aux_pre_def = theorem"issubstring_aux_pre_def";
Theorem isSubstring_aux_pre_thm[local]:
  !s1 s2 lens1 n len.
    (lens1 = strlen s1) ∧ n + len + lens1 ≤ strlen s2 + 1 ==>
    issubstring_aux_pre s1 s2 lens1 n len
Proof
  Induct_on `len` >>
  rw [Once isSubstring_aux_pre_def] >>
  irule isStringThere_aux_pre_thm >> simp[]
QED

val _ = next_ml_names := ["isSubstring"];
val result = cml_trans_pre "issubstring_pre" isSubstring_def;
val isSubstring_pre_def = definition"issubstring_pre_def";
val isSubstring_pre_thm = Q.prove (
  `!s1 s2. issubstring_pre s1 s2`,
  rw [isSubstring_pre_def, isSubstring_aux_pre_thm]) |> update_precondition

val _ = next_ml_names := ["isSuffix"];
val result = cml_trans_pre "issuffix_pre" isSuffix_def;
val isSuffix_pre_def = definition"issuffix_pre_def";
val isSuffix_thm = Q.prove (
  `!s1 s2. issuffix_pre s1 s2`,
  rw[isSuffix_pre_def, isStringThere_aux_pre_thm] ) |> update_precondition

val _ = next_ml_names := ["isPrefix"];
val result = cml_trans_pre "isprefix_pre" isPrefix_def;
val isPrefix_pre_def = definition"isprefix_pre_def";
val isPrefix_thm = Q.prove (
  `!s1 s2. isprefix_pre s1 s2`,
  rw[isPrefix_pre_def, isStringThere_aux_pre_thm] ) |> update_precondition

val _ = next_ml_names := ["compare"];
val result = cml_trans compare_thm;

val _ = ml_prog_update open_local_block;
val result = cml_trans_pre "collate_aux_pre" collate_aux_def;
val collate_aux_pre_def = theorem"collate_aux_pre_def";
val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["collate"];
val result = cml_trans_pre "collate_pre" collate_def;
val collate_pre_def = definition"collate_pre_def";

Theorem collate_aux_pre_thm[local]:
  !f s1 s2 ord n len. (n + len =
    if strlen s1 < strlen s2
      then strlen s1
    else strlen s2) ==> collate_aux_pre f s1 s2 ord n len
Proof
  Induct_on `len` \\ rw [Once collate_aux_pre_def]
QED

val collate_pre_thm = Q.prove (
  `!f s1 s2. collate_pre f s1 s2`,
  rw [collate_pre_def, collate_aux_pre_thm] ) |> update_precondition

val _ = cml_trans char_escape_seq_def;
val _ = ml_prog_update open_local_block;
val _ = cml_trans char_escaped_def;
val _ = ml_prog_update open_local_in_block;
val _ = cml_trans escape_str_def;
val _ = cml_trans escape_char_def;

val _ = ml_prog_update close_local_blocks;
val _ = ml_prog_update (close_module NONE);
