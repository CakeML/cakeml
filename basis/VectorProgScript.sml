(*
  Module about the built-in 'a vector.
*)
Theory VectorProg
Libs
  preamble ml_translatorLib ml_progLib basisFunctionsLib
Ancestors
  ast[qualified] regexp_compiler[qualified] ml_translator
  ListProg mlvector

val _ = translation_extends "ListProg";

val _ = ml_prog_update (open_module "Vector");

val () = generate_sigs := true;

val _ = ml_prog_update (add_dec
  ``Dtabbrev NoLocs [«'a»] «vector» (Atapp [Atvar «'a»] (Short «vector»))`` I);

val _ = trans "fromList" ``regexp_compiler$Vector``;
val _ = trans "length" ``regexp_compiler$length``;
val _ = trans "sub" ``regexp_compiler$sub``;
val _ = trans "subvector" ``mlvector$subvector``;

val _ = next_ml_names := ["tabulate"];
val result = cml_trans tabulate_def;

val _ = ml_prog_update open_local_block;
val result = cml_trans toList_aux_def;
val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["toList"];
val result = cml_trans toList_def;

val _ = next_ml_names := ["update"];
val result = cml_trans update_def;

val _ = next_ml_names := ["concat"];
val result = cml_trans concat_def;

val _ = next_ml_names := ["map"];
val result = cml_trans map_def;
val _ = next_ml_names := ["mapi"];
val result = cml_trans mapi_def;

val _ = ml_prog_update open_local_block;
val result = cml_trans_pre "foldli_aux_pre" foldli_aux_def;
val foldli_aux_pre_def = theorem"foldli_aux_pre_def"
val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["foldli"];
val result = cml_trans_pre "foldli_pre" foldli_def;
val foldli_pre_def = definition"foldli_pre_def";

Theorem foldli_aux_pre_thm[local]:
  !f e vec n len. n + len = length vec ==> foldli_aux_pre f e vec n len
Proof
  Induct_on`len` \\ rw[Once foldli_aux_pre_def]
QED

val foldli_pre_thm = Q.prove(
  `foldli_pre f e vec`,
  rw[foldli_pre_def,foldli_aux_pre_thm]) |> update_precondition;

val _ = ml_prog_update open_local_block;
val result = cml_trans_pre "foldl_aux_pre" foldl_aux_def;
val foldl_aux_pre_def = theorem"foldl_aux_pre_def"
val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["foldl"];
val result = cml_trans_pre "foldl_pre" foldl_def;
val foldl_pre_def = definition"foldl_pre_def";

Theorem foldl_aux_pre_thm[local]:
  !f e vec n len. n + len = length vec ==> foldl_aux_pre f e vec n len
Proof
  Induct_on `len` \\ rw [Once foldl_aux_pre_def]
QED

val foldl_pre_thm = Q.prove(
  `!f e vec. foldl_pre f e vec`,
  rw [foldl_pre_def, foldl_aux_pre_thm]) |> update_precondition;

val _ = ml_prog_update open_local_block;
val result = cml_trans_pre "foldri_aux_pre" foldri_aux_def;
val foldri_aux_pre_def = theorem"foldri_aux_pre_def";
val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["foldri"];
val result = cml_trans_pre "foldri_pre" foldri_def;
val foldri_pre_def = definition"foldri_pre_def";

Theorem foldri_aux_pre_thm[local]:
  !f e vec len. len <= length vec ==> foldri_aux_pre f e vec len
Proof
  Induct_on `len` \\ rw [Once foldri_aux_pre_def]
QED

val foldri_pre_thm = Q.prove(
  `!f e vec. foldri_pre f e vec`,
  rw [foldri_pre_def, foldri_aux_pre_thm] ) |> update_precondition

val _ = ml_prog_update open_local_block;
val result = cml_trans_pre "foldr_aux_pre" foldr_aux_def;
val foldr_aux_pre_def = theorem"foldr_aux_pre_def";
val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["foldr"];
val result = cml_trans_pre "foldr_pre" foldr_def;
val foldr_pre_def = definition"foldr_pre_def";

Theorem foldr_aux_pre_thm[local]:
  !f e vec len. len <= length vec ==> foldr_aux_pre f e vec len
Proof
  Induct_on `len` \\ rw[Once foldr_aux_pre_def]
QED

val foldr_pre_thm = Q.prove(
  `!f e vec. foldr_pre f e vec`,
  rw [foldr_pre_def, foldr_aux_pre_thm] ) |> update_precondition

val _ = ml_prog_update open_local_block;
val result = cml_trans_pre "findi_aux_pre" findi_aux_def;
val findi_aux_pre_def = theorem"findi_aux_pre_def"
val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["findi"];
val result = cml_trans_pre "findi_pre" findi_def;
val findi_pre_def = definition"findi_pre_def"

Theorem findi_aux_pre_thm[local]:
  !f vec n len. n + len = length vec ==> findi_aux_pre f vec n len
Proof
  Induct_on `len` \\ rw [Once findi_aux_pre_def]
QED

val findi_pre_thm = Q.prove (
  `!f vec. findi_pre f vec`,
  rw [findi_pre_def, findi_aux_pre_thm] ) |> update_precondition

val _ = ml_prog_update open_local_block;
val result = cml_trans_pre "find_aux_pre" find_aux_def;
val find_aux_pre_def = theorem"find_aux_pre_def"
val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["find"];
val result = cml_trans_pre "find_pre" find_def;
val find_pre_def = definition"find_pre_def"

Theorem find_aux_pre_thm[local]:
  !f vec n len. n + len = length vec ==> find_aux_pre f vec n len
Proof
  Induct_on `len` \\ rw [Once find_aux_pre_def]
QED

val find_pre_thm = Q.prove (
  `!f vec. find_pre f vec`,
  rw [find_pre_def, find_aux_pre_thm]) |> update_precondition

val _ = ml_prog_update open_local_block;
val result = cml_trans_pre "exists_aux_pre" exists_aux_def;
val exists_aux_pre_def = theorem"exists_aux_pre_def";
val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["exists"];
val result = cml_trans_pre "exists_pre" exists_def;
val exists_pre_def = definition"exists_pre_def";

Theorem exists_aux_pre_thm[local]:
  !f vec n len. n + len = length vec ==> exists_aux_pre f vec n len
Proof
  Induct_on `len` \\ rw [Once exists_aux_pre_def]
QED

val exists_pre_thm = Q.prove (
  `!f vec. exists_pre f vec`,
  rw [exists_pre_def, exists_aux_pre_thm]) |> update_precondition

val _ = ml_prog_update open_local_block;
val result = cml_trans_pre "all_aux_pre" all_aux_def;
val all_aux_pre_def = theorem"all_aux_pre_def";
val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["all"];
val result = cml_trans_pre "all_pre" all_def;
val all_pre_def = definition"all_pre_def";

Theorem all_aux_pre_thm[local]:
  !f vec n len. n + len = length vec ==> all_aux_pre f vec n len
Proof
  Induct_on `len` \\ rw[Once all_aux_pre_def]
QED

val all_pre_thm = Q.prove (
  `!f vec. all_pre f vec`,
  rw [all_pre_def, all_aux_pre_thm]) |> update_precondition

val _ = ml_prog_update open_local_block;
val result = cml_trans_pre "collate_aux_pre" collate_aux_def;
val collate_aux_pre_def = theorem"collate_aux_pre_def";
val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["collate"];
val result = cml_trans_pre "collate_pre" collate_def;
val collate_pre_def = definition"collate_pre_def";

Theorem collate_aux_pre_thm[local]:
  !f vec1 vec2 n ord len. n + len =
    (if length vec1 < length vec2
      then length vec1
    else length vec2) ==>
        collate_aux_pre f vec1 vec2 n ord len
Proof
  Induct_on `len` \\ rw[Once collate_aux_pre_def]
QED

val collate_pre_thm = Q.prove (
  `!f vec1 vec2. collate_pre f vec1 vec2`,
  rw[collate_pre_def, collate_aux_pre_thm] ) |> update_precondition

val _ = ml_prog_update close_local_blocks;
val _ = ml_prog_update (close_module NONE);
