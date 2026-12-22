(*
  Encoding program for simple decompression
*)
Theory decompressionProg
Ancestors
  misc set_sep list lispProg arithmetic numposrep compression
  (* for parsing: *) parsing source_values
Libs
  preamble basis

val _ = translation_extends "lispProg";

val _ = HOLFlags.set_bflag (Parse.show_assums, true);

val res = cml_trans_pre "take_pre" TAKE;
val res = cml_trans_pre "drop_pre" DROP;
val res = cml_trans LENGTH;

val res = cml_trans ml_translatorTheory.MEMBER_def;
val res = cml_trans (nub_def |> REWRITE_RULE [MEMBER_INTRO]);
val res = cml_trans FLAT;
val res = cml_trans SNOC;
val res = cml_trans GENLIST;
val res = cml_trans DIV2_def;
val res = cml_trans LOG2_def;
val res = cml_trans_pre "pad_left_pre" PAD_LEFT;
val res = cml_trans_pre "n2l_pre" n2l_def;
val res = cml_trans_pre "n2s_pre" n2s_def;
val res = cml_trans_pre "hex_pre" HEX_def;
val res = cml_trans_pre "num_to_bin_string_pre" num_to_bin_string_def;
val res = cml_trans PART_DEF;
val res = cml_trans PARTITION_DEF;
val res = cml_trans QSORT_DEF;
val res = cml_trans ZIP_def;
val res = cml_trans IS_PREFIX;

val res = cml_trans find_match_def;
val res = cml_trans_pre "tab_sub_pre" tab_sub_def;
val res = cml_trans (base_keys_def |> CONV_RULE (RAND_CONV eval));
val res = cml_trans_pre "extract_fixed_substrings_pre" extract_fixed_substrings_def;
val res = cml_trans_pre "extract_substrings_n_pre" extract_substrings_n;
val res = cml_trans_pre "extract_keys_pre" extract_keys_def;
val res = cml_trans_pre "gen_fix_codes_pre" gen_fix_codes;
val res = cml_trans_pre "create_fixed_dict_pre" create_fixed_dict_def;
val res = cml_trans (lorem_dict_def |> CONV_RULE (RHS_CONV EVAL));
val res = cml_trans FLIP_ALIST_def;

val res = cml_trans_pre "decompress_pre" decompress_def;
val res = cml_trans_pre "decompress_main_pre" decompress_main_def;

Definition main_function_def:
  main_function (s:mlstring) = List [implode (decompress_main (explode s))]
End

val res = cml_trans_pre "main_function_pre" main_function_def;

val _ = type_of “main_function” = “:mlstring -> mlstring app_list”
        orelse failwith "The main_function has the wrong type.";

Quote main = cakeml:
  print_app_list (main_function (TextIO.inputAll (TextIO.openStdIn ())));
End

val prog =
  get_ml_prog_state ()
  |> ml_progLib.clean_state
  |> ml_progLib.remove_snocs
  |> ml_progLib.get_thm
  |> REWRITE_RULE [ml_progTheory.ML_code_def]
  |> concl |> rator |> rator |> rand

                                |> (fn tm => “^tm ++ ^main”)
  |> EVAL |> concl |> rand

Definition decompression_prog_def:
  decompression_prog = ^prog
End
