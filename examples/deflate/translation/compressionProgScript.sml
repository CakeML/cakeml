(*
  Encoding program for simple compression
*)
Theory compressionProg
Ancestors
  misc set_sep list lispProg arithmetic numposrep compression
  parsing source_values
Libs
  preamble basis

val _ = translation_extends "lispProg";

val _ = HOLFlags.set_bflag (Parse.show_assums, true);

val res = cml_trans_pre "take_pre" TAKE;
val res = cml_trans_pre "drop_pre" DROP;
val res = cml_trans LENGTH;

val res = cml_trans ml_translatorTheory.MEMBER_def;
val res = cml_trans FLAT;
val res = cml_trans SNOC;
val res = cml_trans GENLIST;
val res = cml_trans DIV2_def;
val res = cml_trans_pre "pad_left_pre" PAD_LEFT;
val res = cml_trans_pre "hex_pre" HEX_def;

val res = cml_trans PART_DEF;
val res = cml_trans PARTITION_DEF;
val res = cml_trans QSORT_DEF;
val res = cml_trans ZIP_def;
val res = cml_trans IS_PREFIX;

val res = cml_trans_pre "n2l_pre" n2l_def;
val res = cml_trans_pre "n2s_pre" n2s_def;
val res = cml_trans_pre "num_to_bin_string_pre" num_to_bin_string_def;

val res = cml_trans DIV2_def;
val res = cml_trans LOG2_def;
val res = cml_trans (nub_def |> REWRITE_RULE [MEMBER_INTRO]);
val res = cml_trans find_match_def;
val res = cml_trans_pre "tab_sub_pre"
            (tab_sub_def |> SIMP_RULE std_ss [GSYM mllistTheory.drop_def]);

Theorem tab_sub_pre[local]:
  ∀s tab. tab_sub_pre s tab
Proof
  ho_match_mp_tac (latest_ind ())
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "tab_sub_pre_def"]
  \\ rpt strip_tac
  \\ gvs [FORALL_PROD,mllistTheory.drop_def]
QED

val _ = tab_sub_pre |> update_precondition;

val res = cml_trans (base_keys_def |> CONV_RULE (RAND_CONV eval));

val res = cml_trans (extract_fixed_substrings_def |> SIMP_RULE std_ss [GSYM mllistTheory.take_def])

val res = cml_trans extract_substrings_n;
val res = cml_trans extract_keys_def;

val res = cml_trans_pre "gen_fix_codes_pre" gen_fix_codes;
val res = cml_trans_pre "create_fixed_dict_pre" create_fixed_dict_def;
val res = cml_trans (lorem_dict_def |> CONV_RULE (RHS_CONV EVAL));
val res = cml_trans FLIP_ALIST_def;

val res = cml_trans compress_def;
val res = cml_trans decompress_def;
val res = cml_trans compress_main_def;

Definition main_function_def:
  main_function (s:mlstring) = List [implode (compress_main (explode s))]
End

val res = cml_trans main_function_def;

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

Definition compression_prog_def:
  compression_prog = ^prog
End

