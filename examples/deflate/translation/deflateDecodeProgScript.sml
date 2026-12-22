(*
  Encoding program for the Deflate Decoder
*)
Theory deflateDecodeProg
Libs
  preamble basis
Ancestors
  misc lispProg list arithmetic deflate deflateTable rle huffman
  LZSS
  (* for parsing: *) parsing source_values
  std_prelude

val _ = translation_extends "lispProg";

val _ = HOLFlags.set_bflag (Parse.show_assums, true);

(* Standard functions *)
val res = cml_trans ml_translatorTheory.MEMBER_def;
val res = cml_trans (nub_def |> REWRITE_RULE [MEMBER_INTRO]);
val res = cml_trans REPLICATE;
val res = cml_trans REVERSE_DEF;
val res = cml_trans FOLDL;
val res = cml_trans TAKE_def;
val res = cml_trans DROP_def;
val res = cml_trans BUTLASTN_def;
val res = cml_trans FLAT;
val res = cml_trans SNOC;
val res = cml_trans GENLIST;
val res = cml_trans IS_PREFIX;
val res = cml_trans (PAD_RIGHT |> REWRITE_RULE [GSYM sub_check_def]);
val res = cml_trans (PAD_LEFT |> REWRITE_RULE [GSYM sub_check_def]);
val res = cml_trans ALOOKUP_def;
val res = cml_trans AFUPDKEY_def;
val res = cml_trans LUPDATE_DEF;
val res = cml_trans PART_DEF;
val res = cml_trans PARTITION_DEF;
val res = cml_trans QSORT_DEF;
val res = cml_trans oEL_def;

(* DeflateTable *)
val res = cml_trans dist_table_def;
val res = cml_trans len_table_def;
val res = cml_trans find_level_in_table_def;
val res = cml_trans (find_level_in_len_table_def |> REWRITE_RULE [EVAL “HD len_table”]);
val res = cml_trans (find_level_in_dist_table_def |> REWRITE_RULE [EVAL “HD dist_table”]);
val res = cml_trans find_code_in_table_def;

(* Huffman *)
val res = cml_trans get_freq_def;
val res = cml_trans get_frequencies_def;
val res = cml_trans sort_frequencies_def;
val res = cml_trans convert_frequencies_def;
val res = cml_trans create_tree_def;
val res = cml_trans build_huffman_tree_def;
val res = cml_trans get_huffman_codes_def;
val res = cml_trans encode_single_huff_val_def;
val res = cml_trans encode_huff_def;
val res = cml_trans find_decode_match_def;
val res = cml_trans huff_enc_dyn_def;
val res = cml_trans gen_zero_codes_def;
val res = cml_trans fill_assoc_list_def;
val res = cml_trans complete_assoc_list_def;
val res = cml_trans len_from_codes_def;
val res = cml_trans all_lens_def;
val res = cml_trans bl_count_aux_def;
val res = cml_trans bl_count_def;
val res = cml_trans next_code_aux_def;
val res = cml_trans next_code_def;
val res = cml_trans tbl2n_def;
val res = cml_trans inv_tbl2n_def;
val res = cml_trans pad0_def;
val res = cml_trans canonical_codes_aux_def;
val res = cml_trans canonical_codes_def;
val res = cml_trans unique_huff_tree_def;

(* Run Length Encoding *)
val res = cml_trans rle_table_def;
val res = cml_trans rle0_table_def;
val res = cml_trans (add_repetition_def |> REWRITE_RULE [EVAL “HD rle0_table”, GSYM sub_check_def]);
val res = cml_trans find_repeat_def;
val res = cml_trans (encode_rle_aux_def |> REWRITE_RULE [GSYM sub_check_def]);
val res = cml_trans encode_rle_def;
val res = cml_trans decode_repeating_def;
val res = cml_trans_pre "decode_rle_aux_pre"
            (decode_rle_aux_def |> REWRITE_RULE [GSYM sub_check_def]);

Theorem decode_rle_aux_pre[local]:
  ∀bl clens_rem tree acc prev drop_bits.
    decode_rle_aux_pre bl clens_rem tree acc prev drop_bits
Proof
  ho_match_mp_tac (latest_ind ())
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "decode_rle_aux_pre_def"]
  \\ rpt strip_tac
  \\ gvs [FORALL_PROD,sub_check_def]
QED

val _ = decode_rle_aux_pre |> update_precondition;

val res = cml_trans decode_rle_def;

(* LZSS *)
val res = cml_trans matchLength_def;
val res = cml_trans getMatch_def;
val res = cml_trans (LZmatch_def |> REWRITE_RULE [GSYM sub_check_def]);
val res = cml_trans_pre "lzcomp_pre" (LZcomp_def |> REWRITE_RULE [GSYM sub_check_def]);

Theorem lzcomp_pre[local]:
  ∀s split bufSize lookSize. lzcomp_pre s split bufSize lookSize
Proof
  ho_match_mp_tac (latest_ind ())
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "lzcomp_pre_def"]
  \\ rpt strip_tac
  \\ gvs [FORALL_PROD,sub_check_def]
QED

val _ = lzcomp_pre |> update_precondition;

val res = cml_trans LZSS_compress_def;
val res = cml_trans resolveLenDist_def;
val res = cml_trans LZdecompress_def;
val res = cml_trans LZSS_decompress_def;

(* Deflate *)
val res = cml_trans (fixed_len_tree_def |> CONV_RULE (RHS_CONV EVAL));
val res = cml_trans (fixed_dist_tree_def |> CONV_RULE (RHS_CONV EVAL));
val res = cml_trans clen_position_def;
val res = cml_trans encode_clen_pos_def;
val res = cml_trans trim_zeroes_end_def;
val res = cml_trans encode_clen_alph_def;
val res = cml_trans find_LZSS_val_def;
val res = cml_trans split_len_dist_def;
val res = cml_trans (encode_LZSS_table_def |> REWRITE_RULE [GSYM sub_check_def]);
val res = cml_trans encode_LZSS_def;
val res = cml_trans deflate_encoding_def;
val res = cml_trans encode_uncompressed_def;
val res = cml_trans encode_fixed_def;
val res = cml_trans (encode_dynamic_def |> REWRITE_RULE [GSYM sub_check_def]);
val res = cml_trans encode_block_def;
val res = cml_trans decode_LZSS_table_def;
val res = cml_trans decode_LZSS_lendist_def;
val res = cml_trans decode_LZSS_def;
val res = cml_trans decode_check_end_block_def;
val res = cml_trans deflate_decoding_def;
val res = cml_trans read_dyn_header_def;
val res = cml_trans read_clen_def;
val res = cml_trans recreate_clen_def;
val res = cml_trans decode_clen_def;
val res = cml_trans read_literals_def;
val res = cml_trans decode_uncompressed_def;
val res = cml_trans decode_fixed_def;
val res = cml_trans decode_dynamic_def;
val res = cml_trans decode_block_def;
val res = cml_trans bl2s_def;
val res = cml_trans s2bl_def;
val res = cml_trans deflate_encode_def;
val res = cml_trans deflate_decode_def;
val res = cml_trans deflate_encode_main_def;
val res = cml_trans deflate_decode_main_def;

Definition main_function_def:
  main_function (s:mlstring) = List [implode (deflate_decode_main (explode s))]
End

val res = cml_trans main_function_def;

val _ = type_of “main_function” = “:mlstring -> mlstring app_list”
        orelse failwith "The main_function has the wrong type.\n";

val _ = res |> DISCH_ALL |> concl |> can $ find_term $ can $ match_term “PRECONDITION” |> not
        orelse failwith "The main_function has an unproved precondition.\n";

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

Definition deflateDecode_prog_def:
  deflateDecode_prog = ^prog
End
