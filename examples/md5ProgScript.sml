(*
  Translate md5 function
*)
Theory md5Prog
Libs
  preamble basis cfLib basisFunctionsLib
Ancestors
  md5 UnsafeProg

val _ = translation_extends "UnsafeProg";

(* translate md5Theory *)

val res = cml_trans w64_zero_def;
val res = cml_trans packLittle_def;
val res = cml_trans PADDING_def;
val init_v = cml_trans init_def;
val res = cml_trans DROP_def;
val res = cml_trans subVec_def;

Theorem word_not_thm[local]:
  ¬w = word_xor w (0xFFFFFFFFw:word32)
Proof
  fs []
QED

val res = cml_trans word_not_thm;
val res = cml_trans F'_def;
val res = cml_trans G'_def;
val res = cml_trans H'_def;
val res = cml_trans I'_def;
val res = cml_trans (transform_def |> SIMP_RULE std_ss [XX_def,ROTATE_LEFT_def]);

val res = cml_trans genlist_rev_def;
val res = cml_trans oEL_def;
val res = cml_trans extract_def;
val res = cml_trans take_rev_def;
val res = cml_trans loop_def;

val mul8add_simp = mul8add_def |> Q.SPECL [‘w’,‘1’]
  |> SIMP_RULE std_ss [LET_THM,WORD_MUL_LSL,word_mul_n2w,
       EVAL “(1w ⋙ 29):word32”, WORD_ADD_0,WORD_LO,w2n_n2w,
       EVAL “dimword (:32)”];

val mul8add_thm = mul8add_def
  |> SIMP_RULE std_ss [LET_THM,WORD_MUL_LSL,word_mul_n2w,
       WORD_ADD_0,WORD_LO,w2n_n2w,EVAL “dimword (:32)”];

val res = cml_trans (update1_def |> REWRITE_RULE [mul8add_simp, GSYM ml_translatorTheory.sub_check_def]);

val res = cml_trans mul8add_thm;
val res = cml_trans genlist_rev_def;
val res = cml_trans (update_def |> REWRITE_RULE [GSYM ml_translatorTheory.sub_check_def]);
val final_v = cml_trans (final_def |> REWRITE_RULE [GSYM ml_translatorTheory.sub_check_def]);
val res = cml_trans hxd_def;
val res = cml_trans_pre "el_pre" EL;

Theorem el_pre_thm:
  ∀n xs. el_pre n xs ⇔ n < LENGTH xs
Proof
  Induct
  \\ once_rewrite_tac [fetch "-" "el_pre_def"]
  \\ rw [] \\ Cases_on ‘xs’ \\ fs []
QED

val _ = update_precondition el_pre_thm;

val res = cml_trans_pre "byte2hex_pre" byte2hex_def;

Theorem byte2hex_pre_thm:
  ∀n acc. byte2hex_pre n acc = T
Proof
  fs [fetch "-" "byte2hex_pre_def", EVAL “LENGTH hxd”] \\ fs [DIV_LT_X]
  \\ assume_tac (wordsTheory.w2n_lt |> INST_TYPE [“:'a” |-> “:8”])
  \\ fs []
QED

val _ = update_precondition byte2hex_pre_thm;

val res = cml_trans toHexString_def;

Definition md5_update_def:
  md5_update y x = update1 x (n2w (ORD y))
End

val md5_update_v = cml_trans md5_update_def;

Definition md5_final_def:
  md5_final s = SOME (implode (toHexString (final s)))
End

val md5_final_v = cml_trans md5_final_def;

val md5_lem = md5_def
  |> SIMP_RULE std_ss [FOLDL_MAP,mllistTheory.foldl_intro,GSYM md5_update_def]
  |> CONV_RULE (DEPTH_CONV ETA_CONV);

val res = cml_trans md5_lem;

Quote add_cakeml:
  fun md5_of stdin_or_fname =
    case TextIO.foldChars md5_update init stdin_or_fname of
      Some s => md5_final s
    | None => None
End

val md5_of_v_def = fetch "-" "md5_of_v_def";

Theorem md5_of_SOME:
  OPTION_TYPE FILENAME (SOME s) fnv ∧
  hasFreeFD fs
  ⇒
  app (p:'ffi ffi_proj) md5_of_v [fnv]
    (STDIO fs)
    (POSTv retv. STDIO fs *
                 & (OPTION_TYPE STRING_TYPE
                      (OPTION_MAP (implode o md5) (file_content fs s))
                      retv))
Proof
  rpt strip_tac
  \\ xcf_with_def md5_of_v_def
  \\ assume_tac md5_update_v
  \\ assume_tac init_v
  \\ drule_all (foldChars_SOME |> GEN_ALL)
  \\ disch_then (assume_tac o SPEC_ALL)
  \\ xlet ‘(POSTv retv.
             STDIO fs *
             &OPTION_TYPE MD5_MD5STATE_TYPE
               (OPTION_MAP (foldl md5_update init) (file_content fs s)) retv)’
  THEN1 xapp
  \\ Cases_on ‘file_content fs s’ \\ fs []
  \\ gvs [std_preludeTheory.OPTION_TYPE_def]
  \\ xmatch THEN1 (xcon \\ xsimpl)
  \\ xapp \\ xsimpl
  \\ first_x_assum $ irule_at (Pos hd) \\ rw []
  \\ gvs [std_preludeTheory.OPTION_TYPE_def,md5_final_def]
  \\ fs [md5_lem]
QED

Theorem md5_of_NONE:
  OPTION_TYPE FILENAME NONE fnv ∧
  stdin_content fs = SOME text
  ⇒
  app (p:'ffi ffi_proj) md5_of_v [fnv]
    (STDIO fs)
    (POSTv retv. STDIO (fastForwardFD fs 0) *
                 & (OPTION_TYPE STRING_TYPE (SOME (implode (md5 text))) retv))
Proof
  rpt strip_tac
  \\ xcf_with_def md5_of_v_def
  \\ assume_tac md5_update_v
  \\ assume_tac init_v
  \\ drule_all (foldChars_NONE |> GEN_ALL)
  \\ disch_then (assume_tac o SPEC_ALL)
  \\ xlet ‘(POSTv retv.
             STDIO (fastForwardFD fs 0) *
             &OPTION_TYPE MD5_MD5STATE_TYPE
               (SOME (foldl md5_update init text)) retv)’
  THEN1 xapp
  \\ gvs [std_preludeTheory.OPTION_TYPE_def]
  \\ xmatch
  \\ xapp \\ xsimpl
  \\ first_x_assum $ irule_at (Pos hd) \\ rw []
  \\ gvs [std_preludeTheory.OPTION_TYPE_def,md5_final_def]
  \\ fs [md5_lem]
QED
