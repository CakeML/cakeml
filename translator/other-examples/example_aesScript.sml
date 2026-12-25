(*
  This is a simple example of applying the translator to AES.
*)
Theory example_aes
Ancestors[ignore_grammar]
  aes
Ancestors
  ml_translator std_prelude words arithmetic list
Libs
  wordsLib ml_translatorLib blastLib

val _ = translation_extends "std_prelude";

(* translations *)

(* aes's grammar is not loaded (it clashes with the translator's), so the
   AES constants parse as variables: look them up by name *)
fun find_def tm0 = let
  val tm = if is_var tm0 then hd (decls (fst (dest_var tm0))) else tm0
  val thy = #Thy (dest_thy_const tm)
  val name = #Name (dest_thy_const tm)
  in fetch thy (name ^ "_def") handle HOL_ERR _ =>
     fetch thy (name ^ "_DEF") handle HOL_ERR _ =>
     fetch thy (name)
  end

(* AES *)

val AES_def = save_thm("AES_def", AES_def);
val AES_CORRECT = save_thm("AES_CORRECT",AES_CORRECT);

val res = cml_auto_trans_pre "sbox_pre" (find_def ``Sbox``);
val res = cml_auto_trans_pre "invsbox_pre" (find_def ``InvSbox``);

Theorem el_pre_thm[local]:
  !n xs. el_pre n xs <=> n < LENGTH xs
Proof
  Induct \\ Cases
  \\ simp [Once (fetch "-" "el_pre_def"), fetch "-" "hd_pre_def"]
QED

Theorem Sbox_pre[local]:
  !x. sbox_pre x = T
Proof
  rw [fetch "-" "sbox_pre_def", el_pre_thm]
  \\ assume_tac (INST_TYPE [alpha |-> ``:8``] w2n_lt) \\ fs []
QED
val _ = update_precondition Sbox_pre;

Theorem InvSbox_pre[local]:
  !x. invsbox_pre x = T
Proof
  rw [fetch "-" "invsbox_pre_def", el_pre_thm]
  \\ assume_tac (INST_TYPE [alpha |-> ``:8``] w2n_lt) \\ fs []
QED
val _ = update_precondition InvSbox_pre;

val res = cml_trans (find_def ``genSubBytes``)
val res = cml_trans (find_def ``SubBytes``)
val res = cml_trans (find_def ``ShiftRows``)
val res = cml_trans (find_def ``XOR_BLOCK``)
val res = cml_trans (find_def ``AddRoundKey``)
val res = cml_trans (find_def ``genMixColumns``)
(* word_msb and word_lsb are not built in; express them with a mask *)
Theorem word8_msb_lsb[local]:
  (word_msb (w:word8) <=> w && 128w <> 0w) /\
  (word_lsb (w:word8) <=> w && 1w <> 0w)
Proof
  BBLAST_TAC
QED

val res = cml_trans (REWRITE_RULE [word8_msb_lsb] MultTheory.xtime_def)
val res = cml_trans (REWRITE_RULE [word8_msb_lsb] MultTheory.ConstMult_def)
val res = cml_trans (find_def ``MultCol``)
val res = cml_trans (find_def ``MixColumns``)
val res = cml_trans aesTheory.ROTKEYS_def
val res = cml_trans aesTheory.RoundTuple_def
val res = cml_trans aesTheory.Round_def
val res = cml_trans (find_def ``from_state``)
val res = cml_trans (find_def ``to_state``)
val res = cml_trans (find_def ``InvMultCol``)
val res = cml_trans (find_def ``InvMixColumns``)
val res = cml_trans (find_def ``InvShiftRows``)
val res = cml_trans (find_def ``InvSubBytes``)
val res = cml_trans aesTheory.InvRoundTuple_def
val res = cml_trans aesTheory.InvRound_def
val res = cml_trans (find_def ``AES_FWD``)
val res = cml_trans (find_def ``AES_BWD``)

