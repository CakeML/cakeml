(*
  This is a simple example of applying the translator to the RC6
  block cipher.
*)
Theory example_rc6
Ancestors
  words arithmetic list RC6 ml_translator std_prelude
Libs
  wordsLib ml_translatorLib blastLib

val _ = translation_extends "std_prelude";

(* translations *)

fun find_def tm = let
  val thy = #Thy (dest_thy_const tm)
  val name = #Name (dest_thy_const tm)
  in fetch thy (name ^ "_def") handle HOL_ERR _ =>
     fetch thy (name ^ "_DEF") handle HOL_ERR _ =>
     fetch thy (name)
  end

(* RC6 *)

val RC6_def = save_thm("RC6_def", RC6_def);
val RC6_CORRECT = save_thm("RC6_CORRECT",RC6_CORRECT);

val res = cml_trans GETKEYS_def
val res = cml_trans PreWhitening_def
(* ROTKEYS switches around a 44-tuple, so the next line takes a bit *)
val res = cml_trans ROTKEYS_def
val res = cml_trans InvPostWhitening_def
val res = cml_trans InvPreWhitening_def
(* the translator supports shifts, but not rotations, by a 32-bit word *)
Theorem RightShift_shifts[local]:
  RightShift x n = (x >>>~ (n && 31w)) || (x <<~ (32w - (n && 31w)))
Proof
  simp [RightShift_def, GSYM word_ror_bv_def] \\ BBLAST_TAC
QED

Theorem LeftShift_shifts[local]:
  LeftShift x n = (x <<~ (n && 31w)) || (x >>>~ (32w - (n && 31w)))
Proof
  simp [LeftShift_def, GSYM word_rol_bv_def] \\ BBLAST_TAC
QED

val res = cml_trans RightShift_shifts
val res = cml_trans LeftShift_shifts
(* 32-bit multiplication is not built in; translate its definition *)
val res = cml_trans (word_mul_def |> INST_TYPE [alpha|->``:32``]);
Theorem CompUT_shifts[local]:
  CompUT x = let y = x * (x + x + 1w) in (y << 5) || (y >>> 27)
Proof
  simp [CompUT_def] \\ BBLAST_TAC
QED

val res = cml_trans CompUT_shifts
val res = cml_trans FwdRound_def
val res = cml_trans BwdRound_def
val res = cml_trans PostWhitening_def
val res = cml_trans Round_def
val res = cml_trans InvRound_def
val res = cml_trans r_def
val res = cml_trans RC6_FWD_def
val res = cml_trans RC6_BWD_def

