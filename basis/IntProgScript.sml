(*
  Module about the built-in integer type. Note that CakeML uses
  arbitrary precision integers (the mathematical integers).
*)
Theory IntProg
Ancestors
  mlint mlbasicsProg gcd
Libs
  preamble ml_translatorLib ml_progLib basisFunctionsLib

val _ = translation_extends "mlbasicsProg";

val _ = ml_prog_update (open_module "Int");

val _ = ml_prog_update (add_dec
  ``Dtabbrev NoLocs [] «int» (Atapp [] (Short «int»))`` I);

val _ = trans "+" intSyntax.plus_tm;
val _ = trans "-" intSyntax.minus_tm;
val _ = trans "*" intSyntax.mult_tm;
val _ = trans "div" intSyntax.div_tm;
val _ = trans "mod" intSyntax.mod_tm;
val _ = trans "quot" intSyntax.quot_tm;
val _ = trans "rem" intSyntax.rem_tm;
val _ = trans "<" intSyntax.less_tm;
val _ = trans ">" intSyntax.greater_tm;
val _ = trans "<=" intSyntax.leq_tm;
val _ = trans ">=" intSyntax.geq_tm;
val _ = trans "~" ``\i. - (i:int)``;

val _ = next_ml_names := ["abs"];
val res = cml_trans integerTheory.INT_ABS;

val _ = ml_prog_update open_local_block;

val res = cml_trans exp_for_dec_enc_def;
val res = cml_trans_pre "tochar_pre" toChar_def;

val res = cml_trans_pre "num_to_chars_pre" num_to_chars_def;

Theorem tochar_pre_dec[local]:
  i < 10 ==> tochar_pre i
Proof
  EVAL_TAC \\ simp []
QED

Theorem num_to_chars_pre[local]:
  !i j k acc. num_to_chars_pre i j k acc
Proof
  ho_match_mp_tac mlintTheory.num_to_chars_ind
  \\ rw []
  \\ ONCE_REWRITE_TAC [fetch "-" "num_to_chars_pre_def"]
  \\ simp [tochar_pre_dec]
QED
val res = update_precondition num_to_chars_pre;

val _ = ml_prog_update open_local_in_block;

val int_to_string_v_thm = cml_trans mlintTheory.int_to_string_def;

val _ = next_ml_names := ["toString"];
val toString_v_thm = cml_trans mlintTheory.toString_def1;

val Eval_NUM_toString = Q.prove(
  `!v. (INT --> STRING_TYPE) toString v ==>
       (NUM --> STRING_TYPE) num_to_str v`,
  simp [ml_translatorTheory.Arrow_def,
    ml_translatorTheory.AppReturns_def,num_to_str_def,
    ml_translatorTheory.NUM_def,PULL_EXISTS,FORALL_PROD]
  \\ rw [] \\ res_tac)
  |> (fn th => MATCH_MP th toString_v_thm)
  |> add_user_proved_v_thm;

val _ = ml_prog_update close_local_blocks;

val _ = ml_prog_update open_local_block;

val th = EVAL``ORD #"0"``;
val result = cml_trans (fromChar_unsafe_def |> SIMP_RULE std_ss [th, GSYM ml_translatorTheory.sub_check_def]);
val result = cml_trans_pre "fromchars_range_unsafe_pre" fromChars_range_unsafe_def;

val result = cml_trans padLen_DEC_eq;
val result = cml_trans maxSmall_DEC_def;

val _ = add_preferred_thy "-";
Theorem fromChars_unsafe_ind =
  fromChars_unsafe_ind |> REWRITE_RULE[maxSmall_DEC_def,padLen_DEC_eq]
val result = cml_trans_pre "fromchars_unsafe_pre" (fromChars_unsafe_def
  |> REWRITE_RULE[maxSmall_DEC_def,padLen_DEC_eq]);

val result = cml_trans_pre "fromstring_unsafe_pre" fromString_unsafe_def;

val fromstring_unsafe_pre_def = definition"fromstring_unsafe_pre_def";
val fromchars_unsafe_pre_def = theorem"fromchars_unsafe_pre_def";
val fromchars_range_unsafe_pre_def = theorem"fromchars_range_unsafe_pre_def";

Theorem fromchars_unsafe_pre_thm:
   ∀n s. n ≤ LENGTH s ⇒ fromchars_unsafe_pre n (strlit s)
Proof
  completeInduct_on`n` \\ rw[]
  \\ rw[Once fromchars_unsafe_pre_def,fromchars_range_unsafe_pre_def]
QED

val fromString_unsafe_pre = Q.prove(
  `∀x. fromstring_unsafe_pre x = T`,
  Cases
  \\ rw[fromstring_unsafe_pre_def]
  \\ Cases_on`s` \\ fs[mlstringTheory.substring_def]
  \\ simp_tac bool_ss [ONE,SEG_SUC_CONS,SEG_LENGTH_ID]
  \\ match_mp_tac fromchars_unsafe_pre_thm
  \\ rw[]) |> update_precondition;

Theorem fromChar_thm:
  fromChar char =
    let vc = ORD char in
    if 48 ≤ vc ∧ vc ≤ 57 then
      SOME (vc - 48) else NONE
Proof
  Cases_on`char`>>rw[fromChar_def]
QED

(* reads the digits at positions i to n-1 in one tail-recursive loop, which
   avoids allocating an option for each digit *)
Definition fromChars_acc_def:
  fromChars_acc i n str acc =
    if n ≤ i then SOME acc else
      let c = ORD (strsub str i) in
        if c < 48 then NONE else
        if 57 < c then NONE else
          fromChars_acc (i+1) n str (acc * 10 + (c - 48))
Termination
  WF_REL_TAC ‘measure (λ(i,n,str,acc). n - i)’
End

Theorem fromChars_acc_SUC[local]:
  ∀k i str acc.
    fromChars_acc i (i + SUC k) str acc =
      case fromChars_acc i (i + k) str acc of
      | NONE => NONE
      | SOME v => OPTION_MAP (λd. v * 10 + d) (fromChar (strsub str (i + k)))
Proof
  Induct
  >- (
    ntac 3 (simp [Once fromChars_acc_def,fromChar_thm])
    \\ rw [] \\ gvs [])
  \\ rpt gen_tac
  \\ once_rewrite_tac [fromChars_acc_def]
  \\ rw []
  \\ first_x_assum (qspec_then ‘i + 1’ mp_tac)
  \\ simp [ADD1]
QED

Theorem fromChars_range_eq[local]:
  ∀n l str. fromChars_range l n str = fromChars_acc l (l + n) str 0
Proof
  Induct \\ rw [fromChars_range_def]
  >- simp [Once fromChars_acc_def]
  \\ simp [fromChars_acc_SUC]
  \\ Cases_on ‘fromChars_acc l (l + n) str 0’
  \\ Cases_on ‘fromChar (strsub str (l + n))’ \\ simp []
QED

Theorem fromChars_eq[local]:
  fromChars n str =
    if n = 0 then NONE else
    if n ≤ 8 then fromChars_acc 0 n str 0 else
      let m = n - 8 in
        case fromChars m str of
        | NONE => NONE
        | SOME k =>
          case fromChars_acc m n str 0 of
          | NONE => NONE
          | SOME v => SOME (k * 100000000 + v)
Proof
  Cases_on ‘n’
  \\ rw [fromChars_def,padLen_DEC_eq,maxSmall_DEC_def,fromChars_range_eq]
  \\ rpt (CASE_TAC \\ simp [])
QED

Theorem fromChars_ind:
  ∀P. (∀(n:num) (str:mlstring). (n ≠ 0 ∧ ¬(n ≤ 8) ⇒ P (n - 8) str) ⇒ P n str) ⇒
      ∀n str. P n str
Proof
  ntac 2 strip_tac \\ completeInduct_on ‘n’ \\ rw []
QED

Theorem fromChars_acc_ind[allow_rebind] =
  fromChars_acc_ind |> REWRITE_RULE [GSYM ml_translatorTheory.sub_check_def]
val result = cml_trans_pre "fromchars_acc_pre"
  (fromChars_acc_def |> REWRITE_RULE [GSYM ml_translatorTheory.sub_check_def]);
val result = cml_trans_pre "fromchars_pre" fromChars_eq;

val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["fromString"];
val result = cml_trans_pre "fromstring_pre" fromString_def;
val fromstring_pre_def = definition"fromstring_pre_def";
val fromchars_pre_def = theorem"fromchars_pre_def";
val fromchars_acc_pre_def = theorem"fromchars_acc_pre_def";

Theorem fromchars_acc_pre_thm[local]:
  ∀i n s acc. n ≤ strlen s ⇒ fromchars_acc_pre i n s acc
Proof
  recInduct fromChars_acc_ind
  \\ rw []
  \\ once_rewrite_tac [fromchars_acc_pre_def]
  \\ rw [] \\ gvs []
QED

Theorem fromchars_pre_thm:
   ∀n s. n ≤ LENGTH s ⇒ fromchars_pre n (strlit s)
Proof
  completeInduct_on`n` \\ rw[]
  \\ rw[Once fromchars_pre_def,fromchars_acc_pre_thm]
QED

val fromString_pre = Q.prove(
  `∀x. fromstring_pre x = T`,
  Cases
  \\ rw[fromstring_pre_def]
  \\ Cases_on`s` \\ fs[mlstringTheory.substring_def]
  \\ simp_tac bool_ss [ONE,SEG_SUC_CONS,SEG_LENGTH_ID]
  \\ match_mp_tac fromchars_pre_thm
  \\ rw[]) |> update_precondition;

val _ = next_ml_names := ["fromNatString"];
val result = cml_trans fromNatString_def;

(* GCD *)

val _ = ml_prog_update open_local_block;

val res = cml_trans num_gcd_def;

val _ = ml_prog_update open_local_in_block;

val _ = (next_ml_names := ["gcd"]);
val int_gcd_v_thm = cml_trans int_gcd_def;

Theorem gcd_v_thm:
  (NUM --> NUM --> NUM) gcd$gcd int_gcd_v
Proof
  assume_tac int_gcd_v_thm
  \\ fs [ml_translatorTheory.Arrow_def,ml_translatorTheory.AppReturns_def]
  \\ fs [ml_translatorTheory.NUM_def]
  \\ rw [] \\ last_x_assum drule
  \\ disch_then (strip_assume_tac o SPEC_ALL) \\ fs []
  \\ first_assum $ irule_at Any
  \\ rw [] \\ last_x_assum drule
  \\ disch_then (qspec_then ‘refs''’ strip_assume_tac) \\ fs []
  \\ first_x_assum (qspec_then ‘po''’ strip_assume_tac)
  \\ first_assum $ irule_at Any
  \\ fs [int_gcd_def,num_gcd_eq_gcd]
QED

val _ = add_user_proved_v_thm gcd_v_thm;

(* compare *)

val _ = (next_ml_names := ["compare"]);
val int_cmp_v_thm = cml_trans mlintTheory.int_cmp_def;

Theorem num_cmp_v_thm:
  (NUM --> NUM --> ORDERING_TYPE) (num_cmp : num -> num -> ordering) int_cmp_v
Proof
  assume_tac int_cmp_v_thm
  \\ fs [ml_translatorTheory.Arrow_def,ml_translatorTheory.AppReturns_def]
  \\ fs [ml_translatorTheory.NUM_def]
  \\ rw [] \\ last_x_assum drule
  \\ disch_then (strip_assume_tac o SPEC_ALL) \\ fs []
  \\ first_assum $ irule_at Any
  \\ rw [] \\ last_x_assum drule
  \\ disch_then (qspec_then ‘refs''’ strip_assume_tac) \\ fs []
  \\ first_x_assum (qspec_then ‘po''’ strip_assume_tac)
  \\ first_assum $ irule_at Any
  \\ fs [int_cmp_def, num_cmp_thm]
QED

val _ = add_user_proved_v_thm num_cmp_v_thm;

val _ = ml_prog_update close_local_blocks;

val _ = ml_prog_update (close_module NONE);
