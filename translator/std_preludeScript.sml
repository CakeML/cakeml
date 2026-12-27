(*
  Translations of various useful HOL functions and datatypes, to serve as a
  starting point for further translations.
*)
Theory std_prelude
Ancestors
  ast semanticPrimitives While evaluate ml_translator
Libs
  preamble ml_translatorLib ml_progLib


(* type registration *)

val _ = (use_full_type_names := false)

val _ = register_type ``:ordering``;
val _ = register_type ``:'a option``;
val _ = register_type ``:'a list``;
val _ = register_type ``:'a # 'b``;
val _ = register_type ``:'a + 'b``;
val _ = register_type ``:'a app_list``;

(* pair *)

val res = cml_trans FST;
val res = cml_trans SND;
val res = cml_trans CURRY_DEF;
val res = cml_trans UNCURRY;

(* combin *)

val _ = next_ml_names := ["o"];
val res = cml_trans o_DEF;
val _ = next_ml_names := ["id"];
val res = cml_trans I_THM;
val _ = next_ml_names := ["flip"];
val res = cml_trans C_DEF;
val _ = next_ml_names := ["const"];
val res = cml_trans K_DEF;
val res = cml_trans UPDATE_def;

(* arithmetic *)

(* m ** n * k, by repeated squaring *)
Definition EXP_AUX_def:
  EXP_AUX (m:num) (n:num) (k:num) =
    if n < 2 then if n = 0 then k else m * k
    else EXP_AUX (m * m) (n DIV 2) (if n MOD 2 = 0 then k else m * k)
End

(* The exponent split into its quotient and remainder modulo two *)
Theorem EXP_HALVES[local]:
  ∀m n. m ** n = m² ** (n DIV 2) * m ** (n MOD 2)
Proof
  rpt gen_tac >>
  simp[GSYM EXP_EXP_MULT, GSYM EXP_ADD] >>
  AP_TERM_TAC >>
  metis_tac[DIVISION, MULT_COMM, DECIDE ``0n < 2``]
QED

Theorem EXP_AUX_THM[local]:
  m ** n = EXP_AUX m n 1
Proof
  `∀m n k. EXP_AUX m n k = m ** n * k` suffices_by simp[] >>
  recInduct EXP_AUX_ind >>
  rpt strip_tac >>
  simp[Once EXP_AUX_def] >>
  rw[] >>
  qspecl_then [`m`,`n`] SUBST1_TAC EXP_HALVES >>
  Cases_on `EVEN n` >>
  gvs[MOD_2]
QED

val _ = next_ml_names := ["exp"];
val res = cml_trans EXP_AUX_def;

val _ = next_ml_names := ["exp"];
val res = cml_trans EXP_AUX_THM; (* tailrec version of EXP *)

val res = cml_trans MIN_DEF;
val res = cml_trans MAX_DEF;
val res = cml_trans arithmeticTheory.EVEN_MOD2;
val res = cml_trans (REWRITE_RULE [EVEN_MOD2,DECIDE ``~(n = 0) = (0 < n:num)``] ODD_EVEN);
val res = cml_trans FUNPOW;

val res = cml_trans ABS_DIFF_def;

val res = cml_trans (DECIDE ``PRE n = n-1`` |> REWRITE_RULE [GSYM sub_check_def]);

(* while, owhile and least *)

Theorem IS_SOME_OWHILE_THM[local]:
  !g f x. (IS_SOME (OWHILE g f x)) =
            ?n. ~ g (FUNPOW f n x) /\ !m. m < n ==> g (FUNPOW f m x)
Proof
  REPEAT STRIP_TAC THEN Cases_on `OWHILE g f x`
  THEN FULL_SIMP_TAC (srw_ss()) [OWHILE_EQ_NONE]
  THEN FULL_SIMP_TAC std_ss [OWHILE_def]
  THEN Q.EXISTS_TAC `LEAST n. ~g (FUNPOW f n x)`
  THEN (Q.INST [`P`|->`\n. ~g (FUNPOW f n x)`] FULL_LEAST_INTRO
      |> SIMP_RULE std_ss [] |> IMP_RES_TAC)
  THEN ASM_SIMP_TAC std_ss [] THEN REPEAT STRIP_TAC
  THEN IMP_RES_TAC LESS_LEAST THEN FULL_SIMP_TAC std_ss []
QED

Theorem WHILE_ind:
   !P. (!p g x. (p x ==> P p g (g x)) ==> P p g x) ==>
        !p g x. IS_SOME (OWHILE p g x) ==> P p g x
Proof
  SIMP_TAC std_ss [IS_SOME_OWHILE_THM,PULL_EXISTS,PULL_FORALL]
  THEN Induct_on `n` THEN SRW_TAC [] []
  THEN FIRST_ASSUM MATCH_MP_TAC
  THEN SRW_TAC [] [] THEN FULL_SIMP_TAC std_ss [AND_IMP_INTRO]
  THEN Q.PAT_X_ASSUM `!x1 x2 x3 x4. bbb` MATCH_MP_TAC
  THEN SRW_TAC [] [] THEN FULL_SIMP_TAC std_ss [FUNPOW]
  THEN `SUC m < SUC n` by DECIDE_TAC
  THEN METIS_TAC [FUNPOW]
QED

Theorem OWHILE_ind =
  WHILE_ind

val _ = add_preferred_thy "-";

val _ = next_ml_names := ["while"];
val res = cml_trans WHILE;
val res = cml_trans OWHILE_THM;

Theorem SUC_LEMMA:
  SUC = \x. x+1
Proof
SIMP_TAC std_ss [FUN_EQ_THM,ADD1]
QED

Theorem LEAST_LEMMA[local]:
  $LEAST P = WHILE (\x. ~(P x)) (\x. x + 1) 0
Proof
  SIMP_TAC std_ss [LEAST_DEF,o_DEF,SUC_LEMMA]
QED

val res = cml_trans_pre "least_pre" LEAST_LEMMA;

Theorem FUNPOW_LEMMA[local]:
  !n m. FUNPOW (\x. x + 1) n m = n + m
Proof
  Induct THEN FULL_SIMP_TAC std_ss [FUNPOW,ADD1,AC ADD_COMM ADD_ASSOC]
QED

val least_pre_thm = Q.prove(
  `!s. least_pre s = ~(s = {})`,
  SIMP_TAC std_ss [fetch "-" "least_pre_def"]
  THEN FULL_SIMP_TAC std_ss [OWHILE_def,FUNPOW_LEMMA,FUN_EQ_THM,EMPTY_DEF]
  THEN METIS_TAC [IS_SOME_DEF])
  |> update_precondition;

(* app_list *)

val _ = ml_prog_update open_local_block;
val r = cml_trans miscTheory.append_aux_def;
val _ = ml_prog_update open_local_in_block;

val r = cml_trans miscTheory.append_def;

val _ = ml_prog_update close_local_blocks;

