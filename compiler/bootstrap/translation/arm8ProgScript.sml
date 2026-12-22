(*
  Translate the ARMv8 instruction encoder and ARMv8-specific config.
*)
Theory arm8Prog[no_sig_docs]
Ancestors
  arm8_target arm8 evaluate ml_translator arm7Prog arm8_enc_defs
Libs
  preamble ml_translatorLib inliningLib

val _ = temp_delsimps ["NORMEQ_CONV", "lift_disj_eq", "lift_imp_disj"]

val _ = computeLib.upd_compset (fn c => computeLib.set_skip c “COND” (SOME 1));

val _ = translation_extends "arm7Prog";
val _ = ml_translatorLib.use_sub_check true;

val _ = ml_translatorLib.ml_prog_update (ml_progLib.open_module "arm8Prog");

val _ = add_preferred_thy "-";
val _ = add_preferred_thy "termination";

Theorem NOT_NIL_AND_LEMMA[local]:
  (b <> [] /\ x) = if b = [] then F else x
Proof
  Cases_on `b` THEN FULL_SIMP_TAC std_ss []
QED

val extra_preprocessing = ref [MEMBER_INTRO,MAP];

fun def_of_const tm = let
  val res = dest_thy_const tm handle HOL_ERR _ =>
              failwith ("Unable to translate: " ^ term_to_string tm)
  val name = (#Name res)
  fun def_from_thy thy name =
    DB.fetch thy (name ^ "_pmatch") handle HOL_ERR _ =>
    DB.fetch thy (name ^ "_def") handle HOL_ERR _ =>
    DB.fetch thy (name ^ "_DEF") handle HOL_ERR _ =>
    DB.fetch thy (name ^ "_thm") handle HOL_ERR _ =>
    DB.fetch thy name
  val def = def_from_thy "termination" name handle HOL_ERR _ =>
            def_from_thy (#Thy res) name handle HOL_ERR _ =>
            failwith ("Unable to find definition of " ^ name)
  val def = def |> REWRITE_RULE (!extra_preprocessing)
                |> CONV_RULE (DEPTH_CONV BETA_CONV)
                (* TODO: This ss messes up defs containing if-then-else
                with constant branches
                |> SIMP_RULE bool_ss [IN_INSERT,NOT_IN_EMPTY]*)
                |> REWRITE_RULE [NOT_NIL_AND_LEMMA]
  in def end

val _ = (find_def_for_const := def_of_const);

val _ = cml_trans (conv64_RHS integer_wordTheory.WORD_LEi)

Definition ct_curr_def:
  ct_curr b (w:word64) =
     if
       ((1w && w) ≠ 0w ⇔ b) ∨
       if b then w = 0w else w = 0xFFFFFFFFFFFFFFFFw
     then
       0n
     else 1 + ct_curr b (w ⋙ 1)
Termination
  WF_REL_TAC`measure (w2n o SND)`
  THEN SRW_TAC [] [wordsTheory.LSR_LESS]
  THEN Cases_on `w = 0w`
  THEN FULL_SIMP_TAC (srw_ss()) [wordsTheory.word_0, wordsTheory.LSR_LESS]
End

Theorem CountTrailing_eq[local]:
  ∀b w. CountTrailing (b,w) = ct_curr b w
Proof
  ho_match_mp_tac (fetch "-" "ct_curr_ind")>>
  rpt strip_tac>>
  PURE_REWRITE_TAC[Once ct_curr_def,word_bit_test]>>
  fs[]>>`-1w:word64 = 0xFFFFFFFFFFFFFFFFw` by fs[]>>
  IF_CASES_TAC
  >-
    (PURE_REWRITE_TAC[Once CountTrailing_def,word_bit_test]>>
    simp[])
  >>
    simp[Once CountTrailing_def,word_bit_test]>>
    metis_tac[]
QED

val res = cml_trans ct_curr_def

(* the encoder uses two special functions that need to be hand translated *)
fun specv64 v = INST_TYPE [v|->``:64``]
val _ = cml_auto_trans (specv64 ``:'N`` EncodeBitMaskAux_def |> gconv |>
SIMP_RULE std_ss [CountTrailing_eq, word_ror_eq_any_word64_ror])

Theorem notw[local]:
  !a. ~a = (-1w ?? (a))
Proof
  srw_tac[wordsLib.WORD_BIT_EQ_ss][]
QED

val res = cml_trans (EVAL``w2v (w:word6)`` |> SIMP_RULE (srw_ss()) [word_bit_test,word_bit_def,word_bit])

Theorem Num_rw[local]:
  (if len < 1 then NONE
  else
    f (Num len)) =
  if len < 1 then NONE
    else f (Num (ABS len))
Proof
  rw[]>>
  `0 ≤ len` by intLib.COOPER_TAC>>
  metis_tac[integerTheory.INT_ABS_EQ_ID]
QED

val res = cml_auto_trans_pre "decodebitmasks_pre" (specv64 ``:'M`` DecodeBitMasks_def |> SIMP_RULE
  (srw_ss()++ARITH_ss) [hsb_compute, v2w_Ones, Replicate_def,
  bitstringTheory.length_pad_left, Ones_def, GSYM
  bitstringTheory.n2w_v2n, Num_rw] |> CONV_RULE (wordsLib.WORD_CONV) o
  SIMP_RULE std_ss [word_concat_def, word_join_def, w2w_w2w] |>
  SIMP_RULE std_ss [word_extract_w2w_mask, w2w_id, SHIFT_ZERO, notw,
  word_mul_def] |> gconv)

val decodebitmasks_pre = Q.prove(`
  decodebitmasks_pre x ⇔ T`,
  PairCases_on`x`>>EVAL_TAC>>fs[] >>
  simp_tac std_ss [GSYM LENGTH_NIL,LENGTH_GENLIST]) |> update_precondition;

val res = cml_trans (INST_TYPE [``:'N``|->``:64``] EncodeBitMask_def
 |> SIMP_RULE std_ss [notw] |> gconv)

val cases_defs = LIST_CONJ
  [TypeBase.case_def_of “:asm$inst”,
   TypeBase.case_def_of “:asm$cmp”,
   TypeBase.case_def_of “:asm$memop”,
   TypeBase.case_def_of “:asm$binop”,
   TypeBase.case_def_of “:ast$shift”,
   TypeBase.case_def_of “:asm$fp”,
   TypeBase.case_def_of “:asm$arith”,
   TypeBase.case_def_of “:asm$addr”,
   TypeBase.case_def_of “:asm$reg_imm”,
   TypeBase.case_def_of “:asm$asm”];

val d1 = Define ‘arm8_enc_Const n c = arm8_enc (Inst (Const n c))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Skip = arm8_enc (Inst Skip)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Loc n c = arm8_enc (Loc n c)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Call c = arm8_enc (Call c)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_JumpCmp_NotTest_Imm n c c0 =
                           arm8_enc (JumpCmp NotTest n (Imm c) c0)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_JumpCmp_NotLess_Imm n c c0 =
                           arm8_enc (JumpCmp NotLess n (Imm c) c0)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_JumpCmp_NotLower_Imm n c c0 =
                           arm8_enc (JumpCmp NotLower n (Imm c) c0)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_JumpCmp_NotEqual_Imm n c c0 =
                           arm8_enc (JumpCmp NotEqual n (Imm c) c0)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_JumpCmp_Test_Imm n c c0 =
                           arm8_enc (JumpCmp Test n (Imm c) c0)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_JumpCmp_Less_Imm n c c0 =
                           arm8_enc (JumpCmp Less n (Imm c) c0)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_JumpCmp_Lower_Imm n c c0 =
                           arm8_enc (JumpCmp Lower n (Imm c) c0)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_JumpCmp_Equal_Imm n c c0 =
                           arm8_enc (JumpCmp Equal n (Imm c) c0)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_JumpCmp_NotTest_Reg n c c0 =
                           arm8_enc (JumpCmp NotTest n (Reg c) c0)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_JumpCmp_NotLess_Reg n c c0 =
                           arm8_enc (JumpCmp NotLess n (Reg c) c0)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_JumpCmp_NotLower_Reg n c c0 =
                           arm8_enc (JumpCmp NotLower n (Reg c) c0)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_JumpCmp_NotEqual_Reg n c c0 =
                           arm8_enc (JumpCmp NotEqual n (Reg c) c0)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_JumpCmp_Test_Reg n c c0 =
                           arm8_enc (JumpCmp Test n (Reg c) c0)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_JumpCmp_Less_Reg n c c0 =
                           arm8_enc (JumpCmp Less n (Reg c) c0)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_JumpCmp_Lower_Reg n c c0 =
                           arm8_enc (JumpCmp Lower n (Reg c) c0)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_JumpCmp_Equal_Reg n c c0 =
                           arm8_enc (JumpCmp Equal n (Reg c) c0)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Jump c =
                           arm8_enc (Jump c)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_JumpReg c =
                           arm8_enc (JumpReg c)’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Mem_Store a b c =
                    arm8_enc (Inst (Mem Store a (Addr b c)))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Mem_Store8 a b c =
                    arm8_enc (Inst (Mem Store8 a (Addr b c)))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Mem_Store16 a b c =
                    arm8_enc (Inst (Mem Store16 a (Addr b c)))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Mem_Store32 a b c =
                    arm8_enc (Inst (Mem Store32 a (Addr b c)))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Mem_Load a b c =
                    arm8_enc (Inst (Mem Load a (Addr b c)))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Mem_Load8 a b c =
                    arm8_enc (Inst (Mem Load8 a (Addr b c)))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Mem_Load16 a b c =
                    arm8_enc (Inst (Mem Load16 a (Addr b c)))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Mem_Load32 a b c =
                    arm8_enc (Inst (Mem Load32 a (Addr b c)))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_SubOverflow a b c d =
                    arm8_enc (Inst (Arith (SubOverflow a b c d)))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_AddOverflow a b c d =
                    arm8_enc (Inst (Arith (AddOverflow a b c d)))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_AddCarry a b c d =
                    arm8_enc (Inst (Arith (AddCarry a b c d)))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_LongMul a b c d =
                    arm8_enc (Inst (Arith (LongMul a b c d)))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_LongDiv a b c d e =
                    arm8_enc (Inst (Arith (LongDiv a b c d e)))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_Div a b c =
                    arm8_enc (Inst (Arith (Div a b c)))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_Ror_Imm a b c =
                    arm8_enc (Inst (Arith (Shift Ror a b (Imm c))))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_Asr_Imm a b c =
                    arm8_enc (Inst (Arith (Shift Asr a b (Imm c))))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_Lsr_Imm a b c =
                    arm8_enc (Inst (Arith (Shift Lsr a b (Imm c))))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_Lsl_Imm a b c =
                    arm8_enc (Inst (Arith (Shift Lsl a b (Imm c))))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]

val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_Ror_Reg a b c =
                    arm8_enc (Inst (Arith (Shift Ror a b (Reg c))))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_Asr_Reg a b c =
                    arm8_enc (Inst (Arith (Shift Asr a b (Reg c))))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_Lsr_Reg a b c =
                    arm8_enc (Inst (Arith (Shift Lsr a b (Reg c))))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_Lsl_Reg a b c =
                    arm8_enc (Inst (Arith (Shift Lsl a b (Reg c))))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_Add_Imm a b c =
                    arm8_enc (Inst (Arith (Binop Add a b (Imm c))))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_Sub_Imm a b c =
                    arm8_enc (Inst (Arith (Binop Sub a b (Imm c))))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_And_Imm a b c =
                    arm8_enc (Inst (Arith (Binop And a b (Imm c))))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_Or_Imm a b c =
                    arm8_enc (Inst (Arith (Binop Or a b (Imm c))))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_Xor_Imm a b c =
                    arm8_enc (Inst (Arith (Binop Xor a b (Imm c))))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_Add_Reg a b c =
                    arm8_enc (Inst (Arith (Binop Add a b (Reg c))))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_Sub_Reg a b c =
                    arm8_enc (Inst (Arith (Binop Sub a b (Reg c))))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_And_Reg a b c =
                    arm8_enc (Inst (Arith (Binop And a b (Reg c))))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_Or_Reg a b c =
                    arm8_enc (Inst (Arith (Binop Or a b (Reg c))))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm8_enc_Arith_Xor_Reg a b c =
                    arm8_enc (Inst (Arith (Binop Xor a b (Reg c))))’
  |> SIMP_RULE std_ss [arm8_enc_thm,cases_defs,APPEND]

val def = arm8_enc_thm |> SIMP_RULE std_ss [APPEND] |> SIMP_RULE std_ss [GSYM d1];

val res = CONJUNCTS d1 |> map SPEC_ALL |> map cml_auto_trans;

val res = cml_trans def;

val _ = cml_trans (valid_immediate_def |> SIMP_RULE bool_ss
[IN_INSERT,NOT_IN_EMPTY]|> econv)

Theorem arm8_config_v_thm[allow_rebind] =
  cml_auto_trans (arm8_config_def |> SIMP_RULE bool_ss [IN_INSERT,NOT_IN_EMPTY]|> econv)

val _ = ml_translatorLib.ml_prog_update (ml_progLib.close_module NONE);

val _ = (ml_translatorLib.clean_on_exit := true);
