(*
  Translate the ARMv7 instruction encoder and ARMv7-specific config.
*)
Theory arm7Prog[no_sig_docs]
Ancestors
  evaluate ml_translator ag32Prog arm7_target arm arm7_enc_defs
Libs
  preamble ml_translatorLib inliningLib

val _ = temp_delsimps ["NORMEQ_CONV", "lift_disj_eq", "lift_imp_disj"]

val _ = translation_extends "ag32Prog";
val _ = ml_translatorLib.use_sub_check true;

val _ = ml_translatorLib.ml_prog_update (ml_progLib.open_module "arm7Prog");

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

val _ = cml_trans (conv32_RHS integer_wordTheory.WORD_LEi);

val _ = cml_trans EncodeARMImmediate_eqn;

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

val d1 = Define ‘arm7_enc_Const n c = arm7_enc (Inst (Const n c))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Skip = arm7_enc (Inst Skip)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Loc n c = arm7_enc (Loc n c)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Call c = arm7_enc (Call c)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_JumpCmp_NotTest_Imm n c c0 =
                           arm7_enc (JumpCmp NotTest n (Imm c) c0)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_JumpCmp_NotLess_Imm n c c0 =
                           arm7_enc (JumpCmp NotLess n (Imm c) c0)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_JumpCmp_NotLower_Imm n c c0 =
                           arm7_enc (JumpCmp NotLower n (Imm c) c0)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_JumpCmp_NotEqual_Imm n c c0 =
                           arm7_enc (JumpCmp NotEqual n (Imm c) c0)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_JumpCmp_Test_Imm n c c0 =
                           arm7_enc (JumpCmp Test n (Imm c) c0)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_JumpCmp_Less_Imm n c c0 =
                           arm7_enc (JumpCmp Less n (Imm c) c0)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_JumpCmp_Lower_Imm n c c0 =
                           arm7_enc (JumpCmp Lower n (Imm c) c0)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_JumpCmp_Equal_Imm n c c0 =
                           arm7_enc (JumpCmp Equal n (Imm c) c0)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_JumpCmp_NotTest_Reg n c c0 =
                           arm7_enc (JumpCmp NotTest n (Reg c) c0)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_JumpCmp_NotLess_Reg n c c0 =
                           arm7_enc (JumpCmp NotLess n (Reg c) c0)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_JumpCmp_NotLower_Reg n c c0 =
                           arm7_enc (JumpCmp NotLower n (Reg c) c0)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_JumpCmp_NotEqual_Reg n c c0 =
                           arm7_enc (JumpCmp NotEqual n (Reg c) c0)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_JumpCmp_Test_Reg n c c0 =
                           arm7_enc (JumpCmp Test n (Reg c) c0)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_JumpCmp_Less_Reg n c c0 =
                           arm7_enc (JumpCmp Less n (Reg c) c0)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_JumpCmp_Lower_Reg n c c0 =
                           arm7_enc (JumpCmp Lower n (Reg c) c0)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_JumpCmp_Equal_Reg n c c0 =
                           arm7_enc (JumpCmp Equal n (Reg c) c0)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Jump c =
                           arm7_enc (Jump c)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_JumpReg c =
                           arm7_enc (JumpReg c)’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Mem_Store a b c =
                    arm7_enc (Inst (Mem Store a (Addr b c)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Mem_Store8 a b c =
                    arm7_enc (Inst (Mem Store8 a (Addr b c)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Mem_Store16 a b c =
                    arm7_enc (Inst (Mem Store16 a (Addr b c)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Mem_Store32 a b c =
                    arm7_enc (Inst (Mem Store32 a (Addr b c)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Mem_Load a b c =
                    arm7_enc (Inst (Mem Load a (Addr b c)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Mem_Load8 a b c =
                    arm7_enc (Inst (Mem Load8 a (Addr b c)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Mem_Load16 a b c =
                    arm7_enc (Inst (Mem Load16 a (Addr b c)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Mem_Load32 a b c =
                    arm7_enc (Inst (Mem Load32 a (Addr b c)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_SubOverflow a b c d =
                    arm7_enc (Inst (Arith (SubOverflow a b c d)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_AddOverflow a b c d =
                    arm7_enc (Inst (Arith (AddOverflow a b c d)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_AddCarry a b c d =
                    arm7_enc (Inst (Arith (AddCarry a b c d)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_LongMul a b c d =
                    arm7_enc (Inst (Arith (LongMul a b c d)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_LongDiv a b c d e =
                    arm7_enc (Inst (Arith (LongDiv a b c d e)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_IMul a b c d =
                    arm7_enc (Inst (Arith (IMul a b c d)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_IDiv a b c d =
                    arm7_enc (Inst (Arith (IDiv a b c d)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_Div a b c =
                    arm7_enc (Inst (Arith (Div a b c)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_Ror_Imm a b c =
                    arm7_enc (Inst (Arith (Shift Ror a b (Imm c))))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_Asr_Imm a b c =
                    arm7_enc (Inst (Arith (Shift Asr a b (Imm c))))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_Lsr_Imm a b c =
                    arm7_enc (Inst (Arith (Shift Lsr a b (Imm c))))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_Lsl_Imm a b c =
                    arm7_enc (Inst (Arith (Shift Lsl a b (Imm c))))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]

val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_Ror_Reg a b c =
                    arm7_enc (Inst (Arith (Shift Ror a b (Reg c))))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_Asr_Reg a b c =
                    arm7_enc (Inst (Arith (Shift Asr a b (Reg c))))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_Lsr_Reg a b c =
                    arm7_enc (Inst (Arith (Shift Lsr a b (Reg c))))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_Lsl_Reg a b c =
                    arm7_enc (Inst (Arith (Shift Lsl a b (Reg c))))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_Add_Imm a b c =
                    arm7_enc (Inst (Arith (Binop Add a b (Imm c))))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_Sub_Imm a b c =
                    arm7_enc (Inst (Arith (Binop Sub a b (Imm c))))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_And_Imm a b c =
                    arm7_enc (Inst (Arith (Binop And a b (Imm c))))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_Or_Imm a b c =
                    arm7_enc (Inst (Arith (Binop Or a b (Imm c))))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_Xor_Imm a b c =
                    arm7_enc (Inst (Arith (Binop Xor a b (Imm c))))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_Add_Reg a b c =
                    arm7_enc (Inst (Arith (Binop Add a b (Reg c))))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_Sub_Reg a b c =
                    arm7_enc (Inst (Arith (Binop Sub a b (Reg c))))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_And_Reg a b c =
                    arm7_enc (Inst (Arith (Binop And a b (Reg c))))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_Or_Reg a b c =
                    arm7_enc (Inst (Arith (Binop Or a b (Reg c))))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_Arith_Xor_Reg a b c =
                    arm7_enc (Inst (Arith (Binop Xor a b (Reg c))))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]

val d1 = CONJ d1 $ Define ‘arm7_enc_FPLess a b c =
                    arm7_enc (Inst (FP (FPLess a b c)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_FPLessEqual a b c =
                    arm7_enc (Inst (FP (FPLessEqual a b c)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_FPEqual a b c =
                    arm7_enc (Inst (FP (FPEqual a b c)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_FPAbs a b =
                    arm7_enc (Inst (FP (FPAbs a b)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_FPNeg a b =
                    arm7_enc (Inst (FP (FPNeg a b)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_FPSqrt a b =
                    arm7_enc (Inst (FP (FPSqrt a b)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_FPAdd a b c =
                    arm7_enc (Inst (FP (FPAdd a b c)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_FPSub a b c =
                    arm7_enc (Inst (FP (FPSub a b c)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_FPMul a b c =
                    arm7_enc (Inst (FP (FPMul a b c)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_FPDiv a b c =
                    arm7_enc (Inst (FP (FPDiv a b c)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_FPMov a b =
                    arm7_enc (Inst (FP (FPMov a b)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_FPToInt a b =
                    arm7_enc (Inst (FP (FPToInt a b)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_FPFromInt a b =
                    arm7_enc (Inst (FP (FPFromInt a b)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_FPMovToReg a b c =
                    arm7_enc (Inst (FP (FPMovToReg a b c)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_FPMovFromReg a b c =
                    arm7_enc (Inst (FP (FPMovFromReg a b c)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]
val d1 = CONJ d1 $ Define ‘arm7_enc_FPFma a b c =
                    arm7_enc (Inst (FP (FPFma a b c)))’
  |> SIMP_RULE std_ss [arm7_enc_thm,cases_defs,APPEND]

val def = arm7_enc_thm |> SIMP_RULE std_ss [APPEND] |> SIMP_RULE std_ss [GSYM d1];

val res = CONJUNCTS d1 |> map SPEC_ALL |> map cml_auto_trans;

val res = cml_trans def;

val res = cml_auto_trans (arm7_config_def |> SIMP_RULE std_ss[valid_immediate_def] |> gconv)

val _ = ml_translatorLib.ml_prog_update (ml_progLib.close_module NONE);

val _ = (ml_translatorLib.clean_on_exit := true);
