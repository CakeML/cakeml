(*
  Derives the form of the MIPS instruction encoder that mipsProg
  translates. The derivation does not need the translator, so it is done in
  this theory, which can be built in parallel with the translations that come
  before mipsProg.
*)
Theory mips_enc_defs[no_sig_docs]
Ancestors
  mips_target mips
Libs
  preamble inliningLib

val _ = temp_delsimps ["NORMEQ_CONV", "lift_disj_eq", "lift_imp_disj"]


val spec_word_bit = word_bit |> ISPEC``foo:word16`` |> SPEC``15n``|> SIMP_RULE std_ss [word_bit_test] |> CONV_RULE (wordsLib.WORD_CONV)

val defaults =
  [mips_ast_def,mips_encode_def,Encode_def,
   mips_bop_r_def, mips_bop_i_def, mips_memop_def,
   mips_encode_fail_def,
   form1_def,form2_def,form3_def,form4_def,form5_def,form6_def,
   mips_fp_cmp_def,COP1Encode_def]

val mips_enc_thms =
  mips_enc_def
  |> SIMP_RULE std_ss [FUN_EQ_THM]
  |> SIMP_RULE (srw_ss() ++ LET_ss ++ DatatypeSimps.expand_type_quants_ss[``:asm``])[]
  |> CONJUNCTS
val mips_enc1 = el 1 mips_enc_thms
val mips_enc2 = el 2 mips_enc_thms
val mips_enc3 = el 3 mips_enc_thms
val mips_enc4 = el 4 mips_enc_thms
val mips_enc5 = el 5 mips_enc_thms
val mips_enc6 = el 6 mips_enc_thms

val mips_enc1s =
  mips_enc1
  |> SIMP_RULE (srw_ss() ++ LET_ss ++ DatatypeSimps.expand_type_quants_ss [``:inst``]) defaults
  |> CONJUNCTS

val mips_enc1_1 = el 1 mips_enc1s
val mips_enc1_2 = el 2 mips_enc1s
  |> SIMP_RULE (srw_ss()++LET_ss) ([Ntimes COND_RAND 5,COND_RATOR,spec_word_bit]@defaults)
  |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]
  |> csethm 5

val (binop::shift::rest) = el 3 mips_enc1s |> SIMP_RULE (srw_ss() ++ DatatypeSimps.expand_type_quants_ss [``:arith``]) [] |> CONJUNCTS

val (binopreg_aux::binopimm_aux::_) = binop |> SIMP_RULE (srw_ss() ++
  DatatypeSimps.expand_type_quants_ss [``:reg_imm``])
  [FORALL_AND_THM] |> CONJUNCTS |> map (SIMP_RULE (srw_ss() ++ LET_ss
  ++ DatatypeSimps.expand_type_quants_ss [``:asm$binop``]) [])

val binopreg = binopreg_aux |> CONJUNCTS |> map(fn th => th |>
  SIMP_RULE (srw_ss()++LET_ss) (defaults) |> wc_simp |> we_simp |>
  gconv |>SIMP_RULE std_ss [SHIFT_ZERO])

val binopregth = reconstruct_case ``mips_enc (Inst (Arith (Binop b n
  n0 (Reg n'))))`` (rand o rator o rator o rator o rand o rand o rand)
  (map (csethm 2) binopreg)

val binopimm = binopimm_aux |> CONJUNCTS |> map(fn th => th
  |> SIMP_RULE (srw_ss()++LET_ss)
               (Q.ISPEC`LIST_BIND`COND_RAND :: COND_RATOR :: word_mul_def :: defaults)
  |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO])

val binopimmth = reconstruct_case ``mips_enc (Inst (Arith (Binop b n n0 (Imm i))))`` (rand o rator o rator o rator o rand o rand o rand) binopimm

val binopth = reconstruct_case ``mips_enc(Inst (Arith (Binop b n n0 r)))`` (rand o rand o rand o rand) [binopregth,binopimmth]

val (shiftreg_aux::shiftimm_aux::_) = shift |> SIMP_RULE (srw_ss() ++
  DatatypeSimps.expand_type_quants_ss [``:reg_imm``])
  [FORALL_AND_THM] |> CONJUNCTS |> map (SIMP_RULE (srw_ss() ++ LET_ss ++
  DatatypeSimps.expand_type_quants_ss [``:shift``]) []);

val shiftreg = shiftreg_aux |> CONJUNCTS
  |> map(fn th => th
    |> SIMP_RULE (srw_ss()++LET_ss)
        (Q.ISPEC`(λ(f,n). P f n)` COND_RAND::
         Q.ISPEC`LIST_BIND`COND_RAND ::
         COND_RATOR ::
         mips_sh32_def :: mips_sh_def :: defaults)
    |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]);

val shiftregth = reconstruct_case ``mips_enc (Inst (Arith (Shift b n n0
  (Reg n'))))`` (rand o rator o rator o rator o rand o rand o rand) shiftreg;

val shiftimm = shiftimm_aux |> CONJUNCTS
  |> map(fn th => th
    |> SIMP_RULE (srw_ss()++LET_ss)
        (Q.ISPEC`(λ(f,n). P f n)` COND_RAND::
         Q.ISPEC`LIST_BIND`COND_RAND ::
         COND_RATOR ::
         mips_sh32_def :: mips_sh_def :: defaults)
    |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]);

val shiftimmth = reconstruct_case ``mips_enc (Inst (Arith (Shift b n n0
  (Imm i))))`` (rand o rator o rator o rator o rand o rand o rand) shiftimm;

val shiftth = reconstruct_case ``mips_enc(Inst (Arith (Shift b n n0
  r)))`` (rand o rand o rand o rand) [shiftregth,shiftimmth]

val mips_enc1_3_aux = binopth :: shiftth :: map (fn th => th |>
SIMP_RULE (srw_ss()) defaults |> wc_simp |> we_simp |> gconv |>
SIMP_RULE std_ss [SHIFT_ZERO]) rest

val mips_enc1_3 = reconstruct_case ``mips_enc (Inst (Arith a))`` (rand
o rand o rand) mips_enc1_3_aux

val mips_enc1_4_aux = el 4 mips_enc1s |> SIMP_RULE (srw_ss() ++
DatatypeSimps.expand_type_quants_ss [``:addr``,``:memop``])
defaults |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss
[SHIFT_ZERO] |> CONJUNCTS

val mips_enc1_4 = reconstruct_case ``mips_enc (Inst (Mem m n a))``
(rand o rand o rand) [reconstruct_case ``mips_enc (Inst (Mem m n (Addr
n' i)))`` (rand o rator o rator o rand o rand) mips_enc1_4_aux]

val mips_enc1_5_aux = el 5 mips_enc1s |> SIMP_RULE (srw_ss() ++
DatatypeSimps.expand_type_quants_ss [``:fp``]) defaults |> wc_simp |>
we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO] |> CONJUNCTS

val mips_enc1_5 = reconstruct_case ``mips_enc (Inst (FP f))`` (rand o
rand o rand) mips_enc1_5_aux

val mips_simp1 = reconstruct_case ``mips_enc (Inst i)`` (rand o rand)
[mips_enc1_1,mips_enc1_2,mips_enc1_3,mips_enc1_4,mips_enc1_5]

val mips_simp2 = mips_enc2 |> SIMP_RULE (srw_ss() ++ LET_ss) (Once
COND_RAND::COND_RATOR::defaults) |> wc_simp |> we_simp |> gconv |>
SIMP_RULE std_ss [SHIFT_ZERO]

val mips_enc3_aux = mips_enc3
  |> SIMP_RULE (srw_ss() ++ DatatypeSimps.expand_type_quants_ss[``:reg_imm``])[FORALL_AND_THM]
  |> CONJUNCTS
  |> map (fn th => th
     |> SIMP_RULE (srw_ss() ++ LET_ss ++ DatatypeSimps.expand_type_quants_ss[``:cmp``])
                  (mips_cmp_def::defaults)
     |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO])

val mips_enc3_1 = el 1 mips_enc3_aux
val mips_enc3_2 = el 2 mips_enc3_aux

val mips_enc3_1_th =
  mips_enc3_1 |> CONJUNCTS
  |> reconstruct_case ``mips_enc (JumpCmp c n (Reg n') i)``
     (rand o funpow 3 rator o rand)
  |> INST [``i:int`` |-> ``c0:int``]

val mips_enc3_2_th =
  mips_enc3_2 |> CONJUNCTS
  |> reconstruct_case ``mips_enc (JumpCmp c n (Imm i) i')``
     (rand o funpow 3 rator o rand)
  |> INST [``i:int`` |-> ``c':int``, ``i':int`` |-> ``c0:int``]

val mips_simp3 =
  reconstruct_case ``mips_enc (JumpCmp c n r c0)`` (rand o rator o rand)
    [mips_enc3_1_th,mips_enc3_2_th]

val mips_simp4 = mips_enc4 |> SIMP_RULE (srw_ss() ++ LET_ss) (Once
COND_RAND::COND_RATOR::defaults) |> wc_simp |> we_simp |> gconv |>
SIMP_RULE std_ss [SHIFT_ZERO]

val mips_simp5 = mips_enc5 |> SIMP_RULE (srw_ss() ++ LET_ss) defaults
|> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]

val mips_simp6 = mips_enc6
  |> SIMP_RULE (srw_ss() ++ LET_ss) (Q.ISPEC`LIST_BIND`COND_RAND :: COND_RATOR :: defaults)
  |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]

Theorem mips_enc_thm = reconstruct_case ``mips_enc i`` rand
[mips_simp1,mips_simp2,mips_simp3,mips_simp4,mips_simp5,mips_simp6]
