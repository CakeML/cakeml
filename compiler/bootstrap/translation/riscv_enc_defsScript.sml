(*
  Derives the form of the RISC-V instruction encoder that riscvProg
  translates. The derivation does not need the translator, so it is done in
  this theory, which can be built in parallel with the translations that come
  before riscvProg.
*)
Theory riscv_enc_defs[no_sig_docs]
Ancestors
  riscv_target riscv
Libs
  preamble inliningLib

val _ = temp_delsimps ["NORMEQ_CONV", "lift_disj_eq", "lift_imp_disj"]

val spec_word_bit1 = word_bit |> ISPEC``foo:word32`` |> SPEC``11n``|> SIMP_RULE std_ss [word_bit_test] |> CONV_RULE (wordsLib.WORD_CONV)
val spec_word_bit2 = word_bit |> ISPEC``foo:word64`` |> SPEC``31n``|> SIMP_RULE std_ss [word_bit_test] |> CONV_RULE (wordsLib.WORD_CONV)

Theorem v2w_rw:
  v2w [P] = if P then 1w else 0w
Proof
  rw[]>>EVAL_TAC
QED

val defaults = [riscv_ast_def, riscv_encode_def, Encode_def,
  Itype_def, opc_def, riscv_const32_def, Utype_def, Rtype_def,
  riscv_bop_r_def, riscv_bop_i_def, riscv_encode_fail_def,
  riscv_memop_def, Stype_def, UJtype_def, SBtype_def, riscv_shv_def];

val riscv_enc_thms =
  riscv_enc_def
  |> SIMP_RULE std_ss [FUN_EQ_THM]
  |> SIMP_RULE (srw_ss() ++ LET_ss ++ DatatypeSimps.expand_type_quants_ss[``:asm``])[]
  |> CONJUNCTS
val riscv_enc1 = el 1 riscv_enc_thms
val riscv_enc2 = el 2 riscv_enc_thms
val riscv_enc3 = el 3 riscv_enc_thms
val riscv_enc4 = el 4 riscv_enc_thms
val riscv_enc5 = el 5 riscv_enc_thms
val riscv_enc6 = el 6 riscv_enc_thms;

val riscv_enc1s =
  riscv_enc1
  |> SIMP_RULE (srw_ss() ++ LET_ss ++ DatatypeSimps.expand_type_quants_ss [``:inst``]) defaults
  |> CONJUNCTS;

val riscv_enc1_1 = el 1 riscv_enc1s |> wc_simp |> we_simp |> econv

val riscv_enc1_2 = el 2 riscv_enc1s
  |> SIMP_RULE (srw_ss()++LET_ss) ([Q.ISPEC `LIST_BIND` COND_RAND,COND_RATOR,
        LIST_BIND_APPEND,spec_word_bit1,spec_word_bit2]@defaults)
  |> wc_simp |> we_simp |> gconv  |> SIMP_RULE std_ss [SHIFT_ZERO]
  |> csethm 10;

val (binop::shift::rest) = el 3 riscv_enc1s |> SIMP_RULE (srw_ss() ++
  DatatypeSimps.expand_type_quants_ss [``:arith``]) [] |> CONJUNCTS;

val (binopreg_aux::binopimm_aux::_) = binop |> SIMP_RULE (srw_ss() ++
  DatatypeSimps.expand_type_quants_ss [``:reg_imm``])
  [FORALL_AND_THM] |> CONJUNCTS |> map (SIMP_RULE (srw_ss() ++ LET_ss
  ++ DatatypeSimps.expand_type_quants_ss [``:asm$binop``]) []);

val binopreg = binopreg_aux |> CONJUNCTS |> map(fn th => th |>
  SIMP_RULE (srw_ss()++LET_ss) (defaults) |> wc_simp |> we_simp |>
  gconv |>SIMP_RULE std_ss [SHIFT_ZERO]);

val binopregth = reconstruct_case
  ``riscv_enc (Inst (Arith (Binop b n n0 (Reg n'))))``
  (rand o rator o rator o rator o rand o rand o rand) (map (csethm 2) binopreg)

val binopimm = binopimm_aux |> CONJUNCTS |> map(fn th => th
  |> SIMP_RULE (srw_ss()++LET_ss)
               (Q.ISPEC`LIST_BIND`COND_RAND :: COND_RATOR :: word_mul_def :: defaults)
  |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]);

val binopimmth = reconstruct_case
  ``riscv_enc (Inst (Arith (Binop b n n0 (Imm i))))``
  (rand o rator o rator o rator o rand o rand o rand) binopimm

val binopth = reconstruct_case ``riscv_enc(Inst (Arith (Binop b n n0 r)))``
  (rand o rand o rand o rand) [binopregth,binopimmth];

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
         riscv_sh_def :: defaults)
    |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]);

val shiftregth = reconstruct_case ``riscv_enc (Inst (Arith (Shift b n n0
  (Reg n'))))`` (rand o rator o rator o rator o rand o rand o rand) shiftreg;

Theorem Num_shift_abs[local]:
  !i:int. Num i = Num (ABS i)
Proof
  metis_tac[integerTheory.Num_EQ_ABS,integerTheory.INT_ABS_ABS,
            integerTheory.INT_INJ]
QED

fun num_shift_conv tm =
  if intSyntax.is_Num tm andalso
     not (can (match_term ``ABS (i:int)``) (rand tm))
  then REWR_CONV Num_shift_abs tm
  else NO_CONV tm;

val shiftimm = shiftimm_aux |> CONJUNCTS
  |> map(fn th => th
    |> SIMP_RULE (srw_ss()++LET_ss)
        (Q.ISPEC`(λ(f,n). P f n)` COND_RAND::
         Q.ISPEC`LIST_BIND`COND_RAND ::
         COND_RATOR ::
         riscv_sh_def :: defaults)
    |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]
    |> CONV_RULE (DEPTH_CONV num_shift_conv));

val shiftimmth = reconstruct_case ``riscv_enc (Inst (Arith (Shift b n n0
  (Imm i))))`` (rand o rator o rator o rator o rand o rand o rand) shiftimm;

val shiftth = reconstruct_case ``riscv_enc(Inst (Arith (Shift b n n0
  r)))`` (rand o rand o rand o rand) [shiftregth,shiftimmth];

val cons_cond = GEN_ALL (Q.ISPEC `CONS (h:riscv$instruction)` COND_RAND)

fun is_idiv th = can (find_term (same_const ``asm$IDiv``)) (concl th)

val riscv_enc1_3_aux = binopth :: shiftth :: map (fn th =>
  if is_idiv th then th
    |> SIMP_RULE (srw_ss()) (cons_cond :: Q.ISPEC`LIST_BIND`COND_RAND ::
                             COND_RATOR :: defaults)
    |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]
    |> SIMP_RULE (srw_ss()) (Q.ISPEC`LIST_BIND`COND_RAND :: COND_RATOR ::
                             defaults)
    |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]
  else th |>
  SIMP_RULE (srw_ss()) defaults |> wc_simp |> we_simp |> gconv |>
  SIMP_RULE std_ss [SHIFT_ZERO]) rest;

val riscv_enc1_3 = reconstruct_case ``riscv_enc (Inst (Arith a))``
  (rand o rand o rand) riscv_enc1_3_aux;

val riscv_enc1_4_aux = el 4 riscv_enc1s |> SIMP_RULE (srw_ss() ++
  DatatypeSimps.expand_type_quants_ss [``:addr``,``:memop``])
  defaults |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss
  [SHIFT_ZERO] |> CONJUNCTS;

val riscv_enc1_4 = reconstruct_case ``riscv_enc (Inst (Mem m n a))``
  (rand o rand o rand) [reconstruct_case ``riscv_enc (Inst (Mem m n
  (Addr n' i)))`` (rand o rator o rator o rand o rand)
  riscv_enc1_4_aux];

Theorem notw2w:
  !a. ~w2w a = (-1w ?? (w2w a))
Proof
  srw_tac[wordsLib.WORD_BIT_EQ_ss][]
QED

val riscv_enc1_5 = el 5 riscv_enc1s;

val riscv_simp1 = reconstruct_case ``riscv_enc (Inst i)`` (rand o
  rand) [riscv_enc1_1, riscv_enc1_2, riscv_enc1_3, riscv_enc1_4,
  riscv_enc1_5] |> SIMP_RULE std_ss[notw2w, word_2comp_def,
  dimword_32, dimword_20] |> gconv;

Theorem if_eq1w[local]:
  ((if w2w (c ⋙ m && 1w:word64) = 1w:word20 then 1w:word1 else 0w) && 1w)
  =
  w2w (c ⋙ m && 1w)
Proof
  rw[]>>fs[]>>
  blastLib.FULL_BBLAST_TAC
QED

val riscv_simp2 = riscv_enc2 |> SIMP_RULE (srw_ss() ++ LET_ss) (Once
  COND_RAND::COND_RATOR::defaults) |> wc_simp |> we_simp |> gconv |>
  SIMP_RULE std_ss [SHIFT_ZERO, v2w_rw, if_eq1w, word_mul_def] |>
  gconv;

val riscv_enc3_aux = riscv_enc3
  |> SIMP_RULE (srw_ss() ++ DatatypeSimps.expand_type_quants_ss[``:reg_imm``])[FORALL_AND_THM]
  |> CONJUNCTS
  |> map (fn th => th
     |> SIMP_RULE (srw_ss() ++ LET_ss ++ DatatypeSimps.expand_type_quants_ss[``:cmp``])
                  (Q.ISPEC `LIST_BIND` COND_RAND:: COND_RATOR::word_bit_test::defaults)
     |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]);

val riscv_enc3_1 = el 1 riscv_enc3_aux |> SIMP_RULE std_ss [v2w_rw]
val riscv_enc3_2 = el 2 riscv_enc3_aux |> SIMP_RULE std_ss [v2w_rw]

val riscv_enc3_1_th =
  riscv_enc3_1 |> CONJUNCTS
  |> reconstruct_case ``riscv_enc (JumpCmp c n (Reg n') i)``
     (rand o funpow 3 rator o rand)
  |> INST [``i:int`` |-> ``c0:int``];

val riscv_enc3_2_th =
  riscv_enc3_2 |> CONJUNCTS
  |> reconstruct_case ``riscv_enc (JumpCmp c n (Imm i) i')``
     (rand o funpow 3 rator o rand)
  |> INST [``i:int`` |-> ``c':int``, ``i':int`` |-> ``c0:int``];

val riscv_simp3 =
  reconstruct_case ``riscv_enc (JumpCmp c n r c0)`` (rand o rator o rand)
    [riscv_enc3_1_th,riscv_enc3_2_th];

val riscv_simp4 = riscv_enc4 |> SIMP_RULE (srw_ss() ++ LET_ss) (Once
  COND_RAND::COND_RATOR::defaults)|> wc_simp |> we_simp |> gconv |>
  SIMP_RULE std_ss [SHIFT_ZERO, v2w_rw, if_eq1w, word_mul_def] |>
  gconv;

val riscv_simp5 = riscv_enc5 |> SIMP_RULE (srw_ss() ++ LET_ss)
defaults |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss
[SHIFT_ZERO]

val riscv_simp6 = riscv_enc6
  |> SIMP_RULE (srw_ss() ++ LET_ss) (Q.ISPEC`LIST_BIND`COND_RAND :: COND_RATOR ::word_mul_def :: defaults)
  |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]

Theorem riscv_enc_thm = reconstruct_case ``riscv_enc i`` rand
  [riscv_simp1, riscv_simp2, riscv_simp3, riscv_simp4, riscv_simp5,
  riscv_simp6]
