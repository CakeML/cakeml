(*
  Derives the form of the ARMv8 instruction encoder that arm8Prog
  translates. The derivation does not need the translator, so it is done in
  this theory, which can be built in parallel with the translations that come
  before arm8Prog.
*)
Theory arm8_enc_defs[no_sig_docs]
Ancestors
  arm8_target arm8
Libs
  preamble inliningLib

val _ = temp_delsimps ["NORMEQ_CONV", "lift_disj_eq", "lift_imp_disj"]

val _ = computeLib.upd_compset (fn c => computeLib.set_skip c “COND” (SOME 1));

Theorem IS_SOME_rw[local]:
  (if IS_SOME a then b else c) =
    case a of
    SOME v => b
  | NONE => c
Proof
  Cases_on`a`>>rw[IS_SOME_DEF]
QED

Theorem v2w_rw[local]:
  v2w [P] = if P then 1w else 0w
Proof
  rw[]>>EVAL_TAC
QED

(* TODO? more Manual rewrites to get rid of MachineCode type, which probably isn't that expensive *)

Theorem exh_machine_code[local]:
  ∀v f.
(case
  case v of
    (n,imms,immr) =>
      ARM8 (f n imms immr)
of
  ARM8 w => g w
| BadCode v3 => h) =
  case v of (n,imms,immr) =>
  g( f n imms immr)
Proof
  rw[]>>PairCases_on`v`>>rw[]
QED

Theorem LIST_BIND_option[local]:
  LIST_BIND (case P of NONE => a | SOME v => b v) f =
  case P of NONE => LIST_BIND a f | SOME v => LIST_BIND (b v) f
Proof
  Cases_on`P`>>rw[]
QED

Theorem LIST_BIND_pair[local]:
  LIST_BIND (case P of (l,r) => a l r) f =
  case P of (l,r) => LIST_BIND (a l r) f
Proof
  Cases_on`P`>>rw[]
QED

Theorem notw[local]:
  !a. ~a = (-1w ?? a)
Proof
  srw_tac[wordsLib.WORD_BIT_EQ_ss][]
QED

val defaults = [arm8_ast_def, arm8_encode_def, Encode_def,
  NoOperation_def, arm8_enc_mov_imm_def, e_data_def,
  EncodeLogicalOp_def, bop_enc_def, e_sf_def, v2w_rw,
  arm8_encode_fail_def, e_load_store_def, arm8_load_store_ast_def,
  e_LoadStoreImmediate_def, e_branch_def, asmSemTheory.is_test_def,
  cmp_cond_def, dfn'Hint_def,
  arm8_load_store_ast16_def, arm8_load_store_ast32_def];

val arm8_enc_thms =
  arm8_enc_def
  |> SIMP_RULE std_ss [FUN_EQ_THM]
  |> SIMP_RULE (srw_ss() ++ LET_ss ++
                DatatypeSimps.expand_type_quants_ss[``:asm``])[]
  |> CONJUNCTS
val arm8_enc1 = el 1 arm8_enc_thms
val arm8_enc2 = el 2 arm8_enc_thms
val arm8_enc3 = el 3 arm8_enc_thms
val arm8_enc4 = el 4 arm8_enc_thms
val arm8_enc5 = el 5 arm8_enc_thms
val arm8_enc6 = el 6 arm8_enc_thms

val arm8_enc1s =
  arm8_enc1
  |> SIMP_RULE (srw_ss() ++ LET_ss ++ DatatypeSimps.expand_type_quants_ss [``:inst``]) defaults
  |> CONJUNCTS

val arm8_enc1_1 = el 1 arm8_enc1s |> wc_simp |> we_simp |> gconv

val arm8_enc1_2 = el 2 arm8_enc1s |> SIMP_RULE (srw_ss()++LET_ss)
  ([Q.ISPEC `LIST_BIND` COND_RAND, Ntimes
  (Q.ISPEC`option_CASE`COND_RAND) 8,
  Q.ISPEC`arm8$MachineCode_CASE`COND_RAND, COND_RATOR, LIST_BIND_APPEND,
  IS_SOME_rw]@defaults) |> SIMP_RULE (srw_ss()) ([option_case_compute,
  Q.ISPEC`LIST_BIND`COND_RAND, COND_RATOR]@defaults) |> SIMP_RULE
  (srw_ss()) ((GSYM option_case_compute)::exh_machine_code::defaults)
  |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO,
  notw] |> gconv

val (binop::shift::rest) = el 3 arm8_enc1s |> SIMP_RULE (srw_ss() ++
  DatatypeSimps.expand_type_quants_ss [``:arith``]) [] |> CONJUNCTS

val (binopreg_aux::binopimm_aux::_) = binop |> SIMP_RULE (srw_ss() ++
  DatatypeSimps.expand_type_quants_ss [``:reg_imm``])
  [FORALL_AND_THM] |> CONJUNCTS |> map (SIMP_RULE (srw_ss() ++ LET_ss
  ++ DatatypeSimps.expand_type_quants_ss [``:asm$binop``]) [])

val binopreg = binopreg_aux |> CONJUNCTS |> map(fn th => th |>
  SIMP_RULE (srw_ss()++LET_ss) (defaults) |> wc_simp |> we_simp |>
  gconv |>SIMP_RULE std_ss [SHIFT_ZERO])

val binopregth = reconstruct_case
  ``arm8_enc (Inst (Arith (Binop b n n0 (Reg n'))))``
  (rand o rator o rator o rator o rand o rand o rand)
  (map (csethm 2) binopreg)

val binopimm = binopimm_aux |> CONJUNCTS |> map(fn th => th
  |> SIMP_RULE (srw_ss()++LET_ss)
               (Q.ISPEC`LIST_BIND`COND_RAND ::Q.ISPEC`arm8$Data_CASE`COND_RAND:: COND_RATOR :: word_mul_def :: defaults)
  |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO])
(*TODO: fix -- avoid MachineCode type*)

val binopimmth = reconstruct_case ``arm8_enc (Inst (Arith (Binop b n n0 (Imm i))))`` (rand o rator o rator o rator o rand o rand o rand) binopimm

val binopth = reconstruct_case ``arm8_enc(Inst (Arith (Binop b n n0 r)))`` (rand o rand o rand o rand) [binopregth,binopimmth];

val (shiftreg_aux::shiftimm_aux::_) = shift |> SIMP_RULE (srw_ss() ++
  DatatypeSimps.expand_type_quants_ss [``:reg_imm``])
  [FORALL_AND_THM] |> CONJUNCTS |> map (SIMP_RULE (srw_ss() ++ LET_ss ++
  DatatypeSimps.expand_type_quants_ss [``:shift``]) []);

val shiftreg = shiftreg_aux |> CONJUNCTS
  |> map(fn th => th
    |> SIMP_RULE (srw_ss()++LET_ss)
        (Q.ISPEC`(λ(f,n). P f n)` COND_RAND::
         Q.ISPEC`LIST_BIND`COND_RAND ::
         COND_RATOR :: defaults)
    |> SIMP_RULE (srw_ss()++LET_ss) ([LIST_BIND_option,LIST_BIND_pair]@defaults)
    |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]);

val shiftregth = reconstruct_case ``arm8_enc (Inst (Arith (Shift b n n0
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
         COND_RATOR :: defaults)
    |> SIMP_RULE (srw_ss()++LET_ss) ([LIST_BIND_option,LIST_BIND_pair]@defaults)
    |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]
    |> CONV_RULE (DEPTH_CONV num_shift_conv));

val shiftimmth = reconstruct_case ``arm8_enc (Inst (Arith (Shift b n n0
  (Imm i))))`` (rand o rator o rator o rator o rand o rand o rand) shiftimm;

val shiftth = reconstruct_case ``arm8_enc(Inst (Arith (Shift b n n0
  r)))`` (rand o rand o rand o rand) [shiftregth,shiftimmth];

val cons_cond = GEN_ALL (Q.ISPEC `CONS (h:arm8$instruction)` COND_RAND)

fun is_idiv th = can (find_term (same_const ``asm$IDiv``)) (concl th)

val arm8_enc1_3_aux = binopth :: shiftth :: map (fn th =>
  if is_idiv th then th
    |> SIMP_RULE (srw_ss()) (cons_cond :: Q.ISPEC`LIST_BIND`COND_RAND ::
                             COND_RATOR :: defaults)
    |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]
    |> SIMP_RULE (srw_ss()) (Q.ISPEC`LIST_BIND`COND_RAND :: COND_RATOR ::
                             defaults)
    |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]
  else th |>
SIMP_RULE (srw_ss()) defaults |> wc_simp |> we_simp |> gconv |>
SIMP_RULE std_ss [SHIFT_ZERO]) rest

val arm8_enc1_3 = reconstruct_case ``arm8_enc (Inst (Arith a))`` (rand
o rand o rand) arm8_enc1_3_aux;

val arm8_enc1_4_aux = el 4 arm8_enc1s |> SIMP_RULE (srw_ss() ++ LET_ss
  ++ DatatypeSimps.expand_type_quants_ss [``:addr``,``:memop``])
  ((Q.ISPEC`LIST_BIND` COND_RAND)::(Q.ISPEC`(λ(f,n). P f n)`
  COND_RAND)::COND_RATOR::defaults) |> wc_simp |> we_simp |> gconv |>
  SIMP_RULE std_ss [SHIFT_ZERO,word_mul_def] |> CONJUNCTS

val arm8_enc1_4 = reconstruct_case
  ``arm8_enc (Inst (Mem m n a))``
  (rand o rand o rand) [reconstruct_case
  ``arm8_enc (Inst (Mem m n (Addr n' i)))``
  (rand o rator o rator o rand o rand) arm8_enc1_4_aux];

val arm8_enc1_5_aux = el 5 arm8_enc1s
  |> SIMP_RULE (srw_ss() ++ LET_ss ++ DatatypeSimps.expand_type_quants_ss
                [``:fp``]) (arm8_fix_nan_ast_def :: e_fp_def :: defaults)
  |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]
  |> CONJUNCTS

val arm8_enc1_5 = reconstruct_case ``arm8_enc (Inst (FP f))``
  (rand o rand o rand) arm8_enc1_5_aux

val arm8_simp1 = reconstruct_case ``arm8_enc (Inst i)``
  (rand o rand) [arm8_enc1_1,arm8_enc1_2,arm8_enc1_3,arm8_enc1_4,arm8_enc1_5]

val arm8_simp2 = arm8_enc2 |> SIMP_RULE (srw_ss() ++ LET_ss) defaults
  |> wc_simp |> we_simp |> gconv

val arm8_enc3_aux = arm8_enc3
  |> SIMP_RULE (srw_ss() ++ DatatypeSimps.expand_type_quants_ss[``:reg_imm``])[FORALL_AND_THM]
  |> CONJUNCTS
  |> map (fn th => th
     |> SIMP_RULE (srw_ss() ++ LET_ss ++ DatatypeSimps.expand_type_quants_ss[``:cmp``])
                  (Q.ISPEC `LIST_BIND` COND_RAND:: COND_RATOR::defaults)
     |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]);

val arm8_enc3_1 = el 1 arm8_enc3_aux
val arm8_enc3_2 = el 2 arm8_enc3_aux

val arm8_enc3_1_th =
  arm8_enc3_1 |> CONJUNCTS
  |> reconstruct_case ``arm8_enc (JumpCmp c n (Reg n') i)``
     (rand o funpow 3 rator o rand)
  |> INST [``i:int`` |-> ``c0:int``]

val arm8_enc3_2_th =
  arm8_enc3_2 |> CONJUNCTS
  |> reconstruct_case ``arm8_enc (JumpCmp c n (Imm i) i')``
     (rand o funpow 3 rator o rand)
  |> INST [``i:int`` |-> ``c':int``, ``i':int`` |-> ``c0:int``]

val arm8_simp3 =
  reconstruct_case ``arm8_enc (JumpCmp c n r c0)`` (rand o rator o rand)
    [arm8_enc3_1_th,arm8_enc3_2_th]

val arm8_simp4 = arm8_enc4 |> SIMP_RULE (srw_ss() ++ LET_ss) defaults
|> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO,v2w_rw]

val arm8_simp5 = arm8_enc5 |> SIMP_RULE (srw_ss() ++ LET_ss) defaults
|> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]

val arm8_simp6 = arm8_enc6 |> SIMP_RULE (srw_ss() ++ LET_ss)
(Q.ISPEC`LIST_BIND`COND_RAND :: COND_RATOR ::word_mul_def :: defaults)
|> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO];

Theorem arm8_enc_thm = reconstruct_case ``arm8_enc i`` rand
[arm8_simp1,arm8_simp2,arm8_simp3,arm8_simp4,arm8_simp5,arm8_simp6]
