(*
  Derives the form of the x86-64 instruction encoder that x64Prog
  translates. The derivation does not need the translator, so it is done in
  this theory, which can be built in parallel with the translations that come
  before x64Prog.
*)
Theory x64_enc_defs[no_sig_docs]
Ancestors
  x64_target x64
Libs
  preamble inliningLib

val _ = temp_delsimps ["NORMEQ_CONV", "lift_disj_eq", "lift_imp_disj"]


Theorem v2w_rw[local]:
  v2w [P] = if P then 1w else 0w
Proof
  rw[]>>EVAL_TAC
QED

Theorem zreg2num_totalnum2zerg[local]:
  Zreg2num (total_num2Zreg n) = if n < 16 then n else 0
Proof
  EVAL_TAC>>IF_CASES_TAC>>fs[Zreg2num_num2Zreg]
QED

Theorem zreg2num_num2zerg_MOD8[local]:
  Zreg2num (num2Zreg (n MOD 8)) = n MOD 8
Proof
  `n MOD 8 < 8` by fs[] >>
  `n MOD 8 < 16` by DECIDE_TAC>>
  fs[Zreg2num_num2Zreg]
QED

Theorem n2w_MOD8_simps[local]:
  n2w (n MOD 8) :word4 >>> 3 = 0w /\
  (n2w (n MOD 8) :word4 && 7w) = n2w (n MOD 8) ∧
  BITS 3 0 (n MOD 8) =n MOD 8
Proof
  FULL_BBLAST_TAC>>
  `n MOD 8 < 8` by fs[]>>
  `n MOD 8 = 0 \/
  n MOD 8 = 1 \/
  n MOD 8 = 2 \/
  n MOD 8 = 3 \/
  n MOD 8 = 4 \/
  n MOD 8 = 5 \/
  n MOD 8 = 6 \/
  n MOD 8 = 7` by DECIDE_TAC>>
  fs[]
QED

Theorem Zbinop_name2num_x64_sh[local]:
  ∀s.Zbinop_name2num (x64_sh s) =
  case s of
    Lsl => 12
  | Lsr => 13
  | Asr => 15
  | Ror => 9
Proof
  Cases>>EVAL_TAC
QED

Theorem x64_sh_notZtest[local]:
  ∀s.(x64_sh s) ≠ Ztest
Proof
  Cases>>EVAL_TAC
QED

Theorem exh_if_collapse[local]:
  ((if P then Ztest else Zcmp) = Ztest) ⇔ P
Proof
  rw[]
QED

Theorem is_rax_zr_thm[local]:
  is_rax (Zr (total_num2Zreg n)) ⇔
  n = 0 ∨ n ≥ 16
Proof
  rw[is_rax_def]>>
  EVAL_TAC>>rw[]>>
  rpt(Cases_on`n`>>EVAL_TAC>>fs[]>>
  Cases_on`n'`>>EVAL_TAC>>fs[])
QED

Theorem eq_rcx_thm[local]:
  total_num2Zreg n = RCX <=> n = 1
Proof
  EVAL_TAC>>rw[]>>
  rpt(Cases_on`n`>>EVAL_TAC>>fs[]>>
  Cases_on`n'`>>EVAL_TAC>>fs[])
QED

(* commute list case, option case and if *)
Theorem case_ifs[local]:
  ((case
    if P then
      l1
    else l2
  of
    [] => A
  | ls => B ls) = if P then case l1 of [] => A | ls => B ls else case l2 of [] => A | ls => B ls)
Proof
  rw[]
QED

Theorem case_ifs2[local]:
  ((case
    if P then
      SOME (a,b,c)
    else NONE
  of
    NONE => A
  | SOME (a,b,c) => B a b c) = if P then B a b c else A)
Proof
  rw[]
QED

Theorem if_neq[local]:
  (if P then [x] else []) ≠ [] ⇔ P
Proof
  rw[]
QED

val fconv = SIMP_RULE (srw_ss()) [SHIFT_ZERO,case_ifs,case_ifs2,if_neq]

val defaults = [x64_ast_def, x64_encode_def, encode_def,
  e_gen_rm_reg_def, e_ModRM_def, e_opsize_def, e_imm32_def,
  rex_prefix_def, x64_dec_fail_def, e_opc_def, e_rax_imm_def,
  e_rm_imm_def, asmSemTheory.is_test_def, x64_cmp_def,
  e_opsize_imm_def, e_imm8_def, e_rm_imm8_def, not_byte_def,
  e_imm16_def, e_imm64_def, Zsize_width_def, x64_bop_def,
  zreg2num_totalnum2zerg, e_imm_8_32_def, Zbinop_name2num_x64_sh,
  x64_sh_notZtest, exh_if_collapse, is_rax_zr_thm, eq_rcx_thm]

val x64_enc_thms =
  x64_enc_def
  |> SIMP_RULE (srw_ss() ++ LET_ss ++ DatatypeSimps.expand_type_quants_ss[``:asm``])[]
  |> CONJUNCTS
val x64_enc1 = el 1 x64_enc_thms
val x64_enc2 = el 2 x64_enc_thms
val x64_enc3 = el 3 x64_enc_thms
val x64_enc4 = el 4 x64_enc_thms
val x64_enc5 = el 5 x64_enc_thms
val x64_enc6 = el 6 x64_enc_thms

val x64_enc1s = x64_enc1 |> SIMP_RULE (srw_ss() ++ LET_ss ++ DatatypeSimps.expand_type_quants_ss [``:inst``]) defaults |> CONJUNCTS

val x64_enc1_1 = el 1 x64_enc1s

Theorem simp_rw[local]:
  (if ((1w:word4 && n2w (if n < 16 then n else 0) ⋙ 3) = 1w) then 1w else 0w:word4) =
  (1w && n2w (if n < 16 then n else 0) ⋙ 3)
Proof
  rw[]>>fs[]>>
  blastLib.FULL_BBLAST_TAC
QED

Theorem LIST_BIND_rw[local]:
  list_CASE (LIST_BIND (if P then A else B) f) nil_case cons_case =
  if P then
    list_CASE (LIST_BIND A f) nil_case cons_case
  else
    list_CASE (LIST_BIND B f) nil_case cons_case
Proof
  rw[]
QED

Theorem COND_RAND_pair[local]:
  (λ(a,b). f a b) (if P then A else B) =
  (if P then (λ(a,b). f a b) A else (λ(a,b). f a b) B)
Proof
  rw[]
QED

val x64_enc1_2 = el 2 x64_enc1s
  |> REWRITE_RULE [LIST_BIND_rw]
  |> SIMP_RULE (srw_ss()) defaults
  |> wc_simp |> we_simp |> gconv
  |> bconv |> SIMP_RULE std_ss [SHIFT_ZERO,Q.ISPEC`Zsize_CASE`
 COND_RAND,COND_RATOR,Zsize_case_def,COND_RAND_pair] |> fconv |> SIMP_RULE
 std_ss[simp_rw] |> csethm 2;

val (binop::shift::rest) = el 3 x64_enc1s |> SIMP_RULE (srw_ss() ++
DatatypeSimps.expand_type_quants_ss [``:arith``]) [] |> CONJUNCTS;

val (binopreg_aux::binopimm_aux::_) = binop |> SIMP_RULE (srw_ss() ++
DatatypeSimps.expand_type_quants_ss [``:reg_imm``])
[FORALL_AND_THM] |> CONJUNCTS |> map (SIMP_RULE (srw_ss() ++ LET_ss ++
DatatypeSimps.expand_type_quants_ss [``:asm$binop``]) []);

(* TODO: simplify further? *) val binopreg = binopreg_aux |> CONJUNCTS
|> map(fn th => th |> SIMP_RULE (srw_ss()++LET_ss) ((Q.ISPEC
`x64_encode` COND_RAND) ::defaults) |> wc_simp |> we_simp |> gconv |>
bconv |> fconv);

val binopregth = reconstruct_case ``x64_enc (Inst (Arith (Binop b n n0
(Reg n'))))`` (rand o rator o rator o rator o rand o rand o rand) (map
(csethm 2) binopreg);

val binopimm = binopimm_aux |> CONJUNCTS |> map(fn th => th |>
SIMP_RULE (srw_ss()++LET_ss) ((Q.ISPEC `x64_encode` COND_RAND)
::defaults) |> wc_simp |> we_simp |> gconv |> bconv |> fconv);

val binopimmth = reconstruct_case ``x64_enc (Inst (Arith (Binop b n n0
(Imm i))))`` (rand o rator o rator o rator o rand o rand o rand) (map
(csethm 3) binopimm);

val binopth = reconstruct_case ``x64_enc(Inst (Arith (Binop b n n0
r)))`` (rand o rand o rand o rand) [binopregth,binopimmth];

val (shiftreg_aux::shiftimm_aux::_) = shift |> SIMP_RULE (srw_ss() ++
DatatypeSimps.expand_type_quants_ss [``:reg_imm``])
[FORALL_AND_THM] |> CONJUNCTS |> map (SIMP_RULE (srw_ss() ++ LET_ss ++
DatatypeSimps.expand_type_quants_ss [``:shift``]) []);

val shiftreg = shiftreg_aux |> CONJUNCTS
|> map(fn th => th |> SIMP_RULE (srw_ss()++LET_ss) ((Q.ISPEC
`x64_encode` COND_RAND) ::defaults) |> wc_simp |> we_simp |> gconv |>
bconv |> fconv);

val shiftregth = reconstruct_case ``x64_enc (Inst (Arith (Shift b n n0
(Reg n'))))`` (rand o rator o rator o rator o rand o rand o rand) (map
(csethm 2) shiftreg);

val shiftimm = shiftimm_aux |> CONJUNCTS |> map(fn th => th |>
SIMP_RULE (srw_ss()++LET_ss) ((Q.ISPEC `x64_encode` COND_RAND)
::defaults) |> wc_simp |> we_simp |> gconv |> bconv |> fconv);

val shiftimmth = reconstruct_case ``x64_enc (Inst (Arith (Shift b n n0
(Imm i))))`` (rand o rator o rator o rator o rand o rand o rand) (map
(csethm 3) shiftimm);

val shiftth = reconstruct_case ``x64_enc(Inst (Arith (Shift b n n0
r)))`` (rand o rand o rand o rand) [shiftregth,shiftimmth];

val x64_enc1_3_aux = binopth :: shiftth:: map (fn th => th |>
SIMP_RULE (srw_ss()) defaults |> wc_simp |> we_simp |> gconv |> bconv
|> fconv |> csethm 3) rest

val x64_enc1_3 = reconstruct_case ``x64_enc (Inst (Arith a))`` (rand o
rand o rand) x64_enc1_3_aux

val x64_enc1_4_aux = el 4 x64_enc1s |> SIMP_RULE (srw_ss() ++
DatatypeSimps.expand_type_quants_ss [``:addr``,``:memop``])
defaults |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss
[SHIFT_ZERO] |> CONJUNCTS

(*TODO: can commute the NONE and if *)
val x64_enc1_4 = reconstruct_case ``x64_enc (Inst (Mem m n a))`` (rand
o rand o rand) [reconstruct_case ``x64_enc (Inst (Mem m n (Addr n'
i)))`` (rand o rator o rator o rand o rand) (map (csethm 2 o fconv o
bconv) x64_enc1_4_aux)]

(* FP *)
val fp_defaults = [encode_sse_def,xmm_mem_to_rm_def,encode_sse_binop_def,
                   x64_fix_nan_ast_def]

val x64_enc1_5_aux = el 5 x64_enc1s |> SIMP_RULE (srw_ss() ++
  DatatypeSimps.expand_type_quants_ss [``:fp``]) (defaults @
  fp_defaults) |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss
  [SHIFT_ZERO,zreg2num_num2zerg_MOD8,n2w_MOD8_simps,w2w_n2w,
  dimindex_8,dimindex_4,pair_case_def,v2w_rw] |> gconv |> SIMP_RULE
  (srw_ss()) [] |> CONJUNCTS

val x64_enc1_5 = reconstruct_case ``x64_enc (Inst (FP f))`` (rand o
  rand o rand) x64_enc1_5_aux

val x64_simp1 = reconstruct_case ``x64_enc (Inst i)`` (rand o rand)
  [x64_enc1_1,x64_enc1_2,x64_enc1_3,x64_enc1_4,x64_enc1_5] |>
  SIMP_RULE std_ss [Q.ISPEC `Zbinop_name2num`
  COND_RAND,Zbinop_name2num_thm]

val x64_simp2 = x64_enc2 |> SIMP_RULE (srw_ss() ++ LET_ss) defaults |>
  wc_simp |> we_simp |> gconv |> bconv |> fconv

val x64_enc3_aux = x64_enc3
  |> SIMP_RULE (srw_ss() ++ DatatypeSimps.expand_type_quants_ss[``:reg_imm``])[FORALL_AND_THM]
  |> CONJUNCTS
  |> map (fn th => th
     |> SIMP_RULE (srw_ss() ++ LET_ss ++ DatatypeSimps.expand_type_quants_ss[``:cmp``])
                  (Q.ISPEC `LIST_BIND` COND_RAND:: COND_RATOR::word_bit_test::defaults)
     |> wc_simp |> we_simp |> gconv)

val x64_enc3_1 = el 1 x64_enc3_aux
val x64_enc3_2 = el 2 x64_enc3_aux |> SIMP_RULE (srw_ss()) [word_mul_def, Q.ISPEC `w2n` COND_RAND] |> gconv

val x64_enc3_1_th =
  x64_enc3_1 |> CONJUNCTS |> map (fconv o bconv)
  |> reconstruct_case ``x64_enc (JumpCmp c n (Reg n') i)``
     (rand o funpow 3 rator o rand)
  |> INST [``i:int`` |-> ``c0:int``]

(*bconv takes too long on this one*)
fun avoidp t =
if wordsSyntax.is_word_le t then
  let val (l,r) = wordsSyntax.dest_word_compare t in
    l ~~ ``0xFFFFFFFF80000000w:word64``
  end
else if is_conj t then
  let val(l,r) = dest_conj t in
    avoidp l andalso avoidp r
  end
else
  false

Theorem case_append[local]:
  (case a ++ [b;c] ++ d of [] => x | ls => ls) = a++[b;c]++d
Proof
  EVERY_CASE_TAC>>fs[]
QED

val x64_enc3_2_th =
  x64_enc3_2 |> CONJUNCTS
  |> map (csethm 2 o SIMP_RULE (srw_ss()) [case_append] o fconv o bconv_gen false avoidp)
  |> reconstruct_case ``x64_enc (JumpCmp c n (Imm i) i')``
     (rand o funpow 3 rator o rand)
  |> INST [``i:int`` |-> ``c':int``, ``i':int`` |-> ``c0:int``]

val x64_simp3 =
  reconstruct_case ``x64_enc (JumpCmp c n r c0)`` (rand o rator o rand)
    [x64_enc3_1_th,x64_enc3_2_th]

val x64_simp4 = x64_enc4 |> SIMP_RULE (srw_ss() ++ LET_ss) defaults |> wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO]

Theorem case_append2[local]:
  (case a ++ [b;c] of [] => e | ls => ls) = a++[b;c]
Proof
  EVERY_CASE_TAC>>fs[]
QED

val x64_simp5 = x64_enc5 |> SIMP_RULE (srw_ss() ++ LET_ss) defaults |>
wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO] |> bconv
|> fconv |> SIMP_RULE (srw_ss())[case_append2]

val x64_simp6 = x64_enc6 |> SIMP_RULE (srw_ss() ++ LET_ss) defaults |>
wc_simp |> we_simp |> gconv |> SIMP_RULE std_ss [SHIFT_ZERO] |>bconv
|> csethm 2

Theorem x64_enc_thm = reconstruct_case ``x64_enc i`` rand
[x64_simp1,x64_simp2,x64_simp3,x64_simp4,x64_simp5,x64_simp6]
