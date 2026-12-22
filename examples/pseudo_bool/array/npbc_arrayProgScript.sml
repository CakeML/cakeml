(*
  Refine npbc_list to npbc_array
*)
Theory npbc_arrayProg
Libs
  preamble basis MapProgLib
Ancestors
  UnsafeProg UnsafeProof input_lexProg npbc npbc_slot npbc_list pb_parse
  array_ofProof ccnf_arith ccnf_dm mlint

val _ = hide_environments true;
val _ = translation_extends"input_lexProg";

val _ = MapProgLib.add_fmap_for_cmp miscTheory.TotOrd_num_cmp;

Quote add_cakeml:
  exception Fail string;
End

val fail = get_exn_conv ``«Fail»``

Definition Fail_exn_def:
  Fail_exn v = (∃s sv. v = Conv (SOME ^fail) [sv] ∧ STRING_TYPE s sv)
End

val _ = register_type ``:'a constr``

Theorem EqualityType_NPBC_CHECK_CONSTR_TYPE[simp]:
  EqualityType (NPBC_CHECK_CONSTR_TYPE NUM)
Proof
  ‘EqualityType (APP_LIST_TYPE (PAIR_TYPE NUM (PBC_LIT_TYPE NUM)))’
    by simp (eq_lemmas())>>
  simp (eq_lemmas())
QED

val _ = register_type ``:lstep ``
val _ = register_type ``:sstep ``

Definition format_failure_def:
  format_failure (lno:num) s =
  «c Checking failed for top-level proof step starting at line: » ^ toString lno ^ « (error may be in subproofs). Reason: » ^ s ^ «\n»
End

val r = cml_trans format_failure_def;

val r = cml_trans OPTION_MAP2_DEF;

(* Translate steps in check_cutting *)
val r = cml_trans listTheory.REV_DEF;
val r = cml_trans offset_def;

val r = cml_trans add_terms_def;
val r = cml_trans add_listsLR_def;
val r = cml_trans add_listsLR_thm;
val r = cml_trans (add_def |> REWRITE_RULE [GSYM ml_translatorTheory.sub_check_def]);

Theorem multiply_eq[local]:
  multiply c k =
  if k = 1 then c else
  let (l,n) = c in
  if k = 0 then ([],0) else
    (MAP (λ(c,v). (c * &k,v)) l,n * &k)
Proof
  Cases_on `c`>>rw[multiply_def]>>
  fs[GSYM LAMBDA_PROD,MAP_ID]
QED

val r = cml_trans multiply_eq;
val r = cml_trans minus_def;

val r = cml_trans_pre "iq_pre" IQ_def;
val r = cml_trans_pre "div_ceiling_pre" div_ceiling_def;
val r = cml_trans_pre "div_ceiling_up_pre" div_ceiling_up_def;
val r = cml_trans_pre "divide_pre" divide_def;

val r = cml_trans strip_zero_def;

val r = cml_trans_pre "cg_offset_pre" cg_offset_def;

val cg_offset_pre_def = fetch "-" "cg_offset_pre_def";

val cg_offset_pre = Q.prove(
  `∀x y. y ≠ 0 ⇒ cg_offset_pre x y`,
  ho_match_mp_tac cg_offset_ind>>
  rw[]>>
  simp[Once cg_offset_pre_def]) |> update_precondition;

val r = cml_trans_pre "var_divide_pre" var_divide_def;

val r = cml_trans_pre "mir_coeff_pre" mir_coeff_def;

val r = cml_trans_pre "mir_pre" mir_def;

val r = cml_trans var_form_offset_def;
val r = cml_trans integerTheory.INT_MIN;
val r = cml_trans_pre "var_mir_coeff_pre" var_mir_coeff_def;

val var_mir_coeff_pre = Q.prove(
  `∀x y z. y ≠ 0 ⇒ var_mir_coeff_pre x y z`,
  EVAL_TAC>>rw[]>>
  intLib.ARITH_TAC) |> update_precondition;

val r = cml_trans_pre "var_mir_pre" var_mir_def;

val divide_pre = Q.prove(
  `∀x y. divide_pre x y ⇔ y ≠ 0`,
  Cases>>
  EVAL_TAC>>
  rw[EQ_IMP_THM]>>
  intLib.ARITH_TAC
  ) |> update_precondition

val var_divide_pre = Q.prove(
  `∀x y. var_divide_pre x y ⇔ y ≠ 0`,
  Cases>>
  EVAL_TAC>>
  rw[EQ_IMP_THM]>>
  rw[]>>gvs[]
  >- (irule cg_offset_pre>>fs[])
  >- intLib.ARITH_TAC
  >- intLib.ARITH_TAC
  >- (irule cg_offset_pre>>fs[])
  >- intLib.ARITH_TAC) |> update_precondition;

val mir_pre = Q.prove(
  `∀x y. mir_pre x y ⇔ y ≠ 0`,
  Cases>>
  EVAL_TAC>>
  rw[EQ_IMP_THM]>>
  rw[]>>gvs[]
  >- (irule INT_MOD_nat_nn>>fs[])
  >- intLib.ARITH_TAC
  >- (irule INT_MOD_nat_nn>>fs[])) |> update_precondition;

val var_mir_pre = Q.prove(
  `∀x y. var_mir_pre x y ⇔ y ≠ 0`,
  Cases>>
  EVAL_TAC>>
  rw[EQ_IMP_THM]>>
  rw[]>>gvs[]
  >- intLib.ARITH_TAC
  >- (irule INT_MOD_nat_nn>>fs[])) |> update_precondition;

val r = cml_trans_pre "do_divide_pre" npbc_checkTheory.do_divide_def;

val do_divide_pre = Q.prove(
  `do_divide_pre dty x y ⇔ y ≠ 0`,
  EVAL_TAC>>
  Cases_on`dty`>>rw[]) |> update_precondition;

Definition sat_map_def:
  (sat_map (nn:int) [] = []) ∧
  (sat_map nn (cv::rest) =
    let
      rest' = sat_map nn rest;
      (c,v) = cv
    in
      if c < 0 then
        let nnn = -nn in
          if nnn <= c then
            if rest' = []
            then rest' else cv::rest'
          else
            (nnn,v)::
              if rest' = [] then rest else rest'
      else
        if c <= nn then
          if rest' = []
          then rest'
          else cv::rest'
        else
          (nn,v)::
            if rest' = [] then rest else rest')
End

Theorem sat_map_eq_MAP:
  ∀l l'.
  0 < nn ∧
  sat_map nn l = l' ⇒
  if sat_map nn l = []
  then
    MAP (λ(c,v). (abs_min c (Num (ABS nn)),v)) l = l
  else
    MAP (λ(c,v). (abs_min c (Num (ABS nn)),v)) l = l'
Proof
  Induct
  >- rw[sat_map_def]>>
  rpt gen_tac>> strip_tac>>
  Cases_on`h`>>
  rename1`(c,v)`>>
  gvs[sat_map_def,abs_min_def]>>
  every_case_tac>>gvs[]>>
  intLib.ARITH_TAC
QED

Theorem saturate_eq:
  saturate(l,n) =
  if n ≤ 0 then ([],n)
  else
    let l' = sat_map n l in
    if l' = [] then (l,n)
    else (l',n)
Proof
  rw[saturate_def]>>
  gvs[integerTheory.INT_NOT_LE]>>
  drule sat_map_eq_MAP>>
  disch_then (qspecl_then[`l`,`sat_map n l`] mp_tac)>>
  rw[]
QED

val r = cml_trans sat_map_def;
val r = cml_trans saturate_eq;

val r = cml_trans integerTheory.INT_ABS;

val r = cml_trans (weaken_aux_def |> REWRITE_RULE [GSYM ml_translatorTheory.sub_check_def]);

val r = cml_trans weaken_def;

val res = cml_trans npbc_checkTheory.mk_strict_aux_def;
val res = cml_trans npbc_checkTheory.mk_strict_def;
val res = cml_trans npbc_checkTheory.mk_strict_sorted_num_def;

val r = cml_trans npbc_checkTheory.weaken_sorted_def;

val r = cml_trans npbc_checkTheory.fuse_weaken_def;
val r = cml_trans npbc_checkTheory.sing_lit_def;
val r = cml_trans npbc_checkTheory.clean_triv_def;

val r = cml_trans npbc_checkTheory.bal_add_round_def;
val r = cml_trans npbc_checkTheory.bal_add_def;

Definition lookup_err_string_def:
  lookup_err_string b =
    if b then
      «invalid core constraint id: »
    else «invalid constraint id: »
End

val r = cml_trans lookup_err_string_def;

(* Overload notation for long _TYPE relations *)
Overload "constraint_TYPE" = ``PAIR_TYPE (LIST_TYPE (PAIR_TYPE INT NUM)) INT``
Overload "bconstraint_TYPE" = ``PAIR_TYPE constraint_TYPE BOOL``

val NPBC_CHECK_CONSTR_TYPE_def = fetch "-" "NPBC_CHECK_CONSTR_TYPE_def";
val PBC_LIT_TYPE_def = fetch "-" "PBC_LIT_TYPE_def"

(* Stored constraints *)
val _ = register_type ``:slot``;

val SLOT_TYPE_def = fetch "-" "NPBC_SLOT_SLOT_TYPE_def";

(* A slot held in the formula array: well-formed (wf_slot), which bounds the
  unchecked reads of the slot functions and the small arithmetic on it *)
Definition fslot_TYPE_def:
  fslot_TYPE s v ⇔ wf_slot s ∧ NPBC_SLOT_SLOT_TYPE s v
End

Theorem fslot_TYPE_Empty[simp]:
  fslot_TYPE Empty v ⇔ NPBC_SLOT_SLOT_TYPE Empty v
Proof
  simp[fslot_TYPE_def,wf_slot_def]
QED

Theorem ARRAY_OF_fslot_HPROP_INJ[hprop_inj]:
  HPROP_INJ (ARRAY_OF fslot_TYPE av xs) (ARRAY_OF fslot_TYPE av xs') (xs' = xs)
Proof
  irule ARRAY_OF_HPROP_INJ>>
  `∀x y v. INT x v ∧ INT y v ⇒ x = y` by
    metis_tac[EqualityType_NUM_BOOL,EqualityType_def]>>
  `∀x y v. NUM x v ∧ NUM y v ⇒ x = y` by
    metis_tac[EqualityType_NUM_BOOL,EqualityType_def]>>
  `∀x y v. VECTOR_TYPE INT x v ∧ VECTOR_TYPE INT y v ⇒ x = y` by
    metis_tac[VECTOR_TYPE_inj]>>
  `∀x y v. VECTOR_TYPE NUM x v ∧ VECTOR_TYPE NUM y v ⇒ x = y` by
    metis_tac[VECTOR_TYPE_inj]>>
  `∀x y v. BOOL x v ∧ BOOL y v ⇒ x = y` by
    metis_tac[EqualityType_NUM_BOOL,EqualityType_def]>>
  Cases>>Cases>>
  rw[fslot_TYPE_def,SLOT_TYPE_def]>>
  metis_tac[]
QED

Theorem ARRAY_OF_fslot_TYPE_wf:
  ARRAY_OF fslot_TYPE fmlv fmlls =
  ARRAY_OF fslot_TYPE fmlv fmlls * &EVERY wf_slot fmlls
Proof
  irule ARRAY_OF_EVERY>>
  simp[fslot_TYPE_def]
QED

(* The value of a nullary constructor, as a closed fact A c cv *)
fun conv_fact ths tm =
  SIMP_CONV (srw_ss()) ths tm |> iffRL |> Q.GEN `v` |> SIMP_RULE bool_ss [];

Theorem BOOL_True_Conv =
  REWRITE_RULE [semanticPrimitivesTheory.bool_type_num_def] BOOL_T_Conv;
Theorem BOOL_False_Conv =
  REWRITE_RULE [semanticPrimitivesTheory.bool_type_num_def] BOOL_F_Conv;
Theorem LIST_TYPE_NIL_Conv =
  conv_fact [LIST_TYPE_def] ``LIST_TYPE (a:'a->v->bool) [] v`` |> Q.GEN `a`;
Theorem fslot_TYPE_Empty_Conv =
  conv_fact [SLOT_TYPE_def] ``fslot_TYPE Empty v``;

val empty_v = rand (concl fslot_TYPE_Empty_Conv);

(* Array.lookup on the formula array, with default Empty *)
Theorem fslot_lookup_spec:
  ∀xs av n nv dv.
  NUM n nv ∧ dv = ^empty_v ⇒
  app (p:'ffi ffi_proj) Array_lookup_v [av; dv; nv]
    (ARRAY_OF fslot_TYPE av xs)
    (POSTv v. &fslot_TYPE (any_el n xs Empty) v * ARRAY_OF fslot_TYPE av xs)
Proof
  rw[]>>
  irule ARRAY_OF_lookup_spec>>
  simp[fslot_TYPE_Empty_Conv]
QED

Theorem LIST_TYPE_fslot_TYPE:
  ∀l v.
  LIST_TYPE fslot_TYPE l v ⇔
  LIST_TYPE NPBC_SLOT_SLOT_TYPE l v ∧ EVERY wf_slot l
Proof
  Induct>>rw[LIST_TYPE_def,fslot_TYPE_def]>>
  metis_tac[]
QED

val r = cml_trans sum_max_abs_def;
val r = cml_trans terms_fst_def;
val r = cml_trans terms_snd_def;
val r = cml_trans terms_neg_fst_def;
val r = cml_trans enc_thm;

val r = cml_trans_pre "dec_terms_pre" dec_terms_def;
val r = cml_trans_pre "dec_pre" dec_def;

Theorem dec_terms_pre[local]:
  ∀i cs vs acc.
  i ≤ length cs ∧ i ≤ length vs ⇒ dec_terms_pre cs vs i acc
Proof
  Induct>>
  rw[]>>
  simp[Once (fetch "-" "dec_terms_pre_def")]
QED

Theorem dec_pre:
  wf_slot s ⇒ dec_pre s
Proof
  Cases_on`s`>>
  rw[fetch "-" "dec_pre_def",wf_slot_def]>>
  irule dec_terms_pre>>
  simp[]
QED

val r = cml_trans_pre "vterms_pre" vterms_def;
val r = cml_trans_pre "vmerge_pre" vmerge_def;
val r = cml_trans_pre "lmerge_pre" lmerge_def;
val r = cml_trans_pre "abs_sum_pre" abs_sum_def;
val r = cml_trans_pre "lmerge_round_pre" lmerge_round_def;
val r = cml_trans_pre "bal_lmerge_pre" bal_lmerge_def;
val r = cml_trans vstart_def;
val r = cml_trans_pre "lincomb_r1_pre" lincomb_r1_def;
val r = cml_trans lincomb_bound_def;
val r = cml_trans_pre "merge_degree_pre" merge_degree_def;
val r = cml_trans_pre "lincomb_slow_pre" lincomb_slow_def;
val r = cml_trans_pre "lincomb_eval_pre" lincomb_eval_def;

(* The small-arithmetic preconditions of the merge kernels: indices within
  their vectors, coefficients, their products and sums, and variables
  below 2 ** 30 *)

Theorem vterms_pre_thm:
  ∀cs vs i k.
  i ≤ length vs ∧ length cs = length vs ∧ ABS k < 2 ** 30 ∧
  (∀j. i ≤ j ∧ j < length vs ⇒
    ABS (sub cs j) < 2 ** 30 ∧ ABS (k * sub cs j) < 2 ** 30) ⇒
  vterms_pre cs vs i k
Proof
  ho_match_mp_tac vterms_ind>>
  rw[]>>
  simp[Once (fetch "-" "vterms_pre_def")]>>
  rw[smallnum_lt_vec_def,smallnum_add_vec_def]>>
  qpat_x_assum`∀j. _ ⇒ ABS _ < _ ∧ _` (qspec_then`i` mp_tac)>>
  simp[]>>
  intLib.ARITH_TAC
QED

Theorem vmerge_pre_thm:
  ∀cs1 vs1 i k1 cs2 vs2 j k2.
  i ≤ length vs1 ∧ length cs1 = length vs1 ∧
  j ≤ length vs2 ∧ length cs2 = length vs2 ∧
  ABS k1 < 2 ** 30 ∧ ABS k2 < 2 ** 30 ∧ B1 + B2 < 2 ** 30 ∧
  (∀x. i ≤ x ∧ x < length vs1 ⇒
    ABS (sub cs1 x) < 2 ** 30 ∧ ABS (k1 * sub cs1 x) ≤ &B1 ∧
    sub vs1 x < 2 ** 30) ∧
  (∀x. j ≤ x ∧ x < length vs2 ⇒
    ABS (sub cs2 x) < 2 ** 30 ∧ ABS (k2 * sub cs2 x) ≤ &B2 ∧
    sub vs2 x < 2 ** 30) ⇒
  vmerge_pre cs1 vs1 i k1 cs2 vs2 j k2
Proof
  ho_match_mp_tac vmerge_ind>>
  rw[]>>
  simp[Once (fetch "-" "vmerge_pre_def")]>>
  rw[smallnum_lt_vec_def,smallnum_add_vec_def,smallnum_lt_def]>>
  simp[smallint_add_def,smallint_mul_def]
  >~ [`vterms_pre cs1`] >- (
    irule vterms_pre_thm>>
    rw[]>>
    qpat_x_assum`∀x. _ ≤ x ∧ x < length vs1 ⇒ _` drule_all>>
    rw[]>>
    irule integerTheory.INT_LET_TRANS>>
    qexists_tac`&B1`>>
    simp[])
  >~ [`vterms_pre cs2`] >- (
    irule vterms_pre_thm>>
    rw[]>>
    qpat_x_assum`∀x. _ ≤ x ∧ x < length vs2 ⇒ _` drule_all>>
    rw[]>>
    irule integerTheory.INT_LET_TRANS>>
    qexists_tac`&B2`>>
    simp[])>>
  qpat_x_assum`∀x. _ ≤ x ∧ x < length vs1 ⇒ _` (qspec_then`i` mp_tac)>>
  qpat_x_assum`∀x. _ ≤ x ∧ x < length vs2 ⇒ _` (qspec_then`j` mp_tac)>>
  simp[]>>
  intLib.ARITH_TAC
QED

Theorem lmerge_pre_thm:
  ∀xs ys.
  lslack xs + lslack ys < 2 ** 30 ∧
  EVERY (λ(c,v). v < 2 ** 30) xs ∧ EVERY (λ(c,v). v < 2 ** 30) ys ⇒
  lmerge_pre xs ys
Proof
  ho_match_mp_tac lmerge_ind>>
  rpt strip_tac>>
  simp[Once (fetch "-" "lmerge_pre_def")]>>
  rw[]>>
  gvs[lslack_def,smallnum_lt_def,smallint_add_def]>>
  qpat_x_assum`Num _ + _ < _` mp_tac>>
  intLib.ARITH_TAC
QED

Theorem lmerge_round_pre_thm:
  ∀L.
  SUM (MAP lslack L) < 2 ** 30 ∧ EVERY (EVERY (λ(c,v). v < 2 ** 30)) L ⇒
  lmerge_round_pre L
Proof
  ho_match_mp_tac lmerge_round_ind>>
  rw[]>>
  simp[Once (fetch "-" "lmerge_round_pre_def")]>>
  irule lmerge_pre_thm>>
  simp[]
QED

Theorem bal_lmerge_pre_thm:
  ∀L.
  SUM (MAP lslack L) < 2 ** 30 ∧ EVERY (EVERY (λ(c,v). v < 2 ** 30)) L ⇒
  bal_lmerge_pre L
Proof
  ho_match_mp_tac bal_lmerge_ind>>
  rw[]>>
  simp[Once (fetch "-" "bal_lmerge_pre_def")]>>
  rw[]
  >- (irule lmerge_round_pre_thm>>gvs[])>>
  first_x_assum irule>>
  conj_tac
  >- (
    irule LESS_EQ_LESS_TRANS>>
    irule_at (Pos last) lmerge_round_lslack>>
    simp[])>>
  irule lmerge_round_vars>>
  simp[]
QED

Theorem abs_sum_pre_thm:
  ∀l acc. 0 ≤ acc ∧ acc + &lslack l < 2 ** 30 ⇒ abs_sum_pre l acc
Proof
  Induct>>
  simp[Once (fetch "-" "abs_sum_pre_def"),FORALL_PROD]>>
  rw[]>>
  gvs[smallint_lt_def,smallint_sub_def,smallint_add_def]
  >~ [`abs_sum_pre _ (_ - _)`] >- (
    first_x_assum irule>>
    gvs[lslack_def]>>
    qpat_x_assum`acc + _ < _` mp_tac>>
    intLib.ARITH_TAC)
  >~ [`abs_sum_pre _ (_ + _)`] >- (
    first_x_assum irule>>
    gvs[lslack_def]>>
    qpat_x_assum`acc + _ < _` mp_tac>>
    intLib.ARITH_TAC)>>
  gvs[lslack_def]>>
  qpat_x_assum`acc + _ < _` mp_tac>>
  intLib.ARITH_TAC
QED

(* The scaled coefficients of a well-formed slot are bounded by its sum of
  absolute coefficients *)
Theorem wf_slot_scaled_coeff[local]:
  wf_slot (Stored cs vs d mc sm b h) ∧ j < length cs ⇒
  ABS (sub cs j) ≤ &sm ∧ ABS (&k * sub cs j) ≤ &(k * sm)
Proof
  strip_tac>>
  drule_all wf_slot_coeff>>
  strip_tac>>
  simp[GSYM integerTheory.INT_ABS_MUL]>>
  `ABS (sub cs j) = &Num (ABS (sub cs j))` by intLib.ARITH_TAC>>
  pop_assum SUBST1_TAC>>
  simp[integerTheory.INT_MUL,LE_MULT_LCANCEL]
QED

(* The kernels on a stored operand from its start index *)
Theorem vterms_slot_pre[local]:
  wf_slot (Stored cs vs d mc sm b h) ∧ k < 2 ** 29 ∧ k * sm < 2 ** 30 ⇒
  vterms_pre cs vs (vstart vs k) (&k)
Proof
  strip_tac>>
  `length cs = length vs` by fs[wf_slot_def]>>
  `∀j. j < length cs ⇒
    ABS (sub cs j) ≤ &sm ∧ ABS (&k * sub cs j) ≤ &(k * sm)` by
    metis_tac[wf_slot_scaled_coeff]>>
  irule vterms_pre_thm>>
  rw[vstart_def]>>
  gvs[]>>
  first_x_assum drule>>
  `sm ≤ k * sm` by simp[]>>
  qpat_x_assum`k * sm < _` mp_tac>>
  qpat_x_assum`sm ≤ _` mp_tac>>
  intLib.ARITH_TAC
QED

Theorem vmerge_slot_pre[local]:
  wf_slot (Stored cs1 vs1 d1 mc1 sm1 b1 h1) ∧
  slot_bound (Stored cs1 vs1 d1 mc1 sm1 b1 h1) (2 ** 30) ∧
  wf_slot (Stored cs2 vs2 d2 mc2 sm2 b2 h2) ∧
  slot_bound (Stored cs2 vs2 d2 mc2 sm2 b2 h2) (2 ** 30) ∧
  k1 < 2 ** 29 ∧ k2 < 2 ** 29 ∧ k1 * sm1 + k2 * sm2 < 2 ** 30 ⇒
  vmerge_pre cs1 vs1 (vstart vs1 k1) (&k1) cs2 vs2 (vstart vs2 k2) (&k2)
Proof
  strip_tac>>
  `length cs1 = length vs1 ∧ length cs2 = length vs2` by fs[wf_slot_def]>>
  `∀j. j < length cs1 ⇒
    ABS (sub cs1 j) ≤ &sm1 ∧ ABS (&k1 * sub cs1 j) ≤ &(k1 * sm1)` by
    metis_tac[wf_slot_scaled_coeff]>>
  `∀j. j < length cs2 ⇒
    ABS (sub cs2 j) ≤ &sm2 ∧ ABS (&k2 * sub cs2 j) ≤ &(k2 * sm2)` by
    metis_tac[wf_slot_scaled_coeff]>>
  irule vmerge_pre_thm>>
  reverse conj_tac
  >- (rw[vstart_def]>>gvs[])>>
  qexistsl_tac[`k1 * sm1`,`k2 * sm2`]>>
  fs[slot_bound_def]>>
  rw[vstart_def]
  >- (
    rename1`ABS (sub cs1 y)`>>
    `ABS (sub cs1 y) ≤ &sm1` by gs[]>>
    `sm1 < 1073741824` by (Cases_on`k1`>>gvs[MULT_CLAUSES])>>
    qpat_x_assum`ABS (sub cs1 y) ≤ _` mp_tac>>
    qpat_x_assum`sm1 < _` mp_tac>>
    rpt (pop_assum kall_tac)>>
    intLib.ARITH_TAC)>>
  rename1`ABS (sub cs2 y)`>>
  `ABS (sub cs2 y) ≤ &sm2` by gs[]>>
  `sm2 < 1073741824` by (Cases_on`k2`>>gvs[MULT_CLAUSES])>>
  qpat_x_assum`ABS (sub cs2 y) ≤ _` mp_tac>>
  qpat_x_assum`sm2 < _` mp_tac>>
  rpt (pop_assum kall_tac)>>
  intLib.ARITH_TAC
QED

Theorem lincomb_r1_pre_thm:
  ∀sks.
  EVERY (λ(s,k). wf_slot s ∧ s ≠ Empty ∧ slot_bound s (2 ** 30) ∧
    k < 2 ** 29) sks ∧
  SUM (MAP (λ(s,k). k * lslack (FST (dec s))) sks) < 2 ** 30 ⇒
  lincomb_r1_pre sks
Proof
  ho_match_mp_tac lincomb_r1_ind>>
  rw[]>>
  simp[Once (fetch "-" "lincomb_r1_pre_def")]>>
  rw[]
  >- (
    irule vmerge_slot_pre>>
    gvs[]>>
    rpt (first_assum (irule_at Any))>>
    gvs[wf_slot_def,dec_def])>>
  irule vterms_slot_pre>>
  gvs[]>>
  qpat_assum`wf_slot _` (irule_at Any)>>
  gvs[wf_slot_def,dec_def]
QED

(* The merge path of lincomb_eval under its guards *)
Theorem lincomb_merge_pre[local]:
  EVERY (λ(s,k). wf_slot s ∧ slot_bound s vb) sks ∧
  vb ≤ 536870912 ∧ lincomb_bound sks 0 0 = SOME (g,dd) ∧
  g < 536870912 ⇒
  lincomb_r1_pre sks ∧ bal_lmerge_pre (lincomb_r1 sks) ∧
  merge_degree_pre dd (&g) (bal_lmerge (lincomb_r1 sks))
Proof
  strip_tac>>
  `EVERY (λ(s,k). wf_slot s) sks` by
    (fs[EVERY_MEM,FORALL_PROD]>>metis_tac[])>>
  drule_all lincomb_bound_sum>>
  strip_tac>>
  `EVERY (λ(s,k). wf_slot s ∧ s ≠ Empty ∧ slot_bound s vb) sks` by
    (fs[EVERY_MEM,FORALL_PROD]>>metis_tac[])>>
  drule lincomb_r1_bounds>>
  strip_tac>>
  `vb ≤ 2 ** 30` by simp[]>>
  rpt conj_tac
  >- (
    irule lincomb_r1_pre_thm>>
    conj_tac
    >- gvs[]>>
    fs[EVERY_MEM,FORALL_PROD]>>
    rpt strip_tac>>
    res_tac>>
    gvs[]>>
    irule slot_bound_mono>>
    qexists_tac`vb`>>
    simp[])
  >- (
    irule bal_lmerge_pre_thm>>
    conj_tac
    >- gvs[]>>
    fs[EVERY_MEM,FORALL_PROD]>>
    rw[]>>
    res_tac>>
    gvs[])>>
  simp[fetch "-" "merge_degree_pre_def"]>>
  irule abs_sum_pre_thm>>
  qspec_then`lincomb_r1 sks` assume_tac bal_lmerge_lslack>>
  simp[]
QED

Theorem lincomb_eval_pre:
  EVERY (λ(s,k). wf_slot s ∧ slot_bound s vb) sks ⇒
  lincomb_eval_pre vb sks ncs
Proof
  strip_tac>>
  `lincomb_slow_pre sks ncs` by (
    rw[fetch "-" "lincomb_slow_pre_def"]>>
    fs[EVERY_MEM,FORALL_PROD]>>
    metis_tac[dec_pre])>>
  `∀g dd.
    vb ≤ 536870912 ∧ lincomb_bound sks 0 0 = SOME (g,dd) ∧
    g < 536870912 ⇒
    lincomb_r1_pre sks ∧ bal_lmerge_pre (lincomb_r1 sks) ∧
    merge_degree_pre dd (&g) (bal_lmerge (lincomb_r1 sks))` by
    metis_tac[lincomb_merge_pre]>>
  simp[fetch "-" "lincomb_eval_pre_def"]>>
  rw[]>>
  gvs[]
  >~ [`vterms_pre`] >- (
    irule vterms_slot_pre>>
    qpat_assum`wf_slot _` (irule_at Any)>>
    gvs[])>>
  simp[fetch "-" "lincomb_r1_pre_def",fetch "-" "bal_lmerge_pre_def",
    lincomb_r1_def]
QED

val res = cml_trans core_slot_def;
val res = cml_trans core_only_def;

Theorem wf_slot_core_only:
  wf_slot s ⇒ wf_slot (core_only b s)
Proof
  rw[core_only_def,wf_slot_def]
QED

Quote add_cakeml:
  fun lookup_core_only_arr b fml n = core_only b (Array.lookup fml Empty n)
End

Theorem lookup_core_only_arr_spec:
  NUM n nv ∧
  BOOL b bv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "lookup_core_only_arr" (get_ml_prog_state()))
    [bv; fmlv; nv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTv v.
      ARRAY_OF fslot_TYPE fmlv fmlls *
      &fslot_TYPE (lookup_core_only_list b fmlls n) v)
Proof
  rpt strip_tac>>
  simp[lookup_core_only_list_def]>>
  xcf"lookup_core_only_arr"(get_ml_prog_state ())>>
  xlet_autop>>
  xlet_auto_spec (SOME fslot_lookup_spec)
  >- (qrefinel [`_`,`fmlls`]>>xsimpl)>>
  gvs[fslot_TYPE_def]>>
  xapp>>xsimpl>>
  metis_tac[wf_slot_core_only]
QED

Quote add_cakeml:
  fun lookup_core_only_err_arr lno b fml n =
  case core_only b (Array.lookup fml Empty n) of
    Empty =>
      raise Fail (format_failure lno (lookup_err_string b ^ Int.toString n))
  | s => s
End

Theorem lookup_core_only_err_arr_spec:
  NUM lno lnov ∧
  NUM n nv ∧
  BOOL b bv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "lookup_core_only_err_arr" (get_ml_prog_state()))
    [lnov; bv; fmlv; nv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTve
      (λv.
      ARRAY_OF fslot_TYPE fmlv fmlls *
        &(lookup_core_only_list b fmlls n ≠ Empty ∧
          fslot_TYPE (lookup_core_only_list b fmlls n) v))
      (λe.
      ARRAY_OF fslot_TYPE fmlv fmlls *
        & (Fail_exn e ∧
          lookup_core_only_list b fmlls n = Empty)))
Proof
  rpt strip_tac>>
  simp[lookup_core_only_list_def]>>
  xcf"lookup_core_only_err_arr"(get_ml_prog_state ())>>
  xlet_autop>>
  xlet_auto_spec (SOME fslot_lookup_spec)
  >- (qrefinel [`_`,`fmlls`]>>xsimpl)>>
  gvs[fslot_TYPE_def]>>
  xlet_autop>>
  `wf_slot (core_only b (any_el n fmlls Empty))` by
    metis_tac[wf_slot_core_only]>>
  Cases_on`core_only b (any_el n fmlls Empty)`>>
  gvs[SLOT_TYPE_def]
  >- (
    xmatch>>
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    metis_tac[])>>
  xmatch>>
  xvar>>xsimpl>>
  simp[SLOT_TYPE_def]
QED

(* TMC *)
Quote add_cakeml:
  fun lincomb_slots_arr lno b fml ids =
  case ids of
    [] => []
  | ((n,k)::ids) =>
    let val h = (lookup_core_only_err_arr lno b fml n, k) in
      h :: lincomb_slots_arr lno b fml ids
    end
End

Theorem lincomb_slots_arr_spec:
  ∀ids idsv lno lnov b bv fmlls fmlv.
  LIST_TYPE (PAIR_TYPE NUM NUM) ids idsv ∧
  NUM lno lnov ∧
  BOOL b bv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "lincomb_slots_arr" (get_ml_prog_state()))
    [lnov; bv; fmlv; idsv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTve
      (λv.
      ARRAY_OF fslot_TYPE fmlv fmlls *
        &(case lookup_lincomb_slots b fmlls ids of NONE => F
          | SOME x => LIST_TYPE (PAIR_TYPE fslot_TYPE NUM) x v))
      (λe.
      ARRAY_OF fslot_TYPE fmlv fmlls *
        & (Fail_exn e ∧
          lookup_lincomb_slots b fmlls ids = NONE)))
Proof
  Induct>>rw[]>>
  xcf "lincomb_slots_arr" (get_ml_prog_state ())
  >- (
    fs[LIST_TYPE_def,lookup_lincomb_slots_def]>>
    xmatch>>xcon>>xsimpl>>
    simp[LIST_TYPE_def])>>
  Cases_on`h`>>
  rename1`LIST_TYPE _ ((n,k)::_) _`>>
  gvs[LIST_TYPE_def,PAIR_TYPE_def,lookup_lincomb_slots_def]>>
  xmatch>>
  xlet_autop>>
  Cases_on`lookup_core_only_list b fmlls n`>>gvs[]>>
  xlet_autop>>
  xlet_autop>>
  Cases_on`lookup_lincomb_slots b fmlls ids`>>gvs[]>>
  xcon>>xsimpl>>
  simp[LIST_TYPE_def,PAIR_TYPE_def]
QED

(* Throws an error *)
Quote add_cakeml:
  fun check_cutting_arr lno b vb fml constr =
  case constr of
    Id n =>
    dec (lookup_core_only_err_arr lno b fml n)
  | Add c1 c2 =>
    add (check_cutting_arr lno b vb fml c1)
      (check_cutting_arr lno b vb fml c2)
  | Mul c k =>
    multiply (check_cutting_arr lno b vb fml c) k
  | Div_1 dty c k =>
    if k <> 0 then
      do_divide dty (check_cutting_arr lno b vb fml c) k
    else raise Fail (format_failure lno ("divide by zero"))
  | Minus c k =>
    minus (check_cutting_arr lno b vb fml c) k
  | Sat c =>
    saturate (check_cutting_arr lno b vb fml c)
  | Lit l =>
    (case l of
      Pos v => ([(1,v)], 0)
    | Neg v => ([(~1,v)], 0))
  | Weak c vs =>
    weaken_sorted (check_cutting_arr lno b vb fml c) vs
  | Triv ls => (clean_triv ls)
  | Lincomb ids ns =>
    let val sks = lincomb_slots_arr lno b fml ids
        val ncs = check_cutting_nest_arr lno b vb fml ns in
      lincomb_eval vb sks ncs
    end
  and check_cutting_nest_arr lno b vb fml ns =
  case ns of
    [] => []
  | ((c,k)::ns) =>
    let val c = multiply (check_cutting_arr lno b vb fml c) k in
      c :: check_cutting_nest_arr lno b vb fml ns
    end
End

Theorem check_cutting_arr_spec_aux:
  (∀b vb fmlls constr constrv lno lnov bv vbv fmlv.
  NPBC_CHECK_CONSTR_TYPE NUM constr constrv ∧
  NUM lno lnov ∧
  BOOL b bv ∧
  NUM vb vbv ∧ fml_bound fmlls vb
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_cutting_arr" (get_ml_prog_state()))
    [lnov; bv; vbv; fmlv; constrv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTve
      (λv.
      ARRAY_OF fslot_TYPE fmlv fmlls *
        &(case check_cutting_list b vb fmlls constr of NONE => F
          | SOME x => constraint_TYPE x v))
      (λe.
      ARRAY_OF fslot_TYPE fmlv fmlls *
        & (Fail_exn e ∧
          check_cutting_list b vb fmlls constr = NONE)))) ∧
  (∀b vb fmlls ns nsv lno lnov bv vbv fmlv.
  LIST_TYPE (PAIR_TYPE (NPBC_CHECK_CONSTR_TYPE NUM) NUM) ns nsv ∧
  NUM lno lnov ∧
  BOOL b bv ∧
  NUM vb vbv ∧ fml_bound fmlls vb
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_cutting_nest_arr" (get_ml_prog_state()))
    [lnov; bv; vbv; fmlv; nsv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTve
      (λv.
      ARRAY_OF fslot_TYPE fmlv fmlls *
        &(case check_cutting_list_nest b vb fmlls ns of NONE => F
          | SOME x => LIST_TYPE constraint_TYPE x v))
      (λe.
      ARRAY_OF fslot_TYPE fmlv fmlls *
        & (Fail_exn e ∧
          check_cutting_list_nest b vb fmlls ns = NONE))))
Proof
  ho_match_mp_tac check_cutting_list_ind >> rw[]>>
  xcfs ["check_cutting_arr","check_cutting_nest_arr"] (get_ml_prog_state ())
  >~[`Lincomb`] >- (
    fs[check_cutting_list_def,NPBC_CHECK_CONSTR_TYPE_def]>>
    rewrite_tac[Once ARRAY_OF_fslot_TYPE_wf]>>
    xpull>>
    xmatch>>
    xlet_autop>>
    Cases_on`lookup_lincomb_slots b fmlls ids`>>fs[]>>
    rename1`lookup_lincomb_slots _ _ _ = SOME sks`>>
    xlet_autop >- (xsimpl>>simp[])>>
    Cases_on`check_cutting_list_nest b vb fmlls ns`>>fs[]>>
    rename1`check_cutting_list_nest _ _ _ _ = SOME ncs`>>
    `EVERY (λ(s,k). wf_slot s ∧ slot_bound s vb) sks` by (
      irule (Q.INST [`P` |-> `λs. wf_slot s ∧ slot_bound s vb`]
        lookup_lincomb_slots_EVERY |> SIMP_RULE std_ss [])>>
      qexistsl_tac[`b`,`fmlls`,`ids`]>>
      rw[]
      >- (
        rw[any_el_ALT,wf_slot_def]>>
        gvs[EVERY_EL])>>
      fs[fml_bound_def])>>
    drule lincomb_eval_pre>>
    strip_tac>>
    xapp>>
    xsimpl>>
    qexistsl_tac[`vb`,`sks`,`ncs`]>>
    simp[]>>
    irule LIST_TYPE_mono>>
    first_assum (irule_at Any)>>
    simp[FORALL_PROD,PAIR_TYPE_def,fslot_TYPE_def]>>
    metis_tac[])
  >~[`check_cutting_list_nest _ _ _ []`] >- (
    fs[check_cutting_list_def,LIST_TYPE_def]>>
    xmatch>>xcon>>xsimpl>>
    simp[LIST_TYPE_def])
  >~[`check_cutting_list_nest _ _ _ (_::_)`] >- (
    fs[check_cutting_list_def,LIST_TYPE_def,PAIR_TYPE_def]>>
    rename1`NPBC_CHECK_CONSTR_TYPE NUM c _`>>
    xmatch>>
    xlet_autop >- (xsimpl>>simp[])>>
    Cases_on`check_cutting_list b vb fmlls c`>>fs[]>>
    xlet_autop>>
    xlet_autop >- (xsimpl>>simp[])>>
    Cases_on`check_cutting_list_nest b vb fmlls ns`>>fs[]>>
    xcon>>xsimpl>>
    simp[LIST_TYPE_def])
  >~[`Id`] >- (
    fs[check_cutting_list_def,NPBC_CHECK_CONSTR_TYPE_def,lookup_core_only_dec_def]>>
    xmatch>>
    xlet_autop>>
    xapp>>xsimpl>>
    qexists_tac`lookup_core_only_list b fmlls n`>>
    gvs[fslot_TYPE_def,dec_pre]>>
    Cases_on`lookup_core_only_list b fmlls n`>>gvs[])
  >~[`Add`] >- (
    fs[check_cutting_list_def,NPBC_CHECK_CONSTR_TYPE_def]>>
    xmatch>>
    xlet_autop >- xsimpl>>
    xlet_autop >- xsimpl>>
    last_x_assum kall_tac>>
    last_x_assum kall_tac>>
    every_case_tac>>fs[]>>
    xapp>>xsimpl>>
    metis_tac[])
  >~[`Mul`] >- (
    fs[check_cutting_list_def,NPBC_CHECK_CONSTR_TYPE_def]>>
    xmatch>>
    xlet_autop >- xsimpl>>
    last_x_assum kall_tac>>
    every_case_tac>>fs[]>>
    xapp>>xsimpl>>
    metis_tac[])
  >~[`Div`] >- (
    fs[check_cutting_list_def,NPBC_CHECK_CONSTR_TYPE_def]>>
    xmatch>>
    xlet_autop>>
    reverse IF_CASES_TAC>>xif>>asm_exists_tac>>fs[]
    >- (
      rpt xlet_autop>>
      xraise>>xsimpl>>
      simp[Fail_exn_def]>>metis_tac[])>>
    xlet_autop>- xsimpl>>
    xapp>>xsimpl>>
    asm_exists_tac>>simp[]>>
    pop_assum mp_tac>>
    TOP_CASE_TAC>>rw[]>>
    metis_tac[])
   >~[`Minus`] >- (
    fs[check_cutting_list_def,NPBC_CHECK_CONSTR_TYPE_def]>>
    xmatch>>
    xlet_autop >- xsimpl>>
    last_x_assum kall_tac>>
    every_case_tac>>fs[]>>
    xapp>>xsimpl>>
    metis_tac[])
  >~[`Sat`] >- ( (* Sat *)
    fs[check_cutting_list_def,NPBC_CHECK_CONSTR_TYPE_def]>>
    xmatch>>
    xlet_autop
    >- xsimpl>>
    xapp_spec
    (fetch "-" "saturate_v_thm" |> INST_TYPE [alpha|->``:num``])>>
    xsimpl>>
    gvs[AllCasePreds()]>>
    qexists_tac`x`>>qexists_tac`NUM`>>
    xsimpl>>
    simp (eq_lemmas()))
  >~[`Lit`] >- ( (* Lit *)
    fs[check_cutting_list_def,NPBC_CHECK_CONSTR_TYPE_def]>>
    xmatch>>
    Cases_on`l`>>
    fs[PBC_LIT_TYPE_def]>>xmatch>>
    rpt xlet_autop>>
    xcon>>xsimpl>>
    simp[LIST_TYPE_def,PAIR_TYPE_def])
  >~[`Weak`]>- ( (* Weak *)
    fs[check_cutting_list_def,NPBC_CHECK_CONSTR_TYPE_def]>>
    xmatch>>
    xlet_autop>- xsimpl>>
    xapp_spec
    (fetch "-" "weaken_sorted_v_thm" |> INST_TYPE [alpha|->``:num``])>>
    xsimpl>>
    pop_assum mp_tac>>
    TOP_CASE_TAC>>rw[]>>
    first_x_assum (irule_at Any)>>
    metis_tac[EqualityType_NUM_BOOL])
  >~[`Triv`]>- ( (* Triv *)
    fs[check_cutting_list_def,NPBC_CHECK_CONSTR_TYPE_def]>>
    xmatch>>
    xapp>>xsimpl>>
    metis_tac[]
  )
QED

Theorem check_cutting_arr_spec = CONJUNCT1 check_cutting_arr_spec_aux

(*
val res = cml_trans npbcTheory.add_terms_spt_def;
val res = cml_trans npbcTheory.lookup_default_def;
val res = cml_trans npbcTheory.add_lists_spt_def;
val res = cml_trans npbcTheory.add_spt_def;
val res = cml_trans npbc_checkTheory.spt_of_list_def;

val res = cml_trans npbcTheory.multiply_spt_def;
val res = cml_trans npbcTheory.divide_spt_def;

val divide_spt_pre = Q.prove(
  `∀x y. divide_spt_pre x y ⇔ y ≠ 0`,
  Cases>>
  EVAL_TAC>>
  rw[EQ_IMP_THM]>>
  intLib.ARITH_TAC
  ) |> update_precondition

val res = cml_trans npbcTheory.saturate_spt_def;
val res = cml_trans npbcTheory.weaken_spt_def;
val res = cml_trans npbc_checkTheory.spt_of_lit_def

Quote add_cakeml:
  fun check_cutting_spt_arr lno fml constr =
  case constr of
    Id n =>
    (case Array.lookup fml None n of
      None =>
        raise Fail (format_failure lno ("invalid constraint id: " ^ Int.toString n))
    | Some c => spt_of_list c)
  | Add c1 c2 =>
    add_spt
      (check_cutting_spt_arr lno fml c1)
      (check_cutting_arr lno fml c2)
  | Mul c k =>
    multiply_spt (check_cutting_spt_arr lno fml c) k
  | Div_1 c k =>
    if k <> 0 then
      divide_spt (check_cutting_spt_arr lno fml c) k
    else raise Fail (format_failure lno ("divide by zero"))
  | Sat c =>
    saturate_spt (check_cutting_spt_arr lno fml c)
  | Weak c var =>
    weaken_spt (check_cutting_spt_arr lno fml c) var
  | Lit l => spt_of_lit l
End

val res = cml_trans npbc_checkTheory.constraint_of_spt_def;

Quote add_cakeml:
  fun check_cutting_alt_arr lno fml constr =
  constraint_of_spt (check_cutting_spt_arr lno fml constr)
End
*)

(* Translation for pb checking *)

val r = cml_trans check_lslack_def;
val r = cml_trans check_contradiction_def;

Quote add_cakeml:
  fun delete_arr i fml =
    if Array.length fml <= i then ()
    else
      (Unsafe.update fml i Empty)
End

Theorem delete_arr_spec:
  NUM i iv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "delete_arr" (get_ml_prog_state()))
    [iv; fmlv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTv resv.
      &UNIT_TYPE () resv *
      ARRAY_OF fslot_TYPE fmlv (delete_list i fmlls))
Proof
  rw[]>>
  xcf "delete_arr" (get_ml_prog_state ())>>
  simp[delete_list_def]>>
  xlet`POSTv lv. ARRAY_OF fslot_TYPE fmlv fmlls * &NUM (LENGTH fmlls) lv`
  >- (
    xapp_spec (Q.ISPEC`fslot_TYPE` ARRAY_OF_length_spec)>>
    qexistsl_tac[`emp`,`fmlls`]>>
    xsimpl)>>
  xlet_autop>>
  xif
  >- (xcon>>xsimpl)>>
  xlet_auto >- (xcon>>xsimpl)>>
  xapp_spec (Q.ISPEC`fslot_TYPE` ARRAY_OF_unsafe_update_spec)>>
  simp[SLOT_TYPE_def]
QED

Quote add_cakeml:
  fun list_delete_arr ls fml =
    case ls of
      [] => ()
    | (i::is) =>
      (delete_arr i fml; list_delete_arr is fml)
End

Theorem list_delete_arr_spec:
  ∀ls lsv fmlls.
  (LIST_TYPE NUM) ls lsv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "list_delete_arr" (get_ml_prog_state()))
    [lsv; fmlv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTv resv.
      &UNIT_TYPE () resv *
      ARRAY_OF fslot_TYPE fmlv (list_delete_list ls fmlls))
Proof
  Induct>>
  rw[]>>simp[list_delete_list_def]>>
  xcf "list_delete_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def]
  >- (
    xmatch>>
    xcon>>xsimpl) >>
  xmatch>>
  xlet_auto >- (qrefinel [`_`,`fmlls`]>>xsimpl)>>
  xapp>>
  metis_tac[]
QED

Quote add_cakeml:
  fun rollback_arr fml id_start id_end =
  if id_start < id_end then
    (delete_arr id_start fml; rollback_arr fml (id_start + 1) id_end)
  else ()
End

Theorem rollback_arr_spec:
  ∀fmlls start end startv.
  NUM start startv ∧
  NUM end endv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "rollback_arr" (get_ml_prog_state()))
    [fmlv;startv; endv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTv resv.
      &UNIT_TYPE () resv *
      ARRAY_OF fslot_TYPE fmlv (rollback fmlls start end))
Proof
  ho_match_mp_tac rollback_ind>>
  rw[]>>
  xcf"rollback_arr"(get_ml_prog_state ())>>
  xlet_autop>>
  simp[Once rollback_def]>>
  reverse xif
  >- (xcon>>xsimpl>>metis_tac[])>>
  xlet_autop>>
  xlet_autop>>
  xapp>>
  xsimpl>>
  metis_tac[]
QED

val res = cml_trans (not_def |> REWRITE_RULE [GSYM ml_translatorTheory.sub_check_def])
val res = cml_trans sorted_insert_def;

val res = cml_trans contr_slot_def;

Quote add_cakeml:
  fun check_contradiction_fml_arr b fml n =
    contr_slot (lookup_core_only_arr b fml n)
End

Theorem check_contradiction_fml_arr_spec:
  NUM n nv ∧
  BOOL b bv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_contradiction_fml_arr" (get_ml_prog_state()))
    [bv; fmlv; nv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTv v.
        ARRAY_OF fslot_TYPE fmlv fmlls *
        &(
        BOOL (check_contradiction_fml_list b fmlls n) v))
Proof
  rw[check_contradiction_fml_list_def]>>
  xcf "check_contradiction_fml_arr" (get_ml_prog_state ())>>
  xlet_auto>>
  xapp>>xsimpl>>
  gvs[fslot_TYPE_def]>>
  metis_tac[]
QED

Definition err_check_string_def:
  err_check_string c c' =
  concat[
    «constraint id check failed. expect: »;
    npbc_constr_string c;
    « got (in checker): »;
    npbc_constr_string c']
End

Definition err_imp_string_def:
  err_imp_string c c' =
  concat[
    «imply-add for constraint id. expect: »;
    npbc_constr_string c;
    « from: »;
    npbc_constr_string c']
End

val res = cml_trans_pre "coeff_lit_string_pre" coeff_lit_string_def;

val coeff_lit_string_pre = Q.prove(
  `∀n. coeff_lit_string_pre n ⇔ T`,
  EVAL_TAC>>rw[]>>
  intLib.ARITH_TAC
) |> update_precondition;

val res = cml_trans npbc_lhs_string_def;
val res = cml_trans npbc_constr_string_def;
val res = cml_trans npbc_string_def;
val res = cml_trans err_check_string_def;
val res = cml_trans err_imp_string_def;

Quote add_cakeml:
  fun delete_ids_arr mindel fml ls =
  case ls of [] => True
  | (i::is) =>
    (case Array.lookup fml Empty i of
      Empty => mindel <= i andalso delete_ids_arr mindel fml is
    | Stored cs vs d mc sm b h =>
      if not b andalso mindel <= i then
        (Unsafe.update fml i Empty; delete_ids_arr mindel fml is)
      else False)
End

Theorem delete_ids_arr_spec:
  ∀ls lsv fmlls.
  NUM mindel mindelv ∧
  LIST_TYPE NUM ls lsv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "delete_ids_arr" (get_ml_prog_state()))
    [mindelv; fmlv; lsv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTv v.
      SEP_EXISTS fmlls'. ARRAY_OF fslot_TYPE fmlv fmlls' *
      &(case delete_ids_list mindel fmlls ls of
          NONE => BOOL F v
        | SOME fmlls1 => BOOL T v ∧ fmlls' = fmlls1))
Proof
  Induct>>
  rw[]>>
  xcf "delete_ids_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def]>>
  xmatch
  >- (xcon>>simp[delete_ids_list_def]>>xsimpl)>>
  xlet_autop>>
  xlet_auto_spec (SOME fslot_lookup_spec)
  >- (qrefinel [`_`,`fmlls`]>>xsimpl)>>
  Cases_on`any_el h fmlls Empty`>>gvs[fslot_TYPE_def,SLOT_TYPE_def]
  >- (
    xmatch>>
    `lookup_core_only_list T fmlls h = Empty` by
      simp[lookup_core_only_list_def,core_only_def,core_slot_def]>>
    `delete_list h fmlls = fmlls` by (
      rw[delete_list_def]>>gvs[any_el_ALT]>>
      rw[LIST_EQ_REWRITE,EL_LUPDATE]>>rw[])>>
    xlet_autop>>
    xlog>>xsimpl>>
    rw[]
    >- (simp[delete_ids_list_def]>>xapp>>metis_tac[])>>
    qexists_tac`fmlls`>>
    gvs[delete_ids_list_def,SEP_IMP_REFL])>>
  xmatch>>
  xlet_autop>>
  xlet`POSTv bv. ARRAY_OF fslot_TYPE fmlv fmlls *
    &BOOL (¬b ∧ mindel ≤ h) bv`
  >- (
    xlog>>xsimpl>>rw[]>>gvs[]>>xapp>>xsimpl>>
    qexistsl_tac[`&h`,`&mindel`]>>gvs[NUM_def])>>
  `h < LENGTH fmlls` by gvs[any_el_ALT,AllCaseEqs()]>>
  xif
  >- (
    `lookup_core_only_list T fmlls h = Empty` by
      simp[lookup_core_only_list_def,core_only_def,core_slot_def]>>
    xlet_auto >- (xcon>>xsimpl)>>
    xlet`POSTv u. ARRAY_OF fslot_TYPE fmlv (LUPDATE Empty h fmlls)`
    >- (
      xapp_spec (Q.ISPEC`fslot_TYPE` ARRAY_OF_unsafe_update_spec)>>
      qexistsl_tac[`emp`,`fmlls`,`Empty`,`h`]>>
      xsimpl>>
      simp[SLOT_TYPE_def])>>
    simp[delete_ids_list_def,delete_list_def]>>
    xapp>>
    simp[])>>
  xcon>>xsimpl>>
  gvs[delete_ids_list_def,lookup_core_only_list_def,core_only_def,
    core_slot_def]>>
  qexists_tac`fmlls`>>
  xsimpl
QED

Quote add_cakeml:
  fun grow_assg_arr assg st sz =
  if Array.length assg < sz then
    (Array.array (2 * sz) 0, 1)
  else
    (assg, st)
End

Theorem grow_assg_arr_spec:
  NUM st stv ∧
  NUM sz szv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "grow_assg_arr" (get_ml_prog_state()))
    [assgv; stv; szv]
    (ARRAY_OF NUM assgv assg)
    (POSTv v.
      SEP_EXISTS assgv' assg' st'.
      ARRAY_OF NUM assgv' assg' *
      &(PAIR_TYPE ($=) NUM (assgv',st') v ∧
        grow_assg assg st sz = (assg',st')))
Proof
  rw[]>>
  xcf "grow_assg_arr" (get_ml_prog_state ())>>
  xlet`POSTv lv. ARRAY_OF NUM assgv assg * &NUM (LENGTH assg) lv`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_length_spec)>>
    qexistsl_tac[`emp`,`assg`]>>xsimpl)>>
  xlet_autop>>
  xif>>gvs[]
  >- (
    xlet_autop>>
    xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_alloc_spec))
    >- xsimpl>>
    xcon>>
    simp[grow_assg_def,PAIR_TYPE_def]>>
    xsimpl)>>
  xcon>>
  simp[grow_assg_def,PAIR_TYPE_def]>>
  xsimpl
QED

(* Stores slot s, whose largest variable is mv *)
Quote add_cakeml:
  fun store_slot_arr fml s mv id assg st =
  case grow_assg_arr assg st (mv + 1) of (assg',st') =>
    (Array.updateResize fml Empty id s, (id+1, (assg', st')))
End

Theorem store_slot_arr_spec:
  fslot_TYPE s sv ∧
  NUM mv mvv ∧
  NUM id idv ∧
  NUM st stv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "store_slot_arr" (get_ml_prog_state()))
    [fmlv; sv; mvv; idv; assgv; stv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg)
    (POSTv v.
        SEP_EXISTS fmlv' fmlls' id' assgv' assg' st'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        &(store_slot fmlls s mv id assg st = (fmlls',id',assg',st') ∧
          PAIR_TYPE ($=) (PAIR_TYPE NUM (PAIR_TYPE ($=) NUM))
            (fmlv',id',assgv',st') v))
Proof
  rw[store_slot_def]>>
  xcf "store_slot_arr" (get_ml_prog_state ())>>
  xlet_autop>>
  xlet`POSTv v.
    SEP_EXISTS assgv' assg' st'.
    ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv' assg' *
    &(PAIR_TYPE ($=) NUM (assgv',st') v ∧
      grow_assg assg st (mv + 1) = (assg',st'))`
  >- (
    xapp>>xsimpl>>
    first_assum (irule_at Any)>>
    first_assum (irule_at Any)>>
    qexists_tac`assg`>>
    xsimpl>>
    rw[]>>
    first_assum (irule_at Any)>>
    xsimpl)>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  rpt xlet_autop>>
  xlet_auto_spec (SOME (Q.SPECL[`fmlls`,`fmlv`,`Empty`]
    (Q.ISPEC`fslot_TYPE` ARRAY_OF_updateResize_spec)))
  >- (
    qrefinel [`_`,`fmlls`]>>
    xsimpl>>
    simp[SLOT_TYPE_def])>>
  xcon>>xsimpl
QED

(* enc_mv and neg_slot are implemented without intermediate lists: one
  walk for the slot fields and the length, then both vectors are filled
  through local arrays.  Their specifications are the pure functions, as
  translator theorems, so that every caller uses them as if translated. *)

(* Writes the terms of l, negated if neg, from index i *)
Quote add_cakeml:
  fun fill_terms_arr neg l ca va i =
    case l of
      [] => ()
    | ((c,v)::r) =>
      (Unsafe.update ca i (if neg then 0 - c else c); Unsafe.update va i v;
       fill_terms_arr neg r ca va (Unsafe.Arith.addWitness i 1 ca))
End

Theorem TAKE_SUC_LUPDATE[local]:
  i < LENGTH l ⇒ TAKE (i + 1) (LUPDATE y i l) ++ r = TAKE i l ++ y::r
Proof
  strip_tac>>
  `TAKE (i + 1) (LUPDATE y i l) = TAKE i l ++ [y]` by (
    rw[LIST_EQ_REWRITE,EL_TAKE,EL_LUPDATE,EL_APPEND_EQN]>>
    rw[]>>
    gvs[])>>
  pop_assum SUBST1_TAC>>
  rewrite_tac[GSYM APPEND_ASSOC,APPEND]
QED

Theorem fill_terms_arr_spec:
  ∀l lv neg negv i iv cs vs cav vav.
  LIST_TYPE (PAIR_TYPE INT NUM) l lv ∧ BOOL neg negv ∧ NUM i iv ∧
  LENGTH cs = i + LENGTH l ∧ LENGTH vs = LENGTH cs
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "fill_terms_arr" (get_ml_prog_state()))
    [negv; lv; cav; vav; iv]
    (ARRAY_OF INT cav cs * ARRAY_OF NUM vav vs)
    (POSTv u.
      ARRAY_OF INT cav
        (TAKE i cs ++ MAP (λ(c,v). if neg then -c else c) l) *
      ARRAY_OF NUM vav (TAKE i vs ++ MAP SND l))
Proof
  Induct>>rw[]>>
  xcf "fill_terms_arr" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def]
  >- (
    xmatch>>xcon>>
    simp[TAKE_LENGTH_ID_rwt]>>
    xsimpl)>>
  rename1`PAIR_TYPE INT NUM t _`>>
  PairCases_on`t`>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  xlet`POSTv x. ARRAY_OF INT cav cs * ARRAY_OF NUM vav vs *
    &INT (if neg then -t0 else t0) x`
  >- (
    xif
    >- (xapp>>xsimpl>>qexists_tac`t0`>>simp[])>>
    xvar>>xsimpl)>>
  xlet_auto_spec (SOME (Q.ISPEC`INT` ARRAY_OF_unsafe_update_spec))
  >- (xsimpl>>simp[])>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_unsafe_update_spec))
  >- (xsimpl>>simp[])>>
  xlet_auto_spec (SOME (Q.ISPEC`INT` num_add_arr_spec))
  >- (xsimpl>>simp[])>>
  xapp>>
  qexistsl_tac[`emp`,`LUPDATE t1 i vs`,`neg`,`i + 1`,
    `LUPDATE (if neg then -t0 else t0) i cs`]>>
  xsimpl>>
  simp[TAKE_SUC_LUPDATE]>>
  xsimpl
QED

(* (enc c b, or the encoding of its negation if neg, and its largest
  variable) *)
Quote add_cakeml:
  fun enc_slot_arr neg c b =
    case c of (l,d) =>
    case sum_max_abs l 0 0 0 0 of (s,(mc,(mv,n))) =>
      let
        val ca = Array.array n 0
        val va = Array.array n 0
        val u = fill_terms_arr neg l ca va 0
        val d1 = if neg then s + 1 - d else d
      in
        (Stored (Array.subvector ca 0 n) (Array.subvector va 0 n) d1 mc s b 0,
          mv)
      end
End

Theorem enc_slot_arr_spec:
  ∀neg negv c cv b bv.
  BOOL neg negv ∧ constraint_TYPE c cv ∧ BOOL b bv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "enc_slot_arr" (get_ml_prog_state()))
    [negv; cv; bv]
    emp
    (POSTv v.
      &PAIR_TYPE NPBC_SLOT_SLOT_TYPE NUM
        (if neg then neg_slot c b else enc_mv c b) v)
Proof
  rpt strip_tac>>
  PairCases_on`c`>>
  xcf "enc_slot_arr" (get_ml_prog_state ())>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  gvs[sum_max_abs_thm,PAIR_TYPE_def]>>
  xmatch>>
  xlet`POSTv cav. ARRAY_OF INT cav (REPLICATE (LENGTH c0) 0)`
  >- (xapp_spec (Q.ISPEC`INT` ARRAY_OF_alloc_spec)>>xsimpl)>>
  xlet`POSTv vav. ARRAY_OF INT cav (REPLICATE (LENGTH c0) 0) *
    ARRAY_OF NUM vav (REPLICATE (LENGTH c0) 0)`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_alloc_spec)>>xsimpl>>
    qexists_tac`LENGTH c0`>>xsimpl)>>
  xlet`POSTv u.
    ARRAY_OF INT cav (MAP (λ(c,v). if neg then -c else c) c0) *
    ARRAY_OF NUM vav (MAP SND c0)`
  >- (
    xapp_spec fill_terms_arr_spec>>
    qexistsl_tac[`emp`,`REPLICATE (LENGTH c0) 0`,`neg`,`c0`,`0`,
      `REPLICATE (LENGTH c0) 0`]>>
    xsimpl)>>
  xlet`POSTv dv.
    ARRAY_OF INT cav (MAP (λ(c,v). if neg then -c else c) c0) *
    ARRAY_OF NUM vav (MAP SND c0) *
    &INT (if neg then &lslack c0 + 1 - c1 else c1) dv`
  >- (
    xif
    >- (
      xlet_autop>>xapp>>xsimpl>>
      qexistsl_tac[`c1`,`&(lslack c0 + 1)`]>>
      fs[NUM_def,GSYM integerTheory.INT_ADD])>>
    xvar>>xsimpl)>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_subvector_spec))
  >- (xsimpl>>simp[])>>
  xlet_auto_spec (SOME (Q.ISPEC`INT` ARRAY_OF_subvector_spec))
  >- (xsimpl>>simp[])>>
  xlet_autop>>
  xcon>>xsimpl>>
  `MAP (λ(c,v). c) c0 = MAP FST c0` by simp[MAP_EQ_f,FORALL_PROD]>>
  Cases_on`neg`>>
  gvs[neg_slot_def,enc_mv_def,sum_max_abs_thm,PAIR_TYPE_def,
    fetch "-" "NPBC_SLOT_SLOT_TYPE_def",TAKE_LENGTH_ID_rwt,
    terms_fst_MAP,terms_snd_MAP,terms_neg_fst_MAP,LAMBDA_PROD]
QED

Quote add_cakeml:
  fun enc_mv c b = enc_slot_arr False c b
End

Theorem enc_mv_v_thm:
  (constraint_TYPE --> BOOL --> PAIR_TYPE NPBC_SLOT_SLOT_TYPE NUM)
    enc_mv ^(fetch_v "enc_mv" (get_ml_prog_state()))
Proof
  irule app2_IMP_Arrow>>
  qexists_tac`p`>>
  conj_tac
  >- (
    rw[]>>
    xcf "enc_mv" (get_ml_prog_state ())>>
    xlet_autop>>
    xapp_spec enc_slot_arr_spec>>
    xsimpl>>
    qexistsl_tac[`F`,`x`,`y`]>>
    simp[BOOL_False_Conv])>>
  simp[fetch "-" "enc_mv_v_def"]>>
  once_rewrite_tac[GSYM letrec_pull_params_repack]>>
  irule curried_naryRecclosure>>
  EVAL_TAC>>
  simp[]
QED

val _ = add_v_thms ("enc_mv","enc_mv",enc_mv_v_thm,TRUTH);

Quote add_cakeml:
  fun neg_slot c b = enc_slot_arr True c b
End

Theorem neg_slot_v_thm:
  (constraint_TYPE --> BOOL --> PAIR_TYPE NPBC_SLOT_SLOT_TYPE NUM)
    neg_slot ^(fetch_v "neg_slot" (get_ml_prog_state()))
Proof
  irule app2_IMP_Arrow>>
  qexists_tac`p`>>
  conj_tac
  >- (
    rw[]>>
    xcf "neg_slot" (get_ml_prog_state ())>>
    xlet_autop>>
    xapp_spec enc_slot_arr_spec>>
    xsimpl>>
    qexistsl_tac[`T`,`x`,`y`]>>
    simp[BOOL_True_Conv])>>
  simp[fetch "-" "neg_slot_v_def"]>>
  once_rewrite_tac[GSYM letrec_pull_params_repack]>>
  irule curried_naryRecclosure>>
  EVAL_TAC>>
  simp[]
QED

val _ = add_v_thms ("neg_slot","neg_slot",neg_slot_v_thm,TRUTH);

Quote add_cakeml:
  fun opt_update_arr fml c id assg st =
    case c of
      None => (fml,(id,(assg,st)))
    | Some (c,b) =>
      (case enc_mv c b of (s,mv) =>
        store_slot_arr fml s mv id assg st)
End

Quote add_cakeml:
  fun opt_update_neg_arr fml c b id assg st =
    case neg_slot c b of (s,mv) =>
      store_slot_arr fml s mv id assg st
End

Theorem opt_update_arr_spec:
  OPTION_TYPE bconstraint_TYPE c cv ∧
  NUM id idv ∧
  NUM st stv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "opt_update_arr" (get_ml_prog_state()))
    [fmlv; cv; idv; assgv; stv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg)
    (POSTv v.
        SEP_EXISTS fmlv' fmlls' id' assgv' assg' st'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        &(opt_update fmlls c id assg st = (fmlls',id',assg',st') ∧
          PAIR_TYPE ($=) (PAIR_TYPE NUM (PAIR_TYPE ($=) NUM))
            (fmlv',id',assgv',st') v))
Proof
  Cases_on`c`>>rw[]>>
  xcf"opt_update_arr"(get_ml_prog_state ())>>
  fs[OPTION_TYPE_def]
  >- (
    xmatch>>
    rpt xlet_autop>>
    xcon>>xsimpl>>
    simp[PAIR_TYPE_def]>>
    xsimpl)>>
  Cases_on`x`>>fs[PAIR_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  gvs[enc_mv_enc,PAIR_TYPE_def]>>
  xmatch>>
  xapp>>
  xsimpl>>
  qexistsl_tac[`emp`,`st`,`enc q r 0`,`max_var (FST q)`,`id`,`fmlls`,`assg`]>>
  simp[fslot_TYPE_def,opt_update_def,enc_mv_enc]>>
  xsimpl>>
  rw[PAIR_TYPE_def]>>
  xsimpl
QED

Theorem opt_update_neg_arr_spec:
  constraint_TYPE c cv ∧
  BOOL b bv ∧
  NUM id idv ∧
  NUM st stv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "opt_update_neg_arr" (get_ml_prog_state()))
    [fmlv; cv; bv; idv; assgv; stv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg)
    (POSTv v.
        SEP_EXISTS fmlv' fmlls' id' assgv' assg' st'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        &(opt_update_neg fmlls c b id assg st = (fmlls',id',assg',st') ∧
          PAIR_TYPE ($=) (PAIR_TYPE NUM (PAIR_TYPE ($=) NUM))
            (fmlv',id',assgv',st') v))
Proof
  rw[]>>
  xcf"opt_update_neg_arr"(get_ml_prog_state ())>>
  xlet_autop>>
  gvs[neg_slot_enc,PAIR_TYPE_def]>>
  xmatch>>
  xapp>>
  xsimpl>>
  qexistsl_tac[`emp`,`st`,`enc (not c) b 0`,`max_var (FST c)`,`id`,`fmlls`,`assg`]>>
  simp[fslot_TYPE_def,opt_update_def,enc_mv_enc,max_var_not]>>
  xsimpl>>
  rw[PAIR_TYPE_def]>>
  xsimpl
QED

Definition nabs_def:
  nabs i = Num (ABS i)
End

val res = cml_trans nabs_def;

Definition w8z_def:
  w8z = (0w: word8)
End

Definition w8o_def:
  w8o = (1w: word8)
End

val w8z_v_thm = cml_trans w8z_def;
val w8o_v_thm = cml_trans w8o_def;

(* The slack of the constraint over its terms from index i down, stopping
  once it reaches lim *)
Quote add_cakeml:
  fun rup_pass1_arr assg st st1 cs vs lim i acc =
  if lim <= acc then acc
  else if i = 0 then acc
  else
    let
      val i1 = i - 1
      val n = Unsafe.vsub vs i1
      val c = Unsafe.vsub cs i1
      val v = Unsafe.sub assg n
    in
      if 0 <= c then
        rup_pass1_arr assg st st1 cs vs lim i1
          (if v < st orelse v = st1 then acc + c else acc)
      else
        rup_pass1_arr assg st st1 cs vs lim i1
          (if v = st1 then acc else acc - c)
    end
End

Theorem rup_pass1_arr_spec:
  ∀i acc iv accv.
  NUM st stv ∧
  NUM st1 st1v ∧
  VECTOR_TYPE INT cs csv ∧
  VECTOR_TYPE NUM vs vsv ∧
  NUM lim limv ∧
  NUM i iv ∧
  NUM acc accv ∧
  i ≤ length cs ∧ i ≤ length vs ∧
  rup_pass1_fast assg st st1 cs vs lim i acc = (acc',T)
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "rup_pass1_arr" (get_ml_prog_state()))
    [assgv; stv; st1v; csv; vsv; limv; iv; accv]
    (ARRAY_OF NUM assgv assg)
    (POSTv v.
      ARRAY_OF NUM assgv assg * &NUM acc' v)
Proof
  Induct
  >- (
    rw[]>>
    pop_assum mp_tac>> simp[Once rup_pass1_fast_def]>> strip_tac>>
    xcf "rup_pass1_arr" (get_ml_prog_state ())>>
    xlet_autop>>
    xif
    >- (xvar>>xsimpl>>gvs[])>>
    xlet_autop>>
    xif>>
    asm_exists_tac>>simp[]>>
    xvar>>xsimpl>>gvs[])>>
  rw[]>>
  pop_assum mp_tac>> simp[Once rup_pass1_fast_def]>> strip_tac>>
  xcf "rup_pass1_arr" (get_ml_prog_state ())>>
  xlet_autop>>
  xif
  >- (xvar>>xsimpl>>gvs[])>>
  xlet_autop>>
  xif>>
  asm_exists_tac>>simp[]>>
  rpt xlet_autop>>
  `sub vs i < LENGTH assg` by (CCONTR_TAC>>gvs[])>>
  gvs[]>>
  xlet`POSTv v. ARRAY_OF NUM assgv assg * &NUM (EL (sub vs i) assg) v`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_unsafe_sub_spec)>>xsimpl>>
    qexistsl_tac[`emp`,`assg`,`sub vs i`]>>xsimpl)>>
  xlet_autop>>
  xif
  >- (
    gvs[]>>
    xlet_autop>>
    xlet`POSTv bv. ARRAY_OF NUM assgv assg *
      &BOOL (EL (sub vs i) assg < st ∨ EL (sub vs i) assg = st1) bv`
    >- (
      xlog>>xsimpl>>rw[]>>gvs[]>>
      xapp_spec (mlbasicsProgTheory.eq_v_thm |>
        INST_TYPE [alpha |-> ``:num``])>>
      xsimpl>>
      rpt(first_x_assum (irule_at Any))>>
      simp[EqualityType_NUM_BOOL])>>
    xlet`POSTv v. ARRAY_OF NUM assgv assg *
      &NUM (if EL (sub vs i) assg < st ∨ EL (sub vs i) assg = st1
            then acc + Num (sub cs i) else acc) v`
    >- (
      xif
      >- (
        xapp>>xsimpl>>
        qexistsl_tac[`sub cs i`,`&acc`]>>
        gvs[NUM_def]>>
        `&(acc + Num (sub cs i)) = &acc + sub cs i` by intLib.ARITH_TAC>>
        simp[])>>
      xvar>>xsimpl)>>
    xapp>>
    simp[PULL_EXISTS]>>
    first_x_assum (irule_at Any)>>
    simp[])>>
  gvs[]>>
  xlet`POSTv bv. ARRAY_OF NUM assgv assg * &BOOL (EL (sub vs i) assg = st1) bv`
  >- (
    xapp_spec (mlbasicsProgTheory.eq_v_thm |>
      INST_TYPE [alpha |-> ``:num``])>>
    xsimpl>>
    rpt(first_x_assum (irule_at Any))>>
    simp[EqualityType_NUM_BOOL])>>
  xlet`POSTv v. ARRAY_OF NUM assgv assg *
    &NUM (if EL (sub vs i) assg = st1 then acc
          else acc + Num (-sub cs i)) v`
  >- (
    xif
    >- (xvar>>xsimpl)>>
    xapp>>xsimpl>>
    qexistsl_tac[`sub cs i`,`&acc`]>>
    gvs[NUM_def]>>
    `&(acc + Num (-sub cs i)) = &acc - sub cs i` by intLib.ARITH_TAC>>
    simp[])>>
  xapp>>
  simp[PULL_EXISTS]>>
  first_x_assum (irule_at Any)>>
  simp[]
QED

(* Assigns the unassigned variables that the slack forces, over the terms
  from index i down *)
Quote add_cakeml:
  fun rup_pass2_arr assg st st1 gap cs vs i =
  if i = 0 then ()
  else
    let
      val i1 = i - 1
      val n = Unsafe.vsub vs i1
    in
      if Unsafe.sub assg n < st then
        let val c = Unsafe.vsub cs i1 in
          if 0 <= c then
            if gap < c then
              (Unsafe.update assg n st1;
               rup_pass2_arr assg st st1 gap cs vs i1)
            else rup_pass2_arr assg st st1 gap cs vs i1
          else if gap < 0 - c then
            (Unsafe.update assg n st;
             rup_pass2_arr assg st st1 gap cs vs i1)
          else rup_pass2_arr assg st st1 gap cs vs i1
        end
      else rup_pass2_arr assg st st1 gap cs vs i1
    end
End

Theorem rup_pass2_arr_spec:
  ∀i assg iv.
  NUM st stv ∧
  NUM st1 st1v ∧
  NUM gap gapv ∧
  VECTOR_TYPE INT cs csv ∧
  VECTOR_TYPE NUM vs vsv ∧
  NUM i iv ∧
  i ≤ length cs ∧ i ≤ length vs ∧
  rup_pass2_fast assg st st1 gap cs vs i = (assg1,T)
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "rup_pass2_arr" (get_ml_prog_state()))
    [assgv; stv; st1v; gapv; csv; vsv; iv]
    (ARRAY_OF NUM assgv assg)
    (POSTv v.
      ARRAY_OF NUM assgv assg1 * &UNIT_TYPE () v)
Proof
  Induct
  >- (
    rw[]>>
    pop_assum mp_tac>> simp[Once rup_pass2_fast_def]>> strip_tac>>
    xcf "rup_pass2_arr" (get_ml_prog_state ())>>
    xlet_autop>>
    xif>>
    asm_exists_tac>>simp[]>>
    xcon>>xsimpl>>gvs[])>>
  rw[]>>
  pop_assum mp_tac>> simp[Once rup_pass2_fast_def]>> strip_tac>>
  xcf "rup_pass2_arr" (get_ml_prog_state ())>>
  xlet_autop>>
  xif>>
  asm_exists_tac>>simp[]>>
  rpt xlet_autop>>
  `sub vs i < LENGTH assg` by (CCONTR_TAC>>gvs[])>>
  gvs[]>>
  xlet`POSTv v. ARRAY_OF NUM assgv assg * &NUM (EL (sub vs i) assg) v`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_unsafe_sub_spec)>>xsimpl>>
    qexistsl_tac[`emp`,`assg`,`sub vs i`]>>xsimpl)>>
  xlet_autop>>
  reverse xif
  >- (xapp>>gvs[])>>
  gvs[]>>
  rpt xlet_autop>>
  xif
  >- (
    gvs[]>>
    xlet`POSTv bv. ARRAY_OF NUM assgv assg * &BOOL (gap < Num (sub cs i)) bv`
    >- (
      xapp>>xsimpl>>
      qexistsl_tac[`sub cs i`,`&gap`]>>
      gvs[NUM_def]>>
      `&gap < sub cs i ⇔ gap < Num (sub cs i)` by intLib.ARITH_TAC>>
      simp[])>>
    xif
    >- (
      xlet`POSTv uv. ARRAY_OF NUM assgv (LUPDATE st1 (sub vs i) assg)`
      >- (
        xapp_spec (Q.ISPEC`NUM` ARRAY_OF_unsafe_update_spec)>>xsimpl>>
        qexistsl_tac[`emp`,`assg`,`st1`,`sub vs i`]>>xsimpl)>>
      xapp>>gvs[])>>
    xapp>>gvs[])>>
  gvs[]>>
  xlet_autop>>
  xlet`POSTv bv. ARRAY_OF NUM assgv assg * &BOOL (gap < Num (-sub cs i)) bv`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`-sub cs i`,`&gap`]>>
    gvs[NUM_def]>>
    `&gap < -sub cs i ⇔ gap < Num (-sub cs i)` by intLib.ARITH_TAC>>
    simp[])>>
  xif
  >- (
    xlet`POSTv uv. ARRAY_OF NUM assgv (LUPDATE st (sub vs i) assg)`
    >- (
      xapp_spec (Q.ISPEC`NUM` ARRAY_OF_unsafe_update_spec)>>xsimpl>>
      qexistsl_tac[`emp`,`assg`,`st`,`sub vs i`]>>xsimpl)>>
    xapp>>gvs[])>>
  xapp>>gvs[]
QED

(* rup_pass1_arr in small arithmetic: the stamps, the entries of the
  assignment, lim and acc plus the absolute coefficients still to be read
  are below 2 ** 30 *)
Quote add_cakeml:
  fun rup_pass1_small assg st st1 cs vs lim i acc =
  if Unsafe.Arith.<= lim acc then acc
  else if i = 0 then acc
  else
    let
      val i1 = Unsafe.Arith.subWitness i 1 vs
      val n = Unsafe.vsub vs i1
      val c = Unsafe.vsub cs i1
      val v = Unsafe.sub assg n
    in
      if Unsafe.Arith.<= 0 c then
        rup_pass1_small assg st st1 cs vs lim i1
          (if Unsafe.Arith.< v st orelse Unsafe.Arith.= v st1
           then Unsafe.Arith.+ acc c else acc)
      else
        rup_pass1_small assg st st1 cs vs lim i1
          (if Unsafe.Arith.= v st1 then acc else Unsafe.Arith.- acc c)
    end
End

Theorem rup_pass1_small_spec:
  ∀i acc iv accv.
  NUM st stv ∧
  NUM st1 st1v ∧ st1 = st + 1 ∧
  VECTOR_TYPE INT cs csv ∧
  VECTOR_TYPE NUM vs vsv ∧
  NUM lim limv ∧
  NUM i iv ∧
  NUM acc accv ∧
  i ≤ length cs ∧ i ≤ length vs ∧
  stamps_ok assg st ∧ lim < 2 ** 30 ∧
  acc + SUM (GENLIST (λj. Num (ABS (sub cs j))) i) < 2 ** 30 ∧
  rup_pass1_fast assg st st1 cs vs lim i acc = (acc',T)
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "rup_pass1_small" (get_ml_prog_state()))
    [assgv; stv; st1v; csv; vsv; limv; iv; accv]
    (ARRAY_OF NUM assgv assg)
    (POSTv v.
      ARRAY_OF NUM assgv assg * &NUM acc' v)
Proof
  Induct
  >- (
    rw[]>>
    qpat_x_assum`rup_pass1_fast _ _ _ _ _ _ _ _ = _` mp_tac>>
    simp[Once rup_pass1_fast_def]>> strip_tac>>
    xcf "rup_pass1_small" (get_ml_prog_state ())>>
    xlet_auto_spec (SOME num_le_spec)
    >- xsimpl>>
    xif
    >- (xvar>>xsimpl>>gvs[])>>
    xlet_autop>>
    xif>>
    asm_exists_tac>>simp[]>>
    xvar>>xsimpl>>gvs[])>>
  rw[]>>
  qpat_x_assum`rup_pass1_fast _ _ _ _ _ _ _ _ = _` mp_tac>>
  simp[Once rup_pass1_fast_def]>> strip_tac>>
  drule stamps_ok_bounds>>strip_tac>>
  qpat_x_assum`acc + SUM _ < _` mp_tac>>
  simp[GENLIST,SUM_SNOC]>>
  strip_tac>>
  xcf "rup_pass1_small" (get_ml_prog_state ())>>
  xlet_auto_spec (SOME num_le_spec)
  >- xsimpl>>
  xif
  >- (xvar>>xsimpl>>gvs[])>>
  xlet_autop>>
  xif>>
  asm_exists_tac>>simp[]>>
  xlet_auto_spec (SOME num_sub_vec_spec)
  >- xsimpl>>
  rpt xlet_autop>>
  `sub vs i < LENGTH assg` by (CCONTR_TAC>>gvs[])>>
  gvs[]>>
  xlet`POSTv v. ARRAY_OF NUM assgv assg * &NUM (EL (sub vs i) assg) v`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_unsafe_sub_spec)>>
    qexistsl_tac[`emp`,`assg`,`sub vs i`]>>xsimpl)>>
  `EL (sub vs i) assg < 1073741824` by gvs[]>>
  xlet_auto_spec (SOME unsafe_arith_le_spec)
  >- (
    xsimpl>>
    `Num (ABS (sub cs i)) < 1073741824` by decide_tac>>
    pop_assum mp_tac>>
    rpt (pop_assum kall_tac)>>
    intLib.ARITH_TAC)>>
  xif
  >- (
    `&Num (sub cs i) = sub cs i` by simp[integerTheory.INT_OF_NUM]>>
    `∀cv. INT (sub cs i) cv ⇒ NUM (Num (sub cs i)) cv` by simp[NUM_def]>>
    pop_assum drule>>strip_tac>>
    `ABS (sub cs i) = sub cs i` by simp[integerTheory.INT_ABS_EQ_ID]>>
    xlet_auto_spec (SOME num_lt_spec)
    >- (xsimpl>>decide_tac)>>
    xlet`POSTv bv. ARRAY_OF NUM assgv assg *
      &BOOL (EL (sub vs i) assg < st ∨ EL (sub vs i) assg = st + 1) bv`
    >- (
      xlog>>xsimpl>>rw[]>>gvs[]>>
      xapp_spec (INST_TYPE [alpha |-> ``:'ffi``] num_eq_spec)>>
      qexistsl_tac[`ARRAY_OF NUM assgv assg`,`st + 1`,`EL (sub vs i) assg`]>>
      xsimpl>>gvs[])>>
    xlet`POSTv v. ARRAY_OF NUM assgv assg *
      &NUM (if EL (sub vs i) assg < st ∨ EL (sub vs i) assg = st + 1
            then acc + Num (sub cs i) else acc) v`
    >- (
      xif
      >- (
        xapp_spec (INST_TYPE [alpha |-> ``:'ffi``] num_add_spec)>>
        qexistsl_tac[`ARRAY_OF NUM assgv assg`,`Num (sub cs i)`,`acc`]>>
        xsimpl>>gvs[])>>
      xvar>>xsimpl)>>
    xapp>>
    first_x_assum (irule_at Any)>>
    rw[]>>gvs[])>>
  gvs[integerTheory.INT_NOT_LE]>>
  `ABS (sub cs i) = -sub cs i` by simp[integerTheory.INT_ABS]>>
  xlet_auto_spec (SOME (INST_TYPE [alpha |-> ``:'ffi``] num_eq_spec))
  >- (xsimpl>>gvs[])>>
  xlet`POSTv v. ARRAY_OF NUM assgv assg *
    &NUM (if EL (sub vs i) assg = st + 1 then acc
          else acc + Num (-sub cs i)) v`
  >- (
    xif
    >- (xvar>>xsimpl)>>
    xapp_spec (INST_TYPE [alpha |-> ``:'ffi``] unsafe_arith_sub_spec)>>
    qexistsl_tac[`ARRAY_OF NUM assgv assg`,`sub cs i`,`&acc`]>>
    xsimpl>>
    gvs[NUM_def,GSYM integerTheory.INT_ADD]>>
    `acc + Num (-sub cs i) < 1073741824` by decide_tac>>
    pop_assum mp_tac>>
    qpat_x_assum`sub cs i < 0` mp_tac>>
    rpt (pop_assum kall_tac)>>
    ntac 2 strip_tac>>
    `&acc + &Num (-sub cs i) = &acc − sub cs i` by intLib.ARITH_TAC>>
    simp[]>>
    intLib.ARITH_TAC)>>
  xapp>>
  first_x_assum (irule_at Any)>>
  rw[]>>gvs[]
QED

(* rup_pass2_arr in small arithmetic: the stamps, the entries of the
  assignment, gap and the absolute coefficients are below 2 ** 30 *)
Quote add_cakeml:
  fun rup_pass2_small assg st st1 gap cs vs i =
  if i = 0 then ()
  else
    let
      val i1 = Unsafe.Arith.subWitness i 1 vs
      val n = Unsafe.vsub vs i1
    in
      if Unsafe.Arith.< (Unsafe.sub assg n) st then
        let val c = Unsafe.vsub cs i1 in
          if Unsafe.Arith.<= 0 c then
            if Unsafe.Arith.< gap c then
              (Unsafe.update assg n st1;
               rup_pass2_small assg st st1 gap cs vs i1)
            else rup_pass2_small assg st st1 gap cs vs i1
          else if Unsafe.Arith.< gap (Unsafe.Arith.- 0 c) then
            (Unsafe.update assg n st;
             rup_pass2_small assg st st1 gap cs vs i1)
          else rup_pass2_small assg st st1 gap cs vs i1
        end
      else rup_pass2_small assg st st1 gap cs vs i1
    end
End

Theorem rup_pass2_small_spec:
  ∀i assg iv.
  NUM st stv ∧
  NUM st1 st1v ∧ st1 = st + 1 ∧
  NUM gap gapv ∧
  VECTOR_TYPE INT cs csv ∧
  VECTOR_TYPE NUM vs vsv ∧
  NUM i iv ∧
  i ≤ length cs ∧ i ≤ length vs ∧
  stamps_ok assg st ∧ gap < 2 ** 30 ∧
  (∀j. j < i ⇒ Num (ABS (sub cs j)) < 2 ** 30) ∧
  rup_pass2_fast assg st st1 gap cs vs i = (assg1,T)
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "rup_pass2_small" (get_ml_prog_state()))
    [assgv; stv; st1v; gapv; csv; vsv; iv]
    (ARRAY_OF NUM assgv assg)
    (POSTv v.
      ARRAY_OF NUM assgv assg1 * &UNIT_TYPE () v)
Proof
  Induct
  >- (
    rw[]>>
    pop_assum mp_tac>> simp[Once rup_pass2_fast_def]>> strip_tac>>
    xcf "rup_pass2_small" (get_ml_prog_state ())>>
    xlet_autop>>
    xif>>
    asm_exists_tac>>simp[]>>
    xcon>>xsimpl>>gvs[])>>
  rw[]>>
  qpat_x_assum`rup_pass2_fast _ _ _ _ _ _ _ = _` mp_tac>>
  simp[Once rup_pass2_fast_def]>> strip_tac>>
  drule stamps_ok_bounds>>strip_tac>>
  `Num (ABS (sub cs i)) < 1073741824` by (
    qpat_assum `∀j. j < SUC i ⇒ _` (qspec_then `i` mp_tac)>>simp[])>>
  xcf "rup_pass2_small" (get_ml_prog_state ())>>
  xlet_autop>>
  xif>>
  asm_exists_tac>>simp[]>>
  xlet_auto_spec (SOME num_sub_vec_spec)
  >- xsimpl>>
  xlet_autop>>
  `sub vs i < LENGTH assg` by (CCONTR_TAC>>gvs[])>>
  gvs[]>>
  xlet`POSTv v. ARRAY_OF NUM assgv assg * &NUM (EL (sub vs i) assg) v`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_unsafe_sub_spec)>>
    qexistsl_tac[`emp`,`assg`,`sub vs i`]>>xsimpl)>>
  xlet_auto_spec (SOME (INST_TYPE [alpha |-> ``:'ffi``] num_lt_spec))
  >- (xsimpl>>gvs[])>>
  reverse xif
  >- (xapp>>gvs[])>>
  xlet_autop>>
  xlet_auto_spec (SOME unsafe_arith_le_spec)
  >- (
    xsimpl>>
    `Num (ABS (sub cs i)) < 1073741824` by gvs[]>>
    pop_assum mp_tac>>
    rpt (pop_assum kall_tac)>>
    intLib.ARITH_TAC)>>
  xif
  >- (
    `&Num (sub cs i) = sub cs i` by simp[integerTheory.INT_OF_NUM]>>
    `∀cv. INT (sub cs i) cv ⇒ NUM (Num (sub cs i)) cv` by simp[NUM_def]>>
    pop_assum drule>>strip_tac>>
    `ABS (sub cs i) = sub cs i` by simp[integerTheory.INT_ABS_EQ_ID]>>
    `Num (sub cs i) < 1073741824` by (
      qpat_assum `∀j. j < SUC i ⇒ _` (qspec_then `i` mp_tac)>>
      qpat_x_assum `ABS (sub cs i) = _` (fn th => rewrite_tac[th])>>
      simp[])>>
    xlet_auto_spec (SOME (INST_TYPE [alpha |-> ``:'ffi``] num_lt_spec))
    >- (xsimpl>>gvs[])>>
    xif
    >- (
      xlet`POSTv uv. ARRAY_OF NUM assgv (LUPDATE (st + 1) (sub vs i) assg)`
      >- (
        xapp_spec (Q.ISPEC`NUM` ARRAY_OF_unsafe_update_spec)>>
        qexistsl_tac[`emp`,`assg`,`st + 1`,`sub vs i`]>>xsimpl)>>
      xapp>>gvs[]>>
      irule stamps_ok_LUPDATE>>simp[])>>
    xapp>>gvs[])>>
  gvs[integerTheory.INT_NOT_LE]>>
  `Num (-sub cs i) < 1073741824` by (
    qpat_assum `∀j. j < SUC i ⇒ _` (qspec_then `i` mp_tac)>>
    `ABS (sub cs i) = -sub cs i` by simp[integerTheory.INT_ABS]>>
    pop_assum (fn th => rewrite_tac[th])>>
    simp[])>>
  xlet`POSTv v. ARRAY_OF NUM assgv assg * &NUM (Num (-sub cs i)) v`
  >- (
    xapp_spec (INST_TYPE [alpha |-> ``:'ffi``] unsafe_arith_sub_spec)>>
    qexistsl_tac[`ARRAY_OF NUM assgv assg`,`sub cs i`,`0`]>>
    xsimpl>>
    simp[NUM_def,integerTheory.INT_SUB_LZERO]>>
    qpat_x_assum`Num (-sub cs i) < _` mp_tac>>
    qpat_x_assum`sub cs i < 0` mp_tac>>
    rpt (pop_assum kall_tac)>>
    ntac 2 strip_tac>>
    `&Num (-sub cs i) = -sub cs i` by intLib.ARITH_TAC>>
    simp[]>>
    intLib.ARITH_TAC)>>
  xlet_auto_spec (SOME (INST_TYPE [alpha |-> ``:'ffi``] num_lt_spec))
  >- (xsimpl>>gvs[])>>
  xif
  >- (
    xlet`POSTv uv. ARRAY_OF NUM assgv (LUPDATE st (sub vs i) assg)`
    >- (
      xapp_spec (Q.ISPEC`NUM` ARRAY_OF_unsafe_update_spec)>>
      qexistsl_tac[`emp`,`assg`,`st`,`sub vs i`]>>xsimpl)>>
    xapp>>gvs[]>>
    irule stamps_ok_LUPDATE>>simp[])>>
  xapp>>gvs[]
QED

(* Returns true if the stored constraint with these fields is falsified
  under the assignment *)
Quote add_cakeml:
  fun update_assg_fields_arr assg st cs vs d mc sm =
  if d <= 0 then False
  else if sm < 536870912 andalso d <= sm then
    let
      val lim = Unsafe.Arith.+ d mc
      val st1 = Unsafe.Arith.+ st 1
      val len = Vector.length cs
      val max = rup_pass1_small assg st st1 cs vs lim len 0
    in
      if Unsafe.Arith.<= lim max then False
      else if Unsafe.Arith.< max d then True
      else (rup_pass2_small assg st st1 (Unsafe.Arith.- max d) cs vs len; False)
    end
  else
    let
      val lim = d + mc
      val st1 = st + 1
      val len = Vector.length cs
      val max = rup_pass1_arr assg st st1 cs vs lim len 0
    in
      if lim <= max then False
      else if max < d then True
      else (rup_pass2_arr assg st st1 (max - d) cs vs len; False)
    end
End

Theorem update_assg_fields_arr_spec:
  VECTOR_TYPE INT cs csv ∧
  VECTOR_TYPE NUM vs vsv ∧
  INT d dv ∧
  NUM mc mcv ∧
  NUM sm smv ∧
  NUM st stv ∧
  wf_slot (Stored cs vs d mc sm b h) ∧ stamps_ok assg st ∧
  update_assg_slot assg st (Stored cs vs d mc sm b h) = (res,assg1,T)
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "update_assg_fields_arr" (get_ml_prog_state()))
    [assgv; stv; csv; vsv; dv; mcv; smv]
    (ARRAY_OF NUM assgv assg)
    (POSTv v.
      ARRAY_OF NUM assgv assg1 * &BOOL res v)
Proof
  rw[]>>
  gvs[GSYM update_assg_fast_eq,update_assg_fast_def]>>
  xcf "update_assg_fields_arr" (get_ml_prog_state ())>>
  xlet_autop>>
  xif
  >- (gvs[]>>xcon>>xsimpl)>>
  gvs[]>>
  rpt (pairarg_tac>>gvs[])>>
  `pre` by (every_case_tac>>gvs[])>>
  xlet_autop>>
  xlet`POSTv bv. ARRAY_OF NUM assgv assg *
    &BOOL (sm < 536870912 ∧ d ≤ &sm) bv`
  >- (
    xlog>>xsimpl>>
    Cases_on`sm < 536870912`>>gvs[]>>
    xapp>>xsimpl>>
    qexistsl_tac[`&sm`,`d`]>>
    gvs[NUM_def])>>
  xif
  >- (
    drule wf_slot_sm>>strip_tac>>
    drule stamps_ok_bounds>>strip_tac>>
    `Num d ≤ sm ∧ &Num d = d` by (
      qpat_x_assum`_ ∧ d ≤ &sm` mp_tac>>
      qpat_x_assum`¬(d ≤ 0)` mp_tac>>
      rpt (pop_assum kall_tac)>>
      intLib.ARITH_TAC)>>
    xlet`POSTv v. ARRAY_OF NUM assgv assg * &NUM (mc + Num d) v`
    >- (
      xapp_spec (INST_TYPE [alpha |-> ``:'ffi``] unsafe_arith_add_spec)>>
      qexistsl_tac[`ARRAY_OF NUM assgv assg`,`&mc`,`d`]>>
      xsimpl>>
      qpat_assum`NUM mc mcv` (fn th => simp[NUM_def,REWRITE_RULE [NUM_def] th])>>
      qpat_x_assum`Num d ≤ sm` mp_tac>>
      qpat_x_assum`&Num d = d` mp_tac>>
      qpat_x_assum`mc ≤ sm` mp_tac>>
      qpat_x_assum`sm < _ ∧ _` mp_tac>>
      rpt (pop_assum kall_tac)>>
      rpt strip_tac>>
      `&(mc + Num d) = d + &mc` by intLib.ARITH_TAC>>
      simp[]>>
      intLib.ARITH_TAC)>>
    xlet_auto_spec (SOME num_add_spec)
    >- (xsimpl>>gvs[])>>
    xlet_autop>>
    xlet`POSTv v. ARRAY_OF NUM assgv assg * &NUM max' v`
    >- (
      `length cs = length vs` by gvs[wf_slot_def]>>
      xapp>>
      qexistsl_tac[`0`,`cs`,`length cs`,`mc + Num d`,`st`,`st + 1`,`vs`]>>
      gvs[NUM_def,INT_def])>>
    `max' ≤ sm` by (
      qpat_x_assum`rup_pass1_fast _ _ _ _ _ _ _ _ = _` mp_tac>>
      simp[rup_pass1_fast_eq]>>
      strip_tac>>
      qspecl_then[`length cs`,`0`] mp_tac
        (Q.INST[`b` |-> `st`,`lim` |-> `mc + Num d`] rup_pass1_slot_le)>>
      simp[])>>
    xlet_auto_spec (SOME num_le_spec)
    >- (xsimpl>>gvs[])>>
    xif
    >- (gvs[]>>xcon>>xsimpl)>>
    xlet`POSTv bv. ARRAY_OF NUM assgv assg * &BOOL (max' < Num d) bv`
    >- (
      `∀v. INT d v ⇒ NUM (Num d) v` by simp[NUM_def]>>
      pop_assum drule>>strip_tac>>
      xapp_spec (INST_TYPE [alpha |-> ``:'ffi``] num_lt_spec)>>
      qexistsl_tac[`ARRAY_OF NUM assgv assg`,`Num d`,`max'`]>>
      xsimpl>>gvs[])>>
    xif
    >- (gvs[]>>xcon>>xsimpl)>>
    xlet`POSTv v. ARRAY_OF NUM assgv assg * &NUM (max' − Num d) v`
    >- (
      xapp_spec (INST_TYPE [alpha |-> ``:'ffi``] unsafe_arith_sub_spec)>>
      qexistsl_tac[`ARRAY_OF NUM assgv assg`,`d`,`&max'`]>>
      xsimpl>>
      qpat_assum`NUM max' _` (fn th => simp[NUM_def,REWRITE_RULE [NUM_def] th])>>
      `sm < 536870912` by gvs[]>>
      pop_assum mp_tac>>
      qpat_x_assum`¬(max' < Num d)` mp_tac>>
      qpat_x_assum`max' ≤ sm` mp_tac>>
      qpat_x_assum`&Num d = d` mp_tac>>
      qpat_x_assum`Num d ≤ sm` mp_tac>>
      rpt (pop_assum kall_tac)>>
      rpt strip_tac>>
      `&(max' − Num d) = &max' − d` by intLib.ARITH_TAC>>
      simp[]>>
      intLib.ARITH_TAC)>>
    xlet`POSTv uv. ARRAY_OF NUM assgv assg'`
    >- (
      `∀j. j < length cs ⇒ Num (ABS (sub cs j)) < 1073741824` by (
        rpt strip_tac>>
        drule_all wf_slot_coeff>>
        gvs[])>>
      xapp>>xsimpl>>
      qexistsl_tac[`emp`,`assg'`,`assg`,`cs`,`max' − Num d`,`length cs`,
        `st`,`vs`]>>
      gvs[wf_slot_def]>>xsimpl)>>
    gvs[]>>xcon>>xsimpl)>>
  qpat_x_assum`¬(sm < _) ∨ _` kall_tac>>
  xlet`POSTv v. ARRAY_OF NUM assgv assg * &NUM (mc + Num d) v`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`&mc`,`d`]>>
    gvs[NUM_def]>>
    `&(mc + Num d) = d + &mc` by intLib.ARITH_TAC>>
    simp[])>>
  xlet_autop>>
  xlet_autop>>
  xlet`POSTv v. ARRAY_OF NUM assgv assg * &NUM max' v`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`cs`,`length cs`,`mc + Num d`,`st`,`st + 1`,`vs`]>>
    gvs[wf_slot_def])>>
  xlet_autop>>
  xif
  >- (gvs[]>>xcon>>xsimpl)>>
  xlet`POSTv bv. ARRAY_OF NUM assgv assg * &BOOL (max' < Num d) bv`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`d`,`&max'`]>>
    gvs[NUM_def]>>
    `&max' < d ⇔ max' < Num d` by intLib.ARITH_TAC>>
    simp[])>>
  xif
  >- (gvs[]>>xcon>>xsimpl)>>
  xlet`POSTv v. ARRAY_OF NUM assgv assg * &NUM (max' − Num d) v`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`d`,`&max'`]>>
    gvs[NUM_def]>>
    `&(max' − Num d) = &max' − d` by intLib.ARITH_TAC>>
    simp[])>>
  xlet`POSTv uv. ARRAY_OF NUM assgv assg'`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`emp`,`assg'`,`assg`,`cs`,`max' − Num d`,`length cs`,
      `st`,`st + 1`,`vs`]>>
    gvs[wf_slot_def]>>xsimpl)>>
  gvs[]>>xcon>>xsimpl
QED

Quote add_cakeml:
  fun check_rup_loop_arr lno b nc fml assg st ls =
  case ls of
    [] =>
      raise Fail (format_failure lno ("contradiction not derived at end of hints"))
  | (n::ns) =>
    (case (if n = 0 then nc else core_only b (Array.lookup fml Empty n)) of
      Empty =>
        raise Fail (format_failure lno (lookup_err_string b ^ Int.toString n))
    | Stored cs vs d mc sm b' h =>
      if update_assg_fields_arr assg st cs vs d mc sm then ()
      else check_rup_loop_arr lno b nc fml assg st ns)
End

Theorem check_rup_loop_arr_spec:
  ∀ns nsv assg res assg'.
  NUM lno lnov ∧
  BOOL b bv ∧
  fslot_TYPE nc ncv ∧ nc ≠ Empty ∧
  NUM st stv ∧ stamps_ok assg st ∧
  LIST_TYPE NUM ns nsv ∧
  check_rup_loop_list b nc fmlls assg st ns = (res,assg',T)
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_rup_loop_arr" (get_ml_prog_state()))
    [lnov; bv; ncv; fmlv; assgv; stv; nsv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg)
    (POSTve
      (λv.
        ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg' *
        &(res ∧ UNIT_TYPE () v))
      (λe.
        ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg' *
        &(Fail_exn e ∧ ¬res)))
Proof
  Induct>>rw[]>>
  xcf "check_rup_loop_arr" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def,check_rup_loop_list_def]
  >- (
    xmatch>>
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>metis_tac[])>>
  xmatch>>
  xlet_autop>>
  qabbrev_tac`s0 = get_rup_constraint_list b fmlls h nc`>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
    &fslot_TYPE s0 v`
  >- (
    xif
    >- (xvar>>xsimpl>>gvs[Abbr`s0`,get_rup_constraint_list_def])>>
    xlet_auto >- (xcon>>xsimpl)>>
    xlet_auto_spec (SOME fslot_lookup_spec) >- xsimpl>>
    gvs[fslot_TYPE_def]>>
    xapp>>xsimpl>>
    gvs[Abbr`s0`,get_rup_constraint_list_def,lookup_core_only_list_def]>>
    metis_tac[wf_slot_core_only])>>
  Cases_on`s0`>>fs[fslot_TYPE_def,SLOT_TYPE_def]
  >- (
    xmatch>>
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>metis_tac[])>>
  xmatch>>
  qpat_x_assum `_ = (res,assg',T)` mp_tac>>
  simp[]>>strip_tac>>
  rpt (pairarg_tac>>gvs[])>>
  `pre` by (every_case_tac>>gvs[])>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg'' *
    &BOOL done' v`
  >- (
    xapp>>xsimpl>>
    gvs[]>>
    first_assum (irule_at Any)>>
    gvs[wf_slot_def]>>
    qexists_tac`ARRAY_OF fslot_TYPE fmlv fmlls`>>xsimpl)>>
  xif
  >- (
    xcon>>xsimpl>>
    gvs[]>>
    xsimpl)>>
  gvs[]>>
  xapp>>xsimpl>>
  metis_tac[stamps_ok_update_assg_slot,FST,SND]
QED

(* A fresh all-unassigned array of at least sz entries, a cleared one once
  the stamp reaches 2 ** 29, or the stamp advanced by 2 (reset_dm_list) *)
Quote add_cakeml:
  fun reset_dm_arr assg st sz =
  let val len = Array.length assg in
  if len < sz then
    (Array.array (2 * sz) 0, 1)
  else if Unsafe.Arith.<= 536870912 st then
    (Array.array len 0, 1)
  else
    (assg, Unsafe.Arith.+ st 2)
  end
End

Theorem reset_dm_arr_spec:
  NUM st stv ∧ stamps_ok assg st ∧
  NUM sz szv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "reset_dm_arr" (get_ml_prog_state()))
    [assgv; stv; szv]
    (ARRAY_OF NUM assgv assg)
    (POSTv v.
      SEP_EXISTS assgv' assg' st'.
      ARRAY_OF NUM assgv' assg' *
      &(PAIR_TYPE ($=) NUM (assgv',st') v ∧
        reset_dm_list assg st sz = (assg',st')))
Proof
  rw[]>>
  drule stamps_ok_bounds>>strip_tac>>
  xcf "reset_dm_arr" (get_ml_prog_state ())>>
  xlet_auto_spec (SOME (Q.SPEC`assg` (Q.ISPEC`NUM` ARRAY_OF_length_spec)))
  >- xsimpl>>
  xlet_autop>>
  xif>>gvs[]
  >- (
    xlet_autop>>
    xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_alloc_spec))
    >- xsimpl>>
    xcon>>
    simp[reset_dm_list_def,PAIR_TYPE_def]>>
    xsimpl>>
    simp[NUM_def,INT_def])>>
  xlet_auto_spec (SOME num_le_spec)
  >- xsimpl>>
  xif
  >- (
    xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_alloc_spec))
    >- xsimpl>>
    xcon>>
    simp[reset_dm_list_def,PAIR_TYPE_def]>>
    xsimpl>>
    simp[NUM_def,INT_def])>>
  xlet_auto_spec (SOME num_add_spec)
  >- xsimpl>>
  xcon>>
  simp[reset_dm_list_def,PAIR_TYPE_def]>>
  xsimpl
QED

Quote add_cakeml:
  fun check_rup_arr lno b nc sz fml assg st ls =
  case reset_dm_arr assg st sz of (assg,st) =>
    (check_rup_loop_arr lno b nc fml assg st ls; (assg,st))
End

Theorem check_rup_arr_spec:
  NUM lno lnov ∧
  BOOL b bv ∧
  fslot_TYPE nc ncv ∧ nc ≠ Empty ∧
  NUM sz szv ∧
  NUM st stv ∧ stamps_ok assg st ∧
  LIST_TYPE NUM ns nsv ∧
  check_rup_list b nc sz fmlls assg st ns = (res,assg1,st1,T)
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_rup_arr" (get_ml_prog_state()))
    [lnov; bv; ncv; szv; fmlv; assgv; stv; nsv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg)
    (POSTve
      (λv.
        ARRAY_OF fslot_TYPE fmlv fmlls *
        SEP_EXISTS assgv'.
        ARRAY_OF NUM assgv' assg1 *
        &(res ∧ PAIR_TYPE ($=) NUM (assgv',st1) v))
      (λe.
        ARRAY_OF fslot_TYPE fmlv fmlls *
        SEP_EXISTS assgv'.
        ARRAY_OF NUM assgv' assg1 *
        &(Fail_exn e ∧ ¬res)))
Proof
  rw[check_rup_list_def]>>
  rpt (pairarg_tac>>gvs[])>>
  xcf "check_rup_arr" (get_ml_prog_state ())>>
  xlet`POSTv v. SEP_EXISTS av.
    ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM av assg' *
    &PAIR_TYPE ($=) NUM (av,st') v`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`ARRAY_OF fslot_TYPE fmlv fmlls`,`sz`,`st`,`assg`]>>
    simp[]>>
    xsimpl>>
    rw[]>>gvs[]>>
    first_x_assum (irule_at Any)>>
    xsimpl)>>
  gvs[PAIR_TYPE_def]>>
  drule_all stamps_ok_reset_dm_list>>strip_tac>>
  xmatch>>
  xlet`POSTve
    (λv. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM av assg'' *
      &(res ∧ UNIT_TYPE () v))
    (λe. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM av assg'' *
      &(Fail_exn e ∧ ¬res))`
  >- (
    xapp>>xsimpl>>
    metis_tac[])
  >- (
    xsimpl>>
    rw[]>>
    qexists_tac`av`>>
    xsimpl)>>
  xcon>>xsimpl
QED

val res = cml_trans npbc_checkTheory.map_app_list_def;
val res = cml_trans npbc_checkTheory.mul_triv_def;
val res = cml_trans SmartAppend_def;
val res = cml_trans npbc_checkTheory.is_sum_def;
val res = cml_trans npbc_checkTheory.mk_lincomb_def;
val res = cml_trans_pre "to_triv_pre to_lin_pre" npbc_checkTheory.to_triv_def;

Theorem to_triv_pre[local]:
  (∀c:α constr. to_triv_pre c) ∧ (∀(c:α constr) m acc. to_lin_pre c m acc)
Proof
  ho_match_mp_tac npbc_checkTheory.to_triv_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "to_triv_pre_def"]
  \\ rpt strip_tac
  \\ gvs [FORALL_PROD]
QED

val _ = to_triv_pre |> update_precondition;

val res = cml_trans check_trivial_def;
val res = cml_trans match_sign_def;
val res = cml_trans imp_terms_def;
val res = cml_trans check_imp_lists_def;
val res = cml_trans check_imp_def;
val res = cml_trans imp_def;

val res = cml_trans_pre "eq_terms_pre" eq_terms_def;
val res = cml_trans_pre "eq_slot_pre" eq_slot_def;
val res = cml_trans_pre "check_lslack_slot_pre" check_lslack_slot_def;
val res = cml_trans_pre "check_imp_slot_pre" check_imp_slot_def;
val res = cml_trans_pre "imp_slot_pre" imp_slot_def;

Theorem eq_terms_pre[local]:
  ∀cs vs n i l.
  n ≤ length cs ∧ n ≤ length vs ⇒ eq_terms_pre cs vs n i l
Proof
  ho_match_mp_tac eq_terms_ind>>
  rw[]>>
  simp[Once (fetch "-" "eq_terms_pre_def")]
QED

Theorem eq_slot_pre:
  wf_slot s ⇒ eq_slot_pre c s
Proof
  Cases_on`s`>>
  rw[fetch "-" "eq_slot_pre_def",wf_slot_def]>>
  irule eq_terms_pre>>
  simp[]
QED

val res = cml_trans_pre "eq_stored_pre" eq_stored_def;

Theorem eq_stored_pre:
  wf_slot s ⇒ eq_stored_pre c s
Proof
  rw[fetch "-" "eq_stored_pre_def"]>>
  irule eq_slot_pre>>
  simp[]
QED

Theorem check_lslack_slot_pre[local]:
  ∀cs n i rhs.
  n ≤ length cs ⇒ check_lslack_slot_pre cs n i rhs
Proof
  ho_match_mp_tac check_lslack_slot_ind>>
  rw[]>>
  simp[Once (fetch "-" "check_lslack_slot_pre_def")]
QED

Theorem check_imp_slot_pre[local]:
  ∀drhs cs vs n i ls rhs.
  n ≤ length cs ∧ n ≤ length vs ⇒
  check_imp_slot_pre drhs cs vs n i ls rhs
Proof
  ho_match_mp_tac check_imp_slot_ind>>
  rw[]>>
  simp[Once (fetch "-" "check_imp_slot_pre_def")]>>
  rw[check_lslack_slot_pre]
QED

Theorem imp_slot_pre:
  wf_slot s ⇒ imp_slot_pre s c
Proof
  Cases_on`s`>>
  rw[fetch "-" "imp_slot_pre_def",wf_slot_def]>>
  irule check_imp_slot_pre>>
  simp[]
QED

Quote add_cakeml:
  fun check_lstep_arr lno step b fml mindel id assg st =
  case step of
    Check n c =>
      let val s = lookup_core_only_err_arr lno b fml n in
        if eq_slot c s then (fml, (None, (id, (assg, st))))
        else raise Fail (format_failure lno (err_check_string c (dec s)))
      end
  | Implyadd n c =>
      let val s = lookup_core_only_err_arr lno b fml n in
        if imp_slot s c then (fml, (Some(c,b), (id, (assg, st))))
        else raise Fail (format_failure lno (err_imp_string c (dec s)))
      end
  | Noop => (fml, (None, (id, (assg, st))))
  | Delete ls =>
      if delete_ids_arr mindel fml ls then
        (fml, (None, (id, (assg, st))))
      else
        raise Fail (format_failure lno ("deletion not permitted for core constraints and constraint index < " ^ Int.toString mindel))
  | Cutting constr =>
    let val c = check_cutting_arr lno b (Array.length assg) fml (to_triv constr) in
      (fml, (Some(c,b), (id, (assg, st))))
    end
  | Rup c ls =>
    (case neg_slot c b of (nc,mv) =>
      case check_rup_arr lno b nc (mv + 1) fml assg st ls of (assg,st) =>
        (fml, (Some(c,b), (id, (assg, st)))))
  | Con c pf n =>
    (case opt_update_neg_arr fml c b id assg st of
      (fml_not_c,(id',(assg,st))) =>
      (case check_lsteps_arr lno pf b fml_not_c id id' assg st of
        (fml', (id', (assg, st))) =>
          if check_contradiction_fml_arr b fml' n then
            let val u = rollback_arr fml' id id' in
              (fml', (Some (c,b), (id', (assg, st))))
            end
          else
            raise Fail (format_failure lno ("subproof did not derive contradiction from index: " ^ Int.toString n))))
  | _ => raise Fail (format_failure lno ("proof step not supported"))
  and check_lsteps_arr lno steps b fml mindel id assg st =
  case steps of
    [] => (fml, (id, (assg, st)))
  | s::ss =>
    (case check_lstep_arr lno s b fml mindel id assg st of
      (fml', (c, (id', (assg, st)))) =>
        (case opt_update_arr fml' c id' assg st of
          (fml'', (id'', (assg, st))) =>
        check_lsteps_arr lno ss b fml'' mindel id'' assg st))
End

val NPBC_CHECK_LSTEP_TYPE_def = fetch "-" "NPBC_CHECK_LSTEP_TYPE_def";

Theorem check_lstep_arr_spec_aux:
  (∀step b fmlls mindel id assg st stepv lno lnov idv fmlv mindelv bv
    assgv stv.
  NPBC_CHECK_LSTEP_TYPE step stepv ∧
  BOOL b bv ∧
  NUM lno lnov ∧
  NUM mindel mindelv ∧
  NUM id idv ∧
  fml_bound fmlls (LENGTH assg) ∧ stamps_ok assg st ∧
  NUM st stv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_lstep_arr" (get_ml_prog_state()))
    [lnov; stepv; bv; fmlv; mindelv; idv; assgv; stv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg)
    (POSTve
      (λv.
        SEP_EXISTS fmlv' fmlls' c' id' assgv' assg' st'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        &(check_lstep_list step b fmlls mindel id assg st =
            SOME (fmlls',c',id',assg',st') ∧
          PAIR_TYPE ($=) (PAIR_TYPE (OPTION_TYPE bconstraint_TYPE)
            (PAIR_TYPE NUM (PAIR_TYPE ($=) NUM)))
            (fmlv',c',id',assgv',st') v))
      (λe.
        SEP_EXISTS fmlv' fmlls' assgv' assg'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        & (Fail_exn e ∧
        check_lstep_list step b fmlls mindel id assg st = NONE)))) ∧
  (∀steps b fmlls mindel id assg st stepsv lno lnov idv fmlv mindelv bv
    assgv stv.
  LIST_TYPE NPBC_CHECK_LSTEP_TYPE steps stepsv ∧
  BOOL b bv ∧
  NUM lno lnov ∧
  NUM mindel mindelv ∧
  NUM id idv ∧
  fml_bound fmlls (LENGTH assg) ∧ stamps_ok assg st ∧
  NUM st stv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_lsteps_arr" (get_ml_prog_state()))
    [lnov; stepsv; bv; fmlv; mindelv; idv; assgv; stv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg)
    (POSTve
      (λv.
        SEP_EXISTS fmlv' fmlls' id' assgv' assg' st'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        &(check_lsteps_list steps b fmlls mindel id assg st =
            SOME (fmlls',id',assg',st') ∧
          PAIR_TYPE ($=) (PAIR_TYPE NUM (PAIR_TYPE ($=) NUM))
            (fmlv',id',assgv',st') v))
      (λe.
        SEP_EXISTS fmlv' fmlls' assgv' assg'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        & (Fail_exn e ∧
          check_lsteps_list steps b fmlls mindel id assg st = NONE))))
Proof
  ho_match_mp_tac check_lstep_list_ind>>
  rw[]>>fs[]
  >- (
    xcfs ["check_lstep_arr","check_lsteps_arr"] (get_ml_prog_state ())>>
    simp[Once check_lstep_list_def]>>
    Cases_on`step`
    >- ( (* Delete *)
      fs[NPBC_CHECK_LSTEP_TYPE_def]>>
      xmatch>>
      xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL_gc])>>
      gvs[delete_ids_list_eq]>>
      qpat_x_assum`case _ of NONE => _ | SOME _ => _` mp_tac>>
      reverse IF_CASES_TAC>>
      rw[]>>xif>>
      asm_exists_tac>>simp[]
      >- (
        rpt xlet_autop>>
        simp[check_lstep_list_def]>>
        xraise>>xsimpl>>
        simp[Fail_exn_def]>>
        metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
      rpt xlet_autop>>
      xcon>>xsimpl>>
      simp[PAIR_TYPE_def,OPTION_TYPE_def]>>
      xsimpl)
    >- ( (* Cutting *)
      fs[NPBC_CHECK_LSTEP_TYPE_def,check_lstep_list_def]>>
      xmatch>>
      xlet_autop>>
      xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
        &NUM (LENGTH assg) v`
      >- (
        xapp_spec (Q.ISPEC`NUM` ARRAY_OF_length_spec)>>
        qexistsl_tac[`ARRAY_OF fslot_TYPE fmlv fmlls`,`assg`]>>xsimpl)>>
      xlet_autop >- (
        xsimpl>>
        metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
      rpt xlet_autop>>
      every_case_tac>>fs[]>>
      xcon>>xsimpl>>
      simp[PAIR_TYPE_def,OPTION_TYPE_def]>>
      metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])
    >- ( (* Rup *)
      fs[NPBC_CHECK_LSTEP_TYPE_def,check_lstep_list_def,neg_slot_enc]>>
      xmatch>>
      xlet_autop>>
      gvs[neg_slot_enc,PAIR_TYPE_def]>>
      xmatch>>
      xlet_autop>>
      rpt (pairarg_tac>>gvs[])>>
      rewrite_tac[Once ARRAY_OF_fslot_TYPE_wf]>>
      xpull>>
      drule_at (Pos last) check_rup_list_pre>>
      impl_tac >- (
        simp[]>>
        metis_tac[slot_bound_enc_max_var,max_var_not])>>
      strip_tac>>gvs[]>>
      xlet`POSTve
        (λv. ARRAY_OF fslot_TYPE fmlv fmlls *
          SEP_EXISTS av. ARRAY_OF NUM av assg' *
          &(res ∧ PAIR_TYPE ($=) NUM (av,st') v))
        (λe. ARRAY_OF fslot_TYPE fmlv fmlls *
          SEP_EXISTS av. ARRAY_OF NUM av assg' *
          &(Fail_exn e ∧ ¬res))`
      >- (
        xapp>>xsimpl>>
        conj_tac >- metis_tac[]>>
        qexistsl_tac[`b`,`enc (not p') b 0`,`l`,`st`,`max_var (FST p') + 1`]>>
        simp[fslot_TYPE_def]>>gvs[])
      >- (
        xsimpl>>
        rw[]>>
        qexistsl_tac[`fmlv`,`fmlls`,`x`,`assg'`]>>
        xsimpl)>>
      gvs[PAIR_TYPE_def]>>
      xmatch>>
      rpt xlet_autop>>
      xcon>>xsimpl>>
      simp[OPTION_TYPE_def,PAIR_TYPE_def])
    >- ( (* Con *)
      fs[NPBC_CHECK_LSTEP_TYPE_def,check_lstep_list_def]>>
      xmatch>>
      rpt (pairarg_tac>>gvs[])>>
      xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
      qpat_x_assum`PAIR_TYPE _ _ _ _`
        (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
      gvs[]>>
      xmatch>>
      drule_all fml_bound_opt_update>>
      strip_tac>>
      xlet_auto
      >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])
      >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
      qpat_x_assum`PAIR_TYPE _ _ _ _`
        (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
      gvs[]>>
      xmatch>>
      rpt xlet_autop>>
      xif
      >- (
        rpt xlet_autop>>
        xcon>>xsimpl>>
        simp[PAIR_TYPE_def,OPTION_TYPE_def]>>
        xsimpl)>>
      rpt xlet_autop>>
      xraise>>xsimpl>>
      metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM,Fail_exn_def])
    >- ( (* ImplyAdd *)
      fs[NPBC_CHECK_LSTEP_TYPE_def,check_lstep_list_def]>>
      xmatch>>
      xlet_autop >- (
        xsimpl>>
        rw[]>>gvs[]>>
        metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
      Cases_on`lookup_core_only_list b fmlls n`>>gvs[]>>
      rename1`lookup_core_only_list b fmlls n = Stored cs vs d mc sm cb h`>>
      xlet`POSTv bv. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
        &BOOL (imp_slot (Stored cs vs d mc sm cb h) p') bv`
      >- (
        xapp>>xsimpl>>
        gvs[fslot_TYPE_def]>>
        qexistsl_tac[`p'`,`Stored cs vs d mc sm cb h`]>>
        simp[imp_slot_pre])>>
      xif
      >- (
        rpt xlet_autop>>
        xcon>>xsimpl>>
        simp[PAIR_TYPE_def,OPTION_TYPE_def]>>
        metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
      xlet`POSTv cv. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
        &constraint_TYPE (dec (Stored cs vs d mc sm cb h)) cv`
      >- (
        xapp>>xsimpl>>
        gvs[fslot_TYPE_def]>>
        qexists_tac`Stored cs vs d mc sm cb h`>>
        simp[dec_pre])>>
      rpt xlet_autop>>
      xraise>>xsimpl>>
      metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM,Fail_exn_def])
    >- ( (* Check *)
      fs[NPBC_CHECK_LSTEP_TYPE_def,check_lstep_list_def]>>
      xmatch>>
      xlet_autop >- (
        xsimpl>>
        rw[]>>gvs[]>>
        metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
      Cases_on`lookup_core_only_list b fmlls n`>>gvs[]>>
      rename1`lookup_core_only_list b fmlls n = Stored cs vs d mc sm cb h`>>
      xlet`POSTv bv. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
        &BOOL (eq_slot p' (Stored cs vs d mc sm cb h)) bv`
      >- (
        xapp>>xsimpl>>
        gvs[fslot_TYPE_def]>>
        qexistsl_tac[`p'`,`Stored cs vs d mc sm cb h`]>>
        simp[eq_slot_pre])>>
      xif
      >- (
        rpt xlet_autop>>
        xcon>>xsimpl>>
        simp[PAIR_TYPE_def,OPTION_TYPE_def]>>
        metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
      xlet`POSTv cv. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
        &constraint_TYPE (dec (Stored cs vs d mc sm cb h)) cv`
      >- (
        xapp>>xsimpl>>
        gvs[fslot_TYPE_def]>>
        qexists_tac`Stored cs vs d mc sm cb h`>>
        simp[dec_pre])>>
      rpt xlet_autop>>
      xraise>>xsimpl>>
      metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM,Fail_exn_def])
    >- ( (* NoOp *)
      fs[NPBC_CHECK_LSTEP_TYPE_def,check_lstep_list_def]>>
      xmatch>>
      rpt xlet_autop>>
      xcon>>xsimpl>>
      simp[PAIR_TYPE_def,OPTION_TYPE_def]>>
      xsimpl))
  >- (
    xcfs ["check_lstep_arr","check_lsteps_arr"] (get_ml_prog_state ())>>
    fs[LIST_TYPE_def]>>
    xmatch>>
    rpt xlet_autop>>
    simp[Once check_lstep_list_def]>>
    xcon>>xsimpl>>
    simp[PAIR_TYPE_def]>>
    xsimpl)
  >- (
    xcfs ["check_lstep_arr","check_lsteps_arr"] (get_ml_prog_state ())>>
    fs[LIST_TYPE_def]>>
    xmatch>>
    rpt xlet_autop>>
    xlet_auto
    >- (
      xsimpl>>rw[]>>
      metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])
    >- (
      xsimpl>>
      rw[]>>simp[Once check_lstep_list_def]>>
      metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
    qpat_x_assum`PAIR_TYPE _ _ _ _`
      (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
    gvs[]>>
    xmatch>>
    drule_all (CONJUNCT1 fml_bound_check_lstep_list)>>
    strip_tac>>
    xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
    qpat_x_assum`PAIR_TYPE _ _ _ _`
      (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
    gvs[]>>
    drule_all fml_bound_opt_update>>
    strip_tac>>
    xmatch>>
    xapp>>xsimpl>>
    qexists_tac`lno`>>
    simp[Once check_lstep_list_def]>>
    rw[]
    >- metis_tac[SEP_IMP_REFL_gc]>>
    simp[Once check_lstep_list_def]>>
    metis_tac[SEP_IMP_REFL_gc])
QED

Theorem check_lstep_arr_spec = CONJUNCT1 check_lstep_arr_spec_aux
Theorem check_lsteps_arr_spec = CONJUNCT2 check_lstep_arr_spec_aux

(* TMC *)
Quote add_cakeml:
  fun reindex_arr fml ls =
  case ls of
    [] => []
  | (i::is) =>
  case Array.lookup fml Empty i of
    Empty => reindex_arr fml is
  | _ =>
      i :: reindex_arr fml is
End

Theorem reindex_arr_spec:
  ∀inds indsv fmlls fmlv.
  (LIST_TYPE NUM) inds indsv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "reindex_arr" (get_ml_prog_state()))
    [fmlv; indsv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTv v.
      ARRAY_OF fslot_TYPE fmlv fmlls *
      &(LIST_TYPE NUM
        (reindex fmlls inds) v))
Proof
  Induct>>
  rw[]>>
  xcf"reindex_arr"(get_ml_prog_state ())>>
  fs[LIST_TYPE_def]
  >- (
    xmatch>>
    xcon>>xsimpl>>
    simp[reindex_def,LIST_TYPE_def])>>
  xmatch>>
  xlet_auto>- (xcon>>xsimpl)>>
  xlet_auto_spec (SOME fslot_lookup_spec)
  >- (qrefinel [`_`,`fmlls`]>>xsimpl)>>
  simp[reindex_def]>>
  Cases_on`any_el h fmlls Empty`>>gvs[fslot_TYPE_def,SLOT_TYPE_def]
  >- (
    xmatch>>
    xapp>>simp[])>>
  xmatch>>
  xlet_auto>>
  xcon>>xsimpl>>
  simp[LIST_TYPE_def]
QED

(*
Quote add_cakeml:
  fun reindex_partial_aux_arr b fml mini ls iacc vacc =
  case ls of
    [] => (List.rev iacc, (vacc, []))
  | (i::is) =>
  if i < mini then (List.rev iacc, (vacc, ls))
  else
  case Array.lookup fml None i of
    None => reindex_partial_aux_arr b fml mini is iacc vacc
  | Some (v,b') =>
      reindex_partial_aux_arr b fml mini is (i::iacc)
        (mk_vacc b b' v vacc)
End

Quote add_cakeml:
  fun reindex_partial_arr b fml mini is =
  case mini of None => ([], ([], is))
  | Some mini =>
    reindex_partial_aux_arr b fml mini is [] []
End

Theorem reindex_partial_aux_arr_spec:
  ∀inds indsv b bv fmlls fmlv iacc iaccv vacc vaccv.
  BOOL b bv ∧
  LIST_REL (OPTION_TYPE bconstraint_TYPE) fmlls fmllsv ∧
  NUM mini miniv ∧
  (LIST_TYPE NUM) inds indsv ∧
  (LIST_TYPE NUM) iacc iaccv ∧
  (LIST_TYPE constraint_TYPE) vacc vaccv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "reindex_partial_aux_arr" (get_ml_prog_state()))
    [bv; fmlv; miniv; indsv; iaccv; vaccv]
    (ARRAY fmlv fmllsv)
    (POSTv v.
      ARRAY fmlv fmllsv *
      &(PAIR_TYPE (LIST_TYPE NUM)
        (PAIR_TYPE (LIST_TYPE constraint_TYPE)
          (LIST_TYPE NUM))
        (reindex_partial_aux b fmlls mini inds iacc vacc) v))
Proof
  Induct>>
  xcf"reindex_partial_aux_arr"(get_ml_prog_state ())>>
  fs[LIST_TYPE_def]
  >- (
    xmatch>>
    rpt xlet_autop>>
    xcon>>xsimpl>>
    simp[reindex_partial_aux_def,LIST_TYPE_def,PAIR_TYPE_def])>>
  xmatch>>
  xlet_autop>>
  xif
  >- (
    rpt xlet_autop>>
    xcon>>
    simp[reindex_partial_aux_def,PAIR_TYPE_def,LIST_TYPE_def]>>
    xsimpl)>>
  rpt xlet_autop>>
  xlet_auto>>
  `OPTION_TYPE bconstraint_TYPE
    (any_el h fmlls NONE) v'` by (
   rw[any_el_ALT]>>
   fs[LIST_REL_EL_EQN,OPTION_TYPE_def])>>
  rw[]>>
  simp[reindex_partial_aux_def]>>
  TOP_CASE_TAC>>fs[OPTION_TYPE_def]
  >- (
    xmatch>>
    xapp>>simp[])>>
  TOP_CASE_TAC>>fs[PAIR_TYPE_def]>>
  xmatch>>
  rpt xlet_autop>>
  xapp>>
  fs[LIST_TYPE_def,mk_vacc_def]
QED

Theorem reindex_partial_arr_spec:
  ∀inds indsv fmlls fmlv.
  BOOL b bv ∧
  OPTION_TYPE NUM mini miniv ∧
  LIST_REL (OPTION_TYPE bconstraint_TYPE) fmlls fmllsv ∧
  (LIST_TYPE NUM) inds indsv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "reindex_partial_arr" (get_ml_prog_state()))
    [bv; fmlv; miniv; indsv]
    (ARRAY fmlv fmllsv)
    (POSTv v.
      ARRAY fmlv fmllsv *
      &(PAIR_TYPE (LIST_TYPE NUM)
        (PAIR_TYPE (LIST_TYPE constraint_TYPE) (LIST_TYPE NUM))
        (reindex_partial b fmlls mini inds) v))
Proof
  xcf"reindex_partial_arr"(get_ml_prog_state ())>>
  Cases_on`mini`>>
  gvs[OPTION_TYPE_def]>>
  xmatch
  >- (
    rpt xlet_autop>>
    xcon>>xsimpl>>
    simp[reindex_partial_def,PAIR_TYPE_def,LIST_TYPE_def])>>
  rpt xlet_autop>>
  xapp>>
  xsimpl>>
  simp[reindex_partial_def]>>
  metis_tac[LIST_TYPE_def]
QED
*)

val res = cml_trans is_Pos_def;
val res = cml_trans subst_aux_def;
val res = cml_trans partition_def;
val res = cml_trans clean_up_def;
val res = cml_trans subst_lhs_def;
val res = cml_trans (subst_def |> REWRITE_RULE [GSYM ml_translatorTheory.sub_check_def]);

val res = cml_trans (obj_constraint_def |> REWRITE_RULE [GSYM ml_translatorTheory.sub_check_def]);

val _ = register_type ``:'a lmap``;
val res = cml_trans_pre "bsearch_pre" spt_to_vecTheory.bsearch_def;

Theorem bsearch_pre[local]:
  ∀v n lo hi. hi ≤ length v ⇒ bsearch_pre v n lo hi
Proof
  recInduct spt_to_vecTheory.bsearch_ind \\ rw []
  \\ simp [Once (fetch "-" "bsearch_pre_def")]
  \\ strip_tac
  \\ ‘(hi + lo) DIV 2 < hi’ by simp [DIV_LT_X]
  \\ rw []
QED

val res = cml_trans_pre "map_lookup_pre" spt_to_vecTheory.map_lookup_def;

Theorem map_lookup_pre[local]:
  map_lookup_pre m n
Proof
  rw [fetch "-" "map_lookup_pre_def"] \\ simp [bsearch_pre]
QED

val _ = map_lookup_pre |> update_precondition;

val r = cml_trans spt_to_vecTheory.prepend_def;
val r = cml_trans_pre "to_flat_pre"
          (spt_to_vecTheory.to_flat_def
           |> REWRITE_RULE [GSYM ml_translatorTheory.sub_check_def])

Theorem to_flat_pre[local]:
  ∀n l acc. to_flat_pre n l acc
Proof
  ho_match_mp_tac (latest_ind ())
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "to_flat_pre_def"]
  \\ rpt strip_tac
  \\ gvs [FORALL_PROD,sub_check_def]
QED

val _ = to_flat_pre |> update_precondition;

val res = cml_trans spt_to_vecTheory.sorted_dedup_def;
val res = cml_trans spt_to_vecTheory.has_at_least_def;
val res = cml_trans spt_to_vecTheory.dense_ok_def;
val res = cml_trans (spt_to_vecTheory.mk_map_def |> REWRITE_RULE [GSYM ml_translatorTheory.sub_check_def]);

val res = cml_trans npbc_checkTheory.subst_fun_def;

val res = cml_trans_pre "subst_fun_slot_pre" subst_fun_slot_def;

Theorem subst_fun_slot_pre[local]:
  subst_fun_slot_pre s n
Proof
  rw [fetch "-" "subst_fun_slot_pre_def"] \\ simp [bsearch_pre]
QED

val _ = subst_fun_slot_pre |> update_precondition;

val res = cml_trans_pre "subst_aux_slot_pre" subst_aux_slot_def;
val res = cml_trans_pre "subst_same_slot_pre" subst_same_slot_def;
val res = cml_trans_pre "subst_slot_pre" subst_slot_def;
val res = cml_trans_pre "subst_opt_slot_pre" subst_opt_slot_def;

Theorem subst_aux_slot_pre[local]:
  ∀i f cs vs old new k.
  i ≤ length cs ∧ i ≤ length vs ⇒
  subst_aux_slot_pre f cs vs i old new k
Proof
  Induct>>
  rw[]>>
  simp[Once (fetch "-" "subst_aux_slot_pre_def")]
QED

Theorem subst_same_slot_pre[local]:
  ∀s cs vs i len.
  len ≤ length cs ∧ len ≤ length vs ⇒
  subst_same_slot_pre s cs vs i len
Proof
  ho_match_mp_tac subst_same_slot_ind>>
  rw[]>>
  simp[Once (fetch "-" "subst_same_slot_pre_def")]
QED

Theorem subst_slot_pre:
  wf_slot s ⇒ subst_slot_pre f s
Proof
  Cases_on`s`>>
  rw[fetch "-" "subst_slot_pre_def",wf_slot_def]>>
  irule subst_aux_slot_pre>>
  simp[]
QED

Theorem subst_opt_slot_pre:
  wf_slot s ⇒ subst_opt_slot_pre f s
Proof
  Cases_on`s`>>
  rw[fetch "-" "subst_opt_slot_pre_def",wf_slot_def]>>
  metis_tac[subst_same_slot_pre,subst_slot_pre,imp_slot_pre,
    wf_slot_def,LESS_EQ_REFL]
QED

(* TMC *)
Quote add_cakeml:
  fun extract_clauses_arr lno s b fml rsubs pfs =
  case pfs of [] => []
  | cpf::pfs =>
    case cpf of
      (None,pf) =>
        let val h = (None,pf) in
          h :: extract_clauses_arr lno s b fml rsubs pfs
        end
    | (Some (Inl n,i),pf) =>
      let
        val c = lookup_core_only_err_arr lno b fml n
        val h = (Some ([not_1(subst_slot s c)],i),pf)
      in
        h :: extract_clauses_arr lno s b fml rsubs pfs
      end
    | (Some (Inr u,i),pf) =>
      if u < Vector.length rsubs then
        let val h = (Some (Vector.sub rsubs u,i),pf) in
          h :: extract_clauses_arr lno s b fml rsubs pfs
        end
      else raise Fail (format_failure lno ("invalid #proofgoal id: " ^ Int.toString u))
End

Overload "subst_TYPE" = ``SPT_TO_VEC_LMAP_TYPE (SUM_TYPE BOOL (PBC_LIT_TYPE NUM))``

Overload "pfs_TYPE" = ``LIST_TYPE (PAIR_TYPE (OPTION_TYPE (PAIR_TYPE (SUM_TYPE NUM NUM) NUM)) (LIST_TYPE NPBC_CHECK_LSTEP_TYPE))``
Overload "scpfs_TYPE" = ``LIST_TYPE (PAIR_TYPE (OPTION_TYPE NUM) pfs_TYPE)``

Overload "check_subproof_TYPE" = ``
  LIST_TYPE (PAIR_TYPE (OPTION_TYPE (PAIR_TYPE (LIST_TYPE constraint_TYPE) NUM)) (LIST_TYPE NPBC_CHECK_LSTEP_TYPE))``

Overload "sc_hyp_TYPE" =
  ``SUM_TYPE constraint_TYPE (PAIR_TYPE NPBC_SLOT_SLOT_TYPE NUM)``

Overload "check_scope_TYPE" = ``
  LIST_TYPE (PAIR_TYPE (OPTION_TYPE (LIST_TYPE sc_hyp_TYPE)) check_subproof_TYPE)``

Theorem extract_clauses_arr_spec:
  ∀pfs pfsv s sv b bv fmlls fmlv
    rsubs rsubsv lno lnov.
  NUM lno lnov ∧
  subst_TYPE s sv ∧
  BOOL b bv ∧
  VECTOR_TYPE (LIST_TYPE constraint_TYPE) (Vector rsubs) rsubsv ∧
  pfs_TYPE pfs pfsv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "extract_clauses_arr" (get_ml_prog_state()))
    [lnov; sv; bv; fmlv; rsubsv; pfsv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTve
      (λv.
        ARRAY_OF fslot_TYPE fmlv fmlls *
        &(case extract_clauses_list s b fmlls rsubs pfs of
            NONE => F
          | SOME res =>
            check_subproof_TYPE res v))
      (λe.
        ARRAY_OF fslot_TYPE fmlv fmlls *
        & (Fail_exn e ∧
          extract_clauses_list s b fmlls rsubs pfs = NONE)))
Proof
  Induct>>
  rw[]>>
  xcf"extract_clauses_arr"(get_ml_prog_state ())>>
  fs[LIST_TYPE_def]
  >- (
    xmatch>>
    xcon>>xsimpl>>
    simp[extract_clauses_list_def,LIST_TYPE_def])>>
  xmatch>>
  simp[Once extract_clauses_list_def]>>
  Cases_on`h`>>fs[]>>
  Cases_on`q`>>fs[PAIR_TYPE_def,OPTION_TYPE_def]
  >- (
    xmatch>>
    xlet_autop>>
    xlet_autop>>
    xlet`POSTve
      (λv. ARRAY_OF fslot_TYPE fmlv fmlls *
        &(case extract_clauses_list s b fmlls rsubs pfs of
            NONE => F
          | SOME res => check_subproof_TYPE res v))
      (λe. ARRAY_OF fslot_TYPE fmlv fmlls *
        &(Fail_exn e ∧ extract_clauses_list s b fmlls rsubs pfs = NONE))`
    >- (
      xapp>>xsimpl>>
      qexists_tac`lno`>>simp[])
    >- (
      xsimpl>>
      simp[extract_clauses_list_def])>>
    Cases_on`extract_clauses_list s b fmlls rsubs pfs`>>fs[]>>
    xcon>>xsimpl>>
    simp[LIST_TYPE_def,PAIR_TYPE_def,OPTION_TYPE_def])>>
  Cases_on`x`>> Cases_on`q`>>
  fs[PAIR_TYPE_def,SUM_TYPE_def]>>xmatch
  >- (
    (* INL *)
    xlet_auto
    >- (
      xsimpl>>
      simp[extract_clauses_list_def])>>
    Cases_on`lookup_core_only_list b fmlls x`>>gvs[]>>
    rename1`lookup_core_only_list b fmlls x = Stored cs vs d mc sm cb h`>>
    xlet_autop>>
    xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls *
      &constraint_TYPE (subst_slot s (Stored cs vs d mc sm cb h)) v`
    >- (
      xapp>>xsimpl>>
      qexistsl_tac[`Stored cs vs d mc sm cb h`,`s`]>>
      gvs[fslot_TYPE_def,subst_slot_pre])>>
    ntac 5 xlet_autop>>
    xlet`POSTve
      (λv. ARRAY_OF fslot_TYPE fmlv fmlls *
        &(case extract_clauses_list s b fmlls rsubs pfs of
            NONE => F
          | SOME res => check_subproof_TYPE res v))
      (λe. ARRAY_OF fslot_TYPE fmlv fmlls *
        &(Fail_exn e ∧ extract_clauses_list s b fmlls rsubs pfs = NONE))`
    >- (
      xapp>>xsimpl>>
      qexists_tac`lno`>>simp[])
    >- (
      xsimpl>>
      simp[extract_clauses_list_def])>>
    Cases_on`extract_clauses_list s b fmlls rsubs pfs`>>fs[]>>
    xcon>>xsimpl>>
    simp[LIST_TYPE_def,PAIR_TYPE_def,OPTION_TYPE_def])>>
  (* INR *)
  rpt xlet_autop>>
  xif>>simp[mlvectorTheory.length_def]
  >- (
    ntac 4 xlet_autop>>
    xlet`POSTve
      (λv. ARRAY_OF fslot_TYPE fmlv fmlls *
        &(case extract_clauses_list s b fmlls rsubs pfs of
            NONE => F
          | SOME res => check_subproof_TYPE res v))
      (λe. ARRAY_OF fslot_TYPE fmlv fmlls *
        &(Fail_exn e ∧ extract_clauses_list s b fmlls rsubs pfs = NONE))`
    >- (
      xapp>>xsimpl>>
      qexists_tac`lno`>>simp[])
    >- (
      xsimpl>>
      simp[extract_clauses_list_def])>>
    fs[mlvectorTheory.length_def]>>
    Cases_on`extract_clauses_list s b fmlls rsubs pfs`>>fs[]>>
    xcon>>xsimpl>>
    fs[LIST_TYPE_def,PAIR_TYPE_def,OPTION_TYPE_def,mlvectorTheory.sub_def])>>
  rpt xlet_autop>>
  xraise>>
  xsimpl>>
  fs[extract_clauses_list_def,Fail_exn_def,mlvectorTheory.length_def]>>
  metis_tac[]
QED

val res = cml_trans_pre "el_pre" EL;
val res = cml_trans_pre "mk_scope_pre" npbc_checkTheory.mk_scope_def;

Theorem el_pre[local]:
  ∀xs n.
  n < LENGTH xs ⇒
  el_pre n xs
Proof
  Induct>>
  rw[Once (fetch "-" "el_pre_def")]
QED

val _ = el_pre |> update_precondition;

Theorem mk_scope_pre[local]:
  mk_scope_pre x y
Proof
  EVAL_TAC>>rw[]>>
  metis_tac[el_pre]
QED
val _ = mk_scope_pre |> update_precondition;

Quote add_cakeml:
  fun extract_scopes_arr lno scopes s b fml rsubs pfs =
  case pfs of [] => []
  | (sc,pfs)::rest =>
    case mk_scope scopes sc of
      None =>
        raise Fail (format_failure lno ("invalid scope id"))
    | Some scs =>
    let
    val cpfs = extract_clauses_arr lno s b fml rsubs pfs in
      (scs,cpfs)::extract_scopes_arr lno scopes s b fml rsubs rest
    end
End

Theorem extract_scopes_arr_spec:
  ∀pfs pfsv s sv b bv fmlls fmlv
    rsubs rsubsv lno lnov.
  NUM lno lnov ∧
  LIST_TYPE (LIST_TYPE sc_hyp_TYPE) scopes scopesv ∧
  subst_TYPE s sv ∧
  BOOL b bv ∧
  VECTOR_TYPE (LIST_TYPE constraint_TYPE) (Vector rsubs) rsubsv ∧
  scpfs_TYPE pfs pfsv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "extract_scopes_arr" (get_ml_prog_state()))
    [lnov; scopesv; sv; bv; fmlv; rsubsv; pfsv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTve
      (λv.
        ARRAY_OF fslot_TYPE fmlv fmlls *
        &(case extract_scopes_list scopes s b fmlls rsubs pfs of
            NONE => F
          | SOME res =>
            check_scope_TYPE res v))
      (λe.
        ARRAY_OF fslot_TYPE fmlv fmlls *
        & (Fail_exn e ∧
          extract_scopes_list scopes s b fmlls rsubs pfs = NONE)))
Proof
  Induct>>
  rw[]>>
  xcf"extract_scopes_arr"(get_ml_prog_state ())>>
  fs[LIST_TYPE_def]
  >- (
    xmatch>>
    xcon>>xsimpl>>
    simp[extract_scopes_list_def,LIST_TYPE_def])>>
  Cases_on`h`>>fs[PAIR_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  simp[extract_scopes_list_def]>>
  Cases_on`mk_scope scopes q`>>
  fs[PAIR_TYPE_def,OPTION_TYPE_def]
  >- (
    xmatch>>
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    metis_tac[])>>
  xmatch>>
  xlet_autop
  >- xsimpl>>
  gvs[AllCasePreds()]>>
  xlet` (POSTve
    (λv.
         ARRAY_OF fslot_TYPE fmlv fmlls *
         & ∃res.
           extract_scopes_list scopes s b fmlls rsubs pfs =
           SOME res ∧ check_scope_TYPE res v)
    (λe.
         ARRAY_OF fslot_TYPE fmlv fmlls *
         &(Fail_exn e ∧
          extract_scopes_list scopes s b fmlls rsubs pfs = NONE)))`
  >- (xapp>>xsimpl>>metis_tac[])
  >- xsimpl>>
  xlet_autop>>
  xcon>>
  xsimpl>>
  simp[LIST_TYPE_def,PAIR_TYPE_def]
QED

Quote add_cakeml:
  fun subst_indexes_arr s b fml is =
  case is of [] => []
  | (i::is) =>
    case subst_opt_slot s (lookup_core_only_arr b fml i) of
      None => subst_indexes_arr s b fml is
    | Some c => (i,c)::subst_indexes_arr s b fml is
End

Theorem subst_indexes_arr_spec:
  ∀is isv s sv b bv fmlls fmlv.
  subst_TYPE s sv ∧
  BOOL b bv ∧
  LIST_TYPE NUM is isv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "subst_indexes_arr" (get_ml_prog_state()))
    [sv; bv; fmlv; isv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTv v.
      ARRAY_OF fslot_TYPE fmlv fmlls *
      &(LIST_TYPE (PAIR_TYPE NUM constraint_TYPE) (subst_indexes s b fmlls is) v))
Proof
  Induct>>
  rw[]>>
  xcf"subst_indexes_arr"(get_ml_prog_state ())>>
  fs[LIST_TYPE_def]
  >- (
    xmatch>>
    xcon>>xsimpl>>
    simp[subst_indexes_def,LIST_TYPE_def])>>
  xmatch>>
  xlet_auto>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls *
    &OPTION_TYPE constraint_TYPE
      (subst_opt_slot s (lookup_core_only_list b fmlls h)) v`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`lookup_core_only_list b fmlls h`,`s`]>>
    gvs[fslot_TYPE_def,subst_opt_slot_pre])>>
  simp[subst_indexes_def]>>
  TOP_CASE_TAC>>fs[OPTION_TYPE_def]>>xmatch
  >- (
    xapp>>
    metis_tac[])>>
  rpt xlet_autop>>
  xcon>>
  xsimpl>>
  simp[LIST_TYPE_def,PAIR_TYPE_def]
QED

Quote add_cakeml:
  fun list_insert_fml_arr ls b id fml assg st =
    case ls of
      [] => (id,(fml,(assg,st)))
    | (c::cs) =>
      (case enc_mv c b of (s,mv) =>
      case store_slot_arr fml s mv id assg st of
        (fml',(id',(assg',st'))) =>
        list_insert_fml_arr cs b id' fml' assg' st')
End

Theorem list_insert_fml_arr_spec:
  ∀ls lsv b bv fmlv fmlls id idv assg assgv st stv.
  (LIST_TYPE constraint_TYPE) ls lsv ∧
  BOOL b bv ∧
  NUM id idv ∧
  NUM st stv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "list_insert_fml_arr" (get_ml_prog_state()))
    [lsv; bv; idv; fmlv; assgv; stv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg)
    (POSTv resv.
      SEP_EXISTS id' fmlv' fmlls' assgv' assg' st'.
      ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
      &(list_insert_fml_list ls b id fmlls assg st = (id',fmlls',assg',st') ∧
        PAIR_TYPE NUM (PAIR_TYPE ($=) (PAIR_TYPE ($=) NUM))
          (id',fmlv',assgv',st') resv))
Proof
  Induct>>
  rw[]>>simp[list_insert_fml_list_def]>>
  xcf "list_insert_fml_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def]
  >- (
    xmatch>>
    rpt xlet_autop>>
    xcon>>xsimpl>>
    simp[PAIR_TYPE_def]>>
    xsimpl)>>
  xmatch>>
  xlet_autop>>
  gvs[enc_mv_enc]>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  qmatch_asmsub_rename_tac`NPBC_SLOT_SLOT_TYPE (enc h b 0) fcv`>>
  `fslot_TYPE (enc h b 0) fcv` by simp[fslot_TYPE_def]>>
  xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  xapp>>
  gvs[opt_update_def,enc_mv_enc]>>
  qexistsl_tac[`emp`,`st'`,`id'`,`fmlls'`,`b`,`assg'`]>>
  xsimpl
QED

val res = cml_trans set_core_slot_def;
val res = cml_trans sc_slot_def;

Quote add_cakeml:
  fun list_insert_sc_arr ls b id fml assg st =
    case ls of
      [] => (id,(fml,(assg,st)))
    | (h::hs) =>
      (case sc_slot b h of (s,mv) =>
       case store_slot_arr fml s mv id assg st of
         (fml',(id',(assg',st'))) =>
         list_insert_sc_arr hs b id' fml' assg' st')
End

Theorem list_insert_sc_arr_spec:
  ∀ls lsv b bv fmlv fmlls id idv assg assgv st stv.
  LIST_TYPE sc_hyp_TYPE ls lsv ∧ EVERY sc_hyp_ok ls ∧
  BOOL b bv ∧
  NUM id idv ∧
  NUM st stv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "list_insert_sc_arr" (get_ml_prog_state()))
    [lsv; bv; idv; fmlv; assgv; stv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg)
    (POSTv resv.
      SEP_EXISTS id' fmlv' fmlls' assgv' assg' st'.
      ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
      &(list_insert_sc_list ls b id fmlls assg st = (id',fmlls',assg',st') ∧
        PAIR_TYPE NUM (PAIR_TYPE ($=) (PAIR_TYPE ($=) NUM))
          (id',fmlv',assgv',st') resv))
Proof
  Induct>>
  rw[]>>simp[list_insert_sc_list_def]>>
  xcf "list_insert_sc_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def]
  >- (
    xmatch>>
    rpt xlet_autop>>
    xcon>>xsimpl>>
    simp[PAIR_TYPE_def]>>
    xsimpl)>>
  xmatch>>
  qabbrev_tac`c = sc_hyp_dec h`>>
  `sc_slot b h = (enc c b 0, max_var (FST c))` by
    metis_tac[sc_slot_enc]>>
  xlet_autop>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  qmatch_asmsub_rename_tac`NPBC_SLOT_SLOT_TYPE (enc c b 0) fcv`>>
  `fslot_TYPE (enc c b 0) fcv` by simp[fslot_TYPE_def]>>
  xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  xapp>>
  qexistsl_tac[`emp`,`st'`,`id'`,`fmlls'`,`b`,`assg'`]>>
  xsimpl
QED

Quote add_cakeml:
  fun check_subproofs_arr lno pfs b fml mindel id assg st =
  case pfs of
    [] => (fml,(id,(assg,st)))
  | (cnopt,pf)::pfs =>
    (case cnopt of
      None =>
      (case check_lsteps_arr lno pf b fml mindel id assg st of
        (fml', (id', (assg', st'))) =>
        check_subproofs_arr lno pfs b fml' mindel id' assg' st')
    | Some (cs,n) =>
      case list_insert_fml_arr cs b id fml assg st of
        (cid, (cfml, (assg, st))) =>
        (case check_lsteps_arr lno pf b cfml id cid assg st of
          (fml', (id', (assg', st'))) =>
          if check_contradiction_fml_arr b fml' n then
          let val u = rollback_arr fml' id id' in
            check_subproofs_arr lno pfs b fml' mindel id' assg' st'
          end
          else
            raise Fail (format_failure lno ("subproof did not derive contradiction from index: " ^ Int.toString n))))
End

Theorem check_subproofs_arr_spec:
  ∀pfs fmlls mindel id assg st pfsv lno lnov idv fmlv mindelv b bv
    assgv stv.
  check_subproof_TYPE pfs pfsv ∧
  BOOL b bv ∧
  NUM lno lnov ∧
  NUM mindel mindelv ∧
  NUM id idv ∧
  fml_bound fmlls (LENGTH assg) ∧ stamps_ok assg st ∧
  NUM st stv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_subproofs_arr" (get_ml_prog_state()))
    [lnov; pfsv; bv; fmlv; mindelv; idv; assgv; stv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg)
    (POSTve
      (λv.
        SEP_EXISTS fmlv' fmlls' id' assgv' assg' st'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        &(check_subproofs_list pfs b fmlls mindel id assg st =
            SOME (fmlls',id',assg',st') ∧
          PAIR_TYPE ($=) (PAIR_TYPE NUM (PAIR_TYPE ($=) NUM))
            (fmlv',id',assgv',st') v))
      (λe.
        SEP_EXISTS fmlv' fmlls' assgv' assg'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        & (Fail_exn e ∧
          check_subproofs_list pfs b fmlls mindel id assg st = NONE)))
Proof
  Induct>>
  rw[]>>simp[check_subproofs_list_def]>>
  xcf "check_subproofs_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def]
  >- (
    xmatch>>
    rpt xlet_autop>>
    xcon>>xsimpl>>
    simp[PAIR_TYPE_def]>>
    xsimpl)>>
  Cases_on`h`>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  simp[check_subproofs_list_def]>>
  Cases_on`q`>>fs[OPTION_TYPE_def]
  >- (
    xmatch>>
    xlet_auto
    >- (
      xsimpl>>
      metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])
    >- (
      xsimpl>>
      rw[]>>
      metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
    qpat_x_assum`PAIR_TYPE _ _ _ _`
      (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
    gvs[]>>
    drule_all (CONJUNCT2 fml_bound_check_lstep_list)>>
    strip_tac>>
    xmatch>>
    xapp>>
    xsimpl>>
    qexistsl_tac[`emp`,`st'`,`mindel`,`id'`,`fmlls'`,`b`,`assg'`,`lno`]>>
    simp[]>>
    xsimpl>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  Cases_on`x`>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  drule_all fml_bound_list_insert_fml_list>>
  strip_tac>>
  xmatch>>
  xlet_auto
  >- (
    xsimpl>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])
  >- (
    xsimpl>>rw[]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  xlet_autop>>
  reverse xif>> xsimpl
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM,Fail_exn_def])>>
  drule_all (CONJUNCT2 fml_bound_check_lstep_list)>>
  strip_tac>>
  rpt xlet_autop>>
  xapp>>
  xsimpl>>
  simp[bound_rollback]>>
  metis_tac[]
QED

Quote add_cakeml:
  fun check_scopes_arr lno pfs b fml mindel id assg st =
  case pfs of
    [] => (fml,(id,(assg,st)))
  | (scopt,pf)::pfs =>
    (case scopt of
      None =>
      (case check_subproofs_arr lno pf b fml mindel id assg st of
        (fml', (id', (assg', st'))) =>
        check_scopes_arr lno pfs b fml' mindel id' assg' st')
    | Some sc =>
      case list_insert_sc_arr sc b id fml assg st of
        (cid, (cfml, (assg, st))) =>
        (case check_subproofs_arr lno pf b cfml id cid assg st of
          (fml', (id', (assg', st'))) =>
          let val u = rollback_arr fml' id id' in
            check_scopes_arr lno pfs b fml' mindel id' assg' st'
          end))
End

Theorem check_scopes_arr_spec:
  ∀pfs fmlls mindel id assg st pfsv lno lnov idv fmlv mindelv b bv
    assgv stv.
  check_scope_TYPE pfs pfsv ∧ scopes_ok pfs ∧
  BOOL b bv ∧
  NUM lno lnov ∧
  NUM mindel mindelv ∧
  NUM id idv ∧
  fml_bound fmlls (LENGTH assg) ∧ stamps_ok assg st ∧
  NUM st stv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_scopes_arr" (get_ml_prog_state()))
    [lnov; pfsv; bv; fmlv; mindelv; idv; assgv; stv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg)
    (POSTve
      (λv.
        SEP_EXISTS fmlv' fmlls' id' assgv' assg' st'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        &(check_scopes_list pfs b fmlls mindel id assg st =
            SOME (fmlls',id',assg',st') ∧
          PAIR_TYPE ($=) (PAIR_TYPE NUM (PAIR_TYPE ($=) NUM))
            (fmlv',id',assgv',st') v))
      (λe.
        SEP_EXISTS fmlv' fmlls' assgv' assg'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        & (Fail_exn e ∧
          check_scopes_list pfs b fmlls mindel id assg st = NONE)))
Proof
  Induct>>
  rw[]>>simp[check_scopes_list_def]>>
  xcf "check_scopes_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def]
  >- (
    xmatch>>
    rpt xlet_autop>>
    xcon>>xsimpl>>
    simp[PAIR_TYPE_def]>>
    xsimpl)>>
  Cases_on`h`>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  `scopes_ok pfs ∧ ∀sc. q = SOME sc ⇒ EVERY sc_hyp_ok sc` by
    fs[scopes_ok_def]>>
  xmatch>>
  simp[check_scopes_list_def]>>
  Cases_on`q`>>fs[OPTION_TYPE_def]
  >- (
    xmatch>>
    xlet_auto
    >- (
      xsimpl>>
      metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])
    >- (
      xsimpl>>
      rw[]>>
      metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
    qpat_x_assum`PAIR_TYPE _ _ _ _`
      (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
    gvs[]>>
    drule_all fml_bound_check_subproofs_list>>
    strip_tac>>
    xmatch>>
    xapp>>
    xsimpl>>
    qexistsl_tac[`emp`,`st'`,`mindel`,`id'`,`fmlls'`,`b`,`assg'`,`lno`]>>
    simp[]>>
    xsimpl>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  xmatch>>
  xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  drule_all fml_bound_list_insert_sc_list>>
  strip_tac>>
  xmatch>>
  xlet_auto
  >- (
    xsimpl>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])
  >- (
    xsimpl>>rw[]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  drule_all fml_bound_check_subproofs_list>>
  strip_tac>>
  xlet_autop>>
  xapp>>
  xsimpl>>
  gvs[bound_rollback]>>
  metis_tac[]
QED

val res = cml_trans npbc_checkTheory.extract_pids_def;

val res = cml_trans npbc_checkTheory.list_list_insert_def;
val res = cml_trans npbcTheory.mk_lit_def;
val res = cml_trans npbcTheory.mk_bit_lit_def;
val res = cml_trans spt_to_vecTheory.vec_lookup_def;
val res = cml_trans npbc_checkTheory.dom_subst_def;

val res = cml_trans obj_single_aux_def;
val res = cml_trans obj_single_def;
val res = cml_trans full_obj_single_def;

val res = cml_trans fast_obj_constraint_def;

val res = cml_trans ord_ww0_def;
val res = cml_trans formal_terms_def;
val res = cml_trans mk_ord_rec_def;
val res = cml_trans ord_index_aux_def;
val res = cml_trans ord_index_def;
val res = cml_trans compact_terms_def;
val res = cml_trans mk_ord_pre_def;
val res = cml_trans ord_touched_aux_def;
val res = cml_trans ord_touched_def;
val res = cml_trans delta_terms_def;
val res = cml_trans touched_rec_def;
val res = cml_trans touched_not_def;
val res = cml_trans fast_rn_def;
val res = cml_trans fast_rn_not_def;
val res = cml_trans fast_rn_sc_def;
val res = cml_trans dom_subst_fast_def;
val res = cml_trans neg_dom_subst_fast_def;
val res = cml_trans dom_subst_list_def;
val res = cml_trans_pre "fast_red_subgoals_pre" fast_red_subgoals_def;

Overload "fterms_TYPE" = ``LIST_TYPE (PAIR_TYPE INT (PAIR_TYPE NUM BOOL))``

Overload "ord_rec_TYPE" = ``PAIR_TYPE constraint_TYPE
  (PAIR_TYPE constraint_TYPE (PAIR_TYPE fterms_TYPE (PAIR_TYPE fterms_TYPE
    (PAIR_TYPE NPBC_SLOT_SLOT_TYPE NUM))))``

Overload "po_TYPE" = ``OPTION_TYPE (PAIR_TYPE (LIST_TYPE ord_rec_TYPE)
  (PAIR_TYPE (LIST_TYPE ord_rec_TYPE) (PAIR_TYPE NUM
    (PAIR_TYPE (SPT_TO_VEC_LMAP_TYPE (LIST_TYPE NUM))
      (SPT_TO_VEC_LMAP_TYPE (LIST_TYPE NUM))))))``

Theorem fast_red_subgoals_pre:
  wf_slot fc ⇒ fast_red_subgoals_pre ord po s sr fc obj vomap hs
Proof
  rw[fetch "-" "fast_red_subgoals_pre_def",subst_slot_pre]
QED

val res = cml_trans npbc_checkTheory.list_pair_eq_def;
val res = cml_trans npbc_checkTheory.equal_constraint_def;
val res = cml_trans npbc_checkTheory.mem_constraint_def;

Definition lookup_hash_imp_def:
  lookup_hash_imp r c skipped (id,cs) =
  case sptree$lookup id r of
    NONE => check_hash_imp c cs ∨ MEM id skipped
  | SOME _ => T
End

Theorem check_hash_goals_eq:
  check_hash_goals c skipped r rsubs =
  EVERY (lookup_hash_imp r c skipped)
    (enumerate 0 rsubs)
Proof
  rw[npbc_checkTheory.check_hash_goals_def]>>
  irule EVERY_CONG >>rw[]>>
  rw[FUN_EQ_THM]>>
  pairarg_tac>>fs[lookup_hash_imp_def]>>
  every_case_tac>>gvs[]
QED

val res = cml_trans npbc_checkTheory.check_hash_imp_def;
val res = cml_trans miscTheory.enumerate_def;
val res = cml_trans (lookup_hash_imp_def |> REWRITE_RULE [MEMBER_INTRO]);
val res = cml_trans check_hash_goals_eq;

val res = cml_trans_pre "lookup_hash_imp_slot_pre"
            (lookup_hash_imp_slot_def |> REWRITE_RULE [MEMBER_INTRO]);
val res = cml_trans_pre "check_hash_goals_slot_pre" check_hash_goals_slot_def;

Theorem check_hash_goals_slot_pre:
  wf_slot nfc ⇒ check_hash_goals_slot_pre nfc skipped r rsubs
Proof
  rw[fetch "-" "check_hash_goals_slot_pre_def",
    fetch "-" "lookup_hash_imp_slot_pre_def",imp_slot_pre]
QED

val hash_simps = [h_base_def, h_base_sq_def, h_mod_def];

val res = cml_trans_pre "hash_term_pre" (hash_term_def |> REWRITE_RULE hash_simps);

Theorem hash_term_pre[local]:
  hash_term_pre i n
Proof
  rw[Once (fetch "-" "hash_term_pre_def")]>>
  intLib.ARITH_TAC
QED

val _ = hash_term_pre |> update_precondition;

val res = cml_trans_pre "hash_list_pre" (hash_list_def |> REWRITE_RULE hash_simps);

Theorem hash_list_pre[local]:
  ∀xs acc. hash_list_pre acc xs
Proof
  Induct>>
  once_rewrite_tac [fetch "-" "hash_list_pre_def"]>>
  rw[]>>
  simp[]
QED

val _ = hash_list_pre |> update_precondition;

val res = cml_trans (hash_constraint_def |> REWRITE_RULE hash_simps);
val res = cml_trans_pre "hash_terms_slot_pre" (hash_terms_slot_def |> REWRITE_RULE hash_simps);

val res = cml_trans_pre "hash_slot_pre" (hash_slot_def |> REWRITE_RULE hash_simps);

Theorem hash_terms_slot_pre[local]:
  ∀k cs vs n i acc.
  n - i = k ∧ n ≤ length cs ∧ n ≤ length vs ⇒
  hash_terms_slot_pre cs vs n i acc
Proof
  Induct>>
  rw[]>>
  simp[Once (fetch "-" "hash_terms_slot_pre_def")]
QED

Theorem hash_slot_pre:
  wf_slot s ⇒ hash_slot_pre s
Proof
  Cases_on`s`>>
  rw[fetch "-" "hash_slot_pre_def",wf_slot_def]>>
  irule hash_terms_slot_pre>>
  simp[]
QED

(* The table (hw,a,d,tbl), with the places array as a pointer *)
Overload ht_TYPE =
  ``PAIR_TYPE NUM (PAIR_TYPE NUM (PAIR_TYPE NUM (($=):v->v->bool)))``

val res = cml_trans ht_next_def;

Quote add_cakeml:
  fun ht_put_arr i tbl j fuel =
  if fuel = 0 then ()
  else if Unsafe.sub tbl j = 0 then Unsafe.update tbl j i
  else ht_put_arr i tbl (ht_next (Array.length tbl) j) (fuel - 1)
End

Theorem ht_put_arr_spec:
  ∀fuel fuelv j jv tbl.
  NUM i iv ∧ NUM j jv ∧ NUM fuel fuelv ∧
  j < LENGTH tbl
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "ht_put_arr" (get_ml_prog_state()))
    [iv; tblv; jv; fuelv]
    (ARRAY_OF NUM tblv tbl)
    (POSTv v. ARRAY_OF NUM tblv (ht_put i tbl j fuel) * &UNIT_TYPE () v)
Proof
  Induct>>
  rw[]>>
  xcf "ht_put_arr" (get_ml_prog_state ())>>
  simp[Once ht_put_def]
  >- (
    xlet_autop>>
    xif>>
    qexists_tac`T`>>simp[]>>
    xcon>>xsimpl)>>
  xlet_autop>>
  xif>>
  qexists_tac`F`>>simp[]>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_unsafe_sub_spec))
  >- xsimpl>>
  xlet_autop>>
  xif
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_unsafe_update_spec)>>
    qexistsl_tac[`emp`,`tbl`,`i`,`j`]>>
    xsimpl)>>
  xlet_autop>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_length_spec))
  >- xsimpl>>
  xlet_autop>>
  xapp>>
  gvs[ht_next_def]
QED

Quote add_cakeml:
  fun ht_mem_arr b fml c tbl j fuel =
  if fuel = 0 then False
  else
    let val i = Unsafe.sub tbl j in
      if i = 0 then False
      else
        eq_stored c (lookup_core_only_arr b fml i) orelse
        ht_mem_arr b fml c tbl (ht_next (Array.length tbl) j) (fuel - 1)
    end
End

Theorem ht_mem_arr_spec:
  ∀fuel fuelv j jv.
  BOOL b bv ∧
  constraint_TYPE c cv ∧
  NUM j jv ∧ NUM fuel fuelv ∧
  j < LENGTH tbl
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "ht_mem_arr" (get_ml_prog_state()))
    [bv; fmlv; cv; tblv; jv; fuelv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM tblv tbl)
    (POSTv v.
      ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM tblv tbl *
      &BOOL (ht_mem b fmlls c tbl j fuel) v)
Proof
  Induct>>
  rw[]>>
  xcf "ht_mem_arr" (get_ml_prog_state ())>>
  simp[Once ht_mem_def]
  >- (
    xlet_autop>>
    xif>>
    qexists_tac`T`>>simp[]>>
    xcon>>xsimpl)>>
  xlet_autop>>
  xif>>
  qexists_tac`F`>>simp[]>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_unsafe_sub_spec))
  >- xsimpl>>
  xlet_autop>>
  xif
  >- (
    xcon>>xsimpl)>>
  xlet_autop>>
  qpat_x_assum`fslot_TYPE (lookup_core_only_list _ _ _) _`
    (strip_assume_tac o REWRITE_RULE[fslot_TYPE_def])>>
  qabbrev_tac`s = lookup_core_only_list b fmlls (EL j tbl)`>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM tblv tbl *
    &BOOL (eq_stored c s) v`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`s`,`c`]>>
    simp[eq_stored_pre])>>
  xlog>>
  xsimpl>>
  rw[]
  >- gvs[]>>
  xlet_autop>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_length_spec))
  >- xsimpl>>
  xlet_autop>>
  xapp>>
  xsimpl>>
  qexists_tac`ht_next (LENGTH tbl) j`>>
  rw[ht_next_def]
QED

Quote add_cakeml:
  fun ht_count_arr fml hw inds n =
  case inds of [] => n
  | i::is =>
    if i < hw then n
    else
      (case Array.lookup fml Empty i of
        Empty => ht_count_arr fml hw is n
      | _ => ht_count_arr fml hw is (n+1))
End

Theorem ht_count_arr_spec:
  ∀inds indsv n nv.
  NUM hw hwv ∧
  LIST_TYPE NUM inds indsv ∧
  NUM n nv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "ht_count_arr" (get_ml_prog_state()))
    [fmlv; hwv; indsv; nv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTv v.
      ARRAY_OF fslot_TYPE fmlv fmlls *
      &NUM (ht_count fmlls hw inds n) v)
Proof
  Induct>>
  rw[]>>
  xcf "ht_count_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def,ht_count_def]>>
  xmatch
  >- (
    xvar>>xsimpl)>>
  xlet_autop>>
  xif
  >- (
    xvar>>xsimpl)>>
  xlet_auto >- (xcon>>xsimpl)>>
  xlet_auto_spec (SOME fslot_lookup_spec) >- xsimpl>>
  Cases_on`any_el h fmlls Empty`>>
  gvs[fslot_TYPE_def,SLOT_TYPE_def]
  >- (
    xmatch>>
    xapp>>simp[])>>
  xmatch>>
  xlet_autop>>
  xapp>>simp[]
QED

(* As ht_insert; returns k plus the number of ids put *)
Quote add_cakeml:
  fun ht_insert_arr fml hw inds tbl k =
  case inds of [] => k
  | i::is =>
    if i < hw then k
    else
      (case Array.lookup fml Empty i of
        Empty => ht_insert_arr fml hw is tbl k
      | s =>
        let val n = Array.length tbl in
          (ht_put_arr i tbl (hash_slot s mod n) n;
           ht_insert_arr fml hw is tbl (k + 1))
        end)
End

Theorem ht_insert_arr_spec:
  ∀inds indsv tbl k kv.
  NUM hw hwv ∧
  LIST_TYPE NUM inds indsv ∧
  tbl ≠ [] ∧
  NUM k kv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "ht_insert_arr" (get_ml_prog_state()))
    [fmlv; hwv; indsv; tblv; kv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM tblv tbl)
    (POSTv v.
      ARRAY_OF fslot_TYPE fmlv fmlls *
      ARRAY_OF NUM tblv (ht_insert fmlls hw inds tbl) *
      &NUM (ht_count fmlls hw inds k) v)
Proof
  Induct>>
  rw[]>>
  xcf "ht_insert_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def,ht_insert_def,ht_count_def]>>
  xmatch
  >- (
    xvar>>xsimpl)>>
  xlet_autop>>
  xif
  >- (
    xvar>>xsimpl)>>
  xlet_auto >- (xcon>>xsimpl)>>
  xlet_auto_spec (SOME fslot_lookup_spec) >- xsimpl>>
  Cases_on`any_el h fmlls Empty`>>
  gvs[fslot_TYPE_def,SLOT_TYPE_def]
  >- (
    xmatch>>
    xapp>>simp[])>>
  rename1`any_el h fmlls Empty = Stored cs vs d mc sm cb hn`>>
  `LENGTH tbl ≠ 0` by (
    Cases_on`tbl`>>gvs[])>>
  qabbrev_tac`j = hash_slot (Stored cs vs d mc sm cb hn) MOD LENGTH tbl`>>
  `j < LENGTH tbl` by simp[Abbr`j`]>>
  xmatch>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_length_spec))
  >- xsimpl>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM tblv tbl *
    &NUM (hash_slot (Stored cs vs d mc sm cb hn)) v`
  >- (
    xapp>>xsimpl>>
    qexists_tac`Stored cs vs d mc sm cb hn`>>
    gvs[SLOT_TYPE_def,hash_slot_pre])>>
  xlet_auto >- (xsimpl>>Cases_on`tbl`>>gvs[])>>
  xlet`POSTv u. ARRAY_OF fslot_TYPE fmlv fmlls *
    ARRAY_OF NUM tblv (ht_put h tbl j (LENGTH tbl))`
  >- (
    xapp>>
    qexistsl_tac[`ARRAY_OF fslot_TYPE fmlv fmlls`,`tbl`,`j`,`h`,`LENGTH tbl`]>>
    xsimpl>>
    gvs[Abbr`j`])>>
  xlet_autop>>
  xapp>>
  rw[]>>
  metis_tac[LENGTH_ht_put,LENGTH_NIL]
QED

val res = cml_trans ht_regrow_def;
val _ = use_sub_check true;
val res = cml_trans ht_size_def;
val _ = use_sub_check false;

Quote add_cakeml:
  fun ht_fill_arr fml inds base ht =
  case ht of (hw,(a,(d,tbl))) =>
  let
    val new = ht_count_arr fml hw inds 0
  in
    if ht_regrow (Array.length tbl) a new then
      let
        val tbl = Array.array (ht_size a d new) 0
        val a' = ht_insert_arr fml 0 inds tbl 0
      in
        (base,(a',(0,tbl)))
      end
    else
      (ht_insert_arr fml hw inds tbl 0; (base,(a + new,(d,tbl))))
  end
End

Theorem ht_fill_arr_spec:
  LIST_TYPE NUM inds indsv ∧
  NUM base basev ∧
  ht_TYPE (hw,a,d,bksv) htv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "ht_fill_arr" (get_ml_prog_state()))
    [fmlv; indsv; basev; htv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM bksv bksls)
    (POSTv v.
      ARRAY_OF fslot_TYPE fmlv fmlls *
      SEP_EXISTS hw' a' d' bksv' bksls'.
      ARRAY_OF NUM bksv' bksls' *
      &(ht_fill fmlls inds base (hw,a,d,bksls) = (hw',a',d',bksls') ∧
        bksls' ≠ [] ∧
        ht_TYPE (hw',a',d',bksv') v))
Proof
  rw[]>>
  gvs[PAIR_TYPE_def,ht_fill_def]>>
  xcf "ht_fill_arr" (get_ml_prog_state ())>>
  xmatch>>
  xlet_auto >- (qrefinel [`_`,`fmlls`]>>xsimpl)>>
  qabbrev_tac`new = ht_count fmlls hw inds 0`>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_length_spec))
  >- (qrefinel [`_`,`bksls`]>>xsimpl)>>
  xlet_autop>>
  xif
  >- (
    xlet_autop>>
    xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_alloc_spec))
    >- xsimpl>>
    qmatch_goalsub_abbrev_tac`ARRAY_OF NUM av (REPLICATE sz _)`>>
    `REPLICATE sz (0:num) ≠ []` by
      simp[Abbr`sz`,REPLICATE_NIL,ht_size_def]>>
    xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM bksv bksls *
      ARRAY_OF NUM av (ht_insert fmlls 0 inds (REPLICATE sz 0)) *
      &NUM (ht_count fmlls 0 inds 0) v`
    >- (
      xapp>>
      qexistsl_tac[`ARRAY_OF NUM bksv bksls`,`REPLICATE sz 0`,`0`,`inds`,`0`,
        `fmlls`]>>
      xsimpl>>
      simp[NUM_def,INT_def])>>
    `ht_insert fmlls 0 inds (REPLICATE sz 0) ≠ []` by
      metis_tac[LENGTH_ht_insert,LENGTH_NIL]>>
    rpt xlet_autop>>
    xcon>>xsimpl>>
    simp[PAIR_TYPE_def]>>
    gvs[Abbr`new`,Abbr`sz`]>>
    xsimpl)>>
  `bksls ≠ []` by (strip_tac>>gvs[ht_regrow_def])>>
  xlet`POSTv u. ARRAY_OF fslot_TYPE fmlv fmlls *
    ARRAY_OF NUM bksv (ht_insert fmlls hw inds bksls)`
  >- (
    xapp>>
    xsimpl>>
    qexistsl_tac[`emp`,`bksls`,`inds`,`hw`,`fmlls`]>>
    xsimpl)>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  simp[PAIR_TYPE_def]>>
  gvs[Abbr`new`]>>
  metis_tac[LENGTH_ht_insert,LENGTH_NIL]
QED

Quote add_cakeml:
  fun ht_del_count_arr fml hw ls n =
  case ls of [] => n
  | i::is =>
    if i < hw then
      (case Array.lookup fml Empty i of
        Empty => ht_del_count_arr fml hw is n
      | _ => ht_del_count_arr fml hw is (n+1))
    else ht_del_count_arr fml hw is n
End

Theorem ht_del_count_arr_spec:
  ∀ls lsv n nv.
  NUM hw hwv ∧
  LIST_TYPE NUM ls lsv ∧
  NUM n nv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "ht_del_count_arr" (get_ml_prog_state()))
    [fmlv; hwv; lsv; nv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTv v.
      ARRAY_OF fslot_TYPE fmlv fmlls *
      &NUM (ht_del_count fmlls hw ls n) v)
Proof
  Induct>>
  rw[]>>
  xcf "ht_del_count_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def,ht_del_count_def]>>
  xmatch
  >- (
    xvar>>xsimpl)>>
  xlet_autop>>
  reverse xif
  >- (
    xapp>>simp[])>>
  xlet_auto >- (xcon>>xsimpl)>>
  xlet_auto_spec (SOME fslot_lookup_spec) >- xsimpl>>
  Cases_on`any_el h fmlls Empty`>>
  gvs[fslot_TYPE_def,SLOT_TYPE_def]
  >- (
    xmatch>>
    xapp>>simp[])>>
  xmatch>>
  xlet_autop>>
  xapp>>simp[]
QED

(* Before the ids ls are deleted from fml *)
Quote add_cakeml:
  fun ht_del_arr fml ls ht =
  case ht of (hw,(a,(d,bks))) =>
  if hw = 0 then ht
  else
    let val d = ht_del_count_arr fml hw ls d in
      if a < 2 * d then (0,(0,(0,Array.arrayEmpty ())))
      else (hw,(a,(d,bks)))
    end
End

Theorem ht_del_arr_spec:
  LIST_TYPE NUM ls lsv ∧
  ht_TYPE (hw,a,d,bksv) htv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "ht_del_arr" (get_ml_prog_state()))
    [fmlv; lsv; htv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM bksv bksls)
    (POSTv v.
      ARRAY_OF fslot_TYPE fmlv fmlls *
      SEP_EXISTS hw' a' d' bksv' bksls'.
      ARRAY_OF NUM bksv' bksls' *
      &(ht_del fmlls ls (hw,a,d,bksls) = (hw',a',d',bksls') ∧
        ht_TYPE (hw',a',d',bksv') v))
Proof
  rw[]>>
  gvs[PAIR_TYPE_def,ht_del_def]>>
  xcf "ht_del_arr" (get_ml_prog_state ())>>
  xmatch>>
  xlet_autop>>
  xif
  >- (
    xvar>>xsimpl>>
    simp[PAIR_TYPE_def]>>
    gvs[]>>
    xsimpl)>>
  xlet_auto >- (qrefinel [`_`,`fmlls`]>>xsimpl)>>
  rpt xlet_autop>>
  xif
  >- (
    xlet_autop>>
    xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_arrayEmpty_spec))
    >- xsimpl>>
    rpt xlet_autop>>
    xcon>>xsimpl>>
    simp[PAIR_TYPE_def,ht_empty_def]>>
    xsimpl)>>
  rpt xlet_autop>>
  xcon>>xsimpl
QED

val res = cml_trans_pre "split_goals_pure_pre" split_goals_pure_def;

Theorem split_goals_pure_pre:
  ∀goals lp lf.
  wf_slot extra ⇒ split_goals_pure_pre proved extra goals lp lf
Proof
  Induct>>
  rw[Once (fetch "-" "split_goals_pure_pre_def"),imp_slot_pre]
QED

(* The first goal of ls that neither matches a slot (core only, if b) of
  fml in the table tbl nor is a proved goal of lp, printed *)
Quote add_cakeml:
  fun ht_goals_arr b fml lp tbl ls =
  case ls of [] => None
  | c::cs =>
    let val n = Array.length tbl in
      if ht_mem_arr b fml c tbl (hash_constraint c mod n) n orelse
        mem_constraint c lp
      then ht_goals_arr b fml lp tbl cs
      else Some (npbc_constr_string c)
    end
End

Theorem ht_goals_arr_spec:
  ∀ls lsv.
  BOOL b bv ∧
  LIST_TYPE constraint_TYPE lp lpv ∧
  tbl ≠ [] ∧
  LIST_TYPE constraint_TYPE ls lsv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "ht_goals_arr" (get_ml_prog_state()))
    [bv; fmlv; lpv; tblv; lsv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM tblv tbl)
    (POSTv v.
      ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM tblv tbl *
      & ∃err.
        OPTION_TYPE STRING_TYPE
          (if ht_goals b fmlls lp tbl ls then NONE else SOME err) v)
Proof
  Induct>>
  rw[]>>
  xcf "ht_goals_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def,ht_goals_def]>>
  xmatch
  >- (
    xcon>>xsimpl>>
    simp[OPTION_TYPE_def])>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_length_spec))
  >- xsimpl>>
  rpt xlet_autop>>
  `hash_constraint h MOD LENGTH tbl < LENGTH tbl` by (
    Cases_on`tbl`>>gvs[])>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM tblv tbl *
    &BOOL (ht_mem b fmlls h tbl (hash_constraint h MOD LENGTH tbl)
      (LENGTH tbl)) v`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`emp`,`tbl`,`hash_constraint h MOD LENGTH tbl`,`LENGTH tbl`,
      `fmlls`,`h`,`b`]>>
    gvs[]>>
    xsimpl)>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM tblv tbl *
    &BOOL (ht_mem b fmlls h tbl (hash_constraint h MOD LENGTH tbl)
      (LENGTH tbl) ∨ mem_constraint h lp) v`
  >- (
    xlog>>
    xsimpl>>
    rw[]
    >- gvs[]>>
    xapp>>xsimpl>>
    metis_tac[])>>
  xif
  >- (
    xapp>>xsimpl>>
    gvs[ht_probe_def]>>
    metis_tac[])>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  gvs[ht_probe_def,OPTION_TYPE_def]>>
  metis_tac[]
QED

val res = cml_trans_pre "split_goals_pids_pre" split_goals_pids_def;

Theorem split_goals_pids_pre:
  wf_slot extra ⇒ split_goals_pids_pre pids extra goals
Proof
  rw[fetch "-" "split_goals_pids_pre_def"]>>
  irule split_goals_pure_pre>>
  simp[]
QED

Quote add_cakeml:
  fun split_goals_hash_arr b fml inds base ht extra pids goals =
  case split_goals_pids pids extra goals of (lp,lf) =>
  case lf of [] => (None, ht)
  | _ =>
    let val ht = ht_fill_arr fml inds base ht in
      case ht of (hw,(a,(d,tbl))) =>
        (ht_goals_arr b fml lp tbl lf, ht)
    end
End

Theorem split_goals_hash_arr_spec:
  BOOL b bv ∧
  LIST_TYPE NUM inds indsv ∧
  NUM base basev ∧
  ht_TYPE (hw,a,d,bksv) htv ∧
  fslot_TYPE extra extrav ∧
  LIST_TYPE (PAIR_TYPE NUM UNIT_TYPE) pids pidsv ∧
  LIST_TYPE (PAIR_TYPE NUM constraint_TYPE) goals goalsv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "split_goals_hash_arr" (get_ml_prog_state()))
    [bv; fmlv; indsv; basev; htv; extrav; pidsv; goalsv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM bksv bksls)
    (POSTv v.
      ARRAY_OF fslot_TYPE fmlv fmlls *
      SEP_EXISTS ok hw' a' d' bksv' bksls'.
      ARRAY_OF NUM bksv' bksls' *
      &(split_goals_hash b fmlls inds base (hw,a,d,bksls) extra pids goals =
          (ok,(hw',a',d',bksls')) ∧
        ∃err. PAIR_TYPE (OPTION_TYPE STRING_TYPE) ht_TYPE
          ((if ok then NONE else SOME err),(hw',a',d',bksv')) v))
Proof
  rw[]>>
  xcf "split_goals_hash_arr" (get_ml_prog_state ())>>
  qpat_x_assum`fslot_TYPE extra _`
    (strip_assume_tac o REWRITE_RULE[fslot_TYPE_def])>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM bksv bksls *
    &PAIR_TYPE (LIST_TYPE constraint_TYPE)
      (LIST_TYPE constraint_TYPE)
      (split_goals_pids pids extra goals) v`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`pids`,`goals`,`extra`]>>
    simp[split_goals_pids_pre])>>
  Cases_on`split_goals_pids pids extra goals`>>
  rename1`_ = (lp,lf)`>>
  qpat_x_assum`PAIR_TYPE _ _ (lp,lf) _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  simp[split_goals_hash_def]>>
  Cases_on`lf`>>
  gvs[LIST_TYPE_def]>>
  xmatch
  >- (
    rpt xlet_autop>>
    xcon>>xsimpl>>
    qexists_tac`T`>>
    simp[OPTION_TYPE_def]>>
    xsimpl>>
    qexists_tac`bksv`>>
    simp[Once PAIR_TYPE_def,OPTION_TYPE_def]>>
    xsimpl)>>
  xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  qpat_assum`ht_TYPE _ v`(strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM bksv' bksls' *
    & ∃err. OPTION_TYPE STRING_TYPE
      (if ht_goals b fmlls lp bksls' (h::t) then NONE else SOME err) v`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`emp`,`bksls'`,`h::t`,`lp`,`fmlls`,`b`]>>
    simp[LIST_TYPE_def]>>
    xsimpl)>>
  xcon>>xsimpl>>
  simp[Once PAIR_TYPE_def]>>
  qexistsl_tac[`ht_goals b fmlls lp bksls' (h::t)`,`hw'`,`a'`,`d'`,`bksv'`,
    `bksls'`]>>
  simp[]>>
  conj_tac >- metis_tac[]>>
  xsimpl
QED

val res = cml_trans npbc_checkTheory.extract_scope_val_def;
val res = cml_trans extract_pids_list_def;
val res = cml_trans extract_scoped_pids_list_def;

Quote add_cakeml:
  fun red_cond_check_arr b fml inds base ht extra pfs rsubs goals skipped =
  case extract_scoped_pids_list pfs [] Ln of (l,r) =>
  if check_hash_goals_slot extra skipped r rsubs then
    split_goals_hash_arr b fml inds base ht extra l goals
  else (Some "not all # subgoals present", ht)
End

Theorem red_cond_check_spec:
  BOOL b bv ∧
  LIST_TYPE NUM inds indsv ∧
  NUM base basev ∧
  ht_TYPE (hw,a,d,bksv) htv ∧
  fslot_TYPE extra extrav ∧
  scpfs_TYPE pfs pfsv ∧
  LIST_TYPE (LIST_TYPE constraint_TYPE) rsubs rsubsv ∧
  LIST_TYPE (PAIR_TYPE NUM constraint_TYPE) goals goalsv ∧
  LIST_TYPE NUM skipped skippedv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "red_cond_check_arr" (get_ml_prog_state()))
    [bv; fmlv; indsv; basev; htv; extrav; pfsv; rsubsv; goalsv; skippedv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM bksv bksls)
    (POSTv v.
      ARRAY_OF fslot_TYPE fmlv fmlls *
      SEP_EXISTS ok hw' a' d' bksv' bksls'.
      ARRAY_OF NUM bksv' bksls' *
      &(red_cond_check b fmlls inds base (hw,a,d,bksls) extra pfs rsubs goals
          skipped = (ok,(hw',a',d',bksls')) ∧
        ∃err. PAIR_TYPE (OPTION_TYPE STRING_TYPE) ht_TYPE
          ((if ok then NONE else SOME err),(hw',a',d',bksv')) v))
Proof
  rw[red_cond_check_def]>>
  xcf "red_cond_check_arr" (get_ml_prog_state ())>>
  qpat_x_assum`fslot_TYPE extra _`
    (strip_assume_tac o REWRITE_RULE[fslot_TYPE_def])>>
  rpt xlet_autop>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM bksv bksls *
    &PAIR_TYPE (LIST_TYPE (PAIR_TYPE NUM UNIT_TYPE)) (SPTREE_SPT_TYPE UNIT_TYPE)
      (extract_scoped_pids_list pfs [] LN) v`
  >- (
    xapp_spec (fetch "-" "extract_scoped_pids_list_v_thm" |>
      INST_TYPE [alpha|->``:num``,beta|->``:lstep list``])>>
    xsimpl>>
    qexistsl_tac[`LN`,`[]`,`pfs`]>>
    first_assum (irule_at Any)>>
    simp[LIST_TYPE_def]>>
    EVAL_TAC)>>
  Cases_on`extract_scoped_pids_list pfs [] LN`>>
  rename1`_ = (l,r)`>>
  qpat_x_assum`PAIR_TYPE _ _ (l,r) _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  xlet_auto >- (xsimpl>>simp[check_hash_goals_slot_pre])>>
  xif
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`emp`,`l`,`inds`,`hw`,`goals`,`fmlls`,`extra`,`d`,`bksv`,
      `bksls`,`base`,`b`,`a`]>>
    simp[fslot_TYPE_def]>>
    xsimpl>>
    metis_tac[SEP_IMP_REFL_gc])>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  qexistsl_tac[`F`,`hw`,`a`,`d`,`bksv`,`bksls`]>>
  simp[Once PAIR_TYPE_def,OPTION_TYPE_def]>>
  xsimpl
QED

(* Definition print_subgoal_def:
  (print_subgoal (INL n) = (toString (n:num))) ∧
  (print_subgoal (INR n) = («#» ^ toString (n:num)))
End

Definition print_subproofs_def:
  (print_subproofs ls =
    concatWith « » (MAP print_subgoal ls))
End *)

Definition print_expected_subproofs_def:
  (print_expected_subproofs rsubs (si: (num # 'a) list) =
    «#[1-» ^
    toString (LENGTH rsubs) ^ «] and » ^
    concatWith « » (MAP (toString o FST) si))
End

Definition print_subproofs_err_def:
  print_subproofs_err rsubs si =
  «Expected (including autoproved): » ^
  print_expected_subproofs rsubs si
  (* ^
  « Got: » ^
  print_subproofs pfs *)
End

(* val res = cml_trans print_subgoal_def;
val res = cml_trans print_subproofs_def; *)
val res = cml_trans print_expected_subproofs_def;
val res = cml_trans print_subproofs_err_def;

Definition format_failure_2_def:
  format_failure_2 (lno:num) s s2 =
  «c Checking failed for top-level proof step starting at line: » ^ toString lno ^ « Reason: » ^ s
  ^ « Info: » ^ s2 ^ «\n»
End

val r = cml_trans format_failure_2_def;

val r = cml_trans red_fast_def;

val res = cml_trans_pre "neg_terms_pre" neg_terms_def;
val res = cml_trans_pre "not_slot_pre" not_slot_def;

Theorem neg_terms_pre[local]:
  ∀i cs acc. i ≤ length cs ⇒ neg_terms_pre cs i acc
Proof
  Induct>>
  rw[]>>
  simp[Once (fetch "-" "neg_terms_pre_def")]
QED

Theorem not_slot_pre[local]:
  not_slot_pre s b
Proof
  simp[fetch "-" "not_slot_pre_def",neg_terms_pre]
QED

val _ = not_slot_pre |> update_precondition;

val res = cml_trans_pre "max_var_vs_pre" max_var_vs_def;
val res = cml_trans_pre "slot_max_var_pre" slot_max_var_def;

Theorem max_var_vs_pre[local]:
  ∀i vs m. i ≤ length vs ⇒ max_var_vs_pre vs i m
Proof
  Induct>>
  rw[]>>
  simp[Once (fetch "-" "max_var_vs_pre_def")]
QED

Theorem slot_max_var_pre[local]:
  slot_max_var_pre s
Proof
  simp[fetch "-" "slot_max_var_pre_def",max_var_vs_pre]
QED

val _ = slot_max_var_pre |> update_precondition;

Quote add_cakeml:
  fun check_red_arr_fast lno b fml inds id fc mv pf cid vimap assg st ht =
  case store_slot_arr fml (not_slot fc b) mv id assg st of
    (fml_not_c,(id1,(assg,st))) =>
     case check_lsteps_arr lno pf b fml_not_c id id1 assg st of
       (fml', (id', (assg', st'))) =>
      if check_contradiction_fml_arr b fml' cid then
        let val u = rollback_arr fml' id id' in
          (fml', (inds, (vimap, (id', (assg', (st', ht))))))
        end
      else raise Fail (format_failure lno ("did not derive contradiction from index: " ^ Int.toString cid))
End

val _ = register_type ``:vent``;

val VENT_TYPE_def = fetch "-" "NPBC_LIST_VENT_TYPE_def";

Overload "vimapn_TYPE" = ``NPBC_LIST_VENT_TYPE``

Theorem ARRAY_OF_vimapn_HPROP_INJ[hprop_inj]:
  HPROP_INJ (ARRAY_OF vimapn_TYPE av xs) (ARRAY_OF vimapn_TYPE av xs')
    (xs' = xs)
Proof
  irule ARRAY_OF_EqualityType_HPROP_INJ>>
  simp (eq_lemmas())
QED

Theorem vimapn_TYPE_Vnone_Conv =
  conv_fact [VENT_TYPE_def] ``vimapn_TYPE Vnone v``;

val vnone_v = rand (concl vimapn_TYPE_Vnone_Conv);

(* Array.lookup on the index entries, with default Vnone *)
Theorem vimapn_lookup_spec:
  ∀xs av n nv dv.
  NUM n nv ∧ dv = ^vnone_v ⇒
  app (p:'ffi ffi_proj) Array_lookup_v [av; dv; nv]
    (ARRAY_OF vimapn_TYPE av xs)
    (POSTv v. &vimapn_TYPE (any_el n xs Vnone) v * ARRAY_OF vimapn_TYPE av xs)
Proof
  rw[]>>
  irule ARRAY_OF_lookup_spec>>
  simp[vimapn_TYPE_Vnone_Conv]
QED

(* The index ((m, cap, need), vw, entries), with the entries array as a
  pointer *)
Overload VIMAP_TYPE = ``PAIR_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM))
  (PAIR_TYPE NUM (($=):v->v->bool))``

Theorem check_red_arr_fast_spec:
  NUM lno lnov ∧
  BOOL b bv ∧
  (LIST_TYPE NUM) inds indsv ∧
  NUM id idv ∧
  fslot_TYPE fc fcv ∧
  NUM mv mvv ∧
  LIST_TYPE NPBC_CHECK_LSTEP_TYPE pfs pfsv ∧
  NUM cid cidv ∧
  VIMAP_TYPE (mp,vw,vimapa) vimapv ∧
  fml_bound fmlls (LENGTH assg) ∧ stamps_ok assg st ∧
  slot_bound fc (mv + 1) ∧
  NUM st stv ∧
  ht_TYPE (hw,a,d,bksv) htv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_red_arr_fast" (get_ml_prog_state()))
    [lnov; bv; fmlv; indsv; idv;
      fcv; mvv; pfsv; cidv; vimapv; assgv; stv; htv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
      ARRAY_OF vimapn_TYPE vimapa ents)
    (POSTve
      (λv.
        SEP_EXISTS fmlv' fmlls' inds' mp' vw' vimapa' ents' id' assgv' assg'
            st'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        ARRAY_OF vimapn_TYPE vimapa' ents' *
        &(check_red_list_fast b fmlls inds id fc mv pfs cid (mp,vw,ents)
            assg st (hw,a,d,bksls:num list) =
            SOME (fmlls',inds',(mp',vw',ents'),id',assg',st',(hw,a,d,bksls)) ∧
          PAIR_TYPE ($=) (PAIR_TYPE (LIST_TYPE NUM) (PAIR_TYPE VIMAP_TYPE
            (PAIR_TYPE NUM (PAIR_TYPE ($=) (PAIR_TYPE NUM ht_TYPE)))))
            (fmlv',inds',(mp',vw',vimapa'),id',assgv',st',(hw,a,d,bksv)) v))
      (λe.
        SEP_EXISTS fmlv' fmlls' assgv' assg' vimapa' ents'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        ARRAY_OF vimapn_TYPE vimapa' ents' *
        & (Fail_exn e ∧
          check_red_list_fast b fmlls inds id fc mv pfs cid (mp,vw,ents)
            assg st (hw,a,d,bksls) = NONE)))
Proof
  rw[check_red_list_fast_def]>>
  xcf "check_red_arr_fast" (get_ml_prog_state ())>>
  qpat_x_assum`fslot_TYPE fc _`
    (strip_assume_tac o REWRITE_RULE[fslot_TYPE_def])>>
  xlet_autop>>
  qmatch_asmsub_rename_tac`NPBC_SLOT_SLOT_TYPE (not_slot fc b) ncv`>>
  `fslot_TYPE (not_slot fc b) ncv` by
    simp[fslot_TYPE_def,wf_slot_not_slot]>>
  xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  gvs[PAIR_TYPE_def]>>
  drule_at (Pos last) fml_bound_store_slot>>
  impl_tac >- simp[]>>
  strip_tac>>
  xmatch>>
  xlet_auto
  >- (xsimpl>>rw[]>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])
  >- (xsimpl>>rw[]>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  xif
  >- (
    rpt xlet_autop>>
    xcon>>xsimpl>>
    simp[PAIR_TYPE_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  rpt xlet_autop>>
  xraise>>xsimpl>>
  metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM,Fail_exn_def]
QED

val res = cml_trans ind_lim_def;
val res = cml_trans drop_derived_def;
val res = cml_trans vent_insert_def;
val res = cml_trans vent_fresh_def;
val res = cml_trans derived_len_def;

Quote add_cakeml:
  fun fill_slot_arr m cap ents i cs vs k =
  if k = 0 then ents
  else
    let
      val k1 = Unsafe.Arith.subWitness k 1 vs
      val x = Unsafe.vsub vs k1
      val e = Array.lookup ents Vnone x
    in
      case e of
        Vnone =>
        let val c = Unsafe.vsub cs k1 in
          fill_slot_arr m cap
            (Array.updateResize ents Vnone x (vent_insert m cap (0 <= c) i e))
            i cs vs k1
        end
      | _ =>
        if (case e of Vinput pinds ninds => m < i | _ => False)
        then fill_slot_arr m cap ents i cs vs k1
        else
          let val c = Unsafe.vsub cs k1 in
            (Unsafe.update ents x (vent_insert m cap (0 <= c) i e);
             fill_slot_arr m cap ents i cs vs k1)
          end
    end
End

Theorem update_resize_vent_insert_Vinput[local]:
  m < i ∧ any_el x ents Vnone = Vinput pinds ninds ⇒
  update_resize ents Vnone (vent_insert m cap pos i (any_el x ents Vnone)) x =
  ents
Proof
  rw[vent_insert_def]>>
  gvs[any_el_ALT,AllCaseEqs()]>>
  pop_assum (SUBST1_TAC o SYM)>>
  simp[update_resize_def,LUPDATE_SAME]
QED

Theorem fill_slot_arr_spec:
  ∀k kv ents entsv.
  NUM m mv ∧ NUM cap capv ∧ NUM i iv ∧ NUM k kv ∧
  VECTOR_TYPE INT cs csv ∧ VECTOR_TYPE NUM vs vsv ∧
  k ≤ length cs ∧ k ≤ length vs
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "fill_slot_arr" (get_ml_prog_state()))
    [mv; capv; entsv; iv; csv; vsv; kv]
    (ARRAY_OF vimapn_TYPE entsv ents)
    (POSTv entsv'.
      ARRAY_OF vimapn_TYPE entsv' (fill_slot m cap ents i cs vs k))
Proof
  Induct>>
  rw[]>>
  xcf "fill_slot_arr" (get_ml_prog_state ())>>
  simp[Once fill_slot_def]>>
  xlet_autop>>
  xif>>asm_exists_tac>>simp[]
  >- (xvar>>xsimpl)>>
  xlet_auto_spec (SOME num_sub_vec_spec)
  >- xsimpl>>
  rpt xlet_autop>>
  xlet_auto_spec (SOME vimapn_lookup_spec)
  >- (qrefinel [`_`,`ents`]>>xsimpl)>>
  Cases_on`any_el (sub vs k) ents Vnone`>>
  gvs[VENT_TYPE_def]>>
  xmatch
  >~ [`any_el _ _ _ = Vnone`] >- (
    xlet_autop>>
    xlet_autop>>
    xlet`POSTv v. ARRAY_OF vimapn_TYPE entsv ents *
      &vimapn_TYPE (vent_insert m cap (0 ≤ sub cs k) i Vnone) v`
    >- (
      xapp>>xsimpl>>
      qexistsl_tac[`Vnone`,`i`,`0 ≤ sub cs k`,`cap`,`m`]>>
      simp[VENT_TYPE_def])>>
    xlet_autop>>
    xlet_auto_spec (SOME (Q.SPECL[`ents`,`entsv`,`Vnone`]
      (Q.ISPEC`vimapn_TYPE` ARRAY_OF_updateResize_spec)))
    >- simp[VENT_TYPE_def]>>
    xapp>>xsimpl)>>
  xlet`POSTv v. ARRAY_OF vimapn_TYPE entsv ents *
    &BOOL (case any_el (sub vs k) ents Vnone of
             Vinput _ _ => m < (i:num)
           | _ => F) v`
  >>~- ([`cf_match _ _`,`any_el _ _ _ = Vinput _ _`],
    xmatch>>
    xapp>>xsimpl>>
    gvs[NUM_def]>>
    qexistsl_tac[`&i`,`&m`]>>
    simp[])
  >>~- ([`cf_match _ _`],
    xmatch>>
    xcon>>xsimpl)>>
  xif>>
  gvs[NOT_LESS]
  >~ [`m < i`] >- (
    drule_all update_resize_vent_insert_Vinput>>
    simp[]>> strip_tac>>
    xapp>>xsimpl)>>
  (
    `sub vs k < LENGTH ents` by (CCONTR_TAC>>gvs[any_el_ALT])>>
    simp[update_resize_def]>>
    rpt xlet_autop>>
    xlet`POSTv v. ARRAY_OF vimapn_TYPE entsv ents *
      &vimapn_TYPE
        (vent_insert m cap (0 ≤ sub cs k) i (any_el (sub vs k) ents Vnone)) v`
    >- (
      xapp>>xsimpl>>
      qexistsl_tac[`any_el (sub vs k) ents Vnone`,`i`,`0 ≤ sub cs k`,
        `cap`,`m`]>>
      simp[VENT_TYPE_def])>>
    gvs[]>>
    xlet_auto_spec (SOME (Q.ISPEC`vimapn_TYPE` ARRAY_OF_unsafe_update_spec))
    >- xsimpl>>
    xapp>>xsimpl)
QED

Quote add_cakeml:
  fun fill_vimap_aux_arr m cap fml ents i id =
  if id <= i then ents
  else
    case Array.lookup fml Empty i of
      Empty => fill_vimap_aux_arr m cap fml ents (i+1) id
    | Stored cs vs d mc sm b h =>
      fill_vimap_aux_arr m cap fml
        (fill_slot_arr m cap ents i cs vs (Vector.length vs)) (i+1) id
End

Theorem fill_vimap_aux_arr_spec:
  ∀m cap fmlls ents i id mv capv iv idv entsv.
  NUM m mv ∧ NUM cap capv ∧ NUM i iv ∧ NUM id idv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "fill_vimap_aux_arr" (get_ml_prog_state()))
    [mv; capv; fmlv; entsv; iv; idv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF vimapn_TYPE entsv ents)
    (POSTv entsv'.
      ARRAY_OF fslot_TYPE fmlv fmlls *
      ARRAY_OF vimapn_TYPE entsv' (fill_vimap_aux m cap fmlls ents i id))
Proof
  ho_match_mp_tac fill_vimap_aux_ind>>
  rw[]>>
  xcf "fill_vimap_aux_arr" (get_ml_prog_state ())>>
  simp[Once fill_vimap_aux_def]>>
  xlet_autop>>
  xif
  >- (xvar>>xsimpl)>>
  xlet_auto >- (xcon>>xsimpl)>>
  xlet_auto_spec (SOME fslot_lookup_spec) >- xsimpl>>
  Cases_on`any_el i fmlls Empty`>>
  gvs[fslot_TYPE_def,SLOT_TYPE_def,wf_slot_def]
  >- (
    xmatch>>
    xlet_autop>>
    xapp>>xsimpl)>>
  xmatch>>
  rpt xlet_autop>>
  xapp>>xsimpl
QED

Quote add_cakeml:
  fun fill_vimap_arr fml id vimap =
  case vimap of (mp,(vw,ents)) =>
  if id <= vw then vimap
  else
    case mp of (m,(cap,need)) =>
    (mp, (id, fill_vimap_aux_arr m cap fml ents vw id))
End

Theorem fill_vimap_arr_spec:
  NUM id idv ∧
  VIMAP_TYPE (mp,vw,vimapa) vimapv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "fill_vimap_arr" (get_ml_prog_state()))
    [fmlv; idv; vimapv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF vimapn_TYPE vimapa ents)
    (POSTv v.
      SEP_EXISTS mp' vw' vimapa' ents'.
      ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF vimapn_TYPE vimapa' ents' *
      &(fill_vimap fmlls id (mp,vw,ents) = (mp',vw',ents') ∧
        VIMAP_TYPE (mp',vw',vimapa') v))
Proof
  PairCases_on`mp`>>
  rw[PAIR_TYPE_def]>>
  xcf "fill_vimap_arr" (get_ml_prog_state ())>>
  simp[fill_vimap_def]>>
  xmatch>>
  xlet_autop>>
  xif
  >- (
    xvar>>xsimpl>>
    simp[PAIR_TYPE_def]>>
    xsimpl)>>
  xmatch>>
  xlet_auto >- (qrefinel [`_`,`fmlls`,`ents`]>>xsimpl)>>
  xlet_autop>>
  xcon>>xsimpl>>
  simp[PAIR_TYPE_def]
QED

Quote add_cakeml:
  fun reopen_ents_arr k0 ents k =
  if k = 0 then ents
  else
    let
      val k1 = Unsafe.Arith.subWitness k 1 ents
    in
      case Unsafe.sub ents k1 of
        Vinput pinds ninds =>
        (Unsafe.update ents k1 (Vcount k0 pinds ninds);
         reopen_ents_arr k0 ents k1)
      | _ => reopen_ents_arr k0 ents k1
    end
End

Theorem reopen_ents_arr_spec:
  ∀k kv ents entsv.
  NUM k0 k0v ∧ NUM k kv ∧ k ≤ LENGTH ents
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "reopen_ents_arr" (get_ml_prog_state()))
    [k0v; entsv; kv]
    (ARRAY_OF vimapn_TYPE entsv ents)
    (POSTv entsv'.
      ARRAY_OF vimapn_TYPE entsv' (reopen_ents k0 ents k))
Proof
  Induct>>
  rw[]>>
  xcf "reopen_ents_arr" (get_ml_prog_state ())>>
  simp[Once reopen_ents_def]>>
  xlet_autop>>
  xif>>asm_exists_tac>>simp[]
  >- (xvar>>xsimpl)>>
  xlet_auto_spec (SOME (Q.ISPEC`vimapn_TYPE` num_sub_arr_spec))
  >- xsimpl>>
  xlet`POSTv v. ARRAY_OF vimapn_TYPE entsv ents * &vimapn_TYPE (EL k ents) v`
  >- (
    xapp_spec (Q.ISPEC`vimapn_TYPE` ARRAY_OF_unsafe_sub_spec)>>
    qexistsl_tac[`emp`,`ents`,`k`]>>
    xsimpl)>>
  `any_el k ents Vnone = EL k ents` by simp[any_el_ALT]>>
  Cases_on`EL k ents`>>
  gvs[VENT_TYPE_def]>>
  xmatch
  >~ [`Vinput pinds ninds`]
  >- (
    xlet_autop>>
    xlet`POSTv uv. ARRAY_OF vimapn_TYPE entsv
      (LUPDATE (Vcount k0 pinds ninds) k ents)`
    >- (
      xapp_spec (Q.ISPEC`vimapn_TYPE` ARRAY_OF_unsafe_update_spec)>>
      qexistsl_tac[`emp`,`ents`,`Vcount k0 pinds ninds`,`k`]>>
      xsimpl>>
      simp[VENT_TYPE_def])>>
    simp[update_resize_def]>>
    xapp>>xsimpl)>>
  xapp>>xsimpl
QED

Quote add_cakeml:
  fun rebuild_ents_slot_arr m c0 cap ents i cs vs k =
  if k = 0 then ents
  else
    let
      val k1 = Unsafe.Arith.subWitness k 1 vs
      val x = Unsafe.vsub vs k1
      val e = Array.lookup ents Vnone x
    in
      case e of
        Vrebuild pinds ninds =>
        let
          val c = Unsafe.vsub cs k1
          val e' = (if 0 <= c then Vrebuild (i::pinds) ninds
                    else Vrebuild pinds (i::ninds))
        in
          (Unsafe.update ents x e';
           rebuild_ents_slot_arr m c0 cap ents i cs vs k1)
        end
      | Vcount kc pinds ninds =>
        if c0 < kc then
          let
            val c = Unsafe.vsub cs k1
            val e' = vent_insert m cap (0 <= c) i e
          in
            (Unsafe.update ents x e';
             rebuild_ents_slot_arr m c0 cap ents i cs vs k1)
          end
        else rebuild_ents_slot_arr m c0 cap ents i cs vs k1
      | _ => rebuild_ents_slot_arr m c0 cap ents i cs vs k1
    end
End

Theorem rebuild_ents_slot_arr_spec:
  ∀k kv ents entsv.
  NUM m mv ∧ NUM c0 c0v ∧ NUM cap capv ∧ NUM i iv ∧ NUM k kv ∧
  VECTOR_TYPE INT cs csv ∧ VECTOR_TYPE NUM vs vsv ∧
  k ≤ length cs ∧ k ≤ length vs
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "rebuild_ents_slot_arr" (get_ml_prog_state()))
    [mv; c0v; capv; entsv; iv; csv; vsv; kv]
    (ARRAY_OF vimapn_TYPE entsv ents)
    (POSTv entsv'.
      ARRAY_OF vimapn_TYPE entsv' (rebuild_ents_slot m c0 cap ents i cs vs k))
Proof
  Induct>>
  rw[]>>
  xcf "rebuild_ents_slot_arr" (get_ml_prog_state ())>>
  simp[Once rebuild_ents_slot_def]>>
  xlet_autop>>
  xif>>asm_exists_tac>>simp[]
  >- (xvar>>xsimpl)>>
  xlet_auto_spec (SOME num_sub_vec_spec)
  >- xsimpl>>
  rpt xlet_autop>>
  xlet_auto_spec (SOME vimapn_lookup_spec)
  >- (qrefinel [`_`,`ents`]>>xsimpl)>>
  Cases_on`any_el (sub vs k) ents Vnone`>>
  gvs[VENT_TYPE_def,vent_regain_def]>>
  xmatch
  >~ [`any_el _ ents Vnone = Vrebuild pinds ninds`]
  >- (
    `sub vs k < LENGTH ents` by (CCONTR_TAC>>gvs[any_el_ALT])>>
    rpt xlet_autop>>
    simp[vent_insert_def]>>
    xlet`POSTv ev. ARRAY_OF vimapn_TYPE entsv ents *
      &vimapn_TYPE (if 0 ≤ sub cs k then Vrebuild (i::pinds) ninds
                    else Vrebuild pinds (i::ninds)) ev`
    >- (
      xif>>
      rpt xlet_autop>>
      xcon>>xsimpl>>
      simp[VENT_TYPE_def,LIST_TYPE_def])>>
    xlet_auto_spec (SOME (Q.ISPEC`vimapn_TYPE` ARRAY_OF_unsafe_update_spec))
    >- xsimpl>>
    simp[update_resize_def]>>
    xapp>>xsimpl)
  >~ [`any_el _ ents Vnone = Vcount kc pinds ninds`]
  >- (
    `sub vs k < LENGTH ents` by (CCONTR_TAC>>gvs[any_el_ALT])>>
    xlet_autop>>
    xif
    >- (
      rpt xlet_autop>>
      xlet`POSTv ev. ARRAY_OF vimapn_TYPE entsv ents *
        &vimapn_TYPE
          (vent_insert m cap (0 ≤ sub cs k) i (Vcount kc pinds ninds)) ev`
      >- (
        xapp>>xsimpl>>
        qexistsl_tac[`Vcount kc pinds ninds`,`i`,`0 ≤ sub cs k`,`cap`,`m`]>>
        simp[VENT_TYPE_def])>>
      xlet_auto_spec (SOME (Q.ISPEC`vimapn_TYPE` ARRAY_OF_unsafe_update_spec))
      >- xsimpl>>
      simp[update_resize_def]>>
      xapp>>xsimpl)>>
    xapp>>xsimpl)>>
  xapp>>xsimpl
QED

Quote add_cakeml:
  fun rebuild_ents_arr m c0 cap fml ents i vw =
  if vw <= i then ents
  else
    case Array.lookup fml Empty i of
      Empty => rebuild_ents_arr m c0 cap fml ents (i+1) vw
    | Stored cs vs d mc sm b h =>
      rebuild_ents_arr m c0 cap fml
        (rebuild_ents_slot_arr m c0 cap ents i cs vs (Vector.length vs))
        (i+1) vw
End

Theorem rebuild_ents_arr_spec:
  ∀m c0 cap fmlls ents i vw mv c0v capv iv vwv entsv.
  NUM m mv ∧ NUM c0 c0v ∧ NUM cap capv ∧ NUM i iv ∧ NUM vw vwv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "rebuild_ents_arr" (get_ml_prog_state()))
    [mv; c0v; capv; fmlv; entsv; iv; vwv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF vimapn_TYPE entsv ents)
    (POSTv entsv'.
      ARRAY_OF fslot_TYPE fmlv fmlls *
      ARRAY_OF vimapn_TYPE entsv' (rebuild_ents m c0 cap fmlls ents i vw))
Proof
  ho_match_mp_tac rebuild_ents_ind>>
  rw[]>>
  xcf "rebuild_ents_arr" (get_ml_prog_state ())>>
  simp[Once rebuild_ents_def]>>
  xlet_autop>>
  xif
  >- (xvar>>xsimpl)>>
  xlet_auto >- (xcon>>xsimpl)>>
  xlet_auto_spec (SOME fslot_lookup_spec) >- xsimpl>>
  Cases_on`any_el i fmlls Empty`>>
  gvs[fslot_TYPE_def,SLOT_TYPE_def,wf_slot_def]
  >- (
    xmatch>>
    xlet_autop>>
    xapp>>xsimpl)>>
  xmatch>>
  rpt xlet_autop>>
  xapp>>xsimpl
QED

val res = cml_trans get_inds_rhs_list_def;
val res = cml_trans merge_desc_def;
val res = cml_trans merge_pairs_def;
val res = cml_trans merge_all_def;

Quote add_cakeml:
  fun do_reindex_rhs_arr fml rhs pinds ninds =
  case rhs of
    Inl b =>
    if b
    then (pinds, reindex_arr fml ninds)
    else (reindex_arr fml pinds, ninds)
  | Inr _ =>
    (reindex_arr fml pinds, reindex_arr fml ninds)
End

Theorem do_reindex_rhs_arr_spec:
  SUM_TYPE BOOL a rhs rhsv ∧
  LIST_TYPE NUM pinds pindsv ∧
  LIST_TYPE NUM ninds nindsv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "do_reindex_rhs_arr" (get_ml_prog_state()))
    [fmlv; rhsv; pindsv; nindsv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTv v.
      ARRAY_OF fslot_TYPE fmlv fmlls *
      &(PAIR_TYPE (LIST_TYPE NUM) (LIST_TYPE NUM)
        (do_reindex_rhs fmlls rhs pinds ninds) v))
Proof
  rw[]>>
  xcf "do_reindex_rhs_arr" (get_ml_prog_state ())>>
  rpt xlet_autop>>
  Cases_on `rhs` >> gvs[SUM_TYPE_def,do_reindex_rhs_def]>>
  xmatch
  >- (
    xif
    >- (
      xlet_auto>>
      xcon>>xsimpl>>
      simp[PAIR_TYPE_def])
    >- (
      xlet_auto>>
      xcon>>xsimpl>>
      simp[PAIR_TYPE_def]))
  >- (
    xlet_auto>>
    xlet_auto>>
    xcon>>xsimpl>>
    simp[PAIR_TYPE_def])
QED

Overload "subst_raw_TYPE" = ``LIST_TYPE (PAIR_TYPE NUM (SUM_TYPE BOOL (PBC_LIT_TYPE NUM)))``

Quote add_cakeml:
  fun get_inds_fold_ents_arr fml ls acc ents rb =
  case ls of
    [] => (acc, (ents, rb))
  | ((n,rhs)::xs) =>
    case Array.lookup ents Vnone n of
      Vnone =>
      get_inds_fold_ents_arr fml xs acc
        (Array.updateResize ents Vnone n (Vtrack [] [])) rb
    | Vinput pinds ninds =>
      (case do_reindex_rhs_arr fml rhs pinds ninds of
        (pinds',ninds') =>
        (Unsafe.update ents n (Vrebuild pinds' ninds');
         get_inds_fold_ents_arr fml xs acc ents True))
    | Vrebuild pinds ninds =>
      (case do_reindex_rhs_arr fml rhs pinds ninds of
        (pinds',ninds') =>
        (Unsafe.update ents n (Vrebuild pinds' ninds');
         get_inds_fold_ents_arr fml xs acc ents True))
    | Vtrack pinds ninds =>
      (case do_reindex_rhs_arr fml rhs pinds ninds of
        (pinds',ninds') =>
      let
        val acc' = get_inds_rhs_list rhs pinds' ninds' acc
      in
        (Unsafe.update ents n (Vtrack pinds' ninds');
         get_inds_fold_ents_arr fml xs acc' ents rb)
      end)
    | Vcount k pinds ninds =>
      (case do_reindex_rhs_arr fml rhs pinds ninds of
        (pinds',ninds') =>
      let
        val acc' = get_inds_rhs_list rhs pinds' ninds' acc
      in
        (Unsafe.update ents n (Vtrack pinds' ninds');
         get_inds_fold_ents_arr fml xs acc' ents rb)
      end)
End

Theorem get_inds_fold_ents_arr_spec:
  ∀fmlls ls acc ents rb lsv accv entsv rbv.
  subst_raw_TYPE ls lsv ∧
  LIST_TYPE (LIST_TYPE NUM) acc accv ∧
  BOOL rb rbv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "get_inds_fold_ents_arr" (get_ml_prog_state()))
    [fmlv; lsv; accv; entsv; rbv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF vimapn_TYPE entsv ents)
    (POSTv v.
        SEP_EXISTS acc' entsv' ents' rb'.
        ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF vimapn_TYPE entsv' ents' *
        &(get_inds_fold_ents fmlls ls acc ents rb = (acc',ents',rb') ∧
          PAIR_TYPE (LIST_TYPE (LIST_TYPE NUM)) (PAIR_TYPE ($=) BOOL)
            (acc',entsv',rb') v))
Proof
  ho_match_mp_tac get_inds_fold_ents_ind>>
  rw[]>>
  xcf "get_inds_fold_ents_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def,PAIR_TYPE_def,get_inds_fold_ents_def]>>
  xmatch
  >- (rpt xlet_autop>>xcon>>xsimpl)>>
  xlet_autop>>
  xlet_auto_spec (SOME vimapn_lookup_spec) >- xsimpl>>
  Cases_on`any_el n ents Vnone`>>
  gvs[VENT_TYPE_def]>>
  xmatch
  >- (
    rpt xlet_autop>>
    qmatch_goalsub_abbrev_tac`update_resize ents Vnone e n`>>
    xlet`POSTv av. ARRAY_OF vimapn_TYPE av (update_resize ents Vnone e n) *
      ARRAY_OF fslot_TYPE fmlv fmlls`
    >- (
      xapp_spec (Q.ISPEC`vimapn_TYPE` ARRAY_OF_updateResize_spec)>>
      qrefinel [`_`,`ents`,`e`,`n`,`Vnone`]>>
      xsimpl>>
      simp[Abbr`e`,VENT_TYPE_def,LIST_TYPE_def])>>
    xapp>>xsimpl)>>
  rpt xlet_autop>>
  pairarg_tac>>gvs[PAIR_TYPE_def]>>
  xmatch>>
  `n < LENGTH ents` by (CCONTR_TAC>>gvs[any_el_ALT])>>
  rpt xlet_autop>>
  (
    qmatch_goalsub_abbrev_tac`update_resize ents Vnone e n`>>
    xlet`POSTv uv. ARRAY_OF vimapn_TYPE entsv (LUPDATE e n ents) *
      ARRAY_OF fslot_TYPE fmlv fmlls`
    >- (
      xapp_spec (Q.ISPEC`vimapn_TYPE` ARRAY_OF_unsafe_update_spec)>>
      qrefinel [`_`,`ents`,`e`,`n`]>>
      xsimpl>>
      simp[Abbr`e`,VENT_TYPE_def])>>
    fs[update_resize_def]>>
    rpt xlet_autop>>
    xapp>>xsimpl)
QED

Quote add_cakeml:
  fun get_inds_rebuilt_ents_arr ls acc ents =
  case ls of
    [] => acc
  | ((n,rhs)::xs) =>
    case Array.lookup ents Vnone n of
      Vrebuild pinds ninds =>
      get_inds_rebuilt_ents_arr xs (get_inds_rhs_list rhs pinds ninds acc) ents
    | _ => get_inds_rebuilt_ents_arr xs acc ents
End

Theorem get_inds_rebuilt_ents_arr_spec:
  ∀ls acc ents lsv accv entsv.
  subst_raw_TYPE ls lsv ∧
  LIST_TYPE (LIST_TYPE NUM) acc accv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "get_inds_rebuilt_ents_arr" (get_ml_prog_state()))
    [lsv; accv; entsv]
    (ARRAY_OF vimapn_TYPE entsv ents)
    (POSTv v.
        ARRAY_OF vimapn_TYPE entsv ents *
        &LIST_TYPE (LIST_TYPE NUM) (get_inds_rebuilt_ents ls acc ents) v)
Proof
  Induct>>
  rw[]>>
  xcf "get_inds_rebuilt_ents_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def,get_inds_rebuilt_ents_def]
  >- (xmatch>>xvar>>xsimpl)>>
  PairCases_on`h`>>
  fs[PAIR_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  xlet_auto_spec (SOME vimapn_lookup_spec)
  >- (qrefinel [`_`,`ents`]>>xsimpl)>>
  simp[get_inds_rebuilt_ents_def]>>
  Cases_on`any_el h0 ents Vnone`>>
  gvs[VENT_TYPE_def]>>
  xmatch>>
  rpt xlet_autop>>
  xapp>>xsimpl
QED

Quote add_cakeml:
  fun finish_rebuilt_arr m need ls ents =
  case ls of
    [] => (need, ents)
  | ((n,rhs)::xs) =>
    case Array.lookup ents Vnone n of
      Vrebuild pinds ninds =>
      let
        val d = derived_len m (derived_len m 0 pinds) ninds
      in
        (Unsafe.update ents n (Vtrack pinds ninds);
         finish_rebuilt_arr m (if need < d then d else need) xs ents)
      end
    | _ => finish_rebuilt_arr m need xs ents
End

Theorem finish_rebuilt_arr_spec:
  ∀ls need ents lsv needv entsv.
  NUM m mv ∧ NUM need needv ∧
  subst_raw_TYPE ls lsv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "finish_rebuilt_arr" (get_ml_prog_state()))
    [mv; needv; lsv; entsv]
    (ARRAY_OF vimapn_TYPE entsv ents)
    (POSTv v.
        SEP_EXISTS need' entsv' ents'.
        ARRAY_OF vimapn_TYPE entsv' ents' *
        &(finish_rebuilt m need ls ents = (need',ents') ∧
          PAIR_TYPE NUM ($=) (need',entsv') v))
Proof
  Induct>>
  rw[]>>
  xcf "finish_rebuilt_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def,finish_rebuilt_def]
  >- (
    xmatch>>xcon>>xsimpl>>
    simp[PAIR_TYPE_def]>>xsimpl)>>
  PairCases_on`h`>>
  fs[PAIR_TYPE_def]>>
  xmatch>>
  xlet_autop>>
  xlet_auto_spec (SOME vimapn_lookup_spec)
  >- (qrefinel [`_`,`ents`]>>xsimpl)>>
  simp[finish_rebuilt_def]>>
  Cases_on`any_el h0 ents Vnone`>>
  gvs[VENT_TYPE_def]>>
  xmatch
  >~ [`any_el _ ents Vnone = Vrebuild pinds ninds`]
  >- (
    `h0 < LENGTH ents` by (CCONTR_TAC>>gvs[any_el_ALT])>>
    rpt xlet_autop>>
    qabbrev_tac`d = derived_len m (derived_len m 0 pinds) ninds`>>
    xlet`POSTv uv. ARRAY_OF vimapn_TYPE entsv
      (LUPDATE (Vtrack pinds ninds) h0 ents)`
    >- (
      xapp_spec (Q.ISPEC`vimapn_TYPE` ARRAY_OF_unsafe_update_spec)>>
      qrefinel [`_`,`ents`,`Vtrack pinds ninds`,`h0`]>>
      xsimpl>>
      simp[VENT_TYPE_def])>>
    xlet_autop>>
    xlet`POSTv nv2.
      ARRAY_OF vimapn_TYPE entsv (LUPDATE (Vtrack pinds ninds) h0 ents) *
      &NUM (MAX need d) nv2`
    >- (xif>>xvar>>xsimpl>>simp[MAX_DEF])>>
    simp[update_resize_def]>>
    xapp>>xsimpl>>
    qexistsl_tac[`emp`,`MAX need d`,`LUPDATE (Vtrack pinds ninds) h0 ents`]>>
    xsimpl>>rw[]>>metis_tac[])>>
  xapp>>xsimpl>>
  qexistsl_tac[`emp`,`need`,`ents`]>>
  xsimpl
QED

Quote add_cakeml:
  fun get_set_lists_arr fml s vimap =
  case vimap of (mp,(vw,ents)) =>
  case mp of (m,(c,need)) =>
  case get_inds_fold_ents_arr fml s [] ents False of (acc,(ents',rb)) =>
  if rb then
    let
      val cap = (if c < need then 2 * need else 2 * c)
      val ents1 = reopen_ents_arr (c + 1) ents' (Array.length ents')
      val ents'' = rebuild_ents_arr m c cap fml ents1 (m+1) vw
      val acc' = get_inds_rebuilt_ents_arr s acc ents''
    in
      case finish_rebuilt_arr m need s ents'' of (need',ents''') =>
      (acc', ((m,(cap,need')),(vw,ents''')))
    end
  else (acc, (mp,(vw,ents')))
End

Theorem get_set_lists_arr_spec:
  subst_raw_TYPE s sv ∧
  VIMAP_TYPE (mp,vw,vimapa) vimapv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "get_set_lists_arr" (get_ml_prog_state()))
    [fmlv; sv; vimapv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF vimapn_TYPE vimapa ents)
    (POSTv v.
        SEP_EXISTS ls mp' vw' vimapa' ents'.
        ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF vimapn_TYPE vimapa' ents' *
        &(get_set_lists fmlls s (mp,vw,ents) = (ls,(mp',vw',ents')) ∧
          PAIR_TYPE (LIST_TYPE (LIST_TYPE NUM)) VIMAP_TYPE
            (ls,(mp',vw',vimapa')) v))
Proof
  PairCases_on`mp`>>
  rw[PAIR_TYPE_def]>>
  xcf "get_set_lists_arr" (get_ml_prog_state ())>>
  simp[get_set_lists_def]>>
  xmatch>>
  xmatch>>
  rpt xlet_autop>>
  assume_tac (Q.ISPEC`LIST_TYPE NUM` LIST_TYPE_NIL_Conv)>>
  assume_tac BOOL_False_Conv>>
  xlet_auto_spec (SOME (Q.SPECL [`fmlls`,`s`,`[]`,`ents`,`F`]
    get_inds_fold_ents_arr_spec))
  >- (
    qrefinel [`_`,`fmlls`,`ents`]>>xsimpl>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  xif
  >- (
    xlet_autop>>
    xlet`POSTv capv.
      ARRAY_OF vimapn_TYPE entsv' ents' * ARRAY_OF fslot_TYPE fmlv fmlls *
      &NUM (MAX (2 * mp1) (2 * mp2)) capv`
    >- (
      xif>>xapp>>xsimpl>>fs[NUM_def]
      >- (qexists_tac`&mp2`>>simp[MAX_DEF,integerTheory.INT_MUL])>>
      qexists_tac`&mp1`>>simp[MAX_DEF,integerTheory.INT_MUL])>>
    xlet_auto_spec (SOME (Q.ISPEC`vimapn_TYPE` ARRAY_OF_length_spec))
    >- xsimpl>>
    rpt xlet_autop>>
    xlet_auto
    >- (
      qexists_tac`ARRAY_OF fslot_TYPE fmlv fmlls`>>xsimpl>>
      rw[]>>first_assum (irule_at Any)>>xsimpl)>>
    gvs[PAIR_TYPE_def]>>
    xmatch>>
    rpt xlet_autop>>
    xcon>>xsimpl>>
    simp[PAIR_TYPE_def])>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  simp[PAIR_TYPE_def]
QED

Quote add_cakeml:
  fun get_set_indices_arr fml s vimap =
  case get_set_lists_arr fml s vimap of (ls, vimap') =>
  (merge_all ls, vimap')
End

Theorem get_set_indices_arr_spec:
  subst_raw_TYPE s sv ∧
  VIMAP_TYPE (mp,vw,vimapa) vimapv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "get_set_indices_arr" (get_ml_prog_state()))
    [fmlv; sv; vimapv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF vimapn_TYPE vimapa ents)
    (POSTv v.
        SEP_EXISTS inds' mp' vw' vimapa' ents'.
        ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF vimapn_TYPE vimapa' ents' *
        &(get_set_indices fmlls s (mp,vw,ents) = (inds',(mp',vw',ents')) ∧
          PAIR_TYPE (LIST_TYPE NUM) VIMAP_TYPE (inds',(mp',vw',vimapa')) v))
Proof
  rw[]>>
  xcf "get_set_indices_arr" (get_ml_prog_state ())>>
  xlet`POSTv v. SEP_EXISTS ls mp' vw' vimapa' ents'.
    ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF vimapn_TYPE vimapa' ents' *
    &(get_set_lists fmlls s (mp,vw,ents) = (ls,(mp',vw',ents')) ∧
      PAIR_TYPE (LIST_TYPE (LIST_TYPE NUM)) VIMAP_TYPE
        (ls,(mp',vw',vimapa')) v)`
  >- (xapp>>xsimpl)>>
  qpat_x_assum`PAIR_TYPE _ _ _ v`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  xlet_autop>>
  xcon>>xsimpl>>
  simp[get_set_indices_def,PAIR_TYPE_def]>>
  xsimpl
QED

Overload "vomap_TYPE" = ``STRING_TYPE``

val r = cml_trans spt_to_vecTheory.spt_to_vec_def;
val res = cml_trans npbc_checkTheory.mk_subst_def;

(*
Definition print_lno_mini_def:
  print_lno_mini (lno:num) mini =
  case mini of NONE => toString lno ^ « INF\n»
  | SOME (i:num) => toString lno ^ «  » ^ toString i ^ «\n»
End

val res = cml_trans print_lno_mini_def; *)

val res = cml_trans npbc_checkTheory.check_pres_def;

val res = cml_trans npbc_checkTheory.untouched_order_impl_def;
val res = cml_trans (npbc_checkTheory.skip_ord_subgoal_def |> SIMP_RULE std_ss [SUC_LEMMA]);
val res = cml_trans reads_vimap_def;

val res = cml_trans check_fresh_aux_obj_vomap_def;
val res = cml_trans (npbc_checkTheory.check_fresh_aux_constr_def);
val res = cml_trans npbc_checkTheory.filter_map_inr_def;
val res = cml_trans (npbc_checkTheory.check_fresh_aux_subst_def);

Quote add_cakeml:
  fun check_fresh_ents_arr xs ents =
  case xs of
    [] => True
  | (x::xs) =>
    vent_fresh (Array.lookup ents Vnone x) andalso
    check_fresh_ents_arr xs ents
End

Theorem check_fresh_ents_arr_spec:
  ∀xs xsv.
  LIST_TYPE NUM xs xsv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_fresh_ents_arr" (get_ml_prog_state()))
    [xsv; entsv]
    (ARRAY_OF vimapn_TYPE entsv ents)
    (POSTv v.
      ARRAY_OF vimapn_TYPE entsv ents *
      &BOOL (EVERY (λx. vent_fresh (any_el x ents Vnone)) xs) v)
Proof
  Induct>>
  rw[]>>
  xcf "check_fresh_ents_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def]>>
  xmatch
  >- (xcon>>xsimpl)>>
  xlet_autop>>
  xlet_auto_spec (SOME vimapn_lookup_spec) >- xsimpl>>
  xlet_autop>>
  xlog>>xsimpl>>
  rw[]>>gvs[]>>
  xapp>>xsimpl
QED

Quote add_cakeml:
  fun check_fresh_aux_fml_vimap_arr xs vimap =
  case vimap of (m,(vw,ents)) => check_fresh_ents_arr xs ents
End

Theorem check_fresh_aux_fml_vimap_arr_spec:
  ∀xs xsv.
  LIST_TYPE NUM xs xsv ∧
  VIMAP_TYPE (mp,vw,vimapa) vimapv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_fresh_aux_fml_vimap_arr" (get_ml_prog_state()))
    [xsv; vimapv]
    (ARRAY_OF vimapn_TYPE vimapa ents)
    (POSTv v.
      ARRAY_OF vimapn_TYPE vimapa ents *
      &BOOL (check_fresh_aux_fml_vimap xs (mp,vw,ents)) v)
Proof
  PairCases_on`mp`>>
  rw[PAIR_TYPE_def]>>
  xcf "check_fresh_aux_fml_vimap_arr" (get_ml_prog_state ())>>
  xmatch>>
  xapp>>
  qrefinel [`_`,`xs`,`ents`]>>xsimpl>>
  simp[check_fresh_aux_fml_vimap_def]
QED

val res = cml_trans_pre "fresh_vs_pre" fresh_vs_def;
val res = cml_trans_pre "check_fresh_aux_constr_slot_pre" check_fresh_aux_constr_slot_def;

Theorem fresh_vs_pre[local]:
  ∀i asv vs. i ≤ length vs ⇒ fresh_vs_pre asv vs i
Proof
  Induct>>
  rw[]>>
  simp[Once (fetch "-" "fresh_vs_pre_def")]
QED

Theorem check_fresh_aux_constr_slot_pre[local]:
  check_fresh_aux_constr_slot_pre asv s
Proof
  simp[fetch "-" "check_fresh_aux_constr_slot_pre_def",fresh_vs_pre]
QED

val _ = check_fresh_aux_constr_slot_pre |> update_precondition;

val res = cml_trans mk_get_ord_def;

Quote add_cakeml:
  fun check_fresh_aspo_arr c s ord vimap vomap =
  case mk_get_ord c s ord vomap of
    None => False
  | Some res =>
    case res of
      Inl u => True
    | Inr xs => check_fresh_aux_fml_vimap_arr xs vimap
End

Quote add_cakeml:
  fun cond_check_fresh_aspo_arr hs untouched
    c s ord vimap vomap =
    if hs orelse not untouched then
      check_fresh_aspo_arr c s ord vimap vomap
    else True
End

(* Overloads all the _TYPEs that we will reuse *)
Overload "aspo_TYPE" = ``
  PAIR_TYPE
    (PAIR_TYPE (LIST_TYPE constraint_TYPE)
      (PAIR_TYPE (LIST_TYPE constraint_TYPE)
      (PAIR_TYPE (LIST_TYPE NUM)
      (PAIR_TYPE (LIST_TYPE NUM) (LIST_TYPE NUM)))))
    (LIST_TYPE (PAIR_TYPE NUM BOOL))``

Overload "ords_TYPE" = ``
  PAIR_TYPE aspo_TYPE
  (PAIR_TYPE (SPT_TO_VEC_LMAP_TYPE (PAIR_TYPE NUM BOOL))
  (PAIR_TYPE (SPT_TO_VEC_LMAP_TYPE (PAIR_TYPE NUM BOOL))
  (PAIR_TYPE (SPT_TO_VEC_LMAP_TYPE BOOL)
    (SPT_TO_VEC_LMAP_TYPE UNIT_TYPE)
  )))``

Overload "obj_TYPE" = ``
  OPTION_TYPE (PAIR_TYPE (LIST_TYPE (PAIR_TYPE INT NUM)) INT)``

Overload "pres_TYPE" = ``OPTION_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)``

Theorem check_fresh_aspo_arr_spec:
  NPBC_SLOT_SLOT_TYPE c cv ∧
  subst_raw_TYPE s sv ∧
  OPTION_TYPE ords_TYPE ord ordv ∧
  VIMAP_TYPE (mp,vw,vimapa) vimapv ∧
  vomap_TYPE vomap vomapv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_fresh_aspo_arr" (get_ml_prog_state()))
    [cv; sv; ordv; vimapv; vomapv]
    (ARRAY_OF vimapn_TYPE vimapa ents)
    (POSTv v.
      ARRAY_OF vimapn_TYPE vimapa ents *
      &BOOL (check_fresh_aspo_list c s ord (mp,vw,ents) vomap) v)
Proof
  rw[check_fresh_aspo_list_mk_get_ord]>>
  xcf "check_fresh_aspo_arr" (get_ml_prog_state ())>>
  xlet_autop>>
  Cases_on`mk_get_ord c s ord vomap`>>
  gvs[OPTION_TYPE_def]>>
  xmatch
  >- (xcon>>xsimpl)>>
  rename1`SUM_TYPE _ _ res _`>>
  Cases_on`res`>>
  gvs[SUM_TYPE_def]>>
  xmatch
  >- (xcon>>xsimpl)>>
  xapp>>xsimpl
QED

Theorem cond_check_fresh_aspo_arr_spec:
  BOOL hs hsv ∧
  BOOL untouched untouchedv ∧
  NPBC_SLOT_SLOT_TYPE c cv ∧
  subst_raw_TYPE s sv ∧
  OPTION_TYPE ords_TYPE ord ordv ∧
  VIMAP_TYPE (mp,vw,vimapa) vimapv ∧
  vomap_TYPE vomap vomapv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "cond_check_fresh_aspo_arr" (get_ml_prog_state()))
    [hsv; untouchedv; cv; sv; ordv; vimapv; vomapv]
    (ARRAY_OF vimapn_TYPE vimapa ents)
    (POSTv v.
      ARRAY_OF vimapn_TYPE vimapa ents *
      &BOOL (hs ∨ ¬ untouched ⇒
        check_fresh_aspo_list c s ord (mp,vw,ents) vomap) v)
Proof
  rw[]>>
  xcf "cond_check_fresh_aspo_arr" (get_ml_prog_state ())>>
  xlet`POSTv v. ARRAY_OF vimapn_TYPE vimapa ents *
    &BOOL (hs ∨ ¬ untouched) v`
  >- (
    xlog>>rw[]>>xsimpl>>
    xapp>>xsimpl>>
    metis_tac[])>>
  xif
  >- (xapp>>xsimpl)>>
  xcon>>xsimpl
QED

val res = cml_trans npbc_checkTheory.has_scope_def;

Quote add_cakeml:
  fun check_red_arr lno pres ord po obj b tcb fml inds id
    fc mv s pfs idopt vimap vomap assg st ht =
  if check_pres pres s then
  case red_fast idopt pfs of
  None =>
  (
  let
    val bortcb = b orelse tcb
    val hs = has_scope pfs in
    case skip_ord_subgoal s ord of (untouched,skipped) =>
    let
      val vimap =
        if reads_vimap s (hs orelse not untouched) ord
        then fill_vimap_arr fml id vimap
        else vimap in
    case get_set_indices_arr fml s vimap of (rinds, vimap') =>
    let val ss = mk_subst rinds s in
    case fast_red_subgoals ord po ss s fc obj vomap hs of (rsubs,rscopes) =>
  let
    val nfc = not_slot fc b
    val cpfs = extract_scopes_arr lno rscopes ss b fml
      (Vector.fromList rsubs) pfs in
    case store_slot_arr fml nfc mv id assg st of
      (fml_not_c,(id1,(assg,st))) =>
    case check_scopes_arr lno cpfs b fml_not_c id id1 assg st of
      (fml', (id', (assg', st'))) =>
     (case idopt of
       None =>
       let val u = rollback_arr fml' id id'
           val goals = subst_indexes_arr ss bortcb fml' rinds in
           if cond_check_fresh_aspo_arr hs untouched fc s ord vimap' vomap
           then
             case red_cond_check_arr b fml' inds id ht nfc pfs rsubs goals
                 skipped of
               (None, ht') =>
               (fml', (inds, (vimap', (id', (assg', (st', ht'))))))
             | (Some err, _) =>
             raise Fail (format_failure_2 lno ("redundancy subproofs did not cover all subgoals. Info: " ^ err ^ ".") (print_subproofs_err rsubs goals))
          else
             raise Fail (format_failure lno ("freshness check failed on auxiliary variables."))
       end
    | Some cid =>
      if check_contradiction_fml_arr b fml' cid then
        let val u = rollback_arr fml' id id' in
           (fml', (inds, (vimap', (id', (assg', (st', ht))))))
        end
      else raise Fail (format_failure lno ("did not derive contradiction from index: " ^ Int.toString cid)))
  end
  end
  end
  end)
  | Some (pf,cid) =>
    check_red_arr_fast lno b fml inds id fc mv pf cid vimap assg st ht
  else raise Fail (format_failure lno ("domain of substitution must not mention projection set."))
End

Theorem check_red_arr_spec:
  NUM lno lnov ∧
  pres_TYPE pres presv ∧
  OPTION_TYPE ords_TYPE ord ordv ∧
  po_TYPE po pov ∧ po = mk_ord_pre ord ∧
  obj_TYPE obj objv ∧
  BOOL b bv ∧
  BOOL tcb tcbv ∧
  (LIST_TYPE NUM) inds indsv ∧
  NUM id idv ∧
  fslot_TYPE fc fcv ∧
  NUM mv mvv ∧
  subst_raw_TYPE s sv ∧
  scpfs_TYPE pfs pfsv ∧
  OPTION_TYPE NUM idopt idoptv ∧
  VIMAP_TYPE (mp,vw,vimapa) vimapv ∧
  vomap_TYPE vomap vomapv ∧
  fml_bound fmlls (LENGTH assg) ∧ stamps_ok assg st ∧
  slot_bound fc (mv + 1) ∧
  NUM st stv ∧
  ht_TYPE (hw,a,d,bksv) htv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_red_arr" (get_ml_prog_state()))
    [lnov; presv; ordv; pov; objv; bv; tcbv; fmlv; indsv; idv;
      fcv; mvv; sv; pfsv; idoptv; vimapv; vomapv; assgv; stv; htv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
      ARRAY_OF vimapn_TYPE vimapa ents * ARRAY_OF NUM bksv bksls)
    (POSTve
      (λv.
        SEP_EXISTS fmlv' fmlls' inds' mp' vw' vimapa' ents' id' assgv' assg'
            st' hw' a' d' bksv' bksls'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        ARRAY_OF vimapn_TYPE vimapa' ents' * ARRAY_OF NUM bksv' bksls' *
        &(check_red_list pres ord po obj b tcb fmlls inds id fc mv s pfs idopt
            (mp,vw,ents) vomap assg st (hw,a,d,bksls) =
            SOME (fmlls',inds',(mp',vw',ents'),id',assg',st',
              (hw',a',d',bksls')) ∧
          PAIR_TYPE ($=) (PAIR_TYPE (LIST_TYPE NUM) (PAIR_TYPE VIMAP_TYPE
            (PAIR_TYPE NUM (PAIR_TYPE ($=) (PAIR_TYPE NUM ht_TYPE)))))
            (fmlv',inds',(mp',vw',vimapa'),id',assgv',st',(hw',a',d',bksv')) v))
      (λe.
        SEP_EXISTS fmlv' fmlls' assgv' assg' vimapa' ents' bksv' bksls'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        ARRAY_OF vimapn_TYPE vimapa' ents' * ARRAY_OF NUM bksv' bksls' *
        & (Fail_exn e ∧
          check_red_list pres ord po obj b tcb fmlls inds id fc mv s pfs idopt
            (mp,vw,ents) vomap assg st (hw,a,d,bksls) = NONE)))
Proof
  rw[]>>
  xcf "check_red_arr" (get_ml_prog_state ())>>
  `NPBC_SLOT_SLOT_TYPE fc fcv ∧ wf_slot fc` by fs[fslot_TYPE_def]>>
  xlet_auto
  >- (xsimpl>>simp (eq_lemmas()))>>
  reverse xif
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def,check_red_list_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  xlet_autop>>
  rw[check_red_list_def]>>
  reverse (Cases_on`red_fast idopt pfs`)
  >- (
    qmatch_asmsub_rename_tac`red_fast _ _ = SOME pc`>>
    PairCases_on`pc`>>
    fs[OPTION_TYPE_def]>>
    qpat_x_assum`PAIR_TYPE _ _ (pc0,pc1) _`
      (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
    gvs[]>>
    xmatch>>
    xapp_spec check_red_arr_fast_spec>>
    qexistsl_tac[`ARRAY_OF NUM bksv bksls`,`vw`,`vimapa`,`st`,`pc0`,`mv`,`mp`,
      `inds`,`id`,`hw`,`fmlls`,`fc`,`ents`,`d`,`pc1`,`bksv`,`bksls`,`b`,`assg`,
      `a`]>>
    xsimpl>>
    qexists_tac`lno`>>
    rw[]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  fs[OPTION_TYPE_def]>>
  xmatch>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
    ARRAY_OF vimapn_TYPE vimapa ents * ARRAY_OF NUM bksv bksls *
    &BOOL (b ∨ tcb) v`
  >- (xlog>>xsimpl>>rw[]>>fs[]>>xvar>>xsimpl)>>
  xlet_autop>>
  xlet_autop>>
  `∃untouched skipped. skip_ord_subgoal s ord = (untouched,skipped)` by
    metis_tac[PAIR]>>
  gvs[]>>
  qpat_x_assum`PAIR_TYPE _ _ (untouched,skipped) _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
    ARRAY_OF vimapn_TYPE vimapa ents * ARRAY_OF NUM bksv bksls *
    &BOOL (has_scope pfs ∨ ¬untouched) v`
  >- (xlog>>xsimpl>>rw[]>>fs[]>>xapp>>xsimpl>>metis_tac[])>>
  xlet_autop>>
  xlet`POSTv v.
    SEP_EXISTS m1 vw1 vimapa1 ents1.
    ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
    ARRAY_OF vimapn_TYPE vimapa1 ents1 * ARRAY_OF NUM bksv bksls *
    &((if reads_vimap s (has_scope pfs ∨ ¬untouched) ord
       then fill_vimap fmlls id (mp,vw,ents) else (mp,vw,ents)) =
        (m1,vw1,ents1) ∧
      VIMAP_TYPE (m1,vw1,vimapa1) v)`
  >- (
    xif
    >- (
      xapp>>xsimpl>>
      qexistsl_tac[`ARRAY_OF NUM assgv assg * ARRAY_OF NUM bksv bksls`,`vw`,
        `vimapa`,`mp`,`id`,`fmlls`,`ents`]>>
      xsimpl>>rw[]>>
      metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
    xvar>>xsimpl>>
    qexists_tac`vimapa`>>
    xsimpl)>>
  qpat_x_assum`(if _ then _ else _) = _` SUBST_ALL_TAC>>
  xlet_auto
  >- (
    qrefinel [`_`,`ents1`]>>xsimpl>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  qpat_x_assum`PAIR_TYPE _ VIMAP_TYPE _ _`
    (strip_assume_tac o REWRITE_RULE[Once PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  xlet_auto >- (xsimpl>>simp (eq_lemmas()))>>
  xlet_auto >- (xsimpl>>simp[fast_red_subgoals_pre])>>
  `∃rsubs rscopes.
    fast_red_subgoals ord (mk_ord_pre ord) (mk_subst inds' s) s fc obj vomap
      (has_scope pfs) =
    (rsubs,rscopes)` by
    metis_tac[PAIR]>>
  gvs[]>>
  qpat_x_assum`PAIR_TYPE _ _ (rsubs,rscopes) _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  xlet_autop>>
  qmatch_asmsub_rename_tac`NPBC_SLOT_SLOT_TYPE (not_slot fc b) ncv`>>
  xlet_autop>>
  xlet_auto
  >- xsimpl
  >- (
    xsimpl>>rw[]>>
    qexistsl_tac[`fmlv`,`fmlls`,`assgv`,`assg`,`vimapa'`,`ents'`,
      `bksv`,`bksls`]>>
    xsimpl>>
    pairarg_tac>>simp[])>>
  Cases_on`extract_scopes_list rscopes (mk_subst inds' s) b fmlls rsubs pfs`>>
  gvs[]>>
  rename1`check_scope_TYPE cpfs _`>>
  `scopes_ok cpfs` by (
    drule_at Any fast_red_subgoals_scopes_ok>>
    simp[]>>
    strip_tac>>
    drule_all scopes_ok_extract_scopes_list>>
    simp[])>>
  `fslot_TYPE (not_slot fc b) ncv` by
    simp[fslot_TYPE_def,wf_slot_not_slot]>>
  xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  drule_at (Pos last) fml_bound_store_slot>>
  impl_tac >- simp[]>>
  strip_tac>>
  xmatch>>
  xlet_auto
  >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])
  >- (xsimpl>>rw[]>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  simp[do_red_check_def]>>
  Cases_on`idopt`>>gvs[OPTION_TYPE_def]>>
  xmatch
  >- (
    rpt xlet_autop>>
    reverse xif
    >- (
      rpt xlet_autop>>
      xraise>>xsimpl>>
      simp[Fail_exn_def]>>
      qexistsl_tac[`fmlv''`,`rollback fmlls'' id id''`,`assgv''`,`assg''`,
        `vimapa'`,`ents'`,`bksv`,`bksls`]>>
      xsimpl>>
      qpat_assum`vomap_TYPE (format_failure _ _) _` (irule_at Any))>>
    xlet_auto
    >- (qrefinel [`_`,`bksls`]>>xsimpl>>metis_tac[SEP_IMP_REFL_gc])>>
    qpat_x_assum`PAIR_TYPE (OPTION_TYPE _) _ _ _`
      (strip_assume_tac o REWRITE_RULE[Once PAIR_TYPE_def])>>
    qpat_assum`_ ∨ _ ⇒ _`(fn th => simp[EQT_INTRO th])>>
    Cases_on`ok`>>gvs[OPTION_TYPE_def]
    >- (
      xmatch>>
      rpt xlet_autop>>
      xcon>>xsimpl>>
      gvs[PAIR_TYPE_def]>>
      xsimpl)>>
    xmatch>>
    rpt xlet_autop>>
    xraise>>xsimpl>>
    qexistsl_tac[`fmlv''`,`rollback fmlls'' id id''`,`assgv''`,`assg''`,
      `vimapa'`,`ents'`,`bksv'`,`bksls'`]>>
    simp[Fail_exn_def]>>
    xsimpl>>
    qpat_assum`vomap_TYPE (format_failure_2 _ _ _) _` (irule_at Any))>>
  xlet_autop>>
  xif
  >- (
    rpt xlet_autop>>
    xcon>>xsimpl>>
    gvs[PAIR_TYPE_def]>>
    xsimpl)>>
  rpt xlet_autop>>
  xraise>>xsimpl>>
  qexistsl_tac[`fmlv''`,`fmlls''`,`assgv''`,`assg''`,`vimapa'`,`ents'`,
    `bksv`,`bksls`]>>
  simp[Fail_exn_def]>>
  xsimpl>>
  qpat_assum`vomap_TYPE (format_failure _ _) _` (irule_at Any)
QED

(* Stores slot s, whose largest variable is mv *)
Quote add_cakeml:
  fun store_ind_arr fml s mv id inds assg st =
  case store_slot_arr fml s mv id assg st of
    (fml',(id',(assg',st'))) =>
    (fml', (sorted_insert id inds, (id', (assg', st'))))
End

Theorem store_ind_arr_spec:
  fslot_TYPE s sv ∧
  NUM mv mvv ∧
  slot_bound s (mv + 1) ∧
  NUM id idv ∧
  (LIST_TYPE NUM) inds indsv ∧
  NUM st stv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "store_ind_arr" (get_ml_prog_state()))
    [fmlv; sv; mvv; idv; indsv; assgv; stv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg)
    (POSTv v.
      SEP_EXISTS fmlv' fmlls' inds' id' assgv' assg' st'.
      ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
      &(store_ind fmlls s mv id inds assg st = (fmlls',inds',id',assg',st') ∧
        PAIR_TYPE ($=)
          (PAIR_TYPE (LIST_TYPE NUM) (PAIR_TYPE NUM (PAIR_TYPE ($=) NUM)))
          (fmlv',inds',id',assgv',st') v))
Proof
  rw[store_ind_def]>>
  xcf "store_ind_arr" (get_ml_prog_state ())>>
  xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  rpt xlet_autop>>
  xcon>>xsimpl
QED

Quote add_cakeml:
  fun opt_update_inds_arr fml c id inds assg st =
  case c of
    None => (fml, (inds, (id, (assg, st))))
  | Some (c,b) =>
    (case enc_mv c b of (s,mv) =>
      store_ind_arr fml s mv id inds assg st)
End

Theorem opt_update_inds_arr_spec:
  OPTION_TYPE bconstraint_TYPE c cv ∧
  NUM id idv ∧
  (LIST_TYPE NUM) inds indsv ∧
  NUM st stv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "opt_update_inds_arr" (get_ml_prog_state()))
    [fmlv; cv; idv; indsv; assgv; stv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg)
    (POSTv v.
      SEP_EXISTS fmlv' fmlls' inds' id' assgv' assg' st'.
      ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
      &(opt_update_inds fmlls c id inds assg st =
          (fmlls',inds',id',assg',st') ∧
        PAIR_TYPE ($=)
          (PAIR_TYPE (LIST_TYPE NUM) (PAIR_TYPE NUM (PAIR_TYPE ($=) NUM)))
          (fmlv',inds',id',assgv',st') v))
Proof
  Cases_on`c`>>rw[]>>
  xcf "opt_update_inds_arr" (get_ml_prog_state ())>>
  fs[OPTION_TYPE_def]
  >- (
    xmatch>>
    rpt xlet_autop>>
    xcon>>xsimpl>>
    simp[PAIR_TYPE_def,opt_update_inds_def]>>
    xsimpl)>>
  rename1`bconstraint_TYPE cb _`>>
  Cases_on`cb`>>fs[PAIR_TYPE_def]>>
  rename1`constraint_TYPE c _`>>
  rename1`BOOL b _`>>
  xmatch>>
  xlet_autop>>
  gvs[enc_mv_enc,PAIR_TYPE_def]>>
  xmatch>>
  xapp>>xsimpl>>
  qexistsl_tac[`emp`,`st`,`enc c b 0`,`max_var (FST c)`,`inds`,`id`,
    `fmlls`,`assg`]>>
  simp[fslot_TYPE_def,opt_update_inds_def,enc_mv_enc,
    slot_bound_enc_max_var]>>
  xsimpl>>
  rw[PAIR_TYPE_def]>>
  xsimpl
QED

val _ = register_type ``:proof_conf``

Overload "cube_cache_TYPE" = ``
  PAIR_TYPE (VECTOR_TYPE NUM) (PAIR_TYPE NUM (LIST_TYPE NUM))``

(* the configuration (pc, vomap, cw, po, cc) of check_cstep_list *)
Overload "cfg_TYPE" = ``
  PAIR_TYPE NPBC_CHECK_PROOF_CONF_TYPE
    (PAIR_TYPE vomap_TYPE
      (PAIR_TYPE NUM (PAIR_TYPE po_TYPE cube_cache_TYPE)))``

Definition get_pres_def:
  get_pres pc = pc.pres
End

val res = cml_trans get_pres_def;

Definition get_ord_def:
  get_ord pc = pc.ord
End

val res = cml_trans get_ord_def;

Definition get_obj_def:
  get_obj pc = pc.obj
End

val res = cml_trans get_obj_def;

Definition get_tcb_def:
  get_tcb pc = pc.tcb
End

val res = cml_trans get_tcb_def;

Quote add_cakeml:
  fun check_sstep_arr lno step fml inds id vimap cfg assg st ht =
  case step of
    Lstep lstep =>
    let
      val ht' = (case lstep of Delete ls => ht_del_arr fml ls ht | _ => ht)
    in
    (case check_lstep_arr lno lstep False fml 0 id assg st of
      (rfml,(c,(id',(assg',st')))) =>
      case opt_update_inds_arr rfml c id' inds assg' st' of
        (fml'',(inds'',(id'',(assg'',st'')))) =>
        (fml'',(inds'',(vimap,(id'',(assg'',(st'',ht')))))))
    end
  | Red c s pfs idopt =>
    (case cfg of (pc,(vomap,(_,(po,_)))) =>
    let val tcb = get_tcb pc in
    case enc_mv c tcb of (fc,mv) =>
    case check_red_arr lno (get_pres pc) (get_ord pc) po (get_obj pc) False tcb
        fml inds id fc mv s pfs idopt vimap vomap assg st ht of
      (rfml,(rinds,(vimap',(id',(assg',(st',ht')))))) =>
      case store_ind_arr rfml fc mv id' rinds assg' st' of
        (fml'',(inds'',(id'',(assg'',st'')))) =>
        (fml'',(inds'',(vimap',(id'',(assg'',(st'',ht'))))))
    end)
End

val NPBC_CHECK_SSTEP_TYPE_def = theorem "NPBC_CHECK_SSTEP_TYPE_def";

Theorem check_sstep_arr_spec:
  NUM lno lnov ∧
  NPBC_CHECK_SSTEP_TYPE step stepv ∧
  (LIST_TYPE NUM) inds indsv ∧
  NUM id idv ∧
  VIMAP_TYPE (mp,vw,vimapa) vimapv ∧
  cfg_TYPE (pc,vomap,cw,po,cc) cfgv ∧ po = mk_ord_pre pc.ord ∧
  fml_bound fmlls (LENGTH assg) ∧ stamps_ok assg st ∧
  NUM st stv ∧
  ht_TYPE (hw,a,d,bksv) htv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_sstep_arr" (get_ml_prog_state()))
    [lnov; stepv; fmlv; indsv; idv; vimapv; cfgv; assgv; stv; htv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
      ARRAY_OF vimapn_TYPE vimapa ents * ARRAY_OF NUM bksv bksls)
    (POSTve
      (λv.
        SEP_EXISTS fmlv' fmlls' inds' mp' vw' vimapa' ents' id' assgv' assg'
            st' hw' a' d' bksv' bksls'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        ARRAY_OF vimapn_TYPE vimapa' ents' * ARRAY_OF NUM bksv' bksls' *
        &(check_sstep_list step pc.pres pc.ord po pc.obj pc.tcb
            fmlls inds id (mp,vw,ents) vomap assg st (hw,a,d,bksls) =
            SOME (fmlls',inds',(mp',vw',ents'),id',assg',st',
              (hw',a',d',bksls')) ∧
          PAIR_TYPE ($=) (PAIR_TYPE (LIST_TYPE NUM) (PAIR_TYPE VIMAP_TYPE
            (PAIR_TYPE NUM (PAIR_TYPE ($=) (PAIR_TYPE NUM ht_TYPE)))))
            (fmlv',inds',(mp',vw',vimapa'),id',assgv',st',(hw',a',d',bksv')) v))
      (λe.
        SEP_EXISTS fmlv' fmlls' assgv' assg' vimapa' ents' bksv' bksls'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        ARRAY_OF vimapn_TYPE vimapa' ents' * ARRAY_OF NUM bksv' bksls' *
        & (Fail_exn e ∧
          check_sstep_list step pc.pres pc.ord po pc.obj pc.tcb
            fmlls inds id (mp,vw,ents) vomap assg st (hw,a,d,bksls) = NONE)))
Proof
  rw[]>>
  xcf "check_sstep_arr" (get_ml_prog_state ())>>
  rw[check_sstep_list_def]>>
  Cases_on`step`>>fs[NPBC_CHECK_SSTEP_TYPE_def]
  >- (
    xmatch>>
    xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
      ARRAY_OF vimapn_TYPE vimapa ents *
      SEP_EXISTS hw1 a1 d1 bksv1 bksls1. ARRAY_OF NUM bksv1 bksls1 *
      &(ht_lstep fmlls l (hw,a,d,bksls) = (hw1,a1,d1,bksls1) ∧
        ht_TYPE (hw1,a1,d1,bksv1) v)`
    >- (
      Cases_on`l`>>
      fs[NPBC_CHECK_LSTEP_TYPE_def,ht_lstep_def]>>
      xmatch
      >~ [`ht_del`] >- (
        xapp>>xsimpl>>
        qexistsl_tac[
          `ARRAY_OF NUM assgv assg * ARRAY_OF vimapn_TYPE vimapa ents`,
          `l'`,`hw`,`fmlls`,`d`,`bksv`,`bksls`,`a`]>>
        xsimpl>>rw[]>>
        metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
      xvar>>xsimpl>>
      qexists_tac`bksv`>>xsimpl)>>
    xlet_autop>>
    assume_tac BOOL_False_Conv>>
    xlet_auto_spec (SOME (Q.SPECL [`l`,`F`] check_lstep_arr_spec))
    >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])
    >- (xsimpl>>rw[]>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
    qpat_x_assum`PAIR_TYPE _ _ _ _`
      (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
    gvs[]>>
    xmatch>>
    xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
    qpat_x_assum`PAIR_TYPE _ _ _ _`
      (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
    gvs[]>>
    xmatch>>
    rpt xlet_autop>>
    xcon>>xsimpl>>
    gvs[PAIR_TYPE_def]>>
    xsimpl)>>
  xmatch>>
  qpat_x_assum`cfg_TYPE _ _`(strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  xlet_autop>>
  gvs[get_tcb_def]>>
  xlet_autop>>
  gvs[enc_mv_enc]>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  rpt xlet_autop>>
  gvs[get_pres_def,get_ord_def,get_obj_def]>>
  assume_tac BOOL_False_Conv>>
  qmatch_asmsub_rename_tac`NPBC_SLOT_SLOT_TYPE (enc p' pc.tcb 0) fcv`>>
  `fslot_TYPE (enc p' pc.tcb 0) fcv` by simp[fslot_TYPE_def]>>
  xlet_auto_spec (SOME (Q.INST [`b`|->`F`] check_red_arr_spec))
  >- (
    qrefinel [`_`,`ents`,`bksls`]>>
    simp[slot_bound_enc_max_var]>>xsimpl>>
    rw[]
    >- (first_assum (irule_at Any)>>xsimpl)>>
    qmatch_goalsub_rename_tac
      `ARRAY_OF fslot_TYPE ptr1 ls1 * ARRAY_OF NUM ptr2 ls2 *
       ARRAY_OF vimapn_TYPE ptr3 ls3 * ARRAY_OF NUM ptr4 ls4`>>
    qexistsl_tac[`ptr1`,`ls1`,`ptr2`,`ls2`,`ptr3`,`ls3`,`ptr4`,`ls4`]>>
    xsimpl)
  >- (
    xsimpl>>rw[]>>
    qmatch_goalsub_rename_tac
      `ARRAY_OF NUM ptr4 ls4 * ARRAY_OF vimapn_TYPE ptr3 ls3 *
       ARRAY_OF NUM ptr2 ls2 * ARRAY_OF fslot_TYPE ptr1 ls1`>>
    qexistsl_tac[`ptr1`,`ls1`,`ptr2`,`ls2`,`ptr3`,`ls3`,`ptr4`,`ls4`]>>
    xsimpl)>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  `slot_bound (enc p' pc.tcb 0) (max_var (FST p') + 1)` by
    simp[slot_bound_enc_max_var]>>
  xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  gvs[PAIR_TYPE_def]>>
  xsimpl
QED

val _ = register_type ``:cstep ``

val res = cml_trans npbc_checkTheory.trans_subst_def;
val res = cml_trans npbc_checkTheory.build_fml_def;

val res = cml_trans npbc_checkTheory.lookup_core_only_def;
val res = cml_trans_pre "extract_clauses_pre" npbc_checkTheory.extract_clauses_def;

val extract_clauses_pre = Q.prove(
  `∀a b c d e f. extract_clauses_pre a b c d e f`,
  Induct_on`e`>>rw[Once (fetch "-" "extract_clauses_pre_def")]>>
  gvs[el_pre]) |> update_precondition

val res = cml_trans FOLDL;
val res = cml_trans npbc_checkTheory.lookup_lincomb_def;
val res = cml_trans npbc_checkTheory.check_cutting_def;
val res = cml_trans npbc_checkTheory.check_contradiction_fml_def;
val res = cml_trans npbc_checkTheory.insert_fml_def;

val res = cml_trans npbc_checkTheory.rup_pass1_def;
val res = cml_trans (npbc_checkTheory.rup_pass2_def |> REWRITE_RULE [GSYM fmap_update_def]);
val res = cml_trans npbc_checkTheory.update_assg_def;
val res = cml_trans npbc_checkTheory.model_bounding_def;
val res = cml_trans npbc_checkTheory.get_rup_constraint_def;
val res = cml_trans npbc_checkTheory.check_rup_def;
val res = cml_trans npbc_checkTheory.check_lstep_def;
val res = cml_trans npbc_checkTheory.list_insert_fml_def;
val res = cml_trans npbc_checkTheory.check_subproofs_def;

val res = cml_trans insert_distinct_def;
val res = cml_trans check_ws_fast_def;
val res = cml_trans check_ws_eq;
val res = cml_trans
  (npbc_checkTheory.check_transitivity_def |> REWRITE_RULE [MEMBER_INTRO]);

val res = cml_trans npbc_checkTheory.refl_subst_def;
val res = cml_trans npbc_checkTheory.check_reflexivity_def;

val res = cml_trans npbc_checkTheory.check_support_def;

Quote add_cakeml:
  fun check_spec_aux_arr lno aa fml inds id gs vimap assg st ht =
    case gs of [] => (assg, st)
  | (c,(s,(pfs,idopt)))::gs =>
    if check_support aa s then
    (case enc_mv c False of (fc,mv) =>
    case
      check_red_arr lno None None None None False False
        fml inds id fc mv s pfs idopt vimap "" assg st ht of
        (fml',(inds',(vimap',(id',(assg',(st',ht')))))) =>
      (case store_ind_arr fml' fc mv id' inds' assg' st' of
        (fml'',(inds'',(id'',(assg'',st'')))) =>
      check_spec_aux_arr lno aa fml'' inds'' id'' gs vimap' assg'' st''
        ht'))
    else
      raise Fail (format_failure lno ("specification proof in order definition failed."))
End

Theorem check_spec_aux_arr_spec:
  ∀gs gsv fmlls id idv mp vw vimapa ents fmlv indsv vimapv inds
    assg assgv st stv hw a d htv bksv bksls.
  NUM lno lnov ∧
  SPT_TO_VEC_LMAP_TYPE UNIT_TYPE aa aav ∧
  (LIST_TYPE NUM) inds indsv ∧
  NUM id idv ∧
  LIST_TYPE
    (PAIR_TYPE constraint_TYPE
    (PAIR_TYPE subst_raw_TYPE
    (PAIR_TYPE scpfs_TYPE (OPTION_TYPE NUM)))) gs gsv ∧
  VIMAP_TYPE (mp,vw,vimapa) vimapv ∧
  fml_bound fmlls (LENGTH assg) ∧ stamps_ok assg st ∧
  NUM st stv ∧
  ht_TYPE (hw,a,d,bksv) htv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_spec_aux_arr" (get_ml_prog_state()))
    [lnov; aav; fmlv; indsv; idv; gsv; vimapv; assgv; stv; htv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
      ARRAY_OF vimapn_TYPE vimapa ents * ARRAY_OF NUM bksv bksls)
    (POSTve
      (λv.
        SEP_EXISTS fmlv' fmlls' assgv' assg' st' vimapa' ents' bksv' bksls'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        ARRAY_OF vimapn_TYPE vimapa' ents' * ARRAY_OF NUM bksv' bksls' *
        &(check_spec_aux_list aa fmlls inds id gs (mp,vw,ents) assg st
            (hw,a,d,bksls) = SOME (assg',st') ∧
          PAIR_TYPE ($=) NUM (assgv',st') v))
      (λe.
        SEP_EXISTS fmlv' fmlls' assgv' assg' vimapa' ents' bksv' bksls'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        ARRAY_OF vimapn_TYPE vimapa' ents' * ARRAY_OF NUM bksv' bksls' *
        & (Fail_exn e ∧
          check_spec_aux_list aa fmlls inds id gs (mp,vw,ents) assg st
            (hw,a,d,bksls) = NONE)))
Proof
  Induct>>rw[]>>
  xcf "check_spec_aux_arr" (get_ml_prog_state ())
  >- (
    gvs[LIST_TYPE_def]>>
    xmatch>>
    xcon>>xsimpl>>
    simp[check_spec_aux_list_def,PAIR_TYPE_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  `∃c s pfs idopt. h = (c,s,pfs,idopt)` by metis_tac[PAIR]>>
  fs[LIST_TYPE_def]>>
  qpat_x_assum`PAIR_TYPE _ _ (c,s,pfs,idopt) _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  xlet_autop>>
  simp[check_spec_aux_list_def]>>
  reverse xif>>simp[]
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  xlet_autop>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
    ARRAY_OF vimapn_TYPE vimapa ents * ARRAY_OF NUM bksv bksls *
    &PAIR_TYPE NPBC_SLOT_SLOT_TYPE NUM (enc_mv c F) v`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`F`,`c`]>>simp[BOOL_False_Conv])>>
  gvs[enc_mv_enc]>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  rpt xlet_autop>>
  xlet`POSTve
    (λv.
      SEP_EXISTS fmlv' fmlls' inds' mp' vw' vimapa' ents' id' assgv' assg'
          st' hw' a' d' bksv' bksls'.
      ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
      ARRAY_OF vimapn_TYPE vimapa' ents' * ARRAY_OF NUM bksv' bksls' *
      &(check_red_list (NONE:num_set option) (NONE:ord_s option)
          NONE NONE F F fmlls inds id (enc c F 0) (max_var (FST c)) s pfs idopt
          (mp,vw,ents) «» assg st (hw,a,d,bksls) =
          SOME (fmlls',inds',(mp',vw',ents'),id',assg',st',
            (hw',a',d',bksls')) ∧
        PAIR_TYPE ($=) (PAIR_TYPE (LIST_TYPE NUM) (PAIR_TYPE VIMAP_TYPE
          (PAIR_TYPE NUM (PAIR_TYPE ($=) (PAIR_TYPE NUM ht_TYPE)))))
          (fmlv',inds',(mp',vw',vimapa'),id',assgv',st',(hw',a',d',bksv')) v))
    (λe.
      SEP_EXISTS fmlv' fmlls' assgv' assg' vimapa' ents' bksv' bksls'.
      ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
      ARRAY_OF vimapn_TYPE vimapa' ents' * ARRAY_OF NUM bksv' bksls' *
      &(Fail_exn e ∧
        check_red_list (NONE:num_set option) (NONE:ord_s option)
          NONE NONE F F fmlls inds id (enc c F 0) (max_var (FST c)) s pfs idopt
          (mp,vw,ents) «» assg st (hw,a,d,bksls) = NONE))`
  >- (
    xapp>>xsimpl>>
    simp[fslot_TYPE_def,slot_bound_enc_max_var,OPTION_TYPE_def,
      mk_ord_pre_def,BOOL_False_Conv]>>
    metis_tac[])
  >- (
    xsimpl>>rw[]>>simp[]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  simp[]>>
  qpat_x_assum`PAIR_TYPE _ _ (fmlv',_) _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  drule_at (Pos last) fml_bound_check_red_list>>
  impl_tac >- simp[slot_bound_enc_max_var,mk_ord_pre_def]>>
  strip_tac>>
  `slot_bound (enc c F 0) (max_var (FST c) + 1)` by
    simp[slot_bound_enc_max_var]>>
  qmatch_asmsub_rename_tac`NPBC_SLOT_SLOT_TYPE (enc c F 0) fcv`>>
  `fslot_TYPE (enc c F 0) fcv` by simp[fslot_TYPE_def]>>
  xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  qpat_x_assum`PAIR_TYPE _ _ (fmlv'',_) _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  drule_all fml_bound_store_ind>>
  strip_tac>>
  xmatch>>
  qmatch_goalsub_rename_tac`ARRAY_OF vimapn_TYPE vimapa1 _`>>
  xapp>>xsimpl>>
  qexistsl_tac[`emp`,`vw'`,`vimapa1`,`st''`,`mp'`,`inds''`,`id''`,`hw'`,
    `fmlls''`,`ents'`,`d'`,`bksv'`,`bksls'`,`assg''`,`a'`]>>
  simp[PAIR_TYPE_def]>>xsimpl>>
  rw[]>>
  metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM]
QED

val res = cml_trans npbc_checkTheory.mk_as_vec_def;
val res = cml_trans spec_max_var_def;

Quote add_cakeml:
  fun check_spec_arr lno vvs gs assg st =
  (case vvs of (us,(vs,aa)) =>
  let
    val aa = mk_as_vec aa
    val mv = spec_max_var gs 0
    val fml = Array.array 0 Empty
    val vimap = ((0,(ind_lim,0)),(0,Array.array (mv+1) Vnone))
    val ht = (0,(0,(0,Array.arrayEmpty ())))
  in
    case check_spec_aux_arr lno aa fml [] 1 gs vimap assg st ht of
      (assg',st') => (aa,(assg',st'))
  end)
End

Theorem check_spec_arr_spec:
  NUM lno lnov ∧
  PAIR_TYPE (LIST_TYPE NUM)
    (PAIR_TYPE (LIST_TYPE NUM) (LIST_TYPE NUM)) vvs vvsv ∧
  LIST_TYPE
    (PAIR_TYPE constraint_TYPE
    (PAIR_TYPE subst_raw_TYPE
    (PAIR_TYPE scpfs_TYPE (OPTION_TYPE NUM)))) gs gsv ∧
  NUM st stv ∧ stamps_ok assg st
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_spec_arr" (get_ml_prog_state()))
    [lnov; vvsv; gsv; assgv; stv]
    (ARRAY_OF NUM assgv assg)
    (POSTve
      (λv.
        SEP_EXISTS av assgv' assg' st'.
        ARRAY_OF NUM assgv' assg' *
        &(check_spec_list vvs gs assg st = SOME (av,assg',st') ∧
          PAIR_TYPE (SPT_TO_VEC_LMAP_TYPE UNIT_TYPE) (PAIR_TYPE ($=) NUM)
            (av,assgv',st') v))
      (λe.
        SEP_EXISTS assgv' assg'.
        ARRAY_OF NUM assgv' assg' *
        & (Fail_exn e ∧ check_spec_list vvs gs assg st = NONE)))
Proof
  rw[]>>
  xcf "check_spec_arr" (get_ml_prog_state ())>>
  PairCases_on`vvs`>>gvs[PAIR_TYPE_def,check_spec_list_def]>>
  xmatch>>
  xlet_autop>>
  xlet_autop>>
  xlet_autop>>
  xlet`POSTv fmlv. ARRAY_OF fslot_TYPE fmlv [] * ARRAY_OF NUM assgv assg`
  >- (
    xapp_spec (Q.ISPEC`fslot_TYPE` ARRAY_OF_alloc_spec)>>
    qexistsl_tac[`ARRAY_OF NUM assgv assg`,`Empty`,`0`]>>
    xsimpl>>
    simp[fslot_TYPE_def,SLOT_TYPE_def,NUM_def,INT_def])>>
  xlet_autop>>
  xlet_autop>>
  xlet`POSTv vimapa.
    ARRAY_OF fslot_TYPE fmlv [] *
    ARRAY_OF vimapn_TYPE vimapa (REPLICATE (spec_max_var gs 0 + 1) Vnone) *
    ARRAY_OF NUM assgv assg`
  >- (
    xapp_spec (Q.ISPEC`vimapn_TYPE` ARRAY_OF_alloc_spec)>>
    qexistsl_tac[`ARRAY_OF fslot_TYPE fmlv [] * ARRAY_OF NUM assgv assg`,
      `Vnone`,`spec_max_var gs 0 + 1`]>>
    xsimpl>>
    simp[VENT_TYPE_def])>>
  ntac 5 xlet_autop>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_arrayEmpty_spec))
  >- xsimpl>>
  rpt xlet_autop>>
  xlet`POSTve
    (λv.
      SEP_EXISTS assgv' assg' st'.
      ARRAY_OF NUM assgv' assg' *
      &(check_spec_aux_list (mk_as_vec vvs2) [] [] 1 gs
          ((0,ind_lim,0),0,REPLICATE (spec_max_var gs 0 + 1) Vnone) assg st
          ht_empty = SOME (assg',st') ∧
        PAIR_TYPE ($=) NUM (assgv',st') v))
    (λe.
      SEP_EXISTS assgv' assg'.
      ARRAY_OF NUM assgv' assg' *
      &(Fail_exn e ∧
        check_spec_aux_list (mk_as_vec vvs2) [] [] 1 gs
          ((0,ind_lim,0),0,REPLICATE (spec_max_var gs 0 + 1) Vnone) assg st
          ht_empty = NONE))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`emp`,`0`,`vimapa`,`st`,`(0,ind_lim,0)`,`[]`,`0`,`gs`,`[]`,
      `REPLICATE (spec_max_var gs 0 + 1) Vnone`,`0`,`av`,`[]`,`assg`,
      `mk_as_vec vvs2`,`0`,`lno`]>>
    assume_tac (fetch "-" "ind_lim_v_thm")>>
    fs[fml_bound_def,any_el_ALT,LIST_TYPE_def,PAIR_TYPE_def,
      npbc_slotTheory.ht_empty_def,ml_translatorTheory.NUM_def,
      ml_translatorTheory.INT_def,slot_bound_def]>>
    xsimpl>>rw[]>>
    qmatch_goalsub_rename_tac`ARRAY_OF fslot_TYPE _ _ * ARRAY_OF NUM ptr ls`>>
    qexistsl_tac[`ptr`,`ls`]>>xsimpl)
  >- (
    xsimpl>>rw[]>>
    qmatch_goalsub_rename_tac`ARRAY_OF NUM aa al`>>
    qexistsl_tac[`aa`,`al`]>>xsimpl)>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  rpt xlet_autop>>
  xcon>>xsimpl
QED

val res = cml_trans npbc_checkTheory.mk_aord_def;
val res = cml_trans check_good_aord_fast_def;
val res = cml_trans check_good_aord_eq;

Quote add_cakeml:
  fun check_storeorder_arr lno vvs gs f pfst pfsr assg st =
  case check_spec_arr lno vvs gs assg st of (asv,(assg',st')) =>
  let
    val aord = mk_aord vvs f gs in
    if check_good_aord aord
    then
      case check_transitivity aord pfst of
        None =>
          raise Fail (format_failure lno ("transitivity proof in order definition failed."))
      | Some id =>
        if check_reflexivity aord pfsr id then ((aord,asv),(assg',st'))
        else raise Fail (format_failure lno ("reflexivity proof in order definition failed."))
    else
      raise Fail (format_failure lno ("illegal variable usage in order definition."))
  end
End

Theorem check_storeorder_arr_spec:
  NUM lno lnov ∧
  PAIR_TYPE (LIST_TYPE NUM)
    (PAIR_TYPE (LIST_TYPE NUM) (LIST_TYPE NUM)) vvs vvsv ∧
  LIST_TYPE
    (PAIR_TYPE constraint_TYPE
    (PAIR_TYPE subst_raw_TYPE
    (PAIR_TYPE scpfs_TYPE (OPTION_TYPE NUM)))) gs gsv ∧
  LIST_TYPE constraint_TYPE f fv ∧
  PAIR_TYPE (LIST_TYPE NUM)
      (PAIR_TYPE (LIST_TYPE NUM) (PAIR_TYPE (LIST_TYPE NUM) pfs_TYPE)) pfst pfstv ∧
  pfs_TYPE pfsr pfsrv ∧
  NUM st stv ∧ stamps_ok assg st
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_storeorder_arr" (get_ml_prog_state()))
    [lnov; vvsv; gsv; fv; pfstv; pfsrv; assgv; stv]
    (ARRAY_OF NUM assgv assg)
    (POSTve
      (λv.
        SEP_EXISTS aord assgv' assg' st'.
        ARRAY_OF NUM assgv' assg' *
        &(check_storeorder vvs gs f pfst pfsr assg st =
            SOME (aord,assg',st') ∧
          PAIR_TYPE
            (PAIR_TYPE
              (PAIR_TYPE (LIST_TYPE constraint_TYPE)
               (PAIR_TYPE (LIST_TYPE constraint_TYPE)
                  (PAIR_TYPE (LIST_TYPE NUM)
                     (PAIR_TYPE (LIST_TYPE NUM) (LIST_TYPE NUM)))))
              (SPT_TO_VEC_LMAP_TYPE UNIT_TYPE))
            (PAIR_TYPE ($=) NUM)
            (aord,assgv',st') v))
      (λe.
        SEP_EXISTS assgv' assg'.
        ARRAY_OF NUM assgv' assg' *
        & (Fail_exn e ∧ check_storeorder vvs gs f pfst pfsr assg st = NONE)))
Proof
  rw[]>>
  xcf "check_storeorder_arr" (get_ml_prog_state ())>>
  xlet_autop
  >- (
    xsimpl>>rw[]>>simp[check_storeorder_def]>>
    qmatch_goalsub_rename_tac`ARRAY_OF NUM aa al`>>
    qexistsl_tac[`aa`,`al`]>>xsimpl)>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  rpt xlet_autop>>
  simp[check_storeorder_def]>>
  reverse xif
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    qexistsl_tac[`assgv'`,`assg'`]>>
    simp[Fail_exn_def]>>xsimpl>>metis_tac[])>>
  xlet_autop>>
  TOP_CASE_TAC>>gvs[OPTION_TYPE_def]>>xmatch
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    qexistsl_tac[`assgv'`,`assg'`]>>
    simp[Fail_exn_def]>>xsimpl>>metis_tac[])>>
  xlet_autop>>
  reverse xif
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    qexistsl_tac[`assgv'`,`assg'`]>>
    simp[Fail_exn_def]>>xsimpl>>metis_tac[])>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  gvs[PAIR_TYPE_def]
QED

val res = cml_trans npbcTheory.b2n_def;
val res = cml_trans_pre "eval_lit_pre" npbcTheory.eval_lit_def;

val eval_lit_pre = Q.prove(
  `eval_lit_pre x y z`,
  EVAL_TAC>>
  Cases_on`x z`>>simp[b2n_def]
  ) |> update_precondition

Theorem eval_term_compute:
  eval_term w (c,v) =
  if w v
  then
    if c < 0 then 0 else Num c
  else
    if c < 0 then Num (-c) else 0
Proof
  rw[]>>
  intLib.ARITH_TAC
QED

val res = cml_trans_pre "eval_term_pre" eval_term_compute;

val eval_term_pre = Q.prove(
  `eval_term_pre x yz`,
  EVAL_TAC>>
  rw[]>>
  intLib.ARITH_TAC
  ) |> update_precondition

Theorem eval_obj_compute:
  eval_obj fopt w =
  case fopt of NONE => 0
  | SOME (f,c:int) =>
    FOLDL (λn cv. &(eval_term w cv) + n) c f
Proof
  Cases_on`fopt`>>simp[eval_obj_def]>>
  `?f c. x = (f,c)` by metis_tac[PAIR]>>
  simp[]>>
  qid_spec_tac`c`>>
  pop_assum kall_tac>>
  Induct_on`f`>>rw[]>>
  first_x_assum (fn th => DEP_REWRITE_TAC[GSYM th])>>
  intLib.ARITH_TAC
QED

val res = cml_trans eval_obj_compute;
val res = cml_trans npbc_checkTheory.opt_lt_def;

val res = cml_trans vec_lookup_d_def;
val res = cml_trans cube_assg_def;

(* A translated function applied to one argument, whatever its result type *)
Theorem Arrow_app_one:
  (a --> b) f fv ⇒
  ∀x xv. a x xv ⇒
  app (p:'ffi ffi_proj) fv [xv] emp (POSTv v. &b (f x) v)
Proof
  rw[app_def]>>
  metis_tac[Arrow_IMP_app_basic]
QED

val res = cml_trans npbc_checkTheory.model_improving_def;

val res = cml_trans npbc_checkTheory.neg_dom_subst_def;
val res = cml_trans dom_subgoals_list_def;

val res = cml_trans_pre "cube_scan_pre" cube_scan_def;
val res = cml_trans_pre "cube_slot_pre" cube_slot_def;
val res = cml_trans hint_lit_def;

Theorem cube_scan_pre[local]:
  ∀cv cs vs len p r.
  len ≤ length cs ∧ len ≤ length vs ⇒
  cube_scan_pre cv cs vs len p r
Proof
  ho_match_mp_tac cube_scan_ind>>
  rw[]>>
  simp[Once (fetch "-" "cube_scan_pre_def")]>>
  gvs[smallnum_add_vec_def,index_in_bounds_int]
QED

Theorem cube_slot_pre:
  wf_slot s ⇒ cube_slot_pre cv s
Proof
  Cases_on`s`>>
  rw[fetch "-" "cube_slot_pre_def",wf_slot_def]>>
  irule cube_scan_pre>>
  simp[]
QED

Definition every_cube_slot_def:
  (every_cube_slot cv [] ⇔ T) ∧
  (every_cube_slot cv (s::ss) ⇔ cube_slot cv s ∧ every_cube_slot cv ss)
End

Theorem every_cube_slot_EVERY:
  ∀ss. every_cube_slot cv ss ⇔ EVERY (cube_slot cv) ss
Proof
  Induct>>rw[every_cube_slot_def]
QED

val res = cml_trans_pre "every_cube_slot_pre" every_cube_slot_def;

Theorem every_cube_slot_pre:
  ∀ss. EVERY wf_slot ss ⇒ every_cube_slot_pre cv ss
Proof
  Induct>>
  rw[]>>
  simp[Once (fetch "-" "every_cube_slot_pre_def"),cube_slot_pre]
QED

val res = cml_trans_pre "check_obj_slots_pre"
  (check_obj_slots_def |> REWRITE_RULE[GSYM every_cube_slot_EVERY]);

(* The failure messages of the objective and solution checks *)
Definition obj_fail_string_def:
  obj_fail_string =
  concat [«supplied assignment has conflicting literals, did not satisfy »;
    «constraints or did not improve objective»]
End

Definition sol_fail_string_def:
  sol_fail_string =
  concat [«supplied solution cube has conflicting assignments or does not »;
    «satisfy constraints»]
End

val res = cml_trans obj_fail_string_def;
val res = cml_trans sol_fail_string_def;

(* The check of the slot at i against the cube vector cv when the slot is
  core, as slot_hint cv: the slot's hint is updated in place; it fails with
  msg; false when the slot is empty *)
Quote add_cakeml:
  fun cube_slot_arr lno msg cv fml i =
  case Array.lookup fml Empty i of
    Empty => False
  | Stored cs vs d mc sm b h =>
    ((if b andalso d > 0 then
      if (if h > 0 then
            let val v = h - 1 in
              v < Vector.length cv andalso Unsafe.vsub cv v = 1
            end
          else
            h < 0 andalso
            (let val v = ~1 - h in
              Vector.length cv <= v orelse Unsafe.vsub cv v = 0
            end))
      then ()
      else
        let
          val len = Vector.length cs
          val p = cube_scan cv cs vs len 0 d
        in
          if Unsafe.Arith.ltWitness p len cs then
            let val c = Unsafe.vsub cs p in
              if d <= c orelse c <= 0 - d then
                Unsafe.update fml i
                  (Stored cs vs d mc sm b (hint_lit c (Unsafe.vsub vs p)))
              else ()
            end
          else raise Fail (format_failure lno msg)
        end
    else ());
    True)
End

Theorem cube_slot_arr_spec:
  NUM lno lnov ∧ STRING_TYPE msg msgv ∧ VECTOR_TYPE NUM cv cvv ∧ NUM i iv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "cube_slot_arr" (get_ml_prog_state()))
    [lnov; msgv; cvv; fmlv; iv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTve
      (λv. SEP_EXISTS fmlls'. ARRAY_OF fslot_TYPE fmlv fmlls' *
        &(hint_ids (slot_hint cv) fmlls [i] = SOME fmlls' ∧
          BOOL (any_el i fmlls Empty ≠ Empty) v))
      (λe. ARRAY_OF fslot_TYPE fmlv fmlls *
        &(Fail_exn e ∧ hint_ids (slot_hint cv) fmlls [i] = NONE)))
Proof
  rw[]>>
  xcf "cube_slot_arr" (get_ml_prog_state ())>>
  rpt xlet_autop>>
  xlet_auto_spec (SOME fslot_lookup_spec)
  >- (
    qexistsl_tac[`emp`,`fmlls`]>>
    xsimpl)>>
  Cases_on`any_el i fmlls Empty`>>
  gvs[fslot_TYPE_def,SLOT_TYPE_def]
  >- (
    xmatch>>
    xcon>>
    simp[hint_ids_def]>>
    xsimpl)>>
  qmatch_asmsub_rename_tac`any_el i fmlls Empty = Stored cs vs d mc sm b h`>>
  `i < LENGTH fmlls` by (CCONTR_TAC>>gvs[any_el_ALT])>>
  `LUPDATE (Stored cs vs d mc sm b h) i fmlls = fmlls` by (
    gvs[any_el_ALT]>>
    metis_tac[LUPDATE_SAME])>>
  simp[hint_ids_def]>>
  xmatch>>
  xlet`POSTv bv. ARRAY_OF fslot_TYPE fmlv fmlls *
    &BOOL (b ∧ 0 < (d:int)) bv`
  >- (
    xlog>>xsimpl>>
    rw[]>>gvs[]>>
    xapp>>xsimpl>>
    simp[intLib.COOPER_PROVE``0 < d ⇔ d > 0:int``]>>
    metis_tac[])>>
  xlet`POSTve
    (λu. SEP_EXISTS fmlls'. ARRAY_OF fslot_TYPE fmlv fmlls' *
      &((case slot_hint cv (Stored cs vs d mc sm b h) of
          NONE => NONE
        | SOME s' => SOME (LUPDATE s' i fmlls)) = SOME fmlls'))
    (λe. ARRAY_OF fslot_TYPE fmlv fmlls *
      &(Fail_exn e ∧ slot_hint cv (Stored cs vs d mc sm b h) = NONE))`
  >- (
    reverse xif
    >- (
      `slot_hint cv (Stored cs vs d mc sm b h) =
        SOME (Stored cs vs d mc sm b h)` by (
        Cases_on`b`>>
        gvs[slot_hint_def,integerTheory.INT_NOT_LT])>>
      xcon>>xsimpl)>>
    xlet_autop>>
    xlet`POSTv bv. ARRAY_OF fslot_TYPE fmlv fmlls *
      &BOOL (hint_true cv (h:int)) bv`
    >- (
      simp[hint_true_def,vec_lookup_d_def]>>
      xif
      >- (
        xlet`POSTv vv. ARRAY_OF fslot_TYPE fmlv fmlls * &NUM (Num (h - 1)) vv`
        >- (
          xapp>>xsimpl>>
          qexists_tac`h`>>
          `&Num ((h:int) - 1) = h - 1` by (
            simp[integerTheory.INT_OF_NUM]>>
            qpat_x_assum`(h:int) > 0` mp_tac>>
            rpt (pop_assum kall_tac)>>
            intLib.COOPER_TAC)>>
          simp[NUM_def])>>
        xlet_autop>>
        xlet`POSTv bv. ARRAY_OF fslot_TYPE fmlv fmlls *
          &BOOL (Num (h - 1) < length cv) bv`
        >- (
          xapp>>xsimpl>>
          qexistsl_tac[`&length cv`,`&Num ((h:int) - 1)`]>>
          gvs[NUM_def])>>
        `0 < (h:int)` by fs[integerTheory.int_gt]>>
        xlog>>xsimpl>>
        reverse (rw[])
        >- gvs[]>>
        xlet_auto
        >- (xsimpl>>gvs[UnsafeProgTheory.vsub_pre_def])>>
        xapp_spec (mlbasicsProgTheory.eq_v_thm |>
          INST_TYPE [alpha |-> ``:num``])>>
        xsimpl>>
        first_x_assum (irule_at Any)>>
        qexists_tac`1`>>
        simp[EqualityType_NUM_BOOL,NUM_def,INT_def])>>
      `¬(0 < (h:int))` by fs[integerTheory.int_gt]>>
      simp[]>>
      xlet_autop>>
      xlog>>xsimpl>>
      reverse IF_CASES_TAC
      >- gvs[]>>
      xlet`POSTv vv. ARRAY_OF fslot_TYPE fmlv fmlls * &NUM (Num (-1 - h)) vv`
      >- (
        xapp>>xsimpl>>
        qexists_tac`h`>>
        `&Num (-1 - (h:int)) = -1 - h` by (
          simp[integerTheory.INT_OF_NUM]>>
          qpat_x_assum`(h:int) < 0` mp_tac>>
          rpt (pop_assum kall_tac)>>
          intLib.COOPER_TAC)>>
        simp[NUM_def])>>
      xlet_autop>>
      xlet`POSTv bv. ARRAY_OF fslot_TYPE fmlv fmlls *
        &BOOL (length cv ≤ Num (-1 - h)) bv`
      >- (
        xapp>>xsimpl>>
        qexistsl_tac[`&Num (-1 - (h:int))`,`&length cv`]>>
        gvs[NUM_def])>>
      xlog>>xsimpl>>
      rw[]
      >- gvs[]>>
      xlet_auto
      >- (xsimpl>>gvs[UnsafeProgTheory.vsub_pre_def])>>
      xapp_spec (mlbasicsProgTheory.eq_v_thm |>
        INST_TYPE [alpha |-> ``:num``])>>
      xsimpl>>
      first_x_assum (irule_at Any)>>
      qexists_tac`0`>>
      simp[EqualityType_NUM_BOOL,NUM_def,INT_def])>>
    xif
    >- (
      gvs[slot_hint_def]>>
      xcon>>xsimpl)>>
    `length vs = length cs` by fs[wf_slot_def]>>
    simp[slot_hint_def]>>
    xlet_autop>>
    xlet`POSTv pv. ARRAY_OF fslot_TYPE fmlv fmlls *
      &NUM (cube_scan cv cs vs (length cs) 0 d) pv`
    >- (
      xapp>>xsimpl>>
      qexistsl_tac[`length cs`,`cv`,`cs`,`vs`,`d`]>>
      simp[cube_scan_pre])>>
    `¬((d:int) ≤ 0)` by fs[integerTheory.INT_NOT_LE]>>
    `cube_scan cv cs vs (length cs) 0 d ≤ length cs` by simp[cube_scan_le]>>
    simp[]>>
    xlet_auto_spec (SOME num_lt_vec_spec)
    >- (xsimpl>>simp[])>>
    xif
    >- (
      `∀c. d ≤ ABS c ⇔ d ≤ c ∨ c ≤ 0 - d` by (
        qpat_x_assum`0 < (d:int)` mp_tac>>
        rpt (pop_assum kall_tac)>>
        intLib.COOPER_TAC)>>
      simp[]>>
      xlet_auto
      >- (xsimpl>>gvs[UnsafeProgTheory.vsub_pre_def])>>
      xlet_autop>>
      xlet`POSTv bv. ARRAY_OF fslot_TYPE fmlv fmlls *
        &BOOL (d ≤ sub cs (cube_scan cv cs vs (length cs) 0 d) ∨
          sub cs (cube_scan cv cs vs (length cs) 0 d) ≤ 0 - d) bv`
      >- (
        xlog>>xsimpl>>
        rw[]
        >- gvs[]>>
        xlet`POSTv nd. ARRAY_OF fslot_TYPE fmlv fmlls * &INT (-d) nd`
        >- (
          xapp>>xsimpl>>
          qexists_tac`d`>>
          simp[])>>
        xapp>>xsimpl>>
        qexistsl_tac[`-d`,`sub cs (cube_scan cv cs vs (length cs) 0 d)`]>>
        simp[])>>
      xif
      >- (
        simp[set_hint_slot_def]>>
        xlet_auto
        >- (xsimpl>>gvs[UnsafeProgTheory.vsub_pre_def])>>
        rpt xlet_autop>>
        xapp_spec (Q.ISPEC`fslot_TYPE` ARRAY_OF_unsafe_update_spec)>>
        xsimpl>>
        qmatch_goalsub_abbrev_tac`fmlls❲i ↦ s'❳`>>
        qexistsl_tac[`emp`,`fmlls`,`s'`,`i`]>>
        `wf_slot s'` by fs[Abbr`s'`,wf_slot_def]>>
        simp[fslot_TYPE_def,Abbr`s'`,SLOT_TYPE_def]>>
        xsimpl)>>
      xcon>>xsimpl)>>
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    metis_tac[])
  >- (
    xsimpl>>
    simp[])>>
  xcon>>xsimpl
QED

(* The objective check visits the index once and returns it without the IDs
  of deleted constraints *)
(* TMC *)
Quote add_cakeml:
  fun cube_inds_arr lno cv fml inds =
  case inds of [] => []
  | (i::is) =>
    if cube_slot_arr lno obj_fail_string cv fml i
    then i :: cube_inds_arr lno cv fml is
    else cube_inds_arr lno cv fml is
End

Theorem cube_inds_arr_spec:
  ∀inds indsv fmlls.
  NUM lno lnov ∧
  VECTOR_TYPE NUM cv cvv ∧
  LIST_TYPE NUM inds indsv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "cube_inds_arr" (get_ml_prog_state()))
    [lnov; cvv; fmlv; indsv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTve
      (λv. SEP_EXISTS fmlls'. ARRAY_OF fslot_TYPE fmlv fmlls' *
        &(hint_ids (slot_hint cv) fmlls inds = SOME fmlls' ∧
          LIST_TYPE NUM (reindex fmlls inds) v))
      (λe. SEP_EXISTS fmlls'. ARRAY_OF fslot_TYPE fmlv fmlls' *
        &(Fail_exn e ∧ hint_ids (slot_hint cv) fmlls inds = NONE)))
Proof
  Induct
  >- (
    rw[]>>
    xcf "cube_inds_arr" (get_ml_prog_state ())>>
    fs[LIST_TYPE_def]>>
    xmatch>>
    xcon>>xsimpl>>
    simp[hint_ids_def,reindex_def,LIST_TYPE_def]>>xsimpl)>>
  qx_gen_tac`j`>>
  rw[]>>
  xcf "cube_inds_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def]>>
  xmatch>>
  xlet`POSTve
    (λv. SEP_EXISTS fmlls1. ARRAY_OF fslot_TYPE fmlv fmlls1 *
      &(hint_ids (slot_hint cv) fmlls [j] = SOME fmlls1 ∧
        BOOL (any_el j fmlls Empty ≠ Empty) v))
    (λe. ARRAY_OF fslot_TYPE fmlv fmlls *
      &(Fail_exn e ∧ hint_ids (slot_hint cv) fmlls [j] = NONE))`
  >- (
    xapp_spec cube_slot_arr_spec>>
    metis_tac[fetch "-" "obj_fail_string_v_thm"])
  >- (
    xsimpl>>rw[]>>
    qexists_tac`fmlls`>>
    ONCE_REWRITE_TAC[hint_ids_CONS]>>simp[]>>
    xsimpl)>>
  `reindex fmlls1 inds = reindex fmlls inds` by
    metis_tac[reindex_hint_ids]>>
  xif
  >- (
    xlet`POSTve
      (λv. SEP_EXISTS fmlls'. ARRAY_OF fslot_TYPE fmlv fmlls' *
        &(hint_ids (slot_hint cv) fmlls1 inds = SOME fmlls' ∧
          LIST_TYPE NUM (reindex fmlls inds) v))
      (λe. SEP_EXISTS fmlls'. ARRAY_OF fslot_TYPE fmlv fmlls' *
        &(Fail_exn e ∧
          hint_ids (slot_hint cv) fmlls1 inds = NONE))`
    >- (
      xapp>>xsimpl>>
      qexistsl_tac[`emp`,`fmlls1`]>>
      xsimpl>>rw[]>>gvs[]>>xsimpl>>
      qexists_tac`x`>>xsimpl)
    >- (
      xsimpl>>rw[]>>
      qexists_tac`x`>>
      ONCE_REWRITE_TAC[hint_ids_CONS]>>simp[]>>
      xsimpl)>>
    `hint_ids (slot_hint cv) fmlls (j::inds) = SOME fmlls'` by
      simp[Once hint_ids_CONS]>>
    xcon>>xsimpl>>
    simp[reindex_def,LIST_TYPE_def])>>
  xapp>>xsimpl>>
  qexistsl_tac[`emp`,`fmlls1`]>>
  xsimpl>>
  ONCE_REWRITE_TAC[hint_ids_CONS]>>
  simp[reindex_def]>>
  rw[]
  >- xsimpl>>
  qexists_tac`x`>>xsimpl
QED

(* Checks the slots at the IDs is, as hint_ids (slot_hint cv) *)
Quote add_cakeml:
  fun cube_ids_arr lno cv fml is =
  case is of [] => ()
  | (i::is) =>
    (cube_slot_arr lno sol_fail_string cv fml i;
     cube_ids_arr lno cv fml is)
End

Theorem cube_ids_arr_spec:
  ∀is isv fmlls.
  NUM lno lnov ∧
  VECTOR_TYPE NUM cv cvv ∧
  LIST_TYPE NUM is isv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "cube_ids_arr" (get_ml_prog_state()))
    [lnov; cvv; fmlv; isv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTve
      (λv. SEP_EXISTS fmlls'. ARRAY_OF fslot_TYPE fmlv fmlls' *
        &(hint_ids (slot_hint cv) fmlls is = SOME fmlls' ∧ UNIT_TYPE () v))
      (λe. SEP_EXISTS fmlls'. ARRAY_OF fslot_TYPE fmlv fmlls' *
        &(Fail_exn e ∧ hint_ids (slot_hint cv) fmlls is = NONE)))
Proof
  Induct
  >- (
    rw[]>>
    xcf "cube_ids_arr" (get_ml_prog_state ())>>
    fs[LIST_TYPE_def]>>
    xmatch>>
    xcon>>xsimpl>>
    simp[hint_ids_def]>>
    xsimpl)>>
  qx_gen_tac`j`>>
  rw[]>>
  xcf "cube_ids_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def]>>
  xmatch>>
  xlet`POSTve
    (λv. SEP_EXISTS fmlls1. ARRAY_OF fslot_TYPE fmlv fmlls1 *
      &(hint_ids (slot_hint cv) fmlls [j] = SOME fmlls1))
    (λe. ARRAY_OF fslot_TYPE fmlv fmlls *
      &(Fail_exn e ∧ hint_ids (slot_hint cv) fmlls [j] = NONE))`
  >- (
    xapp_spec cube_slot_arr_spec>>
    qexistsl_tac[`emp`,`j`,`fmlls`,`cv`]>>
    xsimpl>>
    qexistsl_tac[`lno`,`sol_fail_string`]>>
    simp[fetch "-" "sol_fail_string_v_thm"])
  >- (
    xsimpl>>rw[]>>
    qexists_tac`fmlls`>>
    ONCE_REWRITE_TAC[hint_ids_CONS]>>simp[]>>
    xsimpl)>>
  xapp>>xsimpl>>
  qexistsl_tac[`emp`,`fmlls1`]>>
  xsimpl>>
  ONCE_REWRITE_TAC[hint_ids_CONS]>>
  rw[]
  >- xsimpl>>
  qexists_tac`x`>>xsimpl
QED

(* Checks the slots at the IDs of each list in turn, as
  hint_idss (slot_hint cv) *)
Quote add_cakeml:
  fun cube_idss_arr lno cv fml ls =
  case ls of [] => ()
  | (l::ls) =>
    (cube_ids_arr lno cv fml l;
     cube_idss_arr lno cv fml ls)
End

Theorem cube_idss_arr_spec:
  ∀ls lsv fmlls.
  NUM lno lnov ∧
  VECTOR_TYPE NUM cv cvv ∧
  LIST_TYPE (LIST_TYPE NUM) ls lsv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "cube_idss_arr" (get_ml_prog_state()))
    [lnov; cvv; fmlv; lsv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTve
      (λv. SEP_EXISTS fmlls'. ARRAY_OF fslot_TYPE fmlv fmlls' *
        &(hint_idss (slot_hint cv) fmlls ls = SOME fmlls' ∧ UNIT_TYPE () v))
      (λe. SEP_EXISTS fmlls'. ARRAY_OF fslot_TYPE fmlv fmlls' *
        &(Fail_exn e ∧ hint_idss (slot_hint cv) fmlls ls = NONE)))
Proof
  Induct
  >- (
    rw[]>>
    xcf "cube_idss_arr" (get_ml_prog_state ())>>
    fs[LIST_TYPE_def]>>
    xmatch>>
    xcon>>xsimpl>>
    simp[hint_idss_def]>>
    xsimpl)>>
  rw[]>>
  xcf "cube_idss_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def]>>
  xmatch>>
  xlet`POSTve
    (λv. SEP_EXISTS fmlls1. ARRAY_OF fslot_TYPE fmlv fmlls1 *
      &(hint_ids (slot_hint cv) fmlls h = SOME fmlls1))
    (λe. SEP_EXISTS fmlls1. ARRAY_OF fslot_TYPE fmlv fmlls1 *
      &(Fail_exn e ∧ hint_ids (slot_hint cv) fmlls h = NONE))`
  >- (
    xapp_spec cube_ids_arr_spec>>
    xsimpl>>
    qexistsl_tac[`emp`,`h`,`fmlls`,`cv`,`lno`]>>
    xsimpl>>
    rw[]>>
    qexists_tac`x`>>xsimpl)
  >- (
    xsimpl>>rw[]>>
    qexists_tac`x`>>
    simp[hint_idss_def]>>
    xsimpl)>>
  xapp>>xsimpl>>
  qexistsl_tac[`emp`,`fmlls1`]>>
  xsimpl>>
  simp[hint_idss_def]>>
  rw[]
  >- xsimpl>>
  qexists_tac`x`>>xsimpl
QED

val res = cml_trans cube_max_var_def;

(* cube_free, cube_pos and the test of the negative literals of mk_cube,
  on the array arr, which holds an entry for every variable of wm and fl *)
Quote add_cakeml:
  fun cube_free_arr fl arr k =
  case fl of [] => k
  | (v::fs) =>
    if Unsafe.sub arr v = 0 then
      (Unsafe.update arr v 2; cube_free_arr fs arr (k+1))
    else cube_free_arr fs arr k
End

Theorem cube_free_arr_spec:
  ∀fl flv arrls k kv.
  LIST_TYPE NUM fl flv ∧ NUM k kv ∧
  EVERY (λv. v < LENGTH arrls) fl
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "cube_free_arr" (get_ml_prog_state()))
    [flv; arrv; kv]
    (ARRAY_OF NUM arrv arrls)
    (POSTv v. ARRAY_OF NUM arrv (FST (cube_free fl arrls k)) *
      &NUM (SND (cube_free fl arrls k)) v)
Proof
  Induct
  >- (
    rw[]>>
    xcf "cube_free_arr" (get_ml_prog_state ())>>
    fs[LIST_TYPE_def,cube_free_def]>>
    xmatch>>
    xvar>>xsimpl)>>
  qx_gen_tac`u`>>
  rw[]>>
  xcf "cube_free_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def]>>
  xmatch>>
  xlet`POSTv xv. ARRAY_OF NUM arrv arrls * &NUM (EL u arrls) xv`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_unsafe_sub_spec)>>
    qexistsl_tac[`emp`,`arrls`,`u`]>>
    xsimpl)>>
  xlet_autop>>
  simp[cube_free_def]>>
  xif
  >- (
    xlet`POSTv uv. ARRAY_OF NUM arrv (LUPDATE 2 u arrls)`
    >- (
      xapp_spec (Q.ISPEC`NUM` ARRAY_OF_unsafe_update_spec)>>
      qexistsl_tac[`emp`,`arrls`,`2`,`u`]>>
      xsimpl>>
      simp[NUM_def,INT_def])>>
    xlet_autop>>
    xapp>>xsimpl)>>
  xapp>>xsimpl
QED

Quote add_cakeml:
  fun cube_pos_arr wm arr =
  case wm of [] => True
  | ((v,b)::wm) =>
    if b then
      let val x = Unsafe.sub arr v in
        if x = 0 then (Unsafe.update arr v 1; cube_pos_arr wm arr)
        else if x = 1 then cube_pos_arr wm arr
        else False
      end
    else cube_pos_arr wm arr
End

Theorem cube_pos_arr_spec:
  ∀wm wmv arrls.
  LIST_TYPE (PAIR_TYPE NUM BOOL) wm wmv ∧
  EVERY (λ(v,b). v < LENGTH arrls) wm
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "cube_pos_arr" (get_ml_prog_state()))
    [wmv; arrv]
    (ARRAY_OF NUM arrv arrls)
    (POSTv v. SEP_EXISTS arrls'. ARRAY_OF NUM arrv arrls' *
      &(BOOL (IS_SOME (cube_pos wm arrls)) v ∧
        ∀r. cube_pos wm arrls = SOME r ⇒ arrls' = r))
Proof
  Induct
  >- (
    rw[]>>
    xcf "cube_pos_arr" (get_ml_prog_state ())>>
    fs[LIST_TYPE_def]>>
    xmatch>>
    xcon>>xsimpl>>
    simp[cube_pos_def,BOOL_True_Conv]>>
    xsimpl)>>
  qx_gen_tac`vb`>>
  rw[]>>
  xcf "cube_pos_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def]>>
  namedCases_on`vb`["v b"]>>
  fs[PAIR_TYPE_def]>>
  xmatch>>
  simp[cube_pos_def]>>
  reverse xif
  >- (xapp>>xsimpl)>>
  xlet`POSTv xv. ARRAY_OF NUM arrv arrls * &NUM (EL v arrls) xv`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_unsafe_sub_spec)>>
    qexistsl_tac[`emp`,`arrls`,`v`]>>
    xsimpl)>>
  xlet_autop>>
  xif
  >- (
    xlet`POSTv uv. ARRAY_OF NUM arrv (LUPDATE 1 v arrls)`
    >- (
      xapp_spec (Q.ISPEC`NUM` ARRAY_OF_unsafe_update_spec)>>
      qexistsl_tac[`emp`,`arrls`,`1`,`v`]>>
      xsimpl>>
      simp[NUM_def,INT_def])>>
    xapp>>xsimpl)>>
  xlet_autop>>
  xif
  >- (xapp>>xsimpl)>>
  xcon>>xsimpl>>
  qexists_tac`arrls`>>
  simp[BOOL_False_Conv]>>xsimpl
QED

Quote add_cakeml:
  fun cube_neg_arr wm arr =
  case wm of [] => True
  | ((v,b)::wm) =>
    if b orelse Unsafe.sub arr v = 0 then cube_neg_arr wm arr
    else False
End

Theorem cube_neg_arr_spec:
  ∀wm wmv.
  LIST_TYPE (PAIR_TYPE NUM BOOL) wm wmv ∧
  EVERY (λ(v,b). v < LENGTH arrls) wm
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "cube_neg_arr" (get_ml_prog_state()))
    [wmv; arrv]
    (ARRAY_OF NUM arrv arrls)
    (POSTv v. ARRAY_OF NUM arrv arrls *
      &BOOL (EVERY (λ(v,b). b ∨ EL v arrls = 0) wm) v)
Proof
  Induct
  >- (
    rw[]>>
    xcf "cube_neg_arr" (get_ml_prog_state ())>>
    fs[LIST_TYPE_def]>>
    xmatch>>
    xcon>>xsimpl)>>
  qx_gen_tac`vb`>>
  rw[]>>
  xcf "cube_neg_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def]>>
  namedCases_on`vb`["v b"]>>
  fs[PAIR_TYPE_def]>>
  xmatch>>
  xlet`POSTv bv. ARRAY_OF NUM arrv arrls * &BOOL (b ∨ EL v arrls = 0) bv`
  >- (
    xlog>>xsimpl>>
    rw[]>>gvs[]>>
    xlet`POSTv xv. ARRAY_OF NUM arrv arrls * &NUM (EL v arrls) xv`
    >- (
      xapp_spec (Q.ISPEC`NUM` ARRAY_OF_unsafe_sub_spec)>>
      qexistsl_tac[`emp`,`arrls`,`v`]>>
      xsimpl)>>
    xapp_spec (mlbasicsProgTheory.eq_v_thm |>
      INST_TYPE [alpha |-> ``:num``])>>
    xsimpl>>
    first_x_assum (irule_at Any)>>
    qexists_tac`0`>>
    simp[EqualityType_NUM_BOOL,NUM_def,INT_def])>>
  xif
  >- (xapp>>xsimpl)>>
  xcon>>xsimpl
QED

(* mk_cube, built in a zeroed array *)
Quote add_cakeml:
  fun mk_cube_arr wm fl =
  let
    val n = cube_max_var wm fl 0 + 1
    val arr = Array.array n 0
    val k = cube_free_arr fl arr 0
  in
    if cube_pos_arr wm arr andalso cube_neg_arr wm arr then
      Some (Array.subvector arr 0 n, k)
    else None
  end
End

Theorem mk_cube_arr_spec:
  LIST_TYPE (PAIR_TYPE NUM BOOL) wm wmv ∧
  LIST_TYPE NUM fl flv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "mk_cube_arr" (get_ml_prog_state()))
    [wmv; flv]
    emp
    (POSTv v. &OPTION_TYPE (PAIR_TYPE (VECTOR_TYPE NUM) NUM) (mk_cube wm fl) v)
Proof
  rw[]>>
  xcf "mk_cube_arr" (get_ml_prog_state ())>>
  simp[mk_cube_def]>>
  qabbrev_tac`n = cube_max_var wm fl 0 + 1`>>
  `EVERY (λ(v,b). v < n) wm ∧ EVERY (λv. v < n) fl` by (
    simp[Abbr`n`,EVERY_MEM,FORALL_PROD]>>
    metis_tac[cube_max_var_le,DECIDE``x ≤ y ⇒ x < y + 1n``])>>
  rpt xlet_autop>>
  xlet`POSTv av. ARRAY_OF NUM av (REPLICATE n 0)`
  >- (
    xapp_spec (Q.ISPEC`NUM` ARRAY_OF_alloc_spec)>>
    gvs[markerTheory.Abbrev_def,NUM_def,INT_def])>>
  xlet`POSTv kv. ARRAY_OF NUM av (FST (cube_free fl (REPLICATE n 0) 0)) *
    &NUM (SND (cube_free fl (REPLICATE n 0) 0)) kv`
  >- (
    xapp_spec cube_free_arr_spec>>
    simp[NUM_def,INT_def])>>
  namedCases_on`cube_free fl (REPLICATE n 0) 0`["arr k"]>>
  drule cube_free_thm>>
  simp[]>>
  strip_tac>>
  xlet`POSTv bv. SEP_EXISTS arrls. ARRAY_OF NUM av arrls *
    &(BOOL (IS_SOME (cube_pos wm arr)) bv ∧
      ∀r. cube_pos wm arr = SOME r ⇒ arrls = r)`
  >- (
    xapp_spec cube_pos_arr_spec>>
    xsimpl>>
    simp[])>>
  Cases_on`cube_pos wm arr`>>gvs[]
  >- (
    xlet`POSTv bv3. ARRAY_OF NUM av arrls * &BOOL F bv3`
    >- (xlog>>xsimpl)>>
    xif>>
    qexists_tac`F`>>
    simp[]>>
    xcon>>xsimpl>>
    simp[OPTION_TYPE_def])>>
  rename1`cube_pos wm arr = SOME r`>>
  drule cube_pos_thm>>
  simp[]>>
  strip_tac>>
  xlet`POSTv bv3. ARRAY_OF NUM av r *
    &BOOL (EVERY (λ(v,b). b ∨ EL v r = 0) wm) bv3`
  >- (
    xlog>>xsimpl>>
    xapp_spec cube_neg_arr_spec>>
    xsimpl>>
    simp[])>>
  xif
  >- (
    xlet`POSTv vv. ARRAY_OF NUM av r * &VECTOR_TYPE NUM (Vector r) vv`
    >- (
      xapp_spec (Q.ISPEC`NUM` ARRAY_OF_subvector_spec)>>
      qexistsl_tac[`emp`,`r`,`0`,`LENGTH r`]>>
      xsimpl>>
      metis_tac[TAKE_LENGTH_ID])>>
    xlet_autop>>
    xcon>>xsimpl>>
    gvs[OPTION_TYPE_def,PAIR_TYPE_def])>>
  xcon>>xsimpl>>
  simp[OPTION_TYPE_def]
QED

Quote add_cakeml:
  fun check_obj_core_arr lno obj wm fml inds bopt =
  case mk_cube_arr wm [] of
    None => None
  | Some (cv,k) =>
    let
      val new = eval_obj obj (cube_assg cv)
      val inds' = cube_inds_arr lno cv fml inds
    in
      case bopt of
        None => Some (new, inds')
      | Some b => if b = new then Some (new, inds') else None
    end
End

Theorem check_obj_core_arr_spec:
  NUM lno lnov ∧
  obj_TYPE obj objv ∧
  LIST_TYPE (PAIR_TYPE NUM BOOL) wm wmv ∧
  LIST_TYPE NUM inds indsv ∧
  OPTION_TYPE INT bopt boptv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_obj_core_arr" (get_ml_prog_state()))
    [lnov; objv; wmv; fmlv; indsv; boptv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTve
      (λv. SEP_EXISTS fmlls'. ARRAY_OF fslot_TYPE fmlv fmlls' *
        &(OPTION_TYPE (PAIR_TYPE INT (LIST_TYPE NUM))
          (OPTION_MAP (λ(n,f). (n, reindex fmlls inds))
            (check_obj_core obj wm fmlls inds bopt)) v ∧
          ∀n f. check_obj_core obj wm fmlls inds bopt = SOME (n,f) ⇒
            fmlls' = f))
      (λe. SEP_EXISTS fmlls'. ARRAY_OF fslot_TYPE fmlv fmlls' *
        &(Fail_exn e ∧ check_obj_core obj wm fmlls inds bopt = NONE)))
Proof
  rw[]>>
  xcf "check_obj_core_arr" (get_ml_prog_state ())>>
  simp[check_obj_core_def]>>
  xlet`POSTv lv. ARRAY_OF fslot_TYPE fmlv fmlls * &LIST_TYPE NUM [] lv`
  >- (
    xcon>>xsimpl>>
    simp[LIST_TYPE_def])>>
  xlet`POSTv ov. ARRAY_OF fslot_TYPE fmlv fmlls *
    &OPTION_TYPE (PAIR_TYPE (VECTOR_TYPE NUM) NUM) (mk_cube wm []) ov`
  >- (
    xapp_spec mk_cube_arr_spec>>
    xsimpl>>
    metis_tac[])>>
  namedCases_on`mk_cube wm []`["","cvk"]
  >- (
    gvs[OPTION_TYPE_def]>>
    xmatch>>
    xcon>>xsimpl>>
    simp[OPTION_TYPE_def]>>
    qexists_tac`fmlls`>>xsimpl)>>
  namedCases_on`cvk`["cv k"]>>
  gvs[OPTION_TYPE_def,PAIR_TYPE_def]>>
  xmatch>>
  xlet`POSTv w. ARRAY_OF fslot_TYPE fmlv fmlls *
    &(NUM --> BOOL) (cube_assg cv) w`
  >- (
    xapp_spec (MATCH_MP Arrow_app_one (fetch "-" "cube_assg_v_thm"))>>
    xsimpl>>
    metis_tac[])>>
  xlet_autop>>
  xlet`POSTve
    (λv. SEP_EXISTS fmlls'. ARRAY_OF fslot_TYPE fmlv fmlls' *
      &(hint_ids (slot_hint cv) fmlls inds = SOME fmlls' ∧
        LIST_TYPE NUM (reindex fmlls inds) v))
    (λe. SEP_EXISTS fmlls'. ARRAY_OF fslot_TYPE fmlv fmlls' *
      &(Fail_exn e ∧ hint_ids (slot_hint cv) fmlls inds = NONE))`
  >- (
    xapp>>xsimpl>>
    metis_tac[])
  >- (
    xsimpl>>rw[]>>
    qexists_tac`x`>>xsimpl)>>
  Cases_on`bopt`>>gvs[OPTION_TYPE_def]>>
  xmatch
  >- (
    rpt xlet_autop>>
    xcon>>xsimpl>>
    simp[OPTION_TYPE_def,PAIR_TYPE_def])>>
  xlet_autop>>
  xif
  >- (
    rpt xlet_autop>>
    xcon>>xsimpl>>
    simp[OPTION_TYPE_def,PAIR_TYPE_def])>>
  xcon>>xsimpl>>
  simp[OPTION_TYPE_def]>>
  qexists_tac`fmlls'`>>xsimpl
QED

val res = cml_trans lost_lits_def;
val res = cml_trans cube_pend_def;
val res = cml_trans cube_transfer_def;
val res = cml_trans cube_core_from_def;

Quote add_cakeml:
  fun cube_range_arr lno cv fml i id =
  if id <= i then ()
  else
    (cube_slot_arr lno sol_fail_string cv fml i;
     cube_range_arr lno cv fml (i+1) id)
End

Theorem cube_range_arr_spec:
  ∀i iv fmlls.
  NUM lno lnov ∧
  VECTOR_TYPE NUM cv cvv ∧
  NUM i iv ∧ NUM id idv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "cube_range_arr" (get_ml_prog_state()))
    [lnov; cvv; fmlv; iv; idv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTve
      (λv. SEP_EXISTS fmlls'. ARRAY_OF fslot_TYPE fmlv fmlls' *
        &(UNIT_TYPE () v ∧
          hint_ids (slot_hint cv) fmlls
            (MAP ($+ i) (COUNT_LIST (id - i))) = SOME fmlls'))
      (λe. SEP_EXISTS fmlls'. ARRAY_OF fslot_TYPE fmlv fmlls' *
        &(Fail_exn e ∧
          hint_ids (slot_hint cv) fmlls
            (MAP ($+ i) (COUNT_LIST (id - i))) = NONE)))
Proof
  completeInduct_on`id - i`>>
  rw[]>>
  xcf "cube_range_arr" (get_ml_prog_state ())>>
  xlet_autop>>
  xif
  >- (
    xcon>>xsimpl>>
    `id - i = 0` by decide_tac>>
    simp[hint_ids_def,COUNT_LIST_def]>>xsimpl)>>
  `MAP ($+ i) (COUNT_LIST (id - i)) =
    i :: MAP ($+ (i + 1)) (COUNT_LIST (id - (i + 1)))` by (
    rw[count_list_sub1,MAP_MAP_o,combinTheory.o_DEF]>>
    `id - i - 1 = id - (i + 1)` by decide_tac>>
    simp[MAP_EQ_f])>>
  pop_assum SUBST1_TAC>>
  xlet`POSTve
    (λv. SEP_EXISTS fmlls1. ARRAY_OF fslot_TYPE fmlv fmlls1 *
      &(hint_ids (slot_hint cv) fmlls [i] = SOME fmlls1 ∧
        BOOL (any_el i fmlls Empty ≠ Empty) v))
    (λe. ARRAY_OF fslot_TYPE fmlv fmlls *
      &(Fail_exn e ∧ hint_ids (slot_hint cv) fmlls [i] = NONE))`
  >- (
    xapp_spec cube_slot_arr_spec>>
    metis_tac[fetch "-" "sol_fail_string_v_thm"])
  >- (
    xsimpl>>rw[]>>
    qexists_tac`fmlls`>>
    ONCE_REWRITE_TAC[hint_ids_CONS]>>simp[]>>
    xsimpl)>>
  xlet_autop>>
  first_x_assum (qspec_then`id - (i + 1)` mp_tac)>>
  simp[]>>
  disch_then (qspecl_then[`id`,`i + 1`] mp_tac)>>
  simp[]>>
  strip_tac>>
  xapp>>xsimpl>>
  qexistsl_tac[`emp`,`fmlls1`]>>
  xsimpl>>
  ONCE_REWRITE_TAC[hint_ids_CONS]>>
  rw[]
  >- xsimpl>>
  qexists_tac`x`>>xsimpl
QED

Quote add_cakeml:
  fun check_sol_cube_arr lno wm fl fml vimap id cc =
  case mk_cube_arr wm fl of
    None => None
  | Some (cv,k) =>
    case cc of (pcv,(sw,pend)) =>
    let
      val s =
        if sw = 0 then []
        else
          let
            val lp = Vector.length pcv
            val lc = Vector.length cv
          in
            lost_lits pcv cv 0 (if lp < lc then lc else lp)
          end
    in
      case get_set_lists_arr fml s (fill_vimap_arr fml id vimap) of
        (ls,vimap') =>
        (cube_idss_arr lno cv fml ls;
         cube_ids_arr lno cv fml pend;
         cube_range_arr lno cv fml sw id;
         Some (cv, (k, (vimap', (cv, (id, []))))))
    end
End

Theorem check_sol_cube_arr_spec:
  NUM lno lnov ∧
  LIST_TYPE (PAIR_TYPE NUM BOOL) wm wmv ∧
  LIST_TYPE NUM fl flv ∧
  VIMAP_TYPE (mp,vw,vimapa) vimapv ∧
  NUM id idv ∧
  cube_cache_TYPE cc ccv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_sol_cube_arr" (get_ml_prog_state()))
    [lnov; wmv; flv; fmlv; vimapv; idv; ccv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF vimapn_TYPE vimapa ents)
    (POSTve
      (λv. SEP_EXISTS fmlls' vimapa' ents'.
        ARRAY_OF fslot_TYPE fmlv fmlls' * ARRAY_OF vimapn_TYPE vimapa' ents' *
        &(OPTION_TYPE (PAIR_TYPE (VECTOR_TYPE NUM) (PAIR_TYPE NUM
            (PAIR_TYPE VIMAP_TYPE cube_cache_TYPE)))
          (OPTION_MAP
            (λ(cv,k,f,(mp',vw',es),cc'). (cv,k,(mp',vw',vimapa'),cc'))
            (check_sol_cube wm fl fmlls (mp,vw,ents) id cc)) v ∧
          ∀cv k f mp' vw' es cc'.
            check_sol_cube wm fl fmlls (mp,vw,ents) id cc =
              SOME (cv,k,f,(mp',vw',es),cc') ⇒
            fmlls' = f ∧ ents' = es))
      (λe. SEP_EXISTS fmlls' vimapa' ents'.
        ARRAY_OF fslot_TYPE fmlv fmlls' * ARRAY_OF vimapn_TYPE vimapa' ents' *
        &(Fail_exn e ∧
          check_sol_cube wm fl fmlls (mp,vw,ents) id cc = NONE)))
Proof
  PairCases_on`cc`>>
  rw[]>>
  rename1`cube_cache_TYPE (pcv,sw,pend) _`>>
  xcf "check_sol_cube_arr" (get_ml_prog_state ())>>
  xlet_autop>>
  simp[check_sol_cube_def]>>
  namedCases_on`mk_cube wm fl`["","cvk"]>>
  fs[OPTION_TYPE_def]
  >- (
    xmatch>>
    xcon>>xsimpl>>
    qexistsl_tac[`fmlls`,`vimapa`,`ents`]>>
    xsimpl)>>
  namedCases_on`cvk`["cv k"]>>
  qpat_x_assum`PAIR_TYPE _ _ (cv,k) _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  qpat_x_assum`cube_cache_TYPE _ _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  rveq>>
  xmatch>>
  xmatch>>
  qmatch_goalsub_abbrev_tac`get_set_lists fmlls s`>>
  xlet_autop>>
  xlet`POSTv sv. ARRAY_OF fslot_TYPE fmlv fmlls *
    ARRAY_OF vimapn_TYPE vimapa ents * &subst_raw_TYPE s sv`
  >- (
    xif
    >- (
      xcon>>xsimpl>>
      simp[Abbr`s`,LIST_TYPE_def])>>
    rpt xlet_autop>>
    xlet`POSTv mv. ARRAY_OF fslot_TYPE fmlv fmlls *
      ARRAY_OF vimapn_TYPE vimapa ents *
      &NUM (MAX (length pcv) (length cv)) mv`
    >- (
      xif>>xvar>>xsimpl>>
      simp[MAX_DEF])>>
    xapp>>xsimpl>>
    metis_tac[])>>
  xlet`POSTv v. SEP_EXISTS mp1 vw1 vimapa1 ents1.
    ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF vimapn_TYPE vimapa1 ents1 *
    &(fill_vimap fmlls id (mp,vw,ents) = (mp1,vw1,ents1) ∧
      VIMAP_TYPE (mp1,vw1,vimapa1) v)`
  >- (xapp>>xsimpl)>>
  xlet`POSTv v. SEP_EXISTS ls mp2 vw2 vimapa2 ents2.
    ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF vimapn_TYPE vimapa2 ents2 *
    &(get_set_lists fmlls s (mp1,vw1,ents1) = (ls,(mp2,vw2,ents2)) ∧
      PAIR_TYPE (LIST_TYPE (LIST_TYPE NUM)) VIMAP_TYPE
        (ls,(mp2,vw2,vimapa2)) v)`
  >- (xapp>>xsimpl)>>
  qpat_x_assum`fill_vimap _ _ _ = _` (fn th => simp[th])>>
  qpat_x_assum`get_set_lists _ _ _ = _` (fn th => simp[th])>>
  qpat_x_assum`PAIR_TYPE _ _ (ls,_) _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  rename1`ARRAY_OF vimapn_TYPE va ents2`>>
  xmatch>>
  xlet`POSTve
    (λv. SEP_EXISTS fml1.
      ARRAY_OF fslot_TYPE fmlv fml1 * ARRAY_OF vimapn_TYPE va ents2 *
      &(hint_idss (slot_hint cv) fmlls ls = SOME fml1))
    (λe. SEP_EXISTS fml1.
      ARRAY_OF fslot_TYPE fmlv fml1 * ARRAY_OF vimapn_TYPE va ents2 *
      &(Fail_exn e ∧ hint_idss (slot_hint cv) fmlls ls = NONE))`
  >- (
    xapp_spec cube_idss_arr_spec>>
    xsimpl>>
    qexistsl_tac[`ARRAY_OF vimapn_TYPE va ents2`,`ls`,`fmlls`,`cv`,`lno`]>>
    xsimpl>>
    rw[]>>
    qexists_tac`x`>>
    xsimpl)
  >- (
    xsimpl>>
    rw[]>>
    qexistsl_tac[`x`,`va`,`ents2`]>>
    xsimpl)>>
  xlet`POSTve
    (λv. SEP_EXISTS fml2.
      ARRAY_OF fslot_TYPE fmlv fml2 * ARRAY_OF vimapn_TYPE va ents2 *
      &(hint_ids (slot_hint cv) fml1 pend = SOME fml2))
    (λe. SEP_EXISTS fml2.
      ARRAY_OF fslot_TYPE fmlv fml2 * ARRAY_OF vimapn_TYPE va ents2 *
      &(Fail_exn e ∧ hint_ids (slot_hint cv) fml1 pend = NONE))`
  >- (
    xapp_spec cube_ids_arr_spec>>
    xsimpl>>
    qexistsl_tac[`ARRAY_OF vimapn_TYPE va ents2`,`pend`,`fml1`,`cv`,`lno`]>>
    xsimpl>>
    rw[]>>
    qexists_tac`x`>>
    xsimpl)
  >- (
    xsimpl>>
    rw[]>>
    qexistsl_tac[`x`,`va`,`ents2`]>>
    xsimpl)>>
  xlet`POSTve
    (λv. SEP_EXISTS fml3.
      ARRAY_OF fslot_TYPE fmlv fml3 * ARRAY_OF vimapn_TYPE va ents2 *
      &(hint_ids (slot_hint cv) fml2
          (MAP ($+ sw) (COUNT_LIST (id − sw))) = SOME fml3))
    (λe. SEP_EXISTS fml3.
      ARRAY_OF fslot_TYPE fmlv fml3 * ARRAY_OF vimapn_TYPE va ents2 *
      &(Fail_exn e ∧ hint_ids (slot_hint cv) fml2
          (MAP ($+ sw) (COUNT_LIST (id − sw))) = NONE))`
  >- (
    xapp_spec cube_range_arr_spec>>
    xsimpl>>
    qexistsl_tac[`ARRAY_OF vimapn_TYPE va ents2`,`id`,`sw`,`fml2`,`cv`,`lno`]>>
    xsimpl>>
    rw[]>>
    qexists_tac`x`>>
    xsimpl)
  >- (
    xsimpl>>
    rw[]>>
    qexistsl_tac[`x`,`va`,`ents2`]>>
    xsimpl)>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  qexists_tac`va`>>
  simp[OPTION_TYPE_def,PAIR_TYPE_def,LIST_TYPE_def]>>
  xsimpl
QED

val res = cml_trans npbc_checkTheory.find_scope_1_def;

val res = cml_trans npbc_checkTheory.update_bound_def;
val res = cml_trans npbc_checkTheory.update_dbound_def;

Quote add_cakeml:
  fun core_from_inds_arr lno fml is =
  case is of [] => fml
  | (i::is) =>
    (case Array.lookup fml Empty i of
      Empty => raise Fail (format_failure lno
        "core transfer given invalid ids")
    | Stored cs vs d mc sm b h =>
      if b then core_from_inds_arr lno fml is
      else
        core_from_inds_arr lno
          (Array.updateResize fml Empty i (Stored cs vs d mc sm True h)) is)
End

Theorem core_from_inds_arr_spec:
  ∀inds indsv fmlv fmlls.
  NUM lno lnov ∧
  LIST_TYPE NUM inds indsv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "core_from_inds_arr" (get_ml_prog_state()))
    [lnov; fmlv; indsv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTve
      (λv.
        SEP_EXISTS fmlls'.
        ARRAY_OF fslot_TYPE v fmlls' *
        &(core_from_inds fmlls inds = SOME fmlls'))
      (λe.
        SEP_EXISTS fmlv' fmlls'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' *
        & (Fail_exn e ∧
         core_from_inds fmlls inds = NONE)))
Proof
  simp[GSYM core_from_inds_skip_eq]>>
  Induct>>
  rw[]>>
  xcf "core_from_inds_arr" (get_ml_prog_state ())>>
  simp[core_from_inds_skip_def]>>
  fs[LIST_TYPE_def]>>xmatch
  >- (xcon>>xsimpl)>>
  rpt xlet_autop>>
  xlet_auto_spec (SOME fslot_lookup_spec)
  >- (qrefinel [`_`,`fmlls`]>>xsimpl)>>
  Cases_on`any_el h fmlls Empty`>>gvs[fslot_TYPE_def,SLOT_TYPE_def]
  >- (
    xmatch>>
    rpt xlet_autop>>
    xraise>>xsimpl>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM,Fail_exn_def])>>
  xmatch>>
  simp[core_slot_def]>>
  xif
  >- (xapp>>xsimpl)>>
  xlet_autop>>
  xlet_autop>>
  xlet_autop>>
  qmatch_goalsub_abbrev_tac`update_resize fmlls Empty e h`>>
  xlet`POSTv av. ARRAY_OF fslot_TYPE av (update_resize fmlls Empty e h)`
  >- (
    xapp_spec (Q.ISPEC`fslot_TYPE` ARRAY_OF_updateResize_spec)>>
    gvs[Abbr`e`,set_core_slot_def,fslot_TYPE_def,SLOT_TYPE_def]>>
    qpat_x_assum`wf_slot _` mp_tac>>
    simp[wf_slot_def,BOOL_True_Conv,BOOL_False_Conv])>>
  xapp>>xsimpl
QED

Quote add_cakeml:
  fun core_from_range_arr fml w id =
    if w < id andalso w < Array.length fml then
      ((case Unsafe.sub fml w of
        Empty => ()
      | Stored cs vs d mc sm b h =>
        if b then ()
        else Unsafe.update fml w (Stored cs vs d mc sm True h));
      core_from_range_arr fml (w + 1) id)
    else ()
End

Theorem core_from_range_arr_spec:
  ∀fmlls w id wv.
  NUM w wv ∧
  NUM id idv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "core_from_range_arr" (get_ml_prog_state()))
    [fmlv; wv; idv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTv resv.
      &UNIT_TYPE () resv *
      ARRAY_OF fslot_TYPE fmlv (core_from_range fmlls w id))
Proof
  ho_match_mp_tac core_from_range_ind>>
  rw[]>>
  xcf "core_from_range_arr" (get_ml_prog_state ())>>
  xlet_autop>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls *
    &BOOL (w < id ∧ w < LENGTH fmlls) v`
  >- (
    xlog>>xsimpl>>
    rw[]
    >- (
      xlet_auto_spec (SOME (Q.ISPEC`fslot_TYPE` ARRAY_OF_length_spec))
      >- xsimpl>>
      xapp>>xsimpl>>
      qexistsl_tac[`&LENGTH fmlls`,`&w`]>>
      gvs[NUM_def])>>
    gvs[])>>
  simp[Once core_from_range_def]>>
  reverse xif
  >- (xcon>>xsimpl)>>
  xlet_auto_spec (SOME (Q.ISPEC`fslot_TYPE` ARRAY_OF_unsafe_sub_spec))
  >- xsimpl>>
  `any_el w fmlls Empty = EL w fmlls` by simp[any_el_ALT]>>
  namedCases_on`EL w fmlls`["","cs vs d mc sm b h"]>>
  gvs[fslot_TYPE_def,SLOT_TYPE_def,core_slot_def]
  >- (
    xlet`POSTv u. ARRAY_OF fslot_TYPE fmlv fmlls * &UNIT_TYPE () u`
    >- (xmatch>>xcon>>xsimpl)>>
    xlet_autop>>
    xapp>>xsimpl)>>
  Cases_on`b`>>gvs[]
  >- (
    xlet`POSTv u. ARRAY_OF fslot_TYPE fmlv fmlls * &UNIT_TYPE () u`
    >- (
      xmatch>>xif>>
      qexists_tac`T`>>simp[]>>
      xcon>>xsimpl)>>
    xlet_autop>>
    xapp>>xsimpl)>>
  xlet`POSTv u. &UNIT_TYPE () u *
    ARRAY_OF fslot_TYPE fmlv
      (update_resize fmlls Empty (Stored cs vs d mc sm T h) w)`
  >- (
    xmatch>>xif>>
    qexists_tac`F`>>simp[]>>
    rpt xlet_autop>>
    simp[update_resize_def]>>
    xapp_spec (Q.ISPEC`fslot_TYPE` ARRAY_OF_unsafe_update_spec)>>
    xsimpl>>
    simp[fslot_TYPE_def,SLOT_TYPE_def]>>
    qpat_x_assum`wf_slot _` mp_tac>>
    simp[wf_slot_def,BOOL_True_Conv,BOOL_False_Conv])>>
  gvs[set_core_slot_def]>>
  xlet_autop>>
  xapp>>xsimpl
QED

Quote add_cakeml:
  fun all_core_ok_arr fml ls =
  case ls of
    [] => True
  | (i::is) =>
  case Array.lookup fml Empty i of
    Empty => all_core_ok_arr fml is
  | Stored cs vs d mc sm b' h =>
      if b' then all_core_ok_arr fml is
      else False

  fun all_core_arr fml ls =
    if all_core_ok_arr fml ls then Some (reindex_arr fml ls) else None
End

Theorem all_core_ok_arr_spec:
  ∀inds indsv fmlls fmlv.
  (LIST_TYPE NUM) inds indsv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "all_core_ok_arr" (get_ml_prog_state()))
    [fmlv; indsv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTv v.
      ARRAY_OF fslot_TYPE fmlv fmlls *
      &(BOOL
        (EVERY (λi.
          any_el i fmlls Empty = Empty ∨
          core_slot (any_el i fmlls Empty)) inds) v))
Proof
  Induct>>
  rw[]>>
  xcf"all_core_ok_arr"(get_ml_prog_state ())>>
  fs[LIST_TYPE_def]
  >- (
    xmatch>>
    xcon>>xsimpl)>>
  xmatch>>
  xlet_auto>- (xcon>>xsimpl)>>
  xlet_auto_spec (SOME fslot_lookup_spec)
  >- (qrefinel [`_`,`fmlls`]>>xsimpl)>>
  Cases_on`any_el h fmlls Empty`>>
  gvs[fslot_TYPE_def,SLOT_TYPE_def,core_slot_def]
  >- (
    xmatch>>
    xapp>>simp[])>>
  xmatch>>
  xif
  >- (
    xapp>>xsimpl)>>
  xcon>>xsimpl
QED

Theorem all_core_arr_spec:
  ∀inds indsv fmlls fmlv.
  (LIST_TYPE NUM) inds indsv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "all_core_arr" (get_ml_prog_state()))
    [fmlv; indsv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTv v.
      ARRAY_OF fslot_TYPE fmlv fmlls *
      &(OPTION_TYPE (LIST_TYPE NUM)
        (all_core_list fmlls inds) v))
Proof
  rw[]>>
  xcf"all_core_arr"(get_ml_prog_state ())>>
  xlet_auto>>
  simp[all_core_list_def]>>
  xif
  >- (
    xlet_auto>>
    xcon>>xsimpl>>
    simp[OPTION_TYPE_def])>>
  xcon>>xsimpl>>
  simp[OPTION_TYPE_def]
QED

val res = cml_trans npbc_checkTheory.change_obj_subgoals_def;
val res = cml_trans emp_vec_def;
val res = cml_trans do_change_check_def;
val res = cml_trans npbc_checkTheory.add_obj_def;
val res = cml_trans npbc_checkTheory.mk_diff_obj_def;
val res = cml_trans npbc_checkTheory.mk_tar_obj_def;

Quote add_cakeml:
  fun check_change_obj_arr lno b fml id obj fc' pfs assg st =
  case obj of None =>
    raise Fail (format_failure lno ("no objective to change"))
  | Some fc =>
    let
    val csubs = change_obj_subgoals (mk_tar_obj b fc) fc'
    val bb = True
    val cpfs = extract_clauses_arr lno emp_vec bb fml
      (Vector.fromList csubs) pfs in
    case check_subproofs_arr lno cpfs bb fml id id assg st of
       (fml', (id', (assg', st'))) =>
      let val u = rollback_arr fml' id id' in
        if do_change_check pfs csubs then
          (fml',(mk_diff_obj b fc fc', (id', (assg', st'))))
       else raise Fail (format_failure lno ("objective change subproofs did not cover all subgoals. Expected: #[1-2]"))
       end
    end
End

Theorem check_change_obj_arr_spec:
  NUM lno lnov ∧
  BOOL b bv ∧
  NUM id idv ∧
  obj_TYPE obj objv ∧
  (PAIR_TYPE (LIST_TYPE (PAIR_TYPE INT NUM)) INT) fc fcv ∧
  pfs_TYPE pfs pfsv ∧
  fml_bound fmlls (LENGTH assg) ∧ stamps_ok assg st ∧
  NUM st stv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_change_obj_arr" (get_ml_prog_state()))
    [lnov; bv; fmlv; idv; objv; fcv; pfsv; assgv; stv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg)
    (POSTve
      (λv.
        SEP_EXISTS fmlv' fmlls' fc' id' assgv' assg' st'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        &(check_change_obj_list b fmlls id obj fc pfs assg st =
            SOME (fmlls',fc',id',assg',st') ∧
          PAIR_TYPE ($=)
            (PAIR_TYPE (PAIR_TYPE (LIST_TYPE (PAIR_TYPE INT NUM)) INT)
            (PAIR_TYPE NUM (PAIR_TYPE ($=) NUM)))
            (fmlv',fc',id',assgv',st') v))
      (λe.
        SEP_EXISTS fmlv' fmlls' assgv' assg'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        & (Fail_exn e ∧
          check_change_obj_list b fmlls id obj fc pfs assg st = NONE)))
Proof
  rw[]>>
  xcf "check_change_obj_arr" (get_ml_prog_state ())>>
  simp[check_change_obj_list_def]>>
  namedCases_on`obj`["","ofc"]>>fs[OPTION_TYPE_def]>>
  xmatch
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM,Fail_exn_def])>>
  rpt xlet_autop>>
  xlet`POSTve
    (λv.
      ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
      &(case extract_clauses_list emp_vec T fmlls
          (change_obj_subgoals (mk_tar_obj b ofc) fc) pfs of
          NONE => F
        | SOME res => check_subproof_TYPE res v))
    (λe.
      ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
      &(Fail_exn e ∧
        extract_clauses_list emp_vec T fmlls
          (change_obj_subgoals (mk_tar_obj b ofc) fc) pfs = NONE))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`ARRAY_OF NUM assgv assg`,`emp_vec`,
      `change_obj_subgoals (mk_tar_obj b ofc) fc`,`pfs`,`fmlls`,`T`,`lno`]>>
    simp[fetch "-" "emp_vec_v_thm"]>>
    xsimpl>>
    EVAL_TAC)
  >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  Cases_on`extract_clauses_list emp_vec T fmlls
    (change_obj_subgoals (mk_tar_obj b ofc) fc) pfs`>>gvs[]>>
  assume_tac BOOL_True_Conv>>
  xlet_auto
  >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])
  >- (xsimpl>>rw[]>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  rpt xlet_autop>>
  xif
  >- (
    rpt xlet_autop>>
    xcon>>xsimpl>>
    simp[PAIR_TYPE_def]>>
    xsimpl)>>
  rpt xlet_autop>>
  xraise>>xsimpl>>
  qexistsl_tac[`fmlv'`,`rollback fmlls' id id'`,`assgv'`,`assg'`]>>
  simp[Fail_exn_def]>>
  xsimpl>>
  metis_tac[]
QED


val res = cml_trans npbc_checkTheory.add_lit_def;
val res = cml_trans npbc_checkTheory.v_iff_npbc_def;
val res = cml_trans npbc_checkTheory.change_pres_subgoals_def;
val res = cml_trans npbc_checkTheory.pres_only_def;
val res = cml_trans npbc_checkTheory.update_pres_def;

Quote add_cakeml:
  fun check_change_pres_arr lno b fml id pres v c pfs assg st =
  case pres of None =>
    raise Fail (format_failure lno ("no projection set to change"))
  | Some pres =>
    if pres_only c pres v then
    let
    val csubs = change_pres_subgoals v c
    val bb = True
    val cpfs = extract_clauses_arr lno emp_vec bb fml
      (Vector.fromList csubs) pfs in
    case check_subproofs_arr lno cpfs bb fml id id assg st of
       (fml', (id', (assg', st'))) =>
      let val u = rollback_arr fml' id id' in
        if do_change_check pfs csubs then
          (fml',(update_pres b v pres, (id', (assg', st'))))
       else raise Fail (format_failure lno ("projection set change subproofs did not cover all subgoals. Expected: #[1-2]"))
       end
    end
    else raise Fail (format_failure lno ("defining constraint must mention only variables in the projection set (less variable itself)"))
End

Theorem check_change_pres_arr_spec:
  NUM lno lnov ∧
  BOOL b bv ∧
  NUM id idv ∧
  pres_TYPE pres presv ∧
  NUM vx vxv ∧
  constraint_TYPE c cv ∧
  pfs_TYPE pfs pfsv ∧
  fml_bound fmlls (LENGTH assg) ∧ stamps_ok assg st ∧
  NUM st stv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_change_pres_arr" (get_ml_prog_state()))
    [lnov; bv; fmlv; idv; presv; vxv; cv; pfsv; assgv; stv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg)
    (POSTve
      (λv.
        SEP_EXISTS fmlv' fmlls' pres' id' assgv' assg' st'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        &(check_change_pres_list b fmlls id pres vx c pfs assg st =
            SOME (fmlls',pres',id',assg',st') ∧
          PAIR_TYPE ($=) (PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE)
            (PAIR_TYPE NUM (PAIR_TYPE ($=) NUM)))
            (fmlv',pres',id',assgv',st') v))
      (λe.
        SEP_EXISTS fmlv' fmlls' assgv' assg'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        & (Fail_exn e ∧
          check_change_pres_list b fmlls id pres vx c pfs assg st = NONE)))
Proof
  rw[]>>
  xcf "check_change_pres_arr" (get_ml_prog_state ())>>
  simp[check_change_pres_list_def]>>
  namedCases_on`pres`["","pr"]>>fs[OPTION_TYPE_def]>>
  xmatch
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM,Fail_exn_def])>>
  xlet_autop>>
  reverse xif
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM,Fail_exn_def])>>
  rpt xlet_autop>>
  xlet`POSTve
    (λv.
      ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
      &(case extract_clauses_list emp_vec T fmlls
          (change_pres_subgoals vx c) pfs of
          NONE => F
        | SOME res => check_subproof_TYPE res v))
    (λe.
      ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
      &(Fail_exn e ∧
        extract_clauses_list emp_vec T fmlls
          (change_pres_subgoals vx c) pfs = NONE))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`ARRAY_OF NUM assgv assg`,`emp_vec`,
      `change_pres_subgoals vx c`,`pfs`,`fmlls`,`T`,`lno`]>>
    simp[fetch "-" "emp_vec_v_thm"]>>
    xsimpl>>
    EVAL_TAC)
  >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  Cases_on`extract_clauses_list emp_vec T fmlls
    (change_pres_subgoals vx c) pfs`>>gvs[]>>
  assume_tac BOOL_True_Conv>>
  xlet_auto
  >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])
  >- (xsimpl>>rw[]>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  rpt xlet_autop>>
  xif
  >- (
    rpt xlet_autop>>
    xcon>>xsimpl>>
    simp[PAIR_TYPE_def]>>
    xsimpl)>>
  rpt xlet_autop>>
  xraise>>xsimpl>>
  qexistsl_tac[`fmlv'`,`rollback fmlls' id id'`,`assgv'`,`assg'`]>>
  simp[Fail_exn_def]>>
  xsimpl>>
  metis_tac[]
QED

Definition get_orders_def:
  get_orders pc = pc.orders
End

val res = cml_trans get_orders_def;

Definition get_chk_def:
  get_chk pc = pc.chk
End

val res = cml_trans get_chk_def;

Definition get_bound_def:
  get_bound pc = pc.bound
End

val res = cml_trans get_bound_def;

Definition get_dbound_def:
  get_dbound pc = pc.dbound
End

val res = cml_trans get_dbound_def;

Definition set_ord_def:
  set_ord pc ord' = pc with ord := ord'
End

val res = cml_trans set_ord_def;

Definition check_tcb_idopt_pc_def:
  check_tcb_idopt_pc pc idopt =
  check_tcb_idopt pc.tcb idopt
End

val res = cml_trans npbc_checkTheory.check_tcb_idopt_def;
val res = cml_trans check_tcb_idopt_pc_def;

Definition check_tcb_ord_def:
  check_tcb_ord pc ⇔
    ¬pc.tcb ∧
    case pc.ord of NONE => T | SOME _ => F
End

val res = cml_trans check_tcb_ord_def;

Definition set_chk_def:
  set_chk pc chk' = pc with chk := chk'
End

val res = cml_trans set_chk_def;

Definition set_tcb_def:
  set_tcb pc tcb' = pc with tcb := tcb'
End

val res = cml_trans set_tcb_def;

Definition set_orders_def:
  set_orders pc orders' = pc with orders := orders'
End

val res = cml_trans set_orders_def;

Definition obj_update_def:
  obj_update pc bound' dbound' =
    pc with
          <| bound := bound';
             dbound := dbound' |>
End

val res = cml_trans obj_update_def;

Definition change_obj_update_def:
  change_obj_update pc fc' =
  pc with obj := SOME fc'
End

val res = cml_trans change_obj_update_def;

Definition assert_obj_update_def:
  assert_obj_update pc dbound' =
  pc with dbound := dbound'
End

val res = cml_trans assert_obj_update_def;

Definition change_pres_update_def:
  change_pres_update pc pres' =
  pc with pres := SOME pres'
End

val res = cml_trans change_pres_update_def;

Definition sol_update_def:
  sol_update pc bound' dbound' (k:num) =
    pc with
          <| bound := bound';
             dbound := dbound';
             enum := pc.enum + 2 ** k |>
End

val res = cml_trans sol_update_def;

Definition npbc_obj_string_def:
  (npbc_obj_string (xs,i:int) =
    concat [
      npbc_lhs_string xs;
      « »;
      toString  i])
End

Definition err_obj_check_string_def:
  err_obj_check_string fc fc' =
  case fc of NONE => «objective check failed, no objective available»
  | SOME fc =>
    concat[
    «objective check failed, expect: »;
    npbc_obj_string fc';
    « got (in checker): »;
    npbc_obj_string fc]
End

val res = cml_trans npbc_obj_string_def;
val res = cml_trans err_obj_check_string_def;
val res = cml_trans npbc_checkTheory.eq_obj_def;
val res = cml_trans npbc_checkTheory.check_eq_obj_def;

Quote add_cakeml:
  fun fold_update_resize_bitset ls acc =
    case ls of
      [] => acc
    | (cx::xs) =>
      case cx of (c,x) =>
      if x < Word8Array.length acc
      then
        (Unsafe.w8update acc x w8o;
        fold_update_resize_bitset xs acc)
      else
        let
        val arr = Word8Array.array (2*x+1) w8z
        val u = Word8Array.copy acc 0 (Word8Array.length acc) arr 0 in
          (Unsafe.w8update arr x w8o;
          fold_update_resize_bitset xs arr)
        end
End

Theorem fold_update_resize_bitset_spec:
  ∀ls lsv accv accls.
  LIST_TYPE (PAIR_TYPE INT NUM) ls lsv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "fold_update_resize_bitset" (get_ml_prog_state()))
    [lsv; accv]
    (W8ARRAY accv accls)
    (POSTv v.
        W8ARRAY v (FOLDL (λacc (c,i). update_resize acc w8z w8o i) accls ls))
Proof
  Induct>>
  rw[]>>
  xcf "fold_update_resize_bitset" (get_ml_prog_state ())>>
  gvs[LIST_TYPE_def]>>xmatch
  >- (
    xvar>>xsimpl)>>
  Cases_on`h`>>fs[PAIR_TYPE_def]>>
  xmatch>>
  assume_tac w8o_v_thm>>
  assume_tac w8z_v_thm>>
  rpt xlet_autop>>
  xif
  >- (
    xlet_autop>>
    xapp>>xsimpl>>
    simp[update_resize_def])>>
  rpt xlet_autop>>
  xapp>>xsimpl>>
  simp[update_resize_def]
QED

Quote add_cakeml:
  fun mk_vomap_arr n fc =
  let
  val acc = Word8Array.array n w8z
  val acc = fold_update_resize_bitset (fst fc) acc in
    Word8Array.substring acc 0 (Word8Array.length acc)
  end
End

Theorem map_foldl_rel:
  ∀ls accA accB.
  MAP (CHR o w2n) accA = accB ⇒
  MAP (CHR ∘ w2n)
  (FOLDL (λacc (c,i). update_resize acc w8z w8o i) accA ls) =
  FOLDL (λacc i. update_resize acc #"\^@" #"\^A" i) accB (MAP SND ls)
Proof
  Induct>>rw[]>>
  first_x_assum match_mp_tac>>
  Cases_on`h`>>rw[update_resize_def,LUPDATE_MAP]>>
  EVAL_TAC
QED

Theorem mk_vomap_arr_spec:
  NUM n nv ∧
  (PAIR_TYPE (LIST_TYPE (PAIR_TYPE INT NUM)) INT) fc fcv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "mk_vomap_arr" (get_ml_prog_state()))
    [nv; fcv]
    (emp)
    (POSTv v. &(vomap_TYPE (mk_vomap n fc) v))
Proof
  rw[]>>
  xcf "mk_vomap_arr" (get_ml_prog_state ())>>
  assume_tac w8z_v_thm>>
  xlet_auto>>
  rpt xlet_autop>>
  xlet_auto>>
  rpt xlet_autop>>
  xapp>>xsimpl>>
  first_x_assum (irule_at Any)>> rw[]>>
  Cases_on`fc`>>fs[mk_vomap_def]>>
  qmatch_asmsub_abbrev_tac`strlit A`>>
  qmatch_goalsub_abbrev_tac`strlit B`>>
  qsuff_tac`A = B`>- metis_tac[]>>
  unabbrev_all_tac>>
  simp[]>>
  match_mp_tac map_foldl_rel>>
  simp[map_replicate]>>
  EVAL_TAC
QED

val res = cml_trans (npbc_checkTheory.guard_ord_t_def |> SIMP_RULE std_ss[MEMBER_INTRO]);

val res = cml_trans (npbc_checkTheory.mk_ordsub_def);

Definition err_pres_check_string_def:
  err_pres_check_string (fc:num_set option) (fc':num_set) =
  case fc of NONE => «preserved set check failed, no preserved set available»
  | SOME fc =>
    concat[
    «preserved set check failed, expect: »;
    concatWith « » (MAP (toString o FST) (toSortedAList fc'));
    « got (in checker): »;
    concatWith « » (MAP (toString o FST) (toSortedAList fc))]
End

val res = cml_trans err_pres_check_string_def;
val res = cml_trans npbc_checkTheory.check_eq_pres_def;

Definition obj_check_def:
  obj_check on ⇔ on = NONE
End

val res = cml_trans obj_check_def;

Definition obj_chk_check_def:
  obj_chk_check on chk ⇔ on = NONE ∧ chk
End

val res = cml_trans obj_chk_check_def;

val res = cml_trans ban_terms_def;
val res = cml_trans model_banning_cv_def;
val res = cml_trans free_ok_list_def;

(* The final check of a dominance step after its subproofs; rolls back
  the subproofs' constraints and returns the table *)
Quote add_cakeml:
  fun dom_check_arr lno fml id id' inds ht nfc pfs dsubs goals dindex idopt =
  case idopt of
    None =>
    (rollback_arr fml id id';
     if find_scope_1 dindex pfs then
       case red_cond_check_arr False fml inds id ht nfc pfs dsubs goals
           [dindex] of
         (None, ht') => ht'
       | (Some err, _) =>
         raise Fail (format_failure_2 lno ("dominance subproofs did not cover all subgoals. Info: " ^ err ^ ".") (print_subproofs_err dsubs goals))
     else
       raise Fail (format_failure_2 lno ("dominance subproofs did not cover all subgoals. Info: missing geq scope proof.") (print_subproofs_err dsubs goals)))
  | Some cid =>
    if check_contradiction_fml_arr False fml cid then
      (rollback_arr fml id id'; ht)
    else
      raise Fail (format_failure lno ("did not derive contradiction from index: " ^ Int.toString cid))
End

Theorem do_dom_check_NONE[local]:
  do_dom_check NONE fml rfml inds base ht goals extra pfs dsubs dindex =
  if find_scope_1 dindex pfs then
    red_cond_check F rfml inds base ht extra pfs dsubs goals [dindex]
  else (F,ht)
Proof
  simp[do_dom_check_def,red_cond_check_def]>>
  pairarg_tac>>
  rw[]>>
  gvs[]
QED

Theorem dom_check_arr_spec:
  NUM lno lnov ∧
  NUM id idv ∧
  NUM id' id'v ∧
  LIST_TYPE NUM inds indsv ∧
  ht_TYPE (hw,a,d,bksv) htv ∧
  fslot_TYPE nfc nfcv ∧
  scpfs_TYPE pfs pfsv ∧
  LIST_TYPE (LIST_TYPE constraint_TYPE) dsubs dsubsv ∧
  LIST_TYPE (PAIR_TYPE NUM constraint_TYPE) goals goalsv ∧
  NUM dindex dindexv ∧
  OPTION_TYPE NUM idopt idoptv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "dom_check_arr" (get_ml_prog_state()))
    [lnov; fmlv; idv; id'v; indsv; htv; nfcv; pfsv; dsubsv; goalsv; dindexv;
      idoptv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM bksv bksls)
    (POSTve
      (λv.
        SEP_EXISTS hw' a' d' bksv' bksls'.
        ARRAY_OF fslot_TYPE fmlv (rollback fmlls id id') *
        ARRAY_OF NUM bksv' bksls' *
        &(do_dom_check idopt fmlls (rollback fmlls id id') inds id
            (hw,a,d,bksls) goals nfc pfs dsubs dindex =
            (T,(hw',a',d',bksls')) ∧
          ht_TYPE (hw',a',d',bksv') v))
      (λe.
        SEP_EXISTS fmlls' bksv' bksls'.
        ARRAY_OF fslot_TYPE fmlv fmlls' * ARRAY_OF NUM bksv' bksls' *
        &(Fail_exn e ∧
          ¬FST (do_dom_check idopt fmlls (rollback fmlls id id') inds id
            (hw,a,d,bksls) goals nfc pfs dsubs dindex))))
Proof
  rw[]>>
  xcf "dom_check_arr" (get_ml_prog_state ())>>
  namedCases_on`idopt` ["","cid"]>>fs[OPTION_TYPE_def]>>
  xmatch
  >- (
    simp[do_dom_check_NONE]>>
    xlet_auto >- (qrefinel [`_`,`fmlls`]>>xsimpl)>>
    xlet_autop>>
    reverse xif
    >- (
      rpt xlet_autop>>
      xraise>>xsimpl>>
      simp[Fail_exn_def]>>
      qexistsl_tac[`rollback fmlls id id'`,`bksv`,`bksls`]>>
      xsimpl>>
      metis_tac[])>>
    rpt xlet_autop>>
    xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv (rollback fmlls id id') *
      SEP_EXISTS ok hw' a' d' bksv' bksls'. ARRAY_OF NUM bksv' bksls' *
      &(red_cond_check F (rollback fmlls id id') inds id (hw,a,d,bksls) nfc
          pfs dsubs goals [dindex] = (ok,(hw',a',d',bksls')) ∧
        ∃err. PAIR_TYPE (OPTION_TYPE STRING_TYPE) ht_TYPE
          ((if ok then NONE else SOME err),(hw',a',d',bksv')) v)`
    >- (
      xapp>>xsimpl>>
      simp[LIST_TYPE_def,BOOL_False_Conv])>>
    qpat_x_assum`PAIR_TYPE _ _ _ _`
      (strip_assume_tac o REWRITE_RULE[Once PAIR_TYPE_def])>>
    gvs[]>>
    Cases_on`ok`>>gvs[OPTION_TYPE_def]>>
    xmatch
    >- (xvar>>xsimpl>>metis_tac[SEP_IMP_REFL_gc])>>
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  simp[do_dom_check_def]>>
  xlet_autop>>
  xlet`POSTv bv. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM bksv bksls *
    &BOOL (check_contradiction_fml_list F fmlls cid) bv`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`ARRAY_OF NUM bksv bksls`,`cid`,`fmlls`,`F`]>>
    xsimpl>>
    simp[BOOL_False_Conv])>>
  xif
  >- (
    xlet_autop>>
    xvar>>xsimpl>>
    metis_tac[SEP_IMP_REFL_gc])>>
  rpt xlet_autop>>
  xraise>>xsimpl>>
  simp[Fail_exn_def]>>
  qexistsl_tac[`fmlls`,`bksv`,`bksls`]>>
  xsimpl>>
  metis_tac[]
QED

val res = cml_trans neg_pos_slot_def;

(* A dominance step *)
Quote add_cakeml:
  fun check_dom_arr lno fml assg st inds vimap id cfg ht c s pfs idopt =
  case cfg of (pc,(vomap,(_,(po,_)))) =>
  case get_ord pc of
    None =>
    raise Fail (format_failure lno "no order loaded for dominance step")
  | Some spo =>
  case neg_pos_slot c (get_tcb pc) False of (fc,(nfc,mv)) =>
  if check_pres (get_pres pc) s then
  let
    val vimap =
      if reads_vimap s True (get_ord pc) then fill_vimap_arr fml id vimap
      else vimap
  in
  if check_fresh_aspo_arr fc s (get_ord pc) vimap vomap then
    case get_set_indices_arr fml s vimap of (rinds,vimap') =>
    let
      val ss = mk_subst rinds s
      val goals =
        case idopt of
          None => subst_indexes_arr ss True fml rinds
        | Some cid => []
    in
    case dom_subgoals_list spo po ss s (get_obj pc) of
      (dsubs,(dscopes,dindex)) =>
    let val cpfs = extract_scopes_arr lno dscopes ss False fml
      (Vector.fromList dsubs) pfs in
    case store_slot_arr fml nfc mv id assg st of
      (fml_not_c,(id1,(assg1,st1))) =>
    case check_scopes_arr lno cpfs False fml_not_c id id1 assg1 st1 of
      (fml',(id',(assg',st'))) =>
      let
        val ht' =
          dom_check_arr lno fml' id id' inds ht nfc pfs dsubs goals dindex
            idopt
      in
      case store_ind_arr fml' fc mv id' inds assg' st' of
        (fml'',(inds'',(id'',(assg'',st'')))) =>
        (fml'', (assg'', (st'', (inds'', (vimap', (id'', (cfg, ht')))))))
      end
    end
    end
  else raise Fail (format_failure lno ("freshness check failed on auxiliary variables"))
  end
  else raise Fail (format_failure lno ("domain of substitution must not mention projection set"))
End

val NPBC_CHECK_CSTEP_TYPE_def = theorem "NPBC_CHECK_CSTEP_TYPE_def";

Theorem check_dom_arr_spec:
  NUM lno lnov ∧
  NUM st stv ∧
  (LIST_TYPE NUM) inds indsv ∧
  VIMAP_TYPE (mp,vw,vimapa) vimapv ∧
  NUM id idv ∧
  cfg_TYPE (pc,vomap,cw,po,cc) cfgv ∧ po = mk_ord_pre pc.ord ∧
  constraint_TYPE c cv ∧
  subst_raw_TYPE s sv ∧
  scpfs_TYPE pfs pfsv ∧
  OPTION_TYPE NUM idopt idoptv ∧
  fml_bound fmlls (LENGTH assg) ∧ stamps_ok assg st ∧
  ht_TYPE (hw,a,d,bksv) htv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_dom_arr" (get_ml_prog_state()))
    [lnov; fmlv; assgv; stv; indsv; vimapv; idv; cfgv; htv; cv; sv; pfsv;
      idoptv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
      ARRAY_OF vimapn_TYPE vimapa ents * ARRAY_OF NUM bksv bksls)
    (POSTve
      (λv.
        SEP_EXISTS fmlv' fmlls' assgv' assg' st' inds' mp' vw' vimapa' ents'
            id' cfg' hw' a' d' bksv' bksls'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        ARRAY_OF vimapn_TYPE vimapa' ents' * ARRAY_OF NUM bksv' bksls' *
        &(check_cstep_list (Dom c s pfs idopt) fmlls assg st inds (mp,vw,ents)
            id (pc,vomap,cw,po,cc) (hw,a,d,bksls) =
            SOME (fmlls',assg',st',inds',(mp',vw',ents'),id',cfg',
              (hw',a',d',bksls')) ∧
          PAIR_TYPE ($=) (PAIR_TYPE ($=) (PAIR_TYPE NUM
            (PAIR_TYPE (LIST_TYPE NUM) (PAIR_TYPE VIMAP_TYPE
            (PAIR_TYPE NUM (PAIR_TYPE cfg_TYPE ht_TYPE))))))
            (fmlv',assgv',st',inds',(mp',vw',vimapa'),id',cfg',
              (hw',a',d',bksv')) v))
      (λe.
        SEP_EXISTS fmlv' fmlls' assgv' assg' vimapa' ents' bksv' bksls'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        ARRAY_OF vimapn_TYPE vimapa' ents' * ARRAY_OF NUM bksv' bksls' *
        & (Fail_exn e ∧
          check_cstep_list (Dom c s pfs idopt) fmlls assg st inds (mp,vw,ents)
            id (pc,vomap,cw,po,cc) (hw,a,d,bksls) = NONE)))
Proof
  rw[]>>
  xcf "check_dom_arr" (get_ml_prog_state ())>>
  simp[check_cstep_list_def]>>
  qpat_x_assum`cfg_TYPE _ _`(strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  xlet_autop>>
  gvs[get_ord_def]>>
  Cases_on`pc.ord`>>fs[OPTION_TYPE_def]>>
  xmatch
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  rename1`ords_TYPE spo _`>>
  rpt xlet_autop>>
  gvs[get_tcb_def]>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
    ARRAY_OF vimapn_TYPE vimapa ents * ARRAY_OF NUM bksv bksls *
    &PAIR_TYPE NPBC_SLOT_SLOT_TYPE (PAIR_TYPE NPBC_SLOT_SLOT_TYPE NUM)
      (neg_pos_slot c pc.tcb F) v`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`F`,`pc.tcb`,`c`]>>
    simp[BOOL_False_Conv])>>
  gvs[neg_pos_slot_enc]>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  rpt xlet_autop>>
  gvs[get_pres_def]>>
  xlet_auto >- (xsimpl>>simp (eq_lemmas()))>>
  reverse xif
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  xlet_autop>>
  gvs[get_ord_def]>>
  xlet_autop>>
  assume_tac BOOL_True_Conv>>
  xlet_autop>>
  xlet`POSTv v.
    SEP_EXISTS mp0 vw0 vimapa0 ents0.
    ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
    ARRAY_OF vimapn_TYPE vimapa0 ents0 * ARRAY_OF NUM bksv bksls *
    &((if reads_vimap s T pc.ord then fill_vimap fmlls id (mp,vw,ents)
       else (mp,vw,ents)) = (mp0,vw0,ents0) ∧
      VIMAP_TYPE (mp0,vw0,vimapa0) v)`
  >- (
    xif
    >- (
      xapp>>xsimpl>>
      qexistsl_tac[`ARRAY_OF NUM assgv assg * ARRAY_OF NUM bksv bksls`,`vw`,
        `vimapa`,`mp`,`id`,`fmlls`,`ents`]>>
      xsimpl>>rw[]>>
      metis_tac[SEP_IMP_REFL_gc])>>
    xvar>>xsimpl>>
    metis_tac[SEP_IMP_REFL_gc])>>
  fs[]>>
  xlet_autop>>
  gvs[get_ord_def]>>
  xlet_autop>>
  reverse xif
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    qexistsl_tac[`fmlv`,`fmlls`,`assgv`,`assg`,`vimapa0`,`ents0`,
      `bksv`,`bksls`]>>
    xsimpl>>
    metis_tac[])>>
  xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  qmatch_asmsub_rename_tac`get_set_indices _ _ _ = (rinds,m1,vw1,ents1)`>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[Once PAIR_TYPE_def])>>
  rename1`VIMAP_TYPE (m1,vw1,vimapa1) _`>>
  gvs[]>>
  xmatch>>
  xlet_auto >- (xsimpl>>simp (eq_lemmas()))>>
  xlet`POSTv gv. ARRAY_OF vimapn_TYPE vimapa1 ents1 *
    ARRAY_OF fslot_TYPE fmlv fmlls *
    ARRAY_OF NUM assgv assg * ARRAY_OF NUM bksv bksls *
    &LIST_TYPE (PAIR_TYPE NUM constraint_TYPE)
      (case idopt of
        NONE => subst_indexes (mk_subst rinds s) T fmlls rinds
      | SOME _ => []) gv`
  >- (
    Cases_on`idopt`>>fs[OPTION_TYPE_def]>>
    xmatch
    >- (
      xlet_autop>>
      xapp>>xsimpl>>
      qexistsl_tac[`ARRAY_OF vimapn_TYPE vimapa1 ents1 *
          ARRAY_OF NUM assgv assg * ARRAY_OF NUM bksv bksls`,
        `mk_subst rinds s`,`rinds`,`fmlls`,`T`]>>
      xsimpl)>>
    xcon>>xsimpl>>
    simp[LIST_TYPE_def])>>
  xlet_autop>>
  gvs[get_obj_def]>>
  xlet_autop>>
  `∃dsubs dscopes dindex.
    dom_subgoals_list spo (mk_ord_pre (SOME spo)) (mk_subst rinds s) s
      pc.obj =
    (dsubs,dscopes,dindex)` by metis_tac[PAIR]>>
  gvs[]>>
  qpat_x_assum`PAIR_TYPE _ _ (dsubs,_) _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  xlet_autop>>
  xlet_autop>>
  assume_tac BOOL_False_Conv>>
  xlet`POSTve
    (λv. ARRAY_OF vimapn_TYPE vimapa1 ents1 *
      ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
      ARRAY_OF NUM bksv bksls *
      &(case extract_scopes_list dscopes (mk_subst rinds s) F fmlls dsubs pfs of
          NONE => F
        | SOME res => check_scope_TYPE res v))
    (λe. ARRAY_OF vimapn_TYPE vimapa1 ents1 *
      ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
      ARRAY_OF NUM bksv bksls *
      &(Fail_exn e ∧
        extract_scopes_list dscopes (mk_subst rinds s) F fmlls dsubs pfs = NONE))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`ARRAY_OF vimapn_TYPE vimapa1 ents1 *
        ARRAY_OF NUM assgv assg * ARRAY_OF NUM bksv bksls`,
      `dscopes`,`mk_subst rinds s`,`dsubs`,`pfs`,`fmlls`,`F`,`lno`]>>
    gvs[]>>
    xsimpl)
  >- (
    xsimpl>>rw[]>>
    qexistsl_tac[`fmlv`,`fmlls`,`assgv`,`assg`,`vimapa1`,`ents1`,
      `bksv`,`bksls`]>>
    xsimpl>>
    pairarg_tac>>simp[])>>
  Cases_on`extract_scopes_list dscopes (mk_subst rinds s) F fmlls dsubs pfs`>>
  gvs[]>>
  rename1`check_scope_TYPE cpfs _`>>
  `scopes_ok cpfs` by (
    drule_at Any dom_subgoals_list_scopes_ok>>
    simp[]>>
    strip_tac>>
    drule_all scopes_ok_extract_scopes_list>>
    simp[])>>
  qmatch_asmsub_rename_tac`NPBC_SLOT_SLOT_TYPE (enc (not c) F 0) ncv`>>
  `fslot_TYPE (enc (not c) F 0) ncv` by simp[fslot_TYPE_def]>>
  xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  qmatch_asmsub_rename_tac`store_slot _ _ _ _ _ _ = (fml1,id1,assg1,st1)`>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  drule_at (Pos last) fml_bound_store_slot>>
  impl_tac >- metis_tac[slot_bound_enc_max_var,max_var_not]>>
  strip_tac>>
  gvs[]>>
  xmatch>>
  xlet_autop>>
  xlet`POSTve
    (λv.
      SEP_EXISTS fmlv2 fml2 id2 assgv2 assg2 st2.
      ARRAY_OF fslot_TYPE fmlv2 fml2 * ARRAY_OF NUM assgv2 assg2 *
      ARRAY_OF vimapn_TYPE vimapa1 ents1 * ARRAY_OF NUM bksv bksls *
      &(check_scopes_list cpfs F fml1 id id1 assg1 st1 =
          SOME (fml2,id2,assg2,st2) ∧
        PAIR_TYPE ($=) (PAIR_TYPE NUM (PAIR_TYPE ($=) NUM))
          (fmlv2,id2,assgv2,st2) v))
    (λe.
      SEP_EXISTS fmlv2 fml2 assgv2 assg2.
      ARRAY_OF fslot_TYPE fmlv2 fml2 * ARRAY_OF NUM assgv2 assg2 *
      ARRAY_OF vimapn_TYPE vimapa1 ents1 * ARRAY_OF NUM bksv bksls *
      &(Fail_exn e ∧ check_scopes_list cpfs F fml1 id id1 assg1 st1 = NONE))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[
      `ARRAY_OF vimapn_TYPE vimapa1 ents1 * ARRAY_OF NUM bksv bksls`,
      `st1`,`cpfs`,`id`,`id1`,`fml1`,`F`,`assg1`,`lno`]>>
    simp[]>>xsimpl>>
    rw[]>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])
  >- (
    xsimpl>>rw[]>>simp[]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  qpat_x_assum`PAIR_TYPE _ _ (fmlv2,_) _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  xlet_auto
  >- (
    xsimpl>>
    qexistsl_tac[
      `ARRAY_OF NUM assgv2 assg2 * ARRAY_OF vimapn_TYPE vimapa1 ents1`,
      `bksls`]>>
    xsimpl>>rw[]
    >- metis_tac[SEP_IMP_REFL_gc]>>
    qmatch_goalsub_rename_tac
      `ARRAY_OF fslot_TYPE fmlv2 ls1 * ARRAY_OF NUM ptr2 ls2`>>
    qexistsl_tac[`ls1`,`ptr2`,`ls2`]>>xsimpl)
  >- (
    xsimpl>>
    rw[]>>
    qmatch_goalsub_rename_tac
      `ARRAY_OF NUM ptr1 ls1 * ARRAY_OF fslot_TYPE fmlv2 ls2`>>
    qexistsl_tac[`fmlv2`,`ls2`,`assgv2`,`assg2`,`vimapa1`,`ents1`,`ptr1`,
      `ls1`]>>
    conj_tac >- (pairarg_tac>>gvs[])>>
    xsimpl)>>
  simp[]>>
  qmatch_asmsub_rename_tac`NPBC_SLOT_SLOT_TYPE (enc c pc.tcb 0) fcv`>>
  `fslot_TYPE (enc c pc.tcb 0) fcv` by simp[fslot_TYPE_def]>>
  `slot_bound (enc c pc.tcb 0) (max_var (FST c) + 1)` by
    simp[slot_bound_enc_max_var]>>
  xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  qpat_x_assum`PAIR_TYPE _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  qexistsl_tac[`fmlv''`,`assgv''`,`vimapa1`,`bksv'`]>>
  xsimpl>>
  gvs[PAIR_TYPE_def]
QED

Quote add_cakeml:
  fun check_cstep_arr lno cstep fml assg st inds vimap id cfg ht =
  case cfg of (pc,(vomap,(cw,(po,cc)))) =>
  case cstep of
    Dom c s pfs idopt =>
      check_dom_arr lno fml assg st inds vimap id cfg ht c s pfs idopt
  | Sstep sstep => (
    case check_sstep_arr lno sstep fml inds id vimap cfg assg st ht of
      (fml',(inds',(vimap',(id',(assg',(st',ht')))))) =>
      (fml',(assg',(st',(inds',(vimap',(id', (cfg, ht'))))))))
  | Checkeddelete n s pfs idopt => (
    if check_tcb_idopt_pc pc idopt
    then
      let
        val fc = lookup_core_only_err_arr lno True fml n
        val ht = ht_del_arr fml [n] ht
      in
        (delete_arr n fml;
        case
          check_red_arr lno (get_pres pc) (get_ord pc) po (get_obj pc) True
            (get_tcb pc) fml inds id
            fc (slot_max_var fc) s pfs idopt vimap vomap assg st ht of
            (fml',(inds',(vimap',(id',(assg',(st',ht')))))) =>
            (fml',(assg',(st',(inds',(vimap',(id', (cfg, ht'))))))))
      end
    else raise Fail
      (format_failure lno
        "invalid proof state for checked deletion"))
  | Uncheckeddelete ls => (
    let
      val cfg' =
        if get_chk pc then (set_chk pc False, (vomap, (cw, (po, cc))))
        else cfg
      val ht' = ht_del_arr fml ls ht
    in
    if check_tcb_ord pc then
      (list_delete_arr ls fml;
        (fml, (assg, (st, (inds, (vimap, (id, (cfg', ht'))))))))
    else
      case all_core_arr fml inds of None =>
        raise Fail (format_failure lno
        "not all constraints in core")
      | Some inds' =>
        (list_delete_arr ls fml;
          (fml, (assg, (st, (inds', (vimap, (id, (cfg', ht'))))))))
    end)
  | Transfer ls => (
      let
        val fml' = core_from_inds_arr lno fml ls
        val cfg' = (pc, (vomap, (cw, (po, cube_transfer ls cc))))
      in
        (fml', (assg, (st, (inds, (vimap, (id, (cfg', ht)))))))
      end)
  | Strengthentocore b => (
      if b
      then
        (core_from_range_arr fml cw id;
          (fml, (assg, (st, (inds, (vimap, (id,
            ((set_tcb pc b, (vomap, (id, (po, cube_core_from cw cc)))), ht))))))))
      else
        (fml, (assg, (st, (inds, (vimap, (id,
          ((set_tcb pc b, (vomap, (cw, (po, cc)))), ht))))))))
  | Loadorder nn xs =>
    (case Alist.lookup (get_orders pc) nn of
      None =>
        raise Fail (format_failure lno ("no such order: " ^ nn))
    | Some ord' =>
      if guard_ord_t ord' xs then
        let val ord = mk_ordsub ord' xs in
        (core_from_range_arr fml cw id;
          (fml, (assg, (st, (inds, (vimap,
            (id, ((set_ord pc ord,
              (vomap, (id, (mk_ord_pre ord, cube_core_from cw cc)))),
              ht))))))))
        end
      else
        raise Fail
          (format_failure lno ("invalid order instantiation")))
  | Unloadorder =>
    (case get_ord pc of None =>
     raise Fail (format_failure lno ("no order loaded"))
    | Some spo =>
      (fml,(assg,(st,(inds,(vimap,(id,
        ((set_ord pc None, (vomap, (cw, (None, cc)))), ht))))))))
  | Storeorder name vars gspec f pfsr pfst =>
    (case check_storeorder_arr lno vars gspec f pfst pfsr assg st of
      (aord,(assg',st')) =>
       (fml, (assg', (st', (inds, (vimap, (id,
         ((set_orders pc ((name,aord)::get_orders pc),
           (vomap, (cw, (po, cc)))),
           ht))))))))
  | Obj w mi bopt => (
    let val obj = get_obj pc in
      case check_obj_core_arr lno obj w fml inds bopt of
      None =>
       raise Fail (format_failure lno obj_fail_string)
      | Some (new, cinds) =>
      let
        val bound' = update_bound (get_chk pc) (get_bound pc) new
        val dbound' = update_dbound (get_dbound pc) new
      in
      if mi
      then
        if obj_check obj
        then
          raise Fail (format_failure lno
            ("model improving not allowed with no objective"))
        else
        let
          val c = model_improving obj new in
          case enc_mv c True of (s,mv) =>
          case store_ind_arr fml s mv id cinds assg st of
            (fml',(inds',(id',(assg',st')))) =>
          (fml', (assg', (st', (inds', (vimap, (id',
            ((obj_update pc bound' dbound', (vomap, (cw, (po, cc)))),
              ht)))))))
        end
      else
        (fml, (assg, (st, (cinds, (vimap, (id,
          ((obj_update pc bound' dbound', (vomap, (cw, (po, cc)))),
            ht)))))))
      end
    end
    )
  | Changeobj b fc' pfs =>
    (case check_change_obj_arr lno b fml
      id (get_obj pc) fc' pfs assg st of
      (fml',(fc',(id',(assg',st')))) =>
        (fml', (assg', (st', (inds, (vimap, (id',
          ((change_obj_update pc fc',
            (mk_vomap_arr (String.size vomap) fc', (cw, (po, cc)))),
              ht))))))))
  | Checkobj fc' =>
    if check_eq_obj (get_obj pc) fc'
    then (fml, (assg, (st, (inds, (vimap, (id, (cfg, ht)))))))
    else
      raise Fail (format_failure lno
        (err_obj_check_string (get_obj pc) fc'))
  | Assertobj i =>
    let
      val obj = get_obj pc
    in
    if obj_check obj
    then
      raise Fail (format_failure lno
        ("model improving not allowed with no objective"))
    else
      let
        val c = model_improving obj i
        val dbound' = update_dbound (get_dbound pc) i in
        case enc_mv c True of (s,mv) =>
        case store_ind_arr fml s mv id inds assg st of
          (fml',(inds',(id',(assg',st')))) =>
        (fml', (assg', (st', (inds', (vimap, (id',
          ((assert_obj_update pc dbound', (vomap, (cw, (po, cc)))), ht)))))))
      end
    end
  | Changepres b v c pfs =>
    (case check_change_pres_arr lno b fml
      id (get_pres pc) v c pfs assg st of
      (fml',(pres',(id',(assg',st')))) =>
        (fml', (assg', (st', (inds, (vimap, (id',
          ((change_pres_update pc pres', (vomap, (cw, (po, cc)))), ht))))))))
  | Sol w fl => (
    let
      val obj = get_obj pc
      val chk = get_chk pc
    in
      if obj_chk_check obj chk then
        if free_ok_list (get_pres pc) fl then
          (case check_sol_cube_arr lno w fl fml vimap id cc of
          None =>
           raise Fail (format_failure lno sol_fail_string)
          | Some (cv, (k, (vimap', cc'))) =>
          let
            val bound' = update_bound chk (get_bound pc) 0
            val dbound' = update_dbound (get_dbound pc) 0
            val pres = get_pres pc
            val c = model_banning_cv pres cv in
            case enc_mv c True of (s,mv) =>
            case store_ind_arr fml s mv id inds assg st of
              (fml',(inds',(id',(assg',st')))) =>
            (fml', (assg', (st', (inds', (vimap', (id',
              ((sol_update pc bound' dbound' k, (vomap, (cw, (po, cc')))),
                ht)))))))
          end)
        else
          raise Fail (format_failure lno
            ("free variables of a solution must be preserved"))
      else
        raise Fail (format_failure lno
          ("solution exclusion not allowed after unchecked del (and no objective allowed)"))
    end)
  | Checkpres ls' =>
    if check_eq_pres (get_pres pc) ls'
    then (fml, (assg, (st, (inds, (vimap, (id, (cfg, ht)))))))
    else
      raise Fail (format_failure lno
        (err_pres_check_string (get_pres pc) ls'))
End

Theorem check_cstep_arr_spec:
  NUM lno lnov ∧
  NPBC_CHECK_CSTEP_TYPE cstep cstepv ∧
  NUM st stv ∧
  (LIST_TYPE NUM) inds indsv ∧
  VIMAP_TYPE (mp,vw,vimapa) vimapv ∧
  NUM id idv ∧
  cfg_TYPE (pc,vomap,cw,po,cc) cfgv ∧ po = mk_ord_pre pc.ord ∧
  fml_bound fmlls (LENGTH assg) ∧ stamps_ok assg st ∧
  ht_TYPE (hw,a,d,bksv) htv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_cstep_arr" (get_ml_prog_state()))
    [lnov; cstepv; fmlv; assgv; stv; indsv; vimapv; idv; cfgv; htv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
      ARRAY_OF vimapn_TYPE vimapa ents * ARRAY_OF NUM bksv bksls)
    (POSTve
      (λv.
        SEP_EXISTS fmlv' fmlls' assgv' assg' st' inds' mp' vw' vimapa' ents'
            id' cfg' hw' a' d' bksv' bksls'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        ARRAY_OF vimapn_TYPE vimapa' ents' * ARRAY_OF NUM bksv' bksls' *
        &(check_cstep_list cstep fmlls assg st inds (mp,vw,ents) id
            (pc,vomap,cw,po,cc) (hw,a,d,bksls) =
            SOME (fmlls',assg',st',inds',(mp',vw',ents'),id',cfg',
              (hw',a',d',bksls')) ∧
          PAIR_TYPE ($=) (PAIR_TYPE ($=) (PAIR_TYPE NUM
            (PAIR_TYPE (LIST_TYPE NUM) (PAIR_TYPE VIMAP_TYPE
            (PAIR_TYPE NUM (PAIR_TYPE cfg_TYPE ht_TYPE))))))
            (fmlv',assgv',st',inds',(mp',vw',vimapa'),id',cfg',
              (hw',a',d',bksv')) v))
      (λe.
        SEP_EXISTS fmlv' fmlls' assgv' assg' vimapa' ents' bksv' bksls'.
        ARRAY_OF fslot_TYPE fmlv' fmlls' * ARRAY_OF NUM assgv' assg' *
        ARRAY_OF vimapn_TYPE vimapa' ents' * ARRAY_OF NUM bksv' bksls' *
        & (Fail_exn e ∧
          check_cstep_list cstep fmlls assg st inds (mp,vw,ents) id
            (pc,vomap,cw,po,cc) (hw,a,d,bksls) = NONE)))
Proof
  rw[]>>
  xcf "check_cstep_arr" (get_ml_prog_state ())>>
  qpat_assum`PAIR_TYPE _ _ (pc,vomap,cw,po,cc) _`
    (strip_assume_tac o SIMP_RULE std_ss [PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  Cases_on`cstep`>>fs[NPBC_CHECK_CSTEP_TYPE_def]
  >~ [`check_cstep_list (Dom _ _ _ _)`] >- suspend "Dom"
  >~ [`check_cstep_list (Sstep _)`] >- suspend "Sstep"
  >~ [`check_cstep_list (CheckedDelete _ _ _ _)`] >- suspend "Cdel"
  >~ [`check_cstep_list (UncheckedDelete _)`] >- suspend "Udel"
  >~ [`check_cstep_list (Transfer _)`] >- suspend "Transfer"
  >~ [`check_cstep_list (StrengthenToCore _)`] >- suspend "Stc"
  >~ [`check_cstep_list (LoadOrder _ _)`] >- suspend "Load"
  >~ [`check_cstep_list UnloadOrder`] >- suspend "Unload"
  >~ [`check_cstep_list (StoreOrder _ _ _ _ _ _)`] >- suspend "Store"
  >~ [`check_cstep_list (Obj _ _ _)`] >- suspend "Obj"
  >~ [`check_cstep_list (ChangeObj _ _ _)`] >- suspend "Cobj"
  >~ [`check_cstep_list (CheckObj _)`] >- suspend "Kobj"
  >~ [`check_cstep_list (AssertObj _)`] >- suspend "Aobj"
  >~ [`check_cstep_list (ChangePres _ _ _ _)`] >- suspend "Cpres"
  >~ [`check_cstep_list (Sol _ _)`] >- suspend "Sol"
  >~ [`check_cstep_list (CheckPres _)`] >- suspend "Kpres"
QED

Resume check_cstep_arr_spec[Dom]:
  xmatch>>
  xapp>>xsimpl>>
  metis_tac[]
QED

Resume check_cstep_arr_spec[Sstep]:
  xmatch>>
  simp[check_cstep_list_def]>>
  xlet_auto
  >- (
    qrefinel [`_`,`ents`,`bksls`]>>xsimpl>>
    rw[]
    >- (first_assum (irule_at Any)>>xsimpl)>>
    qmatch_goalsub_rename_tac
      `ARRAY_OF fslot_TYPE ptr1 ls1 * ARRAY_OF NUM ptr2 ls2 *
       ARRAY_OF vimapn_TYPE ptr3 ls3 * ARRAY_OF NUM ptr4 ls4`>>
    qexistsl_tac[`ptr1`,`ls1`,`ptr2`,`ls2`,`ptr3`,`ls3`,`ptr4`,`ls4`]>>
    xsimpl)
  >- (
    xsimpl>>rw[]>>
    qmatch_goalsub_rename_tac
      `ARRAY_OF NUM ptr4 ls4 * ARRAY_OF vimapn_TYPE ptr3 ls3 *
       ARRAY_OF NUM ptr2 ls2 * ARRAY_OF fslot_TYPE ptr1 ls1`>>
    qexistsl_tac[`ptr1`,`ls1`,`ptr2`,`ls2`,`ptr3`,`ls3`,`ptr4`,`ls4`]>>
    xsimpl)>>
  qpat_x_assum`PAIR_TYPE _ _ (fmlv',_) _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  gvs[PAIR_TYPE_def]>>
  xsimpl
QED

Resume check_cstep_arr_spec[Cdel]:
  xmatch>>
  simp[check_cstep_list_def]>>
  xlet_autop>>
  fs[check_tcb_idopt_pc_def]>>
  reverse xif
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  xlet_autop>>
  assume_tac BOOL_True_Conv>>
  xlet`POSTve
    (λv. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
      ARRAY_OF vimapn_TYPE vimapa ents * ARRAY_OF NUM bksv bksls *
      &(lookup_core_only_list T fmlls n ≠ Empty ∧
        fslot_TYPE (lookup_core_only_list T fmlls n) v))
    (λe. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
      ARRAY_OF vimapn_TYPE vimapa ents * ARRAY_OF NUM bksv bksls *
      &(Fail_exn e ∧ lookup_core_only_list T fmlls n = Empty))`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`ARRAY_OF NUM assgv assg *
        ARRAY_OF vimapn_TYPE vimapa ents * ARRAY_OF NUM bksv bksls`,
      `n`,`fmlls`,`T`,`lno`]>>
    gvs[]>>
    xsimpl)
  >- (xsimpl>>simp[]>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  qpat_assum`fslot_TYPE _ _`
    (strip_assume_tac o REWRITE_RULE[fslot_TYPE_def])>>
  xlet_autop>>
  xlet_autop>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
    ARRAY_OF vimapn_TYPE vimapa ents *
    SEP_EXISTS hw1 a1 d1 bksv1 bksls1. ARRAY_OF NUM bksv1 bksls1 *
    &(ht_del fmlls [n] (hw,a,d,bksls) = (hw1,a1,d1,bksls1) ∧
      ht_TYPE (hw1,a1,d1,bksv1) v)`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[
      `ARRAY_OF NUM assgv assg * ARRAY_OF vimapn_TYPE vimapa ents`,
      `[n]`,`hw`,`fmlls`,`d`,`bksv`,`bksls`,`a`]>>
    simp[LIST_TYPE_def]>>
    xsimpl>>rw[]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  rpt xlet_autop>>
  fs[get_pres_def,get_ord_def,get_obj_def,get_tcb_def,slot_CASE_default]>>
  `fml_bound (delete_list n fmlls) (LENGTH assg)` by
    metis_tac[bound_list_delete_list,list_delete_list_def]>>
  `slot_bound (lookup_core_only_list T fmlls n)
    (slot_max_var (lookup_core_only_list T fmlls n) + 1)` by
    simp[slot_bound_slot_max_var]>>
  assume_tac BOOL_True_Conv>>
  xlet_auto_spec (SOME (Q.INST [`b`|->`T`,`fmlls`|->`delete_list n fmlls`,
    `fc`|->`lookup_core_only_list T fmlls n`,`hw`|->`hw1`,`a`|->`a1`,
    `d`|->`d1`,`bksv`|->`bksv1`,`bksls`|->`bksls1`] check_red_arr_spec))
  >- (
    qrefinel [`_`,`ents`]>>xsimpl>>
    rw[]
    >- (first_assum (irule_at Any)>>xsimpl)>>
    qmatch_goalsub_rename_tac
      `ARRAY_OF fslot_TYPE ptr1 ls1 * ARRAY_OF NUM ptr2 ls2 *
       ARRAY_OF vimapn_TYPE ptr3 ls3 * ARRAY_OF NUM ptr4 ls4`>>
    qexistsl_tac[`ptr1`,`ls1`,`ptr2`,`ls2`,`ptr3`,`ls3`,`ptr4`,`ls4`]>>
    xsimpl)
  >- (
    xsimpl>>rw[]>>
    qmatch_goalsub_rename_tac
      `ARRAY_OF NUM ptr4 ls4 * ARRAY_OF vimapn_TYPE ptr3 ls3 *
       ARRAY_OF NUM ptr2 ls2 * ARRAY_OF fslot_TYPE ptr1 ls1`>>
    qexistsl_tac[`ptr1`,`ls1`,`ptr2`,`ls2`,`ptr3`,`ls3`,`ptr4`,`ls4`]>>
    xsimpl)>>
  qpat_x_assum`PAIR_TYPE _ _ (fmlv',_) _`
    (strip_assume_tac o REWRITE_RULE[PAIR_TYPE_def])>>
  gvs[]>>
  xmatch>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  qrefinel [`fmlv'`,`assgv'`,`_`,`bksv'`]>>
  xsimpl>>
  gvs[PAIR_TYPE_def]>>
  xsimpl
QED

Resume check_cstep_arr_spec[Udel]:
  xmatch>>
  simp[check_cstep_list_def]>>
  xlet_autop>>
  fs[get_chk_def]>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
    ARRAY_OF vimapn_TYPE vimapa ents * ARRAY_OF NUM bksv bksls *
    &cfg_TYPE (pc with chk := F,vomap,cw,mk_ord_pre pc.ord,cc) v`
  >- (
    xif
    >- (
      rpt xlet_autop>>
      assume_tac BOOL_False_Conv>>
      xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
        ARRAY_OF vimapn_TYPE vimapa ents * ARRAY_OF NUM bksv bksls *
        &NPBC_CHECK_PROOF_CONF_TYPE (set_chk pc F) v`
      >- (xapp>>xsimpl>>qexistsl_tac[`F`,`pc`]>>gvs[])>>
      xcon>>xsimpl>>
      gvs[PAIR_TYPE_def,set_chk_def])>>
    xvar>>xsimpl>>
    `pc with chk := F = pc` by
      simp[npbc_checkTheory.proof_conf_component_equality]>>
    gvs[PAIR_TYPE_def])>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
    ARRAY_OF vimapn_TYPE vimapa ents *
    SEP_EXISTS hw1 a1 d1 bksv1 bksls1. ARRAY_OF NUM bksv1 bksls1 *
    &(ht_del fmlls l (hw,a,d,bksls) = (hw1,a1,d1,bksls1) ∧
      ht_TYPE (hw1,a1,d1,bksv1) v)`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[
      `ARRAY_OF NUM assgv assg * ARRAY_OF vimapn_TYPE vimapa ents`,
      `l`,`hw`,`fmlls`,`d`,`bksv`,`bksls`,`a`]>>
    xsimpl>>rw[]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  rpt xlet_autop>>
  `check_tcb_ord pc ⇔ ¬pc.tcb ∧ pc.ord = NONE` by
    (Cases_on`pc.ord`>>simp[check_tcb_ord_def])>>
  xif
  >- (
    rpt xlet_autop>>
    xcon>>xsimpl>>
    gvs[PAIR_TYPE_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  xlet_autop>>
  Cases_on`all_core_list fmlls inds`>>
  fs[OPTION_TYPE_def]>>
  xmatch
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    gvs[Fail_exn_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  IF_CASES_TAC >- metis_tac[]>>
  simp[PAIR_TYPE_def]>>
  qexistsl_tac[`vimapa`,`bksv1`]>>
  gvs[PAIR_TYPE_def]>>
  xsimpl
QED

Resume check_cstep_arr_spec[Transfer]:
  xmatch>>
  simp[check_cstep_list_def]>>
  xlet_auto
  >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])
  >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  rpt xlet_autop>>
  xcon>>
  every_case_tac>>fs[]>>
  xsimpl>>
  gvs[PAIR_TYPE_def]>>
  metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM]
QED

Resume check_cstep_arr_spec[Stc]:
  xmatch>>
  simp[check_cstep_list_def]>>
  xif
  >- (
    xlet_auto >- xsimpl>>
    rpt xlet_autop>>
    xcon>>xsimpl>>
    fs[PAIR_TYPE_def,set_tcb_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  fs[PAIR_TYPE_def,set_tcb_def]>>
  metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM]
QED

Resume check_cstep_arr_spec[Load]:
  xmatch>>
  simp[check_cstep_list_def]>>
  rpt xlet_autop>>
  fs[get_orders_def]>>
  rename1`ALOOKUP pc.orders nn`>>
  Cases_on`ALOOKUP pc.orders nn`>>fs[OPTION_TYPE_def]>>
  xmatch
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  rpt xlet_autop>>
  reverse xif
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  xlet_auto >- xsimpl>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  gvs[PAIR_TYPE_def,OPTION_TYPE_def,set_ord_def]>>
  metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM]
QED

Resume check_cstep_arr_spec[Unload]:
  xmatch>>
  simp[check_cstep_list_def]>>
  xlet_autop>>
  fs[get_ord_def]>>
  Cases_on`pc.ord`>>fs[OPTION_TYPE_def]>>
  xmatch
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  rpt xlet_autop>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv assg *
    ARRAY_OF vimapn_TYPE vimapa ents * ARRAY_OF NUM bksv bksls *
    &NPBC_CHECK_PROOF_CONF_TYPE (set_ord pc NONE) v`
  >- (
    xapp>>xsimpl>>
    first_assum (irule_at Any)>>
    qexists_tac`NONE`>>simp[OPTION_TYPE_def])>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  fs[PAIR_TYPE_def,set_ord_def,OPTION_TYPE_def]>>
  metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM]
QED

Resume check_cstep_arr_spec[Store]:
  qmatch_goalsub_rename_tac`check_cstep_list (StoreOrder nn _ _ _ _ _)`>>
  xmatch>>
  simp[check_cstep_list_def]>>
  xlet_auto
  >- (xsimpl>>rw[]>>metis_tac[SEP_IMP_REFL_gc])
  >- (
    xsimpl>>rw[]>>
    qmatch_goalsub_rename_tac`ARRAY_OF NUM aa al`>>
    qexistsl_tac[`fmlv`,`fmlls`,`aa`,`al`,`vimapa`,`ents`,`bksv`,
      `bksls`]>>
    xsimpl)>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  rpt xlet_autop>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM assgv' assg' *
    ARRAY_OF vimapn_TYPE vimapa ents * ARRAY_OF NUM bksv bksls *
    &NPBC_CHECK_PROOF_CONF_TYPE (set_orders pc ((nn,aord)::pc.orders)) v`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`(nn,aord)::pc.orders`,`pc`]>>
    fs[LIST_TYPE_def,PAIR_TYPE_def,get_orders_def])>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  gvs[PAIR_TYPE_def,set_orders_def]>>
  metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM]
QED

Resume check_cstep_arr_spec[Obj]:
  xmatch>>
  simp[check_cstep_list_def]>>
  xlet_autop>>
  fs[get_obj_def]>>
  rename1`check_obj_core pc.obj wm fmlls inds bopt`>>
  xlet_auto
  >- (xsimpl>>rw[]>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])
  >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  Cases_on`check_obj_core pc.obj wm fmlls inds bopt`>>
  fs[OPTION_TYPE_def]
  >- (
    xmatch>>
    assume_tac (fetch "-" "obj_fail_string_v_thm")>>
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  rename1`check_obj_core _ _ _ _ _ = SOME nw`>>
  PairCases_on`nw`>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  rpt xlet_autop>>
  fs[get_chk_def,get_bound_def,get_dbound_def]>>
  reverse xif
  >- (
    rpt xlet_autop>>
    xcon>>xsimpl>>
    gvs[PAIR_TYPE_def,obj_update_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  xlet_auto
  >- (xsimpl>>simp (eq_lemmas()))>>
  fs[obj_check_def]>>
  xif
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  rpt xlet_autop>>
  assume_tac BOOL_True_Conv>>
  gvs[]>>
  xlet_autop>>
  gvs[enc_mv_enc,PAIR_TYPE_def]>>
  xmatch>>
  qabbrev_tac`c = model_improving pc.obj nw0`>>
  qmatch_asmsub_rename_tac`NPBC_SLOT_SLOT_TYPE (enc c T 0) fcv`>>
  `fslot_TYPE (enc c T 0) fcv` by simp[fslot_TYPE_def]>>
  `slot_bound (enc c T 0) (max_var (FST c) + 1)` by
    simp[slot_bound_enc_max_var]>>
  xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  gvs[PAIR_TYPE_def,obj_update_def]>>
  metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM]
QED

Resume check_cstep_arr_spec[Cobj]:
  xmatch>>
  simp[check_cstep_list_def]>>
  rpt xlet_autop>>
  fs[get_obj_def]>>
  xlet_auto
  >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])
  >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  pop_assum mp_tac>>
  every_case_tac>>
  rw[PAIR_TYPE_def]>>
  xmatch>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  gvs[PAIR_TYPE_def,change_obj_update_def]>>
  metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM]
QED

Resume check_cstep_arr_spec[Kobj]:
  xmatch>>
  simp[check_cstep_list_def]>>
  rpt xlet_autop>>
  fs[get_obj_def]>>
  xif
  >- (
    rpt xlet_autop>>
    xcon>>xsimpl>>
    gvs[PAIR_TYPE_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  rpt xlet_autop>>
  xraise>>xsimpl>>
  simp[Fail_exn_def]>>
  metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM]
QED

Resume check_cstep_arr_spec[Aobj]:
  qmatch_goalsub_rename_tac`check_cstep_list (AssertObj ai)`>>
  xmatch>>
  simp[check_cstep_list_def]>>
  rpt xlet_autop>>
  xlet_auto
  >- (xsimpl>>simp (eq_lemmas()))>>
  fs[obj_check_def,get_obj_def]>>
  xif
  >- (
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  rpt xlet_autop>>
  assume_tac BOOL_True_Conv>>
  gvs[]>>
  xlet_autop>>
  gvs[enc_mv_enc,PAIR_TYPE_def,get_dbound_def]>>
  xmatch>>
  qabbrev_tac`c = model_improving pc.obj ai`>>
  qmatch_asmsub_rename_tac`NPBC_SLOT_SLOT_TYPE (enc c T 0) fcv`>>
  `fslot_TYPE (enc c T 0) fcv` by simp[fslot_TYPE_def]>>
  `slot_bound (enc c T 0) (max_var (FST c) + 1)` by
    simp[slot_bound_enc_max_var]>>
  xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  gvs[PAIR_TYPE_def]>>
  xmatch>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  gvs[PAIR_TYPE_def,assert_obj_update_def]>>
  metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM]
QED

Resume check_cstep_arr_spec[Cpres]:
  xmatch>>
  simp[check_cstep_list_def]>>
  rpt xlet_autop>>
  fs[get_pres_def]>>
  xlet_auto
  >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])
  >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  pop_assum mp_tac>>
  every_case_tac>>
  rw[PAIR_TYPE_def]>>
  xmatch>>
  rpt xlet_autop>>
  xcon>>xsimpl>>
  gvs[PAIR_TYPE_def,change_pres_update_def]>>
  metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM]
QED

Resume check_cstep_arr_spec[Sol]:
  xmatch>>
  simp[check_cstep_list_def]>>
  rpt xlet_autop>>
  xlet_auto
  >- (xsimpl>>simp (eq_lemmas()))>>
  xif>>fs[obj_chk_check_def,get_chk_def,get_obj_def]
  >- (
    rpt xlet_autop>>
    xif>>fs[get_pres_def]
    >- (
      rename1`check_sol_cube wm fl fmlls`>>
      xlet`POSTve
        (λv. SEP_EXISTS fmlls1 vimapa1 ents1.
          ARRAY_OF fslot_TYPE fmlv fmlls1 * ARRAY_OF NUM assgv assg *
          ARRAY_OF vimapn_TYPE vimapa1 ents1 * ARRAY_OF NUM bksv bksls *
          &(OPTION_TYPE (PAIR_TYPE (VECTOR_TYPE NUM) (PAIR_TYPE NUM
              (PAIR_TYPE VIMAP_TYPE cube_cache_TYPE)))
            (OPTION_MAP
              (λ(cv,k,f,(mp',vw',es),cc'). (cv,k,(mp',vw',vimapa1),cc'))
              (check_sol_cube wm fl fmlls (mp,vw,ents) id cc)) v ∧
            ∀cv k f mp' vw' es cc'.
              check_sol_cube wm fl fmlls (mp,vw,ents) id cc =
                SOME (cv,k,f,(mp',vw',es),cc') ⇒
              fmlls1 = f ∧ ents1 = es))
        (λe. SEP_EXISTS fmlls1 vimapa1 ents1.
          ARRAY_OF fslot_TYPE fmlv fmlls1 * ARRAY_OF NUM assgv assg *
          ARRAY_OF vimapn_TYPE vimapa1 ents1 * ARRAY_OF NUM bksv bksls *
          &(Fail_exn e ∧
            check_sol_cube wm fl fmlls (mp,vw,ents) id cc = NONE))`
      >- (
        xapp_spec check_sol_cube_arr_spec>>
        qexistsl_tac[`ARRAY_OF NUM assgv assg * ARRAY_OF NUM bksv bksls`,
          `wm`,`vw`,`vimapa`,`mp`,`id`,`fmlls`,`fl`,`ents`,`cc`]>>
        xsimpl>>
        qexists_tac`lno`>>rw[]>>
        rename1`ARRAY_OF fslot_TYPE fmlv fmlls2`>>
        rename1`ARRAY_OF vimapn_TYPE vimapa2 ents2`>>
        qexistsl_tac[`fmlls2`,`vimapa2`,`ents2`]>>
        xsimpl)
      >- (
        xsimpl>>rw[]>>
        rename1`ARRAY_OF fslot_TYPE fmlv fmlls2`>>
        rename1`ARRAY_OF vimapn_TYPE vimapa2 ents2`>>
        qexistsl_tac[`fmlv`,`fmlls2`,`assgv`,`assg`,`vimapa2`,`ents2`,
          `bksv`,`bksls`]>>
        xsimpl)>>
      Cases_on`check_sol_cube wm fl fmlls (mp,vw,ents) id cc`>>
      fs[OPTION_TYPE_def]
      >- (
        xmatch>>
        assume_tac (fetch "-" "sol_fail_string_v_thm")>>
        rpt xlet_autop>>
        xraise>>xsimpl>>
        simp[Fail_exn_def]>>
        metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
      rename1`check_sol_cube _ _ _ _ _ _ = SOME res`>>
      PairCases_on`res`>>
      rename1`check_sol_cube _ _ _ _ _ _ = SOME (scv,_)`>>
      gvs[PAIR_TYPE_def]>>
      xmatch>>
      rpt xlet_autop>>
      assume_tac BOOL_True_Conv>>
      xlet_autop>>
      gvs[enc_mv_enc,PAIR_TYPE_def,get_pres_def,get_bound_def,
        get_dbound_def]>>
      xmatch>>
      qabbrev_tac`c = model_banning_cv pc.pres scv`>>
      qmatch_asmsub_rename_tac`NPBC_SLOT_SLOT_TYPE (enc c T 0) fcv`>>
      `fslot_TYPE (enc c T 0) fcv` by simp[fslot_TYPE_def]>>
      `slot_bound (enc c T 0) (max_var (FST c) + 1)` by
        simp[slot_bound_enc_max_var]>>
      xlet_auto
      >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
      gvs[PAIR_TYPE_def]>>
      xmatch>>
      rpt xlet_autop>>
      xcon>>xsimpl>>
      gvs[PAIR_TYPE_def,sol_update_def])>>
    rpt xlet_autop>>
    xraise>>xsimpl>>
    simp[Fail_exn_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  rpt xlet_autop>>
  xraise>>xsimpl>>
  simp[Fail_exn_def]>>
  metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM]
QED

Resume check_cstep_arr_spec[Kpres]:
  xmatch>>
  simp[check_cstep_list_def]>>
  xlet_autop>>
  xlet_auto
  >- (xsimpl>>simp (eq_lemmas()))>>
  xif>>fs[get_pres_def]
  >- (
    rpt xlet_autop>>
    xcon>>xsimpl>>
    gvs[PAIR_TYPE_def]>>
    metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM])>>
  rpt xlet_autop>>
  xraise>>xsimpl>>
  simp[Fail_exn_def]>>
  metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM]
QED

Finalise check_cstep_arr_spec;

Theorem EqualityType_OPTION_TYPE:
  EqualityType a ⇒
  EqualityType (OPTION_TYPE a)
Proof
  EVAL_TAC>>
  rw[]>>
  Cases_on`x1`>>fs[OPTION_TYPE_def]>>
  TRY(Cases_on`x2`>>fs[OPTION_TYPE_def])>>
  EVAL_TAC>>
  metis_tac[]
QED

Quote add_cakeml:
  fun check_implies_fml_arr fml n c =
  case Array.lookup fml Empty n of
    Empty => False
  | s => imp_slot s c
End

Theorem check_implies_fml_arr_spec:
  NUM n nv ∧
  constraint_TYPE c cv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_implies_fml_arr" (get_ml_prog_state()))
    [fmlv; nv; cv]
    (ARRAY_OF fslot_TYPE fmlv fmlls)
    (POSTv v.
        ARRAY_OF fslot_TYPE fmlv fmlls *
        &(
        BOOL (check_implies_fml_list fmlls n c) v))
Proof
  rw[check_implies_fml_list_def]>>
  xcf "check_implies_fml_arr" (get_ml_prog_state ())>>
  xlet_autop>>
  xlet_auto_spec (SOME fslot_lookup_spec)
  >- (qrefinel [`_`,`fmlls`]>>xsimpl)>>
  Cases_on`any_el n fmlls Empty`>>
  gvs[fslot_TYPE_def,SLOT_TYPE_def]>>
  xmatch
  >- (xcon>>xsimpl>>simp[BOOL_False_Conv])>>
  rename1`any_el n fmlls Empty = Stored cs vs d mc sm cb h`>>
  xapp>>xsimpl>>
  qexistsl_tac[`c`,`Stored cs vs d mc sm cb h`]>>
  simp[SLOT_TYPE_def,imp_slot_pre]
QED

val res = cml_trans check_sat_def;
val res = cml_trans npbc_checkTheory.opt_le_def;
val res = cml_trans check_ub_def;

Theorem check_obj_slots_pre:
  EVERY wf_slot ss ⇒ check_obj_slots_pre obj cv ss bopt
Proof
  rw[fetch "-" "check_obj_slots_pre_def",every_cube_slot_pre]
QED

(* check_wit, with the cube vector built by mk_cube_arr *)
Quote add_cakeml:
  fun check_wit_arr fml obj wopt =
  case wopt of
    None => None
  | Some wm =>
    Some (
      case mk_cube_arr wm [] of
        None => None
      | Some (cv,k) => check_obj_slots obj cv fml None)
End

Theorem check_wit_arr_spec:
  LIST_TYPE fslot_TYPE fml fmlv ∧
  obj_TYPE obj objv ∧
  OPTION_TYPE (LIST_TYPE (PAIR_TYPE NUM BOOL)) wopt woptv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_wit_arr" (get_ml_prog_state()))
    [fmlv; objv; woptv]
    emp
    (POSTv v.
      &OPTION_TYPE (OPTION_TYPE INT) (check_wit fml obj wopt) v)
Proof
  rw[]>>
  xcf "check_wit_arr" (get_ml_prog_state ())>>
  simp[check_wit_def]>>
  namedCases_on`wopt`["","wm"]>>
  gvs[OPTION_TYPE_def]>>
  xmatch
  >- (xcon>>xsimpl>>simp[OPTION_TYPE_def])>>
  xlet`POSTv lv. &LIST_TYPE NUM [] lv`
  >- (xcon>>xsimpl>>simp[LIST_TYPE_def])>>
  xlet`POSTv ov.
    &OPTION_TYPE (PAIR_TYPE (VECTOR_TYPE NUM) NUM) (mk_cube wm []) ov`
  >- (
    xapp_spec mk_cube_arr_spec>>
    xsimpl>>
    metis_tac[])>>
  xlet`POSTv v. &OPTION_TYPE INT
    (case mk_cube wm [] of
       NONE => NONE
     | SOME (cv,k) => check_obj_slots obj cv fml NONE) v`
  >- (
    namedCases_on`mk_cube wm []`["","cvk"]
    >- (
      gvs[OPTION_TYPE_def]>>
      xmatch>>
      xcon>>xsimpl>>
      simp[OPTION_TYPE_def])>>
    namedCases_on`cvk`["cv k"]>>
    gvs[OPTION_TYPE_def,PAIR_TYPE_def]>>
    xmatch>>
    xlet_autop>>
    gvs[LIST_TYPE_fslot_TYPE]>>
    xapp>>xsimpl>>
    simp[check_obj_slots_pre,OPTION_TYPE_def])>>
  xcon>>xsimpl
QED

val _ = register_type ``:'a hconcl``

val res = cml_trans npbc_checkTheory.lower_bound_def;

Definition hdsat_res_def:
  hdsat_res b =
  if b then NONE
  else SOME «conclusion SATISFIABLE check failed: [assignment check] T»
End

val res = cml_trans hdsat_res_def;

Definition bool_to_string_def:
  bool_to_string b =
  if b then «T» else «F»
End

Definition hdunsat_res_def:
  hdunsat_res (dbound :int option) b2 =
  let b1 = (dbound = NONE) in
  if b1 ∧ b2 then NONE
  else SOME (
      «conclusion UNSATISFIABLE check failed:» ^
      « [dbound check] » ^ bool_to_string b1 ^
      « [contradiction check] » ^ bool_to_string b2
  )
End

val res = cml_trans bool_to_string_def;
val res = cml_trans hdunsat_res_def;

Definition hobounds_res_def:
  hobounds_res b1 b2 b3 =
  if b1 ∧ b2 ∧ b3 then NONE
  else SOME (
      «conclusion BOUNDS check failed:» ^
      « [lb <= dbound] » ^ bool_to_string b1 ^
      « [upper bound check] » ^ bool_to_string b2 ^
      « [lower bound check] » ^ bool_to_string b3
  )
End

val res = cml_trans hobounds_res_def;

Definition heenum_res_def:
  heenum_res (obj:((int # num) list # int) option) (n:num) enum b3 b4 =
  let
    b1 = (obj = NONE);
    b2 = (n = enum)
  in
  if b1 ∧ b2 ∧ b3 ∧ b4 then NONE
  else SOME (
      «conclusion ENUMERATION check failed:» ^
      « [no objective] » ^ bool_to_string b1 ^
      « [enumeration claim] » ^ bool_to_string b2 ^
      « [complete hint present] » ^ bool_to_string b3 ^
      « [complete hint correct] » ^ bool_to_string b4
  )
End

val res = cml_trans heenum_res_def;

Quote add_cakeml:
  fun check_hconcl_arr fml obj fml' obj' bound' dbound' enum hconcl =
  case hconcl of
    Hnoconcl => None
  | Hdsat wopt => hdsat_res (check_sat bound' (check_wit_arr fml obj wopt))
  | Hdunsat n =>
    hdunsat_res dbound' (check_contradiction_fml_arr False fml' n)
  | Hobounds lbi ubi n wopt =>
    let
    val b1 = opt_le lbi dbound'
    val b2 = check_ub bound' ubi (check_wit_arr fml obj wopt) in
    case lbi of None =>
      hobounds_res b1 b2
        (check_contradiction_fml_arr False fml' n)
    | Some lb =>
      hobounds_res b1 b2
        (check_implies_fml_arr fml' n (lower_bound obj' lb))
    end
  | Heenum n complete hint =>
    if complete
    then
      case hint of
        None => heenum_res obj n enum False True
      | Some i =>
        heenum_res obj n enum True (check_contradiction_fml_arr False fml' i)
    else
      heenum_res obj n enum True True
End

val NPBC_CHECK_HCONCL_TYPE_def = theorem"NPBC_CHECK_HCONCL_TYPE_def";

Theorem check_hconcl_arr_spec:
  LIST_TYPE fslot_TYPE fml fmlv ∧
  obj_TYPE obj objv ∧
  obj_TYPE obj1 obj1v ∧
  OPTION_TYPE INT bound1 bound1v ∧
  OPTION_TYPE INT dbound1 dbound1v ∧
  NUM enum enumv ∧
  NPBC_CHECK_HCONCL_TYPE NUM hconcl hconclv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_hconcl_arr" (get_ml_prog_state()))
    [fmlv; objv; fml1v; obj1v; bound1v; dbound1v; enumv; hconclv]
    (ARRAY_OF fslot_TYPE fml1v fmlls)
    (POSTv v.
        ARRAY_OF fslot_TYPE fml1v fmlls *
        &(
        ∃s.
        OPTION_TYPE STRING_TYPE
        (if check_hconcl_list fml obj fmlls obj1
          bound1 dbound1 enum hconcl then NONE else SOME s) v))
Proof
  rw[]>>
  xcf"check_hconcl_arr"(get_ml_prog_state ())>>
  Cases_on`hconcl`>>
  fs[check_hconcl_list_def,NPBC_CHECK_HCONCL_TYPE_def]>>
  xmatch
  >- (xcon>>xsimpl>>simp[OPTION_TYPE_def])
  >- (
    xlet_autop>>
    xlet_auto
    >- (xsimpl>>simp[EqualityType_NUM_BOOL])>>
    xapp>>xsimpl>>
    rw[hdsat_res_def]>>
    metis_tac[])
  >- (
    xlet_autop>>
    xlet`POSTv v. ARRAY_OF fslot_TYPE fml1v fmlls *
      &BOOL (check_contradiction_fml_list F fmlls n) v`
    >- (
      xapp>>xsimpl>>
      simp[BOOL_True_Conv,BOOL_False_Conv])>>
    xapp>>xsimpl>>
    rpt (first_x_assum (irule_at Any))>>
    simp[hdunsat_res_def]>>rw[]>>
    metis_tac[])
  >- (
    rpt xlet_autop>>
    rename1`opt_le lb dbound1`>>
    Cases_on`lb`>>fs[OPTION_TYPE_def]>>
    xmatch
    >- (
      rpt xlet_autop>>
      xlet`POSTv v. ARRAY_OF fslot_TYPE fml1v fmlls *
        &BOOL (check_contradiction_fml_list F fmlls n) v`
      >- (
        xapp>>xsimpl>>
        simp[BOOL_True_Conv,BOOL_False_Conv])>>
      xapp>>xsimpl>>
      rpt (first_x_assum (irule_at Any))>>
      simp[hobounds_res_def]>>rw[]>>
      metis_tac[])>>
    rpt xlet_autop>>
    xlet_auto>>
    xapp>>xsimpl>>
    rpt (first_x_assum (irule_at Any))>>
    simp[hobounds_res_def]>>rw[]>>
    metis_tac[])>>
  xif>>
  rpt xlet_autop
  >- (
    rename1`OPTION_TYPE NUM hint _`>>
    Cases_on`hint`>>fs[OPTION_TYPE_def]>>
    xmatch
    >- (
      rpt xlet_autop>>
      xapp>>xsimpl>>
      qexistsl_tac[`T`,`F`]>>
      rpt (first_x_assum (irule_at Any))>>
      gvs[heenum_res_def]>>
      every_case_tac>>
      gvs[OPTION_TYPE_def]>>
      rw[]
      >- EVAL_TAC
      >- EVAL_TAC>>
      metis_tac[])>>
    rpt xlet_autop>>
    rename1`NUM x _`>>
    xlet`POSTv v. ARRAY_OF fslot_TYPE fml1v fmlls *
      &BOOL (check_contradiction_fml_list F fmlls x) v`
    >- (
      xapp>>xsimpl>>
      simp[BOOL_True_Conv,BOOL_False_Conv])>>
    xlet_autop>>
    xapp>>xsimpl>>
    rpt (first_x_assum (irule_at Any))>>
    qexists_tac`T`>>
    gvs[heenum_res_def]>>
    every_case_tac>>
    gvs[OPTION_TYPE_def]>>
    rw[]
    >- EVAL_TAC
    >- EVAL_TAC>>
    metis_tac[])>>
  xapp>>xsimpl>>
  qexistsl_tac[`T`,`T`]>>
  rpt (first_x_assum (irule_at Any))>>
  gvs[heenum_res_def]>>
  every_case_tac>>
  gvs[OPTION_TYPE_def]>>
  rw[]
  >- EVAL_TAC
  >- EVAL_TAC>>
  metis_tac[]
QED

(* Output check against the table *)

(* The marks of the core slots: one byte per id *)
Definition marks_bytes_def:
  marks_bytes mk = MAP (λb. if b then w8o else w8z) mk
End

(* Marks every id from place j up to the first free place, trying at most
  fuel places, whose slot (core only) matches c; whether there is one, or
  found *)
Quote add_cakeml:
  fun ht_mark_arr fml c tbl j fuel mk found =
  if fuel = 0 then found
  else
    let val i = Unsafe.sub tbl j in
      if i = 0 then found
      else
        let
          val found =
            if eq_stored c (lookup_core_only_arr True fml i) then
              ((if i < Word8Array.length mk then Unsafe.w8update mk i w8o
                else ());
               True)
            else found
        in
          ht_mark_arr fml c tbl (ht_next (Array.length tbl) j) (fuel - 1) mk
            found
        end
    end
End

Theorem ht_mark_arr_spec:
  ∀fuel fuelv j jv mk found foundv.
  constraint_TYPE c cv ∧
  NUM j jv ∧ NUM fuel fuelv ∧
  j < LENGTH tbl ∧
  BOOL found foundv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "ht_mark_arr" (get_ml_prog_state()))
    [fmlv; cv; tblv; jv; fuelv; mkv; foundv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM tblv tbl *
      W8ARRAY mkv (marks_bytes mk))
    (POSTv v.
      ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM tblv tbl *
      W8ARRAY mkv (marks_bytes (ht_mark fmlls c tbl j fuel mk)) *
      &BOOL (found ∨ ht_mem T fmlls c tbl j fuel) v)
Proof
  Induct>>
  rw[]>>
  xcf "ht_mark_arr" (get_ml_prog_state ())>>
  simp[Once ht_mark_def,Once ht_mem_def]
  >- (
    xlet_autop>>
    xif>>
    qexists_tac`T`>>simp[]>>
    xvar>>xsimpl)>>
  xlet_autop>>
  xif>>
  qexists_tac`F`>>simp[]>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_unsafe_sub_spec))
  >- xsimpl>>
  xlet_autop>>
  xif
  >- (
    xvar>>xsimpl)>>
  xlet_autop>>
  assume_tac BOOL_True_Conv>>
  xlet_autop>>
  qpat_x_assum`fslot_TYPE (lookup_core_only_list _ _ _) _`
    (strip_assume_tac o REWRITE_RULE[fslot_TYPE_def])>>
  qabbrev_tac`i = EL j tbl`>>
  qabbrev_tac`s = lookup_core_only_list T fmlls i`>>
  qabbrev_tac`mk1 = if eq_stored c s then LUPDATE T i mk else mk`>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM tblv tbl *
    W8ARRAY mkv (marks_bytes mk) * &BOOL (eq_stored c s) v`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`s`,`c`]>>
    simp[eq_stored_pre])>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM tblv tbl *
    W8ARRAY mkv (marks_bytes mk1) * &BOOL (found ∨ eq_stored c s) v`
  >- (
    gvs[Abbr`mk1`]>>
    xif
    >- (
      xlet_auto
      >- (xsimpl>>metis_tac[])>>
      xlet_autop>>
      xlet`POSTv u. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM tblv tbl *
        W8ARRAY mkv (marks_bytes (LUPDATE T i mk))`
      >- (
        xif
        >- (
          assume_tac w8o_v_thm>>
          xapp>>xsimpl>>
          simp[marks_bytes_def,LUPDATE_MAP]>>
          qexistsl_tac[`w8o`,`i`]>>
          gvs[marks_bytes_def])>>
        `LUPDATE T i mk = mk` by
          gvs[LIST_EQ_REWRITE,EL_LUPDATE,marks_bytes_def]>>
        xcon>>xsimpl)>>
      xcon>>xsimpl)>>
    xvar>>xsimpl)>>
  rpt xlet_autop>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_length_spec))
  >- xsimpl>>
  rpt xlet_autop>>
  xapp>>
  qexistsl_tac[`emp`,`mk1`,`ht_next (LENGTH tbl) j`,`found ∨ eq_stored c s`]>>
  xsimpl>>
  gvs[ht_next_def]>>
  simp[DISJ_ASSOC]
QED

(* Marks every core slot in the table that matches a constraint of cs; res
  is the first constraint so far without a match, printed *)
Quote add_cakeml:
  fun ht_marks_arr fml tbl mk cs res =
  case cs of [] => res
  | c::cs =>
    let
      val n = Array.length tbl
      val found = ht_mark_arr fml c tbl (hash_constraint c mod n) n mk False
    in
      case res of
        None =>
        if found then ht_marks_arr fml tbl mk cs None
        else ht_marks_arr fml tbl mk cs (Some (npbc_constr_string c))
      | _ => ht_marks_arr fml tbl mk cs res
    end
End

Theorem ht_marks_arr_spec:
  ∀cs csv mk res resv.
  tbl ≠ [] ∧
  LIST_TYPE constraint_TYPE cs csv ∧
  OPTION_TYPE STRING_TYPE res resv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "ht_marks_arr" (get_ml_prog_state()))
    [fmlv; tblv; mkv; csv; resv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM tblv tbl *
      W8ARRAY mkv (marks_bytes mk))
    (POSTv v.
      ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM tblv tbl *
      W8ARRAY mkv (marks_bytes (ht_marks fmlls tbl cs mk)) *
      & ∃err.
        OPTION_TYPE STRING_TYPE
          (if res = NONE ∧ ht_include fmlls tbl cs then NONE else SOME err) v)
Proof
  Induct>>
  rw[]>>
  xcf "ht_marks_arr" (get_ml_prog_state ())>>
  fs[LIST_TYPE_def,ht_marks_def,ht_include_def]>>
  xmatch
  >- (
    xvar>>xsimpl>>
    Cases_on`res`>>gvs[OPTION_TYPE_def]>>
    metis_tac[])>>
  `hash_constraint h MOD LENGTH tbl < LENGTH tbl` by (
    Cases_on`tbl`>>gvs[])>>
  xlet_auto_spec (SOME (Q.ISPEC`NUM` ARRAY_OF_length_spec))
  >- xsimpl>>
  rpt xlet_autop>>
  qabbrev_tac`mk1 =
    ht_mark fmlls h tbl (hash_constraint h MOD LENGTH tbl) (LENGTH tbl) mk`>>
  xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM tblv tbl *
    W8ARRAY mkv (marks_bytes mk1) *
    &BOOL (ht_probe T fmlls h (hash_constraint h) tbl) v`
  >- (
    xapp>>xsimpl>>
    qexistsl_tac[`emp`,`tbl`,`mk`,`hash_constraint h MOD LENGTH tbl`,
      `LENGTH tbl`,`F`,`fmlls`,`h`]>>
    simp[Abbr`mk1`,ht_probe_def]>>
    xsimpl>>
    EVAL_TAC)>>
  Cases_on`res`>>gvs[OPTION_TYPE_def]>>
  xmatch
  >- (
    xif
    >- (
      xlet_autop>>
      xapp>>
      qexistsl_tac[`emp`,`NONE`,`mk1`]>>
      simp[OPTION_TYPE_def]>>
      xsimpl>>
      metis_tac[])>>
    rpt xlet_autop>>
    xapp>>
    qexistsl_tac[`emp`,`SOME (npbc_constr_string h)`,`mk1`]>>
    simp[OPTION_TYPE_def]>>
    xsimpl>>
    metis_tac[])>>
  xapp>>
  qexistsl_tac[`emp`,`SOME x`,`mk1`]>>
  simp[OPTION_TYPE_def]>>
  xsimpl
QED

(* The core slot of the largest id below n that is not marked, printed *)
Quote add_cakeml:
  fun all_marked_arr fml mk n =
  if n = 0 then None
  else
    let val n1 = n - 1 in
      case lookup_core_only_arr True fml n1 of
        Empty => all_marked_arr fml mk n1
      | s =>
        if Word8Array.sub mk n1 = w8z then Some (npbc_constr_string (dec s))
        else all_marked_arr fml mk n1
    end
End

Theorem all_marked_arr_spec:
  ∀n nv.
  NUM n nv ∧
  n ≤ LENGTH mk
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "all_marked_arr" (get_ml_prog_state()))
    [fmlv; mkv; nv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * W8ARRAY mkv (marks_bytes mk))
    (POSTv v.
      ARRAY_OF fslot_TYPE fmlv fmlls * W8ARRAY mkv (marks_bytes mk) *
      & ∃err.
        OPTION_TYPE STRING_TYPE
          (if all_marked fmlls mk n then NONE else SOME err) v)
Proof
  Induct
  >- (
    rw[]>>
    xcf "all_marked_arr" (get_ml_prog_state ())>>
    simp[Once all_marked_def]>>
    xlet_autop>>
    xif>>
    qexists_tac`T`>>simp[]>>
    xcon>>xsimpl>>
    simp[OPTION_TYPE_def])>>
  rw[]>>
  xcf "all_marked_arr" (get_ml_prog_state ())>>
  simp[Once all_marked_def]>>
  xlet_autop>>
  xif>>
  qexists_tac`F`>>simp[]>>
  xlet_autop>>
  xlet_autop>>
  assume_tac BOOL_True_Conv>>
  xlet_autop>>
  qpat_x_assum`fslot_TYPE (lookup_core_only_list _ _ _) _`
    (strip_assume_tac o REWRITE_RULE[fslot_TYPE_def])>>
  Cases_on`lookup_core_only_list T fmlls n`>>
  gvs[SLOT_TYPE_def]
  >- (
    xmatch>>
    xapp>>simp[])>>
  rename1`lookup_core_only_list T fmlls n = Stored cs vs d mc sm cb h`>>
  xmatch>>
  assume_tac w8z_v_thm>>
  xlet_auto
  >- (xsimpl>>simp[marks_bytes_def])>>
  xlet_autop>>
  `EL n (marks_bytes mk) = w8z ⇔ ¬EL n mk` by (
    simp[marks_bytes_def,EL_MAP]>>
    rw[]>>EVAL_TAC)>>
  gvs[]>>
  xif
  >- (
    xlet`POSTv cv. ARRAY_OF fslot_TYPE fmlv fmlls *
      W8ARRAY mkv (marks_bytes mk) *
      &constraint_TYPE (dec (Stored cs vs d mc sm cb h)) cv`
    >- (
      xapp>>xsimpl>>
      qexists_tac`Stored cs vs d mc sm cb h`>>
      simp[SLOT_TYPE_def,dec_pre])>>
    xlet_autop>>
    xcon>>xsimpl>>
    simp[OPTION_TYPE_def]>>
    metis_tac[])>>
  xapp>>xsimpl
QED

val _ = register_type ``:output``

Definition print_opt_string_def:
  (print_opt_string NONE = «T») ∧
  (print_opt_string (SOME s) = s)
End

val res = cml_trans print_opt_string_def;

Definition derivable_res_def:
  derivable_res (dbound :int option) b2opt =
  let b1 = (dbound = NONE) in
  let b2 = (b2opt = NONE) in
  if b1 ∧ b2 then NONE
  else SOME (
      «output DERIVABLE check failed:» ^
      « [dbound = NONE] » ^ bool_to_string b1 ^
      « [core in output] » ^ print_opt_string b2opt)
End

val res = cml_trans derivable_res_def;

Definition equisatisfiable_res_def:
  equisatisfiable_res
    (bound:int option) (dbound:int option) chk b2opt b3opt =
  let b11 = (bound = NONE) in
  let b12 = (dbound = NONE) in
  let b2 = (b2opt = NONE) in
  let b3 = (b3opt = NONE) in
  if b11 ∧ b12 ∧ chk ∧ b2 ∧ b3
  then NONE
    else SOME (
      «output EQUISATISFIABLE check failed:» ^
      « [bound = NONE] » ^ bool_to_string b11 ^
      « [dbound = NONE] » ^ bool_to_string b12 ^
      « [checked deletion] » ^ bool_to_string chk ^
      « [core in output] » ^ print_opt_string b2opt ^
      « [output in core] » ^ print_opt_string b3opt
  )
End

val res = cml_trans equisatisfiable_res_def;

val res = cml_trans npbc_checkTheory.opt_eq_obj_def;

Definition opt_err_obj_check_string_def:
  (opt_err_obj_check_string (SOME fc) (SOME fc') =
    err_obj_check_string (SOME fc) fc') ∧
  (opt_err_obj_check_string _ _ = «missing objective»)
End

val res = cml_trans opt_err_obj_check_string_def;

Definition equioptimal_res_def:
  equioptimal_res
    (bound:int option) (dbound:int option) chk
    obj obj' b2opt b3opt =
  let b11 = opt_le bound dbound in
  let b12 = opt_eq_obj obj obj' in
  let b12s =
    if b12 then «T» else opt_err_obj_check_string obj obj' in
  let b2 = (b2opt = NONE) in
  let b3 = (b3opt = NONE) in
  if b11 ∧ b12 ∧ chk ∧ b2 ∧ b3
  then NONE
    else SOME (
      «output EQUIOPTIMAL check failed:» ^
      « [bound <= dbound]: » ^ bool_to_string b11 ^
      « [obj = output obj]: » ^ b12s ^
      « [checked deletion]: » ^ bool_to_string chk ^
      « [core in output] » ^ print_opt_string b2opt ^
      « [output in core] » ^ print_opt_string b3opt
  )
End

val res = cml_trans equioptimal_res_def;

Definition pres_string_def:
  (pres_string (xs:num_set) =
    concatWith « » (MAP (toString o FST) (toAList xs)))
End

(* Add a checking command? *)
Definition err_pres_string_def:
  err_pres_string pres pres' =
  case pres of NONE => «projection set check failed, no projection set available»
  | SOME pres =>
    concat[
    «projection set check failed, expect: »;
    pres_string pres';
    « got: »;
    pres_string pres]
End

Definition opt_err_pres_string_def:
  (opt_err_pres_string (SOME pres) (SOME pres') =
    err_pres_string (SOME pres) pres') ∧
  (opt_err_pres_string _ _ = «missing projection set»)
End

val res = cml_trans pres_string_def;
val res = cml_trans err_pres_string_def;
val res = cml_trans opt_err_pres_string_def;

val res = cml_trans npbc_checkTheory.opt_eq_obj_opt_def;
val res = cml_trans npbc_checkTheory.opt_eq_pres_def;

Definition equisolvable_res_def:
  equisolvable_res
    (bound:int option) (dbound:int option) chk
    obj obj' (pres:num_set option) pres' b2opt b3opt =
  let b11 = opt_le bound dbound in
  let b12 = opt_eq_obj_opt obj obj' in
  let b12s =
    if b12 then «T» else opt_err_obj_check_string obj obj' in
  let b2 = (b2opt = NONE) in
  let b3 = (b3opt = NONE) in
  let b4 = opt_eq_pres pres pres' in
  let b4s =
    if b4 then «T» else opt_err_pres_string pres pres' in
  if b11 ∧ b12 ∧ chk ∧ b2 ∧ b3 ∧ b4
  then NONE
    else SOME (
      «output EQUISOLVABLE check failed:» ^
      « [bound <= dbound]: » ^ bool_to_string b11 ^
      « [obj = output obj (if present)]: » ^ b12s ^
      « [pres = output pres]: » ^ b4s ^
      « [checked deletion]: » ^ bool_to_string chk ^
      « [core in output] » ^ print_opt_string b2opt ^
      « [output in core] » ^ print_opt_string b3opt
  )
End

val res = cml_trans equisolvable_res_def;

Quote add_cakeml:
  fun check_output_arr fml inds id ht
    pres obj bound dbound chk fml' pres' obj' output =
  case output of
    Nooutput => None
  | _ =>
    (case ht_fill_arr fml inds id ht of (hw,(a,(d,tbl))) =>
    case output of
      Derivable =>
      (* no marks: ht_mark_arr marks only ids below the mark array's length *)
      derivable_res dbound
        (ht_marks_arr fml tbl (Word8Array.array 0 w8z) fml' None)
    | _ =>
      let
        val mk = Word8Array.array id w8z
        val b2 = ht_marks_arr fml tbl mk fml' None
        val b3 = all_marked_arr fml mk id
      in
        case output of
          Equisatisfiable => equisatisfiable_res bound dbound chk b2 b3
        | Equioptimal => equioptimal_res bound dbound chk obj obj' b2 b3
        | Equisolvable =>
          equisolvable_res bound dbound chk obj obj' pres pres' b2 b3
      end)
End

val PBC_OUTPUT_TYPE_def = theorem"PBC_OUTPUT_TYPE_def";

Theorem check_output_arr_spec:
  (LIST_TYPE NUM) inds indsv ∧
  NUM id idv ∧
  ht_TYPE (hw,a,d,bksv) htv ∧
  obj_TYPE obj objv ∧
  pres_TYPE pres presv ∧
  OPTION_TYPE INT bound boundv ∧
  OPTION_TYPE INT dbound dboundv ∧
  BOOL chk chkv ∧
  PBC_OUTPUT_TYPE output outputv ∧
  LIST_TYPE constraint_TYPE fmlt fmltv ∧
  obj_TYPE objt objtv ∧
  pres_TYPE prest prestv
  ⇒
  app (p : 'ffi ffi_proj)
    ^(fetch_v "check_output_arr" (get_ml_prog_state()))
    [fmlv; indsv; idv; htv; presv; objv; boundv; dboundv; chkv;
      fmltv; prestv; objtv; outputv]
    (ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM bksv bksls)
    (POSTv v.
        ARRAY_OF fslot_TYPE fmlv fmlls *
        &(
        ∃s.
        OPTION_TYPE STRING_TYPE
        (if check_output_list fmlls inds id (hw,a,d,bksls) pres obj
          bound dbound chk fmlt prest objt output
         then NONE else SOME s) v))
Proof
  rw[]>>
  xcf"check_output_arr"(get_ml_prog_state ())>>
  Cases_on`output`>>
  fs[check_output_list_def,PBC_OUTPUT_TYPE_def]>>
  xmatch
  >- (xcon>>xsimpl>>simp[OPTION_TYPE_def])>>
  (xlet_auto >- (xsimpl>>metis_tac[SEP_IMP_REFL,SEP_IMP_REFL_gc,STAR_COMM]))>>
  gvs[PAIR_TYPE_def]>>
  rename1`ARRAY_OF NUM bksv1 bksls1`>>
  assume_tac w8z_v_thm>>
  xmatch>>
  xmatch
  >- (
    xlet_autop>>
    xlet_autop>>
    qmatch_goalsub_rename_tac`W8ARRAY mkv _`>>
    xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM bksv1 bksls1 *
      W8ARRAY mkv (marks_bytes (ht_marks fmlls bksls1 fmlt [])) *
      & ∃err. OPTION_TYPE STRING_TYPE
        (if ht_include fmlls bksls1 fmlt then NONE else SOME err) v`
    >- (
      xapp>>xsimpl>>
      qexistsl_tac[`emp`,`bksls1`,`NONE`,`[]`,`fmlls`,`fmlt`]>>
      simp[OPTION_TYPE_def,marks_bytes_def]>>
      xsimpl)>>
    xapp>>
    qexistsl_tac[`ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM bksv1 bksls1 *
        W8ARRAY mkv (marks_bytes (ht_marks fmlls bksls1 fmlt []))`,
      `if ht_include fmlls bksls1 fmlt then NONE else SOME err`,`dbound`]>>
    xsimpl>>
    rw[derivable_res_def]>>
    metis_tac[])>>
  xlet_autop>>
  `REPLICATE id w8z = marks_bytes (REPLICATE id F)` by
    simp[marks_bytes_def]>>
  xlet_autop>>
  qmatch_goalsub_rename_tac`W8ARRAY mkv _`>>
  qpat_x_assum`REPLICATE _ _ = _` SUBST_ALL_TAC>>
  (
    xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM bksv1 bksls1 *
      W8ARRAY mkv (marks_bytes (ht_marks fmlls bksls1 fmlt (REPLICATE id F))) *
      & ∃err. OPTION_TYPE STRING_TYPE
        (if ht_include fmlls bksls1 fmlt then NONE else SOME err) v`
    >- (
      xapp>>xsimpl>>
      qexistsl_tac[`emp`,`bksls1`,`NONE`,`REPLICATE id F`,`fmlls`,`fmlt`]>>
      simp[OPTION_TYPE_def]>>
      xsimpl))>>
  qabbrev_tac`mk = ht_marks fmlls bksls1 fmlt (REPLICATE id F)`>>
  `id ≤ LENGTH mk` by
    simp[Abbr`mk`,LENGTH_ht_marks]>>
  (
    xlet`POSTv v. ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM bksv1 bksls1 *
      W8ARRAY mkv (marks_bytes mk) *
      & ∃err. OPTION_TYPE STRING_TYPE
        (if all_marked fmlls mk id then NONE else SOME err) v`
    >- (
      xapp>>xsimpl>>
      qexistsl_tac[`ARRAY_OF NUM bksv1 bksls1`,`id`,`mk`,`fmlls`]>>
      simp[]>>
      xsimpl))>>
  xmatch>>
  xapp
  >- (
    qexistsl_tac[`ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM bksv1 bksls1 *
        W8ARRAY mkv (marks_bytes mk)`,
      `if all_marked fmlls mk id then NONE else SOME err'`,
      `if ht_include fmlls bksls1 fmlt then NONE else SOME err`,
      `chk`,`dbound`,`bound`]>>
    xsimpl>>
    rw[equisatisfiable_res_def]>>
    metis_tac[])
  >- (
    qexistsl_tac[`ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM bksv1 bksls1 *
        W8ARRAY mkv (marks_bytes mk)`,
      `if all_marked fmlls mk id then NONE else SOME err'`,
      `if ht_include fmlls bksls1 fmlt then NONE else SOME err`,
      `objt`,`obj`,`chk`,`dbound`,`bound`]>>
    xsimpl>>
    rw[equioptimal_res_def]>>
    metis_tac[])>>
  qexistsl_tac[`ARRAY_OF fslot_TYPE fmlv fmlls * ARRAY_OF NUM bksv1 bksls1 *
      W8ARRAY mkv (marks_bytes mk)`,
    `if all_marked fmlls mk id then NONE else SOME err'`,
    `if ht_include fmlls bksls1 fmlt then NONE else SOME err`,
    `prest`,`pres`,`objt`,`obj`,`chk`,`dbound`,`bound`]>>
  xsimpl>>
  rw[equisolvable_res_def]>>
  metis_tac[]
QED
