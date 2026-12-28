(*
  Conversion of decimal literals, such as 4.0 and ~0.25, to the bits of
  the nearest 64-bit float.
*)
Theory ml_double
Ancestors
  mlstring binary_ieee machine_ieee ASCIInumbers real
Libs
  preamble realLib

(* -------------------------------------------------------------------------
   Definitions
   ------------------------------------------------------------------------- *)

(* halves q until it fits in 53 bits, doubling d at each step *)
Definition find_scale_def[nocompute]:
  find_scale (q:num) (s:num) (d:num) =
    if q < 9007199254740992 (* 2 ** 53 *) then (s,d)
    else find_scale (q DIV 2) (s + 1) (2 * d)
End

(* The bits of the non-negative 64-bit float that is nearest to n / d. Here
   n / d is measured in units of 2 ** -1074, the smallest positive float. *)
Definition frac_to_bits_def:
  frac_to_bits n d =
    let n1 = n * 2 ** 1074 in
    let (s,d1) = find_scale (n1 DIV d) 0 d in
    let q = n1 DIV d1 in
    let r = 2 * (n1 MOD d1) in
    let q1 = if d1 < r ∨ r = d1 ∧ q MOD 2 = 1 then q + 1 else q in
    let bits = s * 4503599627370496 (* 2 ** 52 *) + q1 in
      if bits < 9218868437227405312 (* infinity *) then bits
      else 9218868437227405312
End

(* reads the digits after the decimal point *)
Definition read_fraction_def:
  read_fraction [] n d = (n:num,d:num) ∧
  read_fraction (c::cs) n d =
    read_fraction cs (10 * n + (ORD c - 48)) (10 * d)
End

(* reads digits with an optional decimal point as a fraction *)
Definition read_decimal_def:
  read_decimal [] n = (n:num,1:num) ∧
  read_decimal (c::cs) n =
    if c = #"." then read_fraction cs n 1
    else read_decimal cs (10 * n + (ORD c - 48))
End

Definition string_to_fp64_def:
  string_to_fp64 s =
    case explode s of
    | [] => 0w:word64
    | (c::cs) =>
        if c = #"~" then
          let (n,d) = read_decimal cs 0 in
            n2w (9223372036854775808 (* sign bit *) + frac_to_bits n d)
        else
          let (n,d) = read_decimal (c::cs) 0 in
            n2w (frac_to_bits n d)
End

(* -------------------------------------------------------------------------
   Correctness of rounding
   ------------------------------------------------------------------------- *)

(* miscTheory hides abs over the reals *)
Overload abs[local] = “realax$abs”

Theorem find_scale_thm[local]:
  ∀q s d s1 d1.
    find_scale q s d = (s1,d1) ⇒
    ∃k. s1 = s + k ∧ d1 = d * 2 ** k ∧
        q DIV 2 ** k < 2 ** 53 ∧
        (0 < k ⇒ 2 ** 52 ≤ q DIV 2 ** k)
Proof
  ho_match_mp_tac find_scale_ind >> rw [] >>
  pop_assum mp_tac >> simp [Once find_scale_def] >>
  IF_CASES_TAC >> gvs [] >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  qexists_tac ‘k + 1’ >>
  gvs [GSYM ADD1, EXP, DIV_DIV_DIV_MULT] >>
  Cases_on ‘k’ >> gvs [X_LE_DIV]
QED

(* a faster way to evaluate find_scale in the logic *)
Theorem find_scale_compute[compute]:
  find_scale q s d =
    if q < 9007199254740992 then (s,d) else
      let k = LOG2 q - 52 in (s + k, d * 2 ** k)
Proof
  Cases_on ‘q < 9007199254740992’ >- simp [Once find_scale_def] >>
  Cases_on ‘find_scale q s d’ >>
  drule find_scale_thm >> strip_tac >>
  Cases_on ‘k = 0’ >- gvs [] >>
  ‘LOG2 q = k + 52’ by
    (irule bitTheory.LOG2_UNIQUE >>
     gvs [X_LE_DIV, DIV_LT_X, EXP_ADD, ADD1]) >>
  simp []
QED

(* the float with a given sign and given bits in the other fields *)
Definition bits_to_float_def:
  bits_to_float sg b =
    <| Sign := sg; Exponent := n2w (b DIV 2 ** 52);
       Significand := n2w (b MOD 2 ** 52) |> : (52,11) float
End

Theorem bits_cases[local]:
  q1 ≤ 2 ** 53 ∧ (0 < s ⇒ 2 ** 52 ≤ q1) ⇒
  let b = s * 2 ** 52 + q1 in
    (b DIV 2 ** 52 = 0 ∧ s = 0 ∧ b MOD 2 ** 52 = q1 ∧ q1 < 2 ** 52) ∨
    (b DIV 2 ** 52 = s + 1 ∧ b MOD 2 ** 52 = q1 - 2 ** 52 ∧
     2 ** 52 ≤ q1 ∧ q1 < 2 ** 53) ∨
    (b DIV 2 ** 52 = s + 2 ∧ b MOD 2 ** 52 = 0 ∧ q1 = 2 ** 53)
Proof
  rw [] >>
  Cases_on ‘q1 < 4503599627370496’ >- gvs [LESS_DIV_EQ_ZERO] >>
  Cases_on ‘q1 = 9007199254740992’ >- gvs [] >>
  qspecl_then [‘q1’,‘4503599627370496’] mp_tac (GSYM SUB_MOD) >>
  simp [DIV_EQ_X]
QED

Theorem bits_to_float_props[local]:
  q1 ≤ 2 ** 53 ∧ (0 < s ⇒ 2 ** 52 ≤ q1) ∧
  s * 2 ** 52 + q1 < 2047 * 2 ** 52 ⇒
  let f = bits_to_float 0w (s * 2 ** 52 + q1) in
  let u = 2 pow s / 2 pow 1074 in
    float_value f = Float (&q1 * u) ∧
    ULP (f.Exponent,(:52)) = (if q1 = 2 ** 53 then 2 * u else u) ∧
    (word_lsb f.Significand ⇒ ODD q1) ∧
    (f.Significand = 0w ∧ f.Exponent ≠ 1w ⇒
     q1 = 0 ∨ q1 = 2 ** 53 ∨ q1 = 2 ** 52 ∧ 0 < s)
Proof
  strip_tac >>
  drule_all bits_cases >> simp_tac bool_ss [LET_THM] >> strip_tac >>
  asm_rewrite_tac [bits_to_float_def]
  >- suspend "sub"
  >- suspend "norm"
  >- suspend "carry"
QED

Resume bits_to_float_props[sub]:
  gvs [] >>
  simp [float_value_def, float_to_real_def, ULP_def, word_lsb_n2w]
QED

Resume bits_to_float_props[norm]:
  ‘∃a. q1 = 2 ** 52 + a’ by metis_tac [LESS_EQ_EXISTS] >>
  gvs [] >>
  simp [float_value_def, float_to_real_def, ULP_def, word_lsb_n2w,
        REAL_POW_ADD, ODD_ADD, word_2comp_n2w] >>
  rewrite_tac [GSYM REAL_OF_NUM_ADD, REAL_POW_INV, EVAL “2 pow 1074”] >>
  simp [REAL_ADD_LDISTRIB]
QED

Resume bits_to_float_props[carry]:
  gvs [] >>
  simp [float_value_def, float_to_real_def, ULP_def, word_lsb_n2w,
        REAL_POW_ADD, word_2comp_n2w]
QED

Finalise bits_to_float_props;

Theorem div_split[local]:
  0 < d ⇒ &(q * d + r) / &d = &q + &r / &d : real
Proof
  strip_tac >>
  rewrite_tac [GSYM REAL_OF_NUM_ADD, GSYM REAL_OF_NUM_MUL] >>
  simp [REAL_EQ_LDIV_EQ, REAL_ADD_RDISTRIB]
QED

(* q1 is n / d rounded to the nearest number, with ties going to even numbers *)
Theorem round_div[local]:
  0 < d ∧
  q1 = (if d < 2 * (n MOD d) ∨ 2 * (n MOD d) = d ∧ (n DIV d) MOD 2 = 1
        then n DIV d + 1 else n DIV d) ⇒
  2 * abs (&q1 - &n / &d) ≤ 1r ∧
  (2 * abs (&q1 - &n / &d) = 1r ⇒ ¬ODD q1) ∧
  &(n DIV d) ≤ &n / &d :real ∧ &n / &d < &(n DIV d) + 1r
Proof
  strip_tac >>
  drule DIVISION >> disch_then (qspec_then ‘n’ strip_assume_tac) >>
  qabbrev_tac ‘q = n DIV d’ >> qabbrev_tac ‘r = n MOD d’ >>
  ‘&n / &d = &q + &r / &d : real’ by metis_tac [div_split] >>
  ‘0 ≤ &r / &d : real ∧ &r / &d < 1 : real’ by simp [] >>
  ‘d < 2 * r ⇔ 1 < 2 * (&r / &d : real)’ by simp [] >>
  ‘2 * r = d ⇔ 2 * (&r / &d) = 1r’ by simp [] >>
  ‘ODD q ⇔ q MOD 2 = 1’ by simp [bitTheory.ODD_MOD2_LEM] >>
  qabbrev_tac ‘f = &r / &d : real’ >>
  qpat_x_assum ‘n = _’ kall_tac >>
  asm_rewrite_tac [] >>
  IF_CASES_TAC >> rewrite_tac [GSYM REAL_OF_NUM_ADD, ODD_ADD] >>
  asm_rewrite_tac [] >> rpt strip_tac >> gvs [] >>
  full_simp_tac bool_ss [GSYM REAL_OF_NUM_ADD] >>
  CCONTR_TAC >> REAL_ASM_ARITH_TAC
QED

Theorem float_consts[local]:
  ulp (:52 # 11) = 1 / 2 pow 1074 ∧
  threshold (:52 # 11) = (2 pow 53 - 1 / 2) * (2 pow 2045 / 2 pow 1074)
Proof
  simp [ulp_def, ULP_def, threshold_def, REAL_SUB_LDISTRIB]
QED

Theorem frac_rescale[local]:
  0 < d ⇒
  &(n * 2 ** a) / &(d * 2 ** k) * (2 pow k / 2 pow a) = &n / &d : real
Proof
  strip_tac >>
  rewrite_tac [GSYM REAL_OF_NUM_MUL, GSYM REAL_OF_NUM_POW] >>
  ‘2 pow a ≠ 0 ∧ 2 pow k ≠ 0 ∧ &d ≠ 0r’ by simp [] >>
  qabbrev_tac ‘x = 2 pow a’ >> qabbrev_tac ‘y = 2 pow k’ >>
  simp [real_div, REAL_INV_MUL', AC REAL_MUL_ASSOC REAL_MUL_COMM]
QED

(* frac_to_bits before the check for overflow *)
Theorem frac_to_bits_props[local]:
  0 < d ⇒
  ∃s q q1 t.
    frac_to_bits n d =
      (if s * 2 ** 52 + q1 < 2047 * 2 ** 52
       then s * 2 ** 52 + q1 else 2047 * 2 ** 52) ∧
    &n / &d = t * (2 pow s / 2 pow 1074) ∧
    q < 2 ** 53 ∧ (0 < s ⇒ 2 ** 52 ≤ q) ∧
    q ≤ q1 ∧ q1 ≤ q + 1 ∧
    &q ≤ t ∧ t < &q + 1r ∧
    2 * abs (&q1 - t) ≤ 1r ∧ (2 * abs (&q1 - t) = 1r ⇒ ¬ODD q1)
Proof
  strip_tac >> rewrite_tac [frac_to_bits_def] >>
  qabbrev_tac ‘m = n * 2 ** 1074’ >>
  simp_tac std_ss [LET_THM] >>
  pairarg_tac >> asm_simp_tac std_ss [] >>
  drule find_scale_thm >> strip_tac >>
  ‘0 < d1’ by simp [] >>
  qmatch_goalsub_abbrev_tac ‘s * _ + q2’ >>
  qexistsl_tac [‘s’,‘m DIV d1’,‘q2’,‘&m / &d1’] >>
  qspecl_then [‘q2’,‘m’,‘d1’] mp_tac (Q.GENL [‘q1’,‘n’,‘d’] round_div) >>
  impl_tac >- simp [Abbr‘q2’] >> strip_tac >>
  ‘m DIV d1 ≤ q2 ∧ q2 ≤ m DIV d1 + 1’ by rw [Abbr‘q2’] >>
  asm_rewrite_tac [] >>
  conj_tac
  >- (qunabbrev_tac ‘m’ >> rewrite_tac [ADD_CLAUSES] >>
      metis_tac [frac_rescale]) >>
  gvs [DIV_DIV_DIV_MULT]
QED

Theorem round_thm[local]:
  float_value y = Float r ∧
  abs r = &q1 * u ∧ abs x = t * u ∧ abs (r - x) = abs (&q1 - t) * u ∧ 0 < u ∧
  ULP (y.Exponent,(:52)) = (if q1 = 2 ** 53 then 2 * u else u) ∧
  (word_lsb y.Significand ⇒ ODD q1) ∧
  (y.Significand = 0w ∧ y.Exponent ≠ 1w ⇒
   q1 = 0 ∨ q1 = 2 ** 53 ∨ &q1 ≤ t) ∧
  0 ≤ t ∧ 2 * abs (&q1 - t) ≤ 1r ∧ (2 * abs (&q1 - t) = 1r ⇒ ¬ODD q1) ∧
  ulp (:52 # 11) < 2 * abs x ∧ abs x < threshold (:52 # 11) ⇒
  round roundTiesToEven x = (y : (52,11) float)
Proof
  strip_tac >>
  ‘abs r ≤ abs x ⇔ &q1 ≤ t’ by simp [REAL_LE_RMUL] >>
  ‘2 * abs (&q1 - t) * u ≤ 1 * u ⇔ 2 * abs (&q1 - t) ≤ 1r’
    by simp [REAL_LE_RMUL] >>
  ‘2 * abs (&q1 - t) * u = 1 * u ⇔ 2 * abs (&q1 - t) = 1r’
    by (‘u ≠ 0’ by metis_tac [REAL_LT_REFL] >>
        asm_rewrite_tac [REAL_EQ_RMUL]) >>
  ‘2 * abs (r - x) ≤ u ∧ (2 * abs (r - x) = u ⇒ ¬ODD q1)’
    by metis_tac [REAL_MUL_ASSOC, REAL_MUL_LID] >>
  Cases_on ‘y.Significand = 0w ∧ y.Exponent ≠ 1w ∧ ¬(abs r ≤ abs x)’
  >- (
    ‘q1 = 2 ** 53’ by (CCONTR_TAC >> gvs []) >>
    irule round_roundTiesToEven0 >> fs [] >>
    REAL_ASM_ARITH_TAC) >>
  irule round_roundTiesToEven >> asm_rewrite_tac [] >>
  qexists_tac ‘r’ >> rewrite_tac [] >>
  conj_tac >- metis_tac [] >>
  IF_CASES_TAC
  >- (
    ‘¬ODD q1’ by (pop_assum SUBST1_TAC >> EVAL_TAC) >>
    conj_tac >- metis_tac [] >>
    irule REAL_LE_TRANS >> qexists_tac ‘u’ >>
    conj_tac >- first_assum ACCEPT_TAC >> simp []) >>
  metis_tac []
QED

Theorem cancel_denom[local]:
  0 < c ⇒
  (t * (a / c) < k * (b / c) ⇔ t * a < k * b : real) ∧
  (k * (b / c) ≤ t * (a / c) ⇔ k * b ≤ t * a : real)
Proof
  strip_tac >>
  ‘∀x y. x * (y / c) = (x * y) / c : real’ by simp [real_div, REAL_MUL_ASSOC] >>
  asm_rewrite_tac [] >> simp [REAL_LT_RDIV, REAL_LE_RDIV]
QED

Theorem in_range[local]:
  q < 2 ** 53 ∧ (0 < s ⇒ 2 ** 52 ≤ q) ∧ q ≤ q1 ∧ q1 ≤ q + 1 ∧
  &q ≤ t ∧ t < &q + 1r ∧
  2 * abs (&q1 - t) ≤ 1r ∧ (2 * abs (&q1 - t) = 1r ⇒ ¬ODD q1) ⇒
  if s * 2 ** 52 + q1 < 2047 * 2 ** 52
  then t * (2 pow s / 2 pow 1074) < threshold (:52 # 11)
  else threshold (:52 # 11) ≤ t * (2 pow s / 2 pow 1074)
Proof
  strip_tac >> rewrite_tac [float_consts] >>
  ‘0 < 2 pow 1074 ∧ 0 < 2 pow 2045’ by simp [] >>
  ‘0 ≤ t’ by (irule REAL_LE_TRANS >> first_assum $ irule_at Any >> simp []) >>
  asm_simp_tac bool_ss [cancel_denom] >>
  Cases_on ‘s < 2045’
  >- suspend "small" >>
  Cases_on ‘s = 2045’
  >- suspend "edge"
  >- suspend "large"
QED

Resume in_range[small]:
  ‘s * 2 ** 52 + q1 < 2047 * 2 ** 52’ by gvs [] >>
  asm_rewrite_tac [] >>
  irule REAL_LET_TRANS >> qexists_tac ‘2 pow 53 * 2 pow 2044’ >>
  conj_tac >- simp [] >>
  irule REAL_LE_MUL2 >> asm_rewrite_tac [] >>
  conj_tac
  >- (irule REAL_LE_TRANS >> qexists_tac ‘&(q + 1)’ >>
      conj_tac >- (rewrite_tac [GSYM REAL_OF_NUM_ADD] >>
                   irule REAL_LT_IMP_LE >> asm_rewrite_tac []) >>
      gvs []) >>
  simp [REAL_POW_MONO]
QED

Resume in_range[edge]:
  asm_simp_tac bool_ss [REAL_LT_RMUL, REAL_LE_RMUL] >>
  ‘2045 * 2 ** 52 + q1 < 2047 * 2 ** 52 ⇔ q1 < 2 ** 53’ by simp [] >>
  asm_rewrite_tac [] >>
  ‘t ≤ &q1 + 1 / 2 ∧ &q1 - 1 / 2 ≤ t’ by
    (qpat_x_assum ‘2 * abs _ ≤ 1’ mp_tac >> REAL_ARITH_TAC) >>
  Cases_on ‘q1 < 2 ** 53’ >> asm_rewrite_tac []
  >- (
    Cases_on ‘q1 = 2 ** 53 - 1’
    >- (
      ‘ODD q1’ by (pop_assum SUBST1_TAC >> EVAL_TAC) >>
      ‘&q1 = 2 pow 53 - 1’ by simp [] >>
      ‘2 * abs (&q1 - t) ≠ 1’ by metis_tac [] >>
      qpat_x_assum ‘t ≤ _’ mp_tac >>
      ntac 2 (pop_assum mp_tac) >>
      REAL_ARITH_TAC) >>
    irule REAL_LET_TRANS >> qexists_tac ‘&q1 + 1 / 2’ >>
    ‘&(q1 + 1) ≤ 2 pow 53 - 1’ by fs [] >>
    asm_rewrite_tac [] >>
    pop_assum mp_tac >> rewrite_tac [GSYM REAL_OF_NUM_ADD] >>
    REAL_ARITH_TAC) >>
  ‘2 pow 53 ≤ &q1’ by fs [] >>
  irule REAL_LE_TRANS >> qexists_tac ‘&q1 - 1 / 2’ >>
  asm_rewrite_tac [REAL_LE_SUB_CANCEL2]
QED

Resume in_range[large]:
  ‘2 ** 52 ≤ q ∧ ¬(s * 2 ** 52 + q1 < 2047 * 2 ** 52)’ by gvs [] >>
  asm_rewrite_tac [] >>
  irule REAL_LE_TRANS >> qexists_tac ‘2 pow 52 * 2 pow 2046’ >>
  conj_tac >- simp [] >>
  irule REAL_LE_MUL2 >> simp [REAL_POW_MONO] >>
  irule REAL_LE_TRANS >> qexists_tac ‘&q’ >> fs []
QED

Finalise in_range;

Theorem not_zero[local]:
  (0 < s ⇒ 2 ** 52 ≤ q) ∧ q ≤ q1 ∧ q1 ≤ q + 1 ∧
  &q ≤ t ∧ t < &q + 1r ∧
  2 * abs (&q1 - t) ≤ 1r ∧ (2 * abs (&q1 - t) = 1r ⇒ ¬ODD q1) ⇒
  if s * 2 ** 52 + q1 = 0
  then 2 * (t * (2 pow s / 2 pow 1074)) ≤ ulp (:52 # 11)
  else ulp (:52 # 11) < 2 * (t * (2 pow s / 2 pow 1074))
Proof
  strip_tac >>
  ‘ulp (:52 # 11) = 1 * (1 / 2 pow 1074)’
    by rewrite_tac [float_consts, REAL_MUL_LID] >>
  ‘0 < 2 pow 1074’ by simp [] >>
  asm_simp_tac bool_ss [REAL_MUL_ASSOC, cancel_denom] >>
  Cases_on ‘s = 0’ >> fs []
  >- (
    qpat_x_assum ‘2 * abs _ ≤ 1’ mp_tac >>
    Cases_on ‘q1 = 0’ >> asm_rewrite_tac [] >- REAL_ARITH_TAC >>
    Cases_on ‘q1 = 1’
    >- (
      ‘ODD q1 ∧ &q1 = 1r’ by simp [] >>
      ‘2 * abs (&q1 - t) ≠ 1’ by metis_tac [] >>
      ntac 2 (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
    ‘2r ≤ &q1’ by simp [] >>
    pop_assum mp_tac >> REAL_ARITH_TAC) >>
  ‘1 ≤ t’ by (irule REAL_LE_TRANS >> qexists_tac ‘&q’ >> simp []) >>
  ‘1 * 1 ≤ t * 2 pow s’ by
    (irule REAL_LE_MUL2 >> simp [REAL_OF_NUM_POW]) >>
  pop_assum mp_tac >> REAL_ARITH_TAC
QED

Theorem bits_to_float_neg[local]:
  bits_to_float 1w b = float_negate (bits_to_float 0w b)
Proof
  simp [bits_to_float_def, float_negate_def]
QED

Theorem bits_to_float_consts[local]:
  bits_to_float 0w 0 = float_plus_zero (:52 # 11) ∧
  bits_to_float 1w 0 = float_minus_zero (:52 # 11) ∧
  bits_to_float 0w (2047 * 2 ** 52) = float_plus_infinity (:52 # 11) ∧
  bits_to_float 1w (2047 * 2 ** 52) = float_minus_infinity (:52 # 11)
Proof
  rewrite_tac [bits_to_float_neg, float_minus_zero_def,
               float_minus_infinity_def] >>
  simp [bits_to_float_def, float_plus_zero_def, float_plus_infinity_def]
QED

Theorem float_value_negate[local]:
  float_value y = Float r ⇒
  float_value (float_negate y) = Float (-r) ∧
  (float_negate y).Exponent = y.Exponent ∧
  (float_negate y).Significand = y.Significand
Proof
  rw [float_value_def, float_to_real_negate] >> gvs [float_negate_def]
QED

Theorem float_round_eq[local]:
  round m x = y ∧ float_value y = Float r ∧ r ≠ 0 ⇒
  float_round m b x = y
Proof
  rw [float_round_def, float_is_zero_def]
QED

(* frac_to_bits rounds correctly *)
Theorem frac_to_bits_thm:
  ∀sg n d.
    0 < d ⇒
    float_round roundTiesToEven sg
      (if sg then -(&n / &d) else &n / &d) =
    bits_to_float (if sg then 1w else 0w) (frac_to_bits n d)
Proof
  rpt strip_tac >>
  drule (Q.GENL [‘n’] frac_to_bits_props) >>
  disch_then (qspec_then ‘n’ strip_assume_tac) >>
  drule_all in_range >> drule_all not_zero >>
  asm_rewrite_tac [] >>
  qspecl_then [‘s’,‘q1’] mp_tac (Q.GENL [‘s’,‘q1’] bits_to_float_props) >>
  ‘0 < 2 pow s / 2 pow 1074’ by (irule REAL_LT_DIV >> simp []) >>
  qabbrev_tac ‘u = 2 pow s / 2 pow 1074’ >>
  ‘0 ≤ t’ by (irule REAL_LE_TRANS >> qexists_tac ‘&q’ >>
               asm_rewrite_tac [REAL_POS]) >>
  ‘0 ≤ t * u’ by (irule REAL_LE_MUL >> asm_rewrite_tac [] >>
                   irule REAL_LT_IMP_LE >> asm_rewrite_tac []) >>
  qabbrev_tac ‘b = s * 2 ** 52 + q1’ >>
  reverse (Cases_on ‘b < 2047 * 2 ** 52’) >> asm_rewrite_tac []
  >- suspend "overflow" >>
  Cases_on ‘b = 0’ >> asm_rewrite_tac []
  >- suspend "zero"
  >- suspend "finite"
QED

Resume frac_to_bits_thm[overflow]:
  rpt strip_tac >> Cases_on ‘sg’ >> rewrite_tac [bits_to_float_consts]
  >- (irule float_round_minus_infinity >>
      irule round_roundTiesToEven_minus_infinity >>
      asm_rewrite_tac [REAL_LE_NEG2]) >>
  irule float_round_plus_infinity >>
  irule round_roundTiesToEven_plus_infinity >>
  asm_rewrite_tac []
QED

Resume frac_to_bits_thm[zero]:
  rpt strip_tac >>
  ‘abs (t * u) = t * u’ by asm_rewrite_tac [ABS_REFL] >>
  Cases_on ‘sg’ >> rewrite_tac [bits_to_float_consts]
  >- (irule round_roundTiesToEven_is_minus_zero >>
      asm_rewrite_tac [ABS_NEG]) >>
  irule round_roundTiesToEven_is_plus_zero >>
  asm_rewrite_tac []
QED

Resume frac_to_bits_thm[finite]:
  impl_tac >- (conj_tac >- decide_tac >> strip_tac >> gvs []) >>
  simp_tac bool_ss [LET_THM] >>
  qabbrev_tac ‘y = bits_to_float 0w b’ >>
  rpt strip_tac >>
  ‘0 ≤ u’ by (irule REAL_LT_IMP_LE >> asm_rewrite_tac []) >>
  ‘q1 ≠ 0’ by
    (CCONTR_TAC >> Cases_on ‘s’ >> gvs [markerTheory.Abbrev_def]) >>
  ‘&q1 * u ≠ 0’ by
    (rewrite_tac [REAL_ENTIRE] >> metis_tac [REAL_OF_NUM_EQ, REAL_LT_REFL]) >>
  ‘y.Significand = 0w ∧ y.Exponent ≠ 1w ⇒
   q1 = 0 ∨ q1 = 2 ** 53 ∨ &q1 ≤ t’ by
    (strip_tac >> first_x_assum drule_all >> strip_tac >>
     asm_rewrite_tac [] >>
     ‘q = q1’ by gvs [] >> metis_tac []) >>
  ‘abs (&q1 * u) = &q1 * u ∧ abs (t * u) = t * u’ by
    (rewrite_tac [ABS_REFL] >> asm_rewrite_tac [] >>
     irule REAL_LE_MUL >> asm_rewrite_tac [REAL_POS]) >>
  ‘abs (&q1 * u - t * u) = abs (&q1 - t) * u’ by
    (rewrite_tac [GSYM REAL_SUB_RDISTRIB, ABS_MUL] >>
     metis_tac [ABS_REFL]) >>
  ‘bits_to_float 0w b = y’ by (qunabbrev_tac ‘y’ >> rewrite_tac []) >>
  irule float_round_eq >>
  Cases_on ‘sg’ >> asm_rewrite_tac [bits_to_float_neg]
  >- (
    drule float_value_negate >> strip_tac >>
    reverse conj_tac
    >- (qexists_tac ‘-(&q1 * u)’ >> asm_rewrite_tac [REAL_NEG_EQ0]) >>
    irule round_thm >> asm_rewrite_tac [ABS_NEG] >>
    qexistsl_tac [‘q1’,‘-(&q1 * u)’,‘t’,‘u’] >>
    ‘-(&q1 * u) - -(t * u) = -(&q1 * u - t * u)’ by REAL_ARITH_TAC >>
    asm_rewrite_tac [ABS_NEG]) >>
  reverse conj_tac
  >- (qexists_tac ‘&q1 * u’ >> asm_rewrite_tac []) >>
  irule round_thm >> asm_rewrite_tac [] >>
  qexistsl_tac [‘q1’,‘&q1 * u’,‘t’,‘u’] >>
  asm_rewrite_tac []
QED

Finalise frac_to_bits_thm;

Theorem frac_to_bits_le[local]:
  frac_to_bits n d ≤ 2047 * 2 ** 52
Proof
  simp [frac_to_bits_def] >> pairarg_tac >> rw []
QED

Theorem split_sign[local]:
  x < 2048 ⇒ (2048 + x) DIV 2 ** 11 = 1 ∧ (2048 + x) MOD 2 ** 11 = x
Proof
  strip_tac >> imp_res_tac DIV_MULT >> imp_res_tac MOD_MULT >>
  rpt (first_x_assum (qspec_then ‘1’ mp_tac)) >> simp []
QED

Theorem float_to_fp64_bits[local]:
  b ≤ 2047 * 2 ** 52 ⇒
  float_to_fp64 (bits_to_float 0w b) = n2w b ∧
  float_to_fp64 (bits_to_float 1w b) = n2w (9223372036854775808 + b)
Proof
  strip_tac >>
  ‘b DIV 2 ** 52 < 2048’ by
    (irule LESS_EQ_LESS_TRANS >> qexists_tac ‘(2047 * 2 ** 52) DIV 2 ** 52’ >>
     conj_tac >- simp [] >>
     irule DIV_LE_MONOTONE >> gvs []) >>
  once_rewrite_tac [GSYM fp64_to_float_11] >>
  rewrite_tac [fp64_to_float_float_to_fp64, fp64_to_float_n2w] >>
  ‘9223372036854775808 + b = 2048 * 2 ** 52 + b’ by simp [] >>
  asm_rewrite_tac [bitTheory.DIVMOD_2EXP_def, bitTheory.DIV_2EXP_def,
                   bitTheory.MOD_2EXP_def] >>
  ‘(2048 * 2 ** 52 + b) DIV 2 ** 52 = 2048 + b DIV 2 ** 52’
    by simp [ADD_DIV_ADD_DIV] >>
  ‘(2048 * 2 ** 52 + b) MOD 2 ** 52 = b MOD 2 ** 52’
    by (irule MOD_TIMES >> simp []) >>
  asm_rewrite_tac [bits_to_float_def] >>
  qabbrev_tac ‘x = b DIV 2 ** 52’ >>
  ‘(2048 + x) DIV 2 ** 11 = 1 ∧ (2048 + x) MOD 2 ** 11 = x’
    by metis_tac [split_sign] >>
  asm_simp_tac std_ss [LET_THM] >> simp [LESS_DIV_EQ_ZERO]
QED

(* -------------------------------------------------------------------------
   Correctness of reading
   ------------------------------------------------------------------------- *)

Theorem UNHEX_digit[local]:
  isDigit c ⇒ UNHEX c = ORD c - 48 ∧ ORD c - 48 < 10
Proof
  Cases_on ‘c’ >> rw [isDigit_def] >>
  ‘n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨
   n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57’ by decide_tac >>
  gvs [UNHEX_def]
QED

Theorem num_from_dec_string_CONS[local]:
  isDigit c ⇒
  num_from_dec_string (c::cs) =
    (ORD c - 48) * 10 ** LENGTH cs + num_from_dec_string cs
Proof
  strip_tac >> drule UNHEX_digit >>
  simp [num_from_dec_string_def, s2n_def, numposrepTheory.l2n_APPEND,
        numposrepTheory.l2n_def]
QED

Theorem num_from_dec_string_NIL[local]:
  num_from_dec_string "" = 0
Proof
  EVAL_TAC
QED

Theorem read_fraction_thm[local]:
  ∀ys n d.
    EVERY isDigit ys ⇒
    read_fraction ys n d =
      (n * 10 ** LENGTH ys + num_from_dec_string ys, d * 10 ** LENGTH ys)
Proof
  Induct >>
  rw [read_fraction_def, num_from_dec_string_CONS, num_from_dec_string_NIL,
      EXP, LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB]
QED

Theorem read_decimal_thm[local]:
  ∀xs n.
    EVERY isDigit xs ∧ EVERY isDigit ys ⇒
    read_decimal (xs ++ "." ++ ys) n =
      ((n * 10 ** LENGTH xs + num_from_dec_string xs) * 10 ** LENGTH ys +
       num_from_dec_string ys, 10 ** LENGTH ys)
Proof
  Induct >>
  rw [read_decimal_def, num_from_dec_string_CONS, num_from_dec_string_NIL,
      read_fraction_thm, EXP, LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] >>
  gvs [isDigit_def]
QED

(* A decimal literal is converted to the nearest 64-bit float. *)
Theorem string_to_fp64_thm:
  EVERY isDigit xs ∧ EVERY isDigit ys ∧
  r = &num_from_dec_string xs +
      &num_from_dec_string ys / 10 pow LENGTH ys ⇒
  string_to_fp64 (implode (xs ++ "." ++ ys)) =
    float_to_fp64 (float_round roundTiesToEven F r) ∧
  string_to_fp64 (implode ("~" ++ xs ++ "." ++ ys)) =
    float_to_fp64 (float_round roundTiesToEven T (-r))
Proof
  strip_tac >>
  qabbrev_tac ‘n = num_from_dec_string xs * 10 ** LENGTH ys +
                   num_from_dec_string ys’ >>
  ‘r = &n / &(10 ** LENGTH ys)’ by
    (qunabbrev_tac ‘n’ >> asm_rewrite_tac [REAL_OF_NUM_POW] >>
     irule (GSYM div_split) >> simp []) >>
  ‘read_decimal (xs ++ "." ++ ys) 0 = (n,10 ** LENGTH ys)’
    by simp [read_decimal_thm, Abbr ‘n’] >>
  ‘0 < 10 ** LENGTH ys’ by simp [] >>
  qspecl_then [‘F’,‘n’,‘10 ** LENGTH ys’] mp_tac frac_to_bits_thm >>
  qspecl_then [‘T’,‘n’,‘10 ** LENGTH ys’] mp_tac frac_to_bits_thm >>
  qspecl_then [‘n’,‘10 ** LENGTH ys’] assume_tac
    (Q.GENL [‘n’,‘d’] frac_to_bits_le) >>
  drule_all float_to_fp64_bits >> rpt strip_tac >>
  asm_rewrite_tac [] >> fs [string_to_fp64_def] >>
  Cases_on ‘xs’ >> fs [] >> rw [] >> fs [isDigit_def]
QED

(* -------------------------------------------------------------------------
   Tests
   ------------------------------------------------------------------------- *)

fun test s w =
  let
    val th = EVAL “string_to_fp64 ^(mlstringSyntax.mk_mlstring s)”
  in
    if aconv (rhs (concl th)) w then ()
    else failwith ("string_to_fp64 " ^ s ^ " gives " ^
                   term_to_string (rhs (concl th)))
  end;

fun zeros n = String.implode (List.tabulate (n, K #"0"));

val _ = test "4.0" “0x4010000000000000w:word64”;
val _ = test "~4.0" “0xC010000000000000w:word64”;
val _ = test "0.0" “0x0w:word64”;
val _ = test "~0.0" “0x8000000000000000w:word64”;
val _ = test "0.1" “0x3FB999999999999Aw:word64”;
val _ = test "~0.25" “0xBFD0000000000000w:word64”;
val _ = test "3.141592653589793238" “0x400921FB54442D18w:word64”;
val _ = test "16777217.0" “0x4170000010000000w:word64”;
(* ties are rounded to even *)
val _ = test "9007199254740993.0" “0x4340000000000000w:word64”;
val _ = test "9007199254740995.0" “0x4340000000000002w:word64”;
(* the smallest positive float, and a number that is rounded to zero *)
val _ = test ("0." ^ zeros 323 ^ "3") “0x1w:word64”;
val _ = test ("0." ^ zeros 323 ^ "2") “0x0w:word64”;
(* the largest float, and a number that is rounded to infinity *)
val _ = test ("17976931348623157" ^ zeros 292 ^ ".0")
             “0x7FEFFFFFFFFFFFFFw:word64”;
val _ = test ("1" ^ zeros 309 ^ ".0") “0x7FF0000000000000w:word64”;
