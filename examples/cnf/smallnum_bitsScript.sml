(*
  Facts about the bitwise operations of mlint on natural numbers: the integer
  operations that they stand for, and the bits and bounds of their results;
  and the number whose lowest 30 bits are set
*)
Theory smallnum_bits
Ancestors
  misc mlint bit integer int_bitwise
Libs
  preamble

Theorem int_bit_nonneg:
  (∀n. m ≤ n ⇒ ¬int_bit n i) ⇒ 0 ≤ i
Proof
  rw[]>>
  CCONTR_TAC>>
  `i < 0` by intLib.ARITH_TAC>>
  fs[int_bit_def]>>
  `¬BIT (m + Num (int_not i)) (Num (int_not i))` by (
    irule NOT_BIT_GT_TWOEXP>>
    irule LESS_EQ_LESS_TRANS>>
    irule_at Any X_LT_EXP_X>>
    simp[])>>
  metis_tac[LESS_EQ_ADD]
QED

Theorem not_BIT_ADD:
  x + y ≤ n ⇒ ¬BIT n x ∧ ¬BIT n y
Proof
  strip_tac>>
  `n < 2 ** n` by simp[X_LT_EXP_X]>>
  rw[]>>
  irule NOT_BIT_GT_TWOEXP>>
  simp[]
QED

Theorem int_or_smallnum_or:
  int_or (&x) (&y) = &(smallnum_or x y)
Proof
  `0 ≤ int_or (&x) (&y)` by (
    irule int_bit_nonneg>>
    qexists_tac`x + y`>>
    rw[int_bit_or,int_bit_def]>>
    metis_tac[not_BIT_ADD])>>
  simp[smallnum_or_def]
QED

Theorem int_and_smallnum_and:
  int_and (&x) (&y) = &(smallnum_and x y)
Proof
  `0 ≤ int_and (&x) (&y)` by (
    irule int_bit_nonneg>>
    qexists_tac`x + y`>>
    rw[int_bit_and,int_bit_def]>>
    metis_tac[not_BIT_ADD])>>
  simp[smallnum_and_def]
QED

Theorem int_xor_smallnum_xor:
  int_xor (&x) (&y) = &(smallnum_xor x y)
Proof
  `0 ≤ int_xor (&x) (&y)` by (
    irule int_bit_nonneg>>
    qexists_tac`x + y`>>
    rw[int_bit_xor,int_bit_def]>>
    metis_tac[not_BIT_ADD])>>
  simp[smallnum_xor_def]
QED

Theorem int_shift_smallnum_shift_left:
  int_shift (&x) (&k) = &(smallnum_shift_left x k)
Proof
  simp[int_shift_def,smallnum_shift_left_def,INT_EXP]
QED

Theorem int_shift_smallnum_shift_right:
  int_shift (&x) (-&k) = &(smallnum_shift_right x k)
Proof
  rw[int_shift_def,smallnum_shift_right_def,INT_DIV,INT_EXP]
QED

Theorem BIT_smallnum_or[simp]:
  BIT n (smallnum_or x y) ⇔ BIT n x ∨ BIT n y
Proof
  `int_bit n (&(smallnum_or x y)) ⇔ int_bit n (&x) ∨ int_bit n (&y)` by
    simp[GSYM int_or_smallnum_or,int_bit_or]>>
  fs[int_bit_def]
QED

Theorem BIT_smallnum_and[simp]:
  BIT n (smallnum_and x y) ⇔ BIT n x ∧ BIT n y
Proof
  `int_bit n (&(smallnum_and x y)) ⇔ int_bit n (&x) ∧ int_bit n (&y)` by
    simp[GSYM int_and_smallnum_and,int_bit_and]>>
  fs[int_bit_def]
QED

Theorem BIT_smallnum_xor[simp]:
  BIT n (smallnum_xor x y) ⇔ (BIT n x ⇎ BIT n y)
Proof
  `int_bit n (&(smallnum_xor x y)) ⇔ (int_bit n (&x) ⇎ int_bit n (&y))` by
    simp[GSYM int_xor_smallnum_xor,int_bit_xor]>>
  fs[int_bit_def]
QED

Theorem BIT_smallnum_shift_left[simp]:
  BIT n (smallnum_shift_left x k) ⇔ k ≤ n ∧ BIT (n - k) x
Proof
  Cases_on`k ≤ n`>>
  simp[smallnum_shift_left_def,BIT_SHIFT_THM2,BIT_SHIFT_THM3]
QED

Theorem BIT_smallnum_shift_right[simp]:
  BIT n (smallnum_shift_right x k) ⇔ BIT (n + k) x
Proof
  simp[smallnum_shift_right_def,BIT_SHIFT_THM4]
QED

Theorem lt_exp_BIT:
  x < 2 ** k ⇔ ∀n. k ≤ n ⇒ ¬BIT n x
Proof
  eq_tac>>rw[]
  >- (
    irule NOT_BIT_GT_TWOEXP>>
    irule LESS_LESS_EQ_TRANS>>
    first_x_assum (irule_at Any)>>
    simp[])>>
  CCONTR_TAC>>
  `x ≠ 0 ∧ x < 2 ** x` by (
    gvs[NOT_LESS,X_LT_EXP_X]>>
    strip_tac>>
    gvs[])>>
  metis_tac[EXISTS_BIT_IN_RANGE,NOT_LESS]
QED

Theorem smallnum_or_lt:
  x < 2 ** k ∧ y < 2 ** k ⇒ smallnum_or x y < 2 ** k
Proof
  rw[lt_exp_BIT]
QED

Theorem smallnum_and_lt:
  x < 2 ** k ⇒ smallnum_and x y < 2 ** k
Proof
  rw[lt_exp_BIT]
QED

Theorem smallnum_xor_lt:
  x < 2 ** k ∧ y < 2 ** k ⇒ smallnum_xor x y < 2 ** k
Proof
  rw[lt_exp_BIT]
QED

Theorem smallnum_shift_left_lt:
  x < 2 ** j ⇒ smallnum_shift_left x k < 2 ** (j + k)
Proof
  rw[lt_exp_BIT]
QED

Theorem smallnum_shift_right_lt:
  x < 2 ** (j + k) ⇒ smallnum_shift_right x k < 2 ** j
Proof
  rw[lt_exp_BIT]
QED

Theorem eq_BIT:
  x = y ⇔ ∀n. BIT n x ⇔ BIT n y
Proof
  metis_tac[C_BIT_11]
QED

Theorem eq_0_BIT:
  x = 0 ⇔ ∀n. ¬BIT n x
Proof
  metis_tac[BIT_ZERO,BIT_LOG2]
QED

Theorem smallnum_or_eq_0:
  smallnum_or x y = 0 ⇔ x = 0 ∧ y = 0
Proof
  rw[eq_BIT,BIT_ZERO]>>
  metis_tac[]
QED

Theorem mask_sub_eq_0:
  2 ** k - 1 - smallnum_and (2 ** k - 1) x = 0 ⇔
  ∀n. n < k ⇒ BIT n x
Proof
  `smallnum_and (2 ** k - 1) x < 2 ** k` by (
    irule smallnum_and_lt>>
    simp[])>>
  `2 ** k - 1 - smallnum_and (2 ** k - 1) x = 0 ⇔
    smallnum_and (2 ** k - 1) x = 2 ** k - 1` by simp[]>>
  simp[eq_BIT,BIT_EXP_SUB1]>>
  metis_tac[]
QED

Theorem smallnum_and_mod:
  smallnum_and x (2 ** k - 1) = x MOD 2 ** k
Proof
  Cases_on`k`>>
  rw[eq_BIT,BIT_EXP_SUB1,BIT_ZERO,GSYM BITS_ZERO3]>>
  rename1`BIT b (BITS h 0 x)`>>
  Cases_on`b ≤ h`>>
  simp[BIT_OF_BITS_THM,BIT_OF_BITS_THM2]
QED

(* 2 ** 30 - 1 *)
Definition all_ones_def:
  all_ones = 1073741823n
End

Theorem BIT_all_ones:
  BIT i all_ones ⇔ i < 30
Proof
  `all_ones = 2 ** 30 - 1` by simp[all_ones_def]>>
  pop_assum SUBST1_TAC>>
  rewrite_tac[BIT_EXP_SUB1]
QED
