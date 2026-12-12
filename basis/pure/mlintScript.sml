(*
  Pure functions for the Int module.
*)
Theory mlint
Ancestors
  mlstring mlvector toto gcd int_bitwise misc
Libs
  preamble

Definition smallnum_add_def:
  smallnum_add (x:num) y = x + y
End

Definition smallnum_add_vec_def:
  smallnum_add_vec (x:num) y (witness:'a vector) = x + y
End

Definition smallnum_add_str_def:
  smallnum_add_str (x:num) y (witness:mlstring) = x + y
End

Definition smallnum_sub_def:
  smallnum_sub (x:num) y = x - y
End

Definition smallnum_sub_vec_def:
  smallnum_sub_vec (x:num) y (witness:'a vector) = x - y
End

Definition smallnum_sub_str_def:
  smallnum_sub_str (x:num) y (witness:mlstring) = x - y
End

Definition smallnum_mul_def:
  smallnum_mul (x:num) y = x * y
End

Definition smallnum_mul_vec_def:
  smallnum_mul_vec (x:num) y (witness:'a vector) = x * y
End

Definition smallnum_mul_str_def:
  smallnum_mul_str (x:num) y (witness:mlstring) = x * y
End

Definition smallnum_div_def:
  smallnum_div (x:num) y = x DIV y
End

Definition smallnum_div_vec_def:
  smallnum_div_vec (x:num) y (witness:'a vector) = x DIV y
End

Definition smallnum_div_str_def:
  smallnum_div_str (x:num) y (witness:mlstring) = x DIV y
End

Definition smallnum_div2_def:
  smallnum_div2 (x:num) = x DIV 2
End

Definition smallnum_mod_def:
  smallnum_mod (x:num) y = x MOD y
End

Definition smallnum_mod_vec_def:
  smallnum_mod_vec (x:num) y (witness:'a vector) = x MOD y
End

Definition smallnum_mod_str_def:
  smallnum_mod_str (x:num) y (witness:mlstring) = x MOD y
End

Definition smallnum_lt_def:
  smallnum_lt (x:num) y = (x < y)
End

Definition smallnum_lt_vec_def:
  smallnum_lt_vec (x:num) y (witness:'a vector) = (x < y)
End

Definition smallnum_lt_str_def:
  smallnum_lt_str (x:num) y (witness:mlstring) = (x < y)
End

Definition smallnum_le_def:
  smallnum_le (x:num) y = (x <= y)
End

Definition smallnum_le_vec_def:
  smallnum_le_vec (x:num) y (witness:'a vector) = (x <= y)
End

Definition smallnum_le_str_def:
  smallnum_le_str (x:num) y (witness:mlstring) = (x <= y)
End

Definition smallnum_gt_def:
  smallnum_gt (x:num) y = (x > y)
End

Definition smallnum_gt_vec_def:
  smallnum_gt_vec (x:num) y (witness:'a vector) = (x > y)
End

Definition smallnum_gt_str_def:
  smallnum_gt_str (x:num) y (witness:mlstring) = (x > y)
End

Definition smallnum_ge_def:
  smallnum_ge (x:num) y = (x >= y)
End

Definition smallnum_ge_vec_def:
  smallnum_ge_vec (x:num) y (witness:'a vector) = (x >= y)
End

Definition smallnum_ge_str_def:
  smallnum_ge_str (x:num) y (witness:mlstring) = (x >= y)
End

Definition smallnum_eq_def:
  smallnum_eq (x:num) y = (x = y)
End

Definition smallnum_eq_vec_def:
  smallnum_eq_vec (x:num) y (witness:'a vector) = (x = y)
End

Definition smallnum_eq_str_def:
  smallnum_eq_str (x:num) y (witness:mlstring) = (x = y)
End

Definition smallint_add_def:
  smallint_add (x:int) y = x + y
End

Definition smallint_add_vec_def:
  smallint_add_vec (x:int) y (witness:'a vector) = x + y
End

Definition smallint_add_str_def:
  smallint_add_str (x:int) y (witness:mlstring) = x + y
End

Definition smallint_sub_def:
  smallint_sub (x:int) y = x - y
End

Definition smallint_sub_vec_def:
  smallint_sub_vec (x:int) y (witness:'a vector) = x - y
End

Definition smallint_sub_str_def:
  smallint_sub_str (x:int) y (witness:mlstring) = x - y
End

Definition smallint_mul_def:
  smallint_mul (x:int) y = x * y
End

Definition smallint_mul_vec_def:
  smallint_mul_vec (x:int) y (witness:'a vector) = x * y
End

Definition smallint_mul_str_def:
  smallint_mul_str (x:int) y (witness:mlstring) = x * y
End

Definition smallint_div_def:
  smallint_div (x:int) y = x / y
End

Definition smallint_div_vec_def:
  smallint_div_vec (x:int) y (witness:'a vector) = x / y
End

Definition smallint_div_str_def:
  smallint_div_str (x:int) y (witness:mlstring) = x / y
End

Definition smallint_mod_def:
  smallint_mod (x:int) y = x % y
End

Definition smallint_mod_vec_def:
  smallint_mod_vec (x:int) y (witness:'a vector) = x % y
End

Definition smallint_mod_str_def:
  smallint_mod_str (x:int) y (witness:mlstring) = x % y
End

Definition smallint_lt_def:
  smallint_lt (x:int) y = (x < y)
End

Definition smallint_lt_vec_def:
  smallint_lt_vec (x:int) y (witness:'a vector) = (x < y)
End

Definition smallint_lt_str_def:
  smallint_lt_str (x:int) y (witness:mlstring) = (x < y)
End

Definition smallint_le_def:
  smallint_le (x:int) y = (x <= y)
End

Definition smallint_le_vec_def:
  smallint_le_vec (x:int) y (witness:'a vector) = (x <= y)
End

Definition smallint_le_str_def:
  smallint_le_str (x:int) y (witness:mlstring) = (x <= y)
End

Definition smallint_gt_def:
  smallint_gt (x:int) y = (x > y)
End

Definition smallint_gt_vec_def:
  smallint_gt_vec (x:int) y (witness:'a vector) = (x > y)
End

Definition smallint_gt_str_def:
  smallint_gt_str (x:int) y (witness:mlstring) = (x > y)
End

Definition smallint_ge_def:
  smallint_ge (x:int) y = (x >= y)
End

Definition smallint_ge_vec_def:
  smallint_ge_vec (x:int) y (witness:'a vector) = (x >= y)
End

Definition smallint_ge_str_def:
  smallint_ge_str (x:int) y (witness:mlstring) = (x >= y)
End

Definition smallint_eq_def:
  smallint_eq (x:int) y = (x = y)
End

Definition smallint_eq_vec_def:
  smallint_eq_vec (x:int) y (witness:'a vector) = (x = y)
End

Definition smallint_eq_str_def:
  smallint_eq_str (x:int) y (witness:mlstring) = (x = y)
End

Definition smallnum_and_def:
  smallnum_and (x:num) y = Num (int_and (&x) (&y))
End

Definition smallnum_and_vec_def:
  smallnum_and_vec (x:num) y (witness:'a vector) = Num (int_and (&x) (&y))
End

Definition smallnum_and_str_def:
  smallnum_and_str (x:num) y (witness:mlstring) = Num (int_and (&x) (&y))
End

Definition smallnum_or_def:
  smallnum_or (x:num) y = Num (int_or (&x) (&y))
End

Definition smallnum_or_vec_def:
  smallnum_or_vec (x:num) y (witness:'a vector) = Num (int_or (&x) (&y))
End

Definition smallnum_or_str_def:
  smallnum_or_str (x:num) y (witness:mlstring) = Num (int_or (&x) (&y))
End

Definition smallnum_xor_def:
  smallnum_xor (x:num) y = Num (int_xor (&x) (&y))
End

Definition smallnum_xor_vec_def:
  smallnum_xor_vec (x:num) y (witness:'a vector) = Num (int_xor (&x) (&y))
End

Definition smallnum_xor_str_def:
  smallnum_xor_str (x:num) y (witness:mlstring) = Num (int_xor (&x) (&y))
End

Definition smallnum_shift_left_def:
  smallnum_shift_left (x:num) y = x * 2 ** y
End

Definition smallnum_shift_left_vec_def:
  smallnum_shift_left_vec (x:num) y (witness:'a vector) = x * 2 ** y
End

Definition smallnum_shift_left_str_def:
  smallnum_shift_left_str (x:num) y (witness:mlstring) = x * 2 ** y
End

Definition smallnum_shift_right_def:
  smallnum_shift_right (x:num) y = x DIV 2 ** y
End

Definition smallnum_shift_right_vec_def:
  smallnum_shift_right_vec (x:num) y (witness:'a vector) = x DIV 2 ** y
End

Definition smallnum_shift_right_str_def:
  smallnum_shift_right_str (x:num) y (witness:mlstring) = x DIV 2 ** y
End

Definition smallint_and_def:
  smallint_and (x:int) y = int_and x y
End

Definition smallint_and_vec_def:
  smallint_and_vec (x:int) y (witness:'a vector) = int_and x y
End

Definition smallint_and_str_def:
  smallint_and_str (x:int) y (witness:mlstring) = int_and x y
End

Definition smallint_or_def:
  smallint_or (x:int) y = int_or x y
End

Definition smallint_or_vec_def:
  smallint_or_vec (x:int) y (witness:'a vector) = int_or x y
End

Definition smallint_or_str_def:
  smallint_or_str (x:int) y (witness:mlstring) = int_or x y
End

Definition smallint_xor_def:
  smallint_xor (x:int) y = int_xor x y
End

Definition smallint_xor_vec_def:
  smallint_xor_vec (x:int) y (witness:'a vector) = int_xor x y
End

Definition smallint_xor_str_def:
  smallint_xor_str (x:int) y (witness:mlstring) = int_xor x y
End

Definition smallint_shift_def:
  smallint_shift (x:int) y = int_shift x y
End

Definition smallint_shift_vec_def:
  smallint_shift_vec (x:int) y (witness:'a vector) = int_shift x y
End

Definition smallint_shift_str_def:
  smallint_shift_str (x:int) y (witness:mlstring) = int_shift x y
End

Definition toChar_def:
  toChar digit = if digit < 10 then CHR (ORD #"0" + digit)
  else CHR (ORD #"A" + digit - 10)
End

Theorem toChar_HEX:
   d < 16 ⇒ (toChar d = HEX d)
Proof
  strip_tac \\ rpt(fs[Once NUMERAL_LESS_THM] >- EVAL_TAC)
QED

(* decimal encoding is very slightly faster if we avoid dividing large big-ints
   by 10, and instead divide them by a power of 10 that fits in 28 bits *)
Definition exp_for_dec_enc_def:
  exp_for_dec_enc = 8n
End

(* compatibility with previous version*)
Definition padLen_DEC_def:
  padLen_DEC = exp_for_dec_enc
End
Theorem padLen_DEC_eq = EVAL ``padLen_DEC``
Definition maxSmall_DEC_def1:
  maxSmall_DEC = 10n ** exp_for_dec_enc
End
Theorem maxSmall_DEC_def = EVAL ``maxSmall_DEC``

val exp_thm = EVAL ``10n ** exp_for_dec_enc``
val exp_tm = rhs (concl exp_thm)

Definition num_to_chars_def:
  num_to_chars i 0 k acc = num_to_chars (i DIV ^exp_tm)
        exp_for_dec_enc ((i MOD ^exp_tm) + k) acc /\
  num_to_chars i (SUC j) k acc = (if k < 10 /\ i = 0 then toChar k :: acc
        else num_to_chars i j (k DIV 10) (toChar (k MOD 10) :: acc))
Termination
  WF_REL_TAC `inv_image (measure I LEX measure I)
    (\(i, j, k, _). (i * (10 ** j)) + k, exp_for_dec_enc - j)`
  \\ simp [GSYM DIVISION, GSYM exp_thm]
  \\ rw [exp_for_dec_enc_def]
  \\ simp [EXP]
  \\ irule (Q.prove (`a <= d /\ b <= c /\ (a < d \/ b < c) ==> (a : num) + b < c + d`, simp []))
  \\ simp [arithmeticTheory.DIV_LESS_EQ]
  \\ Cases_on `i = 0` \\ fs []
End

Theorem add_lt_divisible_iff[local]:
  y MOD n = 0n ==> (x + y < n <=> x < n /\ y = 0)
Proof
  rw []
  \\ EQ_TAC
  \\ fs []
  \\ CCONTR_TAC \\ fs []
QED

Theorem num_to_chars_thm:
  !i j k acc.
    num_to_chars i j k acc =
    num_to_dec_string (k + (i * (10 ** j))) ++ acc
Proof
  ho_match_mp_tac num_to_chars_ind
  \\ simp [GSYM DIVISION, GSYM exp_thm]
  \\ simp [num_to_dec_string_def, n2s_def]
  \\ rw []
  >- simp [num_to_chars_def, GSYM exp_thm]
  \\ REWRITE_TAC [Once numposrepTheory.n2l_def]
  \\ simp [num_to_chars_def, ZERO_EXP, add_lt_divisible_iff]
  \\ simp [arithmeticTheory.ADD_DIV_RWT, EXP]
  \\ simp [arithmeticTheory.MULT_DIV |> REWRITE_RULE [Once MULT_COMM]]
  \\ rw []
  \\ irule toChar_HEX
  \\ simp [Q.SPECL [`i`, `10`] arithmeticTheory.LESS_LESS_EQ_TRANS]
QED

Definition int_to_string_def:
  int_to_string neg_char i =
    (if 0i <= i
        then implode (num_to_chars (Num i) 0 0 [])
        else implode (neg_char :: num_to_chars (Num (ABS i)) 0 0 []))
End

Definition toString_def1:
  toString i = int_to_string #"~" i
End

Theorem toString_def = toString_def1 |> REWRITE_RULE [int_to_string_def]

Theorem int_to_string_thm:
  int_to_string neg_char i =
  implode ((if i < 0i then [neg_char] else []) ++ num_to_dec_string (Num (ABS i)))
Proof
  rw[int_to_string_def, num_to_chars_thm, integerTheory.INT_ABS]
  \\ `F` by intLib.COOPER_TAC
QED

Theorem toString_thm:
   toString i = implode ((if i < 0i then "~" else "") ++ num_to_dec_string (Num (ABS i)))
Proof
  simp [toString_def1, int_to_string_thm]
QED

Definition num_to_str_def:
  num_to_str (n:num) = toString (&n)
End

Overload toString = ``num_to_str``

Theorem num_to_str_thm:
  num_to_str n = implode (num_to_dec_string n)
Proof
  fs [toString_thm,num_to_str_def]
QED

(* fromString Definitions *)
Definition fromChar_unsafe_def:
  fromChar_unsafe char = ORD char - ORD #"0"
End

Definition fromChar_def:
  fromChar char =
    case char of
      | #"0" => SOME 0n
      | #"1" => SOME 1n
      | #"2" => SOME 2n
      | #"3" => SOME 3n
      | #"4" => SOME 4n
      | #"5" => SOME 5n
      | #"6" => SOME 6n
      | #"7" => SOME 7n
      | #"8" => SOME 8n
      | #"9" => SOME 9n
      | _    => NONE
End

(* Equivalence between the safe and unsafe versions of fromChar *)
Theorem fromChar_eq_unsafe:
   ∀char. isDigit char ⇒ fromChar char = SOME (fromChar_unsafe char)
Proof
  Cases_on `char` \\ rw [isDigit_def, fromChar_def, fromChar_unsafe_def]
  \\ rpt (pop_assum (ASSUME_TAC o CONV_RULE (BINOP_CONV (TRY_CONV numLib.num_CONV)))
  \\ fs [LE])
QED

Definition fromChars_range_unsafe_def:
  fromChars_range_unsafe l 0       str = 0 ∧
  fromChars_range_unsafe l (SUC n) str =
    fromChars_range_unsafe l n str * 10 + fromChar_unsafe (strsub str (l + n))
End

Definition fromChars_range_def:
  fromChars_range l 0       str = SOME 0 ∧
  fromChars_range l (SUC n) str =
    let rest = OPTION_MAP ($* 10n) (fromChars_range l n str) and
        head = fromChar (strsub str (l + n))
    in OPTION_MAP2 $+ rest head
End

Theorem fromChars_range_eq_unsafe:
   ∀str l r. EVERY isDigit str ∧ l + r <= STRLEN str ⇒
     fromChars_range l r (strlit str) =
     SOME (fromChars_range_unsafe l r (strlit str))
Proof
  Induct_on `r`
  \\ rw [fromChars_range_def
        , fromChars_range_unsafe_def
        , fromChar_eq_unsafe
        , EVERY_EL]
QED

Definition fromChars_unsafe_def:
  fromChars_unsafe 0 str = 0n ∧ (* Shouldn't happend *)
  fromChars_unsafe n str =
    if n ≤ padLen_DEC
    then fromChars_range_unsafe 0 n str
    else let n'    = n - padLen_DEC;
             front = fromChars_unsafe n' str * maxSmall_DEC;
             back  = fromChars_range_unsafe n' padLen_DEC str
         in front + back
Termination
  wf_rel_tac `measure FST` \\ rw [padLen_DEC_eq]
End
val fromChars_unsafe_ind = theorem"fromChars_unsafe_ind"

Definition fromChars_def:
  fromChars 0 str = NONE ∧ (* Shouldn't happend *)
  fromChars n str =
    if n ≤ padLen_DEC
    then fromChars_range 0 n str
    else let n'    = n - padLen_DEC;
             front = OPTION_MAP ($* maxSmall_DEC) (fromChars n' str);
             back  = fromChars_range n' padLen_DEC str
         in OPTION_MAP2 $+ front back
Termination
  wf_rel_tac `measure FST` \\ rw [padLen_DEC_eq]
End
val fromChars_ind = theorem"fromChars_ind"

Theorem fromChars_eq_unsafe:
   ∀n s. EVERY isDigit (explode s) ∧ n ≤ strlen s ∧ n ≥ 1 ⇒
    fromChars n s = SOME (fromChars_unsafe n s)
Proof
  let val tactics = [fromChars_def
                    , fromChars_unsafe_def
                    , fromChars_range_eq_unsafe
                    , strlen_def
                    , explode_def]
  in recInduct fromChars_ind
  \\ CONJ_TAC >- rw tactics
  \\ rw []
  \\ rename1 ‘fromChars _ str’ \\ Cases_on ‘str’
  \\ rw tactics
  \\ fs tactics
  end
QED

Definition fromString_unsafe_def:
  fromString_unsafe str =
    if strlen str = 0
    then 0i
    else if strsub str 0 = #"~"
      then ~&fromChars_unsafe (strlen str - 1)
                              (substring str 1 (strlen str - 1))
      else &fromChars_unsafe (strlen str) str
End

Definition fromString_def:
  fromString str =
    if strlen str = 0
    then (NONE : int option)
    else if strsub str 0 = #"~" ∨
            strsub str 0 = #"-"
      then OPTION_MAP ($~ o $&)
             (fromChars (strlen str - 1)
                        (substring str 1 (strlen str - 1)))
    else if strsub str 0 = #"+"
      then OPTION_MAP $&
             (fromChars (strlen str - 1)
                        (substring str 1 (strlen str - 1)))
      else OPTION_MAP $& (fromChars (strlen str) str)
End

Definition fromNatString_def:
  fromNatString str =
    case fromString str of
      NONE => NONE
    | SOME i => if 0 <= i then SOME (Num i) else NONE
End

(* fromString auxiliar lemmas *)
Theorem fromChars_range_unsafe_0_substring_thm:
   ∀m r s. r ≤ m ⇒
    fromChars_range_unsafe 0 r s =
      fromChars_range_unsafe 0 r (substring s 0 m)
Proof
  Induct_on `r` \\ rw [fromChars_range_unsafe_def, strsub_substring_0_thm]
QED

Theorem fromChars_range_unsafe_split:
   ∀m n s. m ≠ 0 ∧ m < n
    ⇒ fromChars_range_unsafe 0 n s =
        10 ** m * fromChars_range_unsafe    0    (n - m) s
        +         fromChars_range_unsafe (n - m)    m    s
Proof
  Induct_on `m`
  >- rw []
  >- (`∀m (k: num) (w: num). 10**SUC m*k + 10*w = 10*(10**m*k + w)` by simp [EXP]
      \\ Cases_on `n`
      \\ rw [fromChars_range_unsafe_def]
      \\ Cases_on `m`
      \\ rw [fromChars_range_unsafe_def])
QED

(* fromString proofs *)
Theorem fromChar_unsafe_thm:
   ∀ h. isDigit h ⇒ fromChar_unsafe h = num_from_dec_string [h]
Proof
  let
    val num_conv = ASSUME_TAC o CONV_RULE (BINOP_CONV (TRY_CONV numLib.num_CONV))
  in Cases_on `h`
  \\ rw [isDigit_def]
  \\ rpt (pop_assum num_conv >> fs [LE, fromChar_unsafe_def])
  end
QED

Theorem fromChars_range_unsafe_thm:
   ∀str. EVERY isDigit str ⇒
    fromChars_range_unsafe 0 (STRLEN str) (strlit str) =
      num_from_dec_string str
Proof
  recInduct SNOC_INDUCT
  \\ rw [fromChars_range_unsafe_def
        ,ASCIInumbersTheory.num_from_dec_string_def]
  \\ `isDigit x` by fs [EVERY_SNOC]
  \\ rw [ASCIInumbersTheory.s2n_def
        , numposrepTheory.l2n_def
        , MAP_REVERSE_STEP
        , substring_def
        , MIN_DEF
        , EL_LENGTH_SNOC
        , fromChar_unsafe_thm
          |> computeLib.RESTR_EVAL_RULE [``fromChar_unsafe``,``isDigit``]
        , fromChars_range_unsafe_0_substring_thm
          |> SPEC_ALL
          |> INST [``m : num`` |->  ``r : num``]
          |> SIMP_RULE std_ss []
          |> Once
        , SEG_0_SNOC |> SPEC ``LENGTH l``
                     |> SPEC ``l : 'a list``
                     |> SIMP_RULE std_ss [SEG_LENGTH_ID]]
  \\ fs [ASCIInumbersTheory.s2n_def,EVERY_SNOC]
QED

Theorem fromChars_range_unsafe_eq:
   ∀n s. n ≤ (strlen s) ⇒ fromChars_unsafe n s = fromChars_range_unsafe 0 n s
Proof
  recInduct fromChars_unsafe_ind
  \\ rw [fromChars_unsafe_def
        , fromChars_range_unsafe_def
        , padLen_DEC_eq
        , maxSmall_DEC_def
        , fromChars_range_unsafe_split |> SPEC ``8n``
                                       |> SIMP_RULE std_ss []
                                       |> GSYM]
QED

Theorem fromString_unsafe_thm:
   ∀str. (HD str ≠ #"~" ⇒ EVERY isDigit str) ∧
         (HD str = #"~" ⇒ EVERY isDigit (DROP 1 str)) ⇒
         fromString_unsafe (strlit str) =
           if HD str = #"~"
           then ~&num_from_dec_string (DROP 1 str)
           else &num_from_dec_string str
Proof
  rw [fromString_unsafe_def
     , fromChars_range_unsafe_eq
     , fromChars_range_unsafe_thm
     , substring_def, SEG_TAKE_DROP
     , TAKE_LENGTH_ID_rwt
     , fromChars_range_unsafe_thm
       |> ISPEC ``DROP 1 str' : string``
       |> REWRITE_RULE
          [prove(``STRLEN (DROP 1 str') = STRLEN str' - 1``, rw [])]]
  \\ rename1`s ≠ ""` \\ Cases_on `s` \\ fs[]
QED

Theorem fromChars_range_lemma[local] =
  CONJ
   (fromChars_range_unsafe_thm
    |> ISPEC ``DROP 1 str' : string``
    |> REWRITE_RULE [prove(``STRLEN (DROP 1 str') = STRLEN str' - 1``, rw [])])
   (fromChars_range_unsafe_thm
    |> ISPEC “h::t : string”
    |> REWRITE_RULE [prove(``STRLEN (h::t) = SUC (STRLEN t)``, rw [])])

Theorem fromString_thm:
  ∀str.
    str ≠ "" ∧
    (HD str ≠ #"~" ∧ HD str ≠ #"-" ∧ HD str ≠ #"+" ⇒ EVERY isDigit str) ∧
    (HD str = #"~" ∨ HD str = #"-" ∨ HD str = #"+" ⇒ EVERY isDigit (DROP 1 str) ∧ STRLEN str ≥ 2) ⇒
      fromString (strlit str) = SOME
        if HD str = #"~" ∨ HD str = #"-"
        then ~&num_from_dec_string (DROP 1 str)
        else if HD str = #"+"
        then &num_from_dec_string (DROP 1 str)
        else &num_from_dec_string str
Proof
  Cases \\ rw[fromString_def]
  \\ DEP_REWRITE_TAC[fromChars_eq_unsafe] \\ simp[substring_def, SEG_TAKE_DROP]
  \\ rw [fromString_def, fromChars_eq_unsafe, fromChars_range_unsafe_eq,
         fromChars_range_unsafe_thm, substring_def, SEG_TAKE_DROP,
         TAKE_LENGTH_ID_rwt,
         fromChars_range_lemma]
  \\ gs[]
  \\ metis_tac[fromChars_range_lemma,EVERY_DEF]
QED

Theorem fromString_eq_unsafe =
  fromString_thm |> SIMP_RULE std_ss [GSYM fromString_unsafe_thm]

Theorem fromString_toString_Num:
   0 ≤ n ⇒ fromString (strlit (num_to_dec_string (Num n))) = SOME n
Proof
  strip_tac
  \\ DEP_REWRITE_TAC[fromString_thm]
  \\ qspec_then`Num n`assume_tac EVERY_isDigit_num_to_dec_string
  \\ Cases_on`num_to_dec_string (Num n)` \\ fs[]
  \\ rw[]
  \\ gs[stringTheory.isDigit_def]
  \\ qpat_x_assum ‘toString _ = _’ (SUBST1_TAC o SYM)
  \\ simp[toNum_toString, integerTheory.INT_OF_NUM]
QED

Theorem fromString_helper[local]:
  HD (toString (i : num)) = c ==> isDigit c
Proof
  qspec_then `i` mp_tac EVERY_isDigit_num_to_dec_string
  \\ Cases_on `toString i : string` \\ fs []
  \\ rw []
  \\ simp []
QED

Theorem fromString_hd[local]:
  HD (toString (i : num)) = c ==> isDigit c
Proof
  qspec_then `i` mp_tac EVERY_isDigit_num_to_dec_string
  \\ Cases_on `toString i : string` \\ fs []
  \\ rw []
  \\ simp []
QED

Theorem toString_len[local]:
  STRLEN (toString (i : num)) + 1 ≥ 2
Proof
  Cases_on `toString i : string` \\ fs []
QED

Theorem toString_len_1[local]:
  ¬ (HD (toString (i:num)) = #"~") ∧
  ¬ (HD (toString (i:num)) = #"-") ∧
  ¬ (HD (toString (i:num)) = #"+")
Proof
  CCONTR_TAC>>fs[]>>
  drule fromString_hd>>
  EVAL_TAC
QED

Theorem fromString_int_to_string[simp]:
  neg_char = #"~" \/ neg_char = #"-" ==>
  fromString (int_to_string neg_char i) = SOME i
Proof
  simp [int_to_string_thm]
  \\ disch_tac
  \\ DEP_REWRITE_TAC [fromString_thm]
  \\ CONJ_TAC >- (
    rename1`toString s`
    \\ Cases_on`toString s`>>simp[]
    \\ rw [EVERY_isDigit_num_to_dec_string, EVERY_DROP]
    \\ Cases_on`toString s`>>simp[]
    \\ metis_tac[toString_len,toString_len_1])
  \\ rw [EVERY_isDigit_num_to_dec_string, EVERY_DROP]
  \\ gs [ASCIInumbersTheory.toNum_toString]
  \\ simp [Q.prove (`&(Num (ABS i)) = (if i < 0 then (- i) else i)`, intLib.COOPER_TAC)]
  \\ drule_then (mp_tac o CONV_RULE EVAL) fromString_helper
  \\ simp []
QED

Theorem fromString_toString[simp]:
   !i:int. fromString (toString i) = SOME i
Proof
  simp [toString_def1]
QED

Theorem fromNatString_toString[simp]:
   !n:num. fromNatString (toString n) = SOME n
Proof
  fs [num_to_str_def,fromNatString_def]
QED

Theorem fromChar_IS_SOME_IFF:
   IS_SOME (fromChar c) ⇔ isDigit c
Proof
  simp[fromChar_def]
  \\ rpt(IF_CASES_TAC  \\ rveq >- EVAL_TAC)
  \\ rw[]
  \\ EVAL_TAC
  \\ Cases_on`c`
  \\ simp[]
  \\ fs[]
QED

Theorem fromChars_range_IS_SOME_IFF:
   ∀s x y. (x + y ≤ strlen s) ⇒ (IS_SOME (fromChars_range x y s) ⇔ EVERY isDigit (TAKE y (DROP x (explode s))))
Proof
  Induct_on`y`
  \\ rw[fromChars_range_def]
  \\ fs[IS_SOME_EXISTS] \\ rw[]
  \\ fs[PULL_EXISTS]
  \\ fs[EQ_IMP_THM]
  \\ fsrw_tac[DNF_ss][]
  \\ rw[] \\ res_tac
  \\ Cases_on`x < LENGTH (explode s)` \\ fs[DROP_LENGTH_TOO_LONG]
  \\ fs[EVERY_MEM, MEM_EL, PULL_EXISTS, LENGTH_TAKE_EQ, EL_TAKE, EL_DROP]
  \\ TRY (
    qx_gen_tac`m`
    \\ strip_tac
    \\ Cases_on`m =y` \\ fs[] \\ rw[]
    \\ Cases_on`s` \\ fs[]
    \\ metis_tac[fromChar_IS_SOME_IFF, IS_SOME_EXISTS, ADD_COMM])
  \\ Cases_on`s` \\ fs[]
  \\ fs[PULL_FORALL]
  \\ first_x_assum(qspecl_then[`strlit s'`,`x`]mp_tac)
  \\ simp[] \\ strip_tac \\ fs[]
  \\ simp[GSYM IS_SOME_EXISTS]
  \\ simp[fromChar_IS_SOME_IFF]
  \\ first_x_assum(qspec_then`y`mp_tac)
  \\ simp[]
QED

Theorem fromChars_IS_SOME_IFF:
   ∀n s. n ≤ strlen s ∧ n ≥ 1 ⇒ (IS_SOME (fromChars n s) ⇔ EVERY isDigit (TAKE n (explode s)))
Proof
  recInduct fromChars_ind
  \\ rw[fromChars_def]
  \\ fs[fromChars_range_IS_SOME_IFF]
  \\ fs[IS_SOME_EXISTS, PULL_EXISTS]
  \\ fs[EQ_IMP_THM] \\ fs[PULL_EXISTS]
  \\ rw[] \\ fs[]
  \\ rename1 ‘fromChars _ str’
  >- (
    qspecl_then[`str`,`SUC v2 - padLen_DEC`,`padLen_DEC`]mp_tac fromChars_range_IS_SOME_IFF
    \\ simp[]
    \\ fs[EVERY_MEM,MEM_EL,PULL_EXISTS,EL_TAKE,EL_DROP]
    \\ rw[]
    \\ Cases_on`n < SUC v2 - padLen_DEC` \\ fs[]
    \\ first_x_assum(qspec_then`n + padLen_DEC - SUC v2`mp_tac)
    \\ simp[] )
  \\ qpat_x_assum`_ ⇒ _`mp_tac
  \\ impl_tac
  >- ( fs[EVERY_MEM, MEM_EL, PULL_EXISTS, LENGTH_TAKE_EQ, EL_TAKE] )
  \\ strip_tac \\ fs[]
  \\ qspecl_then[`str`,`SUC v2 - padLen_DEC`,`padLen_DEC`]mp_tac fromChars_range_IS_SOME_IFF
  \\ simp[IS_SOME_EXISTS]
  \\ fs[EVERY_MEM, MEM_EL, PULL_EXISTS, LENGTH_TAKE_EQ, EL_TAKE, EL_DROP]
QED

Theorem fromString_EQ_NONE:
   ~isDigit c /\ c <> #"+" /\ c <> #"~" /\ c <> #"-" ==>
   fromString (implode (STRING c x)) = NONE
Proof
  rw [fromString_def,strsub_def]
  \\ `(SUC (STRLEN x)) <= strlen (strlit (STRING c x))` by fs [strlen_def]
  \\ drule fromChars_IS_SOME_IFF \\ fs [explode_def]
QED

(* this formulation avoids a comparsion using = for better performance *)
Definition int_cmp_def:
  int_cmp i (j:int) = if i < j then LESS else
                      if j < i then GREATER else EQUAL
End

Definition num_gcd_def:
  num_gcd a b = if a = 0n then b else num_gcd (b MOD a) a
End

Theorem TotOrd_int_cmp:
  TotOrd int_cmp
Proof
  rw [TotOrd, int_cmp_def]
  \\ every_case_tac \\ gvs []
  \\ intLib.ARITH_TAC
QED

Theorem num_gcd_eq_gcd:
  num_gcd = gcd
Proof
  simp [FUN_EQ_THM]
  \\ ho_match_mp_tac num_gcd_ind
  \\ rw []
  \\ once_rewrite_tac [GCD_EFFICIENTLY,num_gcd_def]
  \\ rw []
QED

Definition int_gcd_def:
  int_gcd (m:int) (n:int) = & num_gcd (Num (ABS m)) (Num (ABS n)) :int
End

(* lemmas *)

Theorem num_to_str_11:
  num_to_str n0 = num_to_str n1 ⇔ n0 = n1:num
Proof
  fs [num_to_str_def,toString_thm]
QED

Theorem num_to_str_not_nil:
  num_to_str (i:num) = strlit s ⇒ s ≠ ""
Proof
  fs [num_to_str_def,toString_thm]
  \\ rw [] \\ fs [num_to_dec_string_def]
QED

Theorem ORD_HEX_BOUND1[local]:
  i < 10 ⇒ 48 ≤ ORD (HEX (i:num))
Proof
  Cases_on ‘i’ \\ fs [] \\ ntac 6 (Cases_on ‘n’ \\ fs [] \\ Cases_on ‘n'’ \\ fs [])
QED

Theorem ORD_HEX_BOUND2[local]:
  i < 10 ⇒ ORD (HEX (i:num)) ≤ 57
Proof
  Cases_on ‘i’ \\ fs [] \\ ntac 6 (Cases_on ‘n’ \\ fs [] \\ Cases_on ‘n'’ \\ fs [])
QED

Theorem num_to_str_every:
  num_to_str (i:num) = strlit s ⇒ EVERY (λx. 48 ≤ ORD x ∧ ORD x ≤ 57) s
Proof
  fs [num_to_str_def,toString_thm]
  \\ rw [] \\ fs [num_to_dec_string_def] \\ fs [n2s_def,EVERY_MEM,MEM_MAP,PULL_EXISTS]
  \\ completeInduct_on ‘i’
  \\ once_rewrite_tac [numposrepTheory.n2l_def]
  \\ rw [] \\ fs []
  \\ TRY (irule ORD_HEX_BOUND1 \\ fs [] \\ NO_TAC)
  \\ TRY (irule ORD_HEX_BOUND2 \\ fs [] \\ NO_TAC)
  \\ gvs [SF DNF_ss, AND_IMP_INTRO]
  \\ res_tac \\ fs [DIV_LT_X]
QED

Theorem num_to_str_imp_cons:
  toString (i:num) = strlit s ⇒
  ∃x xs. s = x :: xs ∧ 48 ≤ ORD x ∧ ORD x ≤ 57 ∧ EVERY (λx. 48 ≤ ORD x ∧ ORD x ≤ 57) xs
Proof
  rw []
  \\ imp_res_tac num_to_str_every
  \\ imp_res_tac num_to_str_not_nil
  \\ Cases_on ‘s’ \\ fs []
QED

Theorem num_to_str_APPEND_11:
  STRCAT s1 (STRING x1 xs1) = STRCAT s2 (STRING x2 xs2) ∧
  toString n1 = strlit s1 ∧
  toString n2 = strlit s2 ∧
  ~(48 ≤ ORD x1 ∧ ORD x1 ≤ 57) ∧
  ~(48 ≤ ORD x2 ∧ ORD x2 ≤ 57) ⇒
  n1 = n2 ∧ x1::xs1 = x2::xs2
Proof
  Cases_on ‘n1 = n2’ \\ gvs [APPEND]
  >-
   (full_simp_tac std_ss [APPEND,GSYM APPEND_ASSOC] \\ rw [] \\ fs []
    \\ full_simp_tac std_ss [APPEND,GSYM APPEND_ASSOC] \\ fs [])
  \\ rw []
  \\ Cases_on ‘s1 = s2’ >- metis_tac [num_to_str_11]
  \\ imp_res_tac num_to_str_every
  \\ rpt $ qpat_x_assum ‘toString _ = strlit _’ kall_tac
  \\ last_x_assum kall_tac
  \\ rpt $ pop_assum mp_tac
  \\ qid_spec_tac ‘s2’
  \\ qid_spec_tac ‘s1’
  \\ Induct \\ fs [] \\ rw []
  \\ Cases_on ‘s2’ \\ gvs []
QED
