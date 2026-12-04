(*
  Prove `encoder_correct` for ARMv7, and the correctness of the literal
  load of asm_arm7.
*)
Theory arm7_targetProof
Ancestors
  arm7_target asmSigned asm_arm7
Libs
  arm_stepLib asmLib

val () = wordsLib.guess_lengths ()

(* some lemmas ---------------------------------------------------------- *)

Theorem valid_immediate[local]:
  !i. IS_SOME (EncodeARMImmediate i) = valid_immediate i
Proof
  simp [valid_immediate_def]
QED

val valid_immediate2 =
   valid_immediate
   |> Drule.SPEC_ALL
   |> Thm.SYM
   |> REWRITE_RULE [GSYM quantHeuristicsTheory.SOME_THE_EQ_SYM]
   |> Thm.EQ_IMP_RULE
   |> fst
   |> Drule.GEN_ALL

val arm7_config =
  REWRITE_RULE [valid_immediate] arm7_targetTheory.arm7_config

val arm7_asm_ok =
  REWRITE_RULE [valid_immediate, arm7_valid_imm_def]
    arm7_targetTheory.arm7_asm_ok

Theorem lem1[local]:
  !n m. n < 16 /\ n <> 13 /\ n <> 15 ==>
          RName_PC <> R_mode m (n2w n) /\ n MOD 16 <> 15
Proof
  CONV_TAC (Conv.ONCE_DEPTH_CONV SYM_CONV)
   \\ simp [arm_stepTheory.R_x_pc]
QED

val lem2 = asmLib.v2w_BIT_n2w 4
val lem3 = asmLib.v2w_BIT_n2w 5

val lem3b =
  lem3
  |> Q.SPEC `n DIV 2`
  |> Q.DISCH `n < 32`
  |> SIMP_RULE (srw_ss())
       [bitTheory.BIT_DIV2,
        bitTheory.NOT_BIT_GT_TWOEXP
        |> Q.SPEC `5`
        |> SIMP_RULE (srw_ss()) []]

val lem3c = blastLib.BBLAST_PROVE
  ``((4 >< 4) (n2w i : word5) = 1w : word1) ==>
    (v2w [T; BIT 3 i; BIT 2 i; BIT 1 i; BIT 0 i] = n2w i : word5)``

val lem3d = blastLib.BBLAST_PROVE
  ``((4 >< 4) (n2w i : word5) = 0w : word1) ==>
    (v2w [F; BIT 3 i; BIT 2 i; BIT 1 i; BIT 0 i] = n2w i : word5)``

val lem4 =
   blastLib.BBLAST_PROVE ``0w <= c /\ c <= 4095w ==> c <=+ 4095w: word32``

val lem5 =
   blastLib.BBLAST_PROVE
      ``~(0w <= c) /\ 0xFFFFF001w <= c ==> -1w * c <=+ 4095w: word32``

val lem4b =
   blastLib.BBLAST_PROVE ``0w <= c /\ c <= 255w ==> c <=+ 255w: word32``

val lem5b =
   blastLib.BBLAST_PROVE
      ``~(0w <= c) /\ 0xFFFFFF01w <= c ==> -1w * c <=+ 255w: word32``

Theorem lem6[local]:
  !s state c n.
      target_state_rel arm7_target s state /\ n < 16 /\ n <> 13 /\ n <> 15 /\
      aligned 2 (c + s.regs n) ==>
      aligned 2 (c + state.REG (R_mode state.CPSR.M (n2w n)))
Proof
  rw [asmPropsTheory.target_state_rel_def, alignmentTheory.aligned_extract,
       arm7_target_def, arm7_config_def, lem1]
QED

Theorem lem7[local]:
  !a: word24. aligned 2 (sw2sw ((a @@ (0w: word2)): 26 word) : word32)
Proof
  srw_tac [wordsLib.WORD_EXTRACT_ss] [alignmentTheory.aligned_extract]
QED

fun bprove tm =
   Q.prove (tm, simp [markerTheory.Abbrev_def, alignmentTheory.aligned_extract]
                \\ blastLib.BBLAST_TAC)

val jmp_tm =
   ``0xFE000008w <= c /\ c <= 0x2000007w: word32 /\ aligned 2 (c: word32)``

val cjmp_tm =
   ``0xFE00000Cw <= c /\ c <= 0x200000Bw: word32 /\ aligned 2 (c: word32)``

val lem8 = bprove
   `(^jmp_tm ==>
     0xFE000000w <= c + 0xFFFFFFF8w /\ c + 0xFFFFFFF8w <= 0x1FFFFFCw) /\
    (^cjmp_tm ==>
     0xFE000000w <= c + 0xFFFFFFF4w /\ c + 0xFFFFFFF4w <= 0x1FFFFFCw)`

val lem9 = bprove
  `Abbrev (a = (25 >< 2) (c + 0xFFFFFFF8w): word24) /\ a ' 23 /\ ^jmp_tm ==>
   (-1w *
   (v2w
      [~a ' 22; ~a ' 21; ~a ' 20; ~a ' 19; ~a ' 18; ~a ' 17; ~a ' 16;
       ~a ' 15; ~a ' 14; ~a ' 13; ~a ' 12; ~a ' 11; ~a ' 10; ~a ' 9;
       ~a ' 8; ~a ' 7; ~a ' 6; ~a ' 5; ~a ' 4; ~a ' 3; ~a ' 2; ~a ' 1;
       ~a ' 0; T; T] + 1w) = c - 8w)`

val lem10 = bprove
  `Abbrev (a = (25 >< 2) (c + 0xFFFFFFF8w): word24) /\ ~a ' 23 /\ ^jmp_tm ==>
   (v2w
      [a ' 22; a ' 21; a ' 20; a ' 19; a ' 18; a ' 17; a ' 16; a ' 15;
       a ' 14; a ' 13; a ' 12; a ' 11; a ' 10; a ' 9; a ' 8; a ' 7; a ' 6;
       a ' 5; a ' 4; a ' 3; a ' 2; a ' 1; a ' 0; F; F] = c - 8w)`

val lem11 =
   (REWRITE_RULE [wordsTheory.WORD_ADD_0] o  Q.INST [`c` |-> `0w`] o
    Drule.SPEC_ALL) lem6

Theorem lem12[local]:
  !x: word32. aligned 2 x ==> ~word_bit 1 x /\ ~word_bit 0 x
Proof
  simp [alignmentTheory.aligned_extract]
   \\ blastLib.BBLAST_TAC
QED

(*
val lem12 =
   Drule.GEN_ALL
      (Drule.IMP_TRANS lem11
         (Q.SPEC `state.REG (R_mode state.CPSR.M (n2w n))` lem12))
*)

val lem15 = bprove
  `Abbrev (a = (25 >< 2) (c + 0xFFFFFFF8w): word24) /\ ^jmp_tm ==>
     (sw2sw
        ((v2w
            [a ' 23; a ' 22; a ' 21; a ' 20; a ' 19; a ' 18; a ' 17; a ' 16;
             a ' 15; a ' 14; a ' 13; a ' 12; a ' 11; a ' 10; a ' 9; a ' 8;
             a ' 7; a ' 6; a ' 5; a ' 4; a ' 3; a ' 2; a ' 1; a ' 0]: word24
             @@ (0w: word2)) : 26 word) = c - 8w)`

val lem16 = bprove
   `!c r: word32.
       Abbrev (r = c + 0xFFFFFFF4w) /\ ^cjmp_tm ==>
       (sw2sw
        ((v2w
          [r ' 25; r ' 24; r ' 23; r ' 22; r ' 21; r ' 20; r ' 19; r ' 18;
           r ' 17; r ' 16; r ' 15; r ' 14; r ' 13; r ' 12; r ' 11; r ' 10;
           r ' 9; r ' 8; r ' 7; r ' 6; r ' 5; r ' 4; r ' 3; r ' 2]: word24
          @@ (0w: word2)) : 26 word) = c - 12w)`

fun tac n =
   simp [Ntimes armTheory.EncodeARMImmediate_aux_def n,
         wordsLib.WORD_DECIDE ``-1w = 15w: word4``]
   \\ strip_tac
   \\ qunabbrev_tac `i`
   \\ simp []
   \\ CONV_TAC
        (LAND_CONV (RAND_CONV (Conv.DEPTH_CONV blastLib.BBLAST_CONV)
                               THENC DEPTH_CONV bitstringLib.v2w_n2w_CONV))
   \\ simp []
   \\ blastLib.FULL_BBLAST_TAC
   \\ blastLib.BBLAST_TAC

Theorem decode_imm_thm[local]:
  !c.
      valid_immediate c ==>
      let imm12 = THE (EncodeARMImmediate c) in
         w2w (v2w [imm12 ' 7; imm12 ' 6; imm12 ' 5; imm12 ' 4;
                   imm12 ' 3; imm12 ' 2; imm12 ' 1; imm12 ' 0]: word8) #>>
         w2n (v2w [imm12 ' 11; imm12 ' 10; imm12 ' 9; imm12 ' 8; F] : word5) =
         c
Proof
  strip_tac
   \\ simp_tac std_ss [valid_immediate_def, armTheory.EncodeARMImmediate_def]
   \\ qabbrev_tac `i = EncodeARMImmediate_aux (15w,c)`
   \\ pop_assum mp_tac
   \\ Cases_on `(31 >< 8) c = 0w: word24` >- tac 1
   \\ Cases_on `(31 >< 8) (c #<< 2) = 0w: word24` >- tac 2
   \\ Cases_on `(31 >< 8) (c #<< 4) = 0w: word24` >- tac 3
   \\ Cases_on `(31 >< 8) (c #<< 6) = 0w: word24` >- tac 4
   \\ Cases_on `(31 >< 8) (c #<< 8) = 0w: word24` >- tac 5
   \\ Cases_on `(31 >< 8) (c #<< 10) = 0w: word24` >- tac 6
   \\ Cases_on `(31 >< 8) (c #<< 12) = 0w: word24` >- tac 7
   \\ Cases_on `(31 >< 8) (c #<< 14) = 0w: word24` >- tac 8
   \\ Cases_on `(31 >< 8) (c #<< 16) = 0w: word24` >- tac 9
   \\ Cases_on `(31 >< 8) (c #<< 18) = 0w: word24` >- tac 10
   \\ Cases_on `(31 >< 8) (c #<< 20) = 0w: word24` >- tac 11
   \\ Cases_on `(31 >< 8) (c #<< 22) = 0w: word24` >- tac 12
   \\ Cases_on `(31 >< 8) (c #<< 24) = 0w: word24` >- tac 13
   \\ Cases_on `(31 >< 8) (c #<< 26) = 0w: word24` >- tac 14
   \\ Cases_on `(31 >< 8) (c #<< 28) = 0w: word24` >- tac 15
   \\ Cases_on `(31 >< 8) (c #<< 30) = 0w: word24` >- tac 16
   \\ tac 17
QED

val decode_imm_thm = SIMP_RULE (bool_ss++boolSimps.LET_ss) [] decode_imm_thm

val decode_some_encode_immediate =
   decode_imm_thm
   |> Q.SPEC `c`
   |> Q.DISCH `EncodeARMImmediate c = SOME x`
   |> SIMP_RULE std_ss [valid_immediate_def]
   |> Drule.GEN_ALL

val decode_some_encode_neg_immediate =
   decode_imm_thm
   |> Q.SPEC `~c`
   |> Q.DISCH `EncodeARMImmediate (~c) = SOME x`
   |> SIMP_RULE std_ss [valid_immediate_def]
   |> Drule.GEN_ALL

val decode_imm12_thm =
   blastLib.BBLAST_PROVE
     ``!c: word32.
       c <=+ 4095w ==>
       (w2w (v2w [c ' 11; c ' 10; c ' 9; c ' 8; c ' 7; c ' 6;
                  c ' 5; c ' 4; c ' 3; c ' 2; c ' 1; c ' 0] : word12) = c)``

Theorem decode_neg_imm12_thm[local]:
  !c: word32 d.
       0xFFFFF001w <= c /\ ~(0w <= c) /\ Abbrev (d = -1w * c) ==>
       (-1w *
        w2w (v2w [d ' 11; d ' 10; d ' 9; d ' 8; d ' 7; d ' 6;
                  d ' 5; d ' 4; d ' 3; d ' 2; d ' 1; d ' 0] : word12) = c)
Proof
  rw []
   \\ qunabbrev_tac `d`
   \\ blastLib.FULL_BBLAST_TAC
QED

Theorem decode_imm8_thm[local]:
  !c: word32.
    c <=+ 255w ==>
    (w2w (v2w [c ' 7; c ' 6;
               c ' 5; c ' 4; c ' 3; c ' 2; c ' 1; c ' 0] : word8) = c)
Proof
  blastLib.BBLAST_TAC
QED

Theorem decode_imm8_thm0[local]:
    c <=+ 255w ==>
    (w2w ((v2w [c ' 7; c ' 6; c ' 5; c ' 4] : word4) @@
              (v2w [c ' 3; c ' 2; c ' 1; c ' 0] : word4)) = c: word32)
Proof
  blastLib.FULL_BBLAST_TAC
QED

Theorem decode_neg_imm8_thm0[local]:
  !c: word32.
    0xFFFFFF01w <= c /\ ~(0w <= c) /\ Abbrev (d = -1w * c) ==>
    (-1w *
      w2w ((v2w [d ' 7; d ' 6; d ' 5; d ' 4] : word4) @@
           (v2w [d ' 3; d ' 2; d ' 1; d ' 0] : word4)) = c)
Proof
  rw []
   \\ qunabbrev_tac `d`
   \\ blastLib.FULL_BBLAST_TAC
QED

val loc_lem =
  utilsLib.map_conv asmLib.mk_blast_thm
    [``(31 >< 24) (a - 8w : word32) : word8``,
     ``(23 >< 16) (a - 8w : word32) : word8``,
     ``(15 >< 8) (a - 8w : word32) : word8``,
     ``(7 >< 0) (a - 8w : word32) : word8``,
     ``(31 >< 24) (-1w * a + 8w : word32) : word8``,
     ``(23 >< 16) (-1w * a + 8w : word32) : word8``,
     ``(15 >< 8) (-1w * a + 8w : word32) : word8``,
     ``(7 >< 0) (-1w * a + 8w : word32) : word8``]

Theorem word_lo_not_carry[local]:
  !a b. (a <+ b) = ~CARRY_OUT a (~b) T
Proof
  simp [wordsTheory.ADD_WITH_CARRY_SUB, wordsTheory.WORD_NOT_LOWER_EQUAL]
QED

Theorem word_lt_n_eq_v[local]:
  !a b: word32. (a < b) = ((word_bit 31 (a + -1w * b) <> OVERFLOW a (~b) T))
Proof
  simp [wordsTheory.ADD_WITH_CARRY_SUB, GSYM wordsTheory.WORD_LO]
   \\ blastLib.BBLAST_TAC
QED

val SetPassCondition =
   utilsLib.map_conv
     (SIMP_CONV (srw_ss()++boolSimps.LET_ss) [armTheory.SetPassCondition_def])
     [``SetPassCondition 0w s``,
      ``SetPassCondition 1w s``,
      ``SetPassCondition 2w s``,
      ``SetPassCondition 3w s``,
      ``SetPassCondition 10w s``,
      ``SetPassCondition 11w s``,
      ``SetPassCondition 14w s``]

local
   open armTheory
   val () = utilsLib.setStepConv (Conv.DEPTH_CONV bitstringLib.extract_v2w_CONV)
   val EV = utilsLib.STEP (K (utilsLib.datatype_rewrites true "arm" ["SRType"]),
                           ``s:arm_state``)
   val Shift_C_rwt =
      EV [Shift_C_def, LSL_C_def, LSR_C_def, ASR_C_def, ROR_C_def, RRX_C_def]
         [] []
         ``Shift_C (value,typ,amount,carry_in)
           : arm_state -> ('a word # bool) # arm_state``
         |> hd
         |> SIMP_RULE std_ss []
   val arm_imm_lem = Q.prove(
      `((if n = 0 then ((w, c1), s) else ((w #>> n, c2), s)) =
        ((w #>> n, if n = 0 then c1 else c2), s)) /\
       (2 * w2n (v2w [a; b; c; d] : word4) =
        w2n (v2w [a; b; c; d; F] : word5))`,
      rw [] \\ wordsLib.n2w_INTRO_TAC 5 \\ blastLib.BBLAST_TAC
      )
in
   val ARMExpandImm_C_rwt =
      EV [armTheory.ARMExpandImm_C_def, Shift_C_rwt, arm_imm_lem] [] []
        ``ARMExpandImm_C (^(bitstringSyntax.mk_vec 12 0), c)``
        |> hd
        |> REWRITE_RULE [wordsTheory.w2n_eq_0]
end

Theorem reg_mode_eq[local]:
  !m ms1 ms2.
       (ms1.REG o R_mode m = ms2.REG o R_mode m) <=>
       (!i. ms1.REG (R_mode m (n2w i)) = ms2.REG (R_mode m (n2w i))) /\
       (ms1.REG RName_PC = ms2.REG RName_PC)
Proof
  rw [FUN_EQ_THM]
   \\ eq_tac
   \\ strip_tac
   >- metis_tac [arm_stepTheory.R_mode]
   \\ Cases
   \\ simp []
QED

Theorem aligned_add[local]:
  !p a b. aligned p a ==> (aligned p (a + b) = aligned p b)
Proof
  metis_tac [wordsTheory.WORD_ADD_COMM, alignmentTheory.aligned_add_sub]
QED

val _ = diminish_srw_ss ["MOD"]

Theorem adc_lem1[local]:
  !r2 r3 : word32 r4 : word32.
      CARRY_OUT r2 r3 (CARRY_OUT r4 (-1w) T) <=>
      4294967296 <= w2n r2 + (w2n r3 + 1)
Proof
  rw [wordsTheory.add_with_carry_def]
QED

Theorem adc_lem2[local]:
  !r2 r3 : word32 r4 : word32.
      FST (add_with_carry (r2,r3,CARRY_OUT r4 (-1w) T)) =
      n2w (w2n r2 + (w2n r3 + 1))
Proof
  rw [wordsTheory.add_with_carry_def]
QED

Theorem adc_lem3[local]:
  !r2 r3 : word32. CARRY_OUT r2 r3 F <=> 4294967296 <= w2n r2 + w2n r3
Proof
  rw [wordsTheory.add_with_carry_def]
QED

Theorem adc_lem4[local]:
  !r2 r3 : word32. FST (add_with_carry (r2,r3,F)) = n2w (w2n r2 + w2n r3)
Proof
  rw [wordsTheory.add_with_carry_def]
QED

Theorem mul_long_lem1[local]:
  !a : word32 b. (31 >< 0) (w2w a * w2w b : word64) = a * b
Proof
  srw_tac [wordsLib.WORD_EXTRACT_ss]
    [Once wordsTheory.WORD_EXTRACT_OVER_MUL]
QED

Theorem mul_long_lem2[local]:
  !a : word32 b : word32.
    n2w ((w2n a * w2n b) DIV 4294967296) =
    (63 >< 32) (w2w a * w2w b : word64) : word32
Proof
  Cases
  \\ Cases
  \\ fs [wordsTheory.w2w_n2w, wordsTheory.word_mul_n2w,
         wordsTheory.word_extract_n2w, bitTheory.BITS_THM]
QED

Theorem adc_lem1[local]:
  !r2 r3 : word32 r4 : word32.
      CARRY_OUT r2 r3 (CARRY_OUT r4 (-1w) T) <=>
      4294967296 <= w2n r2 + (w2n r3 + 1)
Proof
  rw [wordsTheory.add_with_carry_def]
QED

Theorem adc_lem2[local]:
  !r2 r3 : word32 r4 : word32.
      FST (add_with_carry (r2,r3,CARRY_OUT r4 (-1w) T)) =
      n2w (w2n r2 + (w2n r3 + 1))
Proof
  rw [wordsTheory.add_with_carry_def]
QED

Theorem adc_lem3[local]:
  !r2 r3 : word32. CARRY_OUT r2 r3 F <=> 4294967296 <= w2n r2 + w2n r3
Proof
  rw [wordsTheory.add_with_carry_def]
QED

Theorem adc_lem4[local]:
  !r2 r3 : word32. FST (add_with_carry (r2,r3,F)) = n2w (w2n r2 + w2n r3)
Proof
  rw [wordsTheory.add_with_carry_def]
QED

Theorem float_is_nan[local]:
  !x. float_is_nan x = (float_value x = NaN)
Proof
  rw [binary_ieeeTheory.float_is_nan_def]
  \\ CASE_TAC
QED

val fp_tac =
  Cases_on `float_value (fp64_to_float a)`
  \\ Cases_on `float_value (fp64_to_float b)`
  \\ rw [machine_ieeeTheory.fp64_lessThan_def,
         machine_ieeeTheory.fp64_lessEqual_def,
         machine_ieeeTheory.fp64_greaterThan_def,
         machine_ieeeTheory.fp64_greaterEqual_def,
         machine_ieeeTheory.fp64_isNan_def,
         machine_ieeeTheory.fp64_equal_def,
         float_is_nan,
         binary_ieeeTheory.float_less_than_def,
         binary_ieeeTheory.float_less_equal_def,
         binary_ieeeTheory.float_greater_than_def,
         binary_ieeeTheory.float_greater_equal_def,
         binary_ieeeTheory.float_equal_def,
         binary_ieeeTheory.float_compare_def]

Theorem fp_lem1[local]:
  fp64_lessThan a b ==> ~fp64_isNan a /\ ~fp64_isNan b /\ ~fp64_equal a b
Proof
  fp_tac
QED

Theorem fp_lem2[local]:
  fp64_lessEqual a b ==>
   (fp64_equal a b \/ fp64_lessThan a b) /\ ~fp64_isNan a /\ ~fp64_isNan b
Proof
  fp_tac
QED

Theorem fp_lem3[local]:
  ~fp64_lessEqual a b ==> ~fp64_lessThan a b /\ ~fp64_equal a b
Proof
  fp_tac
QED

Theorem fp_lem4[local]:
  fp64_greaterThan a b ==>
   ~fp64_lessThan a b /\ ~fp64_isNan a /\ ~fp64_isNan b /\ ~fp64_equal a b
Proof
  fp_tac
QED

Theorem fp_lem5[local]:
  ~fp64_greaterThan a b ==>
   fp64_equal a b \/ fp64_lessThan a b \/ fp64_isNan a \/ fp64_isNan b
Proof
  fp_tac
QED

Theorem fp_lem6[local]:
  fp64_greaterEqual a b ==>
   ~fp64_lessThan a b /\ ~fp64_isNan a /\ ~fp64_isNan b
Proof
  fp_tac
QED

Theorem fp_lem7[local]:
  ~fp64_greaterEqual a b ==>
   ~fp64_equal a b /\ (fp64_lessThan a b \/ fp64_isNan a \/ fp64_isNan b)
Proof
  fp_tac
QED

Theorem fp_lem8[local]:
  fp64_equal a b ==> ~fp64_isNan a /\ ~fp64_isNan b
Proof
  fp_tac
QED

Theorem fp_to_int_lem[local]:
  !i w : word32. (w2i w = i) ==> -0x80000000 <= i /\ i <= 0x7FFFFFFF
Proof
  ntac 3 strip_tac
  \\ assume_tac
       (integer_wordTheory.w2i_le
        |> Q.ISPEC `w : word32`
        |> SIMP_RULE (srw_ss()) [])
  \\ assume_tac
       (integer_wordTheory.w2i_ge
        |> Q.ISPEC `w : word32`
        |> SIMP_RULE (srw_ss()) [])
  \\ rfs []
QED

Theorem fp_to_int_lem2[local]:
  !n. n < 32 ==> n DIV 2 < 32n
Proof
  simp [arithmeticTheory.DIV_LT_X]
QED

(* some rewrites ---------------------------------------------------------- *)

val encode_rwts =
   let
      open armTheory
   in
      [arm7_enc_def, arm7_fix_nan_def, arm7_bop_def, arm7_sh_def, arm7_cmp_def,
       arm7_encode_def, arm7_encode1_def, arm7_encode_fail_def, encode_def, arm7_vfp_cmp_def,
       e_branch_def, e_data_def, e_load_def, e_store_def, e_vfp_def,
       e_multiply_def, EncodeImmShift_def, EncodeImmShift_def,
       EncodeVFPReg_def, EncodeRegShift_def
      ]
   end

val enc_rwts =
   [asmPropsTheory.offset_monotonic_def,
    asmTheory.arch_width_bits_def, asmTheory.arch_wordsize_def, lem4, lem5, lem8, lem4b, lem5b,
    arm_stepTheory.Aligned, alignmentTheory.aligned_0,
    alignmentTheory.aligned_numeric, arm7_asm_ok, Once valid_immediate2,
    integer_wordTheory.i2w_pos, integer_wordTheory.i2w_minus_1] @
   encode_rwts @ asmLib.asm_rwts

val enc_ok_rwts =
   [asmPropsTheory.enc_ok_def, arm7_config, arm7_asm_ok] @ encode_rwts

(* some custom tactics ---------------------------------------------------- *)

Theorem bytes_in_memory_thm[local]:
  !s state a b c d.
      target_state_rel arm7_target s state /\
      bytes_in_memory s.pc [a; b; c; d] s.mem s.mem_domain ==>
      (state.exception = NoException) /\
      (state.Architecture = ARMv7_R) /\
      ~state.Extensions Extension_Security /\
      (state.VFPExtension = VFPv4) /\
      (state.FP.FPSCR.RMode = 0w) /\
      ~state.CPSR.T /\
      ~state.CPSR.J /\
      ~state.CPSR.E /\
      GoodMode state.CPSR.M /\
      ((1 >< 0) (state.REG RName_PC) = 0w: word32) /\
      aligned 2 (state.REG RName_PC) /\
      (state.MEM (state.REG RName_PC + 3w) = d) /\
      (state.MEM (state.REG RName_PC + 2w) = c) /\
      (state.MEM (state.REG RName_PC + 1w) = b) /\
      (state.MEM (state.REG RName_PC) = a) /\
      state.REG RName_PC + 3w IN s.mem_domain /\
      state.REG RName_PC + 2w IN s.mem_domain /\
      state.REG RName_PC + 1w IN s.mem_domain /\
      state.REG RName_PC IN s.mem_domain
Proof
  rw [asmPropsTheory.sym_target_state_rel, arm7_ok_def, arm7_target_def,
       arm7_config_def, miscTheory.bytes_in_memory_def]
   \\ rfs [alignmentTheory.aligned_extract]
QED

Theorem bytes_in_memory_thm2[local]:
  !w s state a b c d.
      target_state_rel arm7_target s state /\
      bytes_in_memory (s.pc + w) [a; b; c; d] s.mem s.mem_domain ==>
      (state.MEM (state.REG RName_PC + w + 3w) = d) /\
      (state.MEM (state.REG RName_PC + w + 2w) = c) /\
      (state.MEM (state.REG RName_PC + w + 1w) = b) /\
      (state.MEM (state.REG RName_PC + w) = a) /\
      state.REG RName_PC + w + 3w IN s.mem_domain /\
      state.REG RName_PC + w + 2w IN s.mem_domain /\
      state.REG RName_PC + w + 1w IN s.mem_domain /\
      state.REG RName_PC + w IN s.mem_domain
Proof
  rw [asmPropsTheory.sym_target_state_rel, arm7_ok_def, arm7_target_def,
       arm7_config_def, miscTheory.bytes_in_memory_def]
   \\ rfs []
QED

val arm_op2 = HolKernel.syntax_fns2 "arm"

local
   val bool1 = utilsLib.rhsc o blastLib.BBLAST_CONV o fcpSyntax.mk_fcp_index
   fun boolify n tm =
      List.tabulate (n, fn i => bool1 (tm, numLib.term_of_int (n - 1 - i)))
   val bytes = List.concat o List.rev o List.map (boolify 8)
   val step6 = arm_stepLib.arm_eval "v7-r, vfpv4"
   fun step state x l =
      let
         val v = listSyntax.mk_list (bytes l, Type.bool)
      in
         (Q.INST [`s` |-> state] o Drule.DISCH_ALL o step6) (x, v)
      end
   val (_, _, dest_DecodeARM, is_DecodeARM) = arm_op2 "DecodeARM"
   val is_arm7_next = #4 (HolKernel.syntax_fns1 "arm7_target" "arm7_next")
   val arm7_next =
     Drule.GEN_ALL (Thm.AP_THM arm7_targetTheory.arm7_next_def ``s:arm_state``)
   val i_tm = ``R_mode ms.CPSR.M (n2w ii)``
   fun fail_if_vacuous_tac gs =
     (if List.hd (fst gs) ~~ boolSyntax.T then NO_TAC else all_tac) gs
   fun next_state_tac0 step_list (asl, g) =
     (let
         val x as (pc, l, _, _) =
            List.last
              (List.mapPartial (Lib.total asmLib.dest_bytes_in_memory) asl)
         val x_tm = asmLib.mk_bytes_in_memory x
         val l = fst (listSyntax.dest_list l)
         val th = case Lib.total wordsSyntax.dest_word_add pc of
                     SOME (_, w) => Thm.SPEC w bytes_in_memory_thm2
                   | NONE => bytes_in_memory_thm
         val (tac, the_state) =
            case asmLib.find_env is_arm7_next g of
               SOME (t, tm) =>
                 let
                    val etm = ``env ^t ^tm : arm_state``
                    val r = utilsLib.rhsc (SIMP_CONV (srw_ss()) [] ``^tm.REG``)
                 in
                    (`(!a. a IN s1.mem_domain ==> ((^etm).MEM a = ms.MEM a)) /\
                      !ii. (^etm).REG ^i_tm = ^r ^i_tm`
                     by (qpat_x_assum `!i:num s:arm_state. P`
                           (fn th =>
                              strip_assume_tac
                                 (SIMP_RULE (srw_ss())
                                    [set_sepTheory.fun2set_eq]
                                    (Q.SPECL [`^t`, `^tm`] th))
                              \\ assume_tac th)
                         \\ gvs [DISCH_ALL arm_stepTheory.R_x_not_pc,
                                combinTheory.UPDATE_APPLY]),
                     etm)
                 end
             | NONE => (all_tac, ``ms:arm_state``)
         val step_thm = step `^the_state` step_list l
      in
         imp_res_tac th
         \\ tac
         \\ assume_tac step_thm
         \\ SUBST1_TAC (Thm.SPEC the_state arm7_next)
         \\ NO_STRIP_REV_FULL_SIMP_TAC (srw_ss())
              [lem1, lem2, lem3, lem3b, lem3c, lem3d, lem4, lem7,
               lem4b, lem5b, decode_imm8_thm, decode_imm8_thm0,
               decode_imm12_thm, decode_imm_thm, armTheory.FPCompare64_def,
               arm_stepTheory.DecodeRoundingMode_def,
               alignmentTheory.aligned_0, alignmentTheory.aligned_numeric,
               combinTheory.UPDATE_APPLY, combinTheory.UPDATE_EQ]
         \\ fail_if_vacuous_tac
         \\ Tactical.PAT_X_ASSUM x_tm kall_tac
         \\ asmLib.byte_eq_tac
         \\ NO_STRIP_REV_FULL_SIMP_TAC (srw_ss())
               [alignmentTheory.aligned_0, alignmentTheory.aligned_numeric,
                Once boolTheory.LET_THM, loc_lem]
         \\ TRY (Q.PAT_X_ASSUM `NextStateARM qq = qqq` kall_tac)
      end
      handle List.Empty => FAIL_TAC "next_state_tac: empty") (asl, g)
in
   (* Conditional instructions need an explicit execution-path selection. *)
   val next_state_tac_by_conditions = next_state_tac0
   val next_state_tac =
     next_state_tac0 [true]
     ORELSE next_state_tac0 [true, false]
     ORELSE next_state_tac0 [false, true]
end

Theorem adc_lem1[local]:
  !r2 r3 : word32 r4 : word32.
      CARRY_OUT r2 r3 (CARRY_OUT r4 (-1w) T) <=>
      4294967296 <= w2n r2 + (w2n r3 + 1)
Proof
  rw [wordsTheory.add_with_carry_def]
QED

Theorem adc_lem2[local]:
  !r2 r3 : word32 r4 : word32.
      FST (add_with_carry (r2,r3,CARRY_OUT r4 (-1w) T)) =
      n2w (w2n r2 + (w2n r3 + 1))
Proof
  rw [wordsTheory.add_with_carry_def]
QED

Theorem adc_lem3[local]:
  !r2 r3 : word32. CARRY_OUT r2 r3 F <=> 4294967296 <= w2n r2 + w2n r3
Proof
  rw [wordsTheory.add_with_carry_def]
QED

Theorem adc_lem4[local]:
  !r2 r3 : word32. FST (add_with_carry (r2,r3,F)) = n2w (w2n r2 + w2n r3)
Proof
  rw [wordsTheory.add_with_carry_def]
QED

local
   val i_tm = ``R_mode ms.CPSR.M (n2w ii)``
   val reg_tac =
      asmLib.env_tac
        (fn (t, s) =>
           let
              val r = utilsLib.rhsc (SIMP_CONV (srw_ss()) [] ``^s.REG``)
           in
              (``!ii. (env ^t ^s).REG ^i_tm = ^r ^i_tm``,
               qpat_x_assum `!i:num s:arm_state. P`
                  (fn th =>
                     strip_assume_tac
                        (SIMP_RULE (srw_ss()) [] (Q.SPECL [`^t`, `^s`] th))
                     \\ assume_tac th)
               \\ fs [DISCH_ALL arm_stepTheory.R_x_not_pc,
                      combinTheory.UPDATE_APPLY]
              )
           end)
in
   val state_tac =
      NO_STRIP_FULL_SIMP_TAC (srw_ss())
         [asmPropsTheory.sym_target_state_rel, arm7_target_def,
          asmPropsTheory.all_pcs, arm7_ok_def, arm7_config,
          combinTheory.APPLY_UPDATE_THM, alignmentTheory.aligned_numeric,
          alignmentTheory.align_aligned, set_sepTheory.fun2set_eq,
          integer_wordTheory.overflow_add, fp_to_int_lem2,
          arm_stepTheory.UpdateSingleOfDouble_def,
          arm_stepTheory.SingleOfDouble_def,
          SIMP_RULE (srw_ss()) [] integer_wordTheory.overflow_sub]
      \\ NO_STRIP_REV_FULL_SIMP_TAC (srw_ss()) []
      \\ REPEAT strip_tac
      \\ reg_tac
      \\ imp_res_tac decode_neg_imm8_thm0
      \\ fs [DISCH_ALL arm_stepTheory.R_x_not_pc, combinTheory.UPDATE_APPLY,
             lem1, lem2, lem3, lem3b, lem3c, lem3d, adc_lem2, adc_lem4,
             fp_to_int_lem2, mul_long_lem1, mul_long_lem2, lem4b,
             GSYM wordsTheory.word_mul_def, alignmentTheory.align_aligned]
      \\ srw_tac []
            [combinTheory.APPLY_UPDATE_THM, alignmentTheory.aligned_numeric,
             updateTheory.APPLY_UPDATE_ID, arm_stepTheory.R_mode_11, lem1,
             decode_some_encode_immediate,
             fp_to_int_lem2]
      \\ fs [adc_lem1, adc_lem3]

end

local
   fun number_of_instructions asl =
      case asmLib.strip_bytes_in_memory (List.last asl) of
         SOME l => List.length l div 4
       | NONE => raise mk_HOL_ERR "arm7_targetProofTheory" "number_of_instructions" ""
   fun can_match t = Lib.can (Term.match_term t)
   fun next_tac' asm (gs as (asl, _)) =
      let
         val j = number_of_instructions asl
         val i = j - 1
         val has_branch = asmLib.isConst asm andalso j = 3
         val neg_mem = asmLib.isMem asm andalso boolSyntax.is_neg (hd asl)
         val j = if has_branch then 2 else j
         val n = numLib.term_of_int (j - 1)
      in
         exists_tac n
         \\ simp_tac (srw_ss()++boolSimps.CONJ_ss)
              [asmPropsTheory.asserts_eval,
               asmPropsTheory.asserts2_eval, reg_mode_eq,
               asmPropsTheory.interference_ok_def, arm7_proj_def]
         \\ NTAC 2 strip_tac
         \\ NTAC i (split_bytes_in_memory_tac 4)
         \\ (if neg_mem then
               qabbrev_tac `d = -1w * c`
               \\ imp_res_tac decode_neg_imm12_thm
               \\ imp_res_tac decode_neg_imm8_thm0
             else if asmLib.isJumpCmp asm then
               qabbrev_tac `r = c0 + 0xFFFFFFF4w`
             else if asmLib.isJumpReg asm then
               `~word_bit 1 (ms.REG (R_mode ms.CPSR.M (n2w n))) /\
                ~word_bit 0 (ms.REG (R_mode ms.CPSR.M (n2w n)))`
               by utilsLib.qm_tac [lem11, lem12]
             else all_tac
             )
         \\ NTAC j next_state_tac
         \\ (if has_branch then imp_res_tac bytes_in_memory_thm2 else all_tac)
      end gs
   val (_, _, dest_arm7_enc, is_arm7_enc) =
     HolKernel.syntax_fns1 "arm7_target" "arm7_enc"
   fun get_asm tm = dest_arm7_enc (HolKernel.find_term is_arm7_enc tm)
in
   fun next_tac gs =
     let
       val asm = get_asm (snd gs)
     in
       Q.PAT_ABBREV_TAC `instr = arm7_enc _`
       \\ pop_assum mp_tac
       \\ NO_STRIP_FULL_SIMP_TAC (srw_ss()++boolSimps.LET_ss) enc_rwts
       \\ strip_tac
       \\ qunabbrev_tac `instr`
       \\ NO_STRIP_FULL_SIMP_TAC (srw_ss()) []
       \\ next_tac' asm
       \\ state_tac
     end gs
   val cnext_tac =
      next_tac
      \\ srw_tac [wordsLib.WORD_EXTRACT_ss] []
      \\ full_simp_tac (srw_ss()++wordsLib.WORD_CANCEL_ss) []
end

local
  fun r n = ``ms.REG (R_mode ms.CPSR.M (n2w ^n))``
  val n = r ``n:num``
  val n' = r ``n':num``
  fun tacs imm =
    let
      val l =
        [
         (* Equal *)
         Cases_on `q = 0w`,
         (* Lower *)
         Cases_on `FST (SND p)`,
         (* Less *)
         Cases_on `word_bit 31 q = SND (SND p)`,
         (* Test *)
         (if imm
            then Cases_on `(^n && (i2w i : word32)) = 0w`
          else Cases_on `(^n && ^n') = 0w`)
        ]
    in
      l @ l
    end
  val rwts =
    [Q.SPEC `F` markerTheory.Abbrev_def,
     blastLib.BBLAST_PROVE ``a <> b ==> (0w <> a + -1w * b: word32)``,
     blastLib.BBLAST_PROVE ``a <> b ==> (0w <> -1w * b + a: word32)``,
     word_lo_not_carry, word_lt_n_eq_v]
in
  fun cmp_tac imm =
    Cases_on `c`
    \\ (if imm then
          qabbrev_tac `p = add_with_carry (^n, ~(i2w i : word32),T)`
          \\ qabbrev_tac `q = (-1w * (i2w i : word32) + ^n)`
        else
          qabbrev_tac `p = add_with_carry (^n, ~^n',T)`
          \\ qabbrev_tac `q = (^n + -1w * ^n')`)
    >| tacs imm
    \\ next_tac
    \\ TRY (qunabbrev_tac `p`)
    \\ simp []
    \\ imp_res_tac lem16
    \\ fs rwts
    \\ TRY (qunabbrev_tac `r`)
    \\ TRY (qunabbrev_tac `q`)
    \\ fs [lem7, alignmentTheory.aligned_numeric,
           alignmentTheory.aligned_add_sub, aligned_add]
end

local
  val next_tac' =
    next_tac
    \\ imp_res_tac fp_lem1
    \\ imp_res_tac fp_lem2
    \\ imp_res_tac fp_lem3
    \\ imp_res_tac fp_lem4
    \\ imp_res_tac fp_lem5
    \\ imp_res_tac fp_lem6
    \\ imp_res_tac fp_lem7
    \\ imp_res_tac fp_lem8
in
  val fp_cmp_tac =
    Cases_on `fp64_isNan (ms.FP.REG (n2w n0)) \/
              fp64_isNan (ms.FP.REG (n2w n1))`
    >- next_tac'
    \\ Cases_on `fp64_equal (ms.FP.REG (n2w n0)) (ms.FP.REG (n2w n1))`
    >- next_tac'
    \\ Cases_on `fp64_lessThan (ms.FP.REG (n2w n0)) (ms.FP.REG (n2w n1))`
    \\ next_tac'
end

(* -------------------------------------------------------------------------
   arm7 target_ok
   ------------------------------------------------------------------------- *)

Theorem length_arm7_encode1[local]:
  !c i. LENGTH (arm7_encode1 c i) = 4
Proof
  Cases
  \\ rw [arm7_encode_def, arm7_encode1_def, arm7_encode_fail_def]
  \\ CASE_TAC
  \\ simp []
QED

Theorem length_arm7_encode[local]:
  !l. LENGTH (arm7_encode l) = 4 * LENGTH l
Proof
  Induct >- rw [arm7_encode_def]
  \\ Cases
  \\ rw [arm7_encode_def, length_arm7_encode1]
  \\ fs [arm7_encode_def]
QED

Theorem arm7_encode_not_nil[local]:
  (!c i. arm7_encode1 c i <> []) /\ (!l. (arm7_encode l <> []) = (l <> []))
Proof
  simp_tac std_ss
    [GSYM listTheory.LENGTH_NIL, length_arm7_encode1, length_arm7_encode]
QED

Theorem arm7_encoding[local]:
  !i. LENGTH (arm7_enc i) MOD 4 = 0 /\ arm7_enc i <> []
Proof
  strip_tac
  \\ asmLib.asm_cases_tac `i`
  \\ simp [arm7_enc_def, arm7_fix_nan_def, arm7_cmp_def, arm7_vfp_cmp_def, arm7_encode_fail_def,
           length_arm7_encode1, length_arm7_encode]
  \\ REPEAT CASE_TAC
  \\ rw [length_arm7_encode, length_arm7_encode1, arm7_encode_not_nil]
QED

Theorem i2w_32_signed[local]:
  -2147483648 ≤ i ∧ i ≤ 2147483647 ⇒ w2i (i2w i : word32) = i
Proof
  strip_tac
  \\ irule integer_wordTheory.w2i_i2w
  \\ simp [integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def,
           wordsTheory.INT_MIN_def, wordsTheory.INT_MAX_def,
           wordsTheory.dimword_def, wordsTheory.dimindex_32]
  \\ intLib.ARITH_TAC
QED

Theorem arm7_target_ok[local]:
  target_ok arm7_target
Proof
  rw ([asmPropsTheory.target_ok_def, asmPropsTheory.target_state_rel_def,
        arm7_proj_def, arm7_target_def, arm7_config, arm7_ok_def,
        set_sepTheory.fun2set_eq, arm7_encoding] @ enc_ok_rwts)
   \\ rfs [reg_mode_eq]
   >| [all_tac, Cases_on `ri` \\ Cases_on `cmp`, all_tac, all_tac]
   \\ lfs enc_rwts
   \\ NTAC 3 (rw [Once valid_immediate2])
   \\ imp_res_tac i2w_32_signed
   \\ TRY (`(i2w w1 : word32) ≤ i2w w2` by fs [integer_wordTheory.WORD_LEi, integer_wordTheory.word_0_w2i])
   \\ TRY (`(i2w w2 : word32) ≤ i2w w1` by fs [integer_wordTheory.WORD_LEi, integer_wordTheory.word_0_w2i])
   \\ TRY (`0w ≤ (i2w w1 : word32)` by fs [integer_wordTheory.WORD_LEi, integer_wordTheory.word_0_w2i])
   \\ TRY (`0w ≤ (i2w w2 : word32)` by fs [integer_wordTheory.WORD_LEi, integer_wordTheory.word_0_w2i])
   \\ TRY (`(i2w w1 : word32) < 0w` by fs [integer_wordTheory.WORD_LTi, integer_wordTheory.word_0_w2i])
   \\ TRY (`(i2w w2 : word32) < 0w` by fs [integer_wordTheory.WORD_LTi, integer_wordTheory.word_0_w2i])
   \\ blastLib.FULL_BBLAST_TAC
QED

Theorem word_extract_8:
  w <+ 32w ⇒
  ((7 >< 0) (w:word32)):word8 = (w2w w)
Proof
  blastLib.FULL_BBLAST_TAC
QED

(* -------------------------------------------------------------------------
   arm7 encoder_correct
   ------------------------------------------------------------------------- *)

val print_tac = asmLib.print_tac "correct"

Theorem imm12_lem[local]:
  !i. -4095 <= i /\ i <= 4095 ==>
      0xFFFFF001w <= (i2w i : word32) /\ (i2w i : word32) <= 4095w
Proof
  rpt strip_tac
  \\ `w2i (i2w i : word32) = i`
       by (irule integer_wordTheory.w2i_i2w
           \\ simp [integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def,
                    wordsTheory.INT_MIN_def, wordsTheory.INT_MAX_def,
                    wordsTheory.dimword_def, wordsTheory.dimindex_32]
           \\ intLib.ARITH_TAC)
  \\ `w2i (0xFFFFF001w : word32) = -4095 /\ w2i (4095w : word32) = 4095`
       by EVAL_TAC
  \\ asm_simp_tac bool_ss [integer_wordTheory.WORD_LEi]
  \\ intLib.ARITH_TAC
QED

Theorem imm8_lem[local]:
  !i. -255 <= i /\ i <= 255 ==>
      0xFFFFFF01w <= (i2w i : word32) /\ (i2w i : word32) <= 255w
Proof
  rpt strip_tac
  \\ `w2i (i2w i : word32) = i`
       by (irule integer_wordTheory.w2i_i2w
           \\ simp [integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def,
                    wordsTheory.INT_MIN_def, wordsTheory.INT_MAX_def,
                    wordsTheory.dimword_def, wordsTheory.dimindex_32]
           \\ intLib.ARITH_TAC)
  \\ `w2i (0xFFFFFF01w : word32) = -255 /\ w2i (255w : word32) = 255`
       by EVAL_TAC
  \\ asm_simp_tac bool_ss [integer_wordTheory.WORD_LEi]
  \\ intLib.ARITH_TAC
QED

(* memory offsets: 12-bit immediates, except halfword access which is 8-bit *)

val mem_tac12 =
   `0xFFFFF001w <= c /\ c <= 4095w`
   by (qunabbrev_tac `c` \\ irule imm12_lem
       \\ fs (arm7_config :: asmLib.asm_ok_rwts))
   \\ Cases_on `0w <= c`
   \\ cnext_tac

val mem_tac8 =
   `0xFFFFFF01w <= c /\ c <= 255w`
   by (qunabbrev_tac `c` \\ irule imm8_lem
       \\ fs (arm7_config :: asmLib.asm_ok_rwts))
   \\ Cases_on `0w <= c`
   \\ cnext_tac

val _ = diminish_srw_ss ["NORMEQ"]

Theorem mul_cmp_zero_32[local]:
  (-1w * a + b : word32) = 0w <=> b = a
Proof
  blastLib.BBLAST_TAC
QED

Theorem arm7_encoder_correct:
  encoder_correct arm7_target
Proof
   simp [asmPropsTheory.encoder_correct_def, arm7_target_ok]
   \\ qabbrev_tac `state_rel = target_state_rel arm7_target`
   \\ rw [arm7_target_def, arm7_config, asmSemTheory.asm_step_def]
   \\ qunabbrev_tac `state_rel`
   \\ Cases_on `i`
   >- suspend "Inst"
   >- suspend "Jump"
   >- suspend "JumpCmp"
   >- suspend "Call"
   >- suspend "JumpReg"
   >- suspend "Loc"
QED

Resume arm7_encoder_correct[Inst]:
  Cases_on `i'`
  >- suspend "Skip"
  >- suspend "Const"
  >- suspend "Arith"
  >- suspend "Mem"
  >- suspend "FP"
QED

Resume arm7_encoder_correct[Skip]:
  (*--------------
             Skip
           --------------*)
         print_tac "Skip"
         \\ next_tac
QED

Resume arm7_encoder_correct[Const]:
  qabbrev_tac `c = (i2w i : word32)`
  \\ (*--------------
             Const
           --------------*)
         print_tac "Const"
         \\ REVERSE (Cases_on `EncodeARMImmediate c`)
         >- next_tac
         \\ REVERSE (Cases_on `EncodeARMImmediate ~c`)
         >- (next_tac
             \\ imp_res_tac decode_some_encode_neg_immediate
             \\ simp [])
         \\ cnext_tac
QED

Resume arm7_encoder_correct[Arith]:
  Cases_on `a`
  >~ [`asm$IMul rd ra rb ro`] >- suspend "IMul"
  >~ [`asm$IDiv rq rr ra rb`] >- suspend "IDiv"
  >- suspend "Binop"
  >- suspend "Shift"
  >- suspend "Div"
  >- suspend "LongMul"
  >- suspend "LongDiv"
  >- suspend "AddCarry"
  >- suspend "AddOverflow"
  >- suspend "SubOverflow"
QED

Resume arm7_encoder_correct[IMul]:
  Q.PAT_ABBREV_TAC `instr = arm7_enc _`
  \\ pop_assum mp_tac
  \\ NO_STRIP_FULL_SIMP_TAC (srw_ss()++boolSimps.LET_ss) enc_rwts
  \\ strip_tac
  \\ qunabbrev_tac `instr`
  \\ NO_STRIP_FULL_SIMP_TAC (srw_ss()) []
  \\ exists_tac ``3:num``
  \\ simp_tac (srw_ss()++boolSimps.CONJ_ss)
       [asmPropsTheory.asserts_eval, asmPropsTheory.asserts2_eval,
        reg_mode_eq, asmPropsTheory.interference_ok_def, arm7_proj_def]
  \\ NTAC 2 strip_tac
  \\ NTAC 3 (split_bytes_in_memory_tac 4)
  \\ next_state_tac
  \\ next_state_tac
  \\ fs [combinTheory.APPLY_UPDATE_THM, arm_stepTheory.R_mode_11,
         wordsTheory.WORD_EXTRACT_OVER_MUL, signed_low_32]
  \\ Cases_on
    `-1w * ((ms.REG (R_mode ms.CPSR.M (n2w ra)) *
             ms.REG (R_mode ms.CPSR.M (n2w rb))) >> 31) +
     ((63 >< 32)
       ((sw2sw (ms.REG (R_mode ms.CPSR.M (n2w ra))) : word64) *
        sw2sw (ms.REG (R_mode ms.CPSR.M (n2w rb)))) : word32) = 0w`
  >- (
    next_state_tac_by_conditions [false, true]
    \\ next_state_tac_by_conditions [true, false]
    \\ fs [mul_cmp_zero_32, signed_mul_high_32]
    \\ state_tac)
  \\ next_state_tac_by_conditions [true, false]
  \\ next_state_tac_by_conditions [false, true]
  \\ fs [mul_cmp_zero_32, signed_mul_high_32]
  \\ state_tac
QED

Resume arm7_encoder_correct[IDiv]:
  fs enc_rwts
QED

Resume arm7_encoder_correct[Binop]:
  (*--------------
                Binop
              --------------*)
            print_tac "Binop"
            \\ Cases_on `r`
            >- (Cases_on `b` \\ next_tac)
            \\ Cases_on `(b = Xor) /\ (i = -1)`
            >- next_tac
            \\ Cases_on `b`
            \\ next_tac
QED

Resume arm7_encoder_correct[Shift]:
  (*--------------
                Shift
              --------------*)
            print_tac "Shift"
            \\ reverse (Cases_on`r`)
            >- (
              `?nn. i = &nn` by (fs enc_rwts \\ qexists_tac `Num i` \\ intLib.ARITH_TAC)
              \\ gvs []
              \\ Cases_on `s`
              \\ next_tac)
            >- (
              rename1`Reg r`
              \\ `w2n ((7 >< 0) (s1.regs r):word8) =
                  w2n (s1.regs r)` by (
                fs enc_rwts
                \\ `s1.regs r <+ 32w` by (
                  Cases_on`s1.regs 32`
                  \\ fs[wordsTheory.WORD_LO])
                \\ simp[word_extract_8,wordsTheory.w2w_def])
              \\ Cases_on `s`
              \\ next_tac
              )
QED

Resume arm7_encoder_correct[Div]:
  (*--------------
                Div
              --------------*)
            print_tac "Div"
            \\ next_tac
QED

Resume arm7_encoder_correct[LongMul]:
  (*--------------
                LongMul
              --------------*)
            print_tac "LongMul"
            \\ next_tac
QED

Resume arm7_encoder_correct[LongDiv]:
  (*--------------
                LongDiv
              --------------*)
            print_tac "LongDiv"
            \\ next_tac
QED

Resume arm7_encoder_correct[AddCarry]:
  (*--------------
                AddCarry
              --------------*)
            print_tac "AddCarry"
            \\ qabbrev_tac `r1 = ms.REG (R_mode ms.CPSR.M (n2w n))`
            \\ qabbrev_tac `r2 = ms.REG (R_mode ms.CPSR.M (n2w n0))`
            \\ qabbrev_tac `r3 = ms.REG (R_mode ms.CPSR.M (n2w n1))`
            \\ qabbrev_tac `r4 = ms.REG (R_mode ms.CPSR.M (n2w n2))`
            \\ Cases_on `r4 = 0w`
            >| [
               Cases_on `CARRY_OUT r2 r3 F`,
               Cases_on `CARRY_OUT r2 r3 (CARRY_OUT r4 (-1w) T)`
            ]
            >- suspend "Carry0"
            >- suspend "Carry1"
            >- suspend "Carry2"
            >- suspend "Carry3"
QED

Resume arm7_encoder_correct[Carry0]:
  next_tac
QED

Resume arm7_encoder_correct[Carry1]:
  next_tac
QED

Resume arm7_encoder_correct[Carry2]:
  next_tac
QED

Resume arm7_encoder_correct[Carry3]:
  next_tac
QED

Resume arm7_encoder_correct[AddOverflow]:
  (*--------------
                AddOverflow
              --------------*)
            print_tac "AddOverflow"
            \\ qabbrev_tac `r1 = ms.REG (R_mode ms.CPSR.M (n2w n))`
            \\ qabbrev_tac `r2 = ms.REG (R_mode ms.CPSR.M (n2w n0))`
            \\ qabbrev_tac `r3 = ms.REG (R_mode ms.CPSR.M (n2w n1))`
            \\ qabbrev_tac `r4 = ms.REG (R_mode ms.CPSR.M (n2w n2))`
            \\ Cases_on `OVERFLOW r2 r3 F`
            \\ next_tac
QED

Resume arm7_encoder_correct[SubOverflow]:
  (*--------------
                SubOverflow
              --------------*)
            print_tac "SubOverflow"
            \\ qabbrev_tac `r1 = ms.REG (R_mode ms.CPSR.M (n2w n))`
            \\ qabbrev_tac `r2 = ms.REG (R_mode ms.CPSR.M (n2w n0))`
            \\ qabbrev_tac `r3 = ms.REG (R_mode ms.CPSR.M (n2w n1))`
            \\ qabbrev_tac `r4 = ms.REG (R_mode ms.CPSR.M (n2w n2))`
            \\ Cases_on `OVERFLOW r2 (~r3) T`
            \\ next_tac
QED

Resume arm7_encoder_correct[Mem]:
  (*--------------
                Mem
              --------------*)
            print_tac "Mem"
            \\ Cases_on `a`
            \\ qabbrev_tac `c = (i2w i : word32)`
            \\ Cases_on `m`
            >| [mem_tac12, mem_tac12, mem_tac8, mem_tac12,
                mem_tac12, mem_tac12, mem_tac8, mem_tac12]
QED

Resume arm7_encoder_correct[FP]:
  Cases_on `f`
  >- suspend "FPLess"
  >- suspend "FPLessEqual"
  >- suspend "FPEqual"
  >- suspend "FPAbs"
  >- suspend "FPNeg"
  >- suspend "FPSqrt"
  >- suspend "FPAdd"
  >- suspend "FPSub"
  >- suspend "FPMul"
  >- suspend "FPDiv"
  >- suspend "FPFma"
  >- suspend "FPMov"
  >- suspend "FPMovToReg"
  >- suspend "FPMovFromReg"
  >- suspend "FPToInt"
  >- suspend "FPFromInt"
QED

Theorem aligned_i2w[local]:
  4 int_divides i ⇒ aligned 2 (i2w i : word32)
Proof
  rw [integerTheory.INT_DIVIDES]
  \\ simp [GSYM integer_wordTheory.word_i2w_mul, integer_wordTheory.i2w_pos,
           alignmentTheory.aligned_bitwise_and]
  \\ blastLib.BBLAST_TAC
QED

Theorem branch_offset_i2w[local]:
  (-33554424 ≤ i ∧ i ≤ 33554439 ∧ 4 int_divides i ⇒
    0xFE000008w ≤ (i2w i : word32) ∧ (i2w i : word32) ≤ 0x2000007w ∧
    aligned 2 (i2w i : word32)) ∧
  (-33554420 ≤ i ∧ i ≤ 33554443 ∧ 4 int_divides i ⇒
    0xFE00000Cw ≤ (i2w i : word32) ∧ (i2w i : word32) ≤ 0x200000Bw ∧
    aligned 2 (i2w i : word32))
Proof
  conj_tac \\ strip_tac
  \\ `w2i (i2w i : word32) = i` by
       (irule i2w_32_signed \\ intLib.ARITH_TAC)
  \\ fs ([integer_wordTheory.WORD_LEi, aligned_i2w] @
         map EVAL [``w2i (0xFE000008w : word32)``,
                   ``w2i (0x2000007w : word32)``,
                   ``w2i (0xFE00000Cw : word32)``,
                   ``w2i (0x200000Bw : word32)``])
QED

Resume arm7_encoder_correct[FPLess]:
  print_tac "FPLess"         \\ fp_cmp_tac
QED

Resume arm7_encoder_correct[FPLessEqual]:
  print_tac "FPLessEqual"    \\ fp_cmp_tac
QED

Resume arm7_encoder_correct[FPEqual]:
  print_tac "FPEqual"        \\ fp_cmp_tac
QED

Resume arm7_encoder_correct[FPAbs]:
  print_tac "FPAbs"  \\ next_tac
QED

Resume arm7_encoder_correct[FPNeg]:
  print_tac "FPNeg"  \\ next_tac
QED

fun fp_arith_tac nan_test =
  Cases_on nan_test
  \\ Q.PAT_ABBREV_TAC `instr = arm7_enc _`
  \\ pop_assum mp_tac
  \\ NO_STRIP_FULL_SIMP_TAC (srw_ss() ++ boolSimps.LET_ss) enc_rwts
  \\ strip_tac
  \\ qunabbrev_tac `instr`
  \\ NO_STRIP_FULL_SIMP_TAC (srw_ss()) []
  \\ qexists_tac `6`
  \\ simp_tac (srw_ss() ++ boolSimps.CONJ_ss)
       [asmPropsTheory.asserts_eval, asmPropsTheory.asserts2_eval, reg_mode_eq,
        asmPropsTheory.interference_ok_def, arm7_proj_def]
  \\ qx_gen_tac `env`
  \\ strip_tac
  \\ NTAC 6 (split_bytes_in_memory_tac 4)
  \\ NTAC 3 (next_state_tac_by_conditions [true])
  \\ NTAC 4 next_state_tac
  \\ NTAC 28 (qpat_x_assum `ms.MEM _ = _` kall_tac)
  \\ `!reg. reg < 31 ==> (n2w reg : word5) <> 31w` by (
    qx_gen_tac `reg`
    \\ strip_tac
    \\ `reg < 32` by decide_tac
    \\ simp [wordsTheory.n2w_11])
  \\ asm_simp_tac (srw_ss())
       [asmPropsTheory.sym_target_state_rel, arm7_target_def,
        asmPropsTheory.all_pcs, arm7_ok_def, arm7_config,
        combinTheory.APPLY_UPDATE_THM, alignmentTheory.aligned_numeric,
        alignmentTheory.align_aligned, set_sepTheory.fun2set_eq,
        integer_wordTheory.overflow_add, fp_to_int_lem2,
        arm_stepTheory.UpdateSingleOfDouble_def,
        arm_stepTheory.SingleOfDouble_def,
        SIMP_RULE (srw_ss()) [] integer_wordTheory.overflow_sub,
        fpSemTheory.fix_NaN_def]
  \\ qpat_x_assum `target_state_rel arm7_target s1 ms`
    (strip_assume_tac o SIMP_RULE (srw_ss())
       [asmPropsTheory.sym_target_state_rel, arm7_target_def, arm7_config,
        arm7_ok_def, set_sepTheory.fun2set_eq])
  \\ asm_simp_tac (srw_ss() ++ wordsLib.WORD_EXTRACT_ss)
       [DISCH_ALL arm_stepTheory.R_x_not_pc, combinTheory.APPLY_UPDATE_THM,
        arm_stepTheory.R_mode_11, updateTheory.APPLY_UPDATE_ID]
  \\ `!index current reg.
     current.CPSR.M = ms.CPSR.M ==>
     (env index current).REG (R_mode ms.CPSR.M (n2w reg)) =
     current.REG (R_mode ms.CPSR.M (n2w reg))` by (
    qx_gen_tac `index` \\ qx_gen_tac `current` \\ qx_gen_tac `reg`
    \\ disch_then (fn mode =>
      qpat_assum `!i:num state:arm_state. (env i state).CPSR = state.CPSR /\ _` (fn th =>
        strip_assume_tac
          (SIMP_RULE (srw_ss()) [mode] (SPECL [``index:num``, ``current:arm_state``] th))))
    \\ simp [EVAL ``(-1w : word64)``])
  \\ `!index current address.
       address IN s1.mem_domain ==>
       (env index current).MEM address = current.MEM address` by (
    qx_gen_tac `index` \\ qx_gen_tac `current` \\ qx_gen_tac `address`
    \\ strip_tac
    \\ qpat_assum `!i:num state:arm_state. (env i state).CPSR = state.CPSR /\ _`
         (qspecl_then [`index`, `current`]
            (strip_assume_tac o SIMP_RULE (srw_ss()) [set_sepTheory.fun2set_eq]))
    \\ simp [EVAL ``(-1w : word64)``])
  \\ asm_simp_tac (srw_ss() ++ wordsLib.WORD_EXTRACT_ss)
       [DISCH_ALL arm_stepTheory.R_x_not_pc, combinTheory.APPLY_UPDATE_THM,
        arm_stepTheory.R_mode_11, updateTheory.APPLY_UPDATE_ID]
  \\ rpt strip_tac
  \\ asm_simp_tac (srw_ss() ++ wordsLib.WORD_EXTRACT_ss)
       [DISCH_ALL arm_stepTheory.R_x_not_pc, combinTheory.APPLY_UPDATE_THM,
        arm_stepTheory.R_mode_11, updateTheory.APPLY_UPDATE_ID]
  \\ rename1 `dst = reg`
  \\ `dst < 32 /\ reg < 32` by decide_tac
  \\ simp [EVAL ``(-1w : word64)``];

Resume arm7_encoder_correct[FPSqrt]:
  rename1 `FPSqrt dst src`
  \\ `dst < 31 /\ src < 31` by fs [arm7_asm_ok]
  \\ `fp64_isNan (fp64_sqrt roundTiesToEven (ms.FP.REG (n2w src))) =
         fp64_isNan (fp64_sqrt roundTiesToEven (s1.fp_regs src)) /\
       fp64_equal (fp64_sqrt roundTiesToEven (ms.FP.REG (n2w src)))
                  (fp64_sqrt roundTiesToEven (ms.FP.REG (n2w src))) =
         ~fp64_isNan (fp64_sqrt roundTiesToEven (s1.fp_regs src))` by (
    `ms.FP.REG (n2w src) = s1.fp_regs src` by
      fs [asmPropsTheory.target_state_rel_def, arm7_target_def, arm7_config]
    \\ simp [machine_ieeeTheory.fp64_equal_def, machine_ieeeTheory.fp64_isNan_def,
             binary_ieeeTheory.float_is_nan_impl])
  \\ fp_arith_tac
       `fp64_isNan (fp64_sqrt roundTiesToEven (s1.fp_regs src))`
QED

Resume arm7_encoder_correct[FPAdd]:
  rename1 `FPAdd dst left right`
  \\ `dst < 31 /\ left < 31 /\ right < 31` by fs [arm7_asm_ok]
  \\ `fp64_isNan
         (fp64_add roundTiesToEven (ms.FP.REG (n2w left))
                                  (ms.FP.REG (n2w right))) =
       fp64_isNan (fp64_add roundTiesToEven (s1.fp_regs left) (s1.fp_regs right)) /\
       fp64_equal
         (fp64_add roundTiesToEven (ms.FP.REG (n2w left))
                                  (ms.FP.REG (n2w right)))
         (fp64_add roundTiesToEven (ms.FP.REG (n2w left))
                                  (ms.FP.REG (n2w right))) =
       ~fp64_isNan (fp64_add roundTiesToEven (s1.fp_regs left) (s1.fp_regs right))` by (
    `ms.FP.REG (n2w left) = s1.fp_regs left /\
     ms.FP.REG (n2w right) = s1.fp_regs right` by
      fs [asmPropsTheory.target_state_rel_def, arm7_target_def, arm7_config]
    \\ simp [machine_ieeeTheory.fp64_equal_def, machine_ieeeTheory.fp64_isNan_def,
             binary_ieeeTheory.float_is_nan_impl])
  \\ fp_arith_tac
       `fp64_isNan (fp64_add roundTiesToEven (s1.fp_regs left) (s1.fp_regs right))`
QED

Resume arm7_encoder_correct[FPSub]:
  rename1 `FPSub dst left right`
  \\ `dst < 31 /\ left < 31 /\ right < 31` by fs [arm7_asm_ok]
  \\ `fp64_isNan
         (fp64_sub roundTiesToEven (ms.FP.REG (n2w left))
                                  (ms.FP.REG (n2w right))) =
       fp64_isNan (fp64_sub roundTiesToEven (s1.fp_regs left) (s1.fp_regs right)) /\
       fp64_equal
         (fp64_sub roundTiesToEven (ms.FP.REG (n2w left))
                                  (ms.FP.REG (n2w right)))
         (fp64_sub roundTiesToEven (ms.FP.REG (n2w left))
                                  (ms.FP.REG (n2w right))) =
       ~fp64_isNan (fp64_sub roundTiesToEven (s1.fp_regs left) (s1.fp_regs right))` by (
    `ms.FP.REG (n2w left) = s1.fp_regs left /\
     ms.FP.REG (n2w right) = s1.fp_regs right` by
      fs [asmPropsTheory.target_state_rel_def, arm7_target_def, arm7_config]
    \\ simp [machine_ieeeTheory.fp64_equal_def, machine_ieeeTheory.fp64_isNan_def,
             binary_ieeeTheory.float_is_nan_impl])
  \\ fp_arith_tac
       `fp64_isNan (fp64_sub roundTiesToEven (s1.fp_regs left) (s1.fp_regs right))`
QED

Resume arm7_encoder_correct[FPMul]:
  rename1 `FPMul dst left right`
  \\ `dst < 31 /\ left < 31 /\ right < 31` by fs [arm7_asm_ok]
  \\ `fp64_isNan
         (fp64_mul roundTiesToEven (ms.FP.REG (n2w left))
                                  (ms.FP.REG (n2w right))) =
       fp64_isNan (fp64_mul roundTiesToEven (s1.fp_regs left) (s1.fp_regs right)) /\
       fp64_equal
         (fp64_mul roundTiesToEven (ms.FP.REG (n2w left))
                                  (ms.FP.REG (n2w right)))
         (fp64_mul roundTiesToEven (ms.FP.REG (n2w left))
                                  (ms.FP.REG (n2w right))) =
       ~fp64_isNan (fp64_mul roundTiesToEven (s1.fp_regs left) (s1.fp_regs right))` by (
    `ms.FP.REG (n2w left) = s1.fp_regs left /\
     ms.FP.REG (n2w right) = s1.fp_regs right` by
      fs [asmPropsTheory.target_state_rel_def, arm7_target_def, arm7_config]
    \\ simp [machine_ieeeTheory.fp64_equal_def, machine_ieeeTheory.fp64_isNan_def,
             binary_ieeeTheory.float_is_nan_impl])
  \\ fp_arith_tac
       `fp64_isNan (fp64_mul roundTiesToEven (s1.fp_regs left) (s1.fp_regs right))`
QED

Resume arm7_encoder_correct[FPDiv]:
  rename1 `FPDiv dst left right`
  \\ `dst < 31 /\ left < 31 /\ right < 31` by fs [arm7_asm_ok]
  \\ `fp64_isNan
         (fp64_div roundTiesToEven (ms.FP.REG (n2w left))
                                  (ms.FP.REG (n2w right))) =
       fp64_isNan (fp64_div roundTiesToEven (s1.fp_regs left) (s1.fp_regs right)) /\
       fp64_equal
         (fp64_div roundTiesToEven (ms.FP.REG (n2w left))
                                  (ms.FP.REG (n2w right)))
         (fp64_div roundTiesToEven (ms.FP.REG (n2w left))
                                  (ms.FP.REG (n2w right))) =
       ~fp64_isNan (fp64_div roundTiesToEven (s1.fp_regs left) (s1.fp_regs right))` by (
    `ms.FP.REG (n2w left) = s1.fp_regs left /\
     ms.FP.REG (n2w right) = s1.fp_regs right` by
      fs [asmPropsTheory.target_state_rel_def, arm7_target_def, arm7_config]
    \\ simp [machine_ieeeTheory.fp64_equal_def, machine_ieeeTheory.fp64_isNan_def,
             binary_ieeeTheory.float_is_nan_impl])
  \\ fp_arith_tac
       `fp64_isNan (fp64_div roundTiesToEven (s1.fp_regs left) (s1.fp_regs right))`
QED

Resume arm7_encoder_correct[FPFma]:
  rename1 `FPFma dst left right`
  \\ `dst < 31 /\ left < 31 /\ right < 31` by fs [arm7_asm_ok]
  \\ `fp64_isNan
         (fp64_mul_add roundTiesToEven (ms.FP.REG (n2w left))
                                      (ms.FP.REG (n2w right))
                                      (ms.FP.REG (n2w dst))) =
       fp64_isNan
         (fp64_mul_add roundTiesToEven (s1.fp_regs left) (s1.fp_regs right)
                                      (s1.fp_regs dst)) /\
       fp64_equal
         (fp64_mul_add roundTiesToEven (ms.FP.REG (n2w left))
                                      (ms.FP.REG (n2w right))
                                      (ms.FP.REG (n2w dst)))
         (fp64_mul_add roundTiesToEven (ms.FP.REG (n2w left))
                                      (ms.FP.REG (n2w right))
                                      (ms.FP.REG (n2w dst))) =
       ~fp64_isNan
         (fp64_mul_add roundTiesToEven (s1.fp_regs left) (s1.fp_regs right)
                                      (s1.fp_regs dst))` by (
    `ms.FP.REG (n2w left) = s1.fp_regs left /\
     ms.FP.REG (n2w right) = s1.fp_regs right /\
     ms.FP.REG (n2w dst) = s1.fp_regs dst` by
      fs [asmPropsTheory.target_state_rel_def, arm7_target_def, arm7_config]
    \\ simp [machine_ieeeTheory.fp64_equal_def, machine_ieeeTheory.fp64_isNan_def,
             binary_ieeeTheory.float_is_nan_impl])
  \\ fp_arith_tac
       `fp64_isNan (fp64_mul_add roundTiesToEven (s1.fp_regs left)
                                               (s1.fp_regs right)
                                               (s1.fp_regs dst))`
QED

Resume arm7_encoder_correct[FPMov]:
  print_tac "FPMov"  \\ next_tac
QED

Resume arm7_encoder_correct[FPMovToReg]:
  print_tac "FPMovToReg"   \\ next_tac
QED

Resume arm7_encoder_correct[FPMovFromReg]:
  print_tac "FPMovFromReg" \\ next_tac
QED

Resume arm7_encoder_correct[FPToInt]:
  rename1 `FPToInt dst src`
  \\ namedCases_on `fp64_to_int roundTiesToEven (s1.fp_regs src)` ["", "i"]
  >- fs enc_rwts
  \\ `dst < 31 /\ src < 31` by fs [arm7_asm_ok]
  \\ `dst DIV 2 < 31` by simp [arithmeticTheory.DIV_LT_X]
  \\ namedCases_on `w2i (i2w i : word32) = i` ["", ""]
  >- (
    `fp64_to_int roundTiesToEven (ms.FP.REG (n2w src)) = SOME i` by (
      `ms.FP.REG (n2w src) = s1.fp_regs src` by
        fs [asmPropsTheory.target_state_rel_def, arm7_target_def, arm7_config]
      \\ simp [])
    \\ `dst < 32 /\ src < 32` by decide_tac
    \\ imp_res_tac fp_to_int_lem
    \\ assume_tac (GSYM bitTheory.BIT0_ODD)
    \\ namedCases_on `BIT 0 dst` ["", ""]
    \\ next_tac)
  \\ namedCases_on `ODD dst` ["", ""]
  \\ fs enc_rwts
QED

Resume arm7_encoder_correct[FPFromInt]:
  rename1 `FPFromInt dst src`
  \\ `src < 31` by fs [arm7_asm_ok]
  \\ `src DIV 2 < 31` by simp [arithmeticTheory.DIV_LT_X]
  \\ assume_tac (GSYM bitTheory.BIT0_ODD)
  \\ wordsLib.Cases_on_word_value `(4 >< 4) (n2w dst : word5) : word1`
  \\ next_tac
QED

Resume arm7_encoder_correct[Jump]:
  qmatch_goalsub_rename_tac `arm7_enc (Jump off)`
  \\ qabbrev_tac `c = (i2w off : word32)`
  \\ `0xFE000008w ≤ c ∧ c ≤ 0x2000007w ∧ aligned 2 c` by
       (qunabbrev_tac `c`
        \\ irule (CONJUNCT1 branch_offset_i2w)
        \\ fs enc_rwts)
  \\   print_tac "Jump"
      \\ qabbrev_tac `a = (25 >< 2) (c + 0xFFFFFFF8w): word24`
      \\ next_tac
      \\ imp_res_tac lem15
      \\ simp [lem7, alignmentTheory.aligned_add_sub, aligned_add]
QED

Resume arm7_encoder_correct[JumpCmp]:
  qmatch_goalsub_rename_tac `arm7_enc (JumpCmp c n r off)`
  \\ qabbrev_tac `c0 = (i2w off : word32)`
  \\ `0xFE00000Cw ≤ c0 ∧ c0 ≤ 0x200000Bw ∧ aligned 2 c0` by
       (qunabbrev_tac `c0`
        \\ irule (CONJUNCT2 branch_offset_i2w)
        \\ fs (arm7_config :: asmLib.asm_ok_rwts))
  \\   (*--------------
          JumpCmp
        --------------*)
      print_tac "JumpCmp"
      \\ Cases_on `r`
      >- cmp_tac false
      \\ cmp_tac true
QED

Resume arm7_encoder_correct[Call]:
  qmatch_goalsub_rename_tac `arm7_enc (Call off)`
  \\ qabbrev_tac `c = (i2w off : word32)`
  \\ `0xFE000008w ≤ c ∧ c ≤ 0x2000007w ∧ aligned 2 c` by
       (qunabbrev_tac `c`
        \\ irule (CONJUNCT1 branch_offset_i2w)
        \\ fs enc_rwts)
  \\   print_tac "Call"
      \\ qabbrev_tac `a = (25 >< 2) (c + 0xFFFFFFF8w): word24`
      \\ next_tac
      \\ imp_res_tac lem9
      \\ imp_res_tac lem10
      \\ simp [alignmentTheory.aligned_numeric, alignmentTheory.aligned_add_sub,
               aligned_add]
QED

Resume arm7_encoder_correct[JumpReg]:
  (*--------------
          JumpReg
        --------------*)
      print_tac "JumpReg"
      \\ next_tac
QED

Resume arm7_encoder_correct[Loc]:
  qmatch_goalsub_rename_tac `arm7_enc (Loc n off)`
  \\ qabbrev_tac `c = (i2w off : word32)`
  \\ `aligned 2 c` by
       (qunabbrev_tac `c` \\ irule aligned_i2w \\ fs enc_rwts)
  \\   (*--------------
          Loc
        --------------*)
      print_tac "Loc"
      \\ Cases_on `8w <= c`
      >| [Cases_on `(31 >< 24) (c + 0xFFFFFFF8w) <> 0w : word8`
          >| [all_tac,
              Cases_on `(23 >< 16) (c + 0xFFFFFFF8w) <> 0w : word8`
              >| [all_tac,
                  Cases_on `(15 >< 8) (c + 0xFFFFFFF8w) <> 0w : word8`
              ]
          ],
          Cases_on `(31 >< 24) (-1w * c + 8w) <> 0w : word8`
          >| [all_tac,
              Cases_on `(23 >< 16) (-1w * c + 8w) <> 0w : word8`
              >| [all_tac,
                  Cases_on `(15 >< 8) (-1w * c + 8w) <> 0w : word8`
              ]
          ]
      ]
      \\ next_tac
      \\ rfs [alignmentTheory.align_aligned, alignmentTheory.aligned_numeric]
      \\ rw [combinTheory.APPLY_UPDATE_THM, alignmentTheory.aligned_numeric,
             updateTheory.APPLY_UPDATE_ID, arm_stepTheory.R_mode_11, lem1]
      \\ blastLib.FULL_BBLAST_TAC
QED

Finalise arm7_encoder_correct;

(* -------------------------------------------------------------------------
   asm_arm7: the literal load
   ------------------------------------------------------------------------- *)

(* ldr r, [pc, #imm] loads the literal at the offset off from the
   instruction, in the form of encoder_correct for arm7 *)
Theorem arm7_ldr_lit_correct:
  bytes_in_memory s1.pc (arm7_ldr_lit r off) s1.mem s1.mem_domain ∧
  asm_arm7_ok (ArmLoadLit r w) [off] ∧ target_state_rel arm7_target s1 ms ∧
  bytes_in_memory (s1.pc + i2w off) (arm7_lit w) s1.mem s1.mem_domain ⇒
  ∃n. ∀env.
    interference_ok env (arm7_proj s1.mem_domain) ⇒
    asserts n (λk s. env (n - k) (arm7_next s)) ms
      (λms'. arm7_ok ms' ∧
             (∀pc. pc ∈ all_pcs 4 s1.pc 0 ⇒ ms'.MEM pc = ms.MEM pc) ∧
             ms'.REG RName_PC ∈ all_pcs 4 s1.pc 2)
      (λms'. target_state_rel arm7_target
               (s1 with <| regs := (r =+ w) s1.regs; pc := s1.pc + 4w |>) ms') ∧
    asserts2 (n + 1) (λk. env (n + 1 - k)) arm7_next ms
      (λms1 ms2. ∀x. x ∉ s1.mem_domain ⇒ ms1.MEM x = ms2.MEM x)
Proof
  rw[asm_arm7_ok_def]
  \\ drule_all arm7_ldr_lit_imm \\ strip_tac
  \\ qabbrev_tac `c = (n2w (Num (ABS (off - 8))) : word32)`
  \\ `r < 16 ∧ r ≠ 15` by fs[asmTheory.reg_ok_def, arm7_config]
  \\ fs[arm7_ldr_lit_def, arm7_encode1_def, armTheory.encode_def,
        armTheory.e_load_def, arm7_lit_def]
  \\ exists_tac ``0:num``
  \\ simp_tac (srw_ss()++boolSimps.CONJ_ss)
       [asmPropsTheory.asserts_eval, asmPropsTheory.asserts2_eval, reg_mode_eq,
        asmPropsTheory.interference_ok_def, arm7_proj_def]
  \\ NTAC 2 strip_tac
  \\ Cases_on `8 ≤ off` \\ fs[]
  >- (
    (* add: the literal is at pc + 8 + imm *)
    `bytes_in_memory (s1.pc + (c + 8w))
       [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w] s1.mem s1.mem_domain`
      by (qpat_x_assum `c + 8w = _` (SUBST_ALL_TAC o SYM)
          \\ metis_tac[wordsTheory.WORD_ADD_COMM])
    \\ imp_res_tac bytes_in_memory_thm2
    \\ next_state_tac
    \\ state_tac
    \\ blastLib.BBLAST_TAC)
  (* subtract: the literal is at pc + 8 - imm *)
  \\ `bytes_in_memory (s1.pc + (-1w * c + 8w))
        [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w] s1.mem s1.mem_domain`
       by (qpat_x_assum `-1w * c + 8w = _` (SUBST_ALL_TAC o SYM)
           \\ metis_tac[wordsTheory.WORD_ADD_COMM])
  \\ imp_res_tac bytes_in_memory_thm2
  \\ next_state_tac
  \\ `-1w * (c + 0xFFFFFFF8w) = -1w * c + 8w` by blastLib.BBLAST_TAC
  \\ pop_assum SUBST1_TAC
  \\ state_tac
  \\ blastLib.BBLAST_TAC
QED
