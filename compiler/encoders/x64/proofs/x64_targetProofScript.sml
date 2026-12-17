(*
  Prove `encoder_correct` for x64, and the correctness of the x64
  instructions of asm_x64 that set, keep or test the status flags.
*)
Theory x64_targetProof
Ancestors
  x64_target asmSigned asm_x64
Libs
  x64_stepLib asmLib

val _ = temp_delsimps ["NORMEQ_CONV"]

val _ = temp_delsimps ["lift_disj_eq", "lift_imp_disj"]

val () = wordsLib.guess_lengths()

Overload reg[local] = ``\r. Zr (total_num2Zreg r)``

(* some lemmas ---------------------------------------------------------- *)

val Zreg2num_num2Zreg_imp =
   fst (Thm.EQ_IMP_RULE (SPEC_ALL x64Theory.Zreg2num_num2Zreg))

val const_lem1 =
   blastLib.BBLAST_PROVE
     ``!c: word64. ((63 >< 31) c = 0w: 33 word) ==>
                   0xFFFFFFFF80000000w <= c /\ c <= 0x7FFFFFFFw``

Theorem const_lem2[local]:
  !c: word64.
       [(7 >< 0) c; (15 >< 8) c; (23 >< 16) c; (31 >< 24) c]: word8 list =
       [( 7 ><  0) (w2w c : word32); (15 ><  8) (w2w c : word32);
        (23 >< 16) (w2w c : word32); (31 >< 24) (w2w c : word32)]
Proof
  simp [] \\ blastLib.BBLAST_TAC
QED

val const_lem3 =
   Drule.LIST_CONJ
      [blastLib.BBLAST_PROVE
         ``word_bit 3 (r: word4) \/ ((3 >< 3) r = 1w: word1) ==>
           ((1w: word1) @@ (v2w [r ' 2; r ' 1; r ' 0]: word3) = r)``,
       blastLib.BBLAST_PROVE
         ``~word_bit 3 (r: word4) \/ ((3 >< 3) r = 0w: word1) ==>
           ((0w: word1) @@ (v2w [r ' 2; r ' 1; r ' 0]: word3) = r)``,
       bitstringLib.v2w_n2w_CONV ``v2w [T] : word1``,
       bitstringLib.v2w_n2w_CONV ``v2w [F] : word1``]

val const_lem4 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          ((63 >< 31) c = 0w: 33 word) ==>
          ((31 >< 0) (0xFFFFFFFFw && sw2sw (w2w c: word32) : word64) = c)``

val jump_lem1 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          0xFFFFFFFF8000000Dw <= c /\ c <= 0x80000004w ==>
          0xFFFFFFFF80000000w <= c + 0xFFFFFFFFFFFFFFFBw /\
          c + 0xFFFFFFFFFFFFFFFBw <= 0x7FFFFFFFw``

val jump_lem2 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          0xFFFFFFFF8000000Dw <= c /\ c <= 0x80000004w ==>
          (sw2sw (w2w (c + 0xFFFFFFFFFFFFFFFBw): word32) = c - 5w)``

val jump_lem3 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          0xFFFFFFFF8000000Dw <= c /\ c <= 0x80000004w ==>
          0xFFFFFFFF80000000w <= c + 0xFFFFFFFFFFFFFFF7w /\
          c + 0xFFFFFFFFFFFFFFF7w <= 0x7FFFFFFFw``

val jump_lem4 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          0xFFFFFFFF8000000Dw <= c /\ c <= 0x80000004w ==>
          0xFFFFFFFF80000000w <= c + 0xFFFFFFFFFFFFFFF6w /\
          c + 0xFFFFFFFFFFFFFFF6w <= 0x7FFFFFFFw``

val jump_lem5 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          0xFFFFFFFF8000000Dw <= c /\ c <= 0x80000004w ==>
          0xFFFFFFFF80000000w <= c + 0xFFFFFFFFFFFFFFF4w /\
          c + 0xFFFFFFFFFFFFFFF4w <= 0x7FFFFFFFw``

val jump_lem6 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          0xFFFFFFFF8000000Dw <= c /\ c <= 0x80000004w ==>
          0xFFFFFFFF80000000w <= c + 0xFFFFFFFFFFFFFFF3w /\
          c + 0xFFFFFFFFFFFFFFF3w <= 0x7FFFFFFFw``

val loc_lem1 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          0xFFFFFFFF80000007w <= c /\ c <= 0x80000006w ==>
          0xFFFFFFFF80000000w <= c + 0xFFFFFFFFFFFFFFF9w /\
          c + 0xFFFFFFFFFFFFFFF9w <= 0x7FFFFFFFw``

val loc_lem2 = blastLib.BBLAST_PROVE ``(a || 8w) <> 0w: word4``

val loc_lem3 =
   blastLib.BBLAST_PROVE
      ``(v2w [r ' 3]: word1) @@ (v2w [r ' 2; r ' 1; r ' 0]: word3) = r: word4``

val loc_lem4 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          0xFFFFFFFF80000007w <= c /\ c <= 0x80000006w ==>
          (sw2sw (w2w (c + 0xFFFFFFFFFFFFFFF9w): word32) = c - 7w)``

Theorem binop_lem1[local]:
  ((if b then [x] else []) <> []) = b
Proof
  rw []
QED

Theorem binop_lem5[local]:
  !c: word64. [(7 >< 0) c]: word8 list = [I (w2w c : word8)]
Proof
  simp [] \\ blastLib.BBLAST_TAC
QED

val binop_lem6 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          0xFFFFFFFFFFFFFF80w <= c /\ c <= 0x7Fw ==>
          (sw2sw (w2w c: word8) = c)``

val binop_lem7 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          0xFFFFFFFF80000000w <= c /\ c <= 0x7FFFFFFFw ==>
          (sw2sw (w2w c: word32) = c)``

Theorem binop_lem9b[local]:
  !n. n < 64 ==>
        (0xFFFFFFFFFFFFFF80w: word64) <= n2w n /\ n2w n <= (0x7Fw: word64)
Proof
  lrw [wordsTheory.word_le_n2w]
   \\ `n < 2 ** 63` by simp []
   \\ simp [bitTheory.NOT_BIT_GT_TWOEXP]
QED

Theorem binop_lem9[local]:
  !i: word64 n.
       n < 64 /\ Abbrev (i = n2w n) ==>
       0xFFFFFFFFFFFFFF80w <= i /\ i <= 0x7Fw /\ i <+ 64w /\
       (w2n (w2w i: word6) = n)
Proof
  Cases
   \\ lrw [wordsTheory.word_le_n2w, wordsTheory.word_lo_n2w,
           wordsTheory.w2w_n2w]
   \\ `n' < 18446744073709551616` by decide_tac
   \\ fs [markerTheory.Abbrev_def]
   \\ `n' < 2 ** 63` by simp []
   \\ simp [bitTheory.NOT_BIT_GT_TWOEXP]
QED

val binop_lem10 =
   blastLib.BBLAST_PROVE
      ``!i: word64.
          i <+ 64w ==>
          ((5 >< 0) (sw2sw (w2w i : word8): word64) = w2w i: word6)``

val binop_lem10b =
  binop_lem10
  |> Q.SPEC `n2w n`
  |> Q.DISCH `n < 64`
  |> SIMP_RULE (srw_ss()++ARITH_ss)
       [wordsTheory.word_lo_n2w, arithmeticTheory.LESS_MOD,
        blastLib.BBLAST_PROVE ``(w2w a : word8) = (7 >< 0) (a : word64)``]

Theorem mem_lem1[local]:
  !a n s state.
       target_state_rel x64_target s state /\ n < 16 /\ n <> 4 /\ n <> 5 /\
       s.regs n + a IN s.mem_domain ==>
       (state.MEM (state.REG (num2Zreg n) + a) = s.mem (s.regs n + a))
Proof
  rw [asmPropsTheory.target_state_rel_def, x64_target_def, x64_config_def]
QED

Theorem mem_lem2[local]:
  !a n s state.
    target_state_rel x64_target s state /\ n < 16 /\ n <> 4 /\ n <> 5 /\
    s.regs n + a IN s.mem_domain /\
    s.regs n + a + 1w IN s.mem_domain /\
    s.regs n + a + 2w IN s.mem_domain /\
    s.regs n + a + 3w IN s.mem_domain ==>
    (read_mem32 state.MEM (state.REG (num2Zreg n) + a) =
     s.mem (s.regs n + a + 3w) @@ s.mem (s.regs n + a + 2w) @@
     s.mem (s.regs n + a + 1w) @@ s.mem (s.regs n + a))
Proof
  rw [asmPropsTheory.target_state_rel_def, x64_target_def, x64_config_def,
       x64_stepTheory.read_mem32_def]
QED

Theorem mem_lem2b[local]:
  !a n s state.
    target_state_rel x64_target s state /\ n < 16 /\ n <> 4 /\ n <> 5 /\
    s.regs n + a IN s.mem_domain /\
    s.regs n + a + 1w IN s.mem_domain ==>
    (read_mem16 state.MEM (state.REG (num2Zreg n) + a) =
     s.mem (s.regs n + a + 1w) @@ s.mem (s.regs n + a))
Proof
  rw [asmPropsTheory.target_state_rel_def, x64_target_def, x64_config_def,
       x64_stepTheory.read_mem16_def]
QED

Theorem mem_lem3[local]:
  !a n s state.
    target_state_rel x64_target s state /\ n < 16 /\ n <> 4 /\ n <> 5 /\
    s.regs n + a IN s.mem_domain /\
    s.regs n + a + 1w IN s.mem_domain /\
    s.regs n + a + 2w IN s.mem_domain /\
    s.regs n + a + 3w IN s.mem_domain /\
    s.regs n + a + 4w IN s.mem_domain /\
    s.regs n + a + 5w IN s.mem_domain /\
    s.regs n + a + 6w IN s.mem_domain /\
    s.regs n + a + 7w IN s.mem_domain ==>
    (read_mem64 state.MEM (state.REG (num2Zreg n) + a) =
     s.mem (s.regs n + a + 7w) @@ s.mem (s.regs n + a + 6w) @@
     s.mem (s.regs n + a + 5w) @@ s.mem (s.regs n + a + 4w) @@
     s.mem (s.regs n + a + 3w) @@ s.mem (s.regs n + a + 2w) @@
     s.mem (s.regs n + a + 1w) @@ s.mem (s.regs n + a))
Proof
  rw [asmPropsTheory.target_state_rel_def, x64_target_def, x64_config_def,
       x64_stepTheory.read_mem64_def]
QED

val mem_lem4 =
   blastLib.BBLAST_PROVE
      ``!r: word4. (v2w [r ' 3] : word1) @@ ((2 >< 0) r : word3) = r``

val mem_lem5 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          0xFFFFFFFFFFFFFF80w <= c /\ c <= 0x7Fw ==>
          (sw2sw (w2w c: word8) = c)``

Theorem mem_lem6[local]:
  !r. (2 >< 0) r <> (4w: word3) /\ (2 >< 0) r <> (5w: word3) ==>
        (r = RegNot4or5 r)
Proof
  rw [x64_stepTheory.RegNot4or5_def]
QED

Theorem mem_lem7[local]:
  !r. (2 >< 0) r <> (4w: word3) ==> (r = RegNot4 r)
Proof
  rw [x64_stepTheory.RegNot4_def]
QED

Theorem mem_lem8[local]:
  !r:word4 n.
       ~(3 < n) /\ Abbrev (r = n2w n) ==>
       num2Zreg (w2n r) <> RSP /\
       num2Zreg (w2n r) <> RBP /\
       num2Zreg (w2n r) <> RSI /\
       num2Zreg (w2n r) <> RDI
Proof
  wordsLib.Cases_word_value
   \\ rw [x64Theory.num2Zreg_thm]
   \\ Cases_on `3 < n`
   \\ simp [markerTheory.Abbrev_def]
QED

(*
Theorem mem_lem9[local]:
  !n r: word4.
      n < 16 /\ n <> 4 /\ Abbrev (r = n2w n) /\ ((2 >< 0) r = 4w: word3) ==>
      (zR12 = num2Zreg n)
Proof
  wordsLib.Cases_on_word_value `r`
   \\ rw []
   \\ rfs [markerTheory.Abbrev_def]
   \\ pop_assum (SUBST_ALL_TAC o SYM)
   \\ simp [x64Theory.num2Zreg_thm]
QED

val mem_lem10 = Q.prove(
   `!n r: word4.
      ~(n < 16 /\ n <> 4 /\ Abbrev (r = n2w n) /\ ((3 >< 3) r = (0w: word1)) /\
        ((2 >< 0) r = (4w: word3)))`,
   wordsLib.Cases_on_word_value `r`
   \\ rw [markerTheory.Abbrev_def]
   \\ Cases_on `n < 16`
   \\ simp []
   )
*)

val mem_lem11 =
   blastLib.BBLAST_PROVE
      ``!r: word4. ((3 >< 3) r = (1w: word1)) ==> r ' 3``

val mem_lem12 =
   blastLib.BBLAST_PROVE
      ``!r: word4. ((3 >< 3) r = (0w: word1)) ==> ~r ' 3``

val mem_lem13 =
   blastLib.BBLAST_PROVE
      ``!a: word4. v2w [a ' 2; a ' 1; a ' 0] = (2 >< 0) a : word3``

Theorem mem_lem14[local]:
  !w m :word64 -> word8.
   (w + 7w =+ b7)
     ((w + 6w =+ b6)
        ((w + 5w =+ b5)
           ((w + 4w =+ b4)
              ((w + 3w =+ b3)
                 ((w + 2w =+ b2)
                    ((w + 1w =+ b1)
                       ((w =+ b0) m))))))) =
   (w =+ b0)
     ((w + 1w =+ b1)
        ((w + 2w =+ b2)
           ((w + 3w =+ b3)
              ((w + 4w =+ b4)
                 ((w + 5w =+ b5)
                    ((w + 6w =+ b6)
                       ((w + 7w =+ b7) m)))))))
Proof
  rw [combinTheory.APPLY_UPDATE_THM, FUN_EQ_THM]
   \\ rw []
   \\ full_simp_tac (srw_ss()++wordsLib.WORD_CANCEL_ss) []
QED

Theorem mem_lem15[local]:
  !w v:word64 m :word64 -> word8.
   (w + 3w =+ b3) ((w + 2w =+ b2) ((w + 1w =+ b1) ((w =+ b0) m))) =
   (w =+ b0) ((w + 1w =+ b1) ((w + 2w =+ b2) ((w + 3w =+ b3) m)))
Proof
  srw_tac [wordsLib.WORD_EXTRACT_ss]
      [combinTheory.APPLY_UPDATE_THM, FUN_EQ_THM]
   \\ rw []
   \\ full_simp_tac (srw_ss()++wordsLib.WORD_CANCEL_ss) []
QED

Theorem mem_lem15b[local]:
  !w v:word64 m :word64 -> word8.
  (w + 1w =+ b1) ((w =+ b0) m) = (w =+ b0) ((w + 1w =+ b1) m)
Proof
  srw_tac [wordsLib.WORD_EXTRACT_ss]
      [combinTheory.APPLY_UPDATE_THM, FUN_EQ_THM]
   \\ rw []
   \\ full_simp_tac (srw_ss()++wordsLib.WORD_CANCEL_ss) []
QED

val cmp_lem1 =
   blastLib.BBLAST_PROVE
      ``(!a b: word64. (a + -1w * b = 0w) = (a = b)) /\
        (!a b: word64. (-1w * b + a = 0w) = (a = b))``

val cmp_lem2 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          0xFFFFFFFF8000000Dw <= c /\ c <= 0x80000004w ==>
          (sw2sw (w2w (c + 0xFFFFFFFFFFFFFFFBw): word32) = c - 5w)``

val cmp_lem3 = Thm.CONJ
  (blastLib.BBLAST_PROVE
    ``!a b: word64.
       ((-1w * b + a) ' 63 <=/=>
        (a ' 63 <=/=> b ' 63) /\ ((-1w * b + a) ' 63 <=/=> a ' 63)) <=> a < b``)
  (blastLib.BBLAST_PROVE
    ``!a b: word64.
       ((a + -1w * b) ' 63 <=/=>
        (a ' 63 <=/=> b ' 63) /\ ((a + -1w * b) ' 63 <=/=> a ' 63)) <=> a < b``)

Theorem cmp_lem4[local]:
  !w: word64 a b.
      (7 >< 0) w :: a :: b : word8 list = I (w2w w : word8) :: a :: b
Proof
  simp [] \\ blastLib.BBLAST_TAC
QED

Theorem cmp_lem5[local]:
  !c: word64.
       0xFFFFFFFFFFFFFF80w <= c /\ c <= 0x7Fw ==>
       (((if (7 >< 7) c = 1w: word8 then 0xFFFFFFFFFFFFFF00w else 0w) ||
         ((7 >< 0) c)) = c)
Proof
  rw []
   \\ blastLib.FULL_BBLAST_TAC
QED

Theorem cmp_lem6[local]:
  !c: word64.
       0xFFFFFFFF80000000w <= c /\ c <= 0x7FFFFFFFw ==>
       (((if (31 >< 31) c = 1w: word32 then 0xFFFFFFFF00000000w else 0w) ||
         (31 >< 0) c) = c)
Proof
  rw []
   \\ blastLib.FULL_BBLAST_TAC
QED

Theorem cmp_lem7[local]:
  !rm. is_rax rm = (Zr RAX = rm)
Proof
  Cases \\ rw [x64Theory.is_rax_def]
   \\ CASE_TAC
   \\ simp []
QED

val cmp_lem8 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          0xFFFFFFFF8000000Dw <= c /\ c <= 0x80000004w ==>
          (sw2sw (w2w (c + 0xFFFFFFFFFFFFFFF7w) : word32) + 9w = c)``

val cmp_lem9 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          0xFFFFFFFF8000000Dw <= c /\ c <= 0x80000004w ==>
          (sw2sw (w2w (c + 0xFFFFFFFFFFFFFFF6w) : word32) + 10w = c)``

val cmp_lem10 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          0xFFFFFFFF8000000Dw <= c /\ c <= 0x80000004w ==>
          (sw2sw (w2w (c + 0xFFFFFFFFFFFFFFF4w) : word32) + 12w = c)``

val cmp_lem11 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          0xFFFFFFFF8000000Dw <= c /\ c <= 0x80000004w ==>
          (sw2sw (w2w (c + 0xFFFFFFFFFFFFFFF3w) : word32) + 13w = c)``

val cmp_lem12 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          0xFFFFFFFF8000000Dw <= c /\ c <= 0x80000004w ==>
          (sw2sw
            (((31 >< 24) (c + 0xFFFFFFFFFFFFFFF4w) : word8) @@
             ((23 >< 16) (c + 0xFFFFFFFFFFFFFFF4w) : word8) @@
             ((15 >< 8) (c + 0xFFFFFFFFFFFFFFF4w) : word8) @@
             (w2w (c + 0xFFFFFFFFFFFFFFF4w) : word8)) + 12w = c)``

val cmp_lem13 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          0xFFFFFFFF80000000w <= c /\ c <= 0x7FFFFFFFw ==>
          (sw2sw
            (((31 >< 24) c : word8) @@ ((23 >< 16) c : word8) @@
             ((15 >< 8) c : word8) @@ (w2w c : word8)) = c)``

val cmp_lem14 =
   blastLib.BBLAST_PROVE
      ``!c: word64.
          0xFFFFFFFF8000000Dw <= c /\ c <= 0x80000004w ==>
          (sw2sw
            (((31 >< 24) (c + 0xFFFFFFFFFFFFFFF3w) : word8) @@
             ((23 >< 16) (c + 0xFFFFFFFFFFFFFFF3w) : word8) @@
             ((15 >< 8) (c + 0xFFFFFFFFFFFFFFF3w) : word8) @@
             (w2w (c + 0xFFFFFFFFFFFFFFF3w) : word8)) + 13w = c)``

val adc_lem1 =
  Thm.CONJ (bitstringLib.v2w_n2w_CONV ``v2w [F] : word64``)
           (bitstringLib.v2w_n2w_CONV ``v2w [T] : word64``)

val adc_lem2 = blastLib.BBLAST_PROVE ``a <+ 1w : word64 <=> (a = 0w)``

val overflow_lem =
  blastLib.BBLAST_PROVE ``!a: word64. word_bit 63 a = word_msb a``

Theorem is_rax[local]:
  !n. n < 16 ==> ((RAX = num2Zreg n) = (n = 0))
Proof
  rw [] \\ fs [wordsTheory.NUMERAL_LESS_THM]
QED

Theorem is_rdx[local]:
  !n. n < 16 ==> ((RDX = num2Zreg n) = (n = 2))
Proof
  rw [] \\ fs [wordsTheory.NUMERAL_LESS_THM]
QED

Theorem xmm_reg[local]:
  (!n. n < 8 ==> ((3 >< 3) (n2w n : word4) = 0w : word1)) /\
   (!n. n < 8 ==> ((3 >< 3) (w2w (n2w n : word3) : word4) = 0w : word1)) /\
   (!n. n < 8 ==> ~word_bit 3 (n2w n : word4)) /\
   (!n. n < 16 /\ ~(n < 8) ==> ((3 >< 3) (n2w n : word4) = 1w : word1)) /\
   !n. n < 16 /\ ~(n < 8) ==> word_bit 3 (n2w n : word4)
Proof
  rpt strip_tac
  >- fs [wordsTheory.NUMERAL_LESS_THM]
  >- fs [wordsTheory.NUMERAL_LESS_THM]
  >- (fs [wordsTheory.NUMERAL_LESS_THM] \\ rfs [])
  \\ pop_assum mp_tac
  \\ fs [wordsTheory.NUMERAL_LESS_THM]
QED

val Zreg2num_num2Zreg_8 =
  x64Theory.Zreg2num_num2Zreg
  |> Drule.SPEC_ALL
  |> Q.DISCH `r < 8`
  |> SIMP_RULE arith_ss []
  |> Drule.GEN_ALL

Theorem xmm_reg2[local]:
  (!n r : word4.
      n < 8 /\ Abbrev (r = n2w n) ==>
      (RexReg (F, v2w [r ' 2; r ' 1; r ' 0]) = num2Zreg n)) /\
   (!n r : word4.
      ~(n < 8) /\ n < 16 /\ Abbrev (r = n2w n) ==>
      (RexReg (T, v2w [r ' 2; r ' 1; r ' 0]) = num2Zreg n))
Proof
  rpt strip_tac
   \\ full_simp_tac (srw_ss()++bitstringLib.v2w_n2w_ss)
        [Abbr `r`, wordsTheory.NUMERAL_LESS_THM, x64Theory.RexReg_def]
   \\ fs []
QED

Theorem xmm_reg3[local]:
  !n. n < 8 ==> (w2w (n2w n : word3) = n2w n : word4)
Proof
  rpt strip_tac \\ fs [wordsTheory.NUMERAL_LESS_THM]
QED

val extract_double =
  blastLib.BBLAST_PROVE
   ``(!w: word64 x: word128. (63 >< 0) (bit_field_insert 63 0 w x) = w) /\
     (!w1: word64 w2: word64. (63 >< 0) ((w1 @@ w2) : word128) = w2) /\
     (!w1: word32 w2: word32 x: word128.
       (63 >< 0)
         ((bit_field_insert 63 0 ((w1 @@ w2) : word64) x) << 96 >>> 96) =
       w2w w2 : word64) /\
     !w: word128. (31 >< 0) ((63 >< 0) w : word64) = (31 >< 0) w : word32``

Theorem fp_abs[local]:
  !w. fp64_abs w = (0x7FFFFFFFFFFFFFFFw && w)
Proof
  simp [machine_ieeeTheory.fp64_abs_def, machine_ieeeTheory.fp64_to_float_def,
        binary_ieeeTheory.float_abs_def, machine_ieeeTheory.float_to_fp64_def]
  \\ blastLib.BBLAST_TAC
QED

Theorem fp_neg[local]:
  !w. fp64_negate w = (0x8000000000000000w ?? w)
Proof
  simp [machine_ieeeTheory.fp64_negate_def,
        machine_ieeeTheory.fp64_to_float_def,
        binary_ieeeTheory.float_negate_def,
        machine_ieeeTheory.float_to_fp64_def]
  \\ blastLib.BBLAST_TAC
QED

Theorem fp_compare[local]:
  (!a b. fp64_equal a b = (fp64_compare a b = EQ)) /\
   (!a b. fp64_lessThan a b = (fp64_compare a b = LT)) /\
   (!a b. fp64_lessEqual a b =
          ((fp64_compare a b = LT) \/ (fp64_compare a b = EQ)))
Proof
  simp [machine_ieeeTheory.fp64_equal_def,
        machine_ieeeTheory.fp64_lessEqual_def,
        machine_ieeeTheory.fp64_lessThan_def,
        machine_ieeeTheory.fp64_compare_def,
        binary_ieeeTheory.float_equal_def,
        binary_ieeeTheory.float_less_than_def,
        binary_ieeeTheory.float_less_equal_def]
  \\ rpt strip_tac
  \\ CASE_TAC
QED

Theorem fp64_compare_self[local,simp]:
  !value. fp64_compare value value =
    if fp64_isNan value then UN else EQ
Proof
  gen_tac
  \\ namedCases_on `float_value (fp64_to_float value)` ["number", "", ""]
  \\ simp [machine_ieeeTheory.fp64_compare_def,
           machine_ieeeTheory.fp64_isNan_def,
           binary_ieeeTheory.float_is_nan_def,
           binary_ieeeTheory.float_compare_def]
QED

Theorem fp_to_int_lem[local]:
  !i w : word32.
      (w2i w = i) ==> -0x80000000 <= i /\ i <= 0x7FFFFFFF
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

Theorem imm_lem[local]:
  !i. -2147483648 <= i /\ i <= 2147483647 ==>
      0xFFFFFFFF80000000w <= (i2w i : word64) /\
      (i2w i : word64) <= 0x7FFFFFFFw
Proof
  rpt strip_tac
  \\ `w2i (i2w i : word64) = i`
       by (irule integer_wordTheory.w2i_i2w
           \\ simp [integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def,
                    wordsTheory.INT_MIN_def, wordsTheory.INT_MAX_def,
                    wordsTheory.dimword_def, wordsTheory.dimindex_64]
           \\ intLib.ARITH_TAC)
  \\ `w2i (0xFFFFFFFF80000000w : word64) = -2147483648 /\
      w2i (0x7FFFFFFFw : word64) = 2147483647` by EVAL_TAC
  \\ asm_simp_tac bool_ss [integer_wordTheory.WORD_LEi]
  \\ intLib.ARITH_TAC
QED

(* some rewrites ---------------------------------------------------------- *)

val encode_rwts =
   let
      open x64Theory
   in
      [x64_enc_def, x64_ast_def, x64_fix_nan_ast_def,
       x64_bop_def, x64_cmp_def, x64_sh_def,
       x64_encode_def, encode_def, encode_sse_def, encode_sse_binop_def,
       xmm_mem_to_rm_def, e_gen_rm_reg_def,
       e_ModRM_def, e_opsize_def, rex_prefix_def, e_opc_def, e_rm_imm8_def,
       e_opsize_imm_def, not_byte_def, e_rax_imm_def, e_rm_imm_def,
       e_imm_8_32_def, e_imm_def, e_imm8_def, e_imm16_def, e_imm32_def,
       e_imm64_def, Zsize_width_def, Zbinop_name2num_thm,
       asmSemTheory.is_test_def, total_num2Zreg_def
       ]
   end;

val asm_state_failed =
  TypeBase.accessors_of “:'a asmSem$asm_state” |> last
    |> SPEC_ALL |> concl |> rator |> rand |> rator;

val enc_rwts =
  [x64_config, asmTheory.arch_width_bits_def, asmTheory.arch_wordsize_def,
   Zreg2num_num2Zreg_imp, binop_lem1, loc_lem1, loc_lem2,
   const_lem1, const_lem2, binop_lem9b, jump_lem1, jump_lem3, jump_lem4,
   jump_lem5, jump_lem6, cmp_lem7, is_rax, x64_asm_ok, xmm_reg, xmm_reg3,
   integer_wordTheory.i2w_pos, integer_wordTheory.i2w_minus_1,
   utilsLib.mk_cond_rand_thms [asm_state_failed]] @
  encode_rwts @ asmLib.asm_rwts;

val xenc_rwts =
  [asm_x64_enc_def, x64_enc_list_def, x64_cmp_ast_def, x64_jcc_enc_def,
   cc_Zcond_def, asm_x64_ok_def, asmTheory.cmp_ok_def,
   asmTheory.reg_imm_ok_def, asmTheory.reg_ok_def, x64_jcc_ok_def];

val enc_ok_rwts =
  x64_asm_ok :: encode_rwts @ [asmPropsTheory.enc_ok_def, x64_config];

(* some custom tactics ---------------------------------------------------- *)

val rfs = rev_full_simp_tac (srw_ss());

local
   val rip = ``state.RIP``
   val pc = ``s.pc: word64``
   val w8 = ``:word8``
   fun add_offset x i =
     if i = 0 then x
     else wordsSyntax.mk_word_add (x, wordsSyntax.mk_wordii (i, 64))
   fun bytes_in_memory_thm (m, n) =
      let
         val offset_pc = add_offset (add_offset rip m)
         val (b, r) =
            List.tabulate
              (n, fn i =>
                    let
                      val b = Term.mk_var ("b" ^ Int.toString i, w8)
                      val rip' = offset_pc i
                    in
                      (b,
                       ``(state.MEM ^rip' = ^b) /\ ^rip' IN s.mem_domain``)
                    end) |> ListPair.unzip
          val l = listSyntax.mk_list (b, w8)
          val r = boolSyntax.list_mk_conj r
      in
         Q.prove(
            `!s state.
               target_state_rel x64_target s state /\
               bytes_in_memory ^(add_offset pc m) ^l s.mem s.mem_domain ==>
               (state.exception = NoException) /\
               (state.exception = NoException) /\
               ~state.MXCSR.FZ /\ state.MXCSR.PM /\ state.MXCSR.UM /\
                state.MXCSR.OM /\ state.MXCSR.ZM /\ state.MXCSR.DM /\
                state.MXCSR.IM /\ ~state.MXCSR.DAZ /\ (state.MXCSR.RC = 0w) /\
               ^r`,
            rw [asmPropsTheory.target_state_rel_def, x64_target_def, x64_ok_def,
                x64_config_def, miscTheory.bytes_in_memory_def]
            \\ rfs []
         ) |> Thm.GENL b
      end
   val bytes_in_memory_thm =
     utilsLib.cache 20 (Lib.pair_compare (Int.compare, Int.compare))
       bytes_in_memory_thm
   fun bytes_in_memory offset l =
      Drule.SPECL l
        (bytes_in_memory_thm (Option.getOpt (offset, 0), List.length l))
   fun P s = Lib.mem s ["v", "wv", "zflag", "cflag", "oflag", "sflag", "pflag"]
   fun gen_v thm =
      let
         val vars = Term.free_vars (Thm.concl thm)
         val l = List.filter (P o fst o Term.dest_var) vars
      in
         Thm.GENL l thm
      end
   fun step state =
      gen_v o Q.INST [`s` |-> state] o Drule.DISCH_ALL o x64_stepLib.x64_step
   val is_x64_decode = #4 (HolKernel.syntax_fns1 "x64" "x64_decode")
   val is_x64_next = #4 (HolKernel.syntax_fns1 "x64_target" "x64_next")
   val find_x64_decode = Lib.total (HolKernel.find_term is_x64_decode)
   val get_offset = Option.map (wordsSyntax.uint_of_word o snd) o
                    (Lib.total wordsSyntax.dest_word_add)
   val x64_next =
     Drule.GEN_ALL (Thm.AP_THM x64_targetTheory.x64_next_def ``s:x64_state``)
in
   val is_bytes_in_memory = Lib.can asmLib.dest_bytes_in_memory
   fun bytes_in_memory_tac (asl, g) =
      (case List.mapPartial asmLib.strip_bytes_in_memory asl of
          [l] => imp_res_tac (bytes_in_memory NONE l)
        | _ => NO_TAC) (asl, g)
   fun basic_next_state_tac (asl, g) =
      (case List.mapPartial asmLib.strip_bytes_in_memory asl of
          [] => NO_TAC
        | l => simp [x64_targetTheory.x64_next_def]
               \\ assume_tac (step `ms` (hd l))) (asl, g)
   fun next_state_tac (asl, g) =
     (let
         val x as (pc, l, _, _) =
            List.last
              (List.mapPartial (Lib.total asmLib.dest_bytes_in_memory) asl)
         val x_tm = asmLib.mk_bytes_in_memory x
         val l = fst (listSyntax.dest_list l)
         val th = bytes_in_memory (get_offset pc) l
         val (tac, the_state) =
            case asmLib.find_env is_x64_next g of
               SOME (t, tm) =>
                 let
                    val etm = ``env ^t ^tm : x64_state``
                 in
                    (`!a. a IN s1.mem_domain ==> ((^etm).MEM a = ms.MEM a)`
                     by (qpat_x_assum `!i:num s:x64_state. P`
                           (qspecl_then [`^t`, `^tm`]
                              (strip_assume_tac o SIMP_RULE (srw_ss())
                              [set_sepTheory.fun2set_eq]))
                            \\ simp []),
                     etm)
                 end
             | NONE => (all_tac, ``ms:x64_state``)
      in
         imp_res_tac th
         \\ tac
         \\ assume_tac (step `^the_state` l)
         \\ NO_STRIP_REV_FULL_SIMP_TAC (srw_ss())
              [combinTheory.UPDATE_APPLY, combinTheory.UPDATE_EQ]
         \\ Tactical.PAT_X_ASSUM x_tm kall_tac
         \\ SUBST1_TAC (Thm.SPEC the_state x64_next)
         \\ simp [Zreg2num_num2Zreg_8,
                  combinTheory.UPDATE_APPLY, combinTheory.UPDATE_EQ]
         \\ TRY (Q.PAT_X_ASSUM `NextStateX64 qq = qqq` kall_tac)
      end
      handle List.Empty => FAIL_TAC "next_state_tac: empty") (asl, g)
end;

local
  fun is_n2w_var tm =
    case Lib.total wordsSyntax.dest_n2w tm of
       SOME (v, _) => Term.is_var v
     | NONE => false
  fun mk_abbrev t n =
    let
      val v = "r" ^ (if n = 0 then "" else Int.toString n)
    in
      boolSyntax.mk_eq (Term.mk_var (v, Term.type_of t), t)
    end
  fun abbreviate_n2w (asl, g) =
    (case List.mapPartial asmLib.strip_bytes_in_memory asl of
       [l] =>
         let
           val ts = List.map (HolKernel.find_terms is_n2w_var) l
                    |> List.concat |> Lib.op_mk_set aconv
           val ts =
             List.foldl
               (fn (t, (n, a)) => (n + 1, mk_abbrev t n :: a)) (0, []) ts
         in
           MAP_EVERY (fn tm => qabbrev_tac `^tm`) (snd ts)
         end
     | _ => NO_TAC) (asl, g)
  fun unabbrev_all_tac (asl, g) =
    MAP_EVERY
      (fn (v, tm) => Q.UNABBREV_TAC `^(Term.mk_var (v, Term.type_of tm))`)
      (List.mapPartial (Lib.total markerSyntax.dest_abbrev) asl) (asl, g)
  val sub_overflow = SIMP_RULE (srw_ss()) [] integer_wordTheory.sub_overflow
in
  fun next_tac_prefix l =
    let
      val i = List.length (List.filter (fn i => 0 < i) l)
      val n = numLib.term_of_int i
    in
      EXISTS_TAC n
      \\ SIMP_TAC std_ss [asmPropsTheory.asserts_eval, x64_proj_def,
                          asmPropsTheory.interference_ok_def,
                          asmPropsTheory.asserts2_eval]
      \\ NTAC 2 STRIP_TAC
      \\ Q.PAT_ABBREV_TAC `instr = x64_enc aa`
      \\ NO_STRIP_REV_FULL_SIMP_TAC
           (srw_ss()++ARITH_ss++boolSimps.LET_ss) enc_rwts
      \\ NO_STRIP_FULL_SIMP_TAC std_ss []
      \\ NO_STRIP_REV_FULL_SIMP_TAC (srw_ss()) []
      \\ qunabbrev_tac `instr`
      \\ abbreviate_n2w
      \\ imp_res_tac xmm_reg2
      \\ NO_STRIP_REV_FULL_SIMP_TAC (srw_ss()) []
      \\ MAP_EVERY asmLib.split_bytes_in_memory_tac (List.map Int.abs l)
      \\ NTAC (i + 1) next_state_tac
      \\ (if not (exists (fn i => i < 0) l) then all_tac else
          `s1.pc = ms.RIP` by
             (fs [asmPropsTheory.target_state_rel_def,x64_target_def])
          \\ full_simp_tac std_ss [miscTheory.bytes_in_memory_def,
               addressTheory.word_arith_lemma1])
      \\ fs [x64Theory.RexReg_def, asmPropsTheory.all_pcs, overflow_lem,
             asmPropsTheory.sym_target_state_rel, x64_target_def, sub_overflow,
             x64_config, set_sepTheory.fun2set_eq, integer_wordTheory.overflow,
             const_lem1, const_lem3, const_lem4, loc_lem3, loc_lem4,
             binop_lem6, binop_lem7, jump_lem2, cmp_lem1, cmp_lem3, x64_ok_def,
             x64_stepTheory.rounding_mode_def, fp_abs, fp_neg, fp_compare]
      \\ unabbrev_all_tac
      \\ rw [combinTheory.APPLY_UPDATE_THM, x64Theory.num2Zreg_11,
             binop_lem10b, adc_lem2, wordsTheory.w2w_n2w, extract_double,
             GSYM wordsTheory.word_add_n2w, GSYM wordsTheory.word_mul_def]
      \\ fs [is_rax, is_rdx, adc_lem1, wordsTheory.w2w_n2w]
      \\ rfs []
    end
  fun next_tac l = next_tac_prefix l \\ blastLib.FULL_BBLAST_TAC
  (* the same for goals that state the new pc and flags explicitly: no
     abbreviation of the encoding in the goal *)
  fun xnext_tac_prefix l =
    let
      val i = List.length (List.filter (fn i => 0 < i) l)
      val n = numLib.term_of_int i
    in
      EXISTS_TAC n
      \\ SIMP_TAC std_ss [asmPropsTheory.asserts_eval, x64_proj_def,
                          asmPropsTheory.interference_ok_def,
                          asmPropsTheory.asserts2_eval]
      \\ NTAC 2 STRIP_TAC
      \\ NO_STRIP_REV_FULL_SIMP_TAC
           (srw_ss()++ARITH_ss++boolSimps.LET_ss) (xenc_rwts @ enc_rwts)
      \\ NO_STRIP_FULL_SIMP_TAC std_ss []
      \\ NO_STRIP_REV_FULL_SIMP_TAC (srw_ss()) []
      \\ abbreviate_n2w
      \\ NO_STRIP_REV_FULL_SIMP_TAC (srw_ss()) []
      \\ MAP_EVERY asmLib.split_bytes_in_memory_tac (List.map Int.abs l)
      \\ NTAC (i + 1) next_state_tac
      \\ fs [x64Theory.RexReg_def, asmPropsTheory.all_pcs, overflow_lem,
             asmPropsTheory.sym_target_state_rel, x64_target_def, sub_overflow,
             x64_config, set_sepTheory.fun2set_eq, integer_wordTheory.overflow,
             const_lem1, const_lem3, const_lem4, loc_lem3, loc_lem4,
             binop_lem6, binop_lem7, jump_lem2, cmp_lem1, cmp_lem3, x64_ok_def,
             x64_flag_rel_def, sub_flags_def, and_flags_def,
             finite_mapTheory.FLOOKUP_UPDATE]
      \\ unabbrev_all_tac
      \\ rw [combinTheory.APPLY_UPDATE_THM, x64Theory.num2Zreg_11,
             wordsTheory.w2w_n2w, GSYM wordsTheory.word_add_n2w,
             wordsTheory.word_msb_def]
      \\ fs [is_rax, is_rdx, wordsTheory.w2w_n2w]
      \\ rfs []
    end
end;

local
   fun rule rwt thm =
      if is_bytes_in_memory (Thm.concl thm)
         then PURE_ONCE_REWRITE_RULE [rwt] thm
      else thm
   val not_reg_tac =
      pop_assum (fn th => rule_assum_tac (rule th) \\ assume_tac (SYM th))
   fun highreg v tm =
       case Lib.total boolSyntax.dest_eq tm of
          SOME (l, r) =>
             (case Lib.total wordsSyntax.dest_word_extract l of
                 SOME (h, l, x, _) =>
                    if x ~~ v andalso h ~~ ``3n`` andalso l ~~ ``3n``
                       then (case Lib.total wordsSyntax.uint_of_word r of
                                SOME 0 => SOME true
                              | SOME 1 => SOME false
                              | _ => NONE)
                    else NONE
               | NONE => NONE)
        | NONE => NONE
   fun high_low_reg v =
      fn asl =>
         case (Lib.mk_set o List.mapPartial (highreg v)) asl of
            [true] => (false, true)
          | [false] => (true, false)
          | _ => (false, false)
   val high_low_r1 = high_low_reg ``r1: word4``
   val high_low_r2 = high_low_reg ``r2: word4``
   fun ls_tac tac =
      basic_next_state_tac
      \\ bytes_in_memory_tac
      \\ fsrw_tac [] []
      \\ rfs [Abbr `r2`, mem_lem5, binop_lem7]
      \\ REPEAT (qpat_x_assum `NextStateX64 q = z` (K all_tac))
      \\ rfs [x64Theory.RexReg_def, asmPropsTheory.all_pcs,
              asmPropsTheory.sym_target_state_rel, x64_target_def,
              x64_config, x64_ok_def, set_sepTheory.fun2set_eq,
              REWRITE_RULE [mem_lem14] x64_stepTheory.write_mem64_def,
              REWRITE_RULE [mem_lem15] x64_stepTheory.write_mem32_def,
              REWRITE_RULE [mem_lem15b] x64_stepTheory.write_mem16_def,
              const_lem1, const_lem3, const_lem4, loc_lem3, loc_lem4,
              mem_lem8]
      \\ Q.UNABBREV_TAC `r1`
      \\ rw [combinTheory.APPLY_UPDATE_THM, x64Theory.num2Zreg_11]
      \\ tac
      \\ blastLib.BBLAST_TAC
   fun load_store_tac load (asl, g) =
      let
         val (high_r1, low_r1) = high_low_r1 asl
         val (high_r2, low_r2) = high_low_r2 asl
         val tac =
            if load
               then ls_tac (qabbrev_tac `q = c + ms.REG (num2Zreg n')`)
            else ls_tac (full_simp_tac (srw_ss()++wordsLib.WORD_EXTRACT_ss) [])
         fun tac2 not5 =
           Cases_on `(2 >< 0) r2 = 4w: word3`
           \\ fsrw_tac [] enc_rwts
           >| [all_tac,
              (if not5
                  then `r2 = RegNot4or5 r2`
                       by (fsrw_tac [] [] \\ imp_res_tac mem_lem6)
               else `r2 = RegNot4 r2`
                    by (fsrw_tac [] [] \\ imp_res_tac mem_lem7))
              \\ not_reg_tac
           ]
           \\ rule_assum_tac (REWRITE_RULE [binop_lem5])
           \\ tac
      in
        (
         (if high_r1
             then `r1 ' 3` by imp_res_tac mem_lem11
          else if low_r1
             then `~r1 ' 3` by imp_res_tac mem_lem12
          else all_tac)
         \\ (if high_r2
                then `r2 ' 3` by imp_res_tac mem_lem11
             else if low_r2
                then `~r2 ' 3` by imp_res_tac mem_lem12
             else all_tac)
         \\ Cases_on `(c = 0w) /\ (2 >< 0) r2 <> 5w: word3`
         \\ asmLib.using_first 1 (fn thms => fsrw_tac [] (loc_lem2 :: thms))
         >- tac2 true
         \\ pop_assum (K all_tac)
         \\ Cases_on `0xFFFFFFFFFFFFFF80w <= c /\ c <= 0x7Fw`
         \\ asmLib.using_first 1 (fn thms => fsrw_tac [] thms)
         >- tac2 false
         \\ pop_assum (K all_tac)
         \\ fsrw_tac [] [const_lem2]
         \\ tac2 false
        ) (asl, g)
      end
in
   val load_tac = load_store_tac true
   val store_tac = load_store_tac false
end;

val fp_cmp_tac =
  Cases_on `n < 8`
  \\ Cases_on
       `fp64_compare ((63 >< 0) (ms.XMM_REG (n2w n0)))
                     ((63 >< 0) (ms.XMM_REG (n2w n1))) = UN`
  >- next_tac [4, 5, ~2]
  >- next_tac [4, 5, 2]
  >- next_tac [4, 6, ~2]
  \\ next_tac [4, 6, 2];

(* -------------------------------------------------------------------------
   x64 target_ok
   ------------------------------------------------------------------------- *)

Theorem x64_encoding[local]:
  !i. x64_enc i <> []
Proof
  strip_tac
   \\ Cases_on `LIST_BIND (x64_ast i) x64_encode`
   \\ simp [x64_enc_def, x64_dec_fail_def]
QED

Theorem x64_cmp_neq_p[local]:
  !cmp. x64_cmp cmp <> Z_P
Proof
  Cases \\ simp [x64_cmp_def]
QED

Theorem offset_i2w_signed[local]:
  -2147483648 ≤ i ∧ i ≤ 2147483654 ⇒ w2i (i2w i : word64) = i
Proof
  strip_tac
  \\ irule integer_wordTheory.w2i_i2w
  \\ simp [integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def,
           wordsTheory.INT_MIN_def, wordsTheory.INT_MAX_def,
           wordsTheory.dimword_def, wordsTheory.dimindex_64]
  \\ intLib.ARITH_TAC
QED

Theorem branch_offset_i2w[local]:
  (-2147483635 ≤ i ∧ i ≤ 2147483652 ⇒
    0xFFFFFFFF8000000Dw ≤ (i2w i : word64) ∧
    (i2w i : word64) ≤ 0x80000004w) ∧
  (-2147483641 ≤ i ∧ i ≤ 2147483654 ⇒
    0xFFFFFFFF80000007w ≤ (i2w i : word64) ∧
    (i2w i : word64) ≤ 0x80000006w)
Proof
  conj_tac \\ strip_tac
  \\ `w2i (i2w i : word64) = i` by
       (irule offset_i2w_signed \\ intLib.ARITH_TAC)
  \\ fs ([integer_wordTheory.WORD_LEi] @
         map EVAL [``w2i (0xFFFFFFFF8000000Dw : word64)``,
                   ``w2i (0x80000004w : word64)``,
                   ``w2i (0xFFFFFFFF80000007w : word64)``,
                   ``w2i (0x80000006w : word64)``])
QED

Theorem x64_target_ok[local]:
  target_ok x64_target
Proof
  rw [asmPropsTheory.target_ok_def, asmPropsTheory.target_state_rel_def,
       x64_proj_def, x64_target_def, x64_config, x64_encoding, x64_ok_def,
       set_sepTheory.fun2set_eq, asmPropsTheory.enc_ok_def]
   >| [simp encode_rwts, suspend "Jump", suspend "JumpCmp",
       suspend "Call", suspend "Loc"]
QED

Resume x64_target_ok[Jump]:
  rw [asmPropsTheory.offset_monotonic_def]
  \\ fs (x64_config :: asmLib.asm_ok_rwts)
  \\ imp_res_tac branch_offset_i2w
  \\ simp enc_rwts
QED

Resume x64_target_ok[JumpCmp]:
  Cases_on `ri`
  >| [all_tac,
      Cases_on `~is_test cmp /\ 0xFFFFFFFFFFFFFF80w <= (i2w i : word64) /\
                (i2w i : word64) <= 0x7fw`
      >| [all_tac, Cases_on `r = 0`]]
  \\ rw [asmPropsTheory.offset_monotonic_def]
  \\ fs (x64_config :: asmLib.asm_ok_rwts)
  \\ imp_res_tac branch_offset_i2w
  \\ simp (x64_cmp_neq_p :: enc_rwts)
  \\ rw []
QED

Resume x64_target_ok[Call]:
  rw [asmPropsTheory.offset_monotonic_def]
  \\ fs (x64_config :: asmLib.asm_ok_rwts)
  \\ imp_res_tac branch_offset_i2w
  \\ simp enc_rwts
QED

Resume x64_target_ok[Loc]:
  rw [asmPropsTheory.offset_monotonic_def]
  \\ fs (x64_config :: asmLib.asm_ok_rwts)
  \\ imp_res_tac branch_offset_i2w
  \\ simp enc_rwts
QED

Finalise x64_target_ok;

(* -------------------------------------------------------------------------
   x64 encoder_correct
   ------------------------------------------------------------------------- *)

val print_tac = asmLib.print_tac "";

Theorem word_extract_6:
  w <+ 64w ⇒
  ((5 >< 0) (w:word64)):word6 = (w2w w)
Proof
  blastLib.FULL_BBLAST_TAC
QED

Theorem x64_encoder_correct:
    encoder_correct x64_target
Proof
   simp [asmPropsTheory.encoder_correct_def, x64_target_ok]
   \\ qabbrev_tac `state_rel = target_state_rel x64_target`
   \\ rw [x64_target_def, x64_config, asmSemTheory.asm_step_def]
   \\ qunabbrev_tac `state_rel`
   \\ Cases_on `i`
   >- suspend "Inst"

   >- suspend "Jump"
   >- suspend "JumpCmp"

   >- fsrw_tac [] enc_rwts
   >- suspend "JumpReg"
   >- suspend "Loc"
QED

Resume x64_encoder_correct[Inst]:
  Cases_on `i'`
  >- suspend "Skip"
  >- suspend "Const"
  >- suspend "Arith"
  >- suspend "Mem"
  >- suspend "FP"
QED

Resume x64_encoder_correct[Skip]:
  print_tac "Skip"
         \\ next_tac []
QED

Resume x64_encoder_correct[Const]:
  print_tac "Const"
  \\ qabbrev_tac `c = (i2w i : word64)`
         \\ Cases_on `c = 0w`
         >- (
           Cases_on `word_bit 3 (n2w n : word4)`
           >- (`(3 >< 3) (n2w n : word4) = 1w : word1`
                by (pop_assum mp_tac \\ blastLib.BBLAST_TAC)
              \\ next_tac[])
           \\ `(3 >< 3) (n2w n : word4) = 0w : word1`
              by (pop_assum mp_tac \\ blastLib.BBLAST_TAC)
            \\ next_tac[])
         \\ Cases_on `(63 >< 31) c = 0w : 33 word`
         >| [Cases_on `word_bit 3 (n2w n : word4)`, all_tac]
         \\ next_tac []
QED

Resume x64_encoder_correct[Arith]:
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

Resume x64_encoder_correct[IMul]:
  Cases_on `ro < 4`
  >- (
    fs [wordsTheory.NUMERAL_LESS_THM]
    \\ gvs []
    \\ next_tac_prefix [4,3]
    \\ imp_res_tac is_rax
    \\ imp_res_tac is_rdx
    \\ imp_res_tac (SIMP_RULE (srw_ss()) [EVAL ``num2Zreg 1``]
         (Q.SPEC `1` x64Theory.num2Zreg_11))
    \\ imp_res_tac (SIMP_RULE (srw_ss()) [EVAL ``num2Zreg 3``]
         (Q.SPEC `3` x64Theory.num2Zreg_11))
    \\ fs []
    \\ blastLib.FULL_BBLAST_TAC)
  \\ `4 <= ro` by decide_tac
  \\ Cases_on `word_bit 3 (n2w ro : word4)`
  >- (
    `(3 >< 3) (n2w ro : word4) = 1w : word1` by (
      qpat_x_assum `word_bit 3 _` mp_tac
      \\ blastLib.BBLAST_TAC)
    \\ next_tac [4,4])
  \\ `(3 >< 3) (n2w ro : word4) = 0w : word1` by (
    qpat_x_assum `~word_bit 3 _` mp_tac
    \\ blastLib.BBLAST_TAC)
  \\ next_tac [4,4]
QED

Resume x64_encoder_correct[IDiv]:
  next_tac_prefix [3,4]
  \\ imp_res_tac is_rdx
  \\ fs [combinTheory.APPLY_UPDATE_THM, signed_dividend_parts_64,
         integer_wordTheory.w2i_eq_0]
  \\ rfs []
  \\ mp_tac (Q.ISPEC
       `i2w (w2i (ms.REG RAX) quot w2i (ms.REG (num2Zreg rb))) : word64`
       integer_wordTheory.w2i_ge)
  \\ mp_tac (Q.ISPEC
       `i2w (w2i (ms.REG RAX) quot w2i (ms.REG (num2Zreg rb))) : word64`
       integer_wordTheory.w2i_le)
  \\ simp [integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def,
           wordsTheory.INT_MIN_def, wordsTheory.INT_MAX_def,
           wordsTheory.dimword_def]
  \\ rpt strip_tac
  \\ gs [integerTheory.INT_NOT_LE, integerTheory.INT_NOT_LT,
         integerTheory.INT_LE_LT1, combinTheory.APPLY_UPDATE_THM]
  \\ imp_res_tac is_rax
  \\ rfs []
QED

Resume x64_encoder_correct[Binop]:
  print_tac "Binop"
            \\ Cases_on `r`
            >- (

               Cases_on `(b = Or) /\ (n0 = n')`
               >- next_tac []
               \\ Cases_on `b`
               \\ next_tac []
               )

            \\ Cases_on `(b = Xor) /\ (i = -1)`
            >- next_tac []
            \\ `0xFFFFFFFF80000000w <= (i2w i : word64) /\
                (i2w i : word64) <= 0x7FFFFFFFw`
                 by (irule imm_lem \\ fs enc_rwts)
            \\ Cases_on `b`
            \\ NO_STRIP_FULL_SIMP_TAC (srw_ss()) []
            \\ (
                Cases_on `0xFFFFFFFFFFFFFF80w <= (i2w i : word64) /\
                          (i2w i : word64) <= 0x7fw`
                >- next_tac []
                \\ Cases_on `n0 = 0`
                \\ next_tac []
               )
QED

Resume x64_encoder_correct[Shift]:
  print_tac "Shift"
            \\ reverse (Cases_on`r`)
            >- (
              `?nn. i = &nn` by (fs enc_rwts \\ qexists_tac `Num i` \\ intLib.ARITH_TAC)
              \\ gvs []
              \\ rename1 `Imm (&nn)`
              \\ Cases_on `nn = 1`
              >- (
                Cases_on `s`
                \\ next_tac [])
              \\ ` (0xFFFFFFFFFFFFFF80w):word64 ≤ n2w nn ∧
                  n2w nn ≤ (127w:word64)` by
                fs enc_rwts
              \\ Cases_on `s`
              \\ next_tac []
            )
            >- (
              `n' = 1` by
                fs enc_rwts
              \\ `w2n ((5 >< 0) (s1.regs 1):word6) = w2n (s1.regs 1)` by (
                fs enc_rwts
                \\ `s1.regs 1 <+ 64w` by (
                  Cases_on`s1.regs 1`
                  \\ fs[wordsTheory.WORD_LO])
                \\ simp[word_extract_6,wordsTheory.w2w_def])
              \\ Cases_on`s`
              \\ next_tac [])
QED

Resume x64_encoder_correct[Div]:
  print_tac "Div"
            \\ next_tac []
QED

Resume x64_encoder_correct[LongMul]:
  print_tac "LongMul"
            \\ next_tac []
QED

Resume x64_encoder_correct[LongDiv]:
  print_tac "LongDiv"
            \\ next_tac []
QED

Resume x64_encoder_correct[AddCarry]:
  print_tac "AddCarry"
            \\ Cases_on `word_bit 3 (n2w n2 : word4)`
            >- (`(3 >< 3) (n2w n2 : word4) = 1w : word1`
                by (pop_assum mp_tac \\ blastLib.BBLAST_TAC)
                \\ next_tac [4,1,3,6])
            \\ `(3 >< 3) (n2w n2 : word4) = 0w : word1`
            by (pop_assum mp_tac \\ blastLib.BBLAST_TAC)
            \\ next_tac [4,1,3,5]
QED

Resume x64_encoder_correct[AddOverflow]:
  print_tac "AddOverflow"
            \\ Cases_on `word_bit 3 (n2w n2 : word4)`
            >- (`(3 >< 3) (n2w n2 : word4) = 1w : word1`
                by (pop_assum mp_tac \\ blastLib.BBLAST_TAC)
                \\ next_tac [3, 6]
               )
            \\ `(3 >< 3) (n2w n2 : word4) = 0w : word1`
            by (pop_assum mp_tac \\ blastLib.BBLAST_TAC)
            \\ next_tac [3, 5]
QED

Resume x64_encoder_correct[SubOverflow]:
  print_tac "SubOverflow"
            \\ Cases_on `word_bit 3 (n2w n2 : word4)`
            >- (`(3 >< 3) (n2w n2 : word4) = 1w : word1`
                by (pop_assum mp_tac \\ blastLib.BBLAST_TAC)
                \\ next_tac [3, 6]
               )
            \\ `(3 >< 3) (n2w n2 : word4) = 0w : word1`
            by (pop_assum mp_tac \\ blastLib.BBLAST_TAC)
            \\ next_tac [3, 5]
QED

Resume x64_encoder_correct[Mem]:
  qexists_tac `0`
            \\ simp [asmPropsTheory.asserts_eval,
                     asmPropsTheory.asserts2_eval,
                     asmPropsTheory.interference_ok_def,
                     x64_next_def, x64_proj_def]
            \\ NTAC 2 STRIP_TAC
            \\ Cases_on `a`
            \\ qabbrev_tac `c = (i2w i : word64)`
            \\ `0xFFFFFFFF80000000w <= c /\ c <= 0x7FFFFFFFw`
            by (qunabbrev_tac `c` \\ irule imm_lem
                \\ fs (x64_config :: asmLib.asm_ok_rwts))
            \\ qabbrev_tac `r1 = n2w n : word4`
            \\ qabbrev_tac `r2 = n2w n' : word4`
            \\ `RexReg (r2 ' 3,(2 >< 0) r2) = num2Zreg n'`
            by (simp [mem_lem4, x64Theory.RexReg_def, Abbr `r2`]
                \\ fsrw_tac [] (x64_config :: asmLib.asm_ok_rwts))
            \\ Cases_on `m`
            \\ Q.PAT_ABBREV_TAC `instr = x64_enc aa`
            \\ NO_STRIP_REV_FULL_SIMP_TAC
                  (srw_ss()++ARITH_ss++boolSimps.LET_ss) enc_rwts
            \\ qunabbrev_tac `instr`
            \\ NO_STRIP_FULL_SIMP_TAC (std_ss++listSimps.LIST_ss) []
            \\ NO_STRIP_REV_FULL_SIMP_TAC (srw_ss()) []
            >- suspend "Load"
            >- suspend "Load8"
            >- suspend "Load16"
            >- suspend "Load32"
            >- suspend "Store"
            >- suspend "Store8"
            >- suspend "Store16"

            >- suspend "Store32"
QED

Resume x64_encoder_correct[Load]:
  print_tac "Load"
               \\ `read_mem64 ms.MEM (ms.REG (num2Zreg n') + c) =
                   s1.mem (c + s1.regs n' + 7w) @@
                   s1.mem (c + s1.regs n' + 6w) @@
                   s1.mem (c + s1.regs n' + 5w) @@
                   s1.mem (c + s1.regs n' + 4w) @@
                   s1.mem (c + s1.regs n' + 3w) @@
                   s1.mem (c + s1.regs n' + 2w) @@
                   s1.mem (c + s1.regs n' + 1w) @@
                   s1.mem (c + s1.regs n')`
               by (imp_res_tac (Q.SPECL [`c`, `n'`, `s1`, `ms`] mem_lem3)
                   \\ simp [])
               \\ load_tac
QED

Resume x64_encoder_correct[Load8]:
  print_tac "Load8"
               \\ `ms.MEM (ms.REG (num2Zreg n') + c) = s1.mem (c + s1.regs n')`
               by metis_tac [mem_lem1, wordsTheory.WORD_ADD_COMM]
               \\ load_tac
QED

Resume x64_encoder_correct[Load16]:
  print_tac "Load16"
               \\ `read_mem16 ms.MEM (ms.REG (num2Zreg n') + c) =
                   s1.mem (c + s1.regs n' + 1w) @@
                   s1.mem (c + s1.regs n')`
               by (imp_res_tac (Q.SPECL [`c`, `n'`, `s1`, `ms`] mem_lem2b)
                   \\ simp [])
               \\ load_tac
QED

Resume x64_encoder_correct[Load32]:
  print_tac "Load32"
               \\ `read_mem32 ms.MEM (ms.REG (num2Zreg n') + c) =
                   s1.mem (c + s1.regs n' + 3w) @@
                   s1.mem (c + s1.regs n' + 2w) @@
                   s1.mem (c + s1.regs n' + 1w) @@
                   s1.mem (c + s1.regs n')`
               by (imp_res_tac (Q.SPECL [`c`, `n'`, `s1`, `ms`] mem_lem2)
                   \\ simp [])
               \\ Cases_on
                    `((3 >< 3) r1 = 0w: word1) /\ ((3 >< 3) r2 = 0w: word1)`
               >- (fsrw_tac [] [] \\ load_tac)
               \\ `(7w && (0w: word1) @@ (3 >< 3) (r1: word4) @@
                          (0w: word1) @@ (3 >< 3) (r2: word4)) <> (0w: word4)`
               by (pop_assum mp_tac \\ blastLib.BBLAST_TAC)
               \\ qpat_x_assum `~(a /\ b)` (K all_tac)
               \\ load_tac
QED

Resume x64_encoder_correct[Store]:
  print_tac "Store"
               \\ `?wv. read_mem64 ms.MEM (ms.REG (num2Zreg n') + c) = wv`
               by metis_tac [mem_lem3]
               \\ store_tac
QED

Resume x64_encoder_correct[Store8]:
  print_tac "Store8"
               \\ `?wv. ms.MEM (ms.REG (num2Zreg n') + c) = wv`
               by metis_tac [mem_lem1, wordsTheory.WORD_ADD_COMM]
               \\ wordsLib.Cases_on_word_value `(3 >< 3) r1: word1`
               >| [
                  `3w <+ r1` by (pop_assum mp_tac \\ blastLib.BBLAST_TAC)
                  \\ `3 < n` by rfs [Abbr `r1`, wordsTheory.word_lo_n2w],
                  all_tac
               ]
               \\ wordsLib.Cases_on_word_value `(3 >< 3) r2: word1`
               >| [all_tac, all_tac, all_tac,
                   Cases_on `3 < n` >| [all_tac, imp_res_tac mem_lem8]
               ]
               \\ store_tac
QED

Resume x64_encoder_correct[Store16]:
  print_tac "Store16"
               \\ `?wv. read_mem16 ms.MEM (ms.REG (num2Zreg n') + c) = wv`
               by metis_tac [mem_lem2b]
               \\ Cases_on `((3 >< 3) r1 = 0w: word1) /\ ((3 >< 3) r2 = 0w: word1)`
               >- (fsrw_tac [] [] \\ store_tac)
               \\ `(7w && (0w: word1) @@ (3 >< 3) (r1: word4) @@
                       (0w: word1) @@ (3 >< 3) (r2: word4)) <> (0w: word4)`
                 by (pop_assum mp_tac \\ blastLib.BBLAST_TAC)
               \\ qpat_x_assum `~(a /\ b)` (K all_tac)
               \\ store_tac
QED

Resume x64_encoder_correct[Store32]:
  print_tac "Store32"
            \\ `?wv. read_mem32 ms.MEM (ms.REG (num2Zreg n') + c) = wv`
            by metis_tac [mem_lem2]
            \\ Cases_on `((3 >< 3) r1 = 0w: word1) /\ ((3 >< 3) r2 = 0w: word1)`
            >- (fsrw_tac [] [] \\ store_tac)
            \\ `(7w && (0w: word1) @@ (3 >< 3) (r1: word4) @@
                       (0w: word1) @@ (3 >< 3) (r2: word4)) <> (0w: word4)`
            by (pop_assum mp_tac \\ blastLib.BBLAST_TAC)
            \\ qpat_x_assum `~(a /\ b)` (K all_tac)
            \\ store_tac
QED

Resume x64_encoder_correct[FP]:
  print_tac "FP"
         \\ Cases_on `f`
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

Resume x64_encoder_correct[FPLess]:
  print_tac "FPLess" \\ fp_cmp_tac
QED

Resume x64_encoder_correct[FPLessEqual]:
  print_tac "FPLessEqual" \\ fp_cmp_tac
QED

Resume x64_encoder_correct[FPEqual]:
  print_tac "FPEqual" \\ fp_cmp_tac
QED

Resume x64_encoder_correct[FPAbs]:
  print_tac "FPAbs" \\ next_tac [5, 5]
QED

Resume x64_encoder_correct[FPNeg]:
  print_tac "FPNeg" \\ next_tac [5, 5]
QED

Resume x64_encoder_correct[FPSqrt]:
  rename1 `FPSqrt dst src`
  \\ `src < 8` by fs [x64_asm_ok]
  \\ Cases_on `fp64_isNan (fp64_sqrt roundTiesToEven
                 ((63 >< 0) (ms.XMM_REG (n2w src))))`
  >- (
    next_tac_prefix [4, 4, 6]
    \\ rfs [Zreg2num_num2Zreg_8, fpSemTheory.fix_NaN_def])
  \\ next_tac_prefix [4, 4, ~6]
  \\ rfs [Zreg2num_num2Zreg_8, fpSemTheory.fix_NaN_def]
QED

Resume x64_encoder_correct[FPAdd]:
  rename1 `FPAdd dst left src`
  \\ `left = dst /\ dst < 8 /\ src < 8` by fs [x64_asm_ok]
  \\ qpat_x_assum `left = dst` SUBST_ALL_TAC
  \\ Cases_on `fp64_isNan (fp64_add roundTiesToEven
                 ((63 >< 0) (ms.XMM_REG (n2w dst)))
                 ((63 >< 0) (ms.XMM_REG (n2w src))))`
  >- (
    next_tac_prefix [4, 4, 6]
    \\ rfs [Zreg2num_num2Zreg_8, fpSemTheory.fix_NaN_def])
  \\ next_tac_prefix [4, 4, ~6]
  \\ rfs [Zreg2num_num2Zreg_8, fpSemTheory.fix_NaN_def]
QED

Resume x64_encoder_correct[FPSub]:
  rename1 `FPSub dst left src`
  \\ `left = dst /\ dst < 8 /\ src < 8` by fs [x64_asm_ok]
  \\ qpat_x_assum `left = dst` SUBST_ALL_TAC
  \\ Cases_on `fp64_isNan (fp64_sub roundTiesToEven
                 ((63 >< 0) (ms.XMM_REG (n2w dst)))
                 ((63 >< 0) (ms.XMM_REG (n2w src))))`
  >- (
    next_tac_prefix [4, 4, 6]
    \\ rfs [Zreg2num_num2Zreg_8, fpSemTheory.fix_NaN_def])
  \\ next_tac_prefix [4, 4, ~6]
  \\ rfs [Zreg2num_num2Zreg_8, fpSemTheory.fix_NaN_def]
QED

Resume x64_encoder_correct[FPMul]:
  rename1 `FPMul dst left src`
  \\ `left = dst /\ dst < 8 /\ src < 8` by fs [x64_asm_ok]
  \\ qpat_x_assum `left = dst` SUBST_ALL_TAC
  \\ Cases_on `fp64_isNan (fp64_mul roundTiesToEven
                 ((63 >< 0) (ms.XMM_REG (n2w dst)))
                 ((63 >< 0) (ms.XMM_REG (n2w src))))`
  >- (
    next_tac_prefix [4, 4, 6]
    \\ rfs [Zreg2num_num2Zreg_8, fpSemTheory.fix_NaN_def])
  \\ next_tac_prefix [4, 4, ~6]
  \\ rfs [Zreg2num_num2Zreg_8, fpSemTheory.fix_NaN_def]
QED

Resume x64_encoder_correct[FPDiv]:
  rename1 `FPDiv dst left src`
  \\ `left = dst /\ dst < 8 /\ src < 8` by fs [x64_asm_ok]
  \\ qpat_x_assum `left = dst` SUBST_ALL_TAC
  \\ Cases_on `fp64_isNan (fp64_div roundTiesToEven
                 ((63 >< 0) (ms.XMM_REG (n2w dst)))
                 ((63 >< 0) (ms.XMM_REG (n2w src))))`
  >- (
    next_tac_prefix [4, 4, 6]
    \\ rfs [Zreg2num_num2Zreg_8, fpSemTheory.fix_NaN_def])
  \\ next_tac_prefix [4, 4, ~6]
  \\ rfs [Zreg2num_num2Zreg_8, fpSemTheory.fix_NaN_def]
QED

Resume x64_encoder_correct[FPFma]:
  print_tac "FPFma" \\ next_tac []
QED

Resume x64_encoder_correct[FPMov]:
  print_tac "FPMov" \\ next_tac []
QED

Resume x64_encoder_correct[FPMovToReg]:
  print_tac "FPMovToReg" \\ next_tac []
QED

Resume x64_encoder_correct[FPMovFromReg]:
  print_tac "FPMovFromReg" \\ next_tac []
QED

Resume x64_encoder_correct[FPToInt]:
  print_tac "FPToInt"
             \\ Cases_on `fp64_to_int roundTiesToEven (s1.fp_regs n0)`
             >- next_tac []
             \\ rename1 `fp64_to_int roundTiesToEven _ = SOME i`
             \\ Cases_on `w2i (i2w i : word32) = i`
             >- (
                 imp_res_tac fp_to_int_lem
                 \\ next_tac [4, 5]
                )
             \\ next_tac []
QED

Resume x64_encoder_correct[FPFromInt]:
  (print_tac "FPFromInt" \\ next_tac [])
QED

Resume x64_encoder_correct[Jump]:
  qmatch_goalsub_rename_tac `x64_enc (Jump off)`
  \\ qabbrev_tac `c = (i2w off : word64)`
  \\ `0xFFFFFFFF8000000Dw ≤ c ∧ c ≤ 0x80000004w` by
       (qunabbrev_tac `c`
        \\ irule (CONJUNCT1 branch_offset_i2w)
        \\ fs (x64_config :: asmLib.asm_ok_rwts))
  \\   print_tac "Jump"
      \\ next_tac []
QED

Resume x64_encoder_correct[JumpCmp]:
  qmatch_goalsub_rename_tac `x64_enc (JumpCmp c n r off)`
  \\ qabbrev_tac `c0 = (i2w off : word64)`
  \\ `0xFFFFFFFF8000000Dw ≤ c0 ∧ c0 ≤ 0x80000004w` by
       (qunabbrev_tac `c0`
        \\ irule (CONJUNCT1 branch_offset_i2w)
        \\ fs (x64_config :: asmLib.asm_ok_rwts))
  \\   print_tac "JumpCmp"
      \\ Cases_on `r`
      >~ [`asm$Reg _`] >- suspend "CmpReg"
      >~ [`asm$Imm _`] >- suspend "CmpImm"
QED

Resume x64_encoder_correct[CmpReg]:
  Cases_on `c`
  >| [suspend "CmpRegEqual",
      suspend "CmpRegLower",
      suspend "CmpRegLess",
      suspend "CmpRegTest",
      suspend "CmpRegNotEqual",
      suspend "CmpRegNotLower",
      suspend "CmpRegNotLess",
      suspend "CmpRegNotTest"]
QED

Resume x64_encoder_correct[CmpRegEqual]:
  next_tac [3]
QED

Resume x64_encoder_correct[CmpRegLower]:
  next_tac [3]
QED

Resume x64_encoder_correct[CmpRegLess]:
  next_tac [3]
QED

Resume x64_encoder_correct[CmpRegTest]:
  next_tac [3]
QED

Resume x64_encoder_correct[CmpRegNotEqual]:
  next_tac [3]
QED

Resume x64_encoder_correct[CmpRegNotLower]:
  next_tac [3]
QED

Resume x64_encoder_correct[CmpRegNotLess]:
  next_tac [3]
QED

Resume x64_encoder_correct[CmpRegNotTest]:
  next_tac [3]
QED

Resume x64_encoder_correct[CmpImm]:
  `0xFFFFFFFF80000000w <= (i2w i : word64) /\
          (i2w i : word64) <= 0x7FFFFFFFw`
           by (irule imm_lem \\ fs enc_rwts)
      \\ Cases_on `c`
  >| [suspend "CmpImmEqual",
      suspend "CmpImmLower",
      suspend "CmpImmLess",
      suspend "CmpImmTest",
      suspend "CmpImmNotEqual",
      suspend "CmpImmNotLower",
      suspend "CmpImmNotLess",
      suspend "CmpImmNotTest"]
QED

Resume x64_encoder_correct[CmpImmEqual]:
  Cases_on `0xFFFFFFFFFFFFFF80w <= (i2w i : word64) /\ (i2w i : word64) <= 0x7fw`
        >- next_tac [4]
        \\ Cases_on `n = 0`
        >- next_tac [6]
        \\ next_tac [7]
QED

Resume x64_encoder_correct[CmpImmLower]:
  Cases_on `0xFFFFFFFFFFFFFF80w <= (i2w i : word64) /\ (i2w i : word64) <= 0x7fw`
        >- next_tac [4]
        \\ Cases_on `n = 0`
        >- next_tac [6]
        \\ next_tac [7]
QED

Resume x64_encoder_correct[CmpImmLess]:
  Cases_on `0xFFFFFFFFFFFFFF80w <= (i2w i : word64) /\ (i2w i : word64) <= 0x7fw`
        >- next_tac [4]
        \\ Cases_on `n = 0`
        >- next_tac [6]
        \\ next_tac [7]
QED

Resume x64_encoder_correct[CmpImmTest]:
  Cases_on `n = 0`
        >- next_tac [6]
        \\ next_tac [7]
QED

Resume x64_encoder_correct[CmpImmNotEqual]:
  Cases_on `0xFFFFFFFFFFFFFF80w <= (i2w i : word64) /\ (i2w i : word64) <= 0x7fw`
        >- next_tac [4]
        \\ Cases_on `n = 0`
        >- next_tac [6]
        \\ next_tac [7]
QED

Resume x64_encoder_correct[CmpImmNotLower]:
  Cases_on `0xFFFFFFFFFFFFFF80w <= (i2w i : word64) /\ (i2w i : word64) <= 0x7fw`
        >- next_tac [4]
        \\ Cases_on `n = 0`
        >- next_tac [6]
        \\ next_tac [7]
QED

Resume x64_encoder_correct[CmpImmNotLess]:
  Cases_on `0xFFFFFFFFFFFFFF80w <= (i2w i : word64) /\ (i2w i : word64) <= 0x7fw`
        >- next_tac [4]
        \\ Cases_on `n = 0`
        >- next_tac [6]
        \\ next_tac [7]
QED

Resume x64_encoder_correct[CmpImmNotTest]:
  Cases_on `n = 0`
        >- next_tac [6]
        \\ next_tac [7]
QED

Resume x64_encoder_correct[JumpReg]:
  print_tac "JumpReg"
      \\ wordsLib.Cases_on_word_value `(3 >< 3) (n2w n : word4): word1`
      \\ next_tac []
QED

Resume x64_encoder_correct[Loc]:
  qmatch_goalsub_rename_tac `x64_enc (Loc n off)`
  \\ qabbrev_tac `c = (i2w off : word64)`
  \\ `0xFFFFFFFF80000007w ≤ c ∧ c ≤ 0x80000006w` by
       (qunabbrev_tac `c`
        \\ irule (CONJUNCT2 branch_offset_i2w)
        \\ fs (x64_config :: asmLib.asm_ok_rwts))
  \\   print_tac "Loc"
      \\ next_tac []
QED

Finalise x64_encoder_correct;

(* -------------------------------------------------------------------------
   asm_x64: cmp, test, nop and the conditional branch
   ------------------------------------------------------------------------- *)

(* The bytes bs run from ms to a state satisfying Q, in the form of
   encoder_correct for x64. *)
Definition x64_code_correct_def:
  x64_code_correct bs (s1:64 asm_state) ms Q ⇔
    ∃n. ∀env.
      interference_ok env (x64_proj s1.mem_domain) ⇒
      asserts n (λk s. env (n - k) (x64_next s)) ms
        (λms'. x64_ok ms' ∧
               (∀pc. pc ∈ all_pcs (LENGTH bs) s1.pc 0 ⇒ ms'.MEM pc = ms.MEM pc) ∧
               ms'.RIP ∈ all_pcs (LENGTH bs) s1.pc 0)
        Q ∧
      asserts2 (n + 1) (λk. env (n + 1 - k)) x64_next ms
        (λms1 ms2. ∀x. x ∉ s1.mem_domain ⇒ ms1.MEM x = ms2.MEM x)
End

Theorem x64_cmp_correct:
  asm_x64_ok (XCmp x ri) ∧ target_state_rel x64_target s1 ms ∧
  bytes_in_memory s1.pc (asm_x64_enc (XCmp x ri)) s1.mem s1.mem_domain ⇒
  x64_code_correct (asm_x64_enc (XCmp x ri)) s1 ms
    (λms'. target_state_rel x64_target
             (s1 with pc := s1.pc + n2w (LENGTH (asm_x64_enc (XCmp x ri)))) ms' ∧
           x64_flag_rel (sub_flags (s1.regs x) (reg_imm ri s1)) ms')
Proof
  Cases_on `ri`
  >- (
    rw[x64_code_correct_def] \\ xnext_tac_prefix [])
  \\ rw[x64_code_correct_def]
  \\ `0xFFFFFFFF80000000w <= (i2w i : word64) /\ (i2w i : word64) <= 0x7FFFFFFFw`
       by (irule imm_lem \\ fs (xenc_rwts @ enc_rwts))
  \\ Cases_on `0xFFFFFFFFFFFFFF80w <= (i2w i : word64) /\ (i2w i : word64) <= 0x7fw`
  >- (
    xnext_tac_prefix [] \\ blastLib.FULL_BBLAST_TAC)
  \\ Cases_on `x = 0` \\ gvs[]
  \\ xnext_tac_prefix [] \\ blastLib.FULL_BBLAST_TAC
QED

Theorem x64_test_correct:
  asm_x64_ok (XTest x ri) ∧ target_state_rel x64_target s1 ms ∧
  bytes_in_memory s1.pc (asm_x64_enc (XTest x ri)) s1.mem s1.mem_domain ⇒
  x64_code_correct (asm_x64_enc (XTest x ri)) s1 ms
    (λms'. target_state_rel x64_target
             (s1 with pc := s1.pc + n2w (LENGTH (asm_x64_enc (XTest x ri)))) ms' ∧
           x64_flag_rel (and_flags (s1.regs x) (reg_imm ri s1)) ms')
Proof
  Cases_on `ri`
  >- (rw[x64_code_correct_def] \\ xnext_tac_prefix [])
  \\ rw[x64_code_correct_def]
  \\ `0xFFFFFFFF80000000w <= (i2w i : word64) /\ (i2w i : word64) <= 0x7FFFFFFFw`
       by (irule imm_lem \\ fs (xenc_rwts @ enc_rwts))
  \\ Cases_on `x = 0` \\ gvs[]
  \\ xnext_tac_prefix [] \\ blastLib.FULL_BBLAST_TAC
QED

Theorem x64_nop_correct:
  target_state_rel x64_target s1 ms ∧
  bytes_in_memory s1.pc (x64_enc (Inst Skip)) s1.mem s1.mem_domain ⇒
  x64_code_correct (x64_enc (Inst Skip)) s1 ms
    (λms'. target_state_rel x64_target (s1 with pc := s1.pc + 1w) ms' ∧
           ms'.EFLAGS = ms.EFLAGS)
Proof
  rw[x64_code_correct_def]
  \\ xnext_tac_prefix []
QED

Theorem jcc_ok_lem[local]:
  x64_jcc_ok off ⇒
  i2w off + 0xFFFFFFFFFFFFFFFAw = (i2w (off - 6) : word64) ∧
  0xFFFFFFFF80000000w ≤ (i2w (off - 6) : word64) ∧
  (i2w (off - 6) : word64) ≤ 0x7FFFFFFFw
Proof
  strip_tac
  \\ qspec_then `off - 6` mp_tac imm_lem
  \\ impl_tac >- (fs[x64_jcc_ok_def] \\ intLib.ARITH_TAC)
  \\ rw[]
  \\ `0xFFFFFFFFFFFFFFFAw = (i2w (-6) : word64)` by EVAL_TAC
  \\ pop_assum SUBST1_TAC
  \\ simp[integer_wordTheory.word_i2w_add, integerTheory.int_sub]
QED

Theorem x64_jcc_enc_length:
  x64_jcc_ok off ⇒ LENGTH (x64_jcc_enc cc off) = 6
Proof
  strip_tac \\ drule jcc_ok_lem \\ strip_tac
  \\ Cases_on `cc` \\ simp([x64_jcc_enc_def, cc_Zcond_def] @ encode_rwts)
QED

Theorem x64_jcc_correct:
  x64_jcc_ok off ∧ cc_holds cc fl = SOME b ∧ x64_flag_rel fl ms ∧
  target_state_rel x64_target s1 ms ∧
  bytes_in_memory s1.pc (x64_jcc_enc cc off) s1.mem s1.mem_domain ⇒
  x64_code_correct (x64_jcc_enc cc off) s1 ms
    (λms'. target_state_rel x64_target
             (s1 with pc := if b then s1.pc + i2w off else s1.pc + 6w) ms')
Proof
  strip_tac \\ drule jcc_ok_lem \\ strip_tac
  \\ fs[x64_code_correct_def]
  \\ Cases_on `cc` \\ gvs[cc_holds_def, x64_flag_rel_def, AllCaseEqs()]
  \\ xnext_tac_prefix []
  \\ qpat_x_assum `_ = i2w (off - 6)` (SUBST_ALL_TAC o SYM) \\ simp[]
QED
