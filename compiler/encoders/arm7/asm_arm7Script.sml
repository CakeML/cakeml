(*
  An ARMv7 instruction set for the arm7 instance of labLang: the asm
  instructions, encoded as arm7_enc encodes them, and a load of a
  constant from a literal pool, ldr r, [pc, #imm].

  The constant of a literal load is a literal: the assembler places it
  in a literal pool near the code and encodes the load given the offset
  of the literal from the instruction (arm7_ldr_lit). The pc reads as
  the address of the instruction plus 8, and the 12-bit immediate gives
  a reach of 4095 bytes in either direction.
*)
Theory asm_arm7
Ancestors
  arm7_target
Libs
  wordsLib blastLib

val () = wordsLib.guess_lengths()

(* -- instructions -- *)

Datatype:
  asm_arm7 =
    ArmInst inst              (* an asm instruction *)
  | ArmLoadLit num word32     (* ldr r, [pc, #imm]: r := w, read from a literal *)
End

(* A constant that arm7_enc encodes without a literal: an immediate, or
   the complement of one. *)
Definition arm7_imm_const_def:
  arm7_imm_const (w:word32) ⇔
    IS_SOME (EncodeARMImmediate w) ∨ IS_SOME (EncodeARMImmediate (~w))
End

(* an asm instruction as an arm7 instruction: a constant that has no
   immediate encoding is loaded from a literal *)
Definition asm_to_arm7_def:
  asm_to_arm7 (Const r i) =
    (if arm7_imm_const (i2w i) then ArmInst (Const r i)
     else ArmLoadLit r (i2w i)) ∧
  asm_to_arm7 i = ArmInst i
End

(* -- literals and encodings -- *)

(* the literal that holds a word: its bytes, little-endian *)
Definition arm7_lit_def:
  arm7_lit (w:word32) =
    [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w] : word8 list
End

Definition asm_arm7_lits_def:
  asm_arm7_lits (ArmInst i) = [] ∧
  asm_arm7_lits (ArmLoadLit r w) = [arm7_lit w]
End

(* ldr r, [pc, #imm] (condition AL) for a literal off bytes from the
   instruction *)
Definition arm7_ldr_lit_def:
  arm7_ldr_lit r (off:int) =
    arm7_encode1 14w
      (Load (LoadLiteral (8 ≤ off, n2w r, n2w (Num (ABS (off - 8))))))
End

(* the encoding, given the offsets of the literals *)
Definition asm_arm7_enc_def:
  asm_arm7_enc (ArmInst i) offs = arm7_enc (Inst i) ∧
  asm_arm7_enc (ArmLoadLit r w) offs =
    case offs of [off] => arm7_ldr_lit r off | _ => arm7_encode_fail
End

(* The literal of a load is word-aligned and in reach. *)
Definition asm_arm7_ok_def:
  asm_arm7_ok (ArmInst i) offs = asm_ok (Inst i) arm7_config ∧
  asm_arm7_ok (ArmLoadLit r w) offs =
    (reg_ok r arm7_config ∧
     ∃off. offs = [off] ∧ off % 4 = 0 ∧ ABS (off - 8) ≤ 4095)
End

(* the immediate of a literal load in reach: the pc reads as the address
   of the instruction plus 8 *)
Theorem arm7_ldr_lit_imm:
  off % 4 = 0 ∧ ABS (off − 8) ≤ 4095 ⇒
  aligned 2 (n2w (Num (ABS (off − 8))) : word32) ∧
  (n2w (Num (ABS (off − 8))) : word32) ≤₊ 4095w ∧
  (8 ≤ off ⇒ n2w (Num (ABS (off − 8))) + 8w = (i2w off : word32)) ∧
  (¬(8 ≤ off) ⇒ 8w − n2w (Num (ABS (off − 8))) = (i2w off : word32))
Proof
  strip_tac
  \\ qabbrev_tac `n = Num (ABS (off − 8))`
  \\ `&n = ABS (off − 8)` by simp[Abbr`n`, integerTheory.INT_OF_NUM]
  \\ qpat_x_assum `Abbrev _` kall_tac
  \\ `n MOD 4 = 0 ∧ n ≤ 4095 ∧ (8 ≤ off ⇒ off = &n + 8) ∧
      (¬(8 ≤ off) ⇒ off = 8 − &n)` by intLib.COOPER_TAC
  \\ rpt conj_tac
  >- (irule alignmentTheory.MOD_0_aligned \\ simp[])
  >- simp[wordsTheory.word_ls_n2w]
  >- (
    strip_tac \\ first_x_assum drule \\ disch_then SUBST1_TAC
    \\ simp[integerTheory.INT_ADD, integer_wordTheory.i2w_pos,
            wordsTheory.word_add_n2w])
  \\ strip_tac \\ first_x_assum drule \\ disch_then SUBST1_TAC
  \\ `n < 4294967296` by simp[]
  \\ qspecl_then [`8w:word32`,`n2w n`] mp_tac integer_wordTheory.word_sub_i2w_w2n
  \\ simp[]
QED

(* a word has no immediate encoding if no rotation brings all its bits
   into the low byte *)
Theorem EncodeARMImmediate_aux_NONE[local]:
  ∀m n x.
    w2n (n:word4) = m ∧
    (∀k. k ≤ m ⇒ (31 >< 8) (x ⇆ (2 * k)) ≠ (0w:24 word)) ⇒
    EncodeARMImmediate_aux (n,x) = NONE
Proof
  Induct \\ rpt strip_tac
  \\ `(31 >< 8) x ≠ 0w` by (first_x_assum (qspec_then `0` mp_tac) \\ simp[])
  \\ once_rewrite_tac[armTheory.EncodeARMImmediate_aux_def] \\ simp[]
  >- fs[wordsTheory.w2n_eq_0]
  \\ `n ≠ 0w` by (strip_tac \\ gvs[])
  \\ simp[] \\ first_x_assum irule \\ conj_tac
  >- (
    rw[wordsTheory.ROL_ADD]
    \\ first_x_assum (qspec_then `SUC k` mp_tac)
    \\ simp[arithmeticTheory.ADD1, arithmeticTheory.LEFT_ADD_DISTRIB])
  \\ Cases_on `n` \\ fs[arithmeticTheory.ADD1]
  \\ simp[wordsTheory.word_add_n2w, GSYM wordsTheory.WORD_NEG_1,
          wordsTheory.word_2comp_n2w]
QED

(* no rotation brings all bits of the word of a literal load, or of its
   complement, into the low byte: set bits at 31 and 16, and (with
   Rt ≠ 15) at 28 and below 16 *)
Theorem ldr_lit_word_rotations[local]:
  (rt:word4) ≠ 15w ⇒
  ∀k. k < 16 ⇒
      (31 >< 8) ((((14w:word4) @@ (5w:word4) @@ (b:word1) @@ (31w:word7) @@
                   rt @@ (imm:word12)) : word32) ⇆ (2 * k)) ≠ (0w:24 word) ∧
      (31 >< 8) (¬(((14w:word4) @@ (5w:word4) @@ b @@ (31w:word7) @@
                    rt @@ imm) : word32) ⇆ (2 * k)) ≠ (0w:24 word)
Proof
  strip_tac
  \\ CONV_TAC (TOP_DEPTH_CONV (numLib.BOUNDED_FORALL_CONV ALL_CONV))
  \\ simp[] \\ blastLib.FULL_BBLAST_TAC
QED

(* The word of a literal load is a constant that arm7_enc loads from an
   inline literal, so it is the last word of the encoding of that
   constant. *)
Theorem arm7_ldr_lit_word:
  asm_arm7_ok (ArmLoadLit r w) [off] ⇒
  ∃L. arm7_ldr_lit r off = arm7_lit L ∧ ¬arm7_imm_const L
Proof
  rw[asm_arm7_ok_def]
  \\ drule_all arm7_ldr_lit_imm \\ strip_tac
  \\ simp[arm7_ldr_lit_def, arm7_encode1_def, armTheory.encode_def,
          armTheory.e_load_def, arm7_lit_def]
  \\ qmatch_goalsub_abbrev_tac `(7 >< 0) L`
  \\ qexists_tac `L` \\ simp[arm7_imm_const_def, armTheory.EncodeARMImmediate_def]
  \\ `(n2w r : word4) ≠ 15w`
       by fs[asmTheory.reg_ok_def, arm7_config_def, wordsTheory.n2w_11]
  \\ drule ldr_lit_word_rotations \\ strip_tac \\ qunabbrev_tac `L`
  \\ conj_tac \\ irule EncodeARMImmediate_aux_NONE \\ simp[]
QED
