(*
  An x64 instruction set for the x64 instance of labLang: x64
  instructions with numbered registers, the status flags that compare
  and test instructions set, the condition codes that read them, and
  their encodings.

  Registers are numbered as in the x64 model (num2Zreg): 0 is RAX,
  1 is RCX, 2 is RDX, 3 is RBX, and so on. Flags are numbered:
  0 is CF, 1 is ZF, 2 is SF and 3 is OF.

  Most instructions correspond to one asm instruction (x64_to_asm) and
  are encoded as x64_enc encodes that instruction. Some of these are
  short fixed sequences of x64 instructions (XIMul, XIDiv, XAddCarry,
  XAddOverflow, XSubOverflow); XAsm covers every other asm instruction.
  XCmp and XTest set the flags; a conditional branch tests them.
*)
Theory asm_x64
Ancestors
  x64_target finite_map
Libs
  wordsLib

val () = wordsLib.guess_lengths()

(* -- instructions -- *)

Datatype:
  asm_x64 =
    XNop                         (* nop *)
  | XConst num int               (* mov r, imm (xor r, r for 0) *)
  | XMov num num                 (* mov r1, r2 *)
  | XAlu binop num reg_imm       (* add, sub, and, or, xor: r := r op operand *)
  | XNot num                     (* not r *)
  | XShift shift num reg_imm     (* shl, shr, sar, ror by an immediate or cl *)
  | XMul num                     (* mul r: rdx:rax := rax * r *)
  | XDiv num                     (* div r: rdx:rax divided by r *)
  | XIMul num num num            (* imul rd, rb; seto ro; movzx ro, ro8 *)
  | XIDiv num                    (* mov rdx, rax; sar rdx, 63; idiv r *)
  | XAddCarry num num num        (* cmp c, 1; cmc; adc r1, r2; mov c, 0; setb c *)
  | XAddOverflow num num num     (* add r1, r2; mov o, 0; seto o *)
  | XSubOverflow num num num     (* sub r1, r2; mov o, 0; seto o *)
  | XMem memop num num int       (* load or store r1 at address r2 + off *)
  | XCmp num reg_imm             (* cmp r, operand: sets CF ZF SF OF *)
  | XTest num reg_imm            (* test r, operand: sets CF ZF SF OF *)
  | XAsm inst                    (* any other asm instruction *)
End

(* the asm instruction of an instruction that does not set flags *)
Definition x64_to_asm_def:
  x64_to_asm XNop = Skip ∧
  x64_to_asm (XConst r i) = Const r i ∧
  x64_to_asm (XMov r1 r2) = Arith (Binop Or r1 r2 (Reg r2)) ∧
  x64_to_asm (XAlu b r ri) = Arith (Binop b r r ri) ∧
  x64_to_asm (XNot r) = Arith (Binop Xor r r (Imm (-1))) ∧
  x64_to_asm (XShift sh r ri) = Arith (Shift sh r r ri) ∧
  x64_to_asm (XMul r) = Arith (LongMul 2 0 0 r) ∧
  x64_to_asm (XDiv r) = Arith (LongDiv 0 2 2 0 r) ∧
  x64_to_asm (XIMul rd rb ro) = Arith (IMul rd rd rb ro) ∧
  x64_to_asm (XIDiv r) = Arith (IDiv 0 2 0 r) ∧
  x64_to_asm (XAddCarry r1 r2 c) = Arith (AddCarry r1 r1 r2 c) ∧
  x64_to_asm (XAddOverflow r1 r2 o') = Arith (AddOverflow r1 r1 r2 o') ∧
  x64_to_asm (XSubOverflow r1 r2 o') = Arith (SubOverflow r1 r1 r2 o') ∧
  x64_to_asm (XMem m r1 r2 off) = Mem m r1 (Addr r2 off) ∧
  x64_to_asm (XCmp r ri) = Skip ∧
  x64_to_asm (XTest r ri) = Skip ∧
  x64_to_asm (XAsm i) = i
End

Definition sets_flags_def:
  sets_flags (XCmp r ri) = T ∧
  sets_flags (XTest r ri) = T ∧
  sets_flags _ = F
End

(* an asm instruction as an x64 instruction *)
Definition asm_to_x64_def:
  asm_to_x64 Skip = XNop ∧
  asm_to_x64 (Const r i) = XConst r i ∧
  asm_to_x64 (Arith (Binop b r1 r2 ri)) =
    (if b = Or ∧ ri = Reg r2 then XMov r1 r2
     else if r1 = r2 ∧ b = Xor ∧ ri = Imm (-1) then XNot r1
     else if r1 = r2 then XAlu b r1 ri
     else XAsm (Arith (Binop b r1 r2 ri))) ∧
  asm_to_x64 (Arith (Shift sh r1 r2 ri)) =
    (if r1 = r2 then XShift sh r1 ri else XAsm (Arith (Shift sh r1 r2 ri))) ∧
  asm_to_x64 (Arith (LongMul r1 r2 r3 r4)) =
    (if r1 = 2 ∧ r2 = 0 ∧ r3 = 0 then XMul r4
     else XAsm (Arith (LongMul r1 r2 r3 r4))) ∧
  asm_to_x64 (Arith (LongDiv r1 r2 r3 r4 r5)) =
    (if r1 = 0 ∧ r2 = 2 ∧ r3 = 2 ∧ r4 = 0 then XDiv r5
     else XAsm (Arith (LongDiv r1 r2 r3 r4 r5))) ∧
  asm_to_x64 (Arith (IMul rd ra rb ro)) =
    (if rd = ra then XIMul rd rb ro else XAsm (Arith (IMul rd ra rb ro))) ∧
  asm_to_x64 (Arith (IDiv rq rr ra rb)) =
    (if rq = 0 ∧ rr = 2 ∧ ra = 0 then XIDiv rb
     else XAsm (Arith (IDiv rq rr ra rb))) ∧
  asm_to_x64 (Arith (AddCarry r1 r2 r3 r4)) =
    (if r1 = r2 then XAddCarry r1 r3 r4 else XAsm (Arith (AddCarry r1 r2 r3 r4))) ∧
  asm_to_x64 (Arith (AddOverflow r1 r2 r3 r4)) =
    (if r1 = r2 then XAddOverflow r1 r3 r4
     else XAsm (Arith (AddOverflow r1 r2 r3 r4))) ∧
  asm_to_x64 (Arith (SubOverflow r1 r2 r3 r4)) =
    (if r1 = r2 then XSubOverflow r1 r3 r4
     else XAsm (Arith (SubOverflow r1 r2 r3 r4))) ∧
  asm_to_x64 (Mem m r1 (Addr r2 off)) = XMem m r1 r2 off ∧
  asm_to_x64 i = XAsm i
End

Theorem x64_to_asm_asm_to_x64[simp]:
  x64_to_asm (asm_to_x64 i) = i
Proof
  Cases_on `i`
  >~ [`Arith a`] >- (Cases_on `a` \\ rw[asm_to_x64_def, x64_to_asm_def])
  >~ [`Mem m r a`] >- (Cases_on `a` \\ rw[asm_to_x64_def, x64_to_asm_def])
  \\ rw[asm_to_x64_def, x64_to_asm_def]
QED

Theorem sets_flags_asm_to_x64[simp]:
  ¬sets_flags (asm_to_x64 i)
Proof
  Cases_on `i`
  >~ [`Arith a`] >- (Cases_on `a` \\ rw[asm_to_x64_def, sets_flags_def])
  >~ [`Mem m r a`] >- (Cases_on `a` \\ rw[asm_to_x64_def, sets_flags_def])
  \\ rw[asm_to_x64_def, sets_flags_def]
QED

(* -- flags and condition codes -- *)

Datatype:
  x64_cc = X_E | X_NE | X_B | X_NB | X_L | X_NL
End

(* the flags after cmp a, b *)
Definition sub_flags_def:
  sub_flags (a:word64) b =
    FEMPTY |+ (0n, a <+ b) |+ (1n, a = b) |+ (2n, word_msb (a - b)) |+
      (3n, word_msb a ≠ word_msb b ∧ word_msb (a - b) ≠ word_msb a)
End

(* the flags after test a, b *)
Definition and_flags_def:
  and_flags (a:word64) b =
    FEMPTY |+ (0n, F) |+ (1n, (a && b) = 0w) |+ (2n, word_msb (a && b)) |+
      (3n, F)
End

Definition cc_holds_def:
  cc_holds X_E (fl:num |-> bool) = FLOOKUP fl 1 ∧
  cc_holds X_NE fl = OPTION_MAP $~ (FLOOKUP fl 1) ∧
  cc_holds X_B fl = FLOOKUP fl 0 ∧
  cc_holds X_NB fl = OPTION_MAP $~ (FLOOKUP fl 0) ∧
  cc_holds X_L fl =
    (case (FLOOKUP fl 2, FLOOKUP fl 3) of
     | (SOME s, SOME v) => SOME (s ≠ v)
     | _ => NONE) ∧
  cc_holds X_NL fl =
    (case (FLOOKUP fl 2, FLOOKUP fl 3) of
     | (SOME s, SOME v) => SOME (s = v)
     | _ => NONE)
End

(* the condition code that decides an asm comparison *)
Definition cmp_cc_def:
  cmp_cc Equal = X_E ∧
  cmp_cc NotEqual = X_NE ∧
  cmp_cc Test = X_E ∧
  cmp_cc NotTest = X_NE ∧
  cmp_cc Lower = X_B ∧
  cmp_cc NotLower = X_NB ∧
  cmp_cc Less = X_L ∧
  cmp_cc NotLess = X_NL
End

Definition cc_Zcond_def:
  cc_Zcond X_E = Z_E ∧
  cc_Zcond X_NE = Z_NE ∧
  cc_Zcond X_B = Z_B ∧
  cc_Zcond X_NB = Z_NB ∧
  cc_Zcond X_L = Z_L ∧
  cc_Zcond X_NL = Z_NL
End

(* the flags of the machine relate to the flags of the instance *)
Definition x64_flag_rel_def:
  x64_flag_rel (fl:num |-> bool) (ms:x64_state) ⇔
    (∀b. FLOOKUP fl 0 = SOME b ⇒ ms.EFLAGS Z_CF = SOME b) ∧
    (∀b. FLOOKUP fl 1 = SOME b ⇒ ms.EFLAGS Z_ZF = SOME b) ∧
    (∀b. FLOOKUP fl 2 = SOME b ⇒ ms.EFLAGS Z_SF = SOME b) ∧
    (∀b. FLOOKUP fl 3 = SOME b ⇒ ms.EFLAGS Z_OF = SOME b)
End

Theorem x64_flag_rel_FEMPTY[simp]:
  x64_flag_rel FEMPTY ms
Proof
  simp[x64_flag_rel_def]
QED

Theorem cc_holds_sub_flags:
  c ≠ Test ∧ c ≠ NotTest ⇒
  cc_holds (cmp_cc c) (sub_flags a b) = SOME (word_cmp c a b)
Proof
  Cases_on `c`
  \\ simp[cc_holds_def, cmp_cc_def, sub_flags_def, FLOOKUP_UPDATE,
          asmTheory.word_cmp_def]
  \\ blastLib.BBLAST_TAC
QED

Theorem cc_holds_and_flags:
  c = Test ∨ c = NotTest ⇒
  cc_holds (cmp_cc c) (and_flags a b) = SOME (word_cmp c a b)
Proof
  rw[] \\ simp[cc_holds_def, cmp_cc_def, and_flags_def, FLOOKUP_UPDATE,
              asmTheory.word_cmp_def]
QED

(* -- encodings -- *)

Definition x64_enc_list_def:
  x64_enc_list l =
    case LIST_BIND l x64_encode of
    | [] => x64_dec_fail
    | bs => bs
End

Definition x64_cmp_ast_def:
  x64_cmp_ast test r (Reg r2) =
    [Zbinop (if test then Ztest else Zcmp, Z64,
             Zrm_r (Zr (total_num2Zreg r), total_num2Zreg r2))] ∧
  x64_cmp_ast test r (Imm i) =
    [Zbinop (if test then Ztest else Zcmp, Z64,
             Zrm_i (Zr (total_num2Zreg r), i2w i))]
End

Definition asm_x64_enc_def:
  asm_x64_enc (XCmp r ri) = x64_enc_list (x64_cmp_ast F r ri) ∧
  asm_x64_enc (XTest r ri) = x64_enc_list (x64_cmp_ast T r ri) ∧
  asm_x64_enc x = x64_enc (Inst (x64_to_asm x))
End

Definition asm_x64_ok_def:
  asm_x64_ok (XCmp r ri) = cmp_ok Equal r ri x64_config ∧
  asm_x64_ok (XTest r ri) = cmp_ok Test r ri x64_config ∧
  asm_x64_ok x = asm_ok (Inst (x64_to_asm x)) x64_config
End

Theorem asm_x64_enc_not_flags:
  ¬sets_flags x ⇒ asm_x64_enc x = x64_enc (Inst (x64_to_asm x))
Proof
  Cases_on `x` \\ simp[sets_flags_def, asm_x64_enc_def]
QED

Theorem asm_x64_ok_not_flags:
  ¬sets_flags x ⇒ asm_x64_ok x = asm_ok (Inst (x64_to_asm x)) x64_config
Proof
  Cases_on `x` \\ simp[sets_flags_def, asm_x64_ok_def]
QED

(* a conditional branch to the offset off (from the start of the branch) *)
Definition x64_jcc_enc_def:
  x64_jcc_enc cc (off:int) = x64_encode (Zjcc (cc_Zcond cc, i2w off - 6w))
End

Definition x64_jcc_ok_def:
  x64_jcc_ok (off:int) ⇔ -2147483642 ≤ off ∧ off ≤ 2147483653
End
