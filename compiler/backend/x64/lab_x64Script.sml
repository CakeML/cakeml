(*
  The x64 instance of labLang: the instructions are those of asm_x64,
  the conditions are x64 condition codes that read the status flags.
  The pass x64_unpack turns a program of the target-neutral instance
  into one of the x64 instance: each conditional branch becomes a cmp
  or test at the end of its block, followed by a branch on a condition
  code. The x64 assembler encodes the instructions and conditions.
*)
Theory lab_x64
Ancestors
  labSem lab_mapProps asm_x64 lab_to_target
Libs
  preamble

(* -- semantics -- *)

(* the flags after comparing (test = F) or testing (test = T) two values;
   a test of a label-0 code address with 1 is decided, since such
   addresses are even *)
Definition x64_flags_def:
  x64_flags test (Word a) (Word b) =
    SOME (if test then and_flags a b else sub_flags a b) ∧
  x64_flags test (Loc n m) (Word b) =
    (if test ∧ m = 0 ∧ b = 1w then SOME (FEMPTY |+ (1n, T)) else NONE) ∧
  x64_flags test _ _ = NONE
End

Definition x64_isem_def:
  x64_isem (XCmp r ri) (ds:64 dstate) =
    (case (get_reg r ds, ri_val ri ds) of
     | (SOME x, SOME y) => OPTION_MAP (λfl. ds with flags := fl) (x64_flags F x y)
     | _ => NONE) ∧
  x64_isem (XTest r ri) ds =
    (case (get_reg r ds, ri_val ri ds) of
     | (SOME x, SOME y) => OPTION_MAP (λfl. ds with flags := fl) (x64_flags T x y)
     | _ => NONE) ∧
  x64_isem XNop ds = SOME ds ∧
  x64_isem i ds =
    OPTION_MAP (λd. d with flags := FEMPTY) (asm_isem (x64_to_asm i) ds)
End

Definition x64_cond_def:
  x64_cond cc (ds:64 dstate) = cc_holds cc ds.flags
End

Definition x64_instance_def:
  x64_instance = <| inst := x64_isem; cond := x64_cond |>
End

(* -- from the target-neutral instance to the x64 instance -- *)

Definition x64_cmp_inst_def:
  x64_cmp_inst c r ri =
    if c = Test ∨ c = NotTest then XTest r ri else XCmp r ri
End

(* the instructions that a terminator needs at the end of the body *)
Definition x64_term_pre_def:
  x64_term_pre (CondGoto (c,r,ri) l) = [Asm (x64_cmp_inst c r ri)] ∧
  x64_term_pre _ = []
End

Definition x64_block_def:
  x64_block (Block lo body t ct) =
    Block lo (MAP (instr_map asm_to_x64) body ++ x64_term_pre t)
      (term_map (λ(c,r:num,ri:reg_imm). cmp_cc c) t) ct
End

Definition x64_unpack_def:
  x64_unpack code = map_blocks x64_block code
End

(* -- the assembler -- *)

Definition x64_assembler_def:
  x64_assembler =
    <| ienc  := (λi offs. asm_x64_enc i)
     ; iok   := (λi offs. asm_x64_ok i)
     ; ilits := (λi. [])
     ; cenc  := x64_jcc_enc
     ; cok   := (λcc off. x64_jcc_ok off)
     |>
End
