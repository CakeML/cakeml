(*
  The arm7 instance of labLang: the instructions are those of asm_arm7,
  the conditions are those of the target-neutral instance. The pass
  arm7_unpack turns a program of the target-neutral instance into one
  of the arm7 instance: each constant that has no immediate encoding
  becomes a load from a literal. The arm7 assembler encodes the
  instructions and places the literals in literal pools.
*)
Theory lab_arm7
Ancestors
  labSem lab_mapProps asm_arm7 lab_to_target
Libs
  preamble

(* -- semantics -- *)

Definition arm7_isem_def:
  arm7_isem (ArmInst i) (ds:32 dstate) = asm_isem i ds ∧
  arm7_isem (ArmLoadLit r w) ds = SOME (set_reg r (Word w) ds)
End

Definition arm7_instance_def:
  arm7_instance = <| inst := arm7_isem; cond := asm_cond |>
End

(* -- from the target-neutral instance to the arm7 instance -- *)

Definition arm7_block_def:
  arm7_block (Block lo body t c) = Block lo (MAP (instr_map asm_to_arm7) body) t c
End

Definition arm7_unpack_def:
  arm7_unpack code = map_blocks arm7_block code
End

(* -- the assembler: conditional branches as in the target-neutral
      instance -- *)

Definition arm7_assembler_def:
  arm7_assembler =
    <| ienc  := asm_arm7_enc
     ; iok   := asm_arm7_ok
     ; ilits := asm_arm7_lits
     ; cenc  := (asm_assembler arm7_config).cenc
     ; cok   := (asm_assembler arm7_config).cok
     |>
End
