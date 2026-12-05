This directory contains the definition of the instruction encoder and
compiler configuration for ARMv7.

[arm7_eval_encodeScript.sml](arm7_eval_encodeScript.sml):
Pre-evaluate encoder (to help speed up EVAL)

[arm7_targetLib.sml](arm7_targetLib.sml):
A compset for evaluating the ARMv7 instruction encoder and config.

[arm7_targetScript.sml](arm7_targetScript.sml):
Define the target compiler configuration for ARMv7.

[asm_arm7Script.sml](asm_arm7Script.sml):
An ARMv7 instruction set for the arm7 instance of labLang: the asm
instructions, encoded as arm7_enc encodes them, and a load of a
constant from a literal pool, ldr r, [pc, #imm].

[proofs](proofs):
This directory contains a theorem stating that the compiler
configuration for the ARMv7 target is OK.
