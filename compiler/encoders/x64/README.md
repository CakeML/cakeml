This directory contains the definition of the instruction encoder and
compiler configuration for x64.

[asm_x64Script.sml](asm_x64Script.sml):
An x64 instruction set for the x64 instance of labLang: x64
instructions with numbered registers, the status flags that compare
and test instructions set, the condition codes that read them, and
their encodings.

[proofs](proofs):
This directory contains a theorem stating that the compiler
configuration for the x64 target is OK.

[x64_eval_encodeScript.sml](x64_eval_encodeScript.sml):
Pre-evaluate encoder (to help speed up EVAL)

[x64_targetLib.sml](x64_targetLib.sml):
A compset for evaluating the x64 instruction encoder and config.

[x64_targetScript.sml](x64_targetScript.sml):
Define the target compiler configuration for x64.
