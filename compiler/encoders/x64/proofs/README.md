This directory contains a theorem stating that the compiler
configuration for the x64 target is OK.

[x64_targetProofScript.sml](x64_targetProofScript.sml):
Prove `encoder_correct` for x64, and the correctness of the x64
instructions of asm_x64 that set, keep or test the status flags.
