This directory contains the ARMv7-specific part of the compiler backend.

[arm7_configScript.sml](arm7_configScript.sml):
Define the compiler configuration for ARMv7

[export_arm7Script.sml](export_arm7Script.sml):
Define the format of the compiler-generated .S file for ARMv7

[lab_arm7Script.sml](lab_arm7Script.sml):
The arm7 instance of labLang: the instructions are those of asm_arm7,
the conditions are those of the target-neutral instance. The pass
arm7_unpack turns a program of the target-neutral instance into one
of the arm7 instance: each constant that has no immediate encoding
becomes a load from a literal. The arm7 assembler encodes the
instructions and places the literals in literal pools.

[proofs](proofs):
This directory contains the ARMv7-specific proofs.
