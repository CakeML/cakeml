This directory contains the x64-specific part of the compiler backend.

[export_x64Script.sml](export_x64Script.sml):
Define the format of the compiler-generated .S file for x64

[lab_x64Script.sml](lab_x64Script.sml):
The x64 instance of labLang: the instructions are those of asm_x64,
the conditions are x64 condition codes that read the status flags.
The pass x64_unpack turns a program of the target-neutral instance
into one of the x64 instance: each conditional branch becomes a cmp
or test at the end of its block, followed by a branch on a condition
code. The x64 assembler encodes the instructions and conditions.

[proofs](proofs):
This directory contains the x64-specific proofs.

[x64_configScript.sml](x64_configScript.sml):
Define the compiler configuration for x64
