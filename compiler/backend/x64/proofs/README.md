This directory contains the x64-specific proofs.

[lab_x64ProofScript.sml](lab_x64ProofScript.sml):
Correctness of the x64 instance of labLang: x64_unpack preserves the
semantics of a program of the target-neutral instance, and the x64
assembler implements the x64 instance.

[x64_configProofScript.sml](x64_configProofScript.sml):
For x64, prove that the compiler configuration is well formed, and
instantiate the compiler correctness theorem.
