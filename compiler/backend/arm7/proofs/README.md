This directory contains the ARMv7-specific proofs.

[arm7_configProofScript.sml](arm7_configProofScript.sml):
For ARMv7, prove that the compiler configuration is well formed, and
instantiate the compiler correctness theorem.

[lab_arm7ProofScript.sml](lab_arm7ProofScript.sml):
Correctness of the arm7 instance of labLang: arm7_unpack preserves the
semantics of a program of the target-neutral instance, and the arm7
assembler, which places the literals of the literal loads in literal
pools, implements the arm7 instance.
