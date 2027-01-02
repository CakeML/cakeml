An opt-in CakeML encoder target for Armv9.4-A ASL using the existing
`arm8_config` and `arm8_enc`.

Set `ARM64HOLDIR` to an absolute path to the
[arm64-hol](https://github.com/SequentAI/arm64-hol) checkout with Holmake
support for the ISA and ASL proofs. Use the same HOL revision for both
checkouts. The dependency sketch in the root `holbuild.toml` records the
HOL revision needed for the pinned model.

The encoder theorem takes an explicit arm64-hol execution trace for the
bytes emitted by a non-FP CakeML assembly instruction. The trace must
establish CakeML's register, memory and PC effects and its intermediate
code and memory frame conditions. Discharging these obligations for the
encoder's instruction sequences is a separate proof.

CakeML permits a store to overlap the four bytes of the instruction
currently executing. The trace uses raw fetch bytes and
`execute_with`, so a store can write those bytes without satisfying the
executable-page check in arm64-hol's combined `step` function.

[arm9_asl_targetProofScript.sml](arm9_asl_targetProofScript.sml):
Lift arm64-hol execution traces to the CakeML Armv9.4-A ASL target.

[arm9_asl_targetScript.sml](arm9_asl_targetScript.sml):
Define the CakeML ARM target on the Armv9.4-A ASL model.
