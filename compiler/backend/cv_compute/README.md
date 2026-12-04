Files that prepare the compiler backend for computation using HOL4's
cv_compute mechanism.

[backend_ag32Script.sml](backend_ag32Script.sml):
Define ag32 specialised backend functions.

[backend_arm7Script.sml](backend_arm7Script.sml):
Define arm7 specialised backend functions.

[backend_arm8Script.sml](backend_arm8Script.sml):
Define arm8 specialised backend functions.

[backend_asmLib.sml](backend_asmLib.sml):
Simple automation for instantiating asm_conf in backend definitions.

[backend_asmScript.sml](backend_asmScript.sml):
cv-compute-specific versions of lab_to_target and later passes
where asm_conf is lifted out. Used for in-logic evaluation by cv_translator.

[backend_mipsScript.sml](backend_mipsScript.sml):
Define mips specialised backend functions.

[backend_riscvScript.sml](backend_riscvScript.sml):
Define riscv specialised backend functions.

[backend_x64Script.sml](backend_x64Script.sml):
Define x64 specialised backend functions.

[explore_demo](explore_demo):
A demo of the compiler explorer run by in-logic evaluation using
cv_compute: it prints selected intermediate forms of a small program.
