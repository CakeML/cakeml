Translator to the cv type used by cv_compute.

[backend_ag32_cvScript.sml](backend_ag32_cvScript.sml):
Translate ag32-specialised functions to cv equations.

[backend_arm8_cvScript.sml](backend_arm8_cvScript.sml):
Translate arm8-specialised functions to cv equations.

[backend_cvScript.sml](backend_cvScript.sml):
Translate non-target-specific backend functions to cv equations.

[backend_riscv_cvScript.sml](backend_riscv_cvScript.sml):
Translate RISC-V-specialised functions to cv equations.

[backend_word_cvScript.sml](backend_word_cvScript.sml):
Translate the shared backend for every target.

[backend_x64_cvScript.sml](backend_x64_cvScript.sml):
Translate x64-specialised functions to cv equations.

[backend_x64_evalScript.sml](backend_x64_evalScript.sml):
Experiments with evaluating the compiler using cv_compute

[eval_cake_compileLib.sml](eval_cake_compileLib.sml):
Functions for in-logic evaluation of the CakeML compiler.
These use HOL's cv_compute facility.

[eval_cake_compile_ag32Lib.sml](eval_cake_compile_ag32Lib.sml):
Functions for in-logic evaluation of the CakeML compiler for ag32.

[eval_cake_compile_arm8Lib.sml](eval_cake_compile_arm8Lib.sml):
Functions for in-logic evaluation of the CakeML compiler for arm8.

[eval_cake_compile_riscvLib.sml](eval_cake_compile_riscvLib.sml):
Functions for in-logic evaluation of the CakeML compiler for RISC-V.

[eval_cake_compile_x64Lib.sml](eval_cake_compile_x64Lib.sml):
Functions for in-logic evaluation of the CakeML compiler for x64.

[fmap_cvScript.sml](fmap_cvScript.sml):
Set up cv translation of fmaps

[namespace_cvScript.sml](namespace_cvScript.sml):
Translation of namespaces and of their balanced-map form,
mlstring_namespace, to cv equations: every executable operation of the two
theories.  Not translated, as specifications rather than operations: nsSub,
nsAll, nsAll2, nsDom, nsDomMod, and ms_to_ns and ms_wf (the meaning and the
invariant of an mlstring_namespace).  nsMap takes a function argument and
is translated where it is applied.  Namespace functions defined in later
theories (ns_nub in infer, nsContents in addPrintVals) are translated with
those theories.

[to_data_cvScript.sml](to_data_cvScript.sml):
Translation of the to_data compiler function.
