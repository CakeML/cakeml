Translator to the cv type used by cv_compute.

[backend_ag32_cvScript.sml](backend_ag32_cvScript.sml):
Translate ag32-specialised functions to cv equations.

[backend_arm8_cvScript.sml](backend_arm8_cvScript.sml):
Translate arm8-specialised functions to cv equations.

[backend_cvScript.sml](backend_cvScript.sml):
Translate non-target-specific backend functions to cv equations.

[backend_riscv_cvScript.sml](backend_riscv_cvScript.sml):
Translate RISC-V-specialised functions to cv equations.

[backend_types_cvScript.sml](backend_types_cvScript.sml):
Translation of types and functions that are shared by the cv translations
of the different parts of the compiler. Everything that is used by more than
one of these parts needs to be translated here (or in some other common
ancestor), since the parts are built in parallel.

[backend_word_cvScript.sml](backend_word_cvScript.sml):
Translation of the passes from dataLang to wordLang, and from wordLang to
labLang, that are shared by every target. The passes that go from wordLang
to wordLang are in word_to_word_cv.

[backend_x64_cvScript.sml](backend_x64_cvScript.sml):
Translate x64-specialised functions to cv equations.

[backend_x64_evalScript.sml](backend_x64_evalScript.sml):
Experiments with evaluating the compiler using cv_compute

[bvl_to_data_cvScript.sml](bvl_to_data_cvScript.sml):
Translation of the compiler passes from BVL to dataLang.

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

[explore_demo](explore_demo):
A demo of the compiler explorer run by in-logic evaluation using
cv_compute: it prints selected intermediate forms of a small program.

[flat_to_bvl_cvScript.sml](flat_to_bvl_cvScript.sml):
Translation of the compiler passes from flatLang to BVL.

[fmap_cvScript.sml](fmap_cvScript.sml):
Set up cv translation of fmaps

[namespace_cvScript.sml](namespace_cvScript.sml):
Translation of namespaces and of their balanced-map form.

[presLang_cvScript.sml](presLang_cvScript.sml):
Translation of the functions that display intermediate programs.

[reg_alloc_oracle_cvScript.sml](reg_alloc_oracle_cvScript.sml):
Register allocation oracles given as cv (used by eval_cake_compileLib):
cv_oracle_spt_norm v and cv_oracle_norm v compute from (to v), i.e. they
normalise any cv into the encoding of a num num_map and of a
num num_map option list, respectively.

[tests](tests):
Code quality tests that run compiler passes using cv_compute.

[to_data_cvScript.sml](to_data_cvScript.sml):
Translation of the to_data compiler function. The passes it consists of are
translated in to_flat_cv, flat_to_bvl_cv and bvl_to_data_cv.

[to_flat_cvScript.sml](to_flat_cvScript.sml):
Translation of the compiler passes from source to flatLang.

[word_to_word_cvScript.sml](word_to_word_cvScript.sml):
Translation of the wordLang-to-wordLang passes that are shared by every target.
