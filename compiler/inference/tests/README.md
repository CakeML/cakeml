This directory contains tests that evaluate the type inferencer inside
the logic of HOL.

[basisTypeCheckScript.sml](basisTypeCheckScript.sml):
This file checks that the CakeML standard basis library passes the
type inferencer. This file also acts as a test of cv_compute
evaluation of the type inferencer. It writes the inferred signature to
new_types.txt, which the Holmakefile diffs against basis/types.txt.

[inferErrorTestsScript.sml](inferErrorTestsScript.sml):
Tests of the error messages of the type inferencer: each ill-typed program
must give exactly the expected location and message.

[wordShiftTypeCheckScript.sml](wordShiftTypeCheckScript.sml):
Type inference and cv_eval regression tests for binary word shifts.
