A proof-producing translator from HOL functions to CakeML.

[evaluate_decScript.sml](evaluate_decScript.sml):
Defines evaluate_dec_list which is an alternative version of
evaluate_decs from evaluateTheory.  This alternative version is
adjusted to make translation faster.

[ml_env_tableLib.sml](ml_env_tableLib.sml):
Fast evaluation of lookups in environments. A function is represented by a
theorem, sorted_alist_repr str_less al f, where al is an association list
with the structure of a balanced tree.

[ml_env_tableScript.sml](ml_env_tableScript.sml):
Theorems used by ml_env_tableLib, which represents environments as sorted
association lists with the structure of balanced trees.

[ml_module_demoScript.sml](ml_module_demoScript.sml):
Demonstration of using the translator to produce a CakeML module.

[ml_optimiseScript.sml](ml_optimiseScript.sml):
A simple verified optimiser for CakeML expressions, which is applied once the
translator has produced some CakeML syntax.

[ml_pmatchScript.sml](ml_pmatchScript.sml):
Theory support for translation of deeply-embedded (PMATCH-based)
pattern-matches occurring in HOL functions.

[ml_pmatch_demoScript.sml](ml_pmatch_demoScript.sml):
Demonstration of using the translator on functions containing PMATCH-based
pattern matching.

[ml_progComputeLib.sml](ml_progComputeLib.sml):
compset for the definitions in ml_progTheory.

[ml_progLib.sml](ml_progLib.sml):
Functions for constructing a CakeML program (a list of declarations) together
with the semantic environment resulting from evaluation of the program.

[ml_progPropsScript.sml](ml_progPropsScript.sml):
Clock-erased successful execution interfaces for program composition.

[ml_progScript.sml](ml_progScript.sml):
Definitions and theorems supporting ml_progLib, which constructs a
CakeML program and its semantic environment.

[ml_sptreeLib.sml](ml_sptreeLib.sml):
Functions for translating the functions of sptreeTheory. Functions that do
arithmetic on keys are translated via their versions in ml_sptreeTheory.
Also teaches the translator to implement finite maps that have :num or :int
as the key type using the translations of the sptree functions.

[ml_sptreeScript.sml](ml_sptreeScript.sml):
Versions of sptree functions that use small number arithmetic on the keys,
and proofs that they are equal to the originals. Also contains the
implementation, using sptrees, of finite maps that have :num or :int as the
key type. Used by ml_sptreeLib.

[ml_sptree_demoScript.sml](ml_sptree_demoScript.sml):
Demonstration of using ml_sptreeLib to translate the sptree functions.

[ml_sptree_testScript.sml](ml_sptree_testScript.sml):
Tests for ml_sptreeLib: turning finite maps that have :num or :int as the key
type into sorted association lists.

[ml_translatorLib.sml](ml_translatorLib.sml):
The HOL to CakeML translator itself.
The main entry points are cml_trans and cml_trans_pre, and their variants
cml_auto_trans and cml_auto_trans_pre, which translate the definitions of
constants that have not been translated yet, cml_trans_ho_pre etc., which
also give function-typed parameters preconditions, and cml_abs_trans etc.
for abstract translations.

[ml_translatorScript.sml](ml_translatorScript.sml):
This script defines Eval and other core definitions used by the
translator. The theorems about Eval serve as an interface between
the source semantics and the translator's automation.

[ml_translatorStateLib.sml](ml_translatorStateLib.sml):
Data structures for the state of the translator: they support fast lookup
and can be stored in theories as deltas.

[ml_translatorSyntax.sml](ml_translatorSyntax.sml):
Library for manipulating the HOL terms and types defined in
ml_translatorTheory.

[ml_translator_demoScript.sml](ml_translator_demoScript.sml):
A small example of using the HOL to CakeML translator.

[ml_translator_testScript.sml](ml_translator_testScript.sml):
A collection of functions that have in the past turned out to be tricky to
translate.

[monadic](monadic):
Extensions to the proof-producing translator to support
stateful/imperative (monadic) HOL functions.

[okasaki-examples](okasaki-examples):
Examples of using the CakeML translator on functional programs based on the
algorithms in "Purely Functional Data Structures" by Chris Okasaki (1996).

[other-examples](other-examples):
A few other examples of HOL functions that can be translated into CakeML.

[parallel-examples](parallel-examples):
An example of how to use the CakeML translator in theories that can be built
in parallel. A first theory translates all types. Other theories then use the
translator's strict abstract mode, which does not update the CakeML program. A
final theory combines these translations into one concrete CakeML program.

[std_preludeScript.sml](std_preludeScript.sml):
Translations of various useful HOL functions and datatypes, to serve as a
starting point for further translations.

[typeRepCanonicalScript.sml](typeRepCanonicalScript.sml):
Typed-value interfaces for translator representation completeness.
These facts are independent of any particular registered datatype family.

[typeRepPreludeCanonicalScript.sml](typeRepPreludeCanonicalScript.sml):
Canonical forms for registered prelude containers. Static identities are
parameters; runtime constructors come from the representation definitions.
