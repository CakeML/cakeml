This directory contains the definition of the semantics for each
intermediate language that is used in the compiler backend. This
directory also contains generic properties about the semantics of each
intermediate language.

[backendPropsScript.sml](backendPropsScript.sml):
General definitions and theorems that are useful within the proofs
about the compiler backend.

[bviPropsScript.sml](bviPropsScript.sml):
Properties about BVI and its semantics

[bviSemScript.sml](bviSemScript.sml):
The formal semantics of BVI

[bvlPropsScript.sml](bvlPropsScript.sml):
Properties about BVL and its semantics

[bvlSemScript.sml](bvlSemScript.sml):
The formal semantics of BVL

[closPropsScript.sml](closPropsScript.sml):
Properties about closLang and its semantics

[closSemScript.sml](closSemScript.sml):
The formal semantics of closLang

[dataPropsScript.sml](dataPropsScript.sml):
Properties about dataLang and its semantics

[dataSemScript.sml](dataSemScript.sml):
The formal semantics of dataLang

[data_monadScript.sml](data_monadScript.sml):
Define a monad to make dataLang ASTs nicer to work with

[evalSemPropsScript.sml](evalSemPropsScript.sml):
Properties of evalSem. These are counterparts of properties of the
source semantics (evaluateProps, semanticsProps).

[evalSemScript.sml](evalSemScript.sml):
A copy of the source semantics where Eval is not nondeterministic but
follows one of the EvalPending, EvalRun, EvalDecs and EvalOracle modes

[flatPropsScript.sml](flatPropsScript.sml):
Properties about flatLang and its semantics

[flatSemScript.sml](flatSemScript.sml):
The formal semantics of flatLang

[labPropsScript.sml](labPropsScript.sml):
Properties of labLang and its semantics.

[labSemScript.sml](labSemScript.sml):
The formal semantics of labLang.

[lab_mapPropsScript.sml](lab_mapPropsScript.sml):
Transformations of labLang programs that rewrite every block, possibly
changing the instance: a generic simulation theorem.

[mallocSemScript.sml](mallocSemScript.sml):
Definitions shared by the semantics of Malloc and Free in stackLang,
labLang and the target machine semantics.

[raisedScript.sml](raisedScript.sml):
Payloads for Rraise in the semantics of languages with join points.

[stackPropsScript.sml](stackPropsScript.sml):
Properties about stackLang and its semantics

[stackSemScript.sml](stackSemScript.sml):
The formal semantics of stackLang

[targetPropsScript.sml](targetPropsScript.sml):
Properties about the target semantics

[targetSemScript.sml](targetSemScript.sml):
The formal semantics of the target machine language. This semantics
is parametrised by the target configuration, which includes the next
state function of the target architecture.

[target_itreeEquivScript.sml](target_itreeEquivScript.sml):
Theorem expressing `machine_sem` in terms of target itree semantics

[target_itreePropsScript.sml](target_itreePropsScript.sml):
Properties about the itree target semantics

[target_itreeSemScript.sml](target_itreeSemScript.sml):
An itree-based semantics for the target machine code

[wordConvsScript.sml](wordConvsScript.sml):
Syntactic properties used by wordLang across passes.

[wordPropsScript.sml](wordPropsScript.sml):
Properties about wordLang and its semantics

[wordSemScript.sml](wordSemScript.sml):
The formal semantics of wordLang
