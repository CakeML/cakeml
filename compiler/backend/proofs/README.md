This directory contains the correctness proofs for all of the
different phases of the compiler backend.

[backendProofScript.sml](backendProofScript.sml):
Composes the correctness theorems for all of the compiler phases.

[backend_itreeProofScript.sml](backend_itreeProofScript.sml):
Compiler correctness for the itree CakeML semantics

[bvi_inlineProofScript.sml](bvi_inlineProofScript.sml):
Correctness of the CPR worker-wrapper BVI inliner. The cache [cs] is
persistent across incremental compilation: a cache hit causes the
matching call to be inlined, and cache entries are trusted only when
their bodies and arities agree with the compiled code table.

[bvi_letProofScript.sml](bvi_letProofScript.sml):
Correctness proof for bvi_let

[bvi_tailrecProofScript.sml](bvi_tailrecProofScript.sml):
Correctness proof for bvi_tailrec

[bvi_tmcProofScript.sml](bvi_tmcProofScript.sml):
Correctness proof for bvi_tailrec

[bvi_to_dataProofScript.sml](bvi_to_dataProofScript.sml):
Correctness proof for bvi_to_data

[bvl_constProofScript.sml](bvl_constProofScript.sml):
Correctness proof for bvl_const

[bvl_handleProofScript.sml](bvl_handleProofScript.sml):
Correctness proof for bvl_handle

[bvl_inlineProofScript.sml](bvl_inlineProofScript.sml):
Correctness proof for bvl_inline

[bvl_jumpProofScript.sml](bvl_jumpProofScript.sml):
Correctness proof for bvl_jump

[bvl_to_bviProofScript.sml](bvl_to_bviProofScript.sml):
Correctness proof for bvl_to_bvi

[clos_annotateProofScript.sml](clos_annotateProofScript.sml):
Correctness proof for clos_annotate

[clos_callProofScript.sml](clos_callProofScript.sml):
Correctness proof for clos_call

[clos_constantProofScript.sml](clos_constantProofScript.sml):
Some functions that flatten a closLang/BVL/BVI/dataLang const tree
into a sequence of operations that share common data.

[clos_fvsProofScript.sml](clos_fvsProofScript.sml):
Correctness proof for clos_fvs

[clos_interpProofScript.sml](clos_interpProofScript.sml):
Correctness proof for closLang interpreter used by the REPL, i.e. Install,
to avoid spending time compiling simple run-once code in declarations.

[clos_knownProofScript.sml](clos_knownProofScript.sml):
Correctness proof for clos_known

[clos_knownPropsScript.sml](clos_knownPropsScript.sml):
Lemmas used in proof of clos_known

[clos_letopProofScript.sml](clos_letopProofScript.sml):
Correctness proof for clos_letop

[clos_mtiProofScript.sml](clos_mtiProofScript.sml):
Correctness proof for the clos_mti compiler pass. The theorem is
proved using a backwards simulation, i.e. against the direction of
compilation.

[clos_numberProofScript.sml](clos_numberProofScript.sml):
Correctness proof for clos_number

[clos_opProofScript.sml](clos_opProofScript.sml):
Correctness proof for clos_op

[clos_ticksProofScript.sml](clos_ticksProofScript.sml):
Correctness proof for clos_ticks

[clos_to_bvlProofScript.sml](clos_to_bvlProofScript.sml):
Correctness proof for clos_to_bvl

[data_liveProofScript.sml](data_liveProofScript.sml):
Correctness proof for data_live

[data_simpProofScript.sml](data_simpProofScript.sml):
Correctness proof for data_simp

[data_spaceProofScript.sml](data_spaceProofScript.sml):
Correctness proof for data_space

[data_to_wordProofScript.sml](data_to_wordProofScript.sml):
Correctness proof for data_to_word

[data_to_word_assign_blockProofScript.sml](data_to_word_assign_blockProofScript.sml):
Part of the correctness proof for data_to_word: assign for BlockOp

[data_to_word_assign_commonProofScript.sml](data_to_word_assign_commonProofScript.sml):
Part of the correctness proof for data_to_word: lemmas shared by
the assign proofs

[data_to_word_assign_eqProofScript.sml](data_to_word_assign_eqProofScript.sml):
Part of the correctness proof for data_to_word: assign for the equality
tests that are specific to one type, i.e. strings, integers and 64-bit words

[data_to_word_assign_globProofScript.sml](data_to_word_assign_globProofScript.sml):
Part of the correctness proof for data_to_word: assign for GlobOp

[data_to_word_assign_intProofScript.sml](data_to_word_assign_intProofScript.sml):
Part of the correctness proof for data_to_word: assign for IntOp

[data_to_word_assign_memProofScript.sml](data_to_word_assign_memProofScript.sml):
Part of the correctness proof for data_to_word: assign for MemOp

[data_to_word_assign_miscProofScript.sml](data_to_word_assign_miscProofScript.sml):
Part of the correctness proof for data_to_word: assign for Label,
FFI and Install

[data_to_word_assign_thunkProofScript.sml](data_to_word_assign_thunkProofScript.sml):
Part of the correctness proof for data_to_word: assign for ThunkOp

[data_to_word_assign_wordProofScript.sml](data_to_word_assign_wordProofScript.sml):
Part of the correctness proof for data_to_word: assign for WordOp

[data_to_word_bignumProofScript.sml](data_to_word_bignumProofScript.sml):
Part of the correctness proof for data_to_word

[data_to_word_gcProofScript.sml](data_to_word_gcProofScript.sml):
Part of the correctness proof for data_to_word

[data_to_word_heap_growProofScript.sml](data_to_word_heap_growProofScript.sml):
Part of the correctness proof for data_to_word: heap growth in malloc
mode (grow_heap) preserves the memory relation.

[data_to_word_initPropsScript.sml](data_to_word_initPropsScript.sml):
Conditions on the initial store that data_to_wordProof assumes and
stack_to_labProof establishes. They are kept apart from both proofs
so that neither proof needs to wait for the other.

[data_to_word_memoryProofScript.sml](data_to_word_memoryProofScript.sml):
Part of the correctness proof for data_to_word

[data_to_word_syntaxProofScript.sml](data_to_word_syntaxProofScript.sml):
Syntactic properties of the code produced by data_to_word

[experimentalLib.sml](experimentalLib.sml):
Some proof tools, mostly quite experimental, used in some of
the proofs in this directory

[flat_patternProofScript.sml](flat_patternProofScript.sml):
Correctness proof for flat_pattern

[flat_ticksProofScript.sml](flat_ticksProofScript.sml):
Correctness proof for flat_ticks, the removal of Tick in flatLang.
The simulation goes from the tick-free program to the original one,
which needs more clock to perform its ticks.

[flat_to_closProofScript.sml](flat_to_closProofScript.sml):
Correctness proof for flat_to_clos

[lab_to_targetProofScript.sml](lab_to_targetProofScript.sml):
Correctness proof for lab_to_target: the initial state and the
observable semantics

[lab_to_target_layoutProofScript.sml](lab_to_target_layoutProofScript.sml):
Layout facts about the assembler (lab_to_target): the bytes of every
item of the annotated program encode its code, padded with nops, and
the final check fixes the code of every item at its position and the
positions of all labels.

[mlstring_namespacePropsScript.sml](mlstring_namespacePropsScript.sml):
Proofs about mlstring_namespace.

[source_adjust_decsProofScript.sml](source_adjust_decsProofScript.sml):
In evalSem's EvalDecs mode, the declarations given to Eval are decoded
by the EvalDecs state and checked against its compiler. This theory
shows that a source-to-source compiler can be moved from the compiler
of the EvalDecs state into its decoding of declarations: the program
behaves the same if the decoded declarations are compiled before they
are evaluated, as long as the compiler checks the same thing. The
compiled declarations may need extra clock to run. This does not
apply in the EvalOracle, EvalRun and EvalPending modes.

[source_dceProofScript.sml](source_dceProofScript.sml):
Correctness for the source_dce pass.

[source_eval_initProofScript.sml](source_eval_initProofScript.sml):
Correctness for the source_eval_init pass, which runs within evalSem
before source_to_source. The input program runs in the EvalPending
mode, and the compiled program runs in the EvalDecs mode.

[source_eval_oracleProofScript.sml](source_eval_oracleProofScript.sml):
Proofs that, in evalSem, the eval mode of the semantics can be
switched to one that includes an oracle.

[source_eval_semProofScript.sml](source_eval_semProofScript.sml):
Moves programs from the source semantics to evalSem. A source eval
state corresponds to an evalSem state in EvalPending mode: a
one-argument call to Eval initialises Eval in both semantics, and a
two-argument call, which the source semantics resolves with its eval
oracle, is resolved in evalSem by running the compiler (or fails when
Eval has not been initialised). Choosing the eval oracle that answers
as the compiler makes the two semantics agree. Without an eval state,
a program means the same in both semantics.

[source_letProofScript.sml](source_letProofScript.sml):
Correctness for the source_let pass.

[source_lift_constsProofScript.sml](source_lift_constsProofScript.sml):
Correctness for the source_lift_consts pass.

[source_to_flatProofScript.sml](source_to_flatProofScript.sml):
Correctness proof for source_to_flat

[source_to_sourceProofScript.sml](source_to_sourceProofScript.sml):
Proof of correctness for source_to_source. The proofs are about
evalSem in EvalDecs mode.

[stack_allocProofScript.sml](stack_allocProofScript.sml):
Correctness proof for stack_alloc

[stack_namesProofScript.sml](stack_namesProofScript.sml):
Correctness proof for stack_names

[stack_rawcallProofScript.sml](stack_rawcallProofScript.sml):
Correctness proof for stack_rawcall

[stack_removeProofScript.sml](stack_removeProofScript.sml):
Correctness proof for stack_remove

[stack_to_labProofScript.sml](stack_to_labProofScript.sml):
Correctness proof for stack_to_lab

[wordConvsProofScript.sml](wordConvsProofScript.sml):
Syntactic properties proofs for wordConvs.

[word_allocProofScript.sml](word_allocProofScript.sml):
Correctness proof for word_alloc

[word_bignumProofScript.sml](word_bignumProofScript.sml):
Correctness proof for word_bignum

[word_copyProofScript.sml](word_copyProofScript.sml):
Correctness proof for word_copy

[word_cseProofScript.sml](word_cseProofScript.sml):
Correctness proof for word_cse

[word_depthProofScript.sml](word_depthProofScript.sml):
Proves correctness of the max_depth applied to the call graph of a
wordLang program as produced by the word_depth$call_graph function.

[word_elimProofScript.sml](word_elimProofScript.sml):
Correctness proof for word_elim

[word_gcFunctionsScript.sml](word_gcFunctionsScript.sml):
Shallow embedding of garbage collector implementation

[word_instProofScript.sml](word_instProofScript.sml):
Correctness proof for word_inst

[word_removeProofScript.sml](word_removeProofScript.sml):
Correctness proof for word_remove

[word_simpProofScript.sml](word_simpProofScript.sml):
Correctness proof for word_simp

[word_to_stackProofScript.sml](word_to_stackProofScript.sml):
Correctness proof for word_to_stack

[word_to_stack_initPropsScript.sml](word_to_stack_initPropsScript.sml):
Condition on the initial stackLang state that word_to_stackProof assumes
and stack_to_labProof establishes. It is kept apart from both proofs
so that neither proof needs to wait for the other.

[word_to_wordProofScript.sml](word_to_wordProofScript.sml):
Correctness proof for word_to_word

[word_unreachProofScript.sml](word_unreachProofScript.sml):
Correctness proof for word_unreach
