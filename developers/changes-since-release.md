Changes since release v3757:

## Source language and front‑end

The abstract syntax now supports pattern guards and or-patterns. Each row of `Mat` and `Handle` is a triple `(p,g,e)`, where `g` is an optional guard. A guard is evaluated with the variables of `p` in scope and may have side effects; if it returns false, matching continues with the next row in the updated state. The new pattern `Por p1 p2` tries `p1` first, and the type system requires both sides to bind the same names at the same types. All of the semantics, the type soundness proof, the type inferencer and its proofs, and the s-expression format have been updated. There is no concrete syntax for guards or or-patterns yet, but they can be written as s-expressions: a row is now `(p g e)`, where `g` is `NONE` or `(SOME e)`, and an or-pattern is `(Por p1 p2)`.

Double literals such as `4.0` and `~0.25` can now be written directly in CakeML source code. The lexer turns them into `word64` values, which become `Float64` literals, using `string_to_fp64` (in `basis/pure/ml_doubleScript.sml`), which is proved to round correctly (to nearest, ties to even). Digits are required on both sides of the decimal point, and exponents are not supported.

Parse errors now point at the token where the parser got stuck and say what was expected there, e.g. `unexpected ';'; expected ')' or ','`. Previously most errors pointed at the start of the enclosing declaration and gave no reason. The lexer also explains its errors, e.g. `unterminated string literal`, and the locations it produces are now exact: columns used to drift within a line, and the end of a location is now its last character. The PEG machinery is unchanged: when parsing fails, `explain_failure` (in `compiler/parsing/cmlPEGErrorScript.sml`) runs the PEG again to find the failure that is furthest into the input.

Type errors now say what each of the two types belongs to and point at the offending subexpression, e.g. `the argument has type string, but the function expects int`. They also point out types that would have to be infinite and distinct types that share a name. Errors inside `case` and `handle` expressions used to lack a location.

The lexer implementation `lexer_impl` and the s-expression parser now walk the input `mlstring` by index, instead of first exploding it into a list of characters.

## Basis library

The functions for reading s-expressions have changed. `Sexp.parse` now has type `string -> int -> (string, sexp * int) sum`: it reads one s-expression from the given index and returns it with the index after it, or an error message. `Sexp.fromString` now returns `None` if anything other than whitespace follows the s-expression, and the compiler's `--sexp=true` input is rejected in the same case. `Sexp.inputSexp` now returns an option: `None` if only whitespace is left in the stream. It still raises `Fail` if the s-expression is malformed.

## Compiler backend and runtime

The pattern-match compiler in `flat_pattern` has been rewritten. It compiles the rows of a match, including guards and or-patterns, to a decision tree that never repeats a test. Simple matches still become plain `If`s, but a large right-hand side that is reached from several places in the tree is now shared as a join point instead of being copied. The unused directory `compiler/backend/pattern_matching` has been removed.

The languages from FlatLang to DataLang have new constructs for join points: `Join` and `Exit`. `Exit n` jumps to the right-hand side of the `n`:th enclosing `Join`, counting from zero. In the semantics, an exit propagates like an exception, but it cannot leave a function or the expression that a `Handle` protects. `data_to_word` compiles `Join` to WordLang's `Loop` and `Exit` to `Break`.

Falling through the body of a `Loop` in WordLang and StackLang now exits the loop, i.e. it means `Break 0`; repeating the body requires an explicit `Continue 0`. The entry cutset of WordLang's `Loop` is now optional, where `NONE` means that the loop is never repeated.

LabLang has been redone completely (#1612). A section is now a list of basic blocks and each block is a list of non-branching instructions ending in one terminator. The assembler in `lab_to_target` has been rewritten and returns only the entry label of each section. It supports literal pools (that arm7 uses). The new LabLang supports target-specific instantiations of LabLang. Special instances exist for x64 and arm7.

The assembler checks only the instructions that depend on label offsets when the compiler runs. That all other instructions are valid for the target (`asm_ok`) is instead proved from instruction selection and register allocation, as the invariant `asm_insts_ok`. This lets the unverified option `--perf_callgraph=true` use registers that are otherwise reserved. The x64 bootstrap now tests this option.

StackLang and LabLang have new `Malloc` and `Free` instructions (#1612). `Malloc` takes an address from an oracle and succeeds if the span is aligned, inside a fixed arena, and disjoint from the current memory domain. `Free` removes a span recorded by `Malloc`. Both are compiled like FFI calls that target `malloc` and `free` via helpers in `basis_ffi.c`.

The GC heap can now optionally be allocated with `malloc` and resized at runtime ("malloc mode"). It is selected with the new boolean data configuration field `malloc_heap` and the compiler flag `--malloc_heap=true`. The C runtime passes a minimum and a maximum size for a heap half (environment variables `CML_HEAP_MIN` and `CML_HEAP_MAX`, in MiB) in the last free stack slots; the boot code stores them in the new store names `HeapMin` and `HeapMax`, mallocs two heap halves of the minimum size, and uses the region given by `basis_ffi.c` only for the store and the stack. After a full GC the heap is resized when needed: if less than a quarter of the used space (or less than the allocation) is free, the half size doubles, capped at the maximum, or grows further, to the used space after the allocation plus a quarter, if doubling leaves too little room for the allocation; if the heap is at most 1/8 full, the half size is halved, but not below the minimum. Resizing frees the unused half, mallocs a new half, copies the live data into it, frees the old half and mallocs a second new half. Malloc mode requires the simple (non-generational) GC. The top-level correctness theorem covers both modes, but there is no space-safety guarantee in malloc mode: running out of memory is just a resource limit. The default stays the fixed heap (`malloc_heap = F`), and the Pancake compiler always uses it. The bootstrapped x64 and arm8 compilers themselves run in malloc mode. The C runtime rejects a `CML_HEAP_MAX` below `CML_HEAP_MIN`, and lowers the default minimum if the given maximum is smaller.

The between-instruction interference oracle `next_interfer` has been removed from the machine configuration in targetSem (#1612). It was a nice idea, but was never really used.

The space cost semantics of DataLang (`safe_for_space`) has been removed, together with the theorems built on it. The stack cost semantics of wordLang is unchanged.

The compiler backend now reports errors as messages: `backend$compile` returns either an error message or the compiled program. `data_to_word` reports what it cannot compile (e.g. a floating-point operation on a target without FP support, or tail modulo cons with the generational GC), and `lab_to_target` reports why assembly failed (e.g. a call to an FFI that is not in the configured list of FFI names). The `cake` executable prints the message; in the REPL, the incremental compiler returns the message, the REPL prints it as the input's compile error and continues. For this, the eval oracle's first component is now an `mlstring option` (`NONE` for success, `SOME msg` for a failure with message `msg`), and a failed `Eval` returns the message in its result. The in-logic compiler evaluation (`eval_cake`) prints it too.

`source_to_flat` inlines the basis wrappers of floating-point operations (e.g. `Double.fma`) at each use, so wrappers that are not used produce no code.

`GiveUp` is gone. StackLang's `Halt` and a new WordLang `Halt` take a `word8` exit code, and WordLang's `NotEnoughSpace` result is now `Halt 1w`. The generated code exits with 1 when the heap is exhausted, 2 when the stack is exhausted, 4 or 5 when Eval has no space left in its code or data buffer, and 6 on an allocation that can never fit because its length is a bignum (this is how `Runtime.fail` exits, and how the `cake` executable exits after reporting an error); 127 marks code for a compile-time error, which is never run because compilation then fails. `cml_exit` in `basis_ffi.c` prints a message for each code.

## Pancake

`Loop` in LoopLang has changed in the same way as in WordLang and StackLang: falling through the body exits the loop, and repeating it requires `Continue 0`. Pancake's source language is unaffected.

## Candle

The specification of Candle (holSyntax) has been tweaked to better represent the specification/implementation split:
some function names have been capitalized, and the now named ORDA, TERM_REMOVE and TERM_IMAGE have been simplified by dropping implementation details ("fast paths").  

The Candle kernel now uses pointer equality.

## Proof-producing translator

The entry points of the translator now follow the style of the cv translator, with `cml` as the prefix. `cml_trans def` translates a definition and fails if a precondition would be needed. `cml_trans_pre names def` defines a precondition, named `f_pre` for function `f` unless `names` (a space-separated list, or `""` for the defaults) gives other names, and returns its definition. It fails for a non-recursive function that needs no precondition; a recursive function always gets one, even if it is trivially true. The precondition is then proved by the user and registered with `update_precondition`. `cml_auto_trans` and `cml_auto_trans_pre` also translate the constants that the definition depends on but that have not yet been translated, using the definitions that are registered for them (`DefnBase`); with `cml_auto_trans_pre` these may get preconditions of their own, which then show up in the precondition it defines. For a recursive function with a precondition, the certificate theorem is proved by induction on the inductive definition of the precondition, so the induction theorem of the function is no longer needed: `translate_no_ind` and the hidden induction goals (`f_ind` constants) are gone, and a recursive function whose induction theorem the translator cannot use is translated with `cml_trans_pre`. The monadic translator has the same entry points with the prefix `cml_m_` (`cml_m_trans`, `cml_m_trans_pre`, `cml_m_auto_trans`, `cml_m_auto_trans_pre`, `cml_m_trans_run` and `cml_m_trans_run_pre`), and the abstract translator has `cml_abs_trans` and friends. The old entry points `translate`, `translate_no_ind`, `abs_translate`, `m_translate` and `m_translate_run` have been removed. Side conditions are now called preconditions throughout: the generated constants are named `f_pre` (previously `f_side`).

The translators report failures more precisely. An error in an arm of a case expression or in an argument of a constructor is reported as such, rather than as a failure to translate the case constant or the constructor; an error is printed with the subterm whose translation raised it; a failed `cml_auto_trans` reports the untranslatable term once, followed by the chain of functions that needed it; `cml_trans` refusing a non-recursive function shows the precondition it would get; and an input that is not a definition is rejected with a message saying so. Unsupported types (words wider than 64 bits or of unknown width, `real` without `RatProg`, finite maps without `MapProgLib.add_fmap_for_cmp`, fcp types, and other non-datatypes) are reported with what to do instead, also when they occur inside a datatype or record, and so are quantifiers, `@` and set operations. A failed type registration no longer leaves the translator in a state where later registrations fail. The `print_asts` option and the printing of translations as SML code, which no longer worked, have been removed.

Functions passed as arguments can now have preconditions, which replaces the translator's special treatment of `MAP`, `EVERY` and `EXISTS`. A function-typed term with a precondition `P`, for example a lambda whose body has a precondition, gets an invariant of the form `FUN_FORALL x. Eq A x --> And B (P x) --> C`, so the precondition is checked where the function is applied to all its arguments. Functions translated with the new `cml_trans_ho_pre names def` (and `cml_auto_trans_ho_pre`, `cml_abs_trans_ho_pre` and `cml_abs_auto_trans_ho_pre`) accept such arguments: each function-typed parameter `f` gets a precondition `f_pre`, which takes all the arguments of `f`, and these become the first arguments of the defined precondition, e.g. `map_pre f_pre f xs`. Once a characterisation such as `map_pre f_pre f xs <=> !x. MEM x xs ==> f_pre x` is proved and given to `update_precondition`, the callers' preconditions only require the precondition of the function argument where it is used. Partial applications of functions with such preconditions are eta-expanded where they are passed, and so are lambdas whose body is a function, e.g. a state-monad action, so that a monadic `mapM f xs` requires the precondition of `f` only for the elements of `xs`. Functions translated with `cml_trans_pre`, as before, require their function arguments to be total, i.e. a caller must prove the precondition of a function argument for all inputs. In the basis, `MAP`, `FILTER`, `EXISTS`, `EVERY` and `FOLDR` (in `ListProg`), `OPTION_MAP` (in `OptionProg`) and `FOLDL` (in `SetProg`) are translated with `cml_trans_ho_pre`, and their preconditions are characterised in `map_pre_thm`, `filter_pre_thm`, `exists_pre_thm`, `every_pre_thm`, `foldr_pre_thm`, `option_map_pre_thm` and `foldl_pre_thm`. When a translator certificate is used as a CF specification, the preconditions of its function arguments are instantiated to `T`, which gives the specification for total function arguments.

Finite maps with key type `num` or `int` are now implemented using sptrees: call `ml_sptreeLib.add_num_fmap ()` or `ml_sptreeLib.add_int_fmap ()`. `UnsafeProg` calls both, so translations that extend it need not. An `int`-keyed map is a pair of sptrees, one for the non-negative and one for the negative keys. Unlike balanced trees, these representations are unique, so the maps have `EqualityType` and equality tests on them can be translated. `MapProgLib.add_fmap_for_cmp`, which uses balanced trees, now rejects these two key types.

## Examples

## Build infrastructure

-Wall -Wextra -Werror -Wno-unused-parameter have been added to CFLAGS, which are now also used more.

The build no longer downloads a released CakeML compiler (`developers/bin` is gone); it uses the one built in `compiler/bootstrap/compilation/x64`.

The bootstrap translation of the type inferencer (`inferProg`) translates `constrain_op` from its case form, which cuts that theory's build time from about 22 to 9 minutes.

## Proof engineering and tooling

CF, the translators and the cv translator have been adapted to the new match rows. CF does not support guards or or-patterns: `cf` gives no usable specification for a row with a guard, and `Por` is, like `Pref` and `Pas`, not supported in patterns.

The CF tools now parse CakeML concrete syntax, e.g. in `process_topdecs` and `Quote add_cakeml`, using an SML version of the lexer, parser and parse-tree conversion (in `compiler/parsing/sml`), instead of evaluating the HOL functions in the logic. This is much faster. The SML files mirror the HOL definitions and must be kept in sync with them; `compiler/parsing/tests/smlParserTestsScript.sml` checks that the two versions agree.

The monadic translator accepts the same pure pointer-equality guards in `if ptr_eq x y /\ ... then m1 else m2`, where `m1` and `m2` are monadic.

## Miscellaneous
