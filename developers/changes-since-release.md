Changes since release v3757:

## Source language and front‑end

## Basis library

## Compiler backend and runtime

LabLang has been redone completely (#1612). A section is now a list of basic blocks and each block is a list of non-branching instructions ending in one terminator. The assembler in `lab_to_target` has been rewritten and returns only the entry label of each section. It supports literal pools (that arm7 uses). The new LabLang supports target-specific instantiations of LabLang. Special instances exist for x64 and arm7.

StackLang and LabLang have new `Malloc` and `Free` instructions (#1612). `Malloc` takes an address from an oracle and succeeds if the span is aligned, inside a fixed arena, and disjoint from the current memory domain. `Free` removes a span recorded by `Malloc`. Both are compiled like FFI calls that target `malloc` and `free` via helpers in `basis_ffi.c`.

The GC heap can now optionally be allocated with `malloc` and resized at runtime ("malloc mode"). It is selected with the new boolean data configuration field `malloc_heap` and the compiler flag `--malloc_heap=true`. The C runtime passes a minimum and a maximum size for a heap half (environment variables `CML_HEAP_MIN` and `CML_HEAP_MAX`, in MiB) in the last free stack slots; the boot code stores them in the new store names `HeapMin` and `HeapMax`, mallocs two heap halves of the minimum size, and uses the region given by `basis_ffi.c` only for the store and the stack. After a full GC the heap is resized when needed: if less than a quarter of the used space (or less than the allocation) is free, the half size doubles, capped at the maximum; if the heap is at most 1/8 full, the half size is halved, but not below the minimum. Resizing frees the unused half, mallocs a new half, copies the live data into it, frees the old half and mallocs a second new half. Malloc mode requires the simple (non-generational) GC. The top-level correctness theorem covers both modes, but there is no space-safety guarantee in malloc mode: running out of memory is just a resource limit. The default stays the fixed heap (`malloc_heap = F`), and the Pancake compiler always uses it.

The between-instruction interference oracle `next_interfer` has been removed from the machine configuration in targetSem (#1612). It was a nice idea, but was never really used.

## Pancake

## Candle

The specification of Candle (holSyntax) has been tweaked to better represent the specification/implementation split:
some function names have been capitalized, and the now named ORDA, TERM_REMOVE and TERM_IMAGE have been simplified by dropping implementation details ("fast paths").  

The Candle kernel now uses pointer equality.

## Proof-producing translator

The entry points of the translator now follow the style of the cv translator, with `cml` as the prefix. `cml_trans def` translates a definition and fails if a precondition would be needed. `cml_trans_pre names def` always defines a precondition, named `f_pre` for function `f` unless `names` (a space-separated list, or `""` for the defaults) gives other names, and returns its definition. The precondition is then proved by the user and registered with `update_precondition`. `cml_auto_trans` and `cml_auto_trans_pre` also translate the constants that the definition depends on but that have not yet been translated, using the definitions that are registered for them (`DefnBase`); with `cml_auto_trans_pre` these may get preconditions of their own, which then show up in the precondition it defines. For a recursive function with a precondition, the certificate theorem is proved by induction on the inductive definition of the precondition, so the induction theorem of the function is no longer needed: `translate_no_ind` and the hidden induction goals (`f_ind` constants) are gone, and a recursive function whose induction theorem the translator cannot use is translated with `cml_trans_pre`. The monadic translator has the same entry points with the prefix `cml_m_` (`cml_m_trans`, `cml_m_trans_pre`, `cml_m_auto_trans`, `cml_m_auto_trans_pre`, `cml_m_trans_run` and `cml_m_trans_run_pre`), and the abstract translator has `cml_abs_trans` and friends. The old entry points `translate`, `translate_no_ind`, `abs_translate`, `m_translate` and `m_translate_run` have been removed. Preconditions are now called preconditions throughout: the generated constants are named `f_pre` (previously `f_side`).

The translators report failures more precisely. An error in an arm of a case expression or in an argument of a constructor is reported as such, rather than as a failure to translate the case constant or the constructor; an error is printed with the subterm whose translation raised it; a failed `cml_auto_trans` reports the untranslatable term once, followed by the chain of functions that needed it; `cml_trans` refusing a non-recursive function shows the precondition it would get; and an input that is not a definition is rejected with a message saying so. Unsupported types (words wider than 64 bits or of unknown width, `real` without `RatProg`, finite maps without `MapProgLib.add_fmap_for_cmp`, fcp types, and other non-datatypes) are reported with what to do instead, also when they occur inside a datatype or record, and so are quantifiers, `@` and set operations. A failed type registration no longer leaves the translator in a state where later registrations fail. The `print_asts` option and the printing of translations as SML code, which no longer worked, have been removed.

## Examples

## Build infrastructure

-Wall -Wextra -Werror -Wno-unused-parameter have been added to CFLAGS, which are now also used more.

## Proof engineering and tooling

The monadic translator accepts the same pure pointer-equality guards in `if ptr_eq x y /\ ... then m1 else m2`, where `m1` and `m2` are monadic.

## Miscellaneous
