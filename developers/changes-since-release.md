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

## Examples

## Build infrastructure

-Wall -Wextra -Werror -Wno-unused-parameter have been added to CFLAGS, which are now also used more.

## Proof engineering and tooling

The monadic translator accepts the same pure pointer-equality guards in `if ptr_eq x y /\ ... then m1 else m2`, where `m1` and `m2` are monadic.

## Miscellaneous
