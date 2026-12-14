Changes since release v3757:

## Source language and front‑end

## Basis library

## Compiler backend and runtime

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
