Changes since release v3757:

## Source language and front‑end

## Basis library

## Compiler backend and runtime

## Pancake

## Candle

## Proof-producing translator

## Examples

## Build infrastructure

Added `buildInfoLib.sml`, which can be used to get build information
(version, commit hashes, commit dates, git tags) for CakeML, HOL4 and Poly/ML.
Changes in the build information cause files that depend on it to become out-of-date.
This behavior can be overridden by setting the environment variable
`CML_FREEZE_BUILD_INFO`.

## Proof engineering and tooling

## Miscellaneous

The format for printing build/version info for binaries has been changed.
Output of `cake --version`:
```
The CakeML compiler

Version details:
Commit date: 2026-10-26 03:01:43 UTC

CakeML: 239aca184c1321d6f5fcfb8b923b91af20558d2f
HOL4:   652d1f0aad5cd537ed1e5d470ba3444e70ba470e (trindemossen-2-v9)
PolyML: Poly/ML 5.9.2 Release
```
