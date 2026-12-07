This directory contains scripts that compile the fused CakeML compiler
inside the logic to produce verified x64 machine code.

[basis_ffi.c](basis_ffi.c):
Implements the foreign function interface (FFI) used in the CakeML basis
library, as a thin wrapper around the relevant system calls.

[candle_boot.cml](candle_boot.cml):
Dummy Candle REPL startup: Points to Candle's repo and aborts.

[hello.cml](hello.cml):
A simple hello world program in CakeML

[proofs](proofs):
This directory contains the end-to-end correctness theorem for the
fused CakeML compiler compiled to x64 machine code.

[repl_boot.cml](repl_boot.cml):
This file gives the CakeML REPL multi-line input and file loading
capabilities.

[repl_input.cml](repl_input.cml):
Self-checking source/direct-AST REPL boundary test. The callback and payloads
capture the original references and constructors before namespace shadowing.
Only the terminal callback prints the PASS marker; reaching EOF is not enough.

[test-hello.cml](test-hello.cml):
A hello world program used for testing that the bootstrapped
compiler was built successfully.

[x64BootstrapScript.sml](x64BootstrapScript.sml):
Evaluate the fused compiler into x64 machine code.
