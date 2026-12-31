Contains the beginnings of a standard basis library for CakeML,
similar to the standard basis library of SML.

[ArrayProgScript.sml](ArrayProgScript.sml):
A module about Arrays for the CakeML standard basis library.

[ArrayProofScript.sml](ArrayProofScript.sml):
Proofs about the Array module.

[AstProgScript.sml](AstProgScript.sml):
Translates the CakeML source AST types into an Ast module, with generated
pretty-printers, so that they are part of the REPL's initial environment.

[AstSexpProgScript.sml](AstSexpProgScript.sml):
Module for converting between AST values and s-expressions.

[CharProgScript.sml](CharProgScript.sml):
A module about the char type for the CakeML standard basis library.

[CommandLineProgScript.sml](CommandLineProgScript.sml):
A module about command-line arguments for the CakeML standard basis
library.

[CommandLineProofScript.sml](CommandLineProofScript.sml):
Proof about the command-line module of the CakeML standard basis library.

[DoubleFFIScript.sml](DoubleFFIScript.sml):
Logical model of the FFI calls for functions to-/fromString in
the Double module.

[DoubleProgScript.sml](DoubleProgScript.sml):
Module for the built-in double floating-point type.
Defines basic arithmetic operations like +,-,*,/, and FMA,
logical operations <, <=, >, >=, and =
and to-/fromString functions for parsing and pretty-printing constants

[HashtableProgScript.sml](HashtableProgScript.sml):
A module about hash tables for the CakeML standard basis library.

[HashtableProofScript.sml](HashtableProofScript.sml):
Proof of the hashtable module

[IntProgScript.sml](IntProgScript.sml):
Module about the built-in integer type. Note that CakeML uses
arbitrary precision integers (the mathematical integers).

[ListProgScript.sml](ListProgScript.sml):
Module about the built-in list type.

[ListProofScript.sml](ListProofScript.sml):
Proofs about the module about the list type.

[MapProgLib.sml](MapProgLib.sml):
Functions for teaching the translator about fmap operations. Key types :num
and :int are not supported here: use ml_sptreeLib for those.

[MapProgScript.sml](MapProgScript.sml):
This module contains CakeML code implementing a functional map type
using a self-balancing binary tree.

[MarshallingProgScript.sml](MarshallingProgScript.sml):
Module with functions that aid converting to and from the byte
arrays that CakeML foreign-function interface (FFI) uses.

[MarshallingScript.sml](MarshallingScript.sml):
HOL functions that aid converting to and from the byte arrays that
CakeML foreign-function interface (FFI) uses.

[OptionProgScript.sml](OptionProgScript.sml):
Module about the option type.

[PrettyPrinterProgScript.sml](PrettyPrinterProgScript.sml):
Module providing pretty-printer implementation, and setup
of the global builtin pretty-printer functions.

[RatProgScript.sml](RatProgScript.sml):
Module for computing over the rational numbers.

[RuntimeProgScript.sml](RuntimeProgScript.sml):
Module that contains a few special functions, e.g. a function for
forcing a full GC to run, a function for producing debug output.

[RuntimeProofScript.sml](RuntimeProofScript.sml):
Proof about the exit function in the Runtime module.

[SetProgScript.sml](SetProgScript.sml):
This module contains CakeML code implementing a functional set type
using a self-balancing binary tree.

[SexpProgScript.sml](SexpProgScript.sml):
Module for parsing and pretty-printing s-expressions.

[SocketIOProgScript.sml](SocketIOProgScript.sml):
Module for socket I/O: Unix domain stream sockets and Linux raw packet
sockets, through the socket FFI in basis_ffi.c.

[StringProgScript.sml](StringProgScript.sml):
Module about the built-in string type.

[TextIOProgScript.sml](TextIOProgScript.sml):
Module for text-based I/O with the underlying file system.

[TextIOProofScript.sml](TextIOProofScript.sml):
Proofs about the code in the TextIO module.

[UnsafeProgScript.sml](UnsafeProgScript.sml):
This module defines functions for accessing CakeML's unsafe
array primitives, i.e. primitives that crash if the index is
out of bounds. This is not part of the basis.

[UnsafeProofScript.sml](UnsafeProofScript.sml):
Proofs about the Unsafe module.

[VectorProgScript.sml](VectorProgScript.sml):
Module about the built-in 'a vector.

[Word64ProgScript.sml](Word64ProgScript.sml):
Module about the built-in word64 type.

[Word8ArrayProgScript.sml](Word8ArrayProgScript.sml):
Module about the built-in byte-array type.

[Word8ArrayProofScript.sml](Word8ArrayProofScript.sml):
Proof about the code in the byte-array module Word8Array.

[Word8ProgScript.sml](Word8ProgScript.sml):
Module about the built-in word8 type.

[addPrettyPrintersLib.sml](addPrettyPrintersLib.sml):
Library code for applying the type-dec to pp-dec functions
to the ml_progLib state. Used in the basis to install
default pretty-printers for some of the basis types.

[basisFunctionsLib.sml](basisFunctionsLib.sml):
Functions that aid building the CakeML code for the basis library.

[basisProgScript.sml](basisProgScript.sml):
Contains the code for the entire CakeML basis library in basis_def.

[basisProg_cvScript.sml](basisProg_cvScript.sml):
CV encoding of the CakeML basis program.

[basis_ffi.c](basis_ffi.c):
Implements the foreign function interface (FFI) used in the CakeML basis
library, as a thin wrapper around the relevant system calls.

[basis_ffiLib.sml](basis_ffiLib.sml):
Automation for instantiating the FFI oracle with the
basis library functions, and removing CF separation logic.

[basis_ffiScript.sml](basis_ffiScript.sml):
Instantiate the CakeML FFI oracle for the oracle of the basis library.

[clFFIScript.sml](clFFIScript.sml):
Logical model of the commandline state: simply a list of mlstrings

[dependency-order](dependency-order):
This file records the current, linear dependency order between the
translation/CF theories making up the basis library verification.

[fsFFIPropsScript.sml](fsFFIPropsScript.sml):
Lemmas about the file system model used by the proof about TextIO.

[fsFFIScript.sml](fsFFIScript.sml):
Logical model of filesystem and I/O streams

[mlbasicsProgScript.sml](mlbasicsProgScript.sml):
Translates a variety of basic constructs.

[pure](pure):
HOL definitions of the pure functions used in the CakeML basis.

[runtimeFFIScript.sml](runtimeFFIScript.sml):
Logical model of the Runtime module's exit function calls.
