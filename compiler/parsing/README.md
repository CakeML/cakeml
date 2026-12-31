The CakeML parser.

The parsing function should conform to the specification, which is the grammar
in `../semantics/gram`. Here conforming means that if a sequence of tokens has
a parse tree in the grammar, then the function should return that parse tree
(*completeness*). Dually, if the function returns a parse tree, it should be
correct according to the grammar (*soundness*).

The parsing function is one that executes a *Parsing Expression Grammar* (or
PEG). PEGs provide an LL-like attack on input strings, but add the ability to
do significant back-tracking if necessary. The CakeML PEG is specified in the
file cmlPEGScript.sml. The same file includes a proof that the PEG is
well-formed, which means that execution will always terminate (*totality*). As
PEG execution really is a function (`peg_exec` to be precise), we also have
that execution is *deterministic*. (The necessary background theory of PEGs
is in the main HOL distribution.)

[cmlPEGErrorScript.sml](cmlPEGErrorScript.sml):
Definitions that explain why the CakeML PEG fails on a list of tokens. They
are only used once the parser has failed: the PEG is then run again, while
keeping track of the failure that is furthest into the input.

[cmlPEGScript.sml](cmlPEGScript.sml):
Definition of the PEG for CakeML.
Includes a proof that the PEG is well-formed.

[cmlParseScript.sml](cmlParseScript.sml):
Definition of the overall parsing functions that go from tokens to abstract
syntax trees. In other words, these include calls to the functions in
`../semantics/cmlPtreeConversion`.

[lexer_implScript.sml](lexer_implScript.sml):
Definition of the lexer: lexer_impl walks over an mlstring using an index
and is proved to compute the same tokens as lexer_fun. Also code for
consuming tokens until a top-level semicolon is found (semicolons can be
hidden in `let`-`in`-`end` blocks, structures, signatures, and between
parentheses).

[pegexec_cml_foScript.sml](pegexec_cml_foScript.sml):
First-order PEG exec instantiated to CakeML surface types:
  input: (token # location$locs) list
  values: mlptree list  (as in cmlPEG)
  errors: string
  rule keys: MMLnonT inf

[proofs](proofs):
Soundness and completeness proofs for the CakeML PEG.

[sexp_implScript.sml](sexp_implScript.sml):
Definition of the compiler's s-expression parser: it walks over an mlstring
using an index and is proved to compute the same result as mlsexp$parse.

[sml](sml):
An SML version of the CakeML lexer, parser and parse-tree conversion.

[tests](tests):
Tests for the lexer and parser.
