An SML version of the CakeML lexer, parser and parse-tree conversion.

The CF tools use this SML version to turn the CakeML concrete syntax that
appears in proof scripts into terms for CakeML abstract syntax. This is much
faster than evaluating the HOL functions in the logic, and nothing is lost
since the proofs are about the resulting abstract syntax.

A file `fooML.sml` is the SML version of the HOL definitions in
`fooScript.sml`. The definitions have the same names and are in the same order
as in HOL, which means that a change to one of the following scripts should be
followed by the same change in the corresponding SML file. Definitions that the
parser does not use, e.g. `toplevel_semi_dex`, are left out.

- `semantics`: `ast`, `tokens`, `tokenUtils`, `lexer_fun`, `gram`,
  `cmlPtreeConversion`
- `compiler/parsing`: `cmlPEG`, `cmlPEGError`, `cmlParse`
- `basis/pure`: `ml_double`
- HOL's `examples/formal-languages/context-free`: `location`, `grammar`, `peg`,
  `pegexec`

The theory `../tests/smlParserTestsScript.sml` checks that the SML version and
the HOL version give the same results.

[astML.sml](astML.sml):
SML version of the datatypes in semantics/astScript.sml. The
datatypes only have the constructors that can be produced by the parser.

[astTermML.sml](astTermML.sml):
Functions that convert the SML version of the CakeML AST, in astML.sml, to
the corresponding HOL terms.

[cmlPEGErrorML.sml](cmlPEGErrorML.sml):
SML version of the definitions in compiler/parsing/cmlPEGErrorScript.sml.
The function coreloop_step is in pegexecML.sml.

[cmlPEGML.sml](cmlPEGML.sml):
SML version of the definitions in compiler/parsing/cmlPEGScript.sml.

[cmlParseML.sml](cmlParseML.sml):
Functions that parse CakeML concrete syntax, given as a quotation, to HOL
terms for CakeML abstract syntax. The parsing is done by SML versions of the
functions in compiler/parsing/cmlParseScript.sml, i.e. outside of the logic.

[cmlPtreeConversionML.sml](cmlPtreeConversionML.sml):
SML version of the definitions in semantics/cmlPtreeConversionScript.sml.
The definitions about fixities are omitted, because they are not used by
the parser.

[gramML.sml](gramML.sml):
SML version of definitions from semantics/gramScript.sml. The grammar
itself is not included, because it is not used by the parser.

[grammarML.sml](grammarML.sml):
SML version of definitions from grammarTheory, which is in HOL's
examples/formal-languages/context-free.

[hol_preludeML.sml](hol_preludeML.sml):
SML versions of the general-purpose HOL constants that are used by the
definitions of the CakeML lexer, parser and parse-tree conversion.

[lexer_funML.sml](lexer_funML.sml):
SML version of the definitions in semantics/lexer_funScript.sml.

[locationML.sml](locationML.sml):
SML version of definitions from locationTheory, which is in HOL's
examples/formal-languages/context-free.

[ml_doubleML.sml](ml_doubleML.sml):
SML version of the definitions in basis/pure/ml_doubleScript.sml.

[pegML.sml](pegML.sml):
SML version of definitions from pegTheory, which is in HOL's
examples/formal-languages/context-free.

[pegexecML.sml](pegexecML.sml):
SML version of definitions from pegexecTheory, which is in HOL's
examples/formal-languages/context-free.

[tokenUtilsML.sml](tokenUtilsML.sml):
SML version of semantics/tokenUtilsScript.sml.

[tokensML.sml](tokensML.sml):
SML version of semantics/tokensScript.sml.
