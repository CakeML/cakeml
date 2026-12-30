(*
  SML version of semantics/tokenUtilsScript.sml.
*)
structure tokenUtilsML =
struct

open grammarML tokensML

fun isInt (IntT i) = true
  | isInt _ = false

fun isString (StringT _) = true
  | isString _ = false

fun isAlphaSym (AlphaT _) = true
  | isAlphaSym (SymbolT _) = true
  | isAlphaSym _ = false

fun isTyvarT (TyvarT _) = true
  | isTyvarT _ = false

fun isCharT (CharT _) = true
  | isCharT _ = false

fun isWordT (WordT _) = true
  | isWordT _ = false

fun isDoubleT (DoubleT _) = true
  | isDoubleT _ = false

fun isLongidT (LongidT _) = true
  | isLongidT _ = false

fun destLongidT (LongidT (str,s)) = SOME (str,s)
  | destLongidT _ = NONE

fun destTyvarPT (Lf (TOK (TyvarT s),_)) = SOME s
  | destTyvarPT _ = NONE

fun destLf (Lf (x,_)) = SOME x
  | destLf _ = NONE

fun destTOK (TOK t) = SOME t
  | destTOK _ = NONE

fun destAlphaT (AlphaT s) = SOME s
  | destAlphaT _ = NONE

fun destSymbolT (SymbolT s) = SOME s
  | destSymbolT _ = NONE

fun destIntT (IntT i) = SOME i
  | destIntT _ = NONE

fun destCharT (CharT c) = SOME c
  | destCharT _ = NONE

fun destStringT (StringT s) = SOME s
  | destStringT _ = NONE

fun destWordT (WordT w) = SOME w
  | destWordT _ = NONE

fun destDoubleT (DoubleT w) = SOME w
  | destDoubleT _ = NONE

fun destFFIT (FFIT s) = SOME s
  | destFFIT _ = NONE

end
