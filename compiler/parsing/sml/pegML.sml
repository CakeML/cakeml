(*
  SML version of definitions from pegTheory, which is in HOL's
  examples/formal-languages/context-free.
*)
structure pegML =
struct

open hol_preludeML locationML grammarML

datatype ('a,'b,'c,'e) pegsym =
    empty of 'c
  | any of 'a * locs -> 'c
  | tok of ('a -> bool) * ('a * locs -> 'c)
  | nt of 'b inf * ('c -> 'c)
  | seq of ('a,'b,'c,'e) pegsym * ('a,'b,'c,'e) pegsym * ('c -> 'c -> 'c)
  | choice of ('a,'b,'c,'e) pegsym * ('a,'b,'c,'e) pegsym * (('c,'c) sum -> 'c)
  | rpt of ('a,'b,'c,'e) pegsym * ('c list -> 'c)
  | not of ('a,'b,'c,'e) pegsym * 'c
  | error of 'e

(* the finite map rules is represented as an association list *)
type ('a,'b,'c,'e) peg =
  { start : ('a,'b,'c,'e) pegsym,
    anyEOF : 'e,
    tokFALSE : 'e,
    tokEOF : 'e,
    notFAIL : 'e,
    rules : ('b inf * ('a,'b,'c,'e) pegsym) list }

datatype ('a,'c,'e) pegresult =
    Success of 'a * 'c * (locs * 'e) option
  | Failure of locs * 'e

fun MAXerr (fl1,fe1) (fl2,fe2) =
  if locsle fl1 fl2 then (fl2,fe2) else (fl1,fe1)

fun optmax f NONE NONE = NONE
  | optmax f NONE (SOME x) = SOME x
  | optmax f (SOME x) NONE = SOME x
  | optmax f (SOME x) (SOME y) = SOME (f x y)

val EOF = Locs (EOFpt,EOFpt)

fun sloc [] = EOF
  | sloc ((_,l)::t) = l

end
