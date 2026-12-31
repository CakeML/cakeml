(*
  Functions that parse CakeML concrete syntax, given as a quotation, to HOL
  terms for CakeML abstract syntax. The parsing is done by SML versions of the
  functions in compiler/parsing/cmlParseScript.sml, i.e. outside of the logic.
*)
structure cmlParseML :> cmlParseML =
struct

open hol_preludeML pegML pegexecML gramML cmlPEGML cmlPEGErrorML
open cmlPtreeConversionML
open locationML (* last, so that Locs is the constructor from locationML *)

fun ERR f s = Feedback.mk_HOL_ERR "cmlParseML" f s

fun cmlpegexec n t = peg_exec cmlPEG (pnt n) t [] NONE [] done failed

fun destResult (Result (Success ([],x,eo))) = Success ([],x,eo)
  | destResult (Result (Success ((_,l)::_,_,_))) =
      Failure (l,"Expected to be at EOF")
  | destResult (Result (Failure (fl,fe))) = Failure (fl,fe)
  | destResult _ = Failure (unknown_loc,"Something catastrophic happened")

fun loc_to_string (Locs (POSN (r,c), _)) =
      "line " ^ Int.toString (r + 1) ^ ", column " ^ Int.toString (c + 1)
  | loc_to_string (Locs (EOFpt, _)) = "end of input"
  | loc_to_string _ = "unknown location"

fun string_of_q [] = ""
  | string_of_q (HOLPP.QUOTE s :: qs) = s ^ string_of_q qs
  | string_of_q (HOLPP.ANTIQUOTE s :: qs) = s ^ string_of_q qs

(* runs the lexer, the PEG for the non-terminal n and then the parse-tree
   conversion sem; raises HOL_ERR if any of them fails *)
fun parse n sem q =
  case explain_failure n (destResult o cmlpegexec n)
         (lexer_funML.lexer_fun (explode (string_of_q q))) of
    Success (_,x::_,_) =>
      (case sem x of
         SOME res => res
       | NONE => raise ERR "parse" "parse-tree conversion failed")
  | Success _ => raise ERR "parse" "parse-tree conversion failed"
  | Failure (l,e) =>
      raise ERR "parse" ("Parsing failed at " ^ loc_to_string l ^ ": " ^ e)

val parse_ebase = astTermML.from_exp o parse nEbase (ptree_Expr nEbase)
val parse_exp = astTermML.from_exp o parse nE (ptree_Expr nE)
val parse_decl = astTermML.from_dec o parse nDecl ptree_Decl
val parse_topdecs = astTermML.from_decs o parse nTopLevelDecs ptree_TopLevelDecs

end
