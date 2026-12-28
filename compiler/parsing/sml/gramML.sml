(*
  SML version of definitions from semantics/gramScript.sml. The grammar
  itself is not included, because it is not used by the parser.
*)
structure gramML =
struct

open hol_preludeML grammarML tokensML

(* in HOL, this type is defined by mk_grammar_def *)
datatype MMLnonT =
    nUQTyOp | nTyvarN | nTyOp | nTypeList1 | nTypeList2 | nTbase | nDType
  | nPType | nType | nTbaseList | nPTbase
  (* type declarations *)
  | nTypeName | nTyVarList | nDconstructor | nDtypeCons | nDtypeDecl
  | nDtypeDecls | nTypeDec | nTypeAbbrevDec
  (* expressions - base cases and function applications *)
  | nUQConstructorName | nConstructorName | nV | nFQV | nOpID | nEliteral
  | nEbase | nEseq | nEtuple | nElist2 | nElist1 | nEapp
  (* expressions - binary operators *)
  | nMultOps | nAddOps | nRelOps | nCompOps | nListOps | nEmult | nEadd
  | nElistop | nErel | nEcomp | nEbefore | nEtyped | nElogicAND | nElogicOR
  | nEhandle | nE
  (* function and value declarations *)
  | nFDecl | nAndFDecls | nLetDec | nLetDecs
  (* patterns *)
  | nPbase | nPConApp | nPapp | nPcons | nPas | nPattern | nPtuple
  | nPatternList | nPbaseList1 | nPE | nPEsfx | nPEs
  (* modules *)
  | nStructName | nModPath | nSpecLine | nOptTypEqn | nSpecLineList
  | nSignatureValue | nOptionalSignatureAscription | nDecl | nDecls
  | nStructure | nTopLevelDecs | nNonETopLevelDecs

infix isPREFIX_of
fun p isPREFIX_of s = isPREFIX (explode p) s

fun validMultSym s =
  "/" isPREFIX_of s orelse "*" isPREFIX_of s orelse
  "%" isPREFIX_of s orelse "&" isPREFIX_of s

fun validAddSym s =
  s <> [] andalso MEM (hd s) [#"+", #"-", #"\094" (* caret *)] orelse
  2 <= length s andalso hd s = #"|"

fun validRelSym s =
  "<" isPREFIX_of s orelse ">" isPREFIX_of s orelse
  (2 <= length s andalso ("=" isPREFIX_of s orelse "~" isPREFIX_of s))

fun validListSym s =
  "@" isPREFIX_of s orelse
  (":" isPREFIX_of s andalso 2 <= length s andalso s <> explode ":=")

fun validPrefixSym s =
  s = [#"~"] orelse "!" isPREFIX_of s orelse "?" isPREFIX_of s

(* Qualified identifiers bypass keyword classification in the lexer. Each
   component of an opened module path must classify as a structure name. *)
fun validModName s = lexer_funML.get_token (explode s) = AlphaT s

fun validModPath End = true
  | validModPath (Mod (s,path)) = validModName s andalso validModPath path

fun isLongModidT (LongidT (path,s)) = validModPath path andalso validModName s
  | isLongModidT _ = false

fun mkNT x = INL x : MMLnonT inf

type mlptree = (token, MMLnonT, locationML.locs) parsetree

end
