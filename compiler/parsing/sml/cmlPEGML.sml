(*
  SML version of the definitions in compiler/parsing/cmlPEGScript.sml.
*)
structure cmlPEGML =
struct

open hol_preludeML grammarML pegML tokensML tokenUtilsML gramML

infix 5 >>=

val isAlpha = Char.isAlpha
val isUpper = Char.isUpper

(* curried versions of the constructors of the type pegsym *)
fun tok P f = pegML.tok (P,f)
fun nt n f = pegML.nt (n,f)
fun seq e1 e2 f = pegML.seq (e1,e2,f)
fun choice e1 e2 f = pegML.choice (e1,e2,f)
fun rpt e f = pegML.rpt (e,f)
fun not e c = pegML.not (e,c)

fun append l1 l2 = l1 @ l2
val FLAT = List.concat

fun sumID (INL x) = x
  | sumID (INR y) = y

fun mktokLf t = [Lf (TOK (#1 t), #2 t)]

fun mkNd ntnm l = Nd ((ntnm, ptree_list_loc l), l)

fun bindNT0 ntnm l = Nd ((mkNT ntnm, ptree_list_loc l), l)

fun bindNT ntnm l = [bindNT0 ntnm l]

fun mk_linfix tgt acc [] = acc
  | mk_linfix tgt acc [t] = acc
  | mk_linfix tgt acc (opt::t::rest) =
      mk_linfix tgt (mkNd tgt [acc, opt, t]) rest

fun peg_linfix tgtnt rptsym opsym =
  seq rptsym (rpt (seq opsym rptsym append) FLAT)
      (fn a => fn b => case a of
                         [] => []
                       | h::_ => [mk_linfix tgtnt (mkNd tgtnt [h]) b])

fun choicel [] = not (empty []) []
  | choicel (h::t) = choice h (choicel t) sumID

fun pegf sym f = seq sym (empty []) (fn l1 => fn l2 => f l1)

fun seql l f = pegf (FOLDR (fn p => fn acc => seq p acc append) (empty []) l) f

fun try sym = choicel [sym, empty []]

fun tokeq t = tok (fn t' => t = t') mktokLf

fun tokSymP P =
  tok (fn t => destSymbolT t >>= (fn s => assert (P s)) = SOME ()) mktokLf

fun pnt ntsym = nt (mkNT ntsym) I

(* ----------------------------------------------------------------------
    PEG for types
   ---------------------------------------------------------------------- *)

val peg_UQConstructorName =
  tok (fn t => destAlphaT t >>= (fn s =>
               assert (s <> "" andalso isUpper (strsub s 0))) = SOME ())
      (bindNT nUQConstructorName o mktokLf)

val peg_TypeDec =
  seq (tokeq DatatypeT)
      (peg_linfix (mkNT nDtypeDecls) (pnt nDtypeDecl)
                  (tokeq AndT))
      (fn l1 => fn l2 => bindNT nTypeDec (l1 @ l2))

(* expressions *)
val peg_V =
  choicel [tok (fn t =>
                 destAlphaT t >>= (fn s =>
                 assert (Bool.not (MEM s ["before", "div", "mod", "o"]) andalso
                         s <> "" andalso Bool.not (isUpper (strsub s 0)))) = SOME ())
               (bindNT nV o mktokLf),
           pegf (tokSymP (validPrefixSym o explode)) (bindNT nV)]

val peg_longV =
  tok (fn t => destLongidT t >>= (fn (str,s) =>
               assert (s <> "" andalso
                       (Bool.not (isAlpha (strsub s 0)) orelse
                        Bool.not (isUpper (strsub s 0))))) = SOME ())
      (bindNT nFQV o mktokLf)

fun peg_EbaseParenFn l =
  case l of
    [lp, es, rp] => [mkNd (mkNT nEbase) [lp, mkNd (mkNT nEseq) [es], rp]]
  | [lp, e, sep, es, rp] =>
      (case destLf sep of
         NONE => []
       | SOME t =>
         (case destTOK t of
            NONE => []
          | SOME t =>
            if t = CommaT then
              [
                mkNd (mkNT nEbase) [
                  mkNd (mkNT nEtuple) [lp, mkNd (mkNT nElist2) [e, sep, es], rp]
                ]
              ]
            else
              [
                mkNd (mkNT nEbase) [lp, mkNd (mkNT nEseq) [e, sep, es], rp]
              ]))
  | _ => []

val peg_EbaseParen =
  seql [tokeq LparT, pnt nE,
        choicel [tokeq RparT,
                 seql [tokeq CommaT, pnt nElist1, tokeq RparT] I,
                 seql [tokeq SemicolonT, pnt nEseq, tokeq RparT] I]]
       peg_EbaseParenFn

val peg_StructName =
  tok (fn t => destAlphaT t >>= (fn s => assert (s <> "")) = SOME ())
      (bindNT nStructName o mktokLf)

fun ptPapply0 c [] = [] (* can't happen *)
  | ptPapply0 c [pb_pt] = bindNT nPapp [c, pb_pt]
  | ptPapply0 c (pb::pbs) = ptPapply0 (bindNT0 nPConApp [c,pb]) pbs

fun ptPapply [] = [] (* can't happen *)
  | ptPapply [_] = [] (* can't happen *)
  | ptPapply (c::rest) = ptPapply0 (bindNT0 nPConApp [c]) rest

val cmlPEG : (token, MMLnonT, mlptree list, string) peg = {
  anyEOF = "Didn't expect an EOF",
  tokFALSE = "Failed to see expected token",
  tokEOF = "Failed to see expected token; saw EOF instead",
  notFAIL = "Not combinator failed",
  start = pnt nTopLevelDecs,
  rules =
         [(mkNT nV, peg_V),
          (mkNT nTyvarN, pegf (tok isTyvarT mktokLf) (bindNT nTyvarN)),
          (mkNT nFQV, choicel [pegf (pnt nV) (bindNT nFQV), peg_longV]),
          (mkNT nEapp,
           seql [pnt nEbase, rpt (pnt nEbase) FLAT]
                (fn l =>
                   case l of
                     [] => []
                   | h::t => [FOLDL (fn a => fn b => mkNd (mkNT nEapp) [a,b])
                                    (mkNd (mkNT nEapp) [h]) t])),
          (mkNT nElist1,
           seql [pnt nE, try (seql [tokeq CommaT, pnt nElist1] I)]
                (bindNT nElist1)),
          (mkNT nMultOps,
           pegf (
             choicel (
               tokSymP (validMultSym o explode) ::
               map tokeq [StarT, AlphaT "mod", AlphaT "div"]
             )
           ) (bindNT nMultOps)),
          (mkNT nAddOps, pegf (tokSymP (validAddSym o explode)) (bindNT nAddOps)),
          (mkNT nRelOps,
           pegf (choicel [tokeq EqualsT, tokSymP (validRelSym o explode)])
                (bindNT nRelOps)),
          (mkNT nListOps, pegf (tokSymP (validListSym o explode)) (bindNT nListOps)),
          (mkNT nCompOps, pegf (choicel [tokeq (SymbolT ":="),
                                         tokeq (AlphaT "o")])
                               (bindNT nCompOps)),
          (mkNT nOpID,
           choicel [tok (fn t => destLongidT t >>= (fn (str,s) =>
                                 assert (s <> "")) = SOME ())
                        (bindNT nOpID o mktokLf),
                    tok (fn t => destSymbolT t >>= (fn s =>
                                 assert (s <> "")) = SOME ())
                        (bindNT nOpID o mktokLf),
                    tok (fn t => destAlphaT t >>= (fn s =>
                                 assert (s <> "")) = SOME ())
                        (bindNT nOpID o mktokLf),
                    pegf (tokeq StarT) (bindNT nOpID),
                    pegf (tokeq EqualsT) (bindNT nOpID)
          ]),
          (mkNT nEliteral,
           choicel [tok isInt (bindNT nEliteral o mktokLf),
                    tok isString (bindNT nEliteral o mktokLf),
                    tok isCharT (bindNT nEliteral o mktokLf),
                    tok isWordT (bindNT nEliteral o mktokLf),
                    tok isDoubleT (bindNT nEliteral o mktokLf),
                    tok (isSome o destFFIT) (bindNT nEliteral o mktokLf)]),
          (mkNT nEbase,
           choicel [pegf (pnt nEliteral) (bindNT nEbase),
                    seql [tokeq LparT, tokeq RparT] (bindNT nEbase),
                    peg_EbaseParen,
                    seql [tokeq LbrackT, try (pnt nElist1), tokeq RbrackT]
                         (bindNT nEbase),
                    seql [tokeq LetT, pnt nLetDecs, tokeq InT, pnt nEseq,
                          tokeq EndT] (bindNT nEbase),
                    pegf (pnt nFQV) (bindNT nEbase),
                    pegf (pnt nConstructorName) (bindNT nEbase),
                    seql [tokeq OpT, pnt nOpID] (bindNT nEbase)
          ]),
          (mkNT nEseq,
           seql [pnt nE, try (seql [tokeq SemicolonT, pnt nEseq] I)]
                (bindNT nEseq)),
          (mkNT nEmult,
           peg_linfix (mkNT nEmult) (pnt nEapp) (pnt nMultOps)),
          (mkNT nEadd, peg_linfix (mkNT nEadd) (pnt nEmult) (pnt nAddOps)),
          (mkNT nElistop,
           seql [pnt nEadd, try (seql [pnt nListOps, pnt nElistop] I)]
                (bindNT nElistop)),
          (mkNT nErel, peg_linfix (mkNT nErel) (pnt nElistop) (pnt nRelOps)),
          (mkNT nEcomp, peg_linfix (mkNT nEcomp) (pnt nErel)
                                   (pnt nCompOps)),
          (mkNT nEbefore, peg_linfix (mkNT nEbefore) (pnt nEcomp)
                                     (tokeq (AlphaT "before"))),
          (mkNT nEtyped, seql [pnt nEbefore,
                               try (seql [tokeq ColonT, pnt nType] I)]
                              (bindNT nEtyped)),
          (mkNT nElogicAND,
           peg_linfix (mkNT nElogicAND) (pnt nEtyped)
                      (tokeq AndalsoT)),
          (mkNT nElogicOR,
           peg_linfix (mkNT nElogicOR) (pnt nElogicAND)
                      (tokeq OrelseT)),
          (mkNT nEhandle,
           seql [pnt nElogicOR,
                 try (seql [tokeq HandleT, pnt nPEs] I)]
                (bindNT nEhandle)
          ),
          (mkNT nE,
           choicel [seql [tokeq RaiseT, pnt nE] (bindNT nE),
                    pegf (pnt nEhandle) (bindNT nE),
                    seql [tokeq IfT, pnt nE, tokeq ThenT, pnt nE,
                          tokeq ElseT, pnt nE]
                         (bindNT nE),
                    seql [tokeq FnT, pnt nPattern, tokeq DarrowT, pnt nE]
                         (bindNT nE),
                    seql [tokeq CaseT, pnt nE, tokeq OfT, pnt nPEs]
                         (bindNT nE)]),
          (mkNT nPEs,
           seql [pnt nPattern, tokeq DarrowT, pnt nPE] (bindNT nPEs)),
          (mkNT nPE,
           choicel [seql [tokeq IfT, pnt nE, tokeq ThenT, pnt nE,
                          tokeq ElseT, pnt nPE]
                         (bindNT nPE),
                    seql [tokeq CaseT, pnt nE, tokeq OfT, pnt nPEs]
                         (bindNT nPE),
                    seql [tokeq FnT, pnt nPattern, tokeq DarrowT, pnt nE]
                         (bindNT nPE),
                    seql [tokeq RaiseT, pnt nPE] (bindNT nPE),
                    seql [pnt nElogicOR, pnt nPEsfx] (bindNT nPE)]),
          (mkNT nPEsfx,
           choicel [seql [tokeq HandleT, pnt nPEs] (bindNT nPEsfx),
                    seql [tokeq BarT, pnt nPEs] (bindNT nPEsfx),
                    pegf (empty []) (bindNT nPEsfx)]),
          (mkNT nAndFDecls,
           peg_linfix (mkNT nAndFDecls) (pnt nFDecl) (tokeq AndT)),
          (mkNT nFDecl,
           seql [pnt nV, pnt nPbaseList1,
                 try (seql [tokeq ColonT, pnt nType] I), tokeq EqualsT, pnt nE]
                (bindNT nFDecl)),
          (mkNT nPbaseList1,
           seql [pnt nPbase, try (pnt nPbaseList1)]
                (bindNT nPbaseList1)),
          (mkNT nType,
           seql [pnt nPType, try (seql [tokeq ArrowT, pnt nType] I)]
                (bindNT nType)),
          (mkNT nDType,
           seql [pnt nTbase, rpt (pnt nTyOp) FLAT]
                (fn subs =>
                   case subs of
                     [] => []
                   | h::t => [FOLDL (fn a => fn b => mkNd (mkNT nDType) [a, b])
                                    (mkNd (mkNT nDType) [h]) t])),
          (mkNT nTbase,
           choicel [
             seql [tokeq LparT, pnt nType, tokeq RparT] (bindNT nTbase),
             seql [tokeq LparT, pnt nTypeList2, tokeq RparT, pnt nTyOp]
                  (bindNT nTbase),
             tok isTyvarT (bindNT nTbase o mktokLf),
             pegf (pnt nTyOp) (bindNT nTbase)
           ]),
          (mkNT nPTbase,
           choicel [
             seql [tokeq LparT, pnt nType, tokeq RparT] (bindNT nPTbase),
             tok isTyvarT (bindNT nPTbase o mktokLf),
             pegf (pnt nTyOp) (bindNT nPTbase)
           ]),
          (mkNT nTypeList2,
           seql [pnt nType, tokeq CommaT, pnt nTypeList1]
                (bindNT nTypeList2)),
          (mkNT nTypeList1,
           seql [pnt nType, try (seql [tokeq CommaT, pnt nTypeList1] I)]
                (bindNT nTypeList1)),
          (mkNT nTbaseList,
           pegf (try (seql [pnt nPTbase, pnt nTbaseList] I))
                (bindNT nTbaseList)),
          (mkNT nTyOp,
           pegf (choicel [pnt nUQTyOp, tok isLongidT mktokLf])
                (bindNT nTyOp)),
          (mkNT nUQTyOp,
           pegf (tok isAlphaSym mktokLf) (bindNT nUQTyOp)),
          (mkNT nPType,
           seql [pnt nDType, try (seql [tokeq StarT, pnt nPType] I)]
                (bindNT nPType)),
          (mkNT nTypeName,
           choicel [pegf (pnt nUQTyOp) (bindNT nTypeName),
                    seql [tokeq LparT, pnt nTyVarList,
                          tokeq RparT, pnt nUQTyOp] (bindNT nTypeName),
                    seql [tok isTyvarT mktokLf, pnt nUQTyOp]
                         (bindNT nTypeName)
                   ]),
          (mkNT nTyVarList,
           peg_linfix (mkNT nTyVarList) (pnt nTyvarN) (tokeq CommaT)),
          (mkNT nTypeDec, peg_TypeDec),
          (mkNT nDtypeDecl,
           seql [pnt nTypeName,
                 tokeq EqualsT,
                 peg_linfix (mkNT nDtypeCons) (pnt nDconstructor) (tokeq BarT)]
                (bindNT nDtypeDecl)),
          (mkNT nDconstructor,
           seql [pnt nUQConstructorName, pnt nTbaseList]
                (bindNT nDconstructor)),
          (mkNT nUQConstructorName, peg_UQConstructorName),
          (mkNT nConstructorName,
           choicel [
             pegf (pnt nUQConstructorName) (bindNT nConstructorName),
             tok (fn t => destLongidT t >>= (fn (str,s) =>
                          assert (s <> "" andalso
                                  isAlpha (strsub s 0) andalso
                                  isUpper (strsub s 0))) = SOME ())
                 (bindNT nConstructorName o mktokLf)]),
          (mkNT nPbase,
           pegf
             (choicel [pnt nV, pnt nConstructorName, tok isInt mktokLf,
                       tok isString mktokLf, tok isCharT mktokLf,
                       pnt nPtuple, tokeq UnderbarT,
                       seql [tokeq LbrackT, try (pnt nPatternList),
                             tokeq RbrackT] I,
                       seql [tokeq OpT, pnt nOpID] I])
             (bindNT nPbase)),
          (mkNT nPapp,
           choicel [seql [pnt nConstructorName, rpt (pnt nPbase) FLAT]
                     (fn pts => if length pts = 1 then
                                  bindNT nPapp (bindNT nPbase pts)
                                else
                                  case pts of
                                    [] => (* can't happen *) []
                                  | [c] => (* can't happen *) []
                                  | _ => ptPapply pts
                     ),
                    pegf (pnt nPbase) (bindNT nPapp)
          ]),
          (mkNT nPcons,
           seql [pnt nPapp,
                 try (seql [tokeq (SymbolT "::"), pnt nPcons] I)]
                (bindNT nPcons)),
          (mkNT nPas,
           seql [try (seql [pnt nV, tokeq AsT] I),
                 pnt nPcons]
                (bindNT nPas)),
          (mkNT nPattern,
           seql [pnt nPas, try (seql [tokeq ColonT, pnt nType] I)]
                (bindNT nPattern)),
          (mkNT nPatternList,
           seql [pnt nPattern,
                 try (seql [tokeq CommaT, pnt nPatternList] I)]
                (bindNT nPatternList)),
          (mkNT nPtuple,
           choicel [seql [tokeq LparT, tokeq RparT] (bindNT nPtuple),
                    seql [tokeq LparT, pnt nPatternList, tokeq RparT]
                         (bindNT nPtuple)]),
          (mkNT nLetDec,
           choicel [seql [tokeq ValT, pnt nPattern, tokeq EqualsT, pnt nE]
                         (bindNT nLetDec),
                    seql [tokeq FunT, pnt nAndFDecls] (bindNT nLetDec),
                    seql [tokeq OpenT, pnt nModPath]
                         (bindNT nLetDec)]),
          (mkNT nLetDecs,
           choicel [seql [pnt nLetDec, pnt nLetDecs] (bindNT nLetDecs),
                    seql [tokeq SemicolonT, pnt nLetDecs] (bindNT nLetDecs),
                    pegf (empty []) (bindNT nLetDecs)]),
          (mkNT nDecl,
           choicel [
             seql [tokeq ValT, pnt nPattern, tokeq EqualsT, pnt nE]
                  (bindNT nDecl),
             seql [tokeq FunT, pnt nAndFDecls] (bindNT nDecl),
             seql [tokeq ExceptionT, pnt nDconstructor] (bindNT nDecl),
             seql [tokeq LocalT, pnt nDecls, tokeq InT, pnt nDecls,
                   tokeq EndT] (bindNT nDecl),
             seql [pnt nTypeDec] (bindNT nDecl),
             seql [pnt nTypeAbbrevDec] (bindNT nDecl),
             seql [tokeq OpenT, pnt nModPath]
                  (bindNT nDecl),
             seql [pnt nStructure] (bindNT nDecl)
           ]),
          (mkNT nTypeAbbrevDec,
           seql [tokeq TypeT, pnt nTypeName, tokeq EqualsT, pnt nType]
                (bindNT nTypeAbbrevDec)),
          (mkNT nDecls,
           choicel [seql [pnt nDecl, pnt nDecls] (bindNT nDecls),
                    seql [tokeq SemicolonT, pnt nDecls] (bindNT nDecls),
                    pegf (empty []) (bindNT nDecls)]),
          (mkNT nOptTypEqn,
           choicel [seql [tokeq EqualsT, pnt nType] (bindNT nOptTypEqn),
                    pegf (empty []) (bindNT nOptTypEqn)]),
          (mkNT nSpecLine,
           choicel [seql [tokeq ValT, pnt nV, tokeq ColonT, pnt nType]
                         (bindNT nSpecLine),
                    seql [tokeq TypeT, pnt nTypeName, pnt nOptTypEqn]
                         (bindNT nSpecLine),
                    seql [tokeq ExceptionT, pnt nDconstructor] (bindNT nSpecLine),
                    pegf (pnt nTypeDec) (bindNT nSpecLine)]),
          (mkNT nSpecLineList,
           choicel [seql [pnt nSpecLine, pnt nSpecLineList]
                         (bindNT nSpecLineList),
                    seql [tokeq SemicolonT, pnt nSpecLineList]
                         (bindNT nSpecLineList),
                    pegf (empty []) (bindNT nSpecLineList)]),
          (mkNT nSignatureValue,
           seql [tokeq SigT, pnt nSpecLineList, tokeq EndT]
                (bindNT nSignatureValue)),
          (mkNT nOptionalSignatureAscription,
           pegf (try (seql [tokeq SealT, pnt nSignatureValue] I))
                (bindNT nOptionalSignatureAscription)),
          (mkNT nStructName, peg_StructName),
          (mkNT nModPath,
           pegf (choicel [pnt nStructName, tok isLongModidT mktokLf])
                (bindNT nModPath)),
          (mkNT nStructure,
           seql [tokeq StructureT, pnt nStructName, pnt nOptionalSignatureAscription,
                 tokeq EqualsT, tokeq StructT, pnt nDecls, tokeq EndT]
                (bindNT nStructure)),
          (mkNT nTopLevelDecs,
           choicel [
             seql [pnt nE, tokeq SemicolonT, pnt nTopLevelDecs]
                  (bindNT nTopLevelDecs),
             seql [pnt nDecl, pnt nNonETopLevelDecs]
                  (bindNT nTopLevelDecs),
             seql [tokeq SemicolonT, pnt nTopLevelDecs]
                  (bindNT nTopLevelDecs),
             pegf (empty []) (bindNT nTopLevelDecs)]),
          (mkNT nNonETopLevelDecs,
           choicel [
             seql [pnt nDecl, pnt nNonETopLevelDecs]
                  (bindNT nNonETopLevelDecs),
             seql [tokeq SemicolonT, pnt nTopLevelDecs]
                  (bindNT nNonETopLevelDecs),
             pegf (empty []) (bindNT nNonETopLevelDecs)])
         ]
}

end
