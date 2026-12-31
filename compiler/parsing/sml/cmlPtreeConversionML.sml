(*
  SML version of the definitions in semantics/cmlPtreeConversionScript.sml.
  The definitions about fixities are omitted, because they are not used by
  the parser.
*)
structure cmlPtreeConversionML =
struct

open hol_preludeML grammarML tokensML tokenUtilsML gramML astML

infix 5 >>=
infix 5 ++

val isAlpha = Char.isAlpha
val isUpper = Char.isUpper

fun to_locs (locationML.Locs (locationML.POSN (r1,c1), locationML.POSN (r2,c2))) =
    Locs ((r1,c1), (r2,c2))
  | to_locs _ = NoLocs

(* The end of the last token in a parse tree. The end recorded in a node is
   unknown if its last child is empty, e.g. at the end of a case expression. *)
fun ptree_end (Lf (_,locationML.Locs (_,r))) = r
  | ptree_end (Nd ((_,locationML.Locs (_,r)),args)) =
    (if r = locationML.UNKNOWNpt then ptree_list_end args else r)
and ptree_list_end [] = locationML.UNKNOWNpt
  | ptree_list_end (pt::pts) =
    let val r = ptree_list_end pts in
      if r = locationML.UNKNOWNpt then ptree_end pt else r end

(* The location of a node with location loc and children args *)
fun node_locs (locationML.Locs (l,r)) args =
    to_locs (locationML.Locs (l,if r = locationML.UNKNOWNpt then ptree_list_end args else r))

(* ----------------------------------------------------------------------
    We'll be using the option monad quite a bit in what follows
   ---------------------------------------------------------------------- *)

fun ifM bM tM eM =
    (bM >>= (fn b =>
      if b then tM else eM))

fun mk_binop a_op a1 a2 =
    if a_op = Short "::" then Con (SOME (Short "::"), [a1, a2])
    else App (Opapp, [App (Opapp, [Ident a_op, a1]), a2])

fun tokcheck pt tok = ((destLf pt >>= destTOK) = SOME tok)

fun ptree_UQTyop (Lf _) = NONE
  | ptree_UQTyop (Nd (nt, args)) =
    if #1 nt <> mkNT nUQTyOp then NONE
    else
      case args of
          [pt] =>
          (destLf pt >>= (fn lf =>
           destTOK lf >>= (fn tk =>
           destSymbolT tk ++ destAlphaT tk)))
        | _ => NONE

fun ptree_TyvarN (Lf _) = NONE
  | ptree_TyvarN (Nd (nt, args)) =
    if #1 nt <> mkNT nTyvarN then NONE
    else
      case args of
          [tyv] => destTyvarPT tyv
        | _ => NONE

fun Long_Short End s = Short s
  | Long_Short (Mod (x, xs)) s = Long (x, Long_Short xs s)

fun ptree_Tyop (Lf _) = NONE
  | ptree_Tyop (Nd (nt, args)) =
    if #1 nt <> mkNT nTyOp then NONE
    else
      case args of
          [pt] =>
          ((destLf pt >>= destTOK >>= destLongidT) >>= (fn (xs,s) =>
           SOME(Long_Short xs s))) ++
          (ptree_UQTyop pt >>= (fn nm =>
           SOME(Short nm)))
        | _ => NONE

fun tokcheckl pts toks =
    case (pts,toks) of
      ([],[]) => true
    | (pt::prest, tok::tokrest) => tokcheck pt tok andalso tokcheckl prest tokrest
    | _ => false

fun ptree_linfix topnt opn elnt pt =
    case pt of
        Lf _ => NONE
      | Nd (nt, args) =>
        if #1 nt = mkNT topnt then
          case args of
              [pt] => (elnt pt >>= (fn e => SOME [e]))
            | [x, op_pt, pt] =>
               (assert(tokcheck op_pt opn) >>= (fn () =>
               ptree_linfix topnt opn elnt x >>= (fn front =>
               elnt pt >>= (fn last =>
               SOME(front @ [last])))))
            | _ => NONE
        else NONE

fun tuplify [] = NONE
  | tuplify [ty] = SOME ty
  | tuplify tys = SOME(Attup tys)

fun ptree_Type nt (Lf _) = NONE
  | ptree_Type nm (Nd (nt, args)) =
     if #1 nt <> mkNT nm then NONE
     else if nm = nType then
       case args of
          [dt] =>
          (ptree_PType dt >>= (fn tys =>
           tuplify tys))
        | [dt,arrowt,rt] =>
              (assert(tokcheck arrowt ArrowT) >>= (fn () =>
               ptree_PType dt >>= (fn dtys =>
               tuplify dtys >>= (fn dty =>
               ptree_Type nType rt >>= (fn rty =>
               SOME(Atfun (dty, rty)))))))
            | _ => NONE
     else if nm = nDType then
       case args of
           [pt] => ptree_Type nTbase pt
         | [dt, opn] =>
                         (ptree_Type nDType dt >>= (fn dty =>
                         ptree_Tyop opn >>= (fn opname =>
                         SOME(Atapp ([dty], opname)))))
         | _ => NONE
     else if nm = nTbase then
       case args of
           [pt] =>
                OPTION_MAP Atvar (destTyvarPT pt) ++
                OPTION_MAP (fn id => Atapp ([], id)) (ptree_Tyop pt)
         | [lpart, t, rpart] =>
              (assert(tokcheck lpart LparT andalso tokcheck rpart RparT) >>= (fn () =>
               ptree_Type nType t))
         | [lpart, tl, rpart, opn] =>
           (assert(tokcheck lpart LparT andalso tokcheck rpart RparT) >>= (fn () =>
             ptree_Typelist2 tl >>= (fn tylist =>
             ptree_Tyop opn >>= (fn opname =>
             SOME(Atapp (tylist, opname))))))
         | _ => NONE
     else NONE

and ptree_Typelist2 ptree =
     case ptree of
       Lf _ => NONE
     | Nd (nt, args) =>
       if #1 nt <> mkNT nTypeList2 then NONE
       else
         case args of
             [dt, commat, tl'] =>
             (assert(tokcheck commat CommaT) >>= (fn () =>
              ptree_Type nType dt >>= (fn ty =>
              ptree_TypeList1 tl' >>= (fn tylist =>
              SOME(ty::tylist)))))
           | _ => NONE

and ptree_TypeList1 ptree =
    case ptree of
        Lf _ => NONE
      | Nd (nt, args) =>
        if #1 nt <> mkNT nTypeList1 then NONE
        else
          case args of
              [dt] =>
              (ptree_Type nType dt >>= (fn ty =>
               SOME([ty])))
            | [dt, commat, tl] =>
              (assert(tokcheck commat CommaT) >>= (fn () =>
               ptree_Type nType dt >>= (fn ty =>
               ptree_TypeList1 tl >>= (fn tl =>
               SOME(ty::tl)))))
            | _ => NONE

and ptree_PType ptree =
     case ptree of
         Lf _ => NONE
       | Nd (nt, args) =>
         if #1 nt <> mkNT nPType then NONE
         else
           case args of
               [dty_pt] =>
               (ptree_Type nDType dty_pt >>= (fn dty =>
                SOME [dty]))
             | [dty_pt, st, pty_pt] =>
               (assert (tokcheck st StarT) >>= (fn () =>
                ptree_Type nDType dty_pt >>= (fn dty =>
                ptree_PType pty_pt >>= (fn ptys =>
                SOME(dty::ptys)))))
             | _ => NONE

fun ptree_TypeName ptree =
    case ptree of
      Lf _ => NONE
    | Nd (nt, args) =>
      if #1 nt = mkNT nTypeName then
        case args of
          [opt] => (ptree_UQTyop opt >>= (fn opn => SOME([], opn)))
        | [sym, opt] => (destTyvarPT sym >>= (fn tyvn =>
                          ptree_UQTyop opt >>= (fn opn =>
                          return ([tyvn], opn))))
        | [lp, tyvl, rp, opt] =>
          (assert (tokcheck lp LparT andalso tokcheck rp RparT) >>= (fn () =>
           ptree_linfix nTyVarList CommaT ptree_TyvarN tyvl >>= (fn tyvnms =>
           ptree_UQTyop opt >>= (fn opn =>
           return(tyvnms, opn)))))
        | _ => NONE
      else NONE

fun ptree_UQConstructorName (Lf _) = NONE
  | ptree_UQConstructorName (Nd (nm, args)) =
    if #1 nm <> mkNT nUQConstructorName then NONE
    else
      case args of
          [pt] => (destLf pt >>= destTOK >>= destAlphaT)
        | _ => NONE

fun ptree_ConstructorName ast =
    case ast of
        Lf _ => NONE
      | Nd (nt, args) =>
        if #1 nt <> mkNT nConstructorName then NONE
        else
          case args of
              [pt] =>
              (ptree_UQConstructorName pt >>= (fn s =>
               SOME (Short s))) ++
              ((destLf pt >>= destTOK >>= destLongidT) >>= (fn (xs,s) =>
               SOME (Long_Short xs s)))
            | _ => NONE

fun detuplify (Attup args) = args
  | detuplify ty = [ty]

fun ptree_PTbase ast =
    case ast of
        Lf _ => fail
      | Nd (nt, args) =>
        if #1 nt = mkNT nPTbase then
          case args of
              [pt] =>
                OPTION_MAP Atvar (destTyvarPT pt) ++
                OPTION_MAP (fn id => Atapp ([], id)) (ptree_Tyop pt)
            | [lpart, t, rpart] =>
              (assert(tokcheck lpart LparT andalso tokcheck rpart RparT) >>= (fn () =>
               ptree_Type nType t))
            | _ => fail
        else fail

fun ptree_TbaseList ast =
    case ast of
        Lf _ => fail
      | Nd (nt, args) =>
        if #1 nt = mkNT nTbaseList then
          case args of
              [] => return []
            | [ptb_pt,rest_pt] =>
               (ptree_PTbase ptb_pt >>= (fn b =>
               ptree_TbaseList rest_pt >>= (fn rest =>
               return (b::rest))))
            | _ => fail
        else fail

fun ptree_Dconstructor ast =
    case ast of
        Lf x => NONE
      | Nd (nt, args) =>
        if #1 nt = mkNT nDconstructor then
          case args of
              [] => NONE
            | t::ts =>
              (ptree_UQConstructorName t >>= (fn cname =>
                (case ts of
                               [blist] =>
                               (ptree_TbaseList blist >>= (fn args =>
                                return args))
                             | _ => NONE) >>= (fn types =>
                SOME(cname, types))))
        else NONE

fun ptree_DtypeDecl pt =
    case pt of
        Lf _ => NONE
      | Nd (nt, args) =>
        if #1 nt = mkNT nDtypeDecl then
          case args of
              [tynm_pt, eqt, dtc_pt] =>
               (assert(tokcheck eqt EqualsT) >>= (fn () =>
               ptree_TypeName tynm_pt >>= (fn tynm =>
               ptree_linfix nDtypeCons BarT ptree_Dconstructor dtc_pt >>= (fn dtc =>
               SOME(#1 tynm,#2 tynm,dtc)))))
            | _ => NONE
        else NONE

fun ptree_TypeDec ptree =
    case ptree of
      Lf _ => NONE
    | Nd (nt, args) =>
      if #1 nt = mkNT nTypeDec then
        case args of
            [datatype_pt, pt] =>
             (assert(tokcheck datatype_pt DatatypeT) >>= (fn () =>
             ptree_linfix nDtypeDecls AndT ptree_DtypeDecl pt))
          | _ => NONE
      else NONE

fun ptree_TypeAbbrevDec ptree =
    case ptree of
      Lf _ => NONE
    | Nd (nt, args) =>
      if #1 nt = mkNT nTypeAbbrevDec then
        case args of
          [typetok, tynm , eqtok , typ_pt] =>
           (assert(tokcheck typetok TypeT andalso tokcheck eqtok EqualsT) >>= (fn () =>
           ptree_TypeName tynm >>= (fn (vars, nm) =>
           ptree_Type nType typ_pt >>= (fn typ =>
           SOME(Dtabbrev (node_locs (#2 nt) args, vars, nm, typ))))))
        | _ => NONE
      else NONE

fun singleSymP P [pt] = ((destLf pt >>= destTOK >>= destSymbolT) >>= (fn s =>
                       assert (P s) >>= (fn () =>
                       return (Short s))))
  | singleSymP _ _ = NONE

fun ptree_Op (Lf _) = NONE
  | ptree_Op (Nd (nt, subs)) =
    if #1 nt = mkNT nMultOps then
      if tokcheckl subs [StarT] then SOME (Short "*")
      else if tokcheckl subs [AlphaT "mod"] then SOME (Short "mod")
      else if tokcheckl subs [AlphaT "div"] then SOME (Short "div")
      else singleSymP (validMultSym o explode) subs
    else if #1 nt = mkNT nAddOps then singleSymP (validAddSym o explode) subs
    else if #1 nt = mkNT nListOps then singleSymP (validListSym o explode) subs
    else if #1 nt = mkNT nRelOps then
      singleSymP (validRelSym o explode) subs ++
      (assert(tokcheckl subs [EqualsT]) >>= (fn () => return(Short "=")))
    else if #1 nt = mkNT nCompOps then
      if tokcheckl subs [SymbolT ":="] then SOME (Short ":=")
      else if tokcheckl subs [AlphaT "o"] then SOME (Short "o")
      else NONE
    else NONE

fun ptree_V (Lf _) = NONE
  | ptree_V (Nd (nt, subs)) =
       (assert (#1 nt = mkNT nV) >>= (fn () =>
        case subs of
            [pt] => (destLf pt >>= destTOK >>= (fn t =>
                      destAlphaT t ++ destSymbolT t))
          | _ => NONE))

fun ptree_FQV (Lf _) = NONE
  | ptree_FQV (Nd (nt, args)) =
    if #1 nt <> mkNT nFQV then NONE
    else
      case args of
          [pt] => OPTION_MAP Short (ptree_V pt) ++
                  ((destLf pt >>= destTOK >>= destLongidT) >>= (fn (xs,s) =>
                   SOME(Long_Short xs s)))
        | _ => NONE

fun isSymbolicConstructor s =
    return (s = explode "::")

fun isConstructor s =
    (ifM (isSymbolicConstructor s)
        (return true)
        (return (case oHD s of NONE => false | SOME c => isAlpha c andalso isUpper c)))

(* third clause below will lead to a failure when the environment is
   consulted to reveal that the long-id given does not correspond to a
   constructor.  We do this rather than fail to make the "totality" theorem
   work *)
fun EtoPat (Con (x, args)) = if null args then SOME (Pcon (x, [])) else NONE
  | EtoPat (Ident (Short n)) = SOME (Pvar n)
  | EtoPat (Ident (Long (str, n))) = SOME (Pcon (SOME (Long (str, n)), []))
  | EtoPat _ = NONE

fun ptree_OpID (Lf _) = NONE
  | ptree_OpID (Nd (nt, subs)) =
    if #1 nt <> mkNT nOpID then NONE
    else
      case subs of
          [Lf (TOK tk, _)] =>
          (destAlphaT tk >>= (fn s =>
             ifM (isConstructor (explode s))
                  (return (Con (SOME (Short s), [])))
                  (return (Ident (Short s))))) ++
          (destSymbolT tk >>= (fn s =>
             ifM (isSymbolicConstructor (explode s))
                  (return (Con (SOME (Short s), [])))
                  (return (Ident (Short s))))) ++
          (destLongidT tk >>= (fn (path,s) =>
             ifM (isConstructor (explode s))
                  (return (Con (SOME (Long_Short path s), [])))
                  (return (Ident (Long_Short path s))))) ++
          (if tk = StarT then
             ifM (isSymbolicConstructor (explode "*"))
                 (return (Con (SOME (Short "*"), [])))
                 (return (Ident (Short "*")))
           else if tk = EqualsT then return (Ident (Short "="))
           else NONE)
        | _ => NONE

fun Papply pat arg =
    case pat of
      Pcon (cn, args) => Pcon (cn, args @ [arg])
    | _ => pat

fun maybe_handleRef (Pcon (SOME (Short "Ref"), [pat])) = Pref pat
  | maybe_handleRef p = p

fun ptree_Pattern nt (Lf _) = NONE
  | ptree_Pattern nt (Nd (nm, args)) =
    if mkNT nt <> #1 nm then NONE
    else if #1 nm = mkNT nPbase then
      case args of
          [vic] =>
          ptree_Pattern nPtuple vic ++
          (ptree_ConstructorName vic >>= (fn cname =>
            SOME(Pcon (SOME cname, [])))) ++
          (ptree_V vic >>= (fn vname => SOME(Pvar vname))) ++
          (destLf vic >>= (fn lf =>
           destTOK lf >>= (fn t =>
           ((destIntT t >>= (fn i => return (Plit (IntLit i)))) ++
             (destStringT t >>= (fn s => return (Plit (StrLit s)))) ++
             (destCharT t >>= (fn c => return (Plit (Char c)))))))) ++
          (assert(tokcheck vic UnderbarT) >>= (fn () => return Pany))
        | [lb, rb] =>
          if tokcheckl args [LbrackT, RbrackT] then
            SOME(Pcon (SOME (Short "[]"), []))
          else if tokcheckl [lb] [OpT] then
            (ptree_OpID rb >>= (fn e => EtoPat e))
          else NONE
        | [lb, plistpt, rb] =>
          (assert (tokcheckl [lb,rb] [LbrackT, RbrackT]) >>= (fn () =>
           ptree_Plist plistpt >>= (fn plist =>
           SOME (FOLDR (fn p => fn a => Pcon (SOME (Short "::"), [p, a]))
                        (Pcon (SOME (Short "[]"), []))
                        plist))))
        | _ => NONE
    else if #1 nm = mkNT nPConApp then
      case args of
        [cn] =>
        (ptree_ConstructorName cn >>= (fn cname =>
         return (Pcon (SOME cname, []))))
      | [capp_pt, base_pt] =>
        (ptree_Pattern nPConApp capp_pt >>= (fn capp =>
         ptree_Pattern nPbase base_pt >>= (fn base =>
         return (Papply capp base))))
      | _ => fail
    else if #1 nm = mkNT nPapp then
      case args of
          [pb] => ptree_Pattern nPbase pb
        | [capp_pt, ppt] =>
          (ptree_Pattern nPConApp capp_pt >>= (fn capp =>
           ptree_Pattern nPbase ppt >>= (fn b =>
           return (maybe_handleRef (Papply capp b)))))
        | _ => NONE
    else if #1 nm = mkNT nPcons then
      case args of
          [papt] => ptree_Pattern nPapp papt
        | [papt, cons_t, pcons_pt] =>
          (assert (tokcheck cons_t (SymbolT "::")) >>= (fn () =>
           ptree_Pattern nPapp papt >>= (fn pa =>
           ptree_Pattern nPcons pcons_pt >>= (fn patt =>
           SOME(Pcon (SOME (Short "::"), [pa, patt]))))))
        | _ => NONE
    else if #1 nm = mkNT nPas then
      case args of
          [papt] => ptree_Pattern nPcons papt
        | [vt, as_t, papt] =>
          (assert (tokcheck as_t AsT) >>= (fn () =>
           ptree_Pattern nPcons papt >>= (fn pa =>
           ptree_V vt >>= (fn vtt =>
           SOME(Pas (pa, vtt))))))
        | _ => fail
    else if #1 nm = mkNT nPattern then
      case args of
          [pas] => ptree_Pattern nPas pas
        | [pas_pt, colon_t, type_pt] =>
          (assert (tokcheck colon_t ColonT) >>= (fn () =>
           ptree_Pattern nPas pas_pt >>= (fn pc =>
           ptree_Type nType type_pt >>= (fn ty =>
           return (Ptannot (pc, ty))))))
        | _ => fail
    else if #1 nm = mkNT nPtuple then
      case args of
          [lp, rp] => (assert (tokcheckl [lp,rp] [LparT, RparT]) >>= (fn () =>
                        return (Pcon (NONE, []))))
        | [lp, pl_pt, rp] =>
          (assert (tokcheckl [lp,rp] [LparT, RparT]) >>= (fn () =>
           ptree_Plist pl_pt >>= (fn pl =>
           case pl of
                [] => NONE
              | [p] => SOME p
              | _ => SOME (Pcon (NONE, pl)))))
        | _ => NONE
    else NONE

and ptree_Plist (Lf _) = NONE
  | ptree_Plist (Nd (nm, args)) =
     if #1 nm <> mkNT nPatternList then NONE
     else
       case args of
           [p_pt] =>
           (ptree_Pattern nPattern p_pt >>= (fn p =>
            SOME [p]))
         | [p, ct, pl] =>
           (assert (tokcheck ct CommaT) >>= (fn () =>
            ptree_Pattern nPattern p >>= (fn hdpat =>
            ptree_Plist pl >>= (fn tlpats =>
            SOME(hdpat::tlpats)))))
         | _ => NONE

fun ptree_PbaseList1 (Lf _) = NONE
  | ptree_PbaseList1 (Nd (nm, args)) =
     if #1 nm <> mkNT nPbaseList1 then NONE
     else
       case args of
           [p_pt] => lift (fn p => [p]) (ptree_Pattern nPbase p_pt)
         | [p_pt, pl_pt] =>
               lift2 (fn p => fn ps => p::ps)
                     (ptree_Pattern nPbase p_pt)
                     (ptree_PbaseList1 pl_pt)
         | _ => NONE

fun Eseq_encode [] = NONE
  | Eseq_encode [e] = SOME e
  | Eseq_encode (e::es) =
   (Eseq_encode es >>= (fn body =>
    SOME(Let (NONE, e, body))))

fun dest_Conk (Con (x, y)) k v = k x y
  | dest_Conk _ k v = v

fun destFFIop (FFI s) = SOME s
  | destFFIop _ = NONE

fun strip_loc_expr (Lannot (e, l)) =
    (case (strip_loc_expr e) of
      (e0, _) => (e0, SOME l))
  | strip_loc_expr e = (e, NONE)

fun merge_locsopt (SOME (Locs (l1, _))) (SOME (Locs (_, l2))) = SOME (Locs (l1, l2))
  | merge_locsopt _ _ = NONE

fun optLannot NONE e = e
  | optLannot (SOME l) e = Lannot (e, l)

fun mkAst_App a1 a2 =
    let val (a10, loc1) = strip_loc_expr a1
    in
      dest_Conk a10
        (fn nm_opt => fn args =>
          if nm_opt = SOME (Short "Ref") andalso null args then App (Opref, [a2])
          else
            let val (a2', loc2) = strip_loc_expr a2
            in
              optLannot (merge_locsopt loc1 loc2) (Con (nm_opt, args @ [a2'])) end)
        (case a10 of
           App (opn, args) =>
             (case (destFFIop opn) of
                NONE => App (Opapp, [a1,a2])
              | SOME s => App (opn, args @ [a2]))
         | _ => App (Opapp, [a1,a2])) end

fun dePat (Pvar v) b = (v, b)
  | dePat p b = ("", Mat (Ident (Short ""), [(p, NONE, b)]))

fun mkFun p b = Fun (dePat p b)

fun ptree_Eliteral (Lf _) = NONE
  | ptree_Eliteral (Nd (nt, subs)) =
    (assert (length subs = 1 andalso #1 nt = mkNT nEliteral) >>= (fn () =>
     destLf (hd subs) >>= (fn lf =>
     destTOK lf >>= (fn t =>
     ((destIntT t >>= (fn i => return (Lit (IntLit i)))) ++
       (destCharT t >>= (fn c => return (Lit (Char c)))) ++
       (destStringT t >>= (fn s => return (Lit (StrLit s)))) ++
       (destWordT t >>= (fn n => return (Lit (Word64 (n2w n))))) ++
       (destDoubleT t >>= (fn w => return (Lit (Float64 w)))) ++
       (destFFIT t >>= (fn s => return (App (FFI s, [])))))))))

fun bind_loc (Lannot (e, l)) l' = Lannot (e, l)
  | bind_loc e l = Lannot (e, l)

fun letFromPat p rhs body =
    case p of
      Pany => Let (NONE, rhs, body)
    | Pvar v => Let (SOME v, rhs, body)
    | _ => Mat (rhs, [(p,NONE,body)])

fun ptree_StructName (Lf _) = NONE
  | ptree_StructName (Nd (nm, args)) =
    if #1 nm <> mkNT nStructName then NONE
    else
      case args of
          [pt] => (destLf pt >>= destTOK >>= destAlphaT)
        | _ => NONE

fun path_to_mods End = []
  | path_to_mods (Mod (mn, path)) = mn::path_to_mods path

fun ptree_ModPath (Lf _) = NONE
  | ptree_ModPath (Nd (nm, args)) =
    if #1 nm <> mkNT nModPath then NONE
    else
      case args of
        [pt] =>
          OPTION_MAP (fn mn => [mn]) (ptree_StructName pt) ++
          ((destLf pt >>= destTOK) >>= (fn tk =>
           destLongidT tk >>= (fn (path,mn) =>
           return (path_to_mods path @ [mn]))))
      | _ => NONE

(* Local declarations scope over the declarations and body to their right. *)
datatype let_dec = LetVal of pat * exp
                 | LetFun of (varN * (varN * exp)) list
                 | LetOpen of locs * modN list

fun let_dec_exp (LetVal (p, rhs)) body = letFromPat p rhs body
  | let_dec_exp (LetFun funs) body = Letrec (funs, body)
  | let_dec_exp (LetOpen (locs, path)) body = Lannot (Open (path, body), locs)

fun ptree_Expr ent (Lf _) = NONE
  | ptree_Expr ent (Nd ((nt,loc), subs)) =
  ((if mkNT ent = nt then
      if nt = mkNT nEbase then
        case subs of
            [lpart, pt, rpart] =>
              if tokcheck lpart LparT then
                (assert (tokcheck rpart RparT) >>= (fn () =>
                 ptree_Eseq pt >>= (fn eseq =>
                 Eseq_encode eseq)))
              else
                (assert(tokcheckl [lpart,rpart][LbrackT, RbrackT]) >>= (fn () =>
                 ptree_Exprlist nElist1 pt >>= (fn elist =>
                 SOME(FOLDR (fn e => fn acc => Con (SOME (Short "::"), [e, acc]))
                             (Con (SOME (Short "[]"), []))
                         elist))))
          | [single] =>
              ptree_Eliteral single ++
              (ptree_FQV single >>= (fn s =>
               SOME (Ident s))) ++
              (ptree_ConstructorName single >>= (fn cname =>
                SOME (Con (SOME cname, [])))) ++
              ptree_Expr nEtuple single
          | [lp,rp] => if tokcheckl [lp,rp][LparT,RparT] then
                         SOME (Con (NONE, []))
                       else if tokcheckl [lp,rp] [LbrackT, RbrackT] then
                         SOME (Con (SOME (Short "[]"), []))
                       else if tokcheck lp OpT then
                         ptree_OpID rp
                       else
                         NONE
          | [lett,letdecs_pt,intok,ept,endt] =>
            (assert(tokcheckl [lett, intok, endt] [LetT, InT, EndT]) >>= (fn () =>
             ptree_LetDecs letdecs_pt >>= (fn letdecs =>
             ptree_Eseq ept >>= (fn eseq =>
             Eseq_encode eseq >>= (fn e =>
             SOME (FOLDR let_dec_exp e letdecs))))))
          | _ => NONE
      else if nt = mkNT nEapp then
        case subs of
            [t1, t2] =>
                         (ptree_Expr nEapp t1 >>= (fn a1 =>
                         ptree_Expr nEbase t2 >>= (fn a2 =>
                         SOME(mkAst_App a1 a2))))
          | [t] => ptree_Expr nEbase t
          | _ => NONE
      else if nt = mkNT nEtuple then
        case subs of
            [lpart, el2, rpart] =>
            (assert (tokcheckl [lpart, rpart] [LparT, RparT]) >>= (fn () =>
             ptree_Exprlist nElist2 el2 >>= (fn es =>
             SOME(Con (NONE, es)))))
          | _ => NONE
      else if nt = mkNT nEmult then
        case subs of
          [t1, opt, t2] =>
           (ptree_Expr nEmult t1 >>= (fn a1 =>
           ptree_Op opt >>= (fn a_op =>
           ptree_Expr nEapp t2 >>= (fn a2 =>
           return(mk_binop a_op a1 a2)))))
        | [t] => ptree_Expr nEapp t
        | _ => NONE
      else if nt = mkNT nEadd then
        case subs of
            [t1,opt,t2] =>
             (ptree_Expr nEadd t1 >>= (fn a1 =>
             ptree_Op opt >>= (fn a_op =>
             ptree_Expr nEmult t2 >>= (fn a2 =>
             return (mk_binop a_op a1 a2)))))
          | [t] => ptree_Expr nEmult t
          | _ => NONE
      else if nt = mkNT nElistop then
        case subs of
            [t1,opt,t2] =>
             (ptree_Expr nEadd t1 >>= (fn a1 =>
             ptree_Op opt >>= (fn a_op =>
             ptree_Expr nElistop t2 >>= (fn a2 =>
             return (mk_binop a_op a1 a2)))))
          | [t] => ptree_Expr nEadd t
          | _ => NONE
      else if nt = mkNT nErel then
        case subs of
            [t1,opt,t2] =>
             (ptree_Expr nErel t1 >>= (fn a1 =>
             ptree_Op opt >>= (fn a_op =>
             ptree_Expr nElistop t2 >>= (fn a2 =>
             return (mk_binop a_op a1 a2)))))
          | [t] => ptree_Expr nElistop t
          | _ => NONE
      else if nt = mkNT nEcomp then
        case subs of
            [t1,opt,t2] =>
             (ptree_Expr nEcomp t1 >>= (fn a1 =>
             ptree_Op opt >>= (fn a_op =>
             ptree_Expr nErel t2 >>= (fn a2 =>
             return (mk_binop a_op a1 a2)))))
          | [t] => ptree_Expr nErel t
          | _ => NONE
      else if nt = mkNT nEbefore then
        case subs of
          [t1,opt,t2] =>
           (assert(tokcheck opt (AlphaT "before")) >>= (fn () =>
           ptree_Expr nEbefore t1 >>= (fn a1 =>
           ptree_Expr nEcomp t2 >>= (fn a2 =>
           return (mk_binop (Short "before") a1 a2)))))
        | [t] => ptree_Expr nEcomp t
        | _ => NONE
      else if nt = mkNT nEtyped then
        case subs of
          [e_pt, colon, ty_pt] =>
           (assert(tokcheck colon ColonT) >>= (fn () =>
           ptree_Expr nEbefore e_pt >>= (fn e =>
           ptree_Type nType ty_pt >>= (fn ty =>
           return (Tannot (e, ty))))))
        | [t] => ptree_Expr nEbefore t
        | _ => NONE
      else if nt = mkNT nElogicAND then
        case subs of
            [t1,andt,t2] =>
             (assert(tokcheck andt AndalsoT) >>= (fn () =>
             ptree_Expr nElogicAND t1 >>= (fn a1 =>
             ptree_Expr nEtyped t2 >>= (fn a2 =>
             SOME(Log (Andalso, a1, a2))))))
          | [t] => ptree_Expr nEtyped t
          | _ => NONE
      else if nt = mkNT nElogicOR then
        case subs of
            [t1,ort,t2] =>
             (assert(tokcheck ort OrelseT) >>= (fn () =>
             ptree_Expr nElogicOR t1 >>= (fn a1 =>
             ptree_Expr nElogicAND t2 >>= (fn a2 =>
             SOME (Log (Orelse, a1, a2))))))
          | [t] => ptree_Expr nElogicAND t
          | _ => NONE
      else if nt = mkNT nEhandle then
        case subs of
            [pt] => ptree_Expr nElogicOR pt
          | [e1pt, handlet, ent] =>
            (assert(tokcheck handlet HandleT) >>= (fn () =>
             ptree_Expr nElogicOR e1pt >>= (fn e =>
             ptree_PEs ent >>= (fn pes =>
             SOME(Handle (e, pes))))))
          | _ => NONE
      else if nt = mkNT nE then
        case subs of
            [t] => ptree_Expr nEhandle t
          | [raiset, ept] =>
            (assert(tokcheck raiset RaiseT) >>= (fn () =>
             ptree_Expr nE ept >>= (fn e =>
             SOME(Raise e))))
          | [fnt, pnt, arrowt, ent] =>
            (assert (tokcheckl [fnt, arrowt] [FnT, DarrowT]) >>= (fn () =>
             ptree_Pattern nPattern pnt >>= (fn p =>
             ptree_Expr nE ent >>= (fn e =>
             SOME(mkFun p e))))) ++
             (assert (tokcheckl [fnt, arrowt] [CaseT, OfT]) >>= (fn () =>
             ptree_Expr nE pnt >>= (fn e =>
             ptree_PEs ent >>= (fn pes =>
             SOME(Mat (e, pes))))))
          | [ift,g,thent,te,elset,ee] =>
             (assert(tokcheckl [ift,thent,elset] [IfT, ThenT, ElseT]) >>= (fn () =>
             ptree_Expr nE g >>= (fn a1 =>
             ptree_Expr nE te >>= (fn a2 =>
             ptree_Expr nE ee >>= (fn a3 =>
             SOME(If (a1, a2, a3)))))))
          | _ => NONE
      else NONE
    else NONE) >>= (fn e =>
   SOME(bind_loc e (node_locs loc subs))))

and ptree_Exprlist nm ast =
     case ast of
         Lf _ => NONE
       | Nd ((nt,_), subs) =>
         if nt = mkNT nElist1 then
           case subs of
               [sing] => (ptree_Expr nE sing >>= (fn e => SOME [e]))
             | [e,ct,el1] =>
               (assert(tokcheck ct CommaT) >>= (fn () =>
                ptree_Expr nE e >>= (fn front =>
                ptree_Exprlist nElist1 el1 >>= (fn back =>
                SOME(front::back)))))
             | _ => NONE
         else if nt = mkNT nElist2 then
           case subs of
               [e,ct,el1] =>
               (assert(tokcheck ct CommaT) >>= (fn () =>
                ptree_Expr nE e >>= (fn front =>
                ptree_Exprlist nElist1 el1 >>= (fn back =>
                SOME(front::back)))))
             | _ => NONE
         else NONE

and ptree_AndFDecls ast =
    (case ast of
        Lf _ => NONE
      | Nd ((nt,_), subs) =>
        if nt = mkNT nAndFDecls then
          case subs of
              [single] => (ptree_FDecl single >>= (fn fdec => SOME ([fdec])))
            | [fdecspt,andt,fdecpt] =>
              (assert(tokcheck andt AndT) >>= (fn () =>
               ptree_AndFDecls fdecspt >>= (fn fdecs =>
               ptree_FDecl fdecpt >>= (fn fdec =>
               SOME(fdecs @ [fdec])))))
            | _ => NONE
        else NONE)

and ptree_FDecl ast =
    case ast of
        Lf _ => NONE
      | Nd ((nt,_), subs) =>
        if nt = mkNT nFDecl then
          case subs of
              [fname_pt, pats_pt, eqt, body_pt] =>
              (assert(tokcheck eqt EqualsT) >>= (fn () =>
               ptree_V fname_pt >>= (fn fname =>
               ptree_PbaseList1 pats_pt >>= (fn ps =>
               oHD ps >>= (fn p1 =>
               ptree_Expr nE body_pt >>= (fn body0 =>
               SOME(fname,dePat p1 (FOLDR mkFun body0 (tl ps)))))))))
          | [fname_pt, pats_pt, colont, typept, eqt, body_pt] =>
              (assert(tokcheckl [colont, eqt] [ColonT, EqualsT]) >>= (fn () =>
               ptree_V fname_pt >>= (fn fname =>
               ptree_PbaseList1 pats_pt >>= (fn ps =>
               oHD ps >>= (fn p1 =>
               ptree_Expr nE body_pt >>= (fn body0 =>
               ptree_Type nType typept >>= (fn ty =>
               SOME(fname,dePat p1 (FOLDR mkFun (Tannot (body0, ty)) (tl ps))))))))))
          | _ => NONE
        else NONE

and ptree_LetDecs ptree =
    case ptree of
        Lf _ => NONE
      | Nd ((nt,_), args) =>
        if nt <> mkNT nLetDecs then NONE
        else
          case args of
              [] => SOME []
            | [ld_pt, lds_pt] =>
              if tokcheck ld_pt SemicolonT then ptree_LetDecs lds_pt
              else
                (ptree_LetDec ld_pt >>= (fn ld =>
                 ptree_LetDecs lds_pt >>= (fn lds =>
                 SOME (ld::lds))))
            | _ => NONE

and ptree_LetDec ptree =
    case ptree of
        Lf _ => NONE
      | Nd ((nt,locs), args) =>
        if nt <> mkNT nLetDec then NONE
        else
          case args of
              [funtok, andfdecls_pt] =>
              (assert (tokcheck funtok FunT) >>= (fn () =>
               ptree_AndFDecls andfdecls_pt >>= (fn fds =>
               SOME (LetFun fds)))) ++
              (assert (tokcheck funtok OpenT) >>= (fn () =>
               ptree_ModPath andfdecls_pt >>= (fn path =>
               SOME (LetOpen (to_locs locs, path)))))
            | [valtok, p_pt, eqtok, e_pt] =>
              (assert(tokcheckl [valtok,eqtok] [ValT, EqualsT]) >>= (fn () =>
               ptree_Pattern nPattern p_pt >>= (fn p =>
               ptree_Expr nE e_pt >>= (fn e =>
               SOME (LetVal (p, e))))))
            | _ => NONE

and ptree_PEs (Lf _) = NONE
  | ptree_PEs (Nd ((nt,_), args)) =
    if nt <> mkNT nPEs then NONE
    else
      case args of
          [pattern_pt, arrow_pt, pe_pt] =>
          (assert(tokcheck arrow_pt DarrowT) >>= (fn () =>
           ptree_Pattern nPattern pattern_pt >>= (fn pat =>
           ptree_PE pe_pt >>= (fn (e, pes) =>
           SOME((pat,NONE,e)::pes)))))
        | _ => NONE

and ptree_PE (Lf _) = NONE
  | ptree_PE (Nd ((nt,_), args)) =
     if nt <> mkNT nPE then NONE
     else
       case args of
           [eorraise_pt, pesfx_pt] =>
           (assert (tokcheck eorraise_pt RaiseT) >>= (fn () =>
            ptree_PE pesfx_pt >>= (fn (e, pes) =>
            SOME (Raise e, pes)))) ++
           (ptree_Expr nElogicOR eorraise_pt >>= (fn e =>
            ptree_PEsfx pesfx_pt >>= (fn (handlep, pes) =>
            SOME (if handlep then (Handle (e, pes), [])
                   else (e, pes)))))
         | [fncase_tok, epat_pt, arrowof_tok, last_pt] =>
           (assert (tokcheckl [fncase_tok, arrowof_tok] [FnT, DarrowT]) >>= (fn () =>
            ptree_Pattern nPattern epat_pt >>= (fn pat =>
            ptree_Expr nE last_pt >>= (fn e =>
            SOME (mkFun pat e, []))))) ++
           (assert (tokcheckl [fncase_tok, arrowof_tok] [CaseT, OfT]) >>= (fn () =>
            ptree_Expr nE epat_pt >>= (fn e =>
            ptree_PEs last_pt >>= (fn pes =>
            SOME (Mat (e, pes), [])))))
         | [iftok, ge_pt, thentok, then_pt, elsetok, else_pt] =>
           (assert (tokcheckl [iftok, thentok, elsetok] [IfT, ThenT, ElseT]) >>= (fn () =>
            ptree_Expr nE ge_pt >>= (fn ge =>
            ptree_Expr nE then_pt >>= (fn te =>
            ptree_PE else_pt >>= (fn (ee,rest) =>
            SOME (If (ge, te, ee), rest))))))
         | _ => NONE

and ptree_PEsfx (Lf _) = NONE
  | ptree_PEsfx (Nd ((nt,_), args)) =
     if nt <> mkNT nPEsfx then NONE
     else
       case args of
           [] => SOME (false, [])
         | [handlebar_tok, pes_pt] =>
           (assert (tokcheck handlebar_tok HandleT) >>= (fn () =>
            ptree_PEs pes_pt >>= (fn pes =>
            SOME (true, pes)))) ++
           (assert (tokcheck handlebar_tok BarT) >>= (fn () =>
            ptree_PEs pes_pt >>= (fn pes =>
            SOME (false, pes))))
         | _ => NONE

and ptree_Eseq (Lf _) = NONE
  | ptree_Eseq (Nd ((nt,_), args)) =
    if nt <> mkNT nEseq then NONE
    else
      case args of
          [single] =>
          (ptree_Expr nE single >>= (fn e =>
           SOME[e]))
        | [e_pt, semi, seq_pt] =>
          (assert(tokcheck semi SemicolonT) >>= (fn () =>
           ptree_Expr nE e_pt >>= (fn e =>
           ptree_Eseq seq_pt >>= (fn seq =>
           SOME(e::seq)))))
        | _ => NONE

fun ptree_OptTypEqn (Lf _) = NONE
  | ptree_OptTypEqn (Nd (nt, args)) =
    if #1 nt <> mkNT nOptTypEqn then NONE
    else
      case args of
          [] => SOME NONE
        | [eqtok, typ_pt] =>
          (assert (tokcheck eqtok EqualsT) >>= (fn () =>
           ptree_Type nType typ_pt >>= (fn typ =>
           SOME (SOME typ))))
        | _ => NONE

fun ptree_SpecLine (Lf _) = NONE
  | ptree_SpecLine (Nd (nt, args)) =
    if #1 nt <> mkNT nSpecLine then NONE
    else
      case args of
          [td_pt] =>
          (ptree_TypeDec td_pt >>= (fn td =>
           SOME () (* (Stype td) *)))
        | [exntok, dcon_pt] =>
          (assert (tokcheck exntok ExceptionT) >>= (fn () =>
           ptree_Dconstructor dcon_pt >>= (fn (nm,tys) =>
           SOME() (* (Sexn nm tys) *))))
        | [typetok, tynm_pt, opteqn_pt] =>
          (assert(tokcheck typetok TypeT) >>= (fn () =>
           ptree_TypeName tynm_pt >>= (fn (vs,nm) =>
           ptree_OptTypEqn opteqn_pt >>= (fn opteqn =>
           SOME() (* (case opteqn of
                     NONE => Stype_opq vs nm
                   | SOME ty => Stabbrev vs nm ty) *)))))
        | [valtok, vname_pt, coltok, type_pt] =>
          (assert(tokcheckl [valtok,coltok] [ValT, ColonT]) >>= (fn () =>
           ptree_V vname_pt >>= (fn vname =>
           ptree_Type nType type_pt >>= (fn ty =>
           SOME() (* (SDefinition vname ty)*)))))
        | _ => NONE

fun ptree_SpeclineList (Lf _) = NONE
  | ptree_SpeclineList (Nd (nt, args)) =
    if #1 nt <> mkNT nSpecLineList then NONE
    else
      case args of
          [] => SOME () (* [] *)
        | [sl_pt, sll_pt] =>
          if tokcheck sl_pt SemicolonT then ptree_SpeclineList sll_pt
          else
            (ptree_SpecLine sl_pt >>= (fn sl =>
             ptree_SpeclineList sll_pt >>= (fn sll =>
             SOME () (* (sl::sll) *))))
        | _ => NONE

fun ptree_SignatureValue (Lf _) = NONE
  | ptree_SignatureValue (Nd (nt, args)) =
    if #1 nt <> mkNT nSignatureValue then NONE
    else
      case args of
          [sigtok, sll_pt, endtok] =>
          (assert(tokcheckl [sigtok, endtok] [SigT, EndT]) >>= (fn () =>
           ptree_SpeclineList sll_pt))
        | _ => NONE

fun ptree_Decl pt =
    case pt of
       Lf _ => NONE
     | Nd ((nt,locs), args) =>
       if nt <> mkNT nDecl then NONE
       else
         case args of
             [dt] =>
             (ptree_TypeDec dt >>= (fn tydec =>
              SOME (Dtype (node_locs locs args, tydec)))) ++
             ptree_TypeAbbrevDec dt ++ ptree_Structure dt
           | [funtok, fdecls] =>
             (assert(tokcheck funtok FunT) >>= (fn () =>
              ptree_AndFDecls fdecls >>= (fn fdecs =>
              SOME (Dletrec (node_locs locs args, fdecs))))) ++
             (assert (tokcheck funtok ExceptionT) >>= (fn () =>
              ptree_Dconstructor fdecls >>= (fn (enm, etys) =>
              SOME (Dexn (node_locs locs args, enm, etys))))) ++
             (assert (tokcheck funtok OpenT) >>= (fn () =>
              ptree_ModPath fdecls >>= (fn path =>
              SOME (Dopen (to_locs locs, path)))))
           | [valtok, patpt, eqtok, ept] =>
             (assert (tokcheckl [valtok, eqtok] [ValT, EqualsT]) >>= (fn () =>
              ptree_Pattern nPattern patpt >>= (fn pat =>
              ptree_Expr nE ept >>= (fn e =>
              SOME (Dlet (node_locs locs args, pat, e))))))
           | [localtok, decls1_pt, intok, decls2_pt, endtok] =>
             (assert (tokcheckl [localtok, intok, endtok] [LocalT, InT, EndT]) >>= (fn () =>
              ptree_Decls decls1_pt >>= (fn decls1 =>
              ptree_Decls decls2_pt >>= (fn decls2 =>
              return (Dlocal (decls1, decls2))))))
           | _ => NONE

and ptree_Decls (Lf _) = NONE
  | ptree_Decls (Nd ((nt,_), args)) =
    if nt <> mkNT nDecls then NONE
    else
      case args of
          [] => SOME []
        | [d_pt, ds_pt] =>
          if tokcheck d_pt SemicolonT then ptree_Decls ds_pt
          else
            (ptree_Decl d_pt >>= (fn d =>
             ptree_Decls ds_pt >>= (fn ds =>
             SOME(d::ds))))
        | _ => NONE

and ptree_Structure (Lf _) = NONE
  | ptree_Structure (Nd (nt, args)) =
    if #1 nt <> mkNT nStructure then NONE
    else
      case args of
          [structuretok, sname_pt, asc_opt, eqtok, structtok, ds_pt, endtok] =>
          (assert(tokcheckl [structtok, structuretok, eqtok,   endtok]
                             [StructT,   StructureT,   EqualsT, EndT]) >>= (fn () =>
           ptree_StructName sname_pt >>= (fn sname =>
           (case asc_opt of
                       Lf _ => NONE
                     | Nd (nt, args) =>
                         if #1 nt <> mkNT nOptionalSignatureAscription then
                           NONE
                         else
                           case args of
                               [] => SOME NONE
                             | [sealtok, sig_pt] =>
                               (assert(tokcheck sealtok SealT) >>= (fn () =>
                                ptree_SignatureValue sig_pt >>= (fn sigv =>
                                SOME (SOME sigv))))
                             | _ => NONE) >>= (fn asc =>
           ptree_Decls ds_pt >>= (fn ds =>
           SOME(Dmod (sname, ds)))))))
        | _ => NONE

fun ptree_TopLevelDecs (Lf _) = fail
  | ptree_TopLevelDecs (Nd (nt, args)) =
     if #1 nt <> mkNT nTopLevelDecs then fail
     else
       case args of
           [] => return []
         | [td_pt, tds_pt] =>
           if tokcheck td_pt SemicolonT then ptree_TopLevelDecs tds_pt
           else
             (ptree_Decl td_pt >>= (fn td =>
              ptree_NonETopLevelDecs tds_pt >>= (fn tds =>
              return(td::tds))))
         | [e_pt, semitok, tds_pt] =>
           (assert (tokcheck semitok SemicolonT) >>= (fn () =>
            ptree_Expr nE e_pt >>= (fn e =>
            ptree_TopLevelDecs tds_pt >>= (fn tds =>
            return (Dlet (node_locs (ptree_loc e_pt) [e_pt], Pvar "it", e) :: tds)))))
         | _ => NONE

and ptree_NonETopLevelDecs (Lf _) = fail
  | ptree_NonETopLevelDecs (Nd (nt, args)) =
     if #1 nt <> mkNT nNonETopLevelDecs then fail
     else
       case args of
         [] => return []
       | [pt1 , pt2] =>
         if tokcheck pt1 SemicolonT then ptree_TopLevelDecs pt2
         else
           (ptree_Decl pt1 >>= (fn td =>
            ptree_NonETopLevelDecs pt2 >>= (fn tds =>
            return (td :: tds))))
       | _ => fail

end
