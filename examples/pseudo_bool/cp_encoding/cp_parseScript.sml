(*
  A parser for CP problems based on sexpressions
*)
Theory cp_parse
Libs
  preamble
Ancestors
  cp mlsexp result_monad mllist

(*
  A CP problem is one s-expression: a list of exactly four tagged sections,
  in this fixed order, all required.

(
  (version 1)
  (variables (name lb ub) ...)
  (constraints (name ctype args...) ...)
  (prob_type <spec>)
)

  version   : currently must be 1.
  variables : zero or more integer bounds (name lb ub).
  constraints : zero or more (name ctype args...); names must be distinct.
  prob_type : the problem type <spec>, exactly one of
                decide | enumerate | (minimize x) | (maximize x)
              where decide/enumerate are bare atoms and minimize/maximize
              are lists over a variable name; enumerate ranges over all the
              variables declared in `variables`.
*)

(* Shared combinator: parse every element of an s-expression list with `f`,
   short-circuiting on the first error.
   `msg` is the error for a non-list sexp. *)
Definition sexp_list_of_def:
  sexp_list_of msg f e =
    case e of
      Expr es => result_mmap f es
    | _ => fail msg
End

(* Parsing all the bounds *)
Definition sexp_bnd_def:
  sexp_bnd e =
    case e of
      Expr [Atom v; Atom lb; Atom ub] =>
        (case (mlint$fromString lb, mlint$fromString ub) of
          (SOME lb, SOME ub) => return (v,lb,ub)
        | _ => fail («unable to parse integer bounds\n»))
    | _ => fail («invalid bound sexpression\n»)
End

Definition sexp_bnds_def:
  sexp_bnds es = result_mmap sexp_bnd es
End

(*--------------------------------------------------------------*
   Generic helpers: integers, int/varc lists, table wildcards,
   comparison operators, reify tuples, array indices, linear terms
 *--------------------------------------------------------------*)

Definition sexp_varc_def:
  (sexp_varc (Atom v) =
  case mlint$fromString v of
    NONE => return (INL v)
  | SOME i => return ((INR i):mlstring varc)) ∧
  (sexp_varc _ =
    fail («invalid sexpression at var/const position\n»))
End

Definition sexp_varc_list_def:
  sexp_varc_list e =
    sexp_list_of («expected s-expression list of vars/ints\n») sexp_varc e
End

Definition sexp_int_def:
  sexp_int e =
  case e of
    Atom s =>
    (case mlint$fromString s of
       SOME (i:int) => return i
     | NONE => fail («expected integer, got: » ^ s ^ «\n»))
  | _ => fail («expected integer atom\n»)
End

Definition sexp_int_list_def:
  sexp_int_list e =
    sexp_list_of («expected s-expression list of integers\n») sexp_int e
End

Definition sexp_lexop_base_kw_def:
  sexp_lexop_base_kw s =
       if s = «greater_equal» then SOME GreaterEqual
  else if s = «greater_than»  then SOME GreaterThan
  else if s = «less_equal»    then SOME LessEqual
  else if s = «less_than»     then SOME LessThan
  else NONE
End

(* Returns (stem, T) for a keyword ending in _not, else (ms, F) *)
Definition strip_not_suffix_def:
  strip_not_suffix (ms:mlstring) =
    if isSuffix («_not») ms
    then (substring ms 0 (strlen ms - strlen («_not»)), T)
    else (ms, F)
End

(* <cmp> or <cmp>_not; the latter is the negated comparison *)
Definition sexp_lexop_kw_def:
  sexp_lexop_kw s =
    case strip_not_suffix s of (stem, neg) =>
    case sexp_lexop_base_kw stem of
      NONE => NONE
    | SOME lop => SOME (if neg then negate_lexop lop else lop)
End

Definition sexp_cmpop_kw_def:
  sexp_cmpop_kw s =
       if s = «equals»        then SOME Equal
  else if s = «not_equals»    then SOME NotEqual
  else OPTION_MAP Lexop (sexp_lexop_kw s)
End

Definition sexp_lexop_sym_def:
  sexp_lexop_sym s =
       if s = «>=» then return GreaterEqual
  else if s = «>»  then return GreaterThan
  else if s = «<=» then return LessEqual
  else if s = «<»  then return LessThan
  else fail («unknown comparison symbol: » ^ s ^ «\n»)
End

Definition sexp_cmpop_sym_def:
  sexp_cmpop_sym s =
       if s = «=»  then return Equal
  else if s = «!=» then return NotEqual
  else
  do
    lop <- sexp_lexop_sym s;
    return (Lexop lop)
  od
End

Definition sexp_reify_cmp_def:
  sexp_reify_cmp e =
  case e of
    Expr [Ze; Atom cs; ve] =>
    do
      Z <- sexp_varc Ze;
      c <- sexp_cmpop_sym cs;
      v <- sexp_int ve;
      return ((Z,c,v) : mlstring reify_cmp)
    od
  | _ => fail («invalid reify tuple; expected (Z cmp v)\n»)
End

Definition sexp_reify_cmp_list_def:
  sexp_reify_cmp_list e =
    sexp_list_of («expected s-expression list of reify tuples\n»)
      sexp_reify_cmp e
End

(* Returns (stem, reif_flag) where reif_flag is
     NONE    → no reification (bare constraint)
     SOME F  → one-sided (_if)
     SOME T  → full (_iff) *)
Definition strip_reif_suffix_def:
  strip_reif_suffix (ms:mlstring) =
    if isSuffix («_iff») ms
    then (substring ms 0 (strlen ms - strlen («_iff»)), SOME T)
    else if isSuffix («_if») ms
    then (substring ms 0 (strlen ms - strlen («_if»)), SOME F)
    else (ms, NONE)
End

(* Given a reif_flag and the raw args, optionally peel off the head Zc
   tuple and produce a reify value together with the remaining args. *)
Definition peel_reif_def:
  peel_reif (reif_flag : bool option) rest =
    case reif_flag of
      NONE => return ((NONE : mlstring reify), rest)
    | SOME b =>
      (case rest of
         zc_e::rest' =>
         (do
            zc <- sexp_reify_cmp zc_e;
            return (SOME (if b then INR zc else INL zc), rest')
          od)
       | [] => fail («reified constraint missing reify tuple\n»))
End


(*--------------------------------------------------------------*
   Per-family parsers
 *--------------------------------------------------------------*)

(* Atom → prim_unop / prim_binop constructor, NONE if unrecognised. *)
Definition sexp_prim_unop_def:
  sexp_prim_unop s =
       if s = «neg» then SOME Negative
  else if s = «abs» then SOME Abs
  else NONE
End

Definition sexp_prim_binop_def:
  sexp_prim_binop s =
       if s = «plus»  then SOME Plus
  else if s = «minus» then SOME Minus
  else if s = «max»   then SOME Max
  else if s = «min»   then SOME Min
  else NONE
End

(* Unary prim: op X = Y *)
Definition sexp_unop_body_def:
  sexp_unop_body uop rest =
    case rest of
      [Xe; Ye] =>
      (do
         X <- sexp_varc Xe;
         Y <- sexp_varc Ye;
         return (Prim (Unop uop X Y))
       od)
    | _ => fail («unary op expects 2 args: op X = Y\n»)
End

(* Binary prim: X op Y = Z *)
Definition sexp_binop_body_def:
  sexp_binop_body bop rest =
    case rest of
      [Xe; Ye; Ze] =>
      (do
         X <- sexp_varc Xe;
         Y <- sexp_varc Ye;
         Z <- sexp_varc Ze;
         return (Prim (Binop bop X Y Z))
       od)
    | _ => fail («binary op expects 3 args: X op Y = Z\n»)
End

(* Non-linear prim: X op Y = Z, each of X, Y, Z a variable or constant. *)
Definition sexp_nlop_body_def:
  sexp_nlop_body nlop rest =
    case rest of
      [Xe; Ye; Ze] =>
      (do
         X <- sexp_varc Xe;
         Y <- sexp_varc Ye;
         Z <- sexp_varc Ze;
         return (Prim (Nonlinop nlop X Y Z))
       od)
    | _ => fail («non-linear op expects 3 args: X op Y = Z\n»)
End

(* Comparison prim with optional reification: strip _if/_iff, parse stem as
   cmpop (<cmp>_not, <cmp>_not_if, <cmp>_not_iff are the negated
   comparison). Since prim_dispatch is the last branch in the top-level
   dispatch, an unrecognised stem means the constraint name is simply
   unsupported. *)
Definition sexp_cmpop_body_def:
  sexp_cmpop_body ctype rest =
    case strip_reif_suffix ctype of (stem, reif_flag) =>
    case sexp_cmpop_kw stem of
      NONE => fail («unsupported constraint: » ^ ctype ^ «\n»)
    | SOME cmp =>
      do
        pr <- peel_reif reif_flag rest;
        case pr of (zr, rest') =>
          case rest' of
            [Xe; Ye] =>
            (do
               X <- sexp_varc Xe;
               Y <- sexp_varc Ye;
               return (Prim (Cmpop zr cmp X Y))
             od)
          | _ => fail («comparison expects 2 args: X Y\n»)
      od
End

(* Primitive: neg, abs (unary); plus, minus, max, min (binary); multiply/
   divide/modulus (non-linear); equals/not_equals/greater_*/less_* (cmp w/ opt reif). *)
Definition sexp_prim_dispatch_def:
  sexp_prim_dispatch ctype rest =
    case sexp_prim_unop ctype of
      SOME uop => sexp_unop_body uop rest
    | NONE =>
    case sexp_prim_binop ctype of
      SOME bop => sexp_binop_body bop rest
    | NONE =>
      if ctype = «multiply» then sexp_nlop_body Mult rest
      else if ctype = «divide» then sexp_nlop_body Div rest
      else if ctype = «modulus» then sexp_nlop_body Mod rest
      else sexp_cmpop_body ctype rest
End

(* Linear: stems prefixed with "lin_", embedded comparison keyword (or its
   _not form, the negated comparison), optional reif. *)
Definition sexp_iclin_pairs_def:
  (sexp_iclin_pairs [] = return []) ∧
  (sexp_iclin_pairs [_] =
    fail («linear term has odd number of entries\n»)) ∧
  (sexp_iclin_pairs (c::x::es) =
    do
      ci <- sexp_int c;
      Xi <- sexp_varc x;
      rest <- sexp_iclin_pairs es;
      return ((ci,Xi)::rest)
    od)
End

Definition sexp_iclin_term_def:
  sexp_iclin_term e =
    case e of
      Expr es => sexp_iclin_pairs es
    | _ => fail («expected linear term as s-expression list\n»)
End

Definition sexp_linear_dispatch_def:
  sexp_linear_dispatch cmp_kw rest =
  case strip_reif_suffix cmp_kw of (stem, reif_flag) =>
  case sexp_cmpop_kw stem of
    NONE => fail («unknown linear comparison: » ^ stem ^ «\n»)
  | SOME cmp =>
    do
      pr <- peel_reif reif_flag rest;
      case pr of (zr, rest') =>
        case rest' of
          [cXs_e; Ye] =>
          (do
             cXs <- sexp_iclin_term cXs_e;
             Y <- sexp_varc Ye;
             return (Linear (Lin zr cmp cXs Y))
           od)
        | _ => fail («linear constraint expects (c1 X1 ... cn Xn) Y after optional reif\n»)
    od
End

(* Lex: stems of the form lex_<cmp> or lex_<cmp>_not (the negated
   comparison), with optional reif suffix (_if/_iff). Reified variants peel
   a leading cond tuple, then two varc lists. *)
Definition sexp_lex_dispatch_def:
  sexp_lex_dispatch cmp_kw rest =
  case strip_reif_suffix cmp_kw of (stem, reif_flag) =>
  case sexp_lexop_kw stem of
    NONE => fail («unknown lex comparison: » ^ stem ^ «\n»)
  | SOME cmp =>
    do
      pr <- peel_reif reif_flag rest;
      case pr of (zr, rest') =>
        case rest' of
          [Xs_e; Ys_e] =>
          (do
             Xs <- sexp_varc_list Xs_e;
             Ys <- sexp_varc_list Ys_e;
             return (Lexicographical (Lex zr cmp Xs Ys))
           od)
        | _ => fail («lex_<cmp> expects 2 args: (X1 ... Xn) (Y1 ... Ym) after optional reif\n»)
    od
End

(* Extensional: table — rows and wildcard-aware entries. *)
Definition sexp_table_entry_def:
  sexp_table_entry e =
  case e of
    Atom s =>
    (if s = «*» then return NONE
     else case mlint$fromString s of
            SOME (i:int) => return (SOME i)
          | NONE => fail («expected integer or * in table, got: » ^ s ^ «\n»))
  | _ => fail («expected integer atom or * in table row\n»)
End

Definition sexp_table_row_def:
  sexp_table_row e =
    sexp_list_of («expected table row as s-expression list\n») sexp_table_entry e
End

Definition sexp_table_rows_def:
  sexp_table_rows e =
    sexp_list_of («expected table body as s-expression list of rows\n»)
      sexp_table_row e
End

(* Table body: rows (X1 ... Xn) *)
Definition sexp_table_body_def:
  sexp_table_body rest =
    case rest of
      [rows_e; Xs_e] =>
      (do
         rows <- sexp_table_rows rows_e;
         Xs <- sexp_varc_list Xs_e;
         return (Extensional (Table rows Xs))
       od)
    | _ => fail («table expects 2 args: rows (X1 ... Xn)\n»)
End

(* Regular (NFA) body: (X1 ... Xn) nstates ((edges_0)...(edges_{S-1})) (f1 ... fk)
   where edges_q is a list of (symbol target) pairs out of state q. *)
Definition sexp_num_def:
  sexp_num e =
  case e of
    Atom s =>
    (case mlint$fromString s of
       SOME (i:int) =>
         (if i < 0 then fail («expected nonnegative integer, got: » ^ s ^ «\n»)
          else return (Num i))
     | NONE => fail («expected nonnegative integer, got: » ^ s ^ «\n»))
  | _ => fail («expected nonnegative integer atom\n»)
End

Definition sexp_num_list_def:
  sexp_num_list e =
    sexp_list_of («expected s-expression list of nats\n») sexp_num e
End

Definition sexp_reg_edge_def:
  sexp_reg_edge e =
  case e of
    Expr [sym_e; tgt_e] =>
    (do
       sym <- sexp_int sym_e;
       tgt <- sexp_num tgt_e;
       return (sym,tgt)
     od)
  | _ => fail («regular edge expects (symbol target)\n»)
End

Definition sexp_reg_edges_def:
  sexp_reg_edges e =
    sexp_list_of («expected list of regular edges\n») sexp_reg_edge e
End

Definition sexp_reg_trans_def:
  sexp_reg_trans e =
    sexp_list_of («expected per-state list of regular edge lists\n»)
      sexp_reg_edges e
End

Definition sexp_regular_body_def:
  sexp_regular_body rest =
    case rest of
      [vars_e; nstates_e; trans_e; finals_e] =>
      (do
         Xs <- sexp_varc_list vars_e;
         nstates <- sexp_num nstates_e;
         trans <- sexp_reg_trans trans_e;
         finals <- sexp_num_list finals_e;
         return (Extensional (Regular Xs nstates trans finals))
       od)
    | _ => fail («regular expects 4 args: (X1 ... Xn) nstates ((edges)...) (f1 ... fk)\n»)
End

(* mdd: (vars) (nodes-per-layer) ((layer-edges)...) (accepting...).
   Each layer has regular's transition-table shape: a per-node list of
   (symbol,target) edges. *)
Definition sexp_mdd_layer_def:
  sexp_mdd_layer e =
    sexp_list_of («expected per-node list of mdd edge lists\n») sexp_reg_edges e
End

Definition sexp_mdd_layers_def:
  sexp_mdd_layers e =
    sexp_list_of («expected list of mdd layers\n») sexp_mdd_layer e
End

Definition sexp_mdd_body_def:
  sexp_mdd_body rest =
    case rest of
      [vars_e; nodes_per_layer_e; layers_e; finals_e] =>
      (do
         Xs <- sexp_varc_list vars_e;
         nodes_per_layer <- sexp_num_list nodes_per_layer_e;
         trans <- sexp_mdd_layers layers_e;
         finals <- sexp_num_list finals_e;
         return (Extensional (MDD Xs nodes_per_layer trans finals))
       od)
    | _ =>
      fail («mdd expects 4 args: (X1 ... Xn) (n0 ... nk) ((layer-edges)...) (f1 ... fk)\n»)
End

(* Negative (conflict) table body: same shape as table (rows then vars);
   the listed tuples are forbidden rather than allowed. *)
Definition sexp_negative_table_body_def:
  sexp_negative_table_body rest =
    case rest of
      [rows_e; Xs_e] =>
      (do
         rows <- sexp_table_rows rows_e;
         Xs <- sexp_varc_list Xs_e;
         return (Extensional (NegativeTable rows Xs))
       od)
    | _ => fail («negative_table expects 2 args: rows (X1 ... Xn)\n»)
End

(* Smart-table entry: (v op c) / (v1 op v2) → SCmp; (v in|notin (c..)) → SSet.
   Either operand of a comparison may be a constant (sexp_varc handles INL/INR). *)
Definition sexp_smart_entry_def:
  sexp_smart_entry e =
  case e of
    Expr [v_e; Atom op; arg_e] =>
    (if op = «in» then
       (do v <- sexp_varc v_e; vs <- sexp_int_list arg_e; return (SSet v T vs) od)
     else if op = «notin» then
       (do v <- sexp_varc v_e; vs <- sexp_int_list arg_e; return (SSet v F vs) od)
     else
       (do v1 <- sexp_varc v_e; c <- sexp_cmpop_sym op; v2 <- sexp_varc arg_e;
           return (SCmp v1 c v2)
        od))
  | _ => fail («smart entry expects (v op c) / (v1 op v2) / (v in|notin (c..))\n»)
End

Definition sexp_smart_row_def:
  sexp_smart_row e =
    sexp_list_of («expected smart-table row as list of entries\n») sexp_smart_entry e
End

Definition sexp_smart_rows_def:
  sexp_smart_rows e =
    sexp_list_of («expected smart-table body as list of rows\n») sexp_smart_row e
End

(* Smart-table body: ((entries)...) (X1 ... Xn). Entries are self-contained,
   so the trailing var list is informational (parsed for format validation). *)
Definition sexp_smart_table_body_def:
  sexp_smart_table_body rest =
    case rest of
      [rows_e; Xs_e] =>
      (do
         rows <- sexp_smart_rows rows_e;
         Xs <- sexp_varc_list Xs_e;
         return (Extensional (SmartTable rows))
       od)
    | _ => fail («smart_table expects 2 args: ((entries)...) (X1 ... Xn)\n»)
End

(* LexSmartTable body: (X1 ... Xn) (Y1 ... Ym) → Xs >_lex Ys (strict). *)
Definition sexp_lex_smart_table_body_def:
  sexp_lex_smart_table_body rest =
    case rest of
      [Xs_e; Ys_e] =>
      (do
         Xs <- sexp_varc_list Xs_e;
         Ys <- sexp_varc_list Ys_e;
         return (Extensional (LexSmartTable Xs Ys))
       od)
    | _ => fail («lex_smart_table expects 2 args: (X1 ... Xn) (Y1 ... Ym)\n»)
End

(* AtMostOneSmartTable body: (X1 ... Xn) val → at most one Xi equals val. *)
Definition sexp_amo_smart_table_body_def:
  sexp_amo_smart_table_body rest =
    case rest of
      [Xs_e; v_e] =>
      (do
         Xs <- sexp_varc_list Xs_e;
         v <- sexp_int v_e;
         return (Extensional (AtMostOneSmartTable Xs v))
       od)
    | _ => fail («at_most_one_smart_table expects 2 args: (X1 ... Xn) val\n»)
End

(* Extensional: table, negative_table, smart_table (+ its lex/at-most-one
   front-ends), regular. Returns NONE when ctype is not an extensional
   constraint, so the top-level dispatcher can fall through. *)
Definition sexp_extensional_dispatch_def:
  sexp_extensional_dispatch ctype rest =
    if ctype = «table» then SOME (sexp_table_body rest)
    else if ctype = «negative_table» then SOME (sexp_negative_table_body rest)
    else if ctype = «smart_table» then SOME (sexp_smart_table_body rest)
    else if ctype = «lex_smart_table» then SOME (sexp_lex_smart_table_body rest)
    else if ctype = «at_most_one_smart_table» then SOME (sexp_amo_smart_table_body rest)
    else if ctype = «regular» then SOME (sexp_regular_body rest)
    else if ctype = «mdd» then SOME (sexp_mdd_body rest)
    else NONE
End

(* Array: element, element_2d, array_max, array_min. *)

(* (Y offset) → array index *)
Definition sexp_array_ind_def:
  sexp_array_ind e =
  case e of
    Expr [Ye; offe] =>
    do
      Y <- sexp_varc Ye;
      off <- sexp_int offe;
      return ((Y,off) : mlstring array_ind)
    od
  | _ => fail («invalid array index; expected (Y offset)\n»)
End

(* List of rows, each a list of varcs (for element_2d). *)
Definition sexp_varc_rows_def:
  sexp_varc_rows e =
    sexp_list_of («expected 2D body as s-expression list of rows\n»)
      sexp_varc_list e
End

(* Atom → ArrayMax / ArrayMin constructor (both share (Xs Y) shape), NONE otherwise. *)
Definition sexp_array_aggr_def:
  sexp_array_aggr s =
       if s = «array_max» then SOME ArrayMax
  else if s = «array_min» then SOME ArrayMin
  else NONE
End

(* element: (X0 ... Xn-1) (Y off) Z *)
Definition sexp_element_body_def:
  sexp_element_body rest =
    case rest of
      [Xs_e; Yi_e; Ze] =>
      (do
         Xs <- sexp_varc_list Xs_e;
         Yi <- sexp_array_ind Yi_e;
         Z <- sexp_varc Ze;
         return (Array (Element Xs Yi Z))
       od)
    | _ => fail («element expects 3 args: (X0 ... Xn-1) (Y off) Z\n»)
End

(* element_2d: ((row1)(row2)...) (Y1 off1) (Y2 off2) Z *)
Definition sexp_element_2d_body_def:
  sexp_element_2d_body rest =
    case rest of
      [Xss_e; Y1i_e; Y2i_e; Ze] =>
      (do
         Xss <- sexp_varc_rows Xss_e;
         Y1i <- sexp_array_ind Y1i_e;
         Y2i <- sexp_array_ind Y2i_e;
         Z <- sexp_varc Ze;
         return (Array (Element2D Xss Y1i Y2i Z))
       od)
    | _ => fail («element_2d expects 4 args: ((row1)(row2)...) (Y1 off1) (Y2 off2) Z\n»)
End

(* array_max / array_min: (X1 ... Xn) Y, with the chosen constructor passed in. *)
Definition sexp_array_aggr_body_def:
  sexp_array_aggr_body cons rest =
    case rest of
      [Xs_e; Ye] =>
      (do
         Xs <- sexp_varc_list Xs_e;
         Y <- sexp_varc Ye;
         return (Array (cons Xs Y))
       od)
    | _ => fail («array aggregate expects 2 args: (X1 ... Xn) Y\n»)
End

(* Array: returns NONE when ctype isn't an array constraint so the top-level
   dispatcher can fall through. *)
Definition sexp_array_dispatch_def:
  sexp_array_dispatch ctype rest =
    if ctype = «element» then SOME (sexp_element_body rest)
    else if ctype = «element_2d» then SOME (sexp_element_2d_body rest)
    else case sexp_array_aggr ctype of
           SOME cons => SOME (sexp_array_aggr_body cons rest)
         | NONE => NONE
End

(* Counting: all_different, nvalue, count, among — each has a distinct shape. *)

(* all_different: (X1 ... Xn) *)
Definition sexp_all_different_body_def:
  sexp_all_different_body rest =
    case rest of
      [Xs_e] =>
      (do
         Xs <- sexp_varc_list Xs_e;
         return (Counting (AllDifferent Xs))
       od)
    | _ => fail («all_different expects 1 arg: (X1 ... Xn)\n»)
End

(* nvalue: (X1 ... Xn) Y *)
Definition sexp_nvalue_body_def:
  sexp_nvalue_body rest =
    case rest of
      [Xs_e; Ye] =>
      (do
         Xs <- sexp_varc_list Xs_e;
         Y <- sexp_varc Ye;
         return (Counting (NValue Xs Y))
       od)
    | _ => fail («nvalue expects 2 args: (X1 ... Xn) Y\n»)
End

(* count: (X1 ... Xn) Y Z *)
Definition sexp_count_body_def:
  sexp_count_body rest =
    case rest of
      [Xs_e; Ye; Ze] =>
      (do
         Xs <- sexp_varc_list Xs_e;
         Y <- sexp_varc Ye;
         Z <- sexp_varc Ze;
         return (Counting (Count Xs Y Z))
       od)
    | _ => fail («count expects 3 args: (X1 ... Xn) Y Z\n»)
End

(* among: (X1 ... Xn) (i1 ... im) Y *)
Definition sexp_among_body_def:
  sexp_among_body rest =
    case rest of
      [Xs_e; iSs_e; Ye] =>
      (do
         Xs <- sexp_varc_list Xs_e;
         iSs <- sexp_int_list iSs_e;
         Y <- sexp_varc Ye;
         return (Counting (Among Xs iSs Y))
       od)
    | _ => fail («among expects 3 args: (X1 ... Xn) (i1 ... im) Y\n»)
End

(* in: (X1 ... Xn) Y -- Y is in Xs *)
Definition sexp_in_body_def:
  sexp_in_body rest =
    case rest of
      [Xs_e; Ye] =>
      (do
         Xs <- sexp_varc_list Xs_e;
         Y <- sexp_varc Ye;
         return (Counting (In Xs Y))
       od)
    | _ => fail («in expects 2 args: (X1 ... Xn) Y\n»)
End

(* at_most_one: (X1 ... Xn) val -- at most one Xi equals val *)
Definition sexp_at_most_one_body_def:
  sexp_at_most_one_body rest =
    case rest of
      [Xs_e; Ye] =>
      (do
         Xs <- sexp_varc_list Xs_e;
         Y <- sexp_varc Ye;
         return (Counting (AtMostOne Xs Y))
       od)
    | _ => fail («at_most_one expects 2 args: (X1 ... Xn) val\n»)
End

(* Counting: returns NONE when ctype isn't a counting constraint so the
   top-level dispatcher can fall through. *)
(* all_equal: (X1 ... Xn) — vars grouped in one sublist, as for all_different *)
Definition sexp_all_equal_body_def:
  sexp_all_equal_body rest =
    case rest of
      [Xs_e] =>
      (do
         Xs <- sexp_varc_list Xs_e;
         return (Counting (AllEqual Xs))
       od)
    | _ => fail («all_equal expects 1 arg: (X1 ... Xn)\n»)
End

(* all_different_except: (X1 ... Xn) (e1 ... em) *)
Definition sexp_all_different_except_body_def:
  sexp_all_different_except_body rest =
    case rest of
      [Xs_e; iS_e] =>
      (do
         Xs <- sexp_varc_list Xs_e;
         iS <- sexp_int_list iS_e;
         return (Counting (AllDifferentExcept Xs iS))
       od)
    | _ => fail («all_different_except expects 2 args: (X1 ... Xn) (e1 ... em)\n»)
End

(* symmetric_all_different: (X1 ... Xn) start *)
Definition sexp_symmetric_all_different_body_def:
  sexp_symmetric_all_different_body rest =
    case rest of
      [Xs_e; start_e] =>
      (do
         Xs <- sexp_varc_list Xs_e;
         start <- sexp_int start_e;
         return (Counting (SymmetricAllDifferent (Xs,start)))
       od)
    | _ => fail («symmetric_all_different expects 2 args: (X1 ... Xn) start\n»)
End

(* global_cardinality: (X1 ... Xn) (v1 ... vm) (C1 ... Cm); clsd via keyword.
   gac/bounds variants share one model (bounds lists arrive value-sorted). *)
Definition sexp_global_cardinality_body_def:
  sexp_global_cardinality_body clsd rest =
    case rest of
      [Xs_e; vs_e; Cs_e] =>
      (do
         Xs <- sexp_varc_list Xs_e;
         vs <- sexp_int_list vs_e;
         Cs <- sexp_varc_list Cs_e;
         return (Counting (GlobalCardinality Xs vs Cs clsd))
       od)
    | _ => fail («global_cardinality expects 3 args: (X1 ... Xn) (v1 ... vm) (C1 ... Cm)\n»)
End

(* binpacking: (I1 ... In) (s1 ... sn) loads|capacities (B1 ... Bm).
   Each bin's load equals Bj (loads) or is at most Bj (capacities). *)
Definition sexp_binpacking_body_def:
  sexp_binpacking_body rest =
    case rest of
      [Xs_e; sizes_e; Atom tag; bins_e] =>
      (do
         Xs <- sexp_varc_list Xs_e;
         sizes <- sexp_num_list sizes_e;
         lds <-
           (if tag = «loads» then return T
            else if tag = «capacities» then return F
            else
              fail («binpacking tag must be loads or capacities, got: » ^ tag ^ «\n»));
         Bs <- sexp_varc_list bins_e;
         return (Counting (BinPacking Xs sizes Bs lds))
       od)
    | _ =>
      fail («binpacking expects 4 args: (I1 ... In) (s1 ... sn) loads|capacities (B1 ... Bm)\n»)
End

Definition sexp_counting_dispatch_def:
  sexp_counting_dispatch ctype rest =
         if ctype = «binpacking»    then SOME (sexp_binpacking_body rest)
    else if ctype = «all_different» then SOME (sexp_all_different_body rest)
    else if ctype = «all_equal»     then SOME (sexp_all_equal_body rest)
    else if ctype = «all_different_except» then SOME (sexp_all_different_except_body rest)
    else if ctype = «symmetric_all_different» then SOME (sexp_symmetric_all_different_body rest)
    else if ctype = «nvalue»        then SOME (sexp_nvalue_body rest)
    else if ctype = «count»         then SOME (sexp_count_body rest)
    else if ctype = «among»         then SOME (sexp_among_body rest)
    else if ctype = «in»            then SOME (sexp_in_body rest)
    else if ctype = «at_most_one»   then SOME (sexp_at_most_one_body rest)
    else if ctype = «gacglobalcardinality»          then SOME (sexp_global_cardinality_body F rest)
    else if ctype = «gacglobalcardinalityclosed»     then SOME (sexp_global_cardinality_body T rest)
    else if ctype = «boundsglobalcardinality»        then SOME (sexp_global_cardinality_body F rest)
    else if ctype = «boundsglobalcardinalityclosed»  then SOME (sexp_global_cardinality_body T rest)
    else NONE
End

(* Logical: and, and_if, or, or_if, parity all share the
  ((Z cmp v) ...) (Y cmp v) shape, where every operand and the result
  are reification terms. *)

(* Atom → builder of the logical constraint from Xs and Y, NONE otherwise.
  and/or tag Y with INR (Y ⇔ ...), and_if/or_if with INL (Y ⇒ ...). *)
Definition sexp_logical_cons_def:
  sexp_logical_cons s =
       if s = «and»    then SOME (λXs Y. And Xs (INR Y))
  else if s = «and_if» then SOME (λXs Y. And Xs (INL Y))
  else if s = «or»     then SOME (λXs Y. Or Xs (INR Y))
  else if s = «or_if»  then SOME (λXs Y. Or Xs (INL Y))
  else if s = «parity» then SOME Parity
  else NONE
End

Definition sexp_logical_body_def:
  sexp_logical_body cons rest =
    case rest of
      [Xs_e; Ye] =>
      (do
         Xs <- sexp_reify_cmp_list Xs_e;
         Y <- sexp_reify_cmp Ye;
         return (Logical (cons Xs Y))
       od)
    | _ => fail («logical expects 2 args: ((Z cmp v) ...) (Y cmp v)\n»)
End

(* parity_system: (((Z cmp v) ...) ...) -- each inner list is one row *)
Definition sexp_parity_system_body_def:
  sexp_parity_system_body rest =
    case rest of
      [Xss_e] =>
      (do
         Xss <- sexp_list_of («expected s-expression list of parity rows\n»)
                  sexp_reify_cmp_list Xss_e;
         return (Logical (ParitySystem Xss))
       od)
    | _ => fail («parity_system expects 1 arg: (((Z cmp v) ...) ...)\n»)
End

Definition sexp_logical_dispatch_def:
  sexp_logical_dispatch ctype rest =
    if ctype = «parity_system» then SOME (sexp_parity_system_body rest)
    else
    case sexp_logical_cons ctype of
      SOME cons => SOME (sexp_logical_body cons rest)
    | NONE => NONE
End

(* Channeling: inverse and inverse_injective, both
  ((X1 ... Xn) offx) ((Y1 ... Ym) offy). *)

(* (list offset) s-expression → (varc list, int) *)
Definition sexp_off_list_def:
  sexp_off_list e =
  case e of
    Expr [Xs_e; offe] =>
    do
      Xs <- sexp_varc_list Xs_e;
      off <- sexp_int offe;
      return ((Xs,off) : mlstring varc list # int)
    od
  | _ => fail («expected (list offset)\n»)
End

Definition sexp_inverse_body_def:
  sexp_inverse_body kw cons rest =
    case rest of
      [A_e; B_e] =>
      (do
         a <- sexp_off_list A_e;
         b <- sexp_off_list B_e;
         return (Channeling (cons a b))
       od)
    | _ => fail (kw ^ « expects 2 grouped args: ((X1 ... Xn) offx) ((Y1 ... Ym) offy)\n»)
End

Definition sexp_channeling_dispatch_def:
  sexp_channeling_dispatch ctype rest =
    if ctype = «inverse» then SOME (sexp_inverse_body ctype Inverse rest)
    else if ctype = «inverse_injective» then
      SOME (sexp_inverse_body ctype InverseInjective rest)
    else NONE
End

(* Misc: circuit. *)
Definition sexp_circuit_body_def:
  sexp_circuit_body rest =
    case rest of
      [Xs_e] =>
      (do
         Xs <- sexp_varc_list Xs_e;
         return (Misc (Circuit Xs))
       od)
    | _ => fail («circuit expects 1 arg: (X1 ... Xn)\n»)
End

(* a list of integer rows: ((c11 ... c1n) (c21 ... c2n) ...) *)
Definition sexp_int_rows_def:
  sexp_int_rows e =
    sexp_list_of («expected s-expression list of integer rows\n») sexp_int_list e
End

Definition sexp_num_rows_def:
  sexp_num_rows e =
    sexp_list_of («expected s-expression list of rows of nats\n») sexp_num_list e
End

(* knapsack: ((c11 ... c1n) ...) (X1 ... Xn) (t1 ... tm) -- each row cs with
   target t asserts the linear equation sum(cs_i * Xs_i) = t *)
Definition sexp_knapsack_body_def:
  sexp_knapsack_body rest =
    case rest of
      [css_e; Xs_e; ts_e] =>
      (do
         css <- sexp_int_rows css_e;
         Xs <- sexp_varc_list Xs_e;
         Ts <- sexp_varc_list ts_e;
         return (Misc (Knapsack css Xs Ts))
       od)
    | _ => fail («knapsack expects 3 args: ((c11 ...) ...) (X1 ... Xn) (t1 ... tm)\n»)
End

(* min_distance: (X1 ... Xn) Z ((d11 ...) ...) [((r11 ...) ...)] -- the Xi
   pick sites, Z is the minimum pairwise distance between the chosen
   sites, the square matrix gives inter-site distances, and the optional
   trailing matrix gives per-pair minimum requirements. Matches GCS's
   scp_reader.cc read_min_distance (5 or 6 terms incl. label/keyword). *)
Definition sexp_min_distance_body_def:
  sexp_min_distance_body rest =
    case rest of
      [Xs_e; Z_e; D_e] =>
      (do
         Xs <- sexp_varc_list Xs_e;
         Z <- sexp_varc Z_e;
         D <- sexp_num_rows D_e;
         return (Misc (MinDistance Xs Z D NONE))
       od)
    | [Xs_e; Z_e; D_e; R_e] =>
      (do
         Xs <- sexp_varc_list Xs_e;
         Z <- sexp_varc Z_e;
         D <- sexp_num_rows D_e;
         R <- sexp_int_rows R_e;
         return (Misc (MinDistance Xs Z D (SOME R)))
       od)
    | _ => fail («min_distance expects 3 or 4 args: (X1 ... Xn) Z ((d11 ...) ...) [((r11 ...) ...)]\n»)
End

(* one difference entry: (X Y d) or (X Y d (Z cmp v)), the latter
   half-reified on its condition *)
Definition sexp_difference_entry_def:
  sexp_difference_entry e =
    case e of
      Expr [Xe; Ye; de] =>
      (do
         X <- sexp_varc Xe;
         Y <- sexp_varc Ye;
         d <- sexp_int de;
         return ((X,Y,d,NONE) : mlstring varc # mlstring varc # int # mlstring reify)
       od)
    | Expr [Xe; Ye; de; ce] =>
      (do
         X <- sexp_varc Xe;
         Y <- sexp_varc Ye;
         d <- sexp_int de;
         c <- sexp_reify_cmp ce;
         return ((X,Y,d,SOME (INL c)) : mlstring varc # mlstring varc # int # mlstring reify)
       od)
    | _ => fail («a difference entry is (X Y d) or (X Y d (Z cmp v))\n»)
End

(* difference: ((X Y d [(Z cmp v)]) ...) *)
Definition sexp_difference_body_def:
  sexp_difference_body rest =
    case rest of
      [ds_e] =>
      (do
         ds <- sexp_list_of («expected s-expression list of difference entries\n»)
                 sexp_difference_entry ds_e;
         return (Misc (Difference ds))
       od)
    | _ => fail («difference expects 1 arg: ((X Y d [(Z cmp v)]) ...)\n»)
End

Definition sexp_misc_dispatch_def:
  sexp_misc_dispatch ctype rest =
    if ctype = «circuit» then SOME (sexp_circuit_body rest)
    else if ctype = «knapsack» then SOME (sexp_knapsack_body rest)
    else if ctype = «min_distance» then SOME (sexp_min_distance_body rest)
    else if ctype = «difference» then SOME (sexp_difference_body rest)
    else NONE
End

(* Graph: subgraph (u1 ... uk) (v1 ... vk) (N1 ... Nn) (E1 ... Ek) -- edge i
   goes from node ui to node vi *)
Definition sexp_subgraph_body_def:
  sexp_subgraph_body rest =
    case rest of
      [us_e; vs_e; Ns_e; Es_e] =>
      (do
         us <- sexp_num_list us_e;
         vs <- sexp_num_list vs_e;
         Ns <- sexp_varc_list Ns_e;
         Es <- sexp_varc_list Es_e;
         if LENGTH us = LENGTH vs then
           return (Graph (Subgraph (ZIP (us,vs)) Ns Es))
         else fail («subgraph needs one from and one to per edge\n»)
       od)
    | _ => fail («subgraph expects 4 args: (u1 ... uk) (v1 ... vk) (N1 ... Nn) (E1 ... Ek)\n»)
End

Definition sexp_graph_dispatch_def:
  sexp_graph_dispatch ctype rest =
    if ctype = «subgraph» then SOME (sexp_subgraph_body rest)
    else NONE
End

(* Top-level dispatch *)
Definition strip_prefix_def:
  strip_prefix (pre:mlstring) (s:mlstring) =
    if isPrefix pre s
    then SOME (substring s (strlen pre) (strlen s - strlen pre))
    else NONE
End

(* scheduling: disjunctive / disjunctive2d / cumulative *)
Definition sexp_disjunctive_body_def:
  sexp_disjunctive_body strct rest =
    case rest of
      [xs_e; ws_e] =>
      (do
         Xs <- sexp_varc_list xs_e;
         Ws <- sexp_varc_list ws_e;
         return (Scheduling
           (Disjunctive Xs Ws (REPLICATE (LENGTH Xs) (INR 1)) strct))
       od)
    | _ => fail («disjunctive expects 2 args: (x1 ... xn) (w1 ... wn)\n»)
End

Definition sexp_disjunctive_optional_body_def:
  sexp_disjunctive_optional_body strct rest =
    case rest of
      [xs_e; ws_e; ps_e] =>
      (do
         Xs <- sexp_varc_list xs_e;
         Ws <- sexp_varc_list ws_e;
         Ps <- sexp_varc_list ps_e;
         return (Scheduling (Disjunctive Xs Ws Ps strct))
       od)
    | _ => fail («disjunctive_optional expects 3 args: (x1 ... xn) (w1 ... wn) (p1 ... pn)\n»)
End

Definition sexp_disjunctive2d_body_def:
  sexp_disjunctive2d_body strct rest =
    case rest of
      [xs_e; ys_e; ws_e; hs_e] =>
      (do
         Xs <- sexp_varc_list xs_e;
         Ys <- sexp_varc_list ys_e;
         Ws <- sexp_varc_list ws_e;
         Hs <- sexp_varc_list hs_e;
         return (Scheduling
           (Disjunctive2D Xs Ys Ws Hs (REPLICATE (LENGTH Xs) (INR 1)) strct))
       od)
    | _ => fail («disjunctive2d expects 4 args: (x1 ... xn) (y1 ... yn) (w1 ... wn) (h1 ... hn)\n»)
End

Definition sexp_disjunctive2d_optional_body_def:
  sexp_disjunctive2d_optional_body strct rest =
    case rest of
      [xs_e; ys_e; ws_e; hs_e; ps_e] =>
      (do
         Xs <- sexp_varc_list xs_e;
         Ys <- sexp_varc_list ys_e;
         Ws <- sexp_varc_list ws_e;
         Hs <- sexp_varc_list hs_e;
         Ps <- sexp_varc_list ps_e;
         return (Scheduling (Disjunctive2D Xs Ys Ws Hs Ps strct))
       od)
    | _ => fail («disjunctive2d_optional expects 5 args: (x1 ... xn) (y1 ... yn) (w1 ... wn) (h1 ... hn) (p1 ... pn)\n»)
End

Definition sexp_cumulative_body_def:
  sexp_cumulative_body rest =
    case rest of
      [xs_e; ws_e; hs_e; cap_e] =>
      (do
         Xs <- sexp_varc_list xs_e;
         Ws <- sexp_varc_list ws_e;
         Hs <- sexp_varc_list hs_e;
         cap <- sexp_varc cap_e;
         return (Scheduling
           (Cumulative Xs Ws Hs (REPLICATE (LENGTH Xs) (INR 1)) cap))
       od)
    | _ => fail («cumulative expects 4 args: (x1 ... xn) (w1 ... wn) (h1 ... hn) cap\n»)
End

Definition sexp_cumulative_optional_body_def:
  sexp_cumulative_optional_body rest =
    case rest of
      [xs_e; ws_e; hs_e; ps_e; cap_e] =>
      (do
         Xs <- sexp_varc_list xs_e;
         Ws <- sexp_varc_list ws_e;
         Hs <- sexp_varc_list hs_e;
         Ps <- sexp_varc_list ps_e;
         cap <- sexp_varc cap_e;
         return (Scheduling (Cumulative Xs Ws Hs Ps cap))
       od)
    | _ => fail («cumulative_optional expects 5 args: (x1 ... xn) (w1 ... wn) (h1 ... hn) (p1 ... pn) cap\n»)
End

Definition sexp_scheduling_dispatch_def:
  sexp_scheduling_dispatch ctype rest =
    if ctype = «disjunctive»               then SOME (sexp_disjunctive_body F rest)
    else if ctype = «disjunctive_strict»   then SOME (sexp_disjunctive_body T rest)
    else if ctype = «disjunctive_optional» then
      SOME (sexp_disjunctive_optional_body F rest)
    else if ctype = «disjunctive_strict_optional» then
      SOME (sexp_disjunctive_optional_body T rest)
    else if ctype = «disjunctive2d»        then SOME (sexp_disjunctive2d_body F rest)
    else if ctype = «disjunctive2d_strict» then SOME (sexp_disjunctive2d_body T rest)
    else if ctype = «disjunctive2d_optional» then
      SOME (sexp_disjunctive2d_optional_body F rest)
    else if ctype = «disjunctive2d_strict_optional» then
      SOME (sexp_disjunctive2d_optional_body T rest)
    else if ctype = «cumulative»           then SOME (sexp_cumulative_body rest)
    else if ctype = «cumulative_optional» then
      SOME (sexp_cumulative_optional_body rest)
    else NONE
End

Definition sexp_sorted_body_def:
  sexp_sorted_body lex rest =
    case rest of
      [xs_e] =>
      (do
         Xs <- sexp_varc_list xs_e;
         return (Sorting (Sorted lex Xs))
       od)
    | _ => fail («sorted (increasing/decreasing) expects 1 arg: (x1 ... xn)\n»)
End

Definition sexp_sort_body_def:
  sexp_sort_body rest =
    case rest of
      [xs_e; ys_e] =>
      (do
         Xs <- sexp_varc_list xs_e;
         Ys <- sexp_varc_list ys_e;
         return (Sorting (Sort Xs Ys))
       od)
    | _ => fail («sort expects 2 args: (x1 ... xn) (y1 ... yn)\n»)
End

Definition sexp_argsort_body_def:
  sexp_argsort_body rest =
    case rest of
      [xs_e; ps_e; off_e] =>
      (do
         Xs <- sexp_varc_list xs_e;
         Ps <- sexp_varc_list ps_e;
         off <- sexp_int off_e;
         return (Sorting (ArgSort Xs Ps off))
       od)
    | _ => fail («arg_sort expects 3 args: (x1 ... xn) (p1 ... pn) offset\n»)
End

Definition sexp_sorting_dispatch_def:
  sexp_sorting_dispatch ctype rest =
    if ctype = «increasing»               then SOME (sexp_sorted_body LessEqual rest)
    else if ctype = «strictly_increasing» then SOME (sexp_sorted_body LessThan rest)
    else if ctype = «decreasing»          then SOME (sexp_sorted_body GreaterEqual rest)
    else if ctype = «strictly_decreasing» then SOME (sexp_sorted_body GreaterThan rest)
    else if ctype = «sort»                then SOME (sexp_sort_body rest)
    else if ctype = «arg_sort»            then SOME (sexp_argsort_body rest)
    else NONE
End

(* value_precede chain (v1 ... vn) and vars (x1 ... xm) *)
Definition sexp_value_precede_body_def:
  sexp_value_precede_body rest =
    case rest of
      [vs_e; xs_e] =>
      (do
         vs <- sexp_int_list vs_e;
         Xs <- sexp_varc_list xs_e;
         return (Lexicographical (ValuePrecede vs Xs))
       od)
    | _ => fail («value_precede expects 2 args: (v1 ... vn) (x1 ... xm)\n»)
End

(* seq_precede_chain: the implicit chain 1,2,3,… over vars (x1 ... xn) *)
Definition sexp_seq_precede_chain_body_def:
  sexp_seq_precede_chain_body rest =
    case rest of
      [xs_e] =>
      (do
         Xs <- sexp_varc_list xs_e;
         return (Lexicographical (SeqPrecedeChain Xs))
       od)
    | _ => fail («seq_precede_chain expects 1 arg: (x1 ... xn)\n»)
End

(* Lexicographical: lex_<cmp> comparisons plus the precede constraints, all
   building Lexicographical constraints. *)
Definition sexp_lexicographical_dispatch_def:
  sexp_lexicographical_dispatch ctype rest =
    case strip_prefix («lex_») ctype of
      SOME cmp_kw => SOME (sexp_lex_dispatch cmp_kw rest)
    | NONE =>
    if ctype = «value_precede»          then SOME (sexp_value_precede_body rest)
    else if ctype = «seq_precede_chain» then SOME (sexp_seq_precede_chain_body rest)
    else NONE
End

Definition sexp_constraint_dispatch_def:
  sexp_constraint_dispatch ctype rest =
    case strip_prefix («lin_») ctype of
      SOME cmp_kw => sexp_linear_dispatch cmp_kw rest
    | NONE =>
    case sexp_extensional_dispatch ctype rest of
      SOME res => res
    | NONE =>
    case sexp_array_dispatch ctype rest of
      SOME res => res
    | NONE =>
    case sexp_counting_dispatch ctype rest of
      SOME res => res
    | NONE =>
    case sexp_lexicographical_dispatch ctype rest of
      SOME res => res
    | NONE =>
    case sexp_logical_dispatch ctype rest of
      SOME res => res
    | NONE =>
    case sexp_channeling_dispatch ctype rest of
      SOME res => res
    | NONE =>
    case sexp_misc_dispatch ctype rest of
      SOME res => res
    | NONE =>
    case sexp_scheduling_dispatch ctype rest of
      SOME res => res
    | NONE =>
    case sexp_sorting_dispatch ctype rest of
      SOME res => res
    | NONE =>
    case sexp_graph_dispatch ctype rest of
      SOME res => res
    | NONE =>
    sexp_prim_dispatch ctype rest
End

Definition sexp_constraint_def:
  sexp_constraint e =
  case e of
    Expr (Atom name :: Atom ctype :: rest) =>
    (do
       c <- sexp_constraint_dispatch ctype rest;
       return ((name,c) : mlstring # mlstring constraint)
     od)
  | _ => fail («invalid constraint sexpression; expected (name ctype args...)\n»)
End

Definition sexp_constraints_def:
  sexp_constraints es = result_mmap sexp_constraint es
End

Definition sexp_prob_type_def:
  (sexp_prob_type vs [Atom x] =
      if x = «decide» then return Decide
      else if x = «enumerate» then return (Enumerate vs)
      else fail («invalid problem type sexpression\n»)) ∧
  (sexp_prob_type vs [Expr [Atom x; Atom y]] =
    if x = «minimize»
    then return (Minimize y)
    else
    if x = «maximize»
    then return (Maximize y)
    else fail («invalid problem type sexpression\n»)) ∧
  (sexp_prob_type _ _ = fail («invalid problem type sexpression\n»))
End

(* Duplicate constraint-name check: sort the names with fast_le, then one
   strict fast_lt adjacency scan (n log n overall). *)

Definition sorted_fast_lt_aux_def:
  (sorted_fast_lt_aux x [] ⇔ T) ∧
  (sorted_fast_lt_aux x (y::ys) ⇔ fast_lt x y ∧ sorted_fast_lt_aux y ys)
End

Definition sorted_fast_lt_def:
  (sorted_fast_lt [] ⇔ T) ∧
  (sorted_fast_lt (x::xs) ⇔ sorted_fast_lt_aux x xs)
End

Theorem sorted_fast_lt_SORTED[local]:
  ∀ls. sorted_fast_lt ls ⇔ SORTED fast_lt ls
Proof
  namedCases ["", "h t"] >> rw[sorted_fast_lt_def]
  >> qid_spec_tac ‘h’ >> Induct_on ‘t’
  >> rw[sorted_fast_lt_aux_def, sortingTheory.SORTED_DEF]
QED

Theorem SORTED_fast_le_imp_lt[local]:
  ∀ls. SORTED fast_le ls ∧ ALL_DISTINCT ls ⇒ SORTED fast_lt ls
Proof
  Induct
  >> rw[sortingTheory.SORTED_EQ, mlstringTheory.transitive_fast_le,
        mlstringTheory.transitive_fast_lt]
  >> metis_tac[mlstringTheory.fast_le_thm]
QED

Definition check_distinct_names_def:
  check_distinct_names ns ⇔ sorted_fast_lt (sort fast_le ns)
End

Theorem check_distinct_names_thm:
  check_distinct_names ns ⇔ ALL_DISTINCT ns
Proof
  rw[check_distinct_names_def, sorted_fast_lt_SORTED] >> eq_tac >> rw[]
  >- metis_tac[sortingTheory.SORTED_ALL_DISTINCT, mlstringTheory.irreflexive_fast_lt,
               mlstringTheory.transitive_fast_lt, mllistTheory.sort_PERM,
               sortingTheory.ALL_DISTINCT_PERM]
  >> metis_tac[SORTED_fast_le_imp_lt, mllistTheory.sort_SORTED,
               mlstringTheory.transitive_fast_le, mlstringTheory.total_fast_le,
               mllistTheory.sort_PERM, sortingTheory.ALL_DISTINCT_PERM]
QED

Definition sexp_cp_inst_def:
  sexp_cp_inst e =
  case e of
    Expr [Expr [Atom vkw; Atom ver];
          Expr (Atom xkw :: bnds);
          Expr (Atom ckw :: constraints);
          Expr (Atom pkw :: pty)] =>
      if vkw ≠ «version» ∨ ver ≠ «1» then fail («expected (version 1)\n»)
      else if xkw ≠ «variables» then fail («expected (variables ...)\n»)
      else if ckw ≠ «constraints» then fail («expected (constraints ...)\n»)
      else if pkw ≠ «prob_type» then fail («expected (prob_type ...)\n»)
      else
      do
        (bb:(mlstring, int # int) alist) <- sexp_bnds bnds;
        (cs:(mlstring # mlstring constraint) list) <- sexp_constraints constraints;
        if check_distinct_names (MAP FST cs) then
          do
            (pty':mlstring prob_type) <- sexp_prob_type (MAP FST bb) pty;
            return ((bb,cs,pty'):cp_inst)
          od
        else fail («duplicate constraint names\n»)
      od
  | _ => fail («invalid sexpression for top-level CP instance\n»)
End

Definition parse_cp_inst_def:
  parse_cp_inst s =
    case fromString s of
      NONE => fail («sexp parse failure\n»)
    | SOME se => sexp_cp_inst se
End

Theorem parse_cp_inst_distinct:
  parse_cp_inst s = INR (bnd,cs,pty) ⇒ ALL_DISTINCT (MAP FST cs)
Proof
  rw[parse_cp_inst_def]
  >> gvs[sexp_cp_inst_def, oneline bind_def, AllCaseEqs(),
         check_distinct_names_thm]
QED

(*--------------------------------------------------------------*
   EVAL tests — each theorem asserts the parser returned the expected
   tag (INR for positive, INL for negative) via EVAL_TAC.
 *--------------------------------------------------------------*)

(* Convenient to parse a list of sexpressions for tests *)
Definition fromStringL_def:
  fromStringL s =
    sexp_CASE
    (THE (fromString s)) ARB I
End

Theorem test_bnds:
  (* multi-var happy path *)
  sexp_bnds (fromStringL («((A 0 10) (B 0 10) (C 0 10))»)) =
    INR [(«A»,0,10); («B»,0,10); («C»,0,10)] ∧
  (* negative bounds *)
  sexp_bnds (fromStringL («((X -5 5) (Y -100 -1))»)) =
    INR [(«X»,-5,5); («Y»,-100,-1)] ∧
  (* empty list is fine *)
  sexp_bnds (fromStringL («()»)) = INR [] ∧
  (* wrong arity on a single bound sexpression *)
  sexp_bnds (fromStringL («((X 0))»)) =
    INL («invalid bound sexpression\n») ∧
  (* non-integer bound atom *)
  sexp_bnds (fromStringL («((X zero 10))»)) =
    INL («unable to parse integer bounds\n») ∧
  (* nested Expr in a bound position is invalid *)
  sexp_bnds (fromStringL («((X (0) 10))»)) =
    INL («invalid bound sexpression\n»)
Proof
  EVAL_TAC
QED

Theorem test_linear:
  sexp_constraint_dispatch («lin_equals»)
    (fromStringL («((1 A 2 B) I)»)) =
    INR (Linear (Lin NONE Equal [(1,INL «A»); (2,INL «B»)] (INL «I»))) ∧
  sexp_constraint_dispatch («lin_not_equals_if»)
    (fromStringL («((zz >= 5) (1 A 2 B) I)»)) =
    (INR
     (Linear
        (Lin (SOME (INL (INL «zz»,Lexop GreaterEqual,5))) NotEqual
           [(1,INL «A»); (2,INL «B»)] (INL «I»)))) ∧
  sexp_constraint_dispatch («lin_greater_equal_iff»)
    (fromStringL («((zz = 5) (1 A 2 B) 5)»)) =
    (INR
     (Linear
        (Lin (SOME (INR (INL «zz»,Equal,5))) (Lexop GreaterEqual)
           [(1,INL «A»); (2,INL «B»)] (INR 5)))) ∧
  sexp_constraint_dispatch («lin_less_equal_not»)
    (fromStringL («((1 A -1 B) 1)»)) =
    INR (Linear (Lin NONE (Lexop GreaterThan)
      [(1,INL «A»); (-1,INL «B»)] (INR 1))) ∧
  sexp_constraint_dispatch («lin_less_equal_not_if»)
    (fromStringL («((zz = 1) (1 A -1 B) 1)»)) =
    INR (Linear (Lin (SOME (INL (INL «zz»,Equal,1))) (Lexop GreaterThan)
      [(1,INL «A»); (-1,INL «B»)] (INR 1))) ∧
  sexp_constraint_dispatch («lin_equals_not»)
    (fromStringL («((1 A) 1)»)) =
    INL («unknown linear comparison: equals_not\n»)
Proof
  EVAL_TAC
QED

Theorem test_lex:
  sexp_constraint_dispatch («lex_greater_than»)
    (fromStringL («((A B) (C D))»)) =
    INR (Lexicographical
      (Lex NONE GreaterThan [INL «A»; INL «B»] [INL «C»; INL «D»])) ∧
  sexp_constraint_dispatch («lex_greater_than_if»)
    (fromStringL («((zz >= 5) (A B) (C D))»)) =
    INR (Lexicographical
      (Lex (SOME (INL (INL «zz»,Lexop GreaterEqual,5))) GreaterThan
        [INL «A»; INL «B»] [INL «C»; INL «D»])) ∧
  sexp_constraint_dispatch («lex_less_equal_iff»)
    (fromStringL («((zz = 5) (A B) (C D))»)) =
    INR (Lexicographical
      (Lex (SOME (INR (INL «zz»,Equal,5))) LessEqual
        [INL «A»; INL «B»] [INL «C»; INL «D»])) ∧
  sexp_constraint_dispatch («lex_less_than_not»)
    (fromStringL («((A B C) (D E))»)) =
    INR (Lexicographical
      (Lex NONE GreaterEqual [INL «A»; INL «B»; INL «C»] [INL «D»; INL «E»])) ∧
  sexp_constraint_dispatch («lex_greater_equal_not_if»)
    (fromStringL («((zz = 1) (A B) (C D))»)) =
    INR (Lexicographical
      (Lex (SOME (INL (INL «zz»,Equal,1))) LessThan
        [INL «A»; INL «B»] [INL «C»; INL «D»]))
Proof
  EVAL_TAC
QED

Theorem test_table:
  sexp_constraint_dispatch («table»)
    (fromStringL («(((1 2) (3 4) (5 6)) (A B))»)) =
    INR (Extensional
           (Table [[SOME 1; SOME 2]; [SOME 3; SOME 4]; [SOME 5; SOME 6]]
                  [INL «A»; INL «B»])) ∧
  sexp_constraint_dispatch («table»)
    (fromStringL («(((1 *) (* 2)) (A B))»)) =
    INR (Extensional
           (Table [[SOME 1; NONE]; [NONE; SOME 2]]
                  [INL «A»; INL «B»])) ∧
  (* mixed var/const in the value list *)
  sexp_constraint_dispatch («table»)
    (fromStringL («(((7)) (3))»)) =
    INR (Extensional (Table [[SOME 7]] [INR 3])) ∧
  (* empty body (no rows) is still well-formed *)
  sexp_constraint_dispatch («table»)
    (fromStringL («(() (A))»)) =
    INR (Extensional (Table [] [INL «A»])) ∧
  (* wrong arity *)
  sexp_constraint_dispatch («table»)
    (fromStringL («(((1 2)))»)) =
    INL («table expects 2 args: rows (X1 ... Xn)\n»)
Proof
  EVAL_TAC
QED

Theorem test_regular:
  (* DFA: 2 states, vars A B, accept in state 1 *)
  sexp_constraint_dispatch («regular»)
    (fromStringL («((A B) 2 (((1 1)) ((1 1))) (1))»)) =
    INR (Extensional (Regular [INL «A»; INL «B»] 2 [[(1,1)]; [(1,1)]] [1])) ∧
  (* NFA: multi-target edge, mixed var/const, empty edge list for a state,
     multiple finals *)
  sexp_constraint_dispatch («regular»)
    (fromStringL («((A 3) 3 (((1 1) (1 2)) () ((0 0))) (1 2))»)) =
    INR (Extensional (Regular [INL «A»; INR 3] 3
           [[(1,1); (1,2)]; []; [(0,0)]] [1; 2])) ∧
  (* empty automaton body is well-formed *)
  sexp_constraint_dispatch («regular»)
    (fromStringL («(() 1 () ())»)) =
    INR (Extensional (Regular [] 1 [] [])) ∧
  (* wrong arity *)
  sexp_constraint_dispatch («regular»)
    (fromStringL («((A) 2)»)) =
    INL («regular expects 4 args: (X1 ... Xn) nstates ((edges)...) (f1 ... fk)\n»)
Proof
  EVAL_TAC
QED

Theorem test_mdd:
  (* MDD encoding X0 ≠ X1 over domain 0..2 *)
  sexp_constraint_dispatch («mdd»)
    (fromStringL («((X0 X1) (1 3 1) ((((0 0) (1 1) (2 2))) (((1 0) (2 0)) ((0 0) (2 0)) ((0 0) (1 0)))) (0))»)) =
    INR (Extensional (MDD [INL «X0»; INL «X1»] [1;3;1]
           [[[(0,0);(1,1);(2,2)]];
            [[(1,0);(2,0)]; [(0,0);(2,0)]; [(0,0);(1,0)]]]
           [0])) ∧
  (* two edges on the same symbol out of one node (nondeterministic) *)
  sexp_constraint_dispatch («mdd»)
    (fromStringL («((X0) (1 2) ((((0 0) (0 1)))) (0))»)) =
    INR (Extensional (MDD [INL «X0»] [1;2] [[[(0,0);(0,1)]]] [0])) ∧
  (* wrong arity *)
  sexp_constraint_dispatch («mdd»)
    (fromStringL («((X0) (1 1))»)) =
    INL («mdd expects 4 args: (X1 ... Xn) (n0 ... nk) ((layer-edges)...) (f1 ... fk)\n»)
Proof
  EVAL_TAC
QED

Theorem test_negative_table:
  (* forbidden tuples, with wildcard and mixed var/const scope *)
  sexp_constraint_dispatch («negative_table»)
    (fromStringL («(((1 2) (* 3)) (A B))»)) =
    INR (Extensional
           (NegativeTable [[SOME 1; SOME 2]; [NONE; SOME 3]]
                          [INL «A»; INL «B»])) ∧
  sexp_constraint_dispatch («negative_table»)
    (fromStringL («(((1 2)))»)) =
    INL («negative_table expects 2 args: rows (X1 ... Xn)\n»)
Proof
  EVAL_TAC
QED

Theorem test_smart_table:
  (* a row mixing binary, unary-value, set-in and set-notin entries *)
  sexp_constraint_dispatch («smart_table»)
    (fromStringL
       («((((A < B) (A = 1) (B in (2 4 6)) (C notin (3))) ((A = C))) (A B C))»)) =
    INR (Extensional
           (SmartTable
              [[SCmp (INL «A») (Lexop LessThan) (INL «B»);
                SCmp (INL «A») Equal (INR 1);
                SSet (INL «B») T [2; 4; 6];
                SSet (INL «C») F [3]];
               [SCmp (INL «A») Equal (INL «C»)]])) ∧
  sexp_constraint_dispatch («smart_table»)
    (fromStringL («((()) (A))»)) =
    INR (Extensional (SmartTable [[]])) ∧
  (* lex_smart_table desugars to SmartTable (lex_smart_rows …) *)
  sexp_constraint_dispatch («lex_smart_table»)
    (fromStringL («((A B) (C D))»)) =
    INR (Extensional (LexSmartTable [INL «A»; INL «B»] [INL «C»; INL «D»])) ∧
  (* at_most_one_smart_table desugars to SmartTable (amo_smart_rows …) *)
  sexp_constraint_dispatch («at_most_one_smart_table»)
    (fromStringL («((A B C) 5)»)) =
    INR (Extensional (AtMostOneSmartTable [INL «A»; INL «B»; INL «C»] 5))
Proof
  EVAL_TAC
QED

Theorem test_scheduling:
  (* disjunctive, non-strict: tasks (A B C) with variable widths (W1 2 1) *)
  sexp_constraint_dispatch («disjunctive»)
    (fromStringL («((A B C) (W1 2 1))»)) =
    INR (Scheduling (Disjunctive [INL «A»; INL «B»; INL «C»]
           [INL «W1»; INR 2; INR 1] [INR 1; INR 1; INR 1] F)) ∧
  (* disjunctive_strict sets the strict flag *)
  sexp_constraint_dispatch («disjunctive_strict»)
    (fromStringL («((A B) (1 1))»)) =
    INR (Scheduling (Disjunctive [INL «A»; INL «B»] [INR 1; INR 1]
           [INR 1; INR 1] T)) ∧
  (* disjunctive_optional: presences (P 1 0) *)
  sexp_constraint_dispatch («disjunctive_optional»)
    (fromStringL («((A B C) (W1 2 1) (P 1 0))»)) =
    INR (Scheduling (Disjunctive [INL «A»; INL «B»; INL «C»]
           [INL «W1»; INR 2; INR 1] [INL «P»; INR 1; INR 0] F)) ∧
  (* disjunctive_strict_optional sets the strict flag *)
  sexp_constraint_dispatch («disjunctive_strict_optional»)
    (fromStringL («((A B) (1 0) (P Q))»)) =
    INR (Scheduling (Disjunctive [INL «A»; INL «B»] [INR 1; INR 0]
           [INL «P»; INL «Q»] T)) ∧
  (* disjunctive2d, non-strict: x,y positions and w,h sizes *)
  sexp_constraint_dispatch («disjunctive2d»)
    (fromStringL («((A B) (C D) (2 2) (3 1))»)) =
    INR (Scheduling (Disjunctive2D [INL «A»; INL «B»] [INL «C»; INL «D»]
           [INR 2; INR 2] [INR 3; INR 1] [INR 1; INR 1] F)) ∧
  (* disjunctive2d_strict *)
  sexp_constraint_dispatch («disjunctive2d_strict»)
    (fromStringL («((A) (B) (1) (1))»)) =
    INR (Scheduling (Disjunctive2D [INL «A»] [INL «B»] [INR 1] [INR 1]
           [INR 1] T)) ∧
  (* disjunctive2d_optional: presences (P 0) *)
  sexp_constraint_dispatch («disjunctive2d_optional»)
    (fromStringL («((A B) (C D) (W 2) (1 H) (P 0))»)) =
    INR (Scheduling (Disjunctive2D [INL «A»; INL «B»] [INL «C»; INL «D»]
           [INL «W»; INR 2] [INR 1; INL «H»] [INL «P»; INR 0] F)) ∧
  (* disjunctive2d_strict_optional sets the strict flag *)
  sexp_constraint_dispatch («disjunctive2d_strict_optional»)
    (fromStringL («((A) (B) (0) (1) (P))»)) =
    INR (Scheduling (Disjunctive2D [INL «A»] [INL «B»] [INR 0] [INR 1]
           [INL «P»] T)) ∧
  (* cumulative: tasks (A), widths (1), heights (1), capacity 5 *)
  sexp_constraint_dispatch («cumulative»)
    (fromStringL («((A) (1) (1) 5)»)) =
    INR (Scheduling (Cumulative [INL «A»] [INR 1] [INR 1] [INR 1] (INR 5))) ∧
  (* cumulative_optional: presences (P 1), variable capacity C *)
  sexp_constraint_dispatch («cumulative_optional»)
    (fromStringL («((A B) (2 L) (1 H) (P 1) C)»)) =
    INR (Scheduling (Cumulative [INL «A»; INL «B»] [INR 2; INL «L»]
           [INR 1; INL «H»] [INL «P»; INR 1] (INL «C»)))
Proof
  EVAL_TAC
QED

Theorem test_sorting:
  (* sorted: non-strict, non-descending *)
  sexp_constraint_dispatch («increasing»)
    (fromStringL («((A B C))»)) =
    INR (Sorting (Sorted LessEqual [INL «A»; INL «B»; INL «C»])) ∧
  (* strictly_sorted sets the strict flag *)
  sexp_constraint_dispatch («strictly_increasing»)
    (fromStringL («((A B))»)) =
    INR (Sorting (Sorted LessThan [INL «A»; INL «B»])) ∧
  (* decreasing sets the descending flag *)
  sexp_constraint_dispatch («decreasing»)
    (fromStringL («((A B C))»)) =
    INR (Sorting (Sorted GreaterEqual [INL «A»; INL «B»; INL «C»])) ∧
  (* strictly_decreasing sets both flags *)
  sexp_constraint_dispatch («strictly_decreasing»)
    (fromStringL («((A B))»)) =
    INR (Sorting (Sorted GreaterThan [INL «A»; INL «B»])) ∧
  (* sort: Ys is a non-decreasing permutation of Xs *)
  sexp_constraint_dispatch («sort»)
    (fromStringL («((A B C) (X Y Z))»)) =
    INR (Sorting (Sort [INL «A»; INL «B»; INL «C»] [INL «X»; INL «Y»; INL «Z»])) ∧
  (* arg_sort: Ps are the offset-shifted stable sorted indices *)
  sexp_constraint_dispatch («arg_sort»)
    (fromStringL («((A B C) (P Q R) 1)»)) =
    INR (Sorting (ArgSort [INL «A»; INL «B»; INL «C»] [INL «P»; INL «Q»; INL «R»] 1))
Proof
  EVAL_TAC
QED

Theorem test_precede:
  (* value_precede: chain (1 2) over vars (A B C) *)
  sexp_constraint_dispatch («value_precede»)
    (fromStringL («((1 2) (A B C))»)) =
    INR (Lexicographical (ValuePrecede [1; 2] [INL «A»; INL «B»; INL «C»])) ∧
  (* seq_precede_chain over vars (A B C) *)
  sexp_constraint_dispatch («seq_precede_chain»)
    (fromStringL («((A B C))»)) =
    INR (Lexicographical (SeqPrecedeChain [INL «A»; INL «B»; INL «C»])) ∧
  (* wrong arity is rejected *)
  sexp_constraint_dispatch («seq_precede_chain»)
    (fromStringL («((A) (B))»)) =
    INL («seq_precede_chain expects 1 arg: (x1 ... xn)\n»)
Proof
  EVAL_TAC
QED

Theorem test_array:
  (* element: Xs is the array, (Y off) the indexed variable + offset, Z the result *)
  sexp_constraint_dispatch («element»)
    (fromStringL («((A B C) (I 0) Z)»)) =
    INR (Array (Element [INL «A»; INL «B»; INL «C»] (INL «I», 0) (INL «Z»))) ∧
  (* element with non-zero offset and mixed consts *)
  sexp_constraint_dispatch («element»)
    (fromStringL («((10 20 30) (I 1) Z)»)) =
    INR (Array (Element [INR 10; INR 20; INR 30] (INL «I», 1) (INL «Z»))) ∧
  (* element_2d: 2-row grid *)
  sexp_constraint_dispatch («element_2d»)
    (fromStringL («(((1 2 3) (4 5 6)) (I 0) (J 0) Z)»)) =
    INR (Array (Element2D
                  [[INR 1; INR 2; INR 3]; [INR 4; INR 5; INR 6]]
                  (INL «I», 0) (INL «J», 0) (INL «Z»))) ∧
  (* array_max aggregate *)
  sexp_constraint_dispatch («array_max»)
    (fromStringL («((A B C) Y)»)) =
    INR (Array (ArrayMax [INL «A»; INL «B»; INL «C»] (INL «Y»))) ∧
  (* array_min aggregate *)
  sexp_constraint_dispatch («array_min»)
    (fromStringL («((A B C) Y)»)) =
    INR (Array (ArrayMin [INL «A»; INL «B»; INL «C»] (INL «Y»))) ∧
  (* element wrong arity *)
  sexp_constraint_dispatch («element»)
    (fromStringL («((A B C) (I 0))»)) =
    INL («element expects 3 args: (X0 ... Xn-1) (Y off) Z\n») ∧
  (* array_max wrong arity *)
  sexp_constraint_dispatch («array_max»)
    (fromStringL («((A B C))»)) =
    INL («array aggregate expects 2 args: (X1 ... Xn) Y\n») ∧
  (* bad array index shape (missing offset) *)
  sexp_constraint_dispatch («element»)
    (fromStringL («((A B C) (I) Z)»)) =
    INL («invalid array index; expected (Y offset)\n»)
Proof
  EVAL_TAC
QED

Theorem test_counting:
  (* all_different *)
  sexp_constraint_dispatch («all_different»)
    (fromStringL («((A B C))»)) =
    INR (Counting (AllDifferent [INL «A»; INL «B»; INL «C»])) ∧
  (* nvalue with a constant entry in the list *)
  sexp_constraint_dispatch («nvalue»)
    (fromStringL («((A 3 C) Y)»)) =
    INR (Counting (NValue [INL «A»; INR 3; INL «C»] (INL «Y»))) ∧
  (* count *)
  sexp_constraint_dispatch («count»)
    (fromStringL («((A B C) 7 Z)»)) =
    INR (Counting (Count [INL «A»; INL «B»; INL «C»] (INR 7) (INL «Z»))) ∧
  (* among with a literal integer set *)
  sexp_constraint_dispatch («among»)
    (fromStringL («((A B C) (1 2 3) Y)»)) =
    INR (Counting (Among [INL «A»; INL «B»; INL «C»] [1; 2; 3] (INL «Y»))) ∧
  (* in *)
  sexp_constraint_dispatch («in»)
    (fromStringL («((A B C) X)»)) =
    INR (Counting (In [INL «A»; INL «B»; INL «C»] (INL «X»))) ∧
  (* at_most_one *)
  sexp_constraint_dispatch («at_most_one»)
    (fromStringL («((A B C) V)»)) =
    INR (Counting (AtMostOne [INL «A»; INL «B»; INL «C»] (INL «V»))) ∧
  (* all_different wrong arity *)
  sexp_constraint_dispatch («all_different»)
    (fromStringL («((A B C) Y)»)) =
    INL («all_different expects 1 arg: (X1 ... Xn)\n») ∧
  (* among wrong arity *)
  sexp_constraint_dispatch («among»)
    (fromStringL («((A B) (1 2))»)) =
    INL («among expects 3 args: (X1 ... Xn) (i1 ... im) Y\n») ∧
  (* among with a non-integer in the value set *)
  sexp_constraint_dispatch («among»)
    (fromStringL («((A B) (1 foo 3) Y)»)) =
    INL («expected integer, got: foo\n») ∧
  (* binpacking, variable-loads form *)
  sexp_constraint_dispatch («binpacking»)
    (fromStringL («((I0 I1 I2) (1 2 3) loads (L0 L1 L2))»)) =
    INR (Counting (BinPacking [INL «I0»; INL «I1»; INL «I2»] [1; 2; 3]
           [INL «L0»; INL «L1»; INL «L2»] T)) ∧
  (* binpacking, constant-capacities form *)
  sexp_constraint_dispatch («binpacking»)
    (fromStringL («((I0 I1 I2) (1 2 3) capacities (3 3 3))»)) =
    INR (Counting (BinPacking [INL «I0»; INL «I1»; INL «I2»] [1; 2; 3]
           [INR 3; INR 3; INR 3] F)) ∧
  (* binpacking, unrecognised tag *)
  sexp_constraint_dispatch («binpacking»)
    (fromStringL («((I0) (1) bogus (B0))»)) =
    INL («binpacking tag must be loads or capacities, got: bogus\n») ∧
  (* binpacking wrong arity *)
  sexp_constraint_dispatch («binpacking»)
    (fromStringL («((I0) (1) loads)»)) =
    INL («binpacking expects 4 args: (I1 ... In) (s1 ... sn) loads|capacities (B1 ... Bm)\n»)
Proof
  EVAL_TAC
QED

Theorem test_misc:
  (* circuit *)
  sexp_constraint_dispatch («circuit»)
    (fromStringL («((A B C))»)) =
    INR (Misc (Circuit [INL «A»; INL «B»; INL «C»])) ∧
  (* knapsack *)
  sexp_constraint_dispatch («knapsack»)
    (fromStringL («(((1 2) (3 4)) (X Y) (A B))»)) =
    INR (Misc (Knapsack [[1;2];[3;4]] [INL «X»; INL «Y»] [INL «A»; INL «B»])) ∧
  (* min_distance, no requirements matrix *)
  sexp_constraint_dispatch («min_distance»)
    (fromStringL («((X0 X1) Z ((0 1 3) (1 0 2) (3 2 0)))»)) =
    INR (Misc (MinDistance [INL «X0»; INL «X1»] (INL «Z»)
      [[0;1;3];[1;0;2];[3;2;0]] NONE)) ∧
  (* min_distance, with requirements matrix *)
  sexp_constraint_dispatch («min_distance»)
    (fromStringL («((X0 X1) Z ((0 1 3) (1 0 2) (3 2 0)) ((0 2) (0 0)))»)) =
    INR (Misc (MinDistance [INL «X0»; INL «X1»] (INL «Z»)
      [[0;1;3];[1;0;2];[3;2;0]] (SOME [[0;2];[0;0]]))) ∧
  (* min_distance wrong arity *)
  sexp_constraint_dispatch («min_distance»)
    (fromStringL («((X0 X1) Z)»)) =
    INL («min_distance expects 3 or 4 args: (X1 ... Xn) Z ((d11 ...) ...) [((r11 ...) ...)]\n») ∧
  (* difference, mixing plain and conditional entries *)
  sexp_constraint_dispatch («difference»)
    (fromStringL («(((X Y 1) (Y 3 -1 (Bo = 1))))»)) =
    INR (Misc (Difference [(INL «X», INL «Y», 1, NONE);
                           (INL «Y», INR 3, -1, SOME (INL (INL «Bo», Equal, 1)))])) ∧
  (* difference entry of the wrong length *)
  sexp_constraint_dispatch («difference»)
    (fromStringL («(((X Y)))»)) =
    INL («a difference entry is (X Y d) or (X Y d (Z cmp v))\n») ∧
  (* difference wrong arity *)
  sexp_constraint_dispatch («difference»)
    (fromStringL («((X Y 1) (Y X 1))»)) =
    INL («difference expects 1 arg: ((X Y d [(Z cmp v)]) ...)\n»)
Proof
  EVAL_TAC
QED

Theorem test_graph:
  (* subgraph *)
  sexp_constraint_dispatch («subgraph»)
    (fromStringL («((0 1) (1 2) (N0 N1 N2) (E0 E1))»)) =
    INR (Graph (Subgraph [(0,1); (1,2)]
      [INL «N0»; INL «N1»; INL «N2»] [INL «E0»; INL «E1»])) ∧
  (* subgraph with unequal endpoint lists *)
  sexp_constraint_dispatch («subgraph»)
    (fromStringL («((0 1) (1) (N0 N1) (E0 E1))»)) =
    INL («subgraph needs one from and one to per edge\n») ∧
  (* subgraph with a negative endpoint *)
  sexp_constraint_dispatch («subgraph»)
    (fromStringL («((-1) (1) (N0 N1) (E0))»)) =
    INL («expected nonnegative integer, got: -1\n») ∧
  (* subgraph wrong arity *)
  sexp_constraint_dispatch («subgraph»)
    (fromStringL («((0) (1) (N0 N1))»)) =
    INL («subgraph expects 4 args: (u1 ... uk) (v1 ... vk) (N1 ... Nn) (E1 ... Ek)\n»)
Proof
  EVAL_TAC
QED

Theorem test_prim:
  (* unary *)
  sexp_constraint_dispatch («neg»)
    (fromStringL («(X Y)»)) =
    INR (Prim (Unop Negative (INL «X») (INL «Y»))) ∧
  sexp_constraint_dispatch («abs»)
    (fromStringL («(X Y)»)) =
    INR (Prim (Unop Abs (INL «X») (INL «Y»))) ∧
  (* binary (incl. a mixed var/const arg) *)
  sexp_constraint_dispatch («plus»)
    (fromStringL («(A B C)»)) =
    INR (Prim (Binop Plus (INL «A») (INL «B») (INL «C»))) ∧
  sexp_constraint_dispatch («minus»)
    (fromStringL («(A 3 C)»)) =
    INR (Prim (Binop Minus (INL «A») (INR 3) (INL «C»))) ∧
  sexp_constraint_dispatch («max»)
    (fromStringL («(A B C)»)) =
    INR (Prim (Binop Max (INL «A») (INL «B») (INL «C»))) ∧
  sexp_constraint_dispatch («min»)
    (fromStringL («(A B C)»)) =
    INR (Prim (Binop Min (INL «A») (INL «B») (INL «C»))) ∧
  (* non-linear multiply: X, Y, Z each a variable or constant *)
  sexp_constraint_dispatch («multiply»)
    (fromStringL («(A B C)»)) =
    INR (Prim (Nonlinop Mult (INL «A») (INL «B») (INL «C»))) ∧
  sexp_constraint_dispatch («multiply»)
    (fromStringL («(A B 6)»)) =
    INR (Prim (Nonlinop Mult (INL «A») (INL «B») (INR 6))) ∧
  sexp_constraint_dispatch («multiply»)
    (fromStringL («(A 3 C)»)) =
    INR (Prim (Nonlinop Mult (INL «A») (INR 3) (INL «C»))) ∧
  sexp_constraint_dispatch («multiply»)
    (fromStringL («(A B)»)) =
    INL («non-linear op expects 3 args: X op Y = Z\n») ∧
  (* non-linear divide / modulus: same shape as multiply *)
  sexp_constraint_dispatch («divide»)
    (fromStringL («(A B C)»)) =
    INR (Prim (Nonlinop Div (INL «A») (INL «B») (INL «C»))) ∧
  sexp_constraint_dispatch («divide»)
    (fromStringL («(A 3 C)»)) =
    INR (Prim (Nonlinop Div (INL «A») (INR 3) (INL «C»))) ∧
  sexp_constraint_dispatch («modulus»)
    (fromStringL («(A B C)»)) =
    INR (Prim (Nonlinop Mod (INL «A») (INL «B») (INL «C»))) ∧
  sexp_constraint_dispatch («modulus»)
    (fromStringL («(A B)»)) =
    INL («non-linear op expects 3 args: X op Y = Z\n») ∧
  (* bare comparison *)
  sexp_constraint_dispatch («equals»)
    (fromStringL («(X Y)»)) =
    INR (Prim (Cmpop NONE Equal (INL «X») (INL «Y»))) ∧
  sexp_constraint_dispatch («not_equals»)
    (fromStringL («(X 7)»)) =
    INR (Prim (Cmpop NONE NotEqual (INL «X») (INR 7))) ∧
  (* one-sided reified (_if) *)
  sexp_constraint_dispatch («greater_than_if»)
    (fromStringL («((zz >= 5) X Y)»)) =
    INR (Prim (Cmpop (SOME (INL (INL «zz»,Lexop GreaterEqual,5)))
                     (Lexop GreaterThan) (INL «X») (INL «Y»))) ∧
  (* full reified (_iff) *)
  sexp_constraint_dispatch («less_equal_iff»)
    (fromStringL («((zz = 5) X Y)»)) =
    INR (Prim (Cmpop (SOME (INR (INL «zz»,Equal,5)))
                     (Lexop LessEqual) (INL «X») (INL «Y»))) ∧
  (* negated (_not, _not_if, _not_iff): the opposite comparison *)
  sexp_constraint_dispatch («less_than_not»)
    (fromStringL («(X Y)»)) =
    INR (Prim (Cmpop NONE (Lexop GreaterEqual) (INL «X») (INL «Y»))) ∧
  sexp_constraint_dispatch («greater_than_not_if»)
    (fromStringL («((zz = 1) X 3)»)) =
    INR (Prim (Cmpop (SOME (INL (INL «zz»,Equal,1)))
                     (Lexop LessEqual) (INL «X») (INR 3))) ∧
  sexp_constraint_dispatch («less_equal_not_iff»)
    (fromStringL («((zz = 1) X Y)»)) =
    INR (Prim (Cmpop (SOME (INR (INL «zz»,Equal,1)))
                     (Lexop GreaterThan) (INL «X») (INL «Y»))) ∧
  (* equality has no _not form *)
  sexp_constraint_dispatch («equals_not»)
    (fromStringL («(X Y)»)) =
    INL («unsupported constraint: equals_not\n») ∧
  (* fallback: unrecognised ctype *)
  sexp_constraint_dispatch («weird»)
    (fromStringL («(X Y)»)) =
    INL («unsupported constraint: weird\n») ∧
  (* fallback keeps the full original name, including any _if/_iff suffix *)
  sexp_constraint_dispatch («weird_if»)
    (fromStringL («((zz = 1) X Y)»)) =
    INL («unsupported constraint: weird_if\n»)
Proof
  EVAL_TAC
QED

Theorem test_logical:
  (* and: three-term list *)
  sexp_constraint_dispatch («and»)
    (fromStringL («(((A >= 1) (B = 2) (C != 0)) (D >= 1))»)) =
    INR (Logical (And
      [(INL «A»,Lexop GreaterEqual,1); (INL «B»,Equal,2);
       (INL «C»,NotEqual,0)]
      (INR (INL «D»,Lexop GreaterEqual,1)))) ∧
  (* and: empty Xs list is well-formed *)
  sexp_constraint_dispatch («and»)
    (fromStringL («(() (D >= 1))»)) =
    INR (Logical (And [] (INR (INL «D»,Lexop GreaterEqual,1)))) ∧
  (* or: constant operand (cf. GCS TrueLiteral) and < result *)
  sexp_constraint_dispatch («or»)
    (fromStringL («(((A <= 5) (1 >= 1)) (C < 3))»)) =
    INR (Logical (Or
      [(INL «A»,Lexop LessEqual,5); (INR 1,Lexop GreaterEqual,1)]
      (INR (INL «C»,Lexop LessThan,3)))) ∧
  (* and_if: one-sided, the GCS #1417 example *)
  sexp_constraint_dispatch («and_if»)
    (fromStringL («(((A >= 1) (B != 2)) (C = 1))»)) =
    INR (Logical (And
      [(INL «A»,Lexop GreaterEqual,1); (INL «B»,NotEqual,2)]
      (INL (INL «C»,Equal,1)))) ∧
  (* and_if: empty Xs list is well-formed *)
  sexp_constraint_dispatch («and_if»)
    (fromStringL («(() (D >= 1))»)) =
    INR (Logical (And [] (INL (INL «D»,Lexop GreaterEqual,1)))) ∧
  (* or_if: one-sided, the GCS #1417 example *)
  sexp_constraint_dispatch («or_if»)
    (fromStringL («(((A >= 2) (B = 0)) (C = 1))»)) =
    INR (Logical (Or
      [(INL «A»,Lexop GreaterEqual,2); (INL «B»,Equal,0)]
      (INL (INL «C»,Equal,1)))) ∧
  (* or_if: wrong arity — missing Y *)
  sexp_constraint_dispatch («or_if»)
    (fromStringL («(((A >= 1)))»)) =
    INL («logical expects 2 args: ((Z cmp v) ...) (Y cmp v)\n») ∧
  (* parity: two-term list *)
  sexp_constraint_dispatch («parity»)
    (fromStringL («(((A > 0) (B > 0)) (Y = 1))»)) =
    INR (Logical (Parity
      [(INL «A»,Lexop GreaterThan,0); (INL «B»,Lexop GreaterThan,0)]
      (INL «Y»,Equal,1))) ∧
  (* strict: bare atom operands are rejected *)
  sexp_constraint_dispatch («and»)
    (fromStringL («((A B) Y)»)) =
    INL («invalid reify tuple; expected (Z cmp v)\n») ∧
  (* strict: bare atom result is rejected *)
  sexp_constraint_dispatch («and»)
    (fromStringL («(((A >= 1)) Y)»)) =
    INL («invalid reify tuple; expected (Z cmp v)\n») ∧
  (* and: wrong arity — missing Y *)
  sexp_constraint_dispatch («and»)
    (fromStringL («(((A >= 1) (B >= 1)))»)) =
    INL («logical expects 2 args: ((Z cmp v) ...) (Y cmp v)\n») ∧
  (* parity_system: two rows *)
  sexp_constraint_dispatch («parity_system»)
    (fromStringL («((((A = 1) (B = 1)) ((B != 0))))»)) =
    INR (Logical (ParitySystem
      [[(INL «A», Equal, 1); (INL «B», Equal, 1)];
       [(INL «B», NotEqual, 0)]])) ∧
  (* parity_system wrong arity *)
  sexp_constraint_dispatch («parity_system»)
    (fromStringL («(((A = 1)) ((B = 1)))»)) =
    INL («parity_system expects 1 arg: (((Z cmp v) ...) ...)\n»)
Proof
  EVAL_TAC
QED

Theorem test_channeling:
  (* basic inverse: zero offsets, length-3 lists *)
  sexp_constraint_dispatch («inverse»)
    (fromStringL («(((A B C) 0) ((P Q R) 0))»)) =
    INR (Channeling (Inverse ([INL «A»; INL «B»; INL «C»],0)
                              ([INL «P»; INL «Q»; INL «R»],0))) ∧
  (* non-zero matching offsets *)
  sexp_constraint_dispatch («inverse»)
    (fromStringL («(((A B) 1) ((P Q) 1))»)) =
    INR (Channeling (Inverse ([INL «A»; INL «B»],1)
                              ([INL «P»; INL «Q»],1))) ∧
  (* asymmetric offsets (offx ≠ offy) *)
  sexp_constraint_dispatch («inverse»)
    (fromStringL («(((X Y Z) 0) ((U V W) 1))»)) =
    INR (Channeling (Inverse ([INL «X»; INL «Y»; INL «Z»],0)
                              ([INL «U»; INL «V»; INL «W»],1))) ∧
  (* wrong arity — only one grouped arg *)
  sexp_constraint_dispatch («inverse»)
    (fromStringL («(((A B C) 0))»)) =
    INL («inverse expects 2 grouped args: ((X1 ... Xn) offx) ((Y1 ... Ym) offy)\n») ∧
  (* malformed first group — three atoms instead of (list offset) *)
  sexp_constraint_dispatch («inverse»)
    (fromStringL («((A B C) ((P Q R) 0))»)) =
    INL («expected (list offset)\n») ∧
  (* non-integer offset *)
  sexp_constraint_dispatch («inverse»)
    (fromStringL («(((A B C) foo) ((P Q R) 0))»)) =
    INL («expected integer, got: foo\n») ∧
  (* inverse_injective *)
  sexp_constraint_dispatch («inverse_injective»)
    (fromStringL («(((A B) 0) ((P Q R) 1))»)) =
    INR (Channeling (InverseInjective ([INL «A»; INL «B»],0)
                                       ([INL «P»; INL «Q»; INL «R»],1))) ∧
  (* inverse_injective wrong arity *)
  sexp_constraint_dispatch («inverse_injective»)
    (fromStringL («(((A B) 0))»)) =
    INL («inverse_injective expects 2 grouped args: ((X1 ... Xn) offx) ((Y1 ... Ym) offy)\n»)
Proof
  EVAL_TAC
QED

Theorem test_cp_inst:
  (* full instance: variables + constraints + minimize objective *)
  parse_cp_inst («((version 1) (variables (X 0 10) (Y 0 10)) (constraints (c1 plus X Y X) (c2 equals X 3)) (prob_type (minimize X)))») =
    INR ([(«X»,0,10); («Y»,0,10)],
         [(«c1», Prim (Binop Plus (INL «X») (INL «Y») (INL «X»)));
          («c2», Prim (Cmpop NONE Equal (INL «X») (INR 3)))],
         Minimize «X») ∧
  (* enumeration *)
  parse_cp_inst («((version 1) (variables (X 0 10) (Y 0 10)) (constraints (c1 plus X Y X) (c2 equals X 3)) (prob_type enumerate))») =
    INR ([(«X»,0,10); («Y»,0,10)],
         [(«c1», Prim (Binop Plus (INL «X») (INL «Y») (INL «X»)));
          («c2», Prim (Cmpop NONE Equal (INL «X») (INR 3)))],
         Enumerate [«X»;«Y»]) ∧
  (* empty problem, decision *)
  parse_cp_inst («((version 1) (variables) (constraints) (prob_type decide))») =
    INR ([], [], Decide) ∧
  (* maximize *)
  parse_cp_inst («((version 1) (variables (A 0 5)) (constraints (c all_different (A))) (prob_type (maximize A)))») =
    INR ([(«A»,0,5)],
         [(«c», Counting (AllDifferent [INL «A»]))],
         Maximize «A») ∧
  (* constraint-level error propagates through cp_inst *)
  parse_cp_inst («((version 1) (variables) (constraints (c unknown X Y)) (prob_type decide))») =
    INL («unsupported constraint: unknown\n») ∧
  (* malformed problem-type spec *)
  parse_cp_inst («((version 1) (variables) (constraints) (prob_type minimize X))») =
    INL («invalid problem type sexpression\n») ∧
  (* wrong version *)
  parse_cp_inst («((version 2) (variables) (constraints) (prob_type decide))») =
    INL («expected (version 1)\n») ∧
  (* misspelled section keyword *)
  parse_cp_inst («((version 1) (vars) (constraints) (prob_type decide))») =
    INL («expected (variables ...)\n») ∧
  (* wrong number of top-level sections *)
  parse_cp_inst («((version 1) (variables) (constraints))») =
    INL («invalid sexpression for top-level CP instance\n») ∧
  (* top-level sexpression must be the four-section Expr *)
  parse_cp_inst («foo») =
    INL («invalid sexpression for top-level CP instance\n») ∧
  (* malformed s-expression (unbalanced parens) → parse failure *)
  parse_cp_inst («(()») =
    INL («sexp parse failure\n») ∧
  (* duplicate constraint names rejected *)
  parse_cp_inst («((version 1) (variables (X 0 2) (Y 0 2) (Z 0 2)) (constraints (c equals X Y) (c equals X Z)) (prob_type decide))») =
    INL («duplicate constraint names\n»)
Proof
  EVAL_TAC
QED

