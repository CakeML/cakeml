(*
  Definition of CP problem syntax and semantics
*)
Theory cp
Libs
  preamble
Ancestors
  mlint pbc sorting

(***
  Syntax for CP constraints
***)

(* In many CP constraints, we can flexibly write either a variable or constant
  in places where either one makes sense; 'a varc is the type of this. *)
Type varc[pp] = ``: 'a + int``;

(* Unary primitive operations *)
Datatype:
  prim_unop = Negative | Abs
End

(* Binary primitive operations *)
Datatype:
  prim_binop = Plus | Minus | Min | Max
End

(* Nonlinear operations *)
Datatype:
  prim_nlop =
    (* Mult : X * Y = Z *)
    Mult
    (* Div : X quot Y = Z (truncated division) *)
  | Div
    (* Mod : X rem Y = Z (truncated remainder, sign of X) *)
  | Mod
End

(* Lexicographical operations *)
Datatype:
  lexop = GreaterEqual | GreaterThan | LessEqual | LessThan
End

(* Comparison operations *)
Datatype:
  cmpop = Lexop lexop | Equal | NotEqual
End

(* Reification conditions *)
Type reify_cmp[pp] = ``: ('a varc # cmpop # int)``;

(* The reification attached to a given constraint can be:
  NONE : no reification
  INL Z : one-sided reification ->
  INR Z : full reification <-> *)
Type reify[pp] = ``: ('a reify_cmp + 'a reify_cmp) option``;

(* For binary operations, we have the arguments
  to the operations followed by the RHS,
  e.g., Plus X Y Z means: X + Y = Z

  For the reified cmpops, the names are appended
  with _if or _iff, e.g.:
  equal_if
  equal_iff *)
Datatype:
  prim_constr =
    (* op X Y : op X = Y *)
  | Unop prim_unop ('a varc) ('a varc)
    (* Binop op X Y Z : X op Y = Z *)
  | Binop prim_binop ('a varc) ('a varc) ('a varc)
    (* Nonlinop op X Y Z : X op Y = Z *)
  | Nonlinop prim_nlop ('a varc) ('a varc) ('a varc)
    (* Cmpop reif op X Y : reify(X cmp Y) *)
  | Cmpop ('a reify) cmpop ('a varc) ('a varc)
End

Datatype:
  counting_constr =
    (* AllEqual Xs *)
  | AllEqual ('a varc list)
    (* AllDifferentExcept Xs iS *)
  | AllDifferentExcept ('a varc list) (int list)
    (* SymmetricAllDifferent (Xs,i) *)
  | SymmetricAllDifferent ('a varc list # int)
    (* NValue Xs Y : Y is num. distinct in Xs *)
  | NValue ('a varc list) ('a varc)
    (* Count Xs Y Z : Z is num. times Y appears in Xs *)
  | Count ('a varc list) ('a varc) ('a varc)
    (* Among Xs iS Y : Y is how many times the values in iS (as set)
       appear in Xs *)
  | Among ('a varc list) (int list) ('a varc)
    (* In Xs Y: Y is in Xs *)
  | In ('a varc list) ('a varc)
    (* AtMostOne Xs Y : at most one of Xs equals the value Y *)
  | AtMostOne ('a varc list) ('a varc)
    (* GlobalCardinality Xs vs Cs clsd : for each j, count variable Cs[j]
       equals the number of Xs taking the (constant) cover value vs[j].
       clsd ⇒ every Xs[i] additionally takes some value in vs. *)
  | GlobalCardinality ('a varc list) (int list) ('a varc list) bool
    (* BinPacking Xs sizes Bs lds : item i, of size sizes[i], is in bin
       Xs[i] (0 ≤ Xs[i] < LENGTH Bs).
       The load of bin b is Σ {sizes[i] | Xs[i] = b} and its capacity is Bs[b].
       With the "capacities" keyword (lds = F), we enforce load ≤ capacity.
       With the "loads" keyword (lds = T), we enforce load = capacity. *)
  | BinPacking ('a varc list) (num list) ('a varc list) bool
End

Overload AllDifferent = ``λXs. AllDifferentExcept Xs []``;

(* A linear term in CP is a list of pairs of
  (i,vc) where i is an integer coefficient and vc is var/const. *)
Type iclin_term[pp] = ``:(int # 'a varc) list ``

(* The op is prefixed with "linear_" and follows the usual rules for
  reification, e.g.: lin_equal_if ((1 X) (2 5) ...) 5 *)
Datatype:
  linear_constr = Lin ('a reify) cmpop ('a iclin_term) ('a varc)
End

(* The second value is the offset to interpret this index *)
Type array_ind[pp] = ``:('a varc # int)``

Datatype:
  array_constr =
    (* Element Xs Y Z : Xs[Y] = Z *)
  | Element ('a varc list) ('a array_ind) ('a varc)
    (* Element2D Xs Y1 Y2 Z : Xs[Y1][Y2] = Z *)
  | Element2D ('a varc list list) ('a array_ind) ('a array_ind) ('a varc)
    (* ArrayMax Xs Y : Y = max(Xs) *)
  | ArrayMax ('a varc list) ('a varc)
    (* ArrayMin Xs Y : Y = min(Xs) *)
  | ArrayMin ('a varc list) ('a varc)
  (* TODO: future work, not yet in solver
    (* ArrayArgMax Xs Y : Xs[Y] = max(Xs), and Y is leftmost such element *)
  | ArrayArgMax ('a varc list) ('a array_ind)
    (* ArrayArgMin Xs Y : Xs[Y] = max(Xs), and Y is leftmost such element *)
  | ArrayArgMin ('a varc list) ('a array_ind)
  *)
End

(* A smart_entry is one condition in a smart-table row:
   SCmp v1 cmp v2 : v1 <cmp> v2 — either operand may be a varc,
                    so this also covers the var-vs-constant form ;
   SSet v b vs    : v ∈ vs (b=T) / v ∉ vs (b=F). *)
Datatype:
  smart_entry =
    SCmp ('a varc) cmpop ('a varc)
  | SSet ('a varc) bool (int list)
End

(* NONE represents a wildcard entry for that element *)
Datatype:
  extensional_constr =
    (* Table: assignment must match one of the rows *)
    Table ((int option) list list) ('a varc list)
    (* Regular Xs nstates trans finals :
       Xs (read as a value string) is accepted by the NFA with states
       0..nstates-1, start state 0, transition relation trans
       (EL q trans = list of (symbol,target) edges out of state q),
       and accepting set finals. *)
  | Regular ('a varc list) num ((int # num) list list) (num list)
    (* NegativeTable: the assignment must NOT match any forbidden tuple. *)
  | NegativeTable ((int option) list list) ('a varc list)
    (* SmartTable rows: holds iff some row's entries all hold. *)
  | SmartTable (('a smart_entry) list list)
    (* MDD Xs npl trans finals :
       Xs (read as a value string) labels a path through the decision diagram.
       - The diagram has n+1 layers (0 to n, n = LENGTH Xs).
       - Each layer 0 ≤ i ≤ n has npl[i] nodes;
         the path starts at node 0 of layer 0.
       - Given any (v,q') in EL q (EL i trans) we can follow the value v to
         node q' in layer i+1; this may be nondeterministic.
       - The path ends at an accepting node in finals (in the final layer). *)
  | MDD ('a varc list) (num list) ((int # num) list list list) (num list)
End

(* The LexSmartTable and AtMostOneSmartTable constraints are implemented as
SmartTable overloads. We first define some helpers. *)

(* Given a list [(X1,Y1); (X2;Y2); ... ; (Xn,Yn)],
  This produces:
    [
      [X1 > Y1];
      [X1 = Y1; X2 > Y2];
      [X1 = Y1; X2 > Y2; X3 = Y3];
      ...
    ]
  i.e., the expansion of Lex> into its individual rows. *)
Definition lex_rows_aux_def:
  (lex_rows_aux acc [] = []) ∧
  (lex_rows_aux acc ((X,Y)::rest) =
    (acc ++ [SCmp X (Lexop GreaterThan) Y]) ::
      lex_rows_aux (acc ++ [SCmp X Equal Y]) rest)
End

Definition lex_smart_rows_def:
  lex_smart_rows Xs Ys =
  let
    lXs = LENGTH Xs ;
    lYs = LENGTH Ys ;
      n = MIN lXs lYs ;
     zs = ZIP (TAKE n Xs, TAKE n Ys)
  in
    lex_rows_aux [] zs ++
    (if lXs > lYs
     then [MAP (λ(X,Y). SCmp X Equal Y) zs]
     else [])
End

(* Given a list [X1; X2; ... Xn],
  This produces:
    [
      [X2 ≠ v; X3 ≠ v; ... ; Xn ≠ v];
      [X1 ≠ v; X3 ≠ v; ... ; Xn ≠ v];
      [X1 ≠ v; X2 ≠ v; ... ; Xn ≠ v];
      ...
      [X1 ≠ v; X2 ≠ v; ... ; X{n-1} ≠ v];
    ]
  i.e., the expansion of Lex> into its individual rows. *)
Definition amo_rows_aux_def:
  (amo_rows_aux pre [] v = []) ∧
  (amo_rows_aux pre (x::rest) v =
    (pre ++ MAP (λz. SCmp z NotEqual (INR v)) rest)
    :: amo_rows_aux (pre ++ [SCmp x NotEqual (INR v)]) rest v)
End

Definition amo_smart_rows_def:
  amo_smart_rows Xs v =
  if LENGTH Xs < 2 then [[]]
  else amo_rows_aux [] Xs v
End

(*
  LexSmartTable Xs Ys (Xs >_lex Ys, strict) and
  AtMostOneSmartTable Xs v (≤1 of Xs equals v) are pseudo-constructors.

  The syntax directly desugars to a SmartTable.

  That the desugared rows reproduce the intended predicate (lex_sem /
  at_most_one_sem) is lex_smart_table_bridge / amo_smart_table_bridge in
  cp_to_ilp_extensional. *)
Overload LexSmartTable = ``λXs Ys. SmartTable (lex_smart_rows Xs Ys)``;
Overload AtMostOneSmartTable = ``λXs v. SmartTable (amo_smart_rows Xs v)``;

Datatype:
  logical_constr =
    (* Operands are reification terms (Z,cmp,v), read as: varc Z cmp v.
       And Xs (INL Y) : Y ⇒ And_i X_i
       And Xs (INR Y) : Y ⇔ And_i X_i *)
    And ('a reify_cmp list) ('a reify_cmp + 'a reify_cmp)
    (* Or Xs (INL Y) : Y ⇒ Or_i X_i
       Or Xs (INR Y) : Y ⇔ Or_i X_i *)
  | Or ('a reify_cmp list) ('a reify_cmp + 'a reify_cmp)
    (* Parity Xs Y : Y ⇔ odd number of X_i hold *)
  | Parity ('a reify_cmp list) ('a reify_cmp)
    (* ParitySystem Xss : in each row Xs of Xss, an odd number of X_i hold *)
  | ParitySystem ('a reify_cmp list list)
End

(* The op is prefixed with "lex_", e.g.: lex_less_than (X Y Z) (A B C).*)
Datatype:
  lexicographical_constr =
    Lex ('a reify) lexop ('a varc list) ('a varc list)
    (* ValuePrecede chain Xs : along chain, each value's first occurrence in
       Xs strictly precedes its successors. *)
  | ValuePrecede (int list) ('a varc list)
    (* SeqPrecedeChain Xs : the implicit chain 1,2,3,…; a value k may occur
       only if k−1 occurs earlier. *)
  | SeqPrecedeChain ('a varc list)
End

Datatype:
  channeling_constr =
    (* Second arg is inverse of first when viewed
      as functions; second arg in each pair is the index *)
    Inverse ('a varc list # int) ('a varc list # int)
    (* InverseInjective (Xs,offx) (Ys,offy) : Xs maps injectively into the
      indices of Ys, and Ys maps each such index back *)
  | InverseInjective ('a varc list # int) ('a varc list # int)
End

Datatype:
  misc_constr =
    (* List is a successor encoding, 0 indexed *)
    Circuit ('a varc list)
    (* General Knapsack *)
  | Knapsack (int list list) ('a varc list) ('a varc list)
    (* Min-distance between designated sites, optional pairwise requirements *)
  | MinDistance ('a varc list) ('a varc) (num list list) ((int list list) option)
    (* Difference ds : each (X,Y,d,Zr) in ds is X − Y ≤ d,
       reified by Zr *)
  | Difference (('a varc # 'a varc # int # 'a reify) list)
End

Datatype:
  scheduling_constr =
    (* Disjunctive Xs Ws Ps strct :
      tasks Xs[i] with width Ws[i] and presence Ps[i], placed on a
      line with no overlaps. strct keeps zero-length tasks;
      otherwise they are dropped. *)
    Disjunctive ('a varc list) ('a varc list) ('a varc list) bool
    (* Disjunctive2D Xs Ys Ws Hs Ps strct :
      tasks (Xs[i],Ys[i]) with rectangle Ws[i] by Hs[i] and presence Ps[i]
      strct keeps degenerate (zero-area) tasks/rectangles.
      Additionally, the 2D case supports general-valued Ws, Hs *)
  | Disjunctive2D ('a varc list) ('a varc list)
                  ('a varc list) ('a varc list)
                  ('a varc list) bool
    (* Cumulative Xs Ws Hs Ps cap :
      tasks Xs[i] with width Ws[i] and height Hs[i] and presence Ps[i].
      Height at each time point must not exceed cap *)
  | Cumulative ('a varc list) ('a varc list) ('a varc list)
               ('a varc list) ('a varc)
End

Datatype:
  sorting_constr =
    (* Sorted lex Xs :
       the sequence Xs is sorted according to the lexicographical order. *)
    Sorted lexop ('a varc list)
    (* Sort Xs Ys : Ys is a non-decreasing permutation of Xs. *)
  | Sort ('a varc list) ('a varc list)
    (* ArgSort Xs Ps offset : Ps are the (offset-shifted) indices that
       stably sort Xs, i.e. Ps lists Xs's positions in stable-sorted order. *)
  | ArgSort ('a varc list) ('a varc list) int
End

(* Graphs have nodes 0,1,…,n-1 and a list of edges (u,v);
   0/1 variables Ns and Es select nodes and edges. *)
Datatype:
  graph_constr =
    (* Subgraph Edges Ns Es : every selected edge has both
       of its endpoints selected *)
    Subgraph ((num # num) list) ('a varc list) ('a varc list)
End

Datatype:
  constraint =
  | Prim ('a prim_constr)
  | Counting ('a counting_constr)
  | Linear ('a linear_constr)
  | Array ('a array_constr)
  | Extensional ('a extensional_constr)
  | Logical ('a logical_constr)
  | Lexicographical ('a lexicographical_constr)
  | Channeling ('a channeling_constr)
  | Misc ('a misc_constr)
  | Scheduling ('a scheduling_constr)
  | Sorting ('a sorting_constr)
  | Graph ('a graph_constr)
End

(***
  Semantics for CP constraints
***)

(* An assignment in CP is integer-valued.
  Throughout, 'a is the type of variables. *)
Type assignment[pp] = ``:('a -> int)``;

(* Value of a varc under an assignment w *)
Definition varc_def:
  varc (w:'a assignment) (vc:'a varc) =
  case vc of
    INL v => w v
  | INR c => c
End

(***
  prim_constr
***)
Definition unop_val_def:
  unop_val unop x =
  case unop of
    Negative => - x
  | Abs => ABS x
End

Definition unop_sem_def:
  unop_sem unop X Y w ⇔
  unop_val unop (varc w X) = varc w Y
End

Definition binop_val_def:
  binop_val bop x y =
  case bop of
    Plus => x + y
  | Minus => x - y
  | Min => int_min x y
  | Max => int_max x y
End

Definition binop_sem_def:
  binop_sem bop X Y Z w ⇔
  let x = varc w X in
  let y = varc w Y in
  let z = varc w Z in
  binop_val bop x y = z
End

Definition nlop_val_def:
  nlop_val nlop (x:int) y =
  case nlop of
    Mult => x * y
  | Div => x quot y
  | Mod => x rem y
End

(* Div/Mod are only defined for a nonzero divisor. *)
Definition guard_nlop_def:
  guard_nlop nlop (y:int) ⇔
  case nlop of
    Div => y ≠ 0
  | Mod => y ≠ 0
  | _ => T
End

Definition nlop_sem_def:
  nlop_sem nlop X Y Z w ⇔
  let
    x = varc w X;
    y = varc w Y;
    z = varc w Z
  in
    guard_nlop nlop y ∧ nlop_val nlop x y = z
End

Definition lexop_val_def[simp]:
  lexop_val lex (x:int) (y:int) =
  case lex of
  | GreaterEqual => x ≥ y
  | GreaterThan => x > y
  | LessEqual => x ≤ y
  | LessThan => x < y
End

(* The comparison that holds exactly when the given one fails;
  the <cmp>_not keywords parse to it *)
Definition negate_lexop_def:
  negate_lexop GreaterEqual = LessThan ∧
  negate_lexop GreaterThan = LessEqual ∧
  negate_lexop LessEqual = GreaterThan ∧
  negate_lexop LessThan = GreaterEqual
End

Theorem lexop_val_negate:
  lexop_val (negate_lexop c) x y ⇔ ¬lexop_val c x y
Proof
  Cases_on`c`>>simp[negate_lexop_def]>>
  intLib.ARITH_TAC
QED

Definition cmpop_val_def:
  cmpop_val cmp x (y:int) =
  case cmp of
    Equal => x = y
  | NotEqual => x ≠ y
  | Lexop lex => lexop_val lex x y
End

Definition reify_cmp_val_def[simp]:
  reify_cmp_val w (Z,cmp,v) =
    cmpop_val cmp (varc w Z) v
End

(* Helper to define reifications.
  NONE : no reification
  INL Z : one-sided reification
  INR Z : full reification *)
Definition reify_sem_def:
  reify_sem Zr w b ⇔
  case Zr of
    NONE => b
  | SOME (INL reif) => reify_cmp_val w reif ⇒ b
  | SOME (INR reif) => reify_cmp_val w reif ⇔ b
End

Definition cmpop_sem_def:
  cmpop_sem Zr cmp X Y w ⇔
  let
    x = varc w X;
    y = varc w Y
  in
    reify_sem Zr w (cmpop_val cmp x y)
End

(* <cmp>_not, <cmp>_not_if, <cmp>_not_iff: the reified negation *)
Theorem cmpop_sem_negate:
  cmpop_sem Zr (Lexop (negate_lexop c)) X Y w ⇔
  reify_sem Zr w (¬cmpop_sem NONE (Lexop c) X Y w)
Proof
  simp[cmpop_sem_def,cmpop_val_def,lexop_val_negate,reify_sem_def]
QED

Definition prim_constr_sem_def:
  prim_constr_sem c w ⇔
  case c of
    Unop uop X Y => unop_sem uop X Y w
  | Binop bop X Y Z => binop_sem bop X Y Z w
  | Nonlinop nlop X Y Z => nlop_sem nlop X Y Z w
  | Cmpop Zr cmp X Y => cmpop_sem Zr cmp X Y w
End

(***
  counting_constr
***)
Definition all_equal_sem_def:
  all_equal_sem Xs w ⇔
    ∃v. EVERY (λX. varc w X = v) Xs
End

Definition all_different_except_sem_def:
  all_different_except_sem Xs iS w ⇔
    ALL_DISTINCT (FILTER (λv. ¬ MEM v iS) (MAP (varc w) Xs))
End

Definition symmetric_all_different_sem_def:
  symmetric_all_different_sem (Xs,start) w ⇔
  let n = LENGTH Xs in
    (* (a) every value lies in [start, start+n) *)
    EVERY (λX. start ≤ varc w X ∧ varc w X < start + &n) Xs ∧
    (* (b) self-inverse: position (Xs[i] − start) names i back *)
    (∀i. i < n ⇒
       varc w (EL (Num (varc w (EL i Xs) − start)) Xs) = &i + start)
End

Definition n_value_sem_def:
  n_value_sem Xs Y w ⇔
  (varc w Y ≥ 0 ∧
    (Num $ varc w Y =
    CARD $ set (MAP (varc w) Xs)))
End

Definition count_sem_def:
  count_sem Xs Y Z w ⇔
  (varc w Z =
    iSUM $ MAP (λX. b2i (varc w X = varc w Y)) Xs)
End

Definition among_sem_def:
  among_sem Xs iS Y w ⇔
  (varc w Y =
    iSUM $ MAP (λX. b2i (varc w X ∈ set iS)) Xs)
End

Definition in_sem_def:
  in_sem Xs Y w ⇔
    MEM (varc w Y) (MAP (varc w) Xs)
End

Definition at_most_one_sem_def:
  at_most_one_sem Xs Y w ⇔
  iSUM (MAP (λX. b2i (varc w X = varc w Y)) Xs) ≤ 1
End

Definition global_cardinality_sem_def:
  global_cardinality_sem Xs vs Cs clsd w ⇔
  (* for each cover value vs[j], count variable Cs[j] holds its multiplicity *)
  LIST_REL
    (λv C. varc w C = iSUM (MAP (λX. b2i (varc w X = v)) Xs)) vs Cs ∧
  (* clsd: every variable takes some cover value *)
  (clsd ⇒ EVERY (λX. MEM (varc w X) vs) Xs)
End

(* The sum of the sizes s over the (item,size) pairs (X,s) in Xsz whose
   item X is in bin b *)
Definition bin_load_def:
  bin_load b Xsz w =
  iSUM $ MAP (λ(X,s). b2i (varc w X = &b) * &s) Xsz
End

(* Every item is in one of the bins 0..LENGTH Bs-1, and the load of each
   bin b is at most Bs[b], and equals Bs[b] when lds *)
Definition binpacking_sem_def:
  binpacking_sem Xs sizes Bs lds w ⇔
  LENGTH Xs = LENGTH sizes ∧
  EVERY (λX. 0 ≤ varc w X ∧ Num (varc w X) < LENGTH Bs) Xs ∧
  ∀b. b < LENGTH Bs ⇒
    let ld = bin_load b (ZIP (Xs,sizes)) w; r = varc w (EL b Bs) in
    ld ≤ r ∧ (lds ⇒ r ≤ ld)
End

Definition counting_constr_sem_def:
  counting_constr_sem c w ⇔
  case c of
    AllEqual Xs => all_equal_sem Xs w
  | AllDifferentExcept Xs iS => all_different_except_sem Xs iS w
  | SymmetricAllDifferent p => symmetric_all_different_sem p w
  | NValue Xs Y => n_value_sem Xs Y w
  | Count Xs Y Z => count_sem Xs Y Z w
  | Among Xs iS Y => among_sem Xs iS Y w
  | In Y Xs => in_sem Y Xs w
  | AtMostOne Xs Y => at_most_one_sem Xs Y w
  | GlobalCardinality Xs vs Cs clsd => global_cardinality_sem Xs vs Cs clsd w
  | BinPacking Xs sizes Bs lds => binpacking_sem Xs sizes Bs lds w
End

(***
  linear_constr
***)
Definition eval_icterm_def[simp]:
  eval_icterm w (c:int,X) = c * varc w X
End

Definition eval_iclin_term_def:
  eval_iclin_term w (xs:'a iclin_term) =
    iSUM (MAP (eval_icterm w) xs)
End

(* Refied linear comparison of (LHS linear term) to RHS varc *)
Definition lin_sem_def:
  lin_sem Zr cmp cXs Y w ⇔
  reify_sem Zr w
  (cmpop_val cmp
    (eval_iclin_term w cXs)
    (varc w Y))
End

(* lin_<cmp>_not, lin_<cmp>_not_if, lin_<cmp>_not_iff: the reified negation *)
Theorem lin_sem_negate:
  lin_sem Zr (Lexop (negate_lexop c)) cXs Y w ⇔
  reify_sem Zr w (¬lin_sem NONE (Lexop c) cXs Y w)
Proof
  simp[lin_sem_def,cmpop_val_def,lexop_val_negate,reify_sem_def]
QED

Definition linear_constr_sem_def:
  linear_constr_sem c w ⇔
  case c of Lin Zr cmp cXs Y =>
    lin_sem Zr cmp cXs Y w
End

(***
  array_constr
***)

(* i is the 0th position, and we offset from there *)
Definition mk_array_ind_def:
  mk_array_ind (Y,i) w =
  varc w Y - i
End

Definition element_sem_def:
  element_sem Xs Yi Z w ⇔
  let y = mk_array_ind Yi w in
  0 ≤ y ∧ Num y < LENGTH Xs ∧
  varc w Z =
    varc w (EL (Num y) Xs)
End

(* NOTE: This constrains every row of the Xss table to have the same length. *)
Definition element2d_sem_def:
  element2d_sem Xss Y1i Y2i Z w ⇔
  let y1 = mk_array_ind Y1i w in
  let y2 = mk_array_ind Y2i w in
  0 ≤ y1 ∧ Num y1 < LENGTH Xss ∧
  0 ≤ y2 ∧
  (∃l.
    EVERY (λXs. LENGTH Xs = l) Xss ∧
    Num y2 < l) ∧
  varc w Z =
    varc w (
      EL (Num y2)
        (EL (Num y1) Xss))
End

Definition array_max_sem_def:
  array_max_sem Xs Y w ⇔
  let
    y = varc w Y;
    xs = MAP (varc w) Xs
  in
    MEM y xs ∧
    EVERY (λx. x ≤ y) xs
End

Definition array_min_sem_def:
  array_min_sem Xs Y w ⇔
  let
    y = varc w Y;
    xs = MAP (varc w) Xs
  in
    MEM y xs ∧
    EVERY (λx. y ≤ x) xs
End

(*
Definition array_arg_max_sem_def:
  array_arg_max_sem Xs Yi w =
  let
    y = mk_array_ind Yi w;
    xs = MAP (varc w) Xs
  in
    0 ≤ y ∧ Num y < LENGTH xs ∧
    EVERY (λx. x ≤ EL (Num y) xs) xs
End

Definition array_arg_min_sem_def:
  array_arg_min_sem Xs Yi w =
  let
    y = mk_array_ind Yi w;
    xs = MAP (varc w) Xs
  in
    0 ≤ y ∧ Num y < LENGTH xs ∧
    EVERY (λx. EL (Num y) xs ≤ x) xs
End
*)

Definition array_constr_sem_def:
  array_constr_sem c w ⇔
  case c of
    Element Xs Yi Z => element_sem Xs Yi Z w
  | Element2D Xss Y1i Y2i Z =>
      element2d_sem Xss Y1i Y2i Z w
  | ArrayMax Xs Y => array_max_sem Xs Y w
  | ArrayMin Xs Y => array_min_sem Xs Y w
  (*
  | ArrayArgMax Xs Yi =>
      array_arg_max_sem Xs Yi w
  | ArrayArgMin Xs Yi =>
      array_arg_min_sem Xs Yi w
  *)
End

(***
  extensional_constr
***)

(* Whether a given valuation xs matches a row ts (accounting for wildcards). *)
Definition match_row_def:
  match_row ts xs ⇔
  LIST_REL
    (λt x.
      case t of
        NONE => T
      | SOME v => v = x) ts xs
End

(* All rows have the same length, and at least one matches *)
Definition table_sem_def:
  table_sem tss Xs w ⇔
  EVERY (λts. LENGTH ts = LENGTH Xs) tss ∧
  ∃ts. MEM ts tss ∧ match_row ts (MAP (varc w) Xs)
End

(* The next functions help define semantics for Regular (NFA). *)

(* trans_edges trans q: the (symbol,target) edges out of node q of the
   transition table trans; an out-of-bounds q has no edges *)
Definition trans_edges_def:
  trans_edges trans q =
    if q < LENGTH trans then EL q trans else []
End

(* nfa accepts a list of values from state q;
  throughout, we check that states are valid (q < nstates)
  (v,q') is an outgoing edge from q to q' labeled v. *)
Definition nfa_accepts_def:
  (nfa_accepts trans finals nstates q [] ⇔
    q < nstates ∧ MEM q finals) ∧
  (nfa_accepts trans finals nstates q (v::vs) ⇔
     q < nstates ∧
     ∃q'. MEM (v,q') (trans_edges trans q) ∧
          nfa_accepts trans finals nstates q' vs)
End

(* regular_sem: there exists an accepting run of the NFA over the value
   string (MAP (varc w) Xs): start in state 0, every step follows an
   edge, every state is < nstates, and the last state is accepting. *)
Definition regular_sem_def:
  regular_sem Xs nstates trans finals w ⇔
  nfa_accepts trans finals nstates 0 (MAP (varc w) Xs)
End

(* NegativeTable: forbidden iff some listed tuple is matched; the constraint
   holds iff NO forbidden tuple is matched. Mirrors table_sem's length guard. *)
Definition negative_table_sem_def:
  negative_table_sem tss Xs w ⇔
  EVERY (λts. LENGTH ts = LENGTH Xs) tss ∧
  ∀ts. MEM ts tss ⇒ ¬match_row ts (MAP (varc w) Xs)
End

Definition smart_entry_holds_def:
  smart_entry_holds e w ⇔
  case e of
    SCmp v1 cmp v2 => cmpop_val cmp (varc w v1) (varc w v2)
  | SSet v b vs => (MEM (varc w v) vs ⇔ b)
End

(* SmartTable: disjunction over rows of a conjunction of the row's entries.
   Empty row ⇒ vacuously true; empty table ⇒ no row ⇒ UNSAT. *)
Definition smart_table_sem_def:
  smart_table_sem rows w ⇔
  ∃row. MEM row rows ∧ EVERY (λe. smart_entry_holds e w) row
End

(* mdd_edges trans idx q gives the transition edges specific to node q at
   layer idx; a missing layer has no transitions *)
Definition mdd_edges_def:
  mdd_edges trans idx q =
    if idx < LENGTH trans then trans_edges (EL idx trans) q else []
End

(* mdd_accepts trans finals npl idx q vs
  formulates that given trans and npl, the value sequence vs traces
  out a path from node q in layer idx to an accepting node among finals
  (in the final layer, by construction in mdd_sem) *)
Definition mdd_accepts_def:
  (mdd_accepts trans finals npl idx q [] ⇔
    idx < LENGTH npl ∧ q < EL idx npl ∧
    MEM q finals) ∧
  (mdd_accepts trans finals npl idx q (v::vs) ⇔
    idx < LENGTH npl ∧ q < EL idx npl ∧
    ∃q'. MEM (v,q') (mdd_edges trans idx q) ∧
         mdd_accepts trans finals npl (idx+1) q' vs)
End

(* mdd_sem: with n = LENGTH Xs, there are n+1 layers and n transition
   tables, and the value string (MAP (varc w) Xs) is accepted from node 0
   of layer 0. *)
Definition mdd_sem_def:
  mdd_sem Xs npl trans finals w ⇔
  LENGTH npl = LENGTH Xs + 1 ∧ LENGTH trans = LENGTH Xs ∧
  mdd_accepts trans finals npl 0 0 (MAP (varc w) Xs)
End

Definition extensional_constr_sem_def:
  extensional_constr_sem c w ⇔
  case c of
    Table tss Xs => table_sem tss Xs w
  | Regular Xs nstates trans finals =>
      regular_sem Xs nstates trans finals w
  | NegativeTable tss Xs => negative_table_sem tss Xs w
  | SmartTable rows => smart_table_sem rows w
  | MDD Xs npl trans finals =>
      mdd_sem Xs npl trans finals w
End

(***
  logical_constr
***)

(* The logical and/or constraints have either form
   Y ⇒ log_op(Xs)  for INL Y,
   Y ⇔ log_op(Xs)  for INR Y,
   where the LHS Boolean is reified. *)
Definition and_sem_def:
  and_sem Xsr Yr w ⇔
   reify_sem (SOME Yr) w
    (EVERY (reify_cmp_val w) Xsr)
End

Definition or_sem_def:
  or_sem Xsr Yr w ⇔
   reify_sem (SOME Yr) w
    (EXISTS (reify_cmp_val w) Xsr)
End

(* The parity constraint has only one form
   Y ⇔ odd (Xs hold), where the LHS Boolean is reified. *)
Definition parity_sem_def:
  parity_sem Xsr Yr w ⇔
   reify_sem (SOME (INR Yr)) w
    (ODD (SUM $ MAP
      (λX. if reify_cmp_val w X then 1n else 0n) Xsr))
End

(* Every row Xs is an odd parity: an odd number of its X_i hold *)
Definition parity_system_sem_def:
  parity_system_sem Xss w ⇔
  EVERY (λXs.
    ODD (SUM $ MAP
      (λX. if reify_cmp_val w X then 1n else 0n) Xs)) Xss
End

Definition logical_constr_sem_def:
  logical_constr_sem c w ⇔
  case c of
    And Xs Y => and_sem Xs Y w
  | Or Xs Y => or_sem Xs Y w
  | Parity Xs Y => parity_sem Xs Y w
  | ParitySystem Xss => parity_system_sem Xss w
End

(***
  lexicographical_constr
***)

(* This also handles the special case where Xs matches Ys on all elements
  within the prefix, but Xs is longer than Ys. In that case, Xs > Ys. *)
Definition row_gt_def:
  (row_gt (x::xs) (y::ys) ⇔
    (x:int) > y ∨
    (x = y) ∧ row_gt xs ys) ∧
  (row_gt [] _ ⇔ F) ∧
  (row_gt (x::xs) [] ⇔ T)
End

(* Sanity check *)
Theorem row_gt_alt:
  ∀xs ys.
  row_gt xs ys ⇔
  (∃i.
    i < LENGTH xs ∧
    i < LENGTH ys ∧
    (∀j. j < i ⇒ EL j xs = EL j ys) ∧
    EL i xs > EL i ys) ∨
  LENGTH xs > LENGTH ys ∧
  (∀j. j < LENGTH ys ⇒ EL j xs = EL j ys)
Proof
  ho_match_mp_tac row_gt_ind>>
  rw[row_gt_def]>>
  eq_tac
  >- (
    rw[]
    >- (
      DISJ1_TAC>>
      qexists_tac`0`>>simp[])
    >- (
      DISJ1_TAC>>
      qmatch_assum_rename_tac`i < LENGTH ys`>>
      qexists_tac`SUC i`>>simp[]>>
      Cases>>simp[])
    >- (
      DISJ2_TAC>>simp[]>>
      Cases>>fs[]))
  >- (
    rw[]
    >- (
      qmatch_assum_rename_tac`i < SUC (LENGTH ys)`>>
      Cases_on`i`>>gvs[]>>
      DISJ2_TAC>>
      CONJ_TAC >- (
        first_x_assum (qspec_then`0` mp_tac)>>
        simp[])>>
      DISJ1_TAC>>
      first_x_assum $ irule_at Any>>
      rw[]>>
      qmatch_goalsub_rename_tac`EL j xs = _`>>
      first_x_assum(qspec_then`SUC j` mp_tac)>>simp[])>>
    DISJ2_TAC>>
    CONJ_TAC >- (
      first_x_assum (qspec_then`0` mp_tac)>>
      simp[])>>
    DISJ2_TAC>>
    rw[]>>
    qmatch_goalsub_rename_tac`EL j xs = _`>>
    first_x_assum(qspec_then`SUC j` mp_tac)>>simp[])
QED

Theorem row_ge_alt:
  ∀xs ys.
  row_gt xs ys ∨ xs = ys ⇔
  (∃i.
    i < LENGTH xs ∧
    i < LENGTH ys ∧
    (∀j. j < i ⇒ EL j xs = EL j ys) ∧
    EL i xs > EL i ys) ∨
  LENGTH xs ≥ LENGTH ys ∧
  (∀j. j < LENGTH ys ⇒ EL j xs = EL j ys)
Proof
  qx_genl_tac [`xs`,`ys`]>>rw[row_gt_alt]>>
  eq_tac>>rw[]
  >- metis_tac[]
  >- (DISJ2_TAC>>simp[])
  >-  metis_tac[]
  >- (
    Cases_on`LENGTH xs > LENGTH ys`>>simp[]>>
    DISJ2_TAC>>
    fs[LIST_EQ])
QED

Theorem row_gt_irref:
  ∀xs. ¬row_gt xs xs
Proof
  Induct>>rw[row_gt_def]>>
  intLib.ARITH_TAC
QED

Theorem row_gt_neq:
  ∀xs ys.
    xs ≠ ys ⇒
      (row_gt xs ys ⇔ ¬row_gt ys xs)
Proof
  ho_match_mp_tac row_gt_ind>>
  rw[row_gt_def]
  >- (
    eq_tac>>rw[]>>gvs[integerTheory.INT_GT]>>
    CCONTR_TAC>>gvs[]
    >- (
      last_x_assum kall_tac>>
      last_x_assum kall_tac>>
      intLib.ARITH_TAC)>>
    last_x_assum kall_tac>>
    intLib.ARITH_TAC)>>
  qmatch_goalsub_rename_tac`row_gt ys []`>>Cases_on`ys`>>rw[row_gt_def]
QED

Definition lex_sem_def:
  lex_sem Zr cmp Xs Ys w ⇔
  let xs = MAP (varc w) Xs in
  let ys = MAP (varc w) Ys in
  case cmp of
  | GreaterThan => reify_sem Zr w (row_gt xs ys)
  | GreaterEqual => reify_sem Zr w (row_gt xs ys ∨ xs = ys)
  | LessThan => reify_sem Zr w (row_gt ys xs)
  | LessEqual => reify_sem Zr w (row_gt ys xs ∨ xs = ys)
End

(* lex_<cmp>_not, lex_<cmp>_not_if, lex_<cmp>_not_iff: the reified negation *)
Theorem lex_sem_negate:
  lex_sem Zr (negate_lexop c) Xs Ys w ⇔
  reify_sem Zr w (¬lex_sem NONE c Xs Ys w)
Proof
  Cases_on`c`>>simp[lex_sem_def,negate_lexop_def]>>
  AP_TERM_TAC>>simp[reify_sem_def]>>
  metis_tac[row_gt_irref,row_gt_neq]
QED

(* For a value v_j to occur, then all preceding v_i must occur strictly before
  it. Note that duplicate values are automatically blocked. *)
Definition value_precede_sem_def:
  value_precede_sem vs Xs w ⇔
  let xs = MAP (varc w) Xs in
  ∀i j.
    i < j ∧ j < LENGTH vs ⇒
    ∀jj. jj < LENGTH xs ∧ EL jj xs = EL j vs ⇒
    ∃ii. ii < LENGTH xs ∧ EL ii xs = EL i vs ∧ ii < jj
End

(* The implicit chain 1,2,3,…: any occurrence of a value ≥ 2 must be preceded
  by an occurrence of its predecessor. Non-positive values unconstrained. *)
Definition seq_precede_chain_sem_def:
  seq_precede_chain_sem Xs w ⇔
  let xs = MAP (varc w) Xs in
  ∀j. j < LENGTH xs ∧ 2 ≤ EL j xs ⇒
    ∃i. i < j ∧ EL i xs = EL j xs - 1
End

Definition lexicographical_constr_sem_def:
  lexicographical_constr_sem c w ⇔
  case c of
    Lex Zr cmp Xs Ys => lex_sem Zr cmp Xs Ys w
  | ValuePrecede ch Xs => value_precede_sem ch Xs w
  | SeqPrecedeChain Xs => seq_precede_chain_sem Xs w
End

(***
  channeling_constr
***)
Definition inverse_sem_def:
  inverse_sem (Xs,offx) (Ys,offy) w ⇔
  let
    lXs = &LENGTH Xs;
    lYs = &LENGTH Ys
  in
    lXs = lYs ∧
  EVERY (λX.
    let n = mk_array_ind (X,offy) w in
    0 ≤ n ∧ n < lYs) Xs ∧
  EVERY (λY.
    let n = mk_array_ind (Y,offx) w in
    0 ≤ n ∧ n < lXs) Ys ∧
  ∀i j.
    offx ≤ i ∧ i < offx + lXs ∧
    offy ≤ j ∧ j < offy + lYs ⇒
    (
      varc w (EL (Num (i - offx)) Xs) = j ⇔
      varc w (EL (Num (j - offy)) Ys) = i
    )
End

(* For each i: X_i = j + offy for an index j of Ys, and Y_j = i + offx *)
Definition inverse_injective_sem_def:
  inverse_injective_sem (Xs,offx) (Ys,offy) w ⇔
  ∀i. i < LENGTH Xs ⇒
    let j = mk_array_ind (EL i Xs,offy) w in
      0 ≤ j ∧ j < &LENGTH Ys ∧
      varc w (EL (Num j) Ys) = &i + offx
End

Definition channeling_constr_sem_def:
  channeling_constr_sem c w ⇔
  case c of
    Inverse Xsi Ysi => inverse_sem Xsi Ysi w
  | InverseInjective Xsi Ysi => inverse_injective_sem Xsi Ysi w
End

(***
  misc_constr
***)

(* Circuit semantics.
  The idea of this definition:

  Writing len for LENGTH Xs, and f for indexing function (λi. Xs[i]):

  1. For X in Xs: 0 ≤ varc w X < len
  2. For i with 0 ≤ i < len and n with 0 < n < len: f^n i ≠ i

  Informally, the above formulates "for all indices i, it generates
  the entire set of indices via application of f, i.e.,

    {i, f i, f^2 i,...,f^(len-1) i} = {0,1,2,...,len-1}"

  To see this, if for some p and q with 0 < p < q < len we have
  f^p i = f^q i, then f^p i = f^q i = f^(q-p) (f^p i), contradicting 2.

*)
Definition circuit_sem_def:
  circuit_sem Xs w ⇔
  EVERY (λX. 0 ≤ varc w X ∧ Num (varc w X) < LENGTH Xs) Xs ∧
  ∀i. (i < LENGTH Xs ⇒ ∀n. 0 < n ∧ n < LENGTH Xs ⇒
    FUNPOW (λi. Num $ varc w (EL i Xs)) n i ≠ i)
End

Definition knapsack_sem_def:
  knapsack_sem css Xs Ts w ⇔
  EVERY (λcs. LENGTH cs = LENGTH Xs) css ∧
  LIST_REL (λcs t. eval_iclin_term w (ZIP (cs,Xs)) = t) css (MAP (varc w) Ts)
End

(* the distance in D between the sites taken by positions i and j *)
Definition pos_dist_def:
  pos_dist D Xs w i j =
    EL (Num $ varc w $ EL j Xs) $ EL (Num $ varc w $ EL i Xs) D
End

Definition mindistance_sem_def:
  mindistance_sem Xs Z D optR w ⇔
  let
    p = LENGTH Xs; n = LENGTH D;
    dist = (λi j. &(pos_dist D Xs w i j) : int)
  in
    EVERY (λX. 0 ≤ varc w X ∧ Num (varc w X) < n) Xs ∧
    EVERY (λrow. LENGTH row = n) D ∧
    (∀i. i < n ⇒ EL i $ EL i D = 0) ∧
    (∀i j. i < n ∧ j < n ⇒ EL i $ EL j D = EL j $ EL i D) ∧
    (∀i j. i < j ∧ j < p ⇒ varc w Z ≤ dist i j) ∧
    (∃i j. i < j ∧ j < p ∧ varc w Z = dist i j) ∧
    case optR of
      NONE => T
    | SOME R =>
        LENGTH R = p ∧ EVERY (λrow. LENGTH row = p) R ∧
        ∀i j. i < j ∧ j < p ⇒
          0 ≤ EL j $ EL i R ∧ EL j $ EL i R ≤ dist i j
End

(* Each (X,Y,d,Zr) in ds is the reified difference X − Y ≤ d *)
Definition difference_sem_def:
  difference_sem ds w ⇔
  EVERY (λ(X,Y,d,Zr). reify_sem Zr w (varc w X - varc w Y ≤ d)) ds
End

Definition misc_constr_sem_def:
  misc_constr_sem c w ⇔
  case c of
    Circuit Xs => circuit_sem Xs w
  | Knapsack css Xs Ts => knapsack_sem css Xs Ts w
  | MinDistance Xs Z D optR => mindistance_sem Xs Z D optR w
  | Difference ds => difference_sem ds w
End

(***
  scheduling_constr
***)

(* Disjunctive:
    For each i, the active intervals are:

    xs[i] ≤ t < xs[i] + ws[i]

    These must be pairwise disjoint for i ≠ j such that Ps[i] = Ps[j] = 1,
    where Ps are the respective presences that must be 0 or 1;
    tasks with Ps[i] = 0 are ignored.

    In strict mode, 0-length tasks cannot lie inside another interval. *)
Definition disjunctive_sem_def:
  disjunctive_sem Xs Ws Ps strct w ⇔
  let xs = MAP (varc w) Xs in
  let ws = MAP (varc w) Ws in
  let ps = MAP (varc w) Ps in
  LENGTH xs = LENGTH ws ∧
  LENGTH xs = LENGTH ps ∧
  EVERY (λp. p = 0 ∨ p = 1) ps ∧
  ∀i j.
    i < LENGTH xs ∧ j < LENGTH xs ∧ i ≠ j ∧
    EL i ps = 1 ∧ EL j ps = 1 ∧
    (strct ∨ (EL i ws > 0 ∧ EL j ws > 0)) ⇒
    EL i xs + EL i ws ≤ EL j xs ∨
    EL j xs + EL j ws ≤ EL i xs
End

(* Disjunctive 2D:
    For each i, the active rectangle is:

    xs[i] ≤ tx < xs[i] + ws[i]
    ys[i] ≤ ty < ys[i] + hs[i]

    Same overlap requirements on area, presence and strict flag. *)
Definition disjunctive2d_sem_def:
  disjunctive2d_sem Xs Ys Ws Hs Ps strct w ⇔
  let xs = MAP (varc w) Xs in
  let ys = MAP (varc w) Ys in
  let ws = MAP (varc w) Ws in
  let hs = MAP (varc w) Hs in
  let ps = MAP (varc w) Ps in
  LENGTH xs = LENGTH ys ∧
  LENGTH xs = LENGTH ws ∧
  LENGTH xs = LENGTH hs ∧
  LENGTH xs = LENGTH ps ∧
  EVERY (λp. p = 0 ∨ p = 1) ps ∧
  ∀i j.
    i < LENGTH xs ∧ j < LENGTH xs ∧ i ≠ j ∧
    EL i ps = 1 ∧ EL j ps = 1 ∧
    (strct ∨
      (EL i ws > 0 ∧ EL j ws > 0 ∧
       EL i hs > 0 ∧ EL j hs > 0)) ⇒
    EL i xs + EL i ws ≤ EL j xs ∨
    EL j xs + EL j ws ≤ EL i xs ∨
    EL i ys + EL i hs ≤ EL j ys ∨
    EL j ys + EL j hs ≤ EL i ys
End

(* Cumulative:
  For each time point t,
    the sum of hs[i] for tasks that are present (Ps[i] = 1) and
    active (xs[i] ≤ t < xs[i] + ws[i]) is ≤ cap

  Well-formedness good default: heights and capacity must be
  non-negative (a negative demand/capacity makes the constraint
  infeasible, matching gcs which rejects these at validation),
  presences must be either 0 or 1.
  Absent tasks (Ps[i] = 0) don't contribute to the total load.
  Durations need no guard: a non-positive ws[i] yields an empty
  occupancy interval, so the task is simply never active. *)
Definition cumulative_sem_def:
  cumulative_sem Xs Ws Hs Ps cap w ⇔
  let xs = MAP (varc w) Xs in
  let ws = MAP (varc w) Ws in
  let hs = MAP (varc w) Hs in
  let ps = MAP (varc w) Ps in
  let cap = varc w cap in
  LENGTH xs = LENGTH ws ∧
  LENGTH xs = LENGTH hs ∧
  LENGTH xs = LENGTH ps ∧
  EVERY (λh. 0 ≤ h) hs ∧
  EVERY (λp. p = 0 ∨ p = 1) ps ∧
  0 ≤ cap ∧
  ∀t.
    iSUM
      (GENLIST
        (λi.
          if EL i xs ≤ t ∧ t < EL i xs + EL i ws ∧ EL i ps = 1
          then EL i hs
          else 0
        ) (LENGTH xs)) ≤ cap
End

Definition scheduling_constr_sem_def:
  scheduling_constr_sem c w ⇔
  case c of
    Disjunctive Xs Ws Ps strct =>
      disjunctive_sem Xs Ws Ps strct w
  | Disjunctive2D Xs Ys Ws Hs Ps strct =>
      disjunctive2d_sem Xs Ys Ws Hs Ps strct w
  | Cumulative Xs Ws Hs Ps cap =>
      cumulative_sem Xs Ws Hs Ps cap w
End

(***
  sorting_constr
***)

Definition sorted_sem_def:
  sorted_sem lex Xs w ⇔
  SORTED (lexop_val lex) (MAP (varc w) Xs)
End

(* TODO: LENGTH superfluous! *)
Definition sort_sem_def:
  sort_sem Xs Ys w ⇔
  LENGTH Xs = LENGTH Ys ∧
  PERM (MAP (varc w) Xs) (MAP (varc w) Ys) ∧
  SORTED (λ(x:int) y. x ≤ y) (MAP (varc w) Ys)
End

(* stable_lt: promotes value-< to a strict total order by breaking ties on the
   original index — i.e. the order a STABLE sort imposes on (value,index) pairs. *)
Definition stable_lt_def:
  stable_lt (v1:int,i1:num) (v2,i2) ⇔
    v1 < v2 ∨ (v1 = v2 ∧ i1 < i2)
End

Definition argsort_sem_def:
  argsort_sem Xs Ps offset w ⇔
  let xs = MAP (varc w) Xs ; ps = MAP (varc w) Ps ; n = LENGTH Xs in
  LENGTH Ps = n ∧ EVERY (λp. offset ≤ p ∧ p < offset + &n) ps ∧
  (let qs = MAP (λp. Num (p − offset)) ps in
     (* qs are the indices into Xs; this requires them to be a
        permutation of 0 .. n-1 *)
     PERM qs (COUNT_LIST n) ∧
     SORTED stable_lt (MAP (λq. (EL q xs, q)) qs))
End

Definition sorting_constr_sem_def:
  sorting_constr_sem c w ⇔
  case c of
    Sorted lex Xs =>
      sorted_sem lex Xs w
  | Sort Xs Ys =>
      sort_sem Xs Ys w
  | ArgSort Xs Ps offset =>
      argsort_sem Xs Ps offset w
End

(***
  graph_constr
***)

(* Ns and Es are 0/1; one Es per edge; each edge (u,v) joins nodes
   u and v; a selected edge has both of its endpoints selected. *)
Definition subgraph_sem_def:
  subgraph_sem edges Ns Es w ⇔
  LENGTH Es = LENGTH edges ∧
  EVERY (λX. varc w X = 0 ∨ varc w X = 1) (Ns ++ Es) ∧
  EVERY (λ((u,v),E).
    u < LENGTH Ns ∧ v < LENGTH Ns ∧
    (varc w E = 1 ⇒ varc w (EL u Ns) = 1 ∧ varc w (EL v Ns) = 1))
    (ZIP (edges,Es))
End

Definition graph_constr_sem_def:
  graph_constr_sem c w ⇔
  case c of
    Subgraph edges Ns Es => subgraph_sem edges Ns Es w
End

Definition constraint_sem_def:
  constraint_sem c (w: 'a assignment) ⇔
  case c of
    Prim c => prim_constr_sem c w
  | Counting c => counting_constr_sem c w
  | Linear c => linear_constr_sem c w
  | Array c => array_constr_sem c w
  | Extensional c => extensional_constr_sem c w
  | Logical c => logical_constr_sem c w
  | Lexicographical c => lexicographical_constr_sem c w
  | Channeling c => channeling_constr_sem c w
  | Misc c => misc_constr_sem c w
  | Scheduling c => scheduling_constr_sem c w
  | Sorting c => sorting_constr_sem c w
  | Graph c => graph_constr_sem c w
End

(* Top-level problem syntax and semantics *)

(* All CP variables are bounded to a prescribed range (lb,ub). *)
Type bounds[pp] = ``:'a -> int # int``;

Definition valid_assignment_def:
  valid_assignment (bnd: 'a bounds) w ⇔
  ∀x lb ub.
    bnd x = (lb,ub) ⇒
    lb ≤ w x ∧ w x ≤ ub
End

Type constraints[pp] = ``: 'a constraint set``;

(* The syntactic problem type *)
Datatype:
  prob_type =
    Decide
  | Minimize 'a
  | Maximize 'a
  | Enumerate ('a list)
End

Definition cp_sat_def:
  cp_sat bnd cs w ⇔
    valid_assignment bnd w ∧
    ∀c. c ∈ cs ⇒ constraint_sem c w
End

Definition cp_satisfiable_def:
  cp_satisfiable bnd cs ⇔
  ∃w. cp_sat bnd cs w
End

Definition cp_unsatisfiable_def:
  cp_unsatisfiable bnd cs ⇔
    ¬cp_satisfiable bnd cs
End

(* lb is a lower bound on the value of v, NONE means +infinity *)
Definition cp_is_lb_def:
  cp_is_lb bnd cs v lbi ⇔
    case lbi of
      NONE => cp_unsatisfiable bnd cs
    | SOME lb =>
      (∀w. cp_sat bnd cs w ⇒ lb ≤ w v)
End

(* An attainable lower bound on the value of v, NONE means -infinity *)
Definition cp_has_lb_def:
  cp_has_lb bnd cs v lbi ⇔
    case lbi of
      NONE => T
    | SOME lb =>
      (∃w. cp_sat bnd cs w ∧ lb ≤ w v)
End

(* ub is an upper bound on the value of v, NONE means -infinity *)
Definition cp_is_ub_def:
  cp_is_ub bnd cs v ubi ⇔
    case ubi of
      NONE => cp_unsatisfiable bnd cs
    | SOME ub =>
      (∀w. cp_sat bnd cs w ⇒ w v ≤ ub)
End

(* An attainable upper bound on the value of v, NONE means +infinity *)
Definition cp_has_ub_def:
  cp_has_ub bnd cs v ubi ⇔
    case ubi of
      NONE => T
    | SOME ub =>
      (∃w. cp_sat bnd cs w ∧ w v ≤ ub)
End

(* Projection of w onto the list of variables vs *)
Definition cp_proj_def:
  cp_proj vs ws = IMAGE (λw. MAP w vs) ws
End

(* We reuse the conclusion type from PBC to define the syntactic meaning of a
  CP problem.

  NoConcl, DSat, DUnsat can be used for any problem type.

  But there are special cases for:

  - OBounds, where the CP problem type must be either a maximization or
    minimization problem.

  - EEnum, where the CP problem type must also be enumeration.

  The important case is for OBounds, where it depends on the CP problem. *)
Definition cp_sem_concl_def:
  (cp_sem_concl bnd cs ty NoConcl ⇔ T) ∧
  (cp_sem_concl bnd cs ty DSat ⇔ cp_satisfiable bnd cs) ∧
  (cp_sem_concl bnd cs ty DUnsat ⇔ cp_unsatisfiable bnd cs) ∧
  (cp_sem_concl bnd cs ty (OBounds lbi ubi) ⇔
    case ty of
    | Minimize v =>
      cp_is_lb bnd cs v lbi ∧
      cp_has_ub bnd cs v ubi
    | Maximize v =>
      cp_has_lb bnd cs v lbi ∧
      cp_is_ub bnd cs v ubi
    | _ => F) ∧
  (cp_sem_concl bnd cs ty (EEnum n complete) ⇔
    case ty of
    | Enumerate vs =>
      n ≤ CARD (cp_proj vs {w | cp_sat bnd cs w}) ∧
      (complete ⇒
        CARD (cp_proj vs {w | cp_sat bnd cs w}) ≤ n)
    | _ => F)
End

(* The minimal value for a CP minimization instance *)
Definition cp_minimal_def:
  cp_minimal bnd cs v b ⇔
  ∃w.
    cp_sat bnd cs w ∧ w v = b ∧
    ∀w'.
      cp_sat bnd cs w' ⇒ b ≤ w' v
End

(* The maximal value for a CP maximization instance *)
Definition cp_maximal_def:
  cp_maximal bnd cs v b ⇔
  ∃w.
    cp_sat bnd cs w ∧ w v = b ∧
    ∀w'.
      cp_sat bnd cs w' ⇒ w' v ≤ b
End

Theorem cp_sem_concl_minimize:
  cp_sem_concl bnd cs (Minimize v) (OBounds (SOME b) (SOME b)) ⇒
  cp_minimal bnd cs v b
Proof
  rw[cp_sem_concl_def,cp_minimal_def,cp_is_lb_def,cp_has_ub_def]>>
  first_x_assum drule>>
  rw[]>>first_assum $ irule_at Any>>
  intLib.ARITH_TAC
QED

Theorem cp_sem_concl_maximize:
  cp_sem_concl bnd cs (Maximize v) (OBounds (SOME b) (SOME b)) ⇒
  cp_maximal bnd cs v b
Proof
  rw[cp_sem_concl_def,cp_maximal_def,cp_has_lb_def,cp_is_ub_def]>>
  first_x_assum drule>>
  rw[]>>first_assum $ irule_at Any>>
  intLib.ARITH_TAC
QED

(* Our concrete CP instances will consist of:

- bnd : (mlstring, int # int) alist
- cs : mlstring constraint list
- prob_ty: mlstring prob_type
*)

Type cp_inst[pp] = ``:(mlstring, int # int) alist #
  (mlstring # mlstring constraint) list # mlstring prob_type``;

(* For any unspecified variable, default to (0,0) *)
Definition bnd_lookup_def:
  bnd_lookup ls x =
    case ALOOKUP ls x of
      NONE => (0i,0i)
    | SOME v => v
End

Definition cp_inst_sem_concl_def:
  cp_inst_sem_concl (inst:cp_inst) concl ⇔
  case inst of (bnd,cs,pty) =>
    cp_sem_concl (bnd_lookup bnd) (set (MAP SND cs)) pty concl
End

Theorem FINITE_int_interval[local]:
  FINITE {i:int | lb ≤ i ∧ i ≤ ub}
Proof
  irule SUBSET_FINITE>>
  qexists_tac`IMAGE (λn. lb + &n) (count (Num (ub - lb) + 1))`>>
  CONJ_TAC >- (irule IMAGE_FINITE>>simp[])>>
  simp[SUBSET_DEF,PULL_EXISTS,IN_IMAGE,IN_COUNT]>>
  qx_gen_tac`x`>>rw[]>>
  qexists_tac`Num (x - lb)`>>
  `0 ≤ x - lb` by intLib.ARITH_TAC>>
  `&Num (x - lb) = x - lb` by metis_tac[integerTheory.INT_OF_NUM]>>
  CONJ_TAC >- intLib.ARITH_TAC>>
  `Num (x - lb) ≤ Num (ub - lb)` by (
    irule integerTheory.LE_NUM_OF_INT>>intLib.ARITH_TAC)>>
  simp[]
QED

Theorem FINITE_IMAGE_MAP_valid[local]:
  (∀w. w ∈ ws ⇒ valid_assignment bnd w) ⇒
  FINITE (IMAGE (λw. MAP w vs) ws)
Proof
  Induct_on`vs`>>rw[]
  >- (
    irule SUBSET_FINITE>>
    qexists_tac`{[]}`>>simp[SUBSET_DEF]>>rw[])>>
  qmatch_goalsub_rename_tac`_ h::MAP _ vs`>>
  irule SUBSET_FINITE>>
  qexists_tac`IMAGE (λ(a,l). a::l)
    (IMAGE (λw. w h) ws CROSS IMAGE (λw. MAP w vs) ws)`>>
  CONJ_TAC >- (
    irule IMAGE_FINITE>>
    irule FINITE_CROSS>>
    reverse CONJ_TAC
    >- (first_x_assum irule>>first_assum ACCEPT_TAC)>>
    irule SUBSET_FINITE>>
    qexists_tac`{i | FST (bnd h) ≤ i ∧ i ≤ SND (bnd h)}`>>
    CONJ_TAC >- irule FINITE_int_interval>>
    simp[SUBSET_DEF,PULL_EXISTS,IN_IMAGE]>>rw[]>>
    first_x_assum drule>>rw[valid_assignment_def]>>
    first_x_assum (qspec_then`h` mp_tac)>>
    Cases_on`bnd h`>>rw[])>>
  rw[SUBSET_DEF]>>
  gvs[IN_IMAGE]>>
  rename1`w ∈ ws`>>
  qexists_tac`(w h, MAP w vs)`>>
  simp[IN_CROSS,IN_IMAGE]>>
  metis_tac[]
QED

(* Some useful lemmas *)

(* The solution set is FINITE, as long as the
  bound is a function with finite support
  (here, finite support is such that the function is constant
    except on a finite set). *)
Theorem FINITE_cp_proj_cp_sat:
  FINITE (cp_proj vs {w | cp_sat bnd cs w})
Proof
  rw[cp_proj_def]>>
  irule FINITE_IMAGE_MAP_valid>>
  qexists_tac`bnd`>>
  rw[cp_sat_def]
QED

Theorem varc_INL:
  varc wi (INL y) = wi y
Proof
  rw[varc_def]
QED

Theorem varc_INR:
  varc wi (INR y) = y
Proof
  rw[varc_def]
QED

Theorem eval_iclin_term_CONS:
  eval_iclin_term w (x::xs) = eval_icterm w x + eval_iclin_term w xs
Proof
  simp[eval_iclin_term_def,iSUM_def]
QED

Theorem iSUM_MAP_lin:
  ∀ls a f b.
    iSUM (MAP (λx. a * f x + b) ls) =
    a * iSUM (MAP (λx. f x) ls) + b * &LENGTH ls
Proof
  Induct>>
  simp[iSUM_def,MAP,LENGTH]>>
  rw[]>>
  intLib.ARITH_TAC
QED

Theorem iSUM_MAP_lin_const =
  iSUM_MAP_lin |>
  CONV_RULE (RESORT_FORALL_CONV List.rev) |>
  Q.SPEC `0` |> SRULE [] |> SPEC_ALL;

Theorem eval_iclin_term_MAP_neg[simp]:
  eval_iclin_term w (MAP (λ(c,X). (-c,X)) cXs) = -eval_iclin_term w cXs
Proof
  simp[eval_iclin_term_def,iSUM_def,MAP_MAP_o,o_DEF]>>
  ‘(λx. eval_icterm w ((λ(c,X). (-c,X)) x)) =
  (λx. -1 * eval_icterm w x)’ by (
    cong_tac NONE>>
    pairarg_tac>>
    gs[]>>
    intLib.ARITH_TAC)>>
  simp[iSUM_MAP_lin_const]>>
  rename1 ‘λx. f x’>>
  simp[ETA_AX]>>
  intLib.ARITH_TAC
QED

