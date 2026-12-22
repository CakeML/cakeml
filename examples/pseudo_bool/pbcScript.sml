(*
  Formalisation of a flexible surface syntax and semantics for
  pseudo-boolean problems with 'a var type
*)
Theory pbc
Ancestors
  mlint
Libs
  preamble

val _ = numLib.temp_prefer_num();

Datatype:
  lit = Pos 'a | Neg 'a
End

(*
  Pseudo-boolean constraints have the form:
  c_i l_i ≥ n
  c_i l_i = n
  c_i l_i > n
  c_i l_i ≤ n
  c_i l_i < n
  where coefficients c_i and n are arbitrary integers and l_i are literals

  Each inequality may additionally be reified by a conjunction of
  literals, in any of the three directions ⟹, ⟸, ⟺; the equality only
  in the ⟹ direction (see pbhd below).

  All of these will be normalized to ≥ constraints
*)

(* A linear term over variables *)
Type lin_term[pp] = ``:(int # 'a lit) list``;

(* The inequalities, which are closed under negation *)
Datatype:
  pbop = GreaterEqual | Greater | LessEqual | Less
End

(* A relation is an equality, or one of the inequalities.
  This is pbop option rather than a datatype of its own so that it
  inherits option's translator infrastructure; the overloads name the
  two cases. *)
Type pbrel = ``:pbop option``
Overload REq = “NONE : pbop option”
Overload RIneq = “SOME : pbop -> pbop option”

(*
  The head of a constraint carries its reification guard L:

    Fwd L rel    ⋀L ⟹ Σ rel n     (L = [] is an unreified constraint)
    Bwd l op     Σ op n ⟹ l
    Iff l op     l ⟺ Σ op n

  Bwd and Iff take a pbop rather than a pbrel because ¬(Σ = n) is a
  disjunction, so those forms are not a conjunction of ≥ constraints
  over the same variables — the form to_gnpbc produces. Fwd takes a
  pbrel, so ⋀L ⟹ Σ = n remains expressible, as two constraints.
*)
Datatype:
  pbhd =
    Fwd ('a lit list) pbrel
  | Bwd ('a lit) pbop
  | Iff ('a lit) pbop
End

Type pbc[pp] = ``:('a pbhd # 'a lin_term # int)``

(* An objective is an affine term f + c, together with whether it is to be
  minimised or maximised *)
Datatype:
  objdir = PMin | PMax
End

Type pbobj[pp] = ``:objdir # 'a lin_term # int``

(* The unreified heads *)
Overload PGe = “Fwd [] (RIneq GreaterEqual)”
Overload PGt = “Fwd [] (RIneq Greater)”
Overload PLe = “Fwd [] (RIneq LessEqual)”
Overload PLt = “Fwd [] (RIneq Less)”
Overload PEq = “Fwd [] REq”

(* 0-1 integer-valued semantics *)
Definition b2i_def[simp]:
  b2i T = 1i ∧
  b2i F = 0i
End

Definition lit_def[simp]:
  (lit w (Pos v) = w v) ∧
  (lit w (Neg v) = ¬(w v))
End

Definition eval_lit_def[simp]:
  eval_lit w l = b2i (lit w l)
End

Definition negate_def[simp]:
  negate (Pos n) = Neg n ∧
  negate (Neg n) = Pos n
End

Definition eval_term_def[simp]:
  eval_term w (c,l) = c * eval_lit w l
End

Definition iSUM_def:
  (iSUM [] = 0:int) ∧
  (iSUM (x::xs) = x + iSUM xs)
End

Definition eval_lin_term_def:
  eval_lin_term w (xs:'a lin_term) = iSUM (MAP (eval_term w) xs)
End

Theorem iSUM_APPEND[simp]:
  iSUM(x++y) = iSUM x + iSUM y
Proof
  Induct_on`x`>>rw[iSUM_def]>>
  intLib.ARITH_TAC
QED

Theorem eval_lin_term_NIL[simp]:
  eval_lin_term w [] = 0
Proof
  rw[eval_lin_term_def,iSUM_def]
QED

Theorem eval_lin_term_CONS[simp]:
  eval_lin_term w ((c,x)::rest) =
    c * eval_lit w x + eval_lin_term w rest
Proof
  simp[eval_lin_term_def,iSUM_def]
QED

Theorem eval_lin_term_append[simp]:
  eval_lin_term w (xs++ys) = eval_lin_term w xs + eval_lin_term w ys
Proof
  rw[eval_lin_term_def]
QED

Definition do_op_def[simp]:
  (do_op GreaterEqual (l:int) (r:int) ⇔ l ≥ r) ∧
  (do_op Greater l r ⇔ l > r) ∧
  (do_op LessEqual l r ⇔ l ≤ r) ∧
  (do_op Less l r ⇔ l < r)
End

Definition do_rel_def[simp]:
  (do_rel REq (l:int) (r:int) ⇔ (l = r)) ∧
  (do_rel (RIneq op) l r ⇔ do_op op l r)
End

Definition negate_op_def[simp]:
  (negate_op GreaterEqual = Less) ∧
  (negate_op Greater = LessEqual) ∧
  (negate_op LessEqual = Greater) ∧
  (negate_op Less = GreaterEqual)
End

Theorem negate_op_thm:
  do_op (negate_op op) l r ⇔ ¬ do_op op l r
Proof
  Cases_on`op`>>simp[]>>
  intLib.ARITH_TAC
QED

(* satisfaction of a pseudo-boolean constraint *)
Definition satisfies_pbc_def:
  (satisfies_pbc w (Fwd ls rel,xs,n) ⇔
    (EVERY (lit w) ls ⇒ do_rel rel (eval_lin_term w xs) n)) ∧
  (satisfies_pbc w (Bwd l op,xs,n) ⇔
    (do_op op (eval_lin_term w xs) n ⇒ lit w l)) ∧
  (satisfies_pbc w (Iff l op,xs,n) ⇔
    (lit w l ⇔ do_op op (eval_lin_term w xs) n))
End

Theorem satisfies_pbc_plain[simp]:
  (satisfies_pbc w (PGe,xs,n) ⇔ eval_lin_term w xs ≥ n) ∧
  (satisfies_pbc w (PGt,xs,n) ⇔ eval_lin_term w xs > n) ∧
  (satisfies_pbc w (PLe,xs,n) ⇔ eval_lin_term w xs ≤ n) ∧
  (satisfies_pbc w (PLt,xs,n) ⇔ eval_lin_term w xs < n) ∧
  (satisfies_pbc w (PEq,xs,n) ⇔ eval_lin_term w xs = n)
Proof
  simp[satisfies_pbc_def]
QED

(* satisfaction of a set of constraints *)
Definition satisfies_def:
  satisfies w pbf ⇔
  ∀c. c ∈ pbf ⇒ satisfies_pbc w c
End

Definition satisfiable_def:
  satisfiable pbf ⇔
  ∃w. satisfies w pbf
End

Definition unsatisfiable_def:
  unsatisfiable pbf ⇔ ¬satisfiable pbf
End

(* The value of an objective under w.
  NONE is treated as the constant objective 0 (minimised) *)
Definition eval_obj_def:
  eval_obj fopt w =
    case fopt of NONE => 0
    | SOME (d:objdir,f,c:int) =>
      eval_lin_term w f + c
End

(* The cost of an objective value x: x when minimising, -x when maximising,
  so that a smaller cost is always better *)
Definition obj_cost_def:
  obj_cost fopt (x:int) =
    case fopt of
      SOME (PMax,_) => -x
    | _ => x
End

(* Optimality of an assignment wrt an objective *)
Definition optimal_def:
  optimal w pbf fopt ⇔
    satisfies w pbf ∧
    ∀w'.
      satisfies w' pbf ⇒
      obj_cost fopt (eval_obj fopt w) ≤ obj_cost fopt (eval_obj fopt w')
End

Definition optimal_val_def:
  optimal_val pbf fopt =
    if satisfiable pbf then
      SOME (eval_obj fopt (@w. optimal w pbf fopt))
    else
      NONE
End

Theorem neg_b2i:
  1 - b2i p = b2i (~ p)
Proof
  Cases_on`p`>>simp[]
QED

Theorem lit_negate[simp]:
  lit w (negate v) = ¬lit w v
Proof
  Cases_on ‘v’>>
  simp[]
QED

Theorem NUM_LE:
  0 ≤ x ∧ 0 ≤ y ⇒
  (Num x ≤ Num y ⇔ x ≤ y)
Proof
  intLib.ARITH_TAC
QED

Theorem obj_cost_11[simp]:
  obj_cost fopt x = obj_cost fopt y ⇔ x = y
Proof
  rw[obj_cost_def]>>
  every_case_tac>>
  intLib.ARITH_TAC
QED

Theorem obj_cost_obj_cost[simp]:
  obj_cost fopt (obj_cost fopt x) = x
Proof
  rw[obj_cost_def]>>
  every_case_tac>>
  simp[]
QED

Theorem ABS_obj_cost[simp]:
  ABS (obj_cost fopt x) = ABS x
Proof
  rw[obj_cost_def]>>
  every_case_tac>>
  simp[]
QED

Theorem obj_cost_le_ABS:
  obj_cost fopt x ≤ ABS x
Proof
  rw[obj_cost_def]>>
  every_case_tac>>
  intLib.ARITH_TAC
QED

Theorem eval_term_bounded:
  ABS (eval_term w h) ≤ ABS (FST h)
Proof
  Cases_on`h`>>
  Cases_on`lit w r`>>
  simp[integerTheory.INT_ABS_POS]
QED

Theorem eval_lin_term_bounded:
  ABS (eval_lin_term w lin) ≤ iSUM (MAP (ABS o FST) lin)
Proof
  simp[eval_lin_term_def]>>
  Induct_on`lin`>>
  rw[iSUM_def]>>
  ‘ABS (eval_term w h) ≤ ABS (FST h)’ by
    simp[eval_term_bounded]>>
  intLib.ARITH_TAC
QED

(* The value of an objective is bounded uniformly over all assignments *)
Theorem eval_obj_bounded:
  ∃v. ∀w. ABS (eval_obj fopt w) ≤ v
Proof
  rw[eval_obj_def]>>
  TOP_CASE_TAC
  >- (
    qexists_tac`0`>>
    simp[])>>
  PairCases_on`x`>>
  qexists_tac`iSUM (MAP (ABS o FST) x1) + ABS x2`>>
  rw[]>>
  ‘ABS (eval_lin_term w x1) ≤ iSUM (MAP (ABS o FST) x1)’ by
    simp[eval_lin_term_bounded]>>
  intLib.ARITH_TAC
QED

Theorem optimal_exists:
  satisfies w pbf ⇒
  ∃w'.
    optimal w' pbf fopt
Proof
  rw[]>>
  `∃v. ∀w. ABS (eval_obj fopt w) ≤ v` by
    metis_tac[eval_obj_bounded]>>
  qabbrev_tac`cost = λw. obj_cost fopt (eval_obj fopt w)`>>
  `∀u. 0 ≤ cost u + v` by (
    rw[Abbr`cost`]>>
    ‘ABS (obj_cost fopt (eval_obj fopt u)) ≤ v’ by
      simp[]>>
    qpat_x_assum ‘∀w. _’ kall_tac>>
    intLib.ARITH_TAC)>>
  qabbrev_tac`objs = IMAGE (λw. Num (cost w + v)) {w | satisfies w pbf}`>>
  `objs ≠ {}` by (
    simp[Abbr`objs`,EXTENSION]>>
    metis_tac[])>>
  drule MIN_SET_LEM>>
  simp[Abbr`objs`,PULL_EXISTS]>>
  rw[]>>
  qexists_tac`w'`>>
  rw[optimal_def]>>
  first_x_assum drule>>
  simp[NUM_LE]>>
  simp[Abbr`cost`]
QED

Theorem optimal_obj_eq:
  optimal w pbf fopt ∧
  optimal w' pbf fopt ⇒
  eval_obj fopt w = eval_obj fopt w'
Proof
  rw[optimal_def]>>
  metis_tac[obj_cost_11,integerTheory.INT_LE_ANTISYM]
QED

Theorem optimal_optimal_val:
  optimal w pbf fopt ⇒
  optimal_val pbf fopt = SOME (eval_obj fopt w)
Proof
  rw[]>>
  drule optimal_obj_eq>>
  rw[optimal_val_def]
  >- (
    fs[satisfiable_def,optimal_def]>>
    metis_tac[])>>
  `optimal (@w. optimal w pbf fopt) pbf fopt` by
    metis_tac[SELECT_AX]>>
  metis_tac[]
QED

(* w is optimal if no solution is strictly better than it *)
Theorem optimal_witness:
  satisfies w pbf ∧
  unsatisfiable (
    ((case d of PMin => PLt | PMax => PGt),f,eval_lin_term w f) INSERT pbf) ⇒
  optimal_val pbf (SOME (d,f,c)) = SOME (eval_lin_term w f + c)
Proof
  rw[]>>
  ‘optimal w pbf (SOME (d,f,c))’ suffices_by (
    strip_tac>>
    drule optimal_optimal_val>>
    simp[eval_obj_def])>>
  rw[optimal_def]>>
  gvs[unsatisfiable_def,satisfiable_def,satisfies_def,PULL_EXISTS]>>
  first_x_assum (qspec_then `w'` mp_tac)>>
  Cases_on`d`>>
  rw[eval_obj_def,obj_cost_def]>>
  gvs[integerTheory.INT_NOT_LT,integerTheory.int_gt]
QED

Theorem satisfies_simp[simp]:
  satisfies w EMPTY = T ∧
  satisfies w (c INSERT f) = (satisfies_pbc w c ∧ satisfies w f) ∧
  satisfies w (f ∪ h) = (satisfies w f ∧ satisfies w h)
Proof
  fs [satisfies_def] \\
  metis_tac []
QED

Definition lit_var_def[simp]:
  (lit_var (Pos v) = v) ∧
  (lit_var (Neg v) = v)
End

Definition pbhd_vars_def[simp]:
  (pbhd_vars (Fwd ls rel) = set (MAP lit_var ls)) ∧
  (pbhd_vars (Bwd l op) = {lit_var l}) ∧
  (pbhd_vars (Iff l op) = {lit_var l})
End

Definition pbc_vars_def:
  (pbc_vars (hd,xs,n) =
    pbhd_vars hd ∪ set (MAP (lit_var o SND) xs))
End

Definition pbf_vars_def:
  pbf_vars pbf =
  BIGUNION (IMAGE pbc_vars pbf)
End

Definition map_lit_def[simp]:
  (map_lit f (Pos v) = Pos (f v)) ∧
  (map_lit f (Neg v) = Neg (f v))
End

Theorem lit_var_map_lit:
  !x. lit_var (map_lit f x) = f (lit_var x)
Proof
  Cases>>EVAL_TAC
QED

Theorem map_lit_o:
  map_lit f (map_lit g x) = map_lit (f o g) x
Proof
  Cases_on`x`>>simp[]
QED

Theorem MAP_map_lit_o:
  MAP (map_lit f) (MAP (map_lit g) ls) = MAP (map_lit (f o g)) ls
Proof
  Induct_on`ls`>>simp[map_lit_o]
QED

Theorem map_lin_term_o:
  MAP (λ(a,b). (a, map_lit f b)) (MAP (λ(a,b). (a, map_lit g b)) xs) =
  MAP (λ(a,b). (a, map_lit (f o g) b)) xs
Proof
  Induct_on`xs`>>simp[]>>
  Cases_on`h`>>simp[map_lit_o]
QED

Theorem lit_map_lit:
  lit w (map_lit f x) ⇔ lit (w o f) x
Proof
  Cases_on`x`>>rw[]
QED

Theorem lit_EVERY_map_lit:
  ∀ls. EVERY (lit w) (MAP (map_lit f) ls) ⇔ EVERY (lit (w o f)) ls
Proof
  Induct>>rw[]>>
  Cases_on`h`>>rw[]
QED

Theorem map_lit_I:
  map_lit I = I
Proof
  simp[FUN_EQ_THM]>>
  Cases>>simp[]
QED

Theorem map_lit_cong:
  f (lit_var x) = g (lit_var x) ⇒
  map_lit f x = map_lit g x
Proof
  Cases_on`x`>>gvs[]
QED

Theorem MAP_map_lit_cong:
  ∀ls f g.
  (∀x. MEM x (MAP lit_var ls) ⇒ f x = g x) ⇒
  MAP (map_lit f) ls = MAP (map_lit g) ls
Proof
  Induct>>rw[]>>
  Cases_on`h`>>gvs[]
QED

Theorem MAP_map_lin_term_cong:
  ∀xs f g.
  (∀x. MEM x (MAP (lit_var o SND) xs) ⇒ f x = g x) ⇒
  MAP (λ(a,b). (a, map_lit f b)) xs = MAP (λ(a,b). (a, map_lit g b)) xs
Proof
  Induct>>rw[]>>
  Cases_on`h`>>gvs[]>>
  Cases_on`r`>>gvs[]
QED

Theorem MAP_map_lit_I:
  (∀x. MEM x (MAP lit_var ls) ⇒ f x = x) ⇒
  MAP (map_lit f) ls = ls
Proof
  strip_tac>>
  qspecl_then [`ls`,`f`,`I`] mp_tac MAP_map_lit_cong>>
  gvs[map_lit_I]
QED

Theorem MAP_map_lin_term_I:
  (∀x. MEM x (MAP (lit_var o SND) xs) ⇒ f x = x) ⇒
  MAP (λ(a,b). (a, map_lit f b)) xs = xs
Proof
  Induct_on`xs`>>rw[]>>
  Cases_on`h`>>gvs[]>>
  Cases_on`r`>>gvs[]
QED

Theorem lit_cong:
  w (lit_var x) = w' (lit_var x) ⇒
  (lit w x ⇔ lit w' x)
Proof
  Cases_on`x`>>gvs[]
QED

Theorem lit_EVERY_cong:
  (∀x. MEM x (MAP lit_var ls) ⇒ w x = w' x) ⇒
  (EVERY (lit w) ls ⇔ EVERY (lit w') ls)
Proof
  Induct_on`ls`>>rw[]>>
  Cases_on`h`>>gvs[]
QED

Theorem eval_lin_term_cong:
  (∀x. MEM x xs ⇒ eval_term f x = eval_term g x) ⇒
  eval_lin_term f xs = eval_lin_term g xs
Proof
  Induct_on`xs`>>rw[]>>
  fs[eval_lin_term_def,iSUM_def]
QED

Theorem eval_lin_term_cong_vars:
  (∀x. MEM x (MAP (lit_var o SND) xs) ⇒ w x = w' x) ⇒
  eval_lin_term w xs = eval_lin_term w' xs
Proof
  strip_tac>>
  match_mp_tac eval_lin_term_cong>>
  gvs[MEM_MAP,PULL_EXISTS,FORALL_PROD]>>
  rw[]>>
  first_x_assum drule>>
  Cases_on`p_2`>>gvs[]
QED

Definition map_pbhd_def[simp]:
  (map_pbhd f (Fwd ls rel) = Fwd (MAP (map_lit f) ls) rel) ∧
  (map_pbhd f (Bwd l op) = Bwd (map_lit f l) op) ∧
  (map_pbhd f (Iff l op) = Iff (map_lit f l) op)
End

Definition map_pbc_def:
  map_pbc f (hd,xs,n) =
    (map_pbhd f hd,MAP (λ(a,b). (a, map_lit f b)) xs,n)
End

Theorem eval_lin_term_MAP:
  eval_lin_term w (MAP (λ(a,b). (a, map_lit f b)) xs) =
  eval_lin_term (w o f) xs
Proof
  simp[eval_lin_term_def]>>
  AP_TERM_TAC>>
  match_mp_tac LIST_EQ>>simp[EL_MAP]>>
  rw[]>>
  Cases_on`EL x xs`>>fs[]>>
  Cases_on`r`>>simp[map_lit_def]
QED

Theorem satisfies_map_pbc:
  satisfies_pbc w (map_pbc f pbc) ⇔
  satisfies_pbc (w o f) pbc
Proof
  PairCases_on`pbc`>>
  Cases_on`pbc0`>>
  simp[satisfies_pbc_def,map_pbc_def,eval_lin_term_MAP,lit_EVERY_map_lit,
    lit_map_lit]
QED

Theorem satisfies_map_pbf:
  satisfies w (IMAGE (map_pbc f) pbf) ⇔
  satisfies (w o f) pbf
Proof
  fs[satisfies_def,PULL_EXISTS]>>
  metis_tac[satisfies_map_pbc]
QED

Theorem map_pbc_o:
  map_pbc f (map_pbc g pbc) = map_pbc (f o g) pbc
Proof
  PairCases_on`pbc`>>
  Cases_on`pbc0`>>
  simp[map_pbc_def,map_lin_term_o,MAP_map_lit_o,map_lit_o]
QED

Theorem map_pbc_I:
  (∀x. x ∈ pbc_vars pbc ⇒ f x = x) ⇒
  map_pbc f pbc = pbc
Proof
  PairCases_on`pbc`>>
  namedCases_on`pbc0` ["ls rel","l op","l op"]>>
  simp[pbc_vars_def,map_pbc_def]>>
  strip_tac>>
  DEP_REWRITE_TAC[MAP_map_lit_I,MAP_map_lin_term_I]>>
  rw[]>>
  Cases_on`l`>>gvs[]
QED

Theorem map_pbhd_cong:
  (∀x. x ∈ pbhd_vars hd ⇒ f x = g x) ⇒
  map_pbhd f hd = map_pbhd g hd
Proof
  namedCases_on`hd` ["ls rel","l op","l op"]>>rw[]
  >- (
    match_mp_tac MAP_map_lit_cong>>
    gvs[])>>
  match_mp_tac map_lit_cong>>
  gvs[]
QED

Theorem map_pbc_cong:
  (∀x. x ∈ pbc_vars c ⇒ f x = g x) ⇒
  map_pbc f c = map_pbc g c
Proof
  PairCases_on`c`>>
  rw[map_pbc_def,pbc_vars_def]
  >- (
    match_mp_tac map_pbhd_cong>>
    metis_tac[IN_UNION])>>
  match_mp_tac MAP_map_lin_term_cong>>
  gvs[MEM_MAP]>>
  metis_tac[IN_UNION]
QED

Theorem pbhd_vars_map_pbhd:
  pbhd_vars (map_pbhd f hd) = IMAGE f (pbhd_vars hd)
Proof
  Cases_on`hd`>>
  simp[LIST_TO_SET_MAP,MAP_MAP_o,o_DEF,IMAGE_IMAGE,lit_var_map_lit]
QED

Theorem pbc_vars_map_pbc:
  pbc_vars (map_pbc f pbc) =
  IMAGE f (pbc_vars pbc)
Proof
  PairCases_on`pbc`>>
  simp[pbc_vars_def,map_pbc_def,o_DEF,MAP_MAP_o,LAMBDA_PROD,LIST_TO_SET_MAP,IMAGE_IMAGE,lit_var_map_lit,pbhd_vars_map_pbhd]
QED

Theorem pbf_vars_IMAGE:
  pbf_vars (IMAGE (map_pbc f) pbf) =
  IMAGE f (pbf_vars pbf)
Proof
  rw[pbf_vars_def,IMAGE_BIGUNION,IMAGE_IMAGE,o_DEF]>>
  simp[pbc_vars_map_pbc]
QED

Theorem satisfies_INJ:
  INJ f s UNIV ∧
  pbf_vars pbf ⊆ s ∧
  satisfies w pbf ⇒
  satisfies (w o LINV f s) (IMAGE (map_pbc f) pbf)
Proof
  rw[]>>
  match_mp_tac (GEN_ALL (iffLR satisfies_map_pbf))>>
  simp[IMAGE_IMAGE,o_DEF]>>
  simp[map_pbc_o,o_DEF]>>
  drule LINV_DEF>>strip_tac>>
  qmatch_goalsub_abbrev_tac`satisfies w A`>>
  qsuff_tac`A = pbf`>>fs[]>>
  unabbrev_all_tac>>rw[EXTENSION,EQ_IMP_THM]
  >- (
    DEP_REWRITE_TAC [map_pbc_I]>>simp[]>>
    fs[pbf_vars_def,PULL_EXISTS,SUBSET_DEF]>>
    metis_tac[])>>
  qexists_tac`x`>>simp[]>>
  match_mp_tac (GSYM map_pbc_I)>>
  fs[pbf_vars_def,PULL_EXISTS,SUBSET_DEF]>>
  metis_tac[]
QED

Theorem satisfies_pbc_vars:
  (∀x. x ∈ pbc_vars c ⇒ w x = w' x) ⇒
  satisfies_pbc w c ⇒
  satisfies_pbc w' c
Proof
  PairCases_on`c`>>
  strip_tac>>
  `eval_lin_term w c1 = eval_lin_term w' c1` by (
    match_mp_tac eval_lin_term_cong_vars>>
    gvs[pbc_vars_def]>>
    metis_tac[])>>
  namedCases_on`c0` ["ls rel","l op","l op"]
  >- (
    `EVERY (lit w) ls ⇔ EVERY (lit w') ls` by (
      match_mp_tac lit_EVERY_cong>>
      gvs[pbc_vars_def]>>
      metis_tac[])>>
    fs[satisfies_pbc_def])>>
  `lit w l ⇔ lit w' l` by (
    match_mp_tac lit_cong>>
    gvs[pbc_vars_def])>>
  fs[satisfies_pbc_def]
QED

Theorem satisfies_pbf_vars:
  (∀x. x ∈ pbf_vars f ⇒ w x = w' x) ⇒
  satisfies w f ⇒
  satisfies w' f
Proof
  rw[satisfies_def,pbf_vars_def]>>
  metis_tac[satisfies_pbc_vars]
QED

Theorem satisfies_INJ_2:
  satisfies (w o f) pbf ⇒
  satisfies w (IMAGE (map_pbc f) pbf)
Proof
  simp[satisfies_map_pbf]
QED

Theorem satisfiable_INJ_iff:
  INJ f (pbf_vars pbf) UNIV ⇒
  (satisfiable (IMAGE (map_pbc f) pbf) ⇔
  satisfiable pbf)
Proof
  rw[satisfiable_def,EQ_IMP_THM]
  >-
    metis_tac[satisfies_map_pbf]>>
  drule satisfies_INJ>>
  disch_then (drule_at Any)>>
  simp[]>>
  metis_tac[]
QED

(* projecting set ws of solutions onto preserved set *)
Definition proj_pres_def:
  proj_pres pres ws =
    IMAGE (λw. pres ∩ w) ws
End

Theorem FINITE_proj_pres:
  FINITE pres ⇒
  FINITE (proj_pres pres ws)
Proof
  rw[proj_pres_def]>>
  `IMAGE (λw. pres ∩ w) ws ⊆ {s | s ⊆ pres}` by
    (rw[SUBSET_DEF]>>fs[IN_INTER])>>
  `FINITE {s | s ⊆ pres}` by
    (irule iterateTheory.FINITE_POWERSET>>
    fs[])>>
  metis_tac[SUBSET_FINITE]
QED

(* Conclusions about a pseudoboolean formula and objective. *)
Datatype:
  concl =
  | NoConcl
  | DSat
  | DUnsat
  | OBounds (int option) (int option)
  | EEnum num bool (* number of sols, bool indicates whether it is complete *)
End

(* Semantics of a conclusion
  Note: lbi, ubi are optional values where
    NONE represents positive infinity when minimising and
    negative infinity when maximising (for both lbi and ubi)

  When minimising:
  if lbi = NONE (infinity), then the formula is unsat
  else, lbi = SOME lb where lb is a lower bound on the objective

  if ubi = NONE (infinity), no conclusion
  else, ubi = SOME ub where ub is attained by some assignment

  When maximising, symmetrically:
  if ubi = NONE (-infinity), then the formula is unsat
  else, ubi = SOME ub where ub is an upper bound on the objective

  if lbi = NONE (-infinity), no conclusion
  else, lbi = SOME lb where lb is attained by some assignment
*)
Definition sem_concl_def:
  (sem_concl pbf obj pres NoConcl = T) ∧
  (sem_concl pbf obj pres DSat = satisfiable pbf) ∧
  (sem_concl pbf obj pres DUnsat = unsatisfiable pbf) ∧
  (sem_concl pbf obj pres (OBounds lbi ubi) =
    case obj of
      SOME (PMax,_) =>
      ((case lbi of
        NONE => T
      | SOME lb =>
        (∃w. satisfies w pbf ∧ lb ≤ eval_obj obj w)) ∧
      (case ubi of
        NONE => unsatisfiable pbf
      | SOME ub =>
        (∀w. satisfies w pbf ⇒ eval_obj obj w ≤ ub)))
    | _ =>
      ((case lbi of
        NONE => unsatisfiable pbf
      | SOME lb =>
        (∀w. satisfies w pbf ⇒ lb ≤ eval_obj obj w)) ∧
      (case ubi of
        NONE => T
      | SOME ub =>
        (∃w. satisfies w pbf ∧ eval_obj obj w ≤ ub)))) ∧
  (sem_concl pbf obj pres (EEnum n complete) =
    (n ≤ CARD (proj_pres pres {w | satisfies w pbf}) ∧
    (complete ⇒
      CARD (proj_pres pres {w | satisfies w pbf}) ≤ n)))
End

Theorem eval_lin_term_INJ:
  INJ f s UNIV ∧
  set (MAP (lit_var o SND) xs) ⊆ s ⇒
  eval_lin_term w xs =
  eval_lin_term (w o LINV f s) (MAP (λ(a,b). (a, map_lit f b)) xs)
Proof
  rw[]>>
  simp[eval_lin_term_MAP]>>
  match_mp_tac eval_lin_term_cong>>
  fs[FORALL_PROD,SUBSET_DEF,MEM_MAP,PULL_EXISTS]>>
  rw[]>>
  first_x_assum drule>>rw[]>>
  rename1`lit_var l`>>
  Cases_on`l`>>fs[]>>
  DEP_REWRITE_TAC[LINV_DEF]>>
  metis_tac[]
QED

Definition obj_vars_def:
  (obj_vars NONE = {}) ∧
  (obj_vars (SOME (d,xs,c)) =
    set (MAP (lit_var o SND) xs))
End

Definition map_obj_def:
  (map_obj f NONE = NONE) ∧
  (map_obj f (SOME (d,xs,c)) =
    SOME(d,MAP (λ(a,b). (a, map_lit f b)) xs,c))
End

Theorem eval_obj_map_obj:
  eval_obj (map_obj f obj) w =
  eval_obj obj (w o f)
Proof
  Cases_on`obj`>>rw[map_obj_def,eval_obj_def]>>
  PairCases_on`x`>>simp[map_obj_def,eval_lin_term_MAP]
QED

Theorem obj_cost_map_obj[simp]:
  obj_cost (map_obj f obj) x = obj_cost obj x
Proof
  Cases_on`obj`
  >- simp[map_obj_def,obj_cost_def]>>
  rename1`SOME ob`>>
  PairCases_on`ob`>>
  simp[map_obj_def,obj_cost_def]
QED

Theorem eval_obj_cong:
  (∀x. x ∈ obj_vars obj ⇒ f x = g x) ⇒
  eval_obj obj f = eval_obj obj g
Proof
  Cases_on`obj`>>rw[eval_obj_def]>>
  PairCases_on`x`>>fs[obj_vars_def,MEM_MAP]>>
  match_mp_tac eval_lin_term_cong>>
  fs[PULL_EXISTS,FORALL_PROD]>>rw[]>>first_x_assum drule>>
  Cases_on`p_2`>>fs[]
QED

(* An injective renaming of a formula and objective preserves the objective
  values of its solutions, in both directions *)
Theorem sols_map_obj_INJ:
  INJ f (pbf_vars pbf ∪ obj_vars obj) UNIV ⇒
  (∀fw. satisfies fw (IMAGE (map_pbc f) pbf) ⇒
    satisfies (fw o f) pbf ∧
    eval_obj (map_obj f obj) fw = eval_obj obj (fw o f)) ∧
  (∀w. satisfies w pbf ⇒
    ∃fw. satisfies fw (IMAGE (map_pbc f) pbf) ∧
      eval_obj (map_obj f obj) fw = eval_obj obj w)
Proof
  rw[]
  >- gvs[satisfies_map_pbf]
  >- simp[eval_obj_map_obj]>>
  qabbrev_tac`s = pbf_vars pbf ∪ obj_vars obj`>>
  qexists_tac`w o LINV f s`>>
  CONJ_TAC
  >- (
    irule satisfies_INJ>>
    simp[Abbr`s`])>>
  simp[eval_obj_map_obj]>>
  match_mp_tac eval_obj_cong>>
  rw[]>>
  DEP_REWRITE_TAC[LINV_DEF]>>
  simp[Abbr`s`]>>
  metis_tac[]
QED

(* take x, y, z -> bool
  f x, f y, f z -> bool *)
Theorem image_sol_set:
  INJ f (pbf_vars pbf ∪ obj_vars obj ∪ pres) UNIV ∧
  (∀x y. x ∈ pres ∧ f x = f y ⇒ x = y) ⇒
  IMAGE (λpfw. pfw o f)
  (proj_pres (IMAGE f pres)
    {fw | satisfies fw (IMAGE (map_pbc f) pbf) ∧
           obj_cost obj (eval_obj (map_obj f obj) fw) ≤ v}) =
  proj_pres pres
    {w | satisfies w pbf ∧ obj_cost obj (eval_obj obj w) ≤ v}
Proof
  rw[proj_pres_def,Once EXTENSION,EQ_IMP_THM]
  >- (
    rename1`eval_obj _ fw`>>
    gvs[eval_obj_map_obj,FORALL_AND_THM,IMP_CONJ_THM]>>
    drule (iffLR satisfies_map_pbf)>>
    strip_tac>>
    first_x_assum (irule_at Any)>>simp[]>>
    simp[o_DEF,EXTENSION]>>
    rw[EQ_IMP_THM]>>gvs[IN_DEF]>>
    metis_tac[])
  >- (
    drule satisfies_INJ>>
    disch_then (drule_at Any)>>
    simp[SUBSET_DEF]>>
    disch_then (irule_at Any)>>
    simp[eval_obj_map_obj]>>
    CONJ_TAC >- (
      simp[o_DEF,EXTENSION]>>
      rw[EQ_IMP_THM]
      >- metis_tac[]
      >- (
        DEP_REWRITE_TAC[LINV_DEF]>>
        gvs[IN_DEF]>>
        metis_tac[])
      >- metis_tac[]
      >- (
        pop_assum mp_tac>>
        simp[]>>
        DEP_REWRITE_TAC[LINV_DEF]>>
        gvs[IN_DEF]>>
        metis_tac[]))>>
    pop_assum mp_tac>>
    qmatch_goalsub_abbrev_tac`A ≤ _ ⇒ B ≤ _`>>
    qsuff_tac`A=B`
    >-
      rw[]>>
    unabbrev_all_tac>>
    simp[]>>
    match_mp_tac eval_obj_cong>>rw[]>>
    DEP_REWRITE_TAC[LINV_DEF]>>
    fs[]>>metis_tac[])
QED

(* TODO: could be unified with above *)
Theorem image_sol_set':
  INJ f (pbf_vars pbf ∪ pres) UNIV ∧
  (∀x y. x ∈ pres ∧ f x = f y ⇒ x = y) ⇒
  IMAGE (λpfw. pfw o f)
  (proj_pres (IMAGE f pres)
    {fw | satisfies fw (IMAGE (map_pbc f) pbf)}) =
  proj_pres pres {w | satisfies w pbf}
Proof
  rw[proj_pres_def,Once EXTENSION,EQ_IMP_THM]
  >- (
    drule (iffLR satisfies_map_pbf)>>
    strip_tac>>
    first_x_assum (irule_at Any)>>simp[]>>
    simp[o_DEF,EXTENSION]>>
    rw[EQ_IMP_THM]>>gvs[IN_DEF]>>
    metis_tac[])
  >- (
    drule satisfies_INJ>>
    disch_then (drule_at Any)>>
    simp[SUBSET_DEF]>>
    disch_then (irule_at Any)>>
    simp[]>>
    simp[o_DEF,EXTENSION]>>
    rw[EQ_IMP_THM]
    >- metis_tac[]
    >- (
      DEP_REWRITE_TAC[LINV_DEF]>>
      gvs[IN_DEF]>>
      metis_tac[])
    >- metis_tac[]
    >- (
      pop_assum mp_tac>>
      simp[]>>
      DEP_REWRITE_TAC[LINV_DEF]>>
      gvs[IN_DEF]>>
      metis_tac[]))
QED

Theorem BIJ_IMAGE_proj_pres:
  BIJ (λpfw. pfw o f)
  (proj_pres (IMAGE f pres) ws)
  (IMAGE (λpfw. pfw o f)
  (proj_pres (IMAGE f pres) ws))
Proof
  match_mp_tac INJ_IMAGE_BIJ>>
  qexists_tac`UNIV`>>
  simp[INJ_DEF,proj_pres_def,PULL_EXISTS]>>rw[EXTENSION]>>
  gvs[o_DEF,PULL_EXISTS]>>
  metis_tac[]
QED

Theorem concl_INJ_iff:
  INJ f (pbf_vars pbf ∪ obj_vars obj ∪ pres) UNIV ∧
  FINITE pres ∧
  (∀x y. x ∈ pres ∧ f x = f y ⇒ x = y)
  ⇒
  sem_concl pbf obj pres concl =
  sem_concl (IMAGE (map_pbc f) pbf) (map_obj f obj) (IMAGE f pres) concl
Proof
  Cases_on`concl`>>rw[sem_concl_def]
  >- (
    match_mp_tac (GSYM satisfiable_INJ_iff)>>
    match_mp_tac INJ_SUBSET>>
    first_x_assum (irule_at Any)>>
    simp[SUBSET_DEF])
  >- (
    simp[unsatisfiable_def]>>
    match_mp_tac (GSYM satisfiable_INJ_iff)>>
    match_mp_tac INJ_SUBSET>>
    first_x_assum (irule_at Any)>>
    simp[SUBSET_DEF])
  >- (
    ‘INJ f (pbf_vars pbf ∪ obj_vars obj) UNIV’ by (
      match_mp_tac INJ_SUBSET>>
      first_x_assum (irule_at Any)>>
      simp[SUBSET_DEF])>>
    drule sols_map_obj_INJ>>
    strip_tac>>
    ‘unsatisfiable (IMAGE (map_pbc f) pbf) ⇔ unsatisfiable pbf’ by (
      simp[unsatisfiable_def]>>
      match_mp_tac satisfiable_INJ_iff>>
      match_mp_tac INJ_SUBSET>>
      first_x_assum (irule_at Any)>>
      simp[SUBSET_DEF])>>
    Cases_on`obj`
    >- (
      gvs[map_obj_def]>>
      every_case_tac>>
      metis_tac[])>>
    rename1`SOME ob`>>
    PairCases_on`ob`>>
    Cases_on`ob0`>>
    gvs[map_obj_def]>>
    every_case_tac>>
    metis_tac[])
  >- (
    qmatch_goalsub_abbrev_tac`_ ≤ A ∧ _ ⇔ _ ≤ B ∧ _`>>
    `A = B` by (
      unabbrev_all_tac>>
      irule FINITE_BIJ_CARD>>
      simp[FINITE_proj_pres]>>
      DEP_ONCE_REWRITE_TAC[GSYM image_sol_set']>>
      CONJ_TAC >- (
        fs[INJ_DEF]>>
        metis_tac[] )>>
      simp[Once BIJ_SYM]>>
      metis_tac[BIJ_IMAGE_proj_pres])>>
    simp[])
QED

(* Output section for a pseudoboolean formula.
  Note: equisolvable is generalization of equienumerability.
    see sem_output_equisolvable_NONE *)
Datatype:
  output =
  | NoOutput
  | Derivable
  | Equisatisfiable
  | Equioptimal
  | Equisolvable
End

(* Semantics of an output section wrt a derived bound.
  The bound b is a value of the input objective obj: only solutions strictly
  better than b (below b when minimising, above b when maximising) need to
  be preserved. Solutions are compared by the cost of their objective value
  (see obj_cost), at every cost threshold v better than the bound's cost.
  If obj and obj' have different directions, their optimal values are
  negations of each other.
  TODO: BIJ f uniform or non-uniform in v for Equisolvable?
  TODO: support partial enumeration *)
Definition sem_output_def:
  (sem_output pbf obj pres bound pbf' obj' pres' NoOutput = T) ∧
  (sem_output pbf obj pres bound pbf' obj' pres' Derivable =
    (satisfiable pbf ⇒ satisfiable pbf')) ∧
  (sem_output pbf obj pres bound pbf' obj' pres' Equisatisfiable =
    (satisfiable pbf ⇔ satisfiable pbf')) ∧
  (sem_output pbf obj pres bound pbf' obj' pres' Equioptimal =
    ∀v.
    (case bound of NONE => T | SOME b => v < obj_cost obj b) ⇒
    (
      (∃w. satisfies w pbf ∧ obj_cost obj (eval_obj obj w) ≤ v) ⇔
      (∃w'. satisfies w' pbf' ∧ obj_cost obj' (eval_obj obj' w') ≤ v)
    )
  ) ∧
  (sem_output pbf obj pres bound pbf' obj' pres' Equisolvable =
    ∀v.
    (case bound of NONE => T | SOME b => v < obj_cost obj b) ⇒
    ∃f.
    (
        BIJ f
        (proj_pres pres
          {w | satisfies w pbf ∧ obj_cost obj (eval_obj obj w) ≤ v})
        (proj_pres pres'
          {w' | satisfies w' pbf' ∧ obj_cost obj' (eval_obj obj' w') ≤ v})
    )
  )
End

Theorem sem_output_equioptimal_NONE_imp_equisatisfiable:
  sem_output pbf obj pres NONE pbf' obj' pres' Equioptimal ⇒
  sem_output pbf obj pres NONE pbf' obj' pres' Equisatisfiable
Proof
  rw[sem_output_def,satisfiable_def]>>
  metis_tac[integerTheory.INT_LE_TOTAL]
QED

(* Equioptimal problems have the same optimal cost; in particular, the same
  optimal value when their objectives have the same direction *)
Theorem sem_output_equioptimal_NONE_optimal_val:
  sem_output pbf obj pres NONE pbf' obj' pres' Equioptimal ⇒
  OPTION_MAP (obj_cost obj) (optimal_val pbf obj) =
  OPTION_MAP (obj_cost obj') (optimal_val pbf' obj')
Proof
  strip_tac>>
  drule sem_output_equioptimal_NONE_imp_equisatisfiable>>
  reverse (Cases_on`satisfiable pbf`)
  >-
    rw[sem_output_def,optimal_val_def]>>
  rw[sem_output_def]>>
  gvs[satisfiable_def]>>
  ‘∃w1. optimal w1 pbf obj’ by
    metis_tac[optimal_exists]>>
  ‘∃w2. optimal w2 pbf' obj'’ by
    metis_tac[optimal_exists]>>
  imp_res_tac optimal_optimal_val>>
  simp[]>>
  gvs[sem_output_def,optimal_def]>>
  metis_tac[integerTheory.INT_LE_ANTISYM,integerTheory.INT_LE_TRANS,
    integerTheory.INT_LE_REFL]
QED

Theorem sem_output_equisolvable_imp_equioptimal:
  sem_output pbf obj pres bound pbf' obj' pres' Equisolvable ⇒
  sem_output pbf obj pres bound pbf' obj' pres' Equioptimal
Proof
  rw[sem_output_def,satisfiable_def]>>
  first_x_assum drule>>rw[]>>
  gvs[BIJ_DEF,proj_pres_def,SURJ_DEF]>>
  metis_tac[]
QED

(* The unbounded version, i.e., all solutions are preserved.
  This should be the main case where we will use this... *)
Theorem sem_output_equisolvable_NONE:
  sem_output pbf obj pres NONE pbf' obj' pres' Equisolvable ⇒
  ∃f.
    BIJ f
      (proj_pres pres {w | satisfies w pbf})
      (proj_pres pres' {w' | satisfies w' pbf'})
Proof
  rw[sem_output_def]>>
  `∃v.
    (∀w. ABS (eval_obj obj w) ≤ v) ∧
    (∀w. ABS (eval_obj obj' w) ≤ v)` by
      metis_tac[eval_obj_bounded,integerTheory.INT_LE_TRANS,
        integerTheory.INT_LE_TOTAL]>>
  first_x_assum(qspec_then`v` strip_assume_tac)>>
  qexists_tac`f`>>
  qmatch_asmsub_abbrev_tac`BIJ f (_ _ A) (_ _ B)`>>
  `A = {w | satisfies w pbf} ∧ B = {w' | satisfies w' pbf'}` by (
    unabbrev_all_tac>>
    rw[EXTENSION]>>
    metis_tac[obj_cost_le_ABS,integerTheory.INT_LE_TRANS])>>
  gvs[]
QED

(* The optimal solutions are those whose cost is at most the optimal cost *)
Theorem optimal_val_iff:
  optimal_val pbf obj = SOME v ⇒
  (optimal w pbf obj
  ⇔
  satisfies w pbf ∧ obj_cost obj (eval_obj obj w) ≤ obj_cost obj v)
Proof
  rw[optimal_val_def]>>
  gvs[satisfiable_def]>>
  ‘optimal (@w. optimal w pbf obj) pbf obj’ by
    metis_tac[optimal_exists,SELECT_AX]>>
  gvs[optimal_def]>>
  metis_tac[integerTheory.INT_LE_TRANS]
QED

(* In particular, there is a bijection on projections of the optimal solutions *)
Theorem sem_output_equisolvable_NONE_2:
  sem_output pbf obj pres NONE pbf' obj' pres' Equisolvable ⇒
  ∃f.
    BIJ f
      (proj_pres pres {w | optimal w pbf obj})
      (proj_pres pres' {w' | optimal w' pbf' obj'})
Proof
  rw[]>>
  reverse (Cases_on`satisfiable pbf`)
  >- (
    drule sem_output_equisolvable_NONE>>
    rw[]>>qexists_tac`f`>>
    gvs[satisfiable_def,proj_pres_def,optimal_def,EXTENSION])>>
  drule sem_output_equisolvable_imp_equioptimal>>
  strip_tac>>
  drule sem_output_equioptimal_NONE_optimal_val>>
  pop_assum kall_tac>>
  strip_tac>>
  `∃v. optimal_val pbf obj = SOME v` by
    gvs[optimal_val_def]>>
  `∃v'. optimal_val pbf' obj' = SOME v'` by (
    Cases_on`optimal_val pbf' obj'`>>
    gvs[])>>
  gvs[sem_output_def]>>
  first_x_assum(qspec_then`obj_cost obj v` mp_tac)>>
  rw[]>>
  qexists_tac`f`>>
  qmatch_asmsub_abbrev_tac`BIJ f (_ _ A) (_ _ B)`>>
  qmatch_goalsub_abbrev_tac`BIJ f (_ _ A') (_ _ B')`>>
  `A = A' ∧ B = B'` by (
    unabbrev_all_tac>>
    rw[EXTENSION]>>
    metis_tac[optimal_val_iff])>>
  rw[]
QED

(* Applying an injection on variables for input/output problems preserves their semantic output relation *)
Theorem output_INJ_iff:
  INJ f (pbf_vars pbf ∪ obj_vars obj ∪ pres) UNIV ∧
  INJ g (pbf_vars pbf' ∪ obj_vars obj' ∪ pres') UNIV ∧
  (∀x y. x ∈ pres ∧ f x = f y ⇒ x = y) ∧
  (∀x y. x ∈ pres' ∧ g x = g y ⇒ x = y)
  ⇒
  sem_output pbf obj pres bound pbf' obj' pres' output =
  sem_output
    (IMAGE (map_pbc f) pbf) (map_obj f obj) (IMAGE f pres)
    bound
    (IMAGE (map_pbc g) pbf') (map_obj g obj') (IMAGE g pres')
    output
Proof
  Cases_on`output`>>rw[sem_output_def]
  >- (
    rw[]>>
    DEP_REWRITE_TAC [satisfiable_INJ_iff]>>
    rw[]>>
    match_mp_tac INJ_SUBSET>>
    asm_exists_tac>>simp[SUBSET_DEF])
  >- (
    rw[]>>
    DEP_REWRITE_TAC [satisfiable_INJ_iff]>>
    rw[]>>
    match_mp_tac INJ_SUBSET>>
    asm_exists_tac>>simp[SUBSET_DEF])
  >- (
    `INJ f (pbf_vars pbf ∪ obj_vars obj) UNIV ∧
     INJ g (pbf_vars pbf' ∪ obj_vars obj') UNIV` by (
      conj_tac>>
      match_mp_tac INJ_SUBSET>>
      first_x_assum (irule_at Any)>>
      simp[SUBSET_DEF])>>
    imp_res_tac sols_map_obj_INJ>>
    `∀v.
      ((∃w. satisfies w pbf ∧ obj_cost obj (eval_obj obj w) ≤ v) ⇔
       (∃fw. satisfies fw (IMAGE (map_pbc f) pbf) ∧
         obj_cost obj (eval_obj (map_obj f obj) fw) ≤ v)) ∧
      ((∃w. satisfies w pbf' ∧ obj_cost obj' (eval_obj obj' w) ≤ v) ⇔
       (∃gw. satisfies gw (IMAGE (map_pbc g) pbf') ∧
         obj_cost obj' (eval_obj (map_obj g obj') gw) ≤ v))` by
      metis_tac[]>>
    simp[])
  >- (
    qmatch_asmsub_abbrev_tac`INJ f fd _`>>
    qmatch_asmsub_abbrev_tac`INJ g gd _`>>
    ho_match_mp_tac (METIS_PROVE []
    ``(∀v. P v ⇒ (X v ⇔ Y v)) ⇒
      ((∀v. P v ⇒ X v) ⇔ (∀v. P v ⇒ Y v))``)>>
    rw[EQ_IMP_THM]
    (* We're chase the following diagram (all lines are BIJ)
        ww  --AA--  ww'
        |            |
        BB          CC
        |            |
        fww --DD-- gww *)
    >- (
      qmatch_asmsub_abbrev_tac `BIJ AA ww ww'`>>
      qmatch_goalsub_abbrev_tac `BIJ _ fww fww'`>>
      `∃BB. BIJ BB ww fww` by (
        unabbrev_all_tac>>
        DEP_ONCE_REWRITE_TAC[GSYM image_sol_set]>>
        simp[Once BIJ_SYM]>>
        metis_tac[BIJ_IMAGE_proj_pres])>>
      `∃CC. BIJ CC ww' fww'` by (
        unabbrev_all_tac>>
        DEP_ONCE_REWRITE_TAC[GSYM image_sol_set |> Q.GEN`f` |> Q.SPEC`g` |> INST_TYPE [beta |-> delta]]>>
        simp[Once BIJ_SYM]>>
        metis_tac[BIJ_IMAGE_proj_pres]) >>
      metis_tac[BIJ_SYM,BIJ_TRANS])
    >- (
      qmatch_asmsub_abbrev_tac `BIJ DD fww fww'`>>
      qmatch_goalsub_abbrev_tac `BIJ _ ww ww'`>>
      `∃BB. BIJ BB ww fww` by (
        unabbrev_all_tac>>
        DEP_ONCE_REWRITE_TAC[GSYM image_sol_set]>>
        simp[Once BIJ_SYM]>>
        metis_tac[BIJ_IMAGE_proj_pres])>>
      `∃CC. BIJ CC ww' fww'` by (
        unabbrev_all_tac>>
        DEP_ONCE_REWRITE_TAC[GSYM image_sol_set |> Q.GEN`f` |> Q.SPEC`g` |> INST_TYPE [beta |-> delta]]>>
        simp[Once BIJ_SYM]>>
        metis_tac[BIJ_IMAGE_proj_pres]) >>
      metis_tac[BIJ_SYM,BIJ_TRANS]))
QED

(* Every objective is equivalent to minimising its cost *)
Definition min_obj_def:
  min_obj NONE = NONE ∧
  min_obj (SOME (PMin,f,c)) = SOME (PMin,f,c) ∧
  min_obj (SOME (PMax,f,c)) = SOME (PMin,MAP (λ(a,l). (-a,l)) f,-c)
End

Theorem eval_lin_term_neg:
  eval_lin_term w (MAP (λ(a,l). (-a,l)) f) = -eval_lin_term w f
Proof
  Induct_on`f`>>
  simp[FORALL_PROD,integerTheory.INT_NEG_ADD,integerTheory.INT_MUL_LNEG]
QED

Theorem eval_obj_min_obj:
  eval_obj (min_obj obj) w = obj_cost obj (eval_obj obj w)
Proof
  Cases_on`obj`
  >- simp[min_obj_def,eval_obj_def,obj_cost_def]>>
  rename1`SOME ob`>>
  PairCases_on`ob`>>
  Cases_on`ob0`>>
  simp[min_obj_def,eval_obj_def,obj_cost_def,eval_lin_term_neg,
    integerTheory.INT_NEG_ADD]
QED

Theorem min_obj_cases:
  ∀obj. min_obj obj = NONE ∨ ∃f c. min_obj obj = SOME (PMin,f,c)
Proof
  Cases
  >- simp[min_obj_def]>>
  rename1`SOME ob`>>
  PairCases_on`ob`>>
  Cases_on`ob0`>>
  simp[min_obj_def]
QED

Theorem obj_cost_min_obj[simp]:
  obj_cost (min_obj obj) x = x
Proof
  Cases_on`obj`
  >- simp[min_obj_def,obj_cost_def]>>
  rename1`SOME ob`>>
  PairCases_on`ob`>>
  Cases_on`ob0`>>
  simp[min_obj_def,obj_cost_def]
QED

(* A conclusion about the cost of obj, i.e., about minimising min_obj obj.
  Bounds on the value of a maximised objective are negated and swapped *)
Definition obj_cost_concl_def:
  (obj_cost_concl obj (OBounds lbi ubi) =
    case obj of
      SOME (PMax,_) =>
        OBounds (OPTION_MAP (λv. -v) ubi) (OPTION_MAP (λv. -v) lbi)
    | _ => OBounds lbi ubi) ∧
  (obj_cost_concl obj concl = concl)
End

Theorem obj_cost_concl_obj_cost_concl[simp]:
  obj_cost_concl obj (obj_cost_concl obj concl) = concl
Proof
  Cases_on`concl`>>
  rw[obj_cost_concl_def]>>
  every_case_tac>>
  gvs[obj_cost_concl_def,OPTION_MAP_COMPOSE,combinTheory.o_DEF]
QED

Theorem sem_concl_min_obj:
  sem_concl pbf (min_obj obj) pres (obj_cost_concl obj concl) =
  sem_concl pbf obj pres concl
Proof
  Cases_on`concl`>>
  simp[obj_cost_concl_def,sem_concl_def]>>
  rename1`OBounds lbi ubi`>>
  Cases_on`obj`
  >- simp[min_obj_def,sem_concl_def]>>
  rename1`SOME ob`>>
  PairCases_on`ob`>>
  Cases_on`ob0`>>
  simp[sem_concl_def,eval_obj_min_obj]>>
  simp[min_obj_def,obj_cost_def]>>
  Cases_on`lbi`>>
  Cases_on`ubi`>>
  simp[CONJ_COMM]
QED

Theorem sem_output_min_obj:
  sem_output pbf (min_obj obj) pres (OPTION_MAP (obj_cost obj) bound)
    pbf' (min_obj obj') pres' output =
  sem_output pbf obj pres bound pbf' obj' pres' output
Proof
  Cases_on`output`>>
  Cases_on`bound`>>
  simp[sem_output_def,eval_obj_min_obj]
QED

(* For a minimisation objective (min_obj obj = obj), the cost is the value and
  the bounds conclusion takes its minimisation form *)
Theorem obj_cost_min:
  min_obj obj = obj ⇒ obj_cost obj x = x
Proof
  metis_tac[obj_cost_min_obj]
QED

Theorem sem_concl_OBounds_min:
  min_obj obj = obj ⇒
  (sem_concl pbf obj pres (OBounds lbi ubi) ⇔
    (case lbi of
      NONE => unsatisfiable pbf
    | SOME lb => ∀w. satisfies w pbf ⇒ lb ≤ eval_obj obj w) ∧
    (case ubi of
      NONE => T
    | SOME ub => ∃w. satisfies w pbf ∧ eval_obj obj w ≤ ub))
Proof
  strip_tac>>
  ‘obj = NONE ∨ ∃f c. obj = SOME (PMin,f,c)’ by metis_tac[min_obj_cases]>>
  gvs[sem_concl_def]
QED

(* More convenient input representation as lists, used downstream *)
Definition pres_set_list_def:
  pres_set_list pres =
    case pres of NONE => {} | SOME pres => set pres
End

Theorem FINITE_pres_set_list:
  FINITE (pres_set_list pres)
Proof
  rw[pres_set_list_def]>>
  every_case_tac>>simp[]
QED
