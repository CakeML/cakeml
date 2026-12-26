(*
  Encoding of a counting statement as a tagged pseudo-Boolean formula
*)
Theory count_stmt_enc
Ancestors
  count_stmt pbc mlint mlstring
Libs
  preamble

(* The variables of the tagged formula:
  INL
    Val u t : variable u takes value t
    Tag i j : or node i takes its child in position j
  INR i   : node i is active
*)
Datatype:
  cvar = Val num num | Tag num num
End

Type enc_var[pp] = ``:cvar + num``;

(* Rows *)

(* l₁ ∨ … ∨ lₙ *)
Definition clause_def:
  clause ls = (PGe, MAP (λl. (1i,l)) ls, 1i)
End

(* For ls of length k + 1: the guards gs imply at most one of ls,
  as k ~g … 1 ~l₁ … >= k *)
Definition at_most_one_def:
  at_most_one (k:int) gs ls =
    (PGe, MAP (λg. (k, negate g)) gs ++ MAP (λl. (1i, negate l)) ls, k)
End

Definition exactly_one_def:
  exactly_one ls =
    let ts = MAP (λl. (1i,l)) ls in
    [(PGe, ts, 1i); (PLe, ts, 1i)]
End

(* Variables *)

(* The y variables of u, by value *)
Definition yvars_def:
  yvars bnd u = GENLIST (λt. INL (Val u t) : enc_var) (flookup_default 0 bnd u)
End

(* The t variables of an or node i with n children, by position *)
Definition or_tags_def:
  or_tags i n = GENLIST (λj. INL (Tag i j) : enc_var) n
End

Definition tvars_def:
  tvars (c:num,i,nd:(num,num,num) node) =
    case nd of
      Or cs => or_tags i (LENGTH cs)
    | _ => []
End

(* The rows of a node, given its activity literal a and its negation na *)

Definition cube_rows_def:
  cube_rows na ys = MAP (λ(u,t). clause [na; Pos (INL (Val u t))]) ys
End

(* An active or node takes exactly one child position,
  and each tag implies the node is active *)
Definition or_rows_def:
  or_rows i a na cs =
    let n = LENGTH cs in
    let ts = MAP Pos (or_tags i n) in
    clause (na :: ts) ::
    MAP (λt. clause [negate t; a]) ts ++
    (if n < 2 then [] else [at_most_one (&n - 1) [] ts])
End

(* An active distinct node gives each of its variables a value from vs,
  and no two of them the same value *)
Definition distinct_rows_def:
  distinct_rows a na us vs =
    let k = LENGTH us in
    MAP (λu. clause (na :: MAP (λt. Pos (INL (Val u t))) vs)) us ++
    (if k < 2 then []
     else
       let w = &k - 1 in
       MAP (λt. at_most_one w [a] (MAP (λu. Pos (INL (Val u t))) us)) vs)
End

Definition node_rows_def:
  node_rows i nd =
    let a = Pos (INR i : enc_var) in
    let na = Neg (INR i : enc_var) in
    case nd of
      Cube ys => cube_rows na ys
    | And cs => []
    | Or cs => or_rows i a na cs
    | Distinct us vs => distinct_rows a na us vs
End

(* Node i is active iff one of its selectors ss is *)
Definition activation_rows_def:
  activation_rows i ss =
    let a = Pos (INR i : enc_var) in
    clause (Neg (INR i) :: ss) ::
    MAP (λs. clause [a; negate s]) ss
End

(* Selectors *)

(* The selectors of each node are collected in sel, parents first,
  and each new one goes in front *)
Definition add_sel_def:
  add_sel (sel:num |-> enc_var lit list) s c =
    sel |+ (c, s :: flookup_default [] sel c)
End

(* An and node's selector s, given to each of its children *)
Definition and_sels_def:
  (and_sels sel s [] = sel) ∧
  (and_sels sel s (c::cs) = and_sels (add_sel sel s c) s cs)
End

(* An or node p's tag at position j, given to its child there *)
Definition or_sels_def:
  (or_sels sel p (j:num) [] = sel) ∧
  (or_sels sel p j (c::cs) =
    or_sels (add_sel sel (Pos (INL (Tag p j))) c) p (j + 1) cs)
End

Definition child_sels_def:
  child_sels sel i nd =
    case nd of
      And cs => and_sels sel (Pos (INR i)) cs
    | Or cs => or_sels sel i 0 cs
    | _ => sel
End

(* The formula *)

(* The rows of the nodes xs (parents first), each node's rows as one
  block, accumulated so that the blocks end up in increasing order of id *)
Definition encode_nodes_def:
  (encode_nodes r sel acc [] = acc) ∧
  (encode_nodes r sel acc ((c:num,i,nd)::xs) =
    let rows =
      (if i = r then [] else activation_rows i (flookup_default [] sel i)) ++
      node_rows i nd in
    encode_nodes r (child_sels sel i nd) (rows :: acc) xs)
End

(* Each variable takes exactly one value *)
Definition domain_rows_def:
  domain_rows bnd u = exactly_one (MAP Pos (yvars bnd u))
End

(* The tagged formula over k variables with domain sizes bnd,
  nodes xs (parents first) and root r *)
Definition encode_cstmt_def:
  encode_cstmt k bnd (xs:cstmt) r : enc_var pbc list =
    FLAT (GENLIST (domain_rows bnd) k) ++
    [clause [Pos (INR r)]] ++
    FLAT (encode_nodes r FEMPTY [] xs)
End

(* The preserved set: every y variable, then every t variable *)
Definition cstmt_pres_def:
  cstmt_pres k bnd (xs:cstmt) : enc_var list =
    FLAT (GENLIST (yvars bnd) k) ++ FLAT (REVERSE (MAP tvars xs))
End

(* What each kind of row says *)

Theorem satisfies_set:
  satisfies w (set cs) ⇔ EVERY (satisfies_pbc w) cs
Proof
  simp[satisfies_def,EVERY_MEM]
QED

Theorem eval_lin_term_lits:
  eval_lin_term w (MAP (λl. (1i,l)) ls) = &LENGTH (FILTER (lit w) ls)
Proof
  Induct_on ‘ls’>>
  rw[]>>
  intLib.ARITH_TAC
QED

Theorem eval_lin_term_negate_lits:
  eval_lin_term w (MAP (λl. (1i,negate l)) ls) =
  &LENGTH ls - &LENGTH (FILTER (lit w) ls)
Proof
  Induct_on ‘ls’>>
  rw[]>>
  intLib.ARITH_TAC
QED

Theorem eval_lin_term_guards:
  0 ≤ k ⇒
  let n = eval_lin_term w (MAP (λg. (k,negate g)) gs) in
    0 ≤ n ∧
    (EVERY (lit w) gs ⇒ n = 0) ∧
    (¬EVERY (lit w) gs ⇒ k ≤ n)
Proof
  strip_tac>>
  Induct_on ‘gs’>>
  rw[]>>
  Cases_on ‘lit w h’>>
  gvs[]
QED

Theorem LENGTH_FILTER_le_1:
  ALL_DISTINCT ls ⇒
  (LENGTH (FILTER P ls) ≤ 1 ⇔
   ∀x y. MEM x ls ∧ MEM y ls ∧ P x ∧ P y ⇒ x = y)
Proof
  Induct_on ‘ls’>>
  rw[]>>
  gvs[]
  >- (
    simp[DECIDE “SUC n ≤ 1 ⇔ n = 0”,FILTER_EQ_NIL,EVERY_MEM]>>
    metis_tac[])>>
  metis_tac[]
QED

Theorem satisfies_clause:
  satisfies_pbc w (clause ls) ⇔ ∃l. MEM l ls ∧ lit w l
Proof
  simp[clause_def,eval_lin_term_lits,integerTheory.INT_GE,
    DECIDE “1 ≤ n ⇔ n ≠ 0n”,FILTER_EQ_NIL,EXISTS_MEM]
QED

Theorem satisfies_at_most_one:
  &LENGTH ls = k + 1 ∧ 0 ≤ k ∧ ALL_DISTINCT ls ⇒
  (satisfies_pbc w (at_most_one k gs ls) ⇔
   EVERY (lit w) gs ⇒
   ∀x y. MEM x ls ∧ MEM y ls ∧ lit w x ∧ lit w y ⇒ x = y)
Proof
  strip_tac>>
  simp[GSYM LENGTH_FILTER_le_1,at_most_one_def,eval_lin_term_negate_lits,
    SF ETA_ss]>>
  ‘LENGTH (FILTER (lit w) ls) ≤ LENGTH ls’ by simp[LENGTH_FILTER_LEQ]>>
  drule eval_lin_term_guards>>
  disch_then (qspecl_then [‘w’,‘gs’] mp_tac)>>
  strip_tac>>
  Cases_on ‘EVERY (lit w) gs’>>
  full_simp_tac bool_ss [LET_THM]>>
  intLib.COOPER_TAC
QED

Theorem satisfies_exactly_one:
  ALL_DISTINCT ls ⇒
  (EVERY (satisfies_pbc w) (exactly_one ls) ⇔
   (∃l. MEM l ls ∧ lit w l) ∧
   ∀x y. MEM x ls ∧ MEM y ls ∧ lit w x ∧ lit w y ⇒ x = y)
Proof
  strip_tac>>
  assume_tac satisfies_clause>>
  gvs[clause_def,exactly_one_def,eval_lin_term_lits,LENGTH_FILTER_le_1]
QED

(* The value of u is given by exactly one of its y variables *)
Theorem satisfies_domain_rows:
  EVERY (satisfies_pbc w) (domain_rows bnd u) ⇔
  (∃t. t < flookup_default 0 bnd u ∧ w (INL (Val u t))) ∧
  ∀t t'.
    t < flookup_default 0 bnd u ∧ t' < flookup_default 0 bnd u ∧
    w (INL (Val u t)) ∧ w (INL (Val u t')) ⇒ t = t'
Proof
  ‘ALL_DISTINCT (MAP Pos (yvars bnd u))’ by (
    irule ALL_DISTINCT_MAP_INJ>>
    simp[yvars_def,ALL_DISTINCT_GENLIST])>>
  simp[domain_rows_def,satisfies_exactly_one]>>
  simp[yvars_def,MEM_MAP,MEM_GENLIST,PULL_EXISTS]>>
  metis_tac[]
QED

Theorem LENGTH_lt_2_MEM:
  LENGTH ls < 2 ∧ MEM x ls ∧ MEM y ls ⇒ x = y
Proof
  Cases_on ‘ls’>>
  simp[]>>
  Cases_on ‘t’>>
  simp[]
QED

Theorem satisfies_or_rows:
  EVERY (satisfies_pbc w) (node_rows i (Or cs)) ⇔
  (w (INR i) ⇔ ∃j. j < LENGTH cs ∧ w (INL (Tag i j))) ∧
  ∀j j'.
    j < LENGTH cs ∧ j' < LENGTH cs ∧
    w (INL (Tag i j)) ∧ w (INL (Tag i j')) ⇒ j = j'
Proof
  qabbrev_tac ‘ts = MAP Pos (or_tags i (LENGTH cs))’>>
  ‘ALL_DISTINCT ts ∧ LENGTH ts = LENGTH cs ∧
   ∀l. MEM l ts ⇔ ∃j. j < LENGTH cs ∧ l = Pos (INL (Tag i j))’ by (
    simp[Abbr‘ts’,or_tags_def,MEM_MAP,MEM_GENLIST]>>
    conj_tac
    >- (
      irule ALL_DISTINCT_MAP_INJ>>
      simp[ALL_DISTINCT_GENLIST])>>
    metis_tac[])>>
  ‘EVERY (satisfies_pbc w)
     (if LENGTH cs < 2 then [] else [at_most_one (&LENGTH cs − 1) [] ts]) ⇔
   ∀x y. MEM x ts ∧ MEM y ts ∧ lit w x ∧ lit w y ⇒ x = y’ by (
    IF_CASES_TAC
    >- metis_tac[LENGTH_lt_2_MEM,EVERY_DEF]>>
    simp[]>>
    DEP_REWRITE_TAC[satisfies_at_most_one]>>
    simp[]>>
    intLib.ARITH_TAC)>>
  simp[node_rows_def,or_rows_def]>>
  simp[satisfies_clause,EVERY_MEM,MEM_MAP,PULL_EXISTS]>>
  rpt (pop_assum kall_tac)>>
  simp[SF DNF_ss]>>
  metis_tac[]
QED

Theorem satisfies_distinct_rows:
  ALL_DISTINCT us ⇒
  (EVERY (satisfies_pbc w) (node_rows i (Distinct us vs)) ⇔
   w (INR i) ⇒
   (∀u. MEM u us ⇒ ∃t. MEM t vs ∧ w (INL (Val u t))) ∧
   ∀u v t.
     MEM u us ∧ MEM v us ∧ MEM t vs ∧
     w (INL (Val u t)) ∧ w (INL (Val v t)) ⇒ u = v)
Proof
  strip_tac>>
  ‘EVERY (satisfies_pbc w)
     (if LENGTH us < 2 then []
      else
        MAP (λt. at_most_one (&LENGTH us − 1) [Pos (INR i)]
                   (MAP (λu. Pos (INL (Val u t))) us)) vs) ⇔
   ∀t. MEM t vs ∧ w (INR i) ⇒
     ∀u v.
       MEM u us ∧ MEM v us ∧ w (INL (Val u t)) ∧ w (INL (Val v t)) ⇒
       u = v’ by (
    IF_CASES_TAC
    >- metis_tac[LENGTH_lt_2_MEM,EVERY_DEF]>>
    ‘∀t. ALL_DISTINCT (MAP (λu. Pos (INL (Val u t)) : enc_var lit) us)’ by (
      gen_tac>>
      irule ALL_DISTINCT_MAP_INJ>>
      simp[])>>
    ‘(&LENGTH us : int) = &LENGTH us − 1 + 1 ∧ 0 ≤ (&LENGTH us : int) − 1’
      by intLib.ARITH_TAC>>
    simp[EVERY_MEM,MEM_MAP,PULL_EXISTS,satisfies_at_most_one]>>
    metis_tac[])>>
  simp[node_rows_def,distinct_rows_def]>>
  pop_assum kall_tac>>
  simp[EVERY_MEM,MEM_MAP,PULL_EXISTS,satisfies_clause,SF DNF_ss]>>
  metis_tac[]
QED

(* A node is active iff one of its selectors is *)
Theorem satisfies_activation_rows:
  EVERY (satisfies_pbc w) (activation_rows i ss) ⇔
  (w (INR i) ⇔ ∃l. MEM l ss ∧ lit w l)
Proof
  simp[activation_rows_def,satisfies_clause,EVERY_MEM,MEM_MAP,PULL_EXISTS,
    SF DNF_ss]>>
  metis_tac[]
QED

(* The literal l, of the node n, selects its child c *)
Definition selects_def:
  selects (n,nd) c l ⇔
    case nd of
      And cs => MEM c cs ∧ l = Pos (INR n)
    | Or cs => ∃j. j < LENGTH cs ∧ EL j cs = c ∧ l = Pos (INL (Tag n j))
    | _ => F
End

Theorem MEM_and_sels:
  ∀cs sel.
    MEM l (flookup_default [] (and_sels sel s cs) c) ⇔
    MEM c cs ∧ l = s ∨ MEM l (flookup_default [] sel c)
Proof
  Induct>>
  rw[and_sels_def,add_sel_def,flookup_default_FUPDATE]>>
  metis_tac[]
QED

Theorem MEM_or_sels:
  ∀cs j sel.
    MEM l (flookup_default [] (or_sels sel n j cs) c) ⇔
    (∃j'. j' < LENGTH cs ∧ EL j' cs = c ∧ l = Pos (INL (Tag n (j + j')))) ∨
    MEM l (flookup_default [] sel c)
Proof
  Induct
  >- simp[or_sels_def]>>
  rw[or_sels_def,add_sel_def,flookup_default_FUPDATE]>>
  simp[Once EXISTS_NUM,SimpRHS]>>
  simp[ADD1]>>
  metis_tac[ADD_COMM,ADD_ASSOC]
QED

Theorem MEM_child_sels:
  MEM l (flookup_default [] (child_sels sel n nd) c) ⇔
  selects (n,nd) c l ∨ MEM l (flookup_default [] sel c)
Proof
  Cases_on ‘nd’>>
  simp[child_sels_def,selects_def,MEM_and_sels,MEM_or_sels]
QED

(* The rows of the nodes, for selectors already collected in sel *)
Theorem satisfies_encode_nodes:
  ∀xs sel acc.
    EVERY (satisfies_pbc w) (FLAT (encode_nodes r sel acc xs)) ⇔
    EVERY (satisfies_pbc w) (FLAT acc) ∧
    ∀ys i nd zs.
      MAP SND xs = ys ++ (i,nd)::zs ⇒
      EVERY (satisfies_pbc w) (node_rows i nd) ∧
      (i ≠ r ⇒
       (w (INR i) ⇔
        ∃l. lit w l ∧
          (MEM l (flookup_default [] sel i) ∨
           ∃x. MEM x ys ∧ selects x i l)))
Proof
  Induct
  >- simp[encode_nodes_def]>>
  rpt gen_tac>>
  PairCases_on ‘h’>>
  rename1 ‘(c,n,nd)’>>
  pop_assum (fn th => simp[encode_nodes_def,th])>>
  simp[Once FORALL_LIST,SimpRHS]>>
  Cases_on ‘n = r’>>
  simp[MEM_child_sels,satisfies_activation_rows]>>
  metis_tac[]
QED

Theorem selects_takes:
  selects (n,nd) c l ⇒ ∃p. takes p (n,nd) c
Proof
  Cases_on ‘nd’>>
  rw[selects_def,takes_def]>>
  qexists_tac ‘FEMPTY |+ (n,j)’>>
  simp[FLOOKUP_UPDATE]
QED

(* Children come after their parents, so all selectors of a node are
  collected by the time its rows are written *)
Theorem satisfies_nodes:
  scope_fassgs (MAP SND xs) = SOME cs ∧
  ALL_DISTINCT (MAP FST (MAP SND xs)) ⇒
  (EVERY (satisfies_pbc w) (FLAT (encode_nodes r FEMPTY [] xs)) ⇔
   ∀i nd.
     MEM (i,nd) (MAP SND xs) ⇒
     EVERY (satisfies_pbc w) (node_rows i nd) ∧
     (i ≠ r ⇒
      (w (INR i) ⇔ ∃l x. lit w l ∧ MEM x (MAP SND xs) ∧ selects x i l)))
Proof
  strip_tac>>
  ‘∀ys i nd zs.
     MAP SND xs = ys ++ [(i,nd)] ++ zs ⇒
     ∀x l. MEM x (MAP SND xs) ∧ selects x i l ⇔ MEM x ys ∧ selects x i l’ by (
    rpt strip_tac>>
    ‘MAP SND xs = ys ++ (i,nd)::zs’ by simp[]>>
    PairCases_on ‘x’>>
    eq_tac
    >- metis_tac[selects_takes,takes_before]>>
    simp[])>>
  simp[satisfies_encode_nodes]>>
  eq_tac>>
  strip_tac>>
  rpt gen_tac>>
  strip_tac
  >- (
    qpat_x_assum ‘MEM _ _’ (strip_assume_tac o SRULE [MEM_SPLIT])>>
    rpt (first_x_assum drule>>strip_tac)>>
    simp[]>>
    metis_tac[])>>
  ‘MEM (i,nd) (MAP SND xs)’ by simp[]>>
  rpt (first_x_assum drule>>strip_tac)>>
  simp[]>>
  metis_tac[]
QED

(* The assignment w spells out the active nodes A, the assignment f and the
  positions p *)
Definition encodes_def:
  encodes k bnd ys (w:enc_var -> bool) A f p ⇔
    FDOM f = count k ∧
    (∀u t.
      FLOOKUP f u = SOME t ⇔
      u < k ∧ t < flookup_default 0 bnd u ∧ w (INL (Val u t))) ∧
    (∀i j.
      FLOOKUP p i = SOME j ⇔
      ∃cs. MEM (i,Or cs) ys ∧ j < LENGTH cs ∧ w (INL (Tag i j))) ∧
    A = {i | MEM i (MAP FST ys) ∧ w (INR i)}
End

Theorem wf_node_range:
  FDOM bnd = count k ⇒
  (u ∈ FDOM (count o_f bnd) ∧ t ∈ (count o_f bnd) ' u ⇔
   u < k ∧ t < flookup_default 0 bnd u)
Proof
  rw[EQ_IMP_THM]>>
  gvs[flookup_default_def,FLOOKUP_DEF]
QED

Theorem encodes_Or:
  encodes k bnd ys w A f p ∧ ALL_DISTINCT (MAP FST ys) ∧
  MEM (i,Or cs) ys ⇒
  (FLOOKUP p i = SOME j ⇔ j < LENGTH cs ∧ w (INL (Tag i j)))
Proof
  rw[encodes_def]>>
  metis_tac[ALOOKUP_ALL_DISTINCT_MEM,SOME_11,node_11]
QED

Theorem encodes_node_rows:
  encodes k bnd ys w A f p ∧ ALL_DISTINCT (MAP FST ys) ∧
  FDOM bnd = count k ∧
  MEM (i,nd) ys ∧ wf_node (count o_f bnd) nd ⇒
  (EVERY (satisfies_pbc w) (node_rows i nd) ⇔
   (i ∈ A ⇒ node_holds f p (i,nd)) ∧
   ((∃cs. nd = Or cs) ∧ i ∈ FDOM p ⇒ i ∈ A))
Proof
  strip_tac>>
  ‘i ∈ A ⇔ w (INR i)’ by (
    gvs[encodes_def,MEM_MAP]>>
    metis_tac[FST])>>
  ‘∀u t.
     u ∈ FDOM (count o_f bnd) ∧ t ∈ (count o_f bnd) ' u ⇒
     (w (INL (Val u t)) ⇔ FLOOKUP f u = SOME t)’ by
    metis_tac[encodes_def,wf_node_range]>>
  Cases_on ‘nd’
  >~[`Cube zs`]
  >- (
    gvs[wf_node_def,node_rows_def,cube_rows_def,node_holds_def]>>
    simp[EVERY_MAP]>>
    simp[EVERY_MEM,FORALL_PROD,satisfies_clause,SF DNF_ss,SUBMAP_FLOOKUP_EQN,
      GSYM MEM_ALOOKUP]>>
    metis_tac[])
  >~[`And cs`]
  >- simp[node_rows_def,node_holds_def]
  >~[`Or cs`]
  >- (
    drule_all encodes_Or>>
    strip_tac>>
    simp[satisfies_or_rows,node_holds_def,FDOM_FLOOKUP]>>
    metis_tac[SOME_11])
  >~[`Distinct us vs`]
  >- (
    gvs[wf_node_def]>>
    simp[satisfies_distinct_rows,node_holds_def]>>
    metis_tac[SOME_11])
QED

Theorem encodes_selects:
  encodes k bnd ys w A f p ∧ ALL_DISTINCT (MAP FST ys) ∧
  FDOM p ⊆ A ∧ MEM (n,nd) ys ⇒
  ((∃l. lit w l ∧ selects (n,nd) c l) ⇔ n ∈ A ∧ takes p (n,nd) c)
Proof
  strip_tac>>
  ‘n ∈ A ⇔ w (INR n)’ by (
    gvs[encodes_def,MEM_MAP]>>
    metis_tac[FST])>>
  Cases_on ‘nd’>>
  simp[selects_def,takes_def]>>
  drule_all encodes_Or>>
  strip_tac>>
  simp[PULL_EXISTS]>>
  eq_tac>>
  rw[]>>
  gvs[SUBSET_DEF,FDOM_FLOOKUP]>>
  metis_tac[]
QED

Theorem encodes_domain_rows:
  encodes k bnd ys w A f p ∧ u < k ⇒
  EVERY (satisfies_pbc w) (domain_rows bnd u)
Proof
  rw[encodes_def,satisfies_domain_rows]
  >- (
    ‘u ∈ FDOM f’ by simp[]>>
    metis_tac[FDOM_FLOOKUP])>>
  metis_tac[SOME_11]
QED

(* The formula holds exactly at the runs *)
Theorem encodes_satisfies:
  encodes k bnd (MAP SND xs) w A f p ∧
  wf_fassgs (count o_f bnd) (MAP SND xs) r ∧ FDOM bnd = count k ⇒
  (satisfies w (set (encode_cstmt k bnd xs r)) ⇔
   run (MAP SND xs) r A f p)
Proof
  strip_tac>>
  gvs[wf_fassgs_def]>>
  ‘EVERY (satisfies_pbc w) (FLAT (GENLIST (domain_rows bnd) k))’ by (
    simp[EVERY_FLAT,EVERY_GENLIST]>>
    metis_tac[encodes_domain_rows])>>
  simp[satisfies_set,encode_cstmt_def,satisfies_clause]>>
  drule_all satisfies_nodes>>
  strip_tac>>
  simp[]>>
  qabbrev_tac ‘ys = MAP SND xs’>>
  ‘MEM r (MAP FST ys)’ by metis_tac[scope_fassgs_FDOM]>>
  ‘∀i. i ∈ A ⇔ MEM i (MAP FST ys) ∧ w (INR i)’ by gvs[encodes_def]>>
  ‘∀i. i ∈ FDOM p ⇒ i ∈ or_nodes ys’ by (
    gvs[encodes_def,FDOM_FLOOKUP,or_nodes_def]>>
    metis_tac[])>>
  ‘∀i nd. MEM (i,nd) ys ⇒
     (EVERY (satisfies_pbc w) (node_rows i nd) ⇔
      (i ∈ A ⇒ node_holds f p (i,nd)) ∧
      ((∃cs. nd = Or cs) ∧ i ∈ FDOM p ⇒ i ∈ A))’ by (
    rpt strip_tac>>
    irule encodes_node_rows>>
    gvs[EVERY_MEM,FORALL_PROD]>>
    metis_tac[])>>
  ‘FDOM p ⊆ A ⇒
     ∀c. (∃l x. lit w l ∧ MEM x ys ∧ selects x c l) ⇔
         ∃n nd. MEM (n,nd) ys ∧ n ∈ A ∧ takes p (n,nd) c’ by (
    rpt strip_tac>>
    simp[EXISTS_PROD]>>
    metis_tac[encodes_selects])>>
  eq_tac
  >- (
    strip_tac>>
    ‘FDOM p ⊆ A’ by (
      simp[SUBSET_DEF]>>
      rpt strip_tac>>
      ‘∃cs. MEM (x,Or cs) ys’ by gvs[or_nodes_def]>>
      metis_tac[])>>
    ‘r ∈ A’ by metis_tac[]>>
    ‘∀i nd. MEM (i,nd) ys ∧ i ∈ A ⇒ node_holds f p (i,nd)’ by metis_tac[]>>
    gvs[]>>
    rewrite_tac[run_def]>>
    rpt conj_tac
    >- simp[SUBSET_DEF]
    >- (
      rw[EXTENSION,EQ_IMP_THM]
      >- metis_tac[SUBSET_DEF]>>
      gvs[or_nodes_def]>>
      first_x_assum drule_all>>
      rw[node_holds_def]>>
      simp[FDOM_FLOOKUP])
    >- metis_tac[]
    >- metis_tac[]>>
    ‘∀c. MEM c (MAP FST ys) ⇒ ∃nd. MEM (c,nd) ys’
      by simp[MEM_MAP,EXISTS_PROD]>>
    metis_tac[takes_MEM])>>
  rewrite_tac[run_def]>>
  strip_tac>>
  ‘FDOM p ⊆ A’ by simp[]>>
  gvs[]>>
  rpt strip_tac>>
  ‘MEM i (MAP FST ys)’ by (
    simp[MEM_MAP,EXISTS_PROD]>>
    metis_tac[])>>
  metis_tac[]
QED

(* A functional relation on a finite set is a finite map *)
Theorem functional_fmap[local]:
  ∀R s.
    FINITE s ∧ (∀x y. R x y ⇒ x ∈ s) ∧ (∀x y z. R x y ∧ R x z ⇒ y = z) ⇒
    ∃g. ∀x y. FLOOKUP g x = SOME y ⇔ R x y
Proof
  rpt strip_tac>>
  qexists_tac ‘FUN_FMAP (λx. @y. R x y) {x | ∃y. R x y}’>>
  ‘FINITE {x | ∃y. R x y}’ by (
    irule SUBSET_FINITE>>
    qexists_tac ‘s’>>
    simp[SUBSET_DEF]>>
    metis_tac[])>>
  simp[FLOOKUP_FUN_FMAP]>>
  metis_tac[]
QED

Theorem satisfies_encodes:
  satisfies w (set (encode_cstmt k bnd xs r)) ∧
  wf_fassgs (count o_f bnd) (MAP SND xs) r ⇒
  ∃A f p. encodes k bnd (MAP SND xs) w A f p
Proof
  rw[satisfies_set,encode_cstmt_def,wf_fassgs_def]>>
  drule_all satisfies_nodes>>
  disch_then (gvs o single)>>
  qabbrev_tac ‘ys = MAP SND xs’>>
  ‘∀u. u < k ⇒ EVERY (satisfies_pbc w) (domain_rows bnd u)’
    by gvs[EVERY_FLAT,EVERY_GENLIST]>>
  gvs[satisfies_domain_rows]>>
  ‘∃f. ∀u t. FLOOKUP f u = SOME t ⇔
     u < k ∧ t < flookup_default 0 bnd u ∧ w (INL (Val u t))’ by (
    qspecl_then [‘λu t. u < k ∧ t < flookup_default 0 bnd u ∧
      w (INL (Val u t))’,‘count k’] mp_tac functional_fmap>>
    simp[]>>
    disch_then irule>>
    metis_tac[])>>
  ‘∃p. ∀i j. FLOOKUP p i = SOME j ⇔
     ∃cs. MEM (i,Or cs) ys ∧ j < LENGTH cs ∧ w (INL (Tag i j))’ by (
    ‘∀i c1 c2. MEM (i,Or c1) ys ∧ MEM (i,Or c2) ys ⇒ c1 = c2’
      by metis_tac[ALOOKUP_ALL_DISTINCT_MEM,SOME_11,node_11]>>
    qspecl_then [‘λi j. ∃cs. MEM (i,Or cs) ys ∧ j < LENGTH cs ∧
      w (INL (Tag i j))’,‘set (MAP FST ys)’] mp_tac functional_fmap>>
    BETA_TAC>>
    disch_then irule>>
    rpt conj_tac
    >- metis_tac[satisfies_or_rows]
    >- (
      simp[MEM_MAP,EXISTS_PROD]>>
      metis_tac[])>>
    simp[])>>
  qexistsl_tac [‘{i | MEM i (MAP FST ys) ∧ w (INR i)}’,‘f’,‘p’]>>
  simp[encodes_def,EXTENSION,FDOM_FLOOKUP]>>
  metis_tac[]
QED

(* The preserved part of an assignment that spells out f and p *)
Definition sol_of_def:
  sol_of (f,p) : enc_var set =
    {INL (Val u t) | FLOOKUP f u = SOME t} ∪
    {INL (Tag i j) | FLOOKUP p i = SOME j}
End

Theorem sol_of_11:
  sol_of x = sol_of y ⇔ x = y
Proof
  PairCases_on ‘x’>>
  PairCases_on ‘y’>>
  reverse eq_tac
  >- simp[]>>
  rw[sol_of_def,EXTENSION,FORALL_AND_THM]>>
  simp[FLOOKUP_EXT,FUN_EQ_THM]>>
  gen_tac
  >- (
    first_x_assum (qspec_then ‘INL (Val x t)’ (mp_tac o Q.GEN ‘t’))>>
    simp[]>>
    metis_tac[option_CASES])>>
  first_x_assum (qspec_then ‘INL (Tag x t)’ (mp_tac o Q.GEN ‘t’))>>
  simp[]>>
  metis_tac[option_CASES]
QED

Theorem MEM_tvars:
  MEM v (tvars (c,i,nd)) ⇔
  ∃cs j. nd = Or cs ∧ j < LENGTH cs ∧ v = INL (Tag i j)
Proof
  Cases_on ‘nd’>>
  simp[tvars_def,or_tags_def,MEM_GENLIST]>>
  metis_tac[]
QED

Theorem encodes_pres:
  encodes k bnd (MAP SND xs) w A f p ⇒
  set (cstmt_pres k bnd xs) ∩ w = sol_of (f,p)
Proof
  rw[encodes_def,sol_of_def,EXTENSION]>>
  simp[cstmt_pres_def,MEM_FLAT,MEM_GENLIST,MEM_MAP,PULL_EXISTS,EXISTS_PROD,
    MEM_tvars,yvars_def]>>
  simp[IN_DEF]>>
  metis_tac[]
QED

Theorem run_encodes:
  run ys r A f p ∧ ALL_DISTINCT (MAP FST ys) ∧
  FDOM f = count k ∧
  (∀u. u < k ⇒ f ' u < flookup_default 0 bnd u) ⇒
  encodes k bnd ys (sol_of (f,p) ∪ IMAGE INR A) A f p
Proof
  strip_tac>>
  ‘∀v. (sol_of (f,p) ∪ IMAGE INR A) v ⇔ v ∈ sol_of (f,p) ∪ IMAGE INR A’
    by simp[IN_DEF]>>
  ‘A ⊆ set (MAP FST ys) ∧ FDOM p = or_nodes ys ∩ A ∧
   ∀n nd. MEM (n,nd) ys ∧ n ∈ A ⇒ node_holds f p (n,nd)’
    by metis_tac[run_def]>>
  simp[encodes_def,sol_of_def]>>
  rpt conj_tac
  >- (
    rw[EQ_IMP_THM]>>
    gvs[FLOOKUP_DEF])
  >- (
    rpt gen_tac>>
    eq_tac>>
    rw[]>>
    ‘i ∈ or_nodes ys ∩ A’ by metis_tac[FDOM_FLOOKUP]>>
    gvs[or_nodes_def]>>
    first_x_assum drule_all>>
    rw[node_holds_def]>>
    metis_tac[])>>
  gvs[EXTENSION,SUBSET_DEF]>>
  metis_tac[]
QED

(* The projected solutions of the formula are the objects of the root, each
  with its choices *)
Theorem proj_pres_encode_cstmt:
  wf_fassgs (count o_f bnd) (MAP SND xs) r ∧ FDOM bnd = count k ⇒
  proj_pres (set (cstmt_pres k bnd xs))
    {w | satisfies w (set (encode_cstmt k bnd xs r))} =
  IMAGE sol_of (path_fassgs (MAP SND xs) r)
Proof
  strip_tac>>
  ‘∃cs. scope_fassgs (MAP SND xs) = SOME cs ∧
     ALL_DISTINCT (MAP FST (MAP SND xs)) ∧ cs ' r = count k’
    by gvs[wf_fassgs_def]>>
  simp[proj_pres_def,Once EXTENSION,EXISTS_PROD]>>
  qx_gen_tac ‘v’>>
  eq_tac
  >- (
    rw[]>>
    drule_all satisfies_encodes>>
    strip_tac>>
    ‘run (MAP SND xs) r A f p’ by metis_tac[encodes_satisfies]>>
    qexistsl_tac [‘f’,‘p’]>>
    conj_tac
    >- metis_tac[encodes_pres]>>
    drule_all path_fassgs_iff_run>>
    metis_tac[encodes_def])>>
  strip_tac>>
  rename1 ‘(f,p) ∈ _’>>
  ‘FDOM f = count k ∧ ∃A. run (MAP SND xs) r A f p’
    by metis_tac[path_fassgs_iff_run]>>
  ‘BAG_IN f (fassgs (MAP SND xs) r)’ by (
    drule_all path_fassgs_fassgs>>
    disch_then (rewrite_tac o single o GSYM)>>
    simp[BAG_IN_FINITE_BAG_IMAGE,FINITE_path_fassgs]>>
    qexists_tac ‘(f,p)’>>
    simp[])>>
  ‘∀u. u < k ⇒ f ' u < flookup_default 0 bnd u’ by (
    rpt strip_tac>>
    ‘EVERY (wf_node (count o_f bnd) o SND) (MAP SND xs)’
      by gvs[wf_fassgs_def]>>
    ‘u ∈ FDOM f ∧ u ∈ FDOM (count o_f bnd)’ by simp[]>>
    metis_tac[fassgs_range,wf_node_range])>>
  drule_all run_encodes>>
  strip_tac>>
  qexists_tac ‘sol_of (f,p) ∪ IMAGE INR A’>>
  metis_tac[encodes_pres,encodes_satisfies]
QED

(* On a well-formed statement, the tagged formula has as many solutions,
  projected onto its preserved set, as the root has objects *)
Theorem encode_cstmt_sound:
  wf_fassgs (count o_f bnd) (MAP SND xs) r ∧ FDOM bnd = count k ⇒
  CARD (proj_pres (set (cstmt_pres k bnd xs))
          {w | satisfies w (set (encode_cstmt k bnd xs r))}) =
  BAG_CARD (cstmt_sem bnd xs r)
Proof
  strip_tac>>
  drule_all proj_pres_encode_cstmt>>
  disch_then SUBST1_TAC>>
  simp[cstmt_sem_def,wf_fassgs_stmt_sem]>>
  gvs[wf_fassgs_def]>>
  drule_all path_fassgs_fassgs>>
  disch_then (simp_tac bool_ss o single o GSYM)>>
  simp[BAG_CARD_BAG_IMAGE,BAG_CARD_BAG_OF_SET,FINITE_path_fassgs]>>
  irule CARD_INJ_IMAGE>>
  simp[FINITE_path_fassgs,sol_of_11]
QED

(* Going into strings for the final encoder *)
Definition format_var_def:
  format_var v =
  case v of
    INL (Val u t) => concat [«y»; toString u; «_»; toString t]
  | INL (Tag i j) => concat [«t»; toString i; «_»; toString j]
  | INR i => concat [«a»; toString i]
End

Theorem concat_toString_pair_11:
  concat [strlit [c]; toString a; «_»; toString b] =
  concat [strlit [c]; toString a'; «_»; toString b'] ⇔
  a = a' ∧ b = b'
Proof
  reverse eq_tac
  >- simp[]>>
  simp[mlstringTheory.concat_def]>>
  every_case_tac>>
  full_simp_tac std_ss [GSYM APPEND_ASSOC,APPEND]>>
  strip_tac>>
  drule mlintTheory.num_to_str_APPEND_11>>
  disch_then drule>>
  disch_then drule>>
  simp[]>>
  strip_tac>>
  gvs[]>>
  metis_tac[mlintTheory.num_to_str_11]
QED

Theorem format_var_INJ:
  INJ format_var UNIV UNIV
Proof
  rw[INJ_DEF]>>
  Cases_on ‘x’>>Cases_on ‘y’>>
  gvs[format_var_def]>>
  every_case_tac>>
  gvs[concat_toString_pair_11]>>
  gvs[mlstringTheory.concat_def]>>
  Cases_on ‘toString y'’>>Cases_on ‘toString y''’>>
  gvs[]>>
  metis_tac[mlintTheory.num_to_str_11]
QED

(* The preserved set and the tagged formula, as strings *)
Definition full_encode_cstmt_def:
  full_encode_cstmt k bnd xs r :
    mlstring list option #
    mlstring pbobj option #
    mlstring pbc list =
  (SOME (MAP format_var (cstmt_pres k bnd xs)),
    NONE,
    MAP (map_pbc format_var) (encode_cstmt k bnd xs r))
End

(* A formula pbf that is equisolvable with the printed tagged formula has
  as many solutions, projected onto pres, as the root has objects *)
Theorem full_encode_cstmt_sound:
  wf_fassgs (count o_f bnd) (MAP SND xs) r ∧ FDOM bnd = count k ∧
  full_encode_cstmt k bnd xs r = (pres',obj',pbf') ∧
  sem_output pbf NONE pres NONE (set pbf') obj' (pres_set_list pres')
    Equisolvable ⇒
  CARD (proj_pres pres {w | satisfies w pbf}) = BAG_CARD (cstmt_sem bnd xs r)
Proof
  strip_tac>>
  drule_all encode_cstmt_sound>>
  disch_then (SUBST1_TAC o SYM)>>
  gvs[full_encode_cstmt_def,pres_set_list_def,LIST_TO_SET_MAP]>>
  qmatch_asmsub_abbrev_tac ‘sem_output _ _ _ _ (IMAGE _ E) _ (IMAGE _ P) _’>>
  ‘sem_output pbf NONE pres NONE E NONE P Equisolvable’ by (
    ‘IMAGE (map_pbc I) pbf = pbf’ by simp[EXTENSION,map_pbc_I]>>
    ‘sem_output pbf NONE pres NONE E NONE P Equisolvable ⇔
     sem_output (IMAGE (map_pbc I) pbf) (map_obj I NONE) (IMAGE I pres) NONE
       (IMAGE (map_pbc format_var) E) (map_obj format_var NONE)
       (IMAGE format_var P) Equisolvable’
      by (
        irule output_INJ_iff>>
        assume_tac format_var_INJ>>
        gvs[INJ_DEF])>>
    gvs[map_obj_def,IMAGE_I])>>
  gvs[sem_output_def]>>
  first_x_assum (qspec_then ‘0’ mp_tac)>>
  simp[eval_obj_def,obj_cost_def]>>
  strip_tac>>
  ‘FINITE (proj_pres P {w | satisfies w E})’
    by simp[FINITE_proj_pres,Abbr‘P’]>>
  ‘∃g. BIJ g (proj_pres P {w | satisfies w E})
         (proj_pres pres {w | satisfies w pbf})’
    by metis_tac[BIJ_SYM]>>
  metis_tac[FINITE_BIJ_CARD]
QED
