(*
  Computes eval_scp and overlap_scp for a list of clauses, 30 clauses at a
  time, in one pass over the circuit for each batch. The state is a list with
  one number per node, whose bits belong to the clauses of the batch.
*)
Theory scpog_sweep
Ancestors
  misc cnf ccnf mlstring mlvector mlint bit integer int_bitwise scpog_cnf
  scpog_eval scpog
Libs
  preamble

(*** The bits of a number ***)

(* Facts about the bitwise operations of mlint: the integer operation they
   stand for, their bits and their bounds. Nothing here is about SCPOG. *)

Theorem int_bit_nonneg:
  (∀n. m ≤ n ⇒ ¬int_bit n i) ⇒ 0 ≤ i
Proof
  rw[]>>
  CCONTR_TAC>>
  `i < 0` by intLib.ARITH_TAC>>
  fs[int_bit_def]>>
  `¬BIT (m + Num (int_not i)) (Num (int_not i))` by (
    irule NOT_BIT_GT_TWOEXP>>
    irule LESS_EQ_LESS_TRANS>>
    irule_at Any X_LT_EXP_X>>
    simp[])>>
  metis_tac[LESS_EQ_ADD]
QED

Theorem not_BIT_ADD:
  x + y ≤ n ⇒ ¬BIT n x ∧ ¬BIT n y
Proof
  strip_tac>>
  `n < 2 ** n` by simp[X_LT_EXP_X]>>
  rw[]>>
  irule NOT_BIT_GT_TWOEXP>>
  simp[]
QED

Theorem int_or_smallnum_or:
  int_or (&x) (&y) = &(smallnum_or x y)
Proof
  `0 ≤ int_or (&x) (&y)` by (
    irule int_bit_nonneg>>
    qexists_tac`x + y`>>
    rw[int_bit_or,int_bit_def]>>
    metis_tac[not_BIT_ADD])>>
  simp[smallnum_or_def]
QED

Theorem int_and_smallnum_and:
  int_and (&x) (&y) = &(smallnum_and x y)
Proof
  `0 ≤ int_and (&x) (&y)` by (
    irule int_bit_nonneg>>
    qexists_tac`x + y`>>
    rw[int_bit_and,int_bit_def]>>
    metis_tac[not_BIT_ADD])>>
  simp[smallnum_and_def]
QED

Theorem int_xor_smallnum_xor:
  int_xor (&x) (&y) = &(smallnum_xor x y)
Proof
  `0 ≤ int_xor (&x) (&y)` by (
    irule int_bit_nonneg>>
    qexists_tac`x + y`>>
    rw[int_bit_xor,int_bit_def]>>
    metis_tac[not_BIT_ADD])>>
  simp[smallnum_xor_def]
QED

Theorem int_shift_smallnum_shift_left:
  int_shift (&x) (&k) = &(smallnum_shift_left x k)
Proof
  simp[int_shift_def,smallnum_shift_left_def,INT_EXP]
QED

Theorem int_shift_smallnum_shift_right:
  int_shift (&x) (-&k) = &(smallnum_shift_right x k)
Proof
  rw[int_shift_def,smallnum_shift_right_def,INT_DIV,INT_EXP]
QED

Theorem BIT_smallnum_or[simp]:
  BIT n (smallnum_or x y) ⇔ BIT n x ∨ BIT n y
Proof
  `int_bit n (&(smallnum_or x y)) ⇔ int_bit n (&x) ∨ int_bit n (&y)` by
    simp[GSYM int_or_smallnum_or,int_bit_or]>>
  fs[int_bit_def]
QED

Theorem BIT_smallnum_and[simp]:
  BIT n (smallnum_and x y) ⇔ BIT n x ∧ BIT n y
Proof
  `int_bit n (&(smallnum_and x y)) ⇔ int_bit n (&x) ∧ int_bit n (&y)` by
    simp[GSYM int_and_smallnum_and,int_bit_and]>>
  fs[int_bit_def]
QED

Theorem BIT_smallnum_xor[simp]:
  BIT n (smallnum_xor x y) ⇔ (BIT n x ⇎ BIT n y)
Proof
  `int_bit n (&(smallnum_xor x y)) ⇔ (int_bit n (&x) ⇎ int_bit n (&y))` by
    simp[GSYM int_xor_smallnum_xor,int_bit_xor]>>
  fs[int_bit_def]
QED

Theorem BIT_smallnum_shift_left[simp]:
  BIT n (smallnum_shift_left x k) ⇔ k ≤ n ∧ BIT (n - k) x
Proof
  Cases_on`k ≤ n`>>
  simp[smallnum_shift_left_def,BIT_SHIFT_THM2,BIT_SHIFT_THM3]
QED

Theorem BIT_smallnum_shift_right[simp]:
  BIT n (smallnum_shift_right x k) ⇔ BIT (n + k) x
Proof
  simp[smallnum_shift_right_def,BIT_SHIFT_THM4]
QED

Theorem lt_exp_BIT:
  x < 2 ** k ⇔ ∀n. k ≤ n ⇒ ¬BIT n x
Proof
  eq_tac>>rw[]
  >- (
    irule NOT_BIT_GT_TWOEXP>>
    irule LESS_LESS_EQ_TRANS>>
    first_x_assum (irule_at Any)>>
    simp[])>>
  CCONTR_TAC>>
  `x ≠ 0 ∧ x < 2 ** x` by (
    gvs[NOT_LESS,X_LT_EXP_X]>>
    strip_tac>>
    gvs[])>>
  metis_tac[EXISTS_BIT_IN_RANGE,NOT_LESS]
QED

Theorem smallnum_or_lt:
  x < 2 ** k ∧ y < 2 ** k ⇒ smallnum_or x y < 2 ** k
Proof
  rw[lt_exp_BIT]
QED

Theorem smallnum_and_lt:
  x < 2 ** k ⇒ smallnum_and x y < 2 ** k
Proof
  rw[lt_exp_BIT]
QED

Theorem smallnum_xor_lt:
  x < 2 ** k ∧ y < 2 ** k ⇒ smallnum_xor x y < 2 ** k
Proof
  rw[lt_exp_BIT]
QED

Theorem smallnum_shift_left_lt:
  x < 2 ** j ⇒ smallnum_shift_left x k < 2 ** (j + k)
Proof
  rw[lt_exp_BIT]
QED

Theorem smallnum_shift_right_lt:
  x < 2 ** (j + k) ⇒ smallnum_shift_right x k < 2 ** j
Proof
  rw[lt_exp_BIT]
QED

Theorem eq_BIT:
  x = y ⇔ ∀n. BIT n x ⇔ BIT n y
Proof
  metis_tac[C_BIT_11]
QED

Theorem eq_0_BIT:
  x = 0 ⇔ ∀n. ¬BIT n x
Proof
  metis_tac[BIT_ZERO,BIT_LOG2]
QED

(*** The state ***)

(* A node with only the arguments that are nodes *)
Datatype:
  scpnv =
  | Andv (num list)
  | Orv (num list)
End

(* The arguments that are nodes, from position i on *)
(* TMC *)
Definition child_nodes_def:
  child_nodes nv ls i =
  if i < length ls then
    let x = var_ilit (sub ls i) in
    if nv < x then x::child_nodes nv ls (i+1)
    else child_nodes nv ls (i+1)
  else []
Termination
  WF_REL_TAC`measure (λ(nv,ls,i). length ls - i)`
End

Definition to_scpnv_def:
  to_scpnv nv n =
  case n of
    Pro ls => Andv (child_nodes nv ls 0)
  | Sum ls => Orv (child_nodes nv ls 0)
  | Sko ls => Andv (child_nodes nv ls 0)
End

(* The circuit has the newest node first, the result has it last *)
Definition to_nodes_def:
  (to_nodes nv [] acc = acc) ∧
  (to_nodes nv ((v,n)::ns) acc =
    to_nodes nv ns ((v,to_scpnv nv n)::acc))
End

Definition scpnv_args_def:
  (scpnv_args (Andv ls) = ls) ∧
  (scpnv_args (Orv ls) = ls)
End

Definition max_num_def:
  (max_num [] m = m:num) ∧
  (max_num (x::xs) m = max_num xs (if m < x then x else m))
End

(* The largest number of a node or an argument, at least m *)
Definition max_node_def:
  (max_node [] m = m) ∧
  (max_node ((v,n)::ns) m =
    max_node ns (max_num (v::scpnv_args n) m))
End

Definition scpn_vec_def:
  scpn_vec n =
  case n of
    Pro ls => ls
  | Sum ls => ls
  | Sko ls => ls
End

Definition scpn_args_def:
  scpn_args n = toList (scpn_vec n)
End

(* pos and neg list, for every input variable, the nodes that have it as a
  positive or negative argument, once for each occurrence *)
Definition index_lits_def:
  (index_lits nv v [] pos neg = (pos,neg)) ∧
  (index_lits nv v (l::ls) pos neg =
    let x = var_ilit l in
    if nv < x then index_lits nv v ls pos neg
    else if l > 0 then
      index_lits nv v ls (LUPDATE (v::EL x pos) x pos) neg
    else
      index_lits nv v ls pos (LUPDATE (v::EL x neg) x neg))
End

Definition index_scp_def:
  (index_scp nv [] pos neg = (pos,neg)) ∧
  (index_scp nv ((v,n)::ns) pos neg =
    let (pos,neg) = index_lits nv v (scpn_args n) pos neg in
      index_scp nv ns pos neg)
End

(*** One batch ***)

(* 2 ** 30 - 1 *)
Definition all_ones_def:
  all_ones = 1073741823n
End

(* A sum whose arguments are all nodes *)
Definition no_input_def:
  no_input nv n =
  case n of
    Sum ls => all (λl. nv < var_ilit l) ls
  | _ => F
End

(* The values before a batch if a sum is the conjunction of its arguments:
  everything is false, except a sum that has only nodes as arguments *)
Definition blank_sums_def:
  (blank_sums nv [] vals = vals) ∧
  (blank_sums nv ((v,n)::ns) vals =
    blank_sums nv ns
      (if no_input nv n then LUPDATE all_ones v vals else vals))
End

(* Set a bit in the values of some nodes. clash collects the bits that were
  already set. *)
Definition set_nodes_def:
  (set_nodes b [] vals clash = (vals,clash)) ∧
  (set_nodes b (v::vs) vals clash =
    let x = EL v vals in
      set_nodes b vs (LUPDATE (smallnum_or x b) v vals)
        (smallnum_or clash (smallnum_and x b)))
End

Definition set_lits_def:
  (set_lits nv pos neg b [] vals clash = (vals,clash)) ∧
  (set_lits nv pos neg b (l::ls) vals clash =
    let x = var_ilit l in
    if nv < x then set_lits nv pos neg b ls vals clash
    else
      let (vals,clash) =
        set_nodes b (if l > 0 then EL x pos else EL x neg) vals clash in
      set_lits nv pos neg b ls vals clash)
End

(* The first clause has the bit b, the next one the bit after it *)
Definition fill_def:
  (fill nv pos neg b [] vals clash = (vals,clash)) ∧
  (fill nv pos neg b (C::Cs) vals clash =
    let (vals,clash) = set_lits nv pos neg b (toList C) vals clash in
      fill nv pos neg (2 * b) Cs vals clash)
End

Definition sweep_and_def:
  (sweep_and v [] vals clash = (vals,clash)) ∧
  (sweep_and v (n::ns) vals clash =
    let x = EL v vals in
    let y = EL n vals in
      sweep_and v ns (LUPDATE (smallnum_or x y) v vals)
        (smallnum_or clash (smallnum_and x y)))
End

Definition sweep_or_def:
  (sweep_or conj v [] vals = vals) ∧
  (sweep_or conj v (n::ns) vals =
    let x = EL v vals in
    let y = EL n vals in
      sweep_or conj v ns
        (LUPDATE (if conj then smallnum_and x y else smallnum_or x y) v vals))
End

Definition sweep_def:
  (sweep conj [] vals clash = (vals,clash)) ∧
  (sweep conj ((v,n)::ns) vals clash =
    case n of
      Andv ls =>
        let (vals,clash) = sweep_and v ls vals clash in
          sweep conj ns vals clash
    | Orv ls =>
        sweep conj ns (sweep_or conj v ls vals) clash)
End

(*** All batches ***)

(* One bit for each clause of the batch *)
Definition batch_mask_def:
  batch_mask batch = 2n ** LENGTH batch - 1
End

(* NONE if all clauses pass, otherwise a batch and the bits that fail in it.
  conj: the root has to be true for every clause, where a sum is the
    conjunction of its arguments.
  Otherwise: no clause gives an overlap, where a sum is the disjunction. *)
Definition run_def:
  run conj root nodes nv pos neg blank Cs =
  if Cs = [] then NONE
  else
    let batch = TAKE 30 Cs in
    let (vals,clash) = fill nv pos neg 1 batch blank 0 in
    let (vals,clash) = sweep conj nodes vals clash in
    let bad =
      if conj then
        batch_mask batch - smallnum_and (batch_mask batch) (EL root vals)
      else clash in
    if bad = 0 then
      run conj root nodes nv pos neg blank (DROP 30 Cs)
    else SOME (bad,batch)
Termination
  WF_REL_TAC`measure (λ(conj,root,nodes,nv,pos,neg,blank,Cs). LENGTH Cs)`>>
  Cases_on`Cs`>>simp[]
End

(* The clauses [x;-x] for the variables from x to n: every literal of x *)
(* TMC *)
Definition var_clauses_def:
  var_clauses x n =
  if n < x then []
  else Vector [&x;-&x]::var_clauses (x+1) n
Termination
  WF_REL_TAC`measure (λ(x,n). n + 1 - x)`
End

(*** Both checks ***)

Definition all_contain_def:
  (all_contain r [] = T) ∧
  (all_contain r (C::Cs) = (MEM r (toList C) ∧ all_contain r Cs))
End

(* The variable of the clause of the lowest bit set in bad *)
Definition bad_var_def:
  (bad_var bad [] = 0) ∧
  (bad_var bad (C::Cs) =
    if bad MOD 2 = 1 then
      (case toList C of
        [] => 0
      | (l::ls) => var_ilit l)
    else bad_var (bad DIV 2) Cs)
End

Definition overlap_str_def:
  overlap_str (bad,batch) =
  «final condition check failed: input is not decomposable, variable » ^
  toString (bad_var bad batch) ^ «\n»
End

(* The variable check, then the clause check for the clauses Cs. A root that is
  an input literal has no value; it has to be in every clause. *)
Definition check_circuit_def:
  check_circuit r nv scp Cs =
  let nodes = to_nodes nv scp [] in
  let root = var_ilit r in
  let size = max_node nodes root + 1 in
  let (pos,neg) =
    index_scp nv scp (REPLICATE (nv+1) []) (REPLICATE (nv+1) []) in
  let zeros = REPLICATE size 0 in
    run F root nodes nv pos neg zeros (var_clauses 1 nv) = NONE ∧
    if root ≤ nv
    then all_contain r Cs
    else run T root nodes nv pos neg (blank_sums nv scp zeros) Cs = NONE
End

(*** Filling a batch ***)

Theorem mask_sub_eq_0:
  2 ** k - 1 - smallnum_and (2 ** k - 1) x = 0 ⇔
  ∀n. n < k ⇒ BIT n x
Proof
  `smallnum_and (2 ** k - 1) x < 2 ** k` by (
    irule smallnum_and_lt>>
    simp[])>>
  `2 ** k - 1 - smallnum_and (2 ** k - 1) x = 0 ⇔
    smallnum_and (2 ** k - 1) x = 2 ** k - 1` by simp[]>>
  simp[eq_BIT,BIT_EXP_SUB1]>>
  metis_tac[]
QED

Theorem set_nodes_APPEND:
  ∀xs vals clash.
  set_nodes b (xs ++ ys) vals clash =
    let (vals,clash) = set_nodes b xs vals clash in
      set_nodes b ys vals clash
Proof
  Induct>>rw[set_nodes_def]
QED

Theorem set_nodes_thm:
  ∀vs vals clash vals' clash'.
  set_nodes b vs vals clash = (vals',clash') ∧
  EVERY (λv. v < LENGTH vals) vs ⇒
  LENGTH vals' = LENGTH vals ∧
  (∀i v. v < LENGTH vals ⇒
    (BIT i (EL v vals') ⇔ BIT i (EL v vals) ∨ BIT i b ∧ MEM v vs)) ∧
  (∀i.
    BIT i clash' ⇔
    BIT i clash ∨
    BIT i b ∧ ∃v. v < LENGTH vals ∧
      1 < (if BIT i (EL v vals) then 1 else 0) +
        LENGTH (FILTER ($= v) vs))
Proof
  Induct
  >- (
    rw[set_nodes_def]>>
    rw[COND_RAND])>>
  qx_gen_tac`u`>>
  rpt gen_tac>>
  strip_tac>>
  gvs[set_nodes_def]>>
  first_x_assum drule>>
  simp[EL_LUPDATE]>>
  strip_tac>>
  CONJ_TAC >- (
    rw[]>>
    metis_tac[])>>
  rw[]>>
  Cases_on`BIT i b`>>
  simp[]>>
  Cases_on`BIT i clash`>>
  simp[]>>
  eq_tac>>
  rw[]
  >- (
    qexists_tac`u`>>
    simp[])
  >- (
    qexists_tac`v`>>
    Cases_on`v = u`>>
    gvs[]>>
    rw[])>>
  Cases_on`v = u`>>
  gvs[]
  >- (
    Cases_on`BIT i (EL u vals)`>>
    gvs[]>>
    qexists_tac`u`>>
    simp[])>>
  DISJ2_TAC>>
  qexists_tac`v`>>
  simp[]
QED

(* The nodes that have l as an argument, once for each occurrence *)
Definition lit_nodes_def:
  lit_nodes nv pos neg l =
  let x = var_ilit l in
  if nv < x then []
  else if l > 0 then EL x pos else EL x neg
End

Theorem set_lits_set_nodes:
  ∀ls vals clash.
  set_lits nv pos neg b ls vals clash =
  set_nodes b (FLAT (MAP (lit_nodes nv pos neg) ls)) vals clash
Proof
  Induct>>
  rw[set_lits_def,set_nodes_def,set_nodes_APPEND,lit_nodes_def]
QED

(* The nodes that have a literal of clause i as an argument *)
Definition clause_nodes_def:
  clause_nodes nv pos neg Cs i =
  if i < LENGTH Cs
  then FLAT (MAP (lit_nodes nv pos neg) (toList (EL i Cs)))
  else []
End

Theorem fill_thm:
  ∀Cs k vals clash vals' clash'.
  fill nv pos neg (2 ** k) Cs vals clash = (vals',clash') ∧
  (∀l. EVERY (λv. v < LENGTH vals) (lit_nodes nv pos neg l)) ⇒
  LENGTH vals' = LENGTH vals ∧
  (∀i v. v < LENGTH vals ⇒
    (BIT i (EL v vals') ⇔
      BIT i (EL v vals) ∨
      k ≤ i ∧ MEM v (clause_nodes nv pos neg Cs (i - k)))) ∧
  (∀i.
    BIT i clash' ⇔
    BIT i clash ∨
    k ≤ i ∧ ∃v. v < LENGTH vals ∧
      1 < (if BIT i (EL v vals) then 1 else 0) +
        LENGTH (FILTER ($= v) (clause_nodes nv pos neg Cs (i - k))))
Proof
  Induct
  >- (
    rw[fill_def,clause_nodes_def]>>
    rw[COND_RAND])>>
  qx_gen_tac`C`>>
  rpt gen_tac>>
  strip_tac>>
  gvs[fill_def,set_lits_set_nodes]>>
  pairarg_tac>>
  gvs[GSYM EXP]>>
  drule set_nodes_thm>>
  impl_tac >- (
    gvs[EVERY_MEM,MEM_FLAT,MEM_MAP,PULL_EXISTS]>>
    metis_tac[])>>
  strip_tac>>
  first_x_assum drule>>
  simp[]>>
  strip_tac>>
  `∀i. SUC k ≤ i ⇒
    clause_nodes nv pos neg (C::Cs) (i - k) =
    clause_nodes nv pos neg Cs (i - SUC k)` by (
    rpt strip_tac>>
    `i - k = SUC (i - SUC k)` by simp[]>>
    pop_assum SUBST1_TAC>>
    simp[clause_nodes_def])>>
  `clause_nodes nv pos neg (C::Cs) 0 =
    FLAT (MAP (lit_nodes nv pos neg) (toList C))` by
    simp[clause_nodes_def]>>
  CONJ_TAC>>
  rpt gen_tac>>
  Cases_on`i = k`>>
  gvs[]>>
  Cases_on`SUC k ≤ i`>>
  gvs[]>>
  `k ≠ i` by simp[]>>
  simp[Cong AND_CONG]
QED

(*** The index ***)

Theorem MEM_LENGTH_FILTER:
  MEM x ls ⇔ 0 < LENGTH (FILTER ($= x) ls)
Proof
  Induct_on`ls`>>rw[]
QED

Theorem EXISTS_LENGTH_FILTER:
  EXISTS P ls ⇔ 0 < LENGTH (FILTER P ls)
Proof
  Induct_on`ls`>>rw[]
QED

Theorem var_ilit_eq_imp:
  var_ilit l = var_ilit k ∧ (l > 0 ⇔ k > 0) ⇒
  l = k
Proof
  rw[var_ilit_def]>>
  intLib.ARITH_TAC
QED

Theorem index_lits_thm:
  ∀ls pos neg pos' neg'.
  index_lits nv v ls pos neg = (pos',neg') ∧
  LENGTH pos = nv + 1 ∧ LENGTH neg = nv + 1 ⇒
  LENGTH pos' = nv + 1 ∧ LENGTH neg' = nv + 1 ∧
  ∀l u.
    LENGTH (FILTER ($= u) (lit_nodes nv pos' neg' l)) =
    LENGTH (FILTER ($= u) (lit_nodes nv pos neg l)) +
    if u = v ∧ var_ilit l ≤ nv then LENGTH (FILTER ($= l) ls) else 0
Proof
  Induct
  >- (
    rpt gen_tac>>
    simp[index_lits_def]>>
    strip_tac>>
    gvs[])>>
  qx_gen_tac`k`>>
  rpt gen_tac>>
  strip_tac>>
  gvs[index_lits_def,AllCaseEqs()]>>
  first_x_assum drule>>
  simp[]>>
  rw[]>>
  Cases_on`l = k`>>
  gvs[lit_nodes_def,EL_LUPDATE]>>
  rw[]>>
  gvs[]>>
  metis_tac[var_ilit_eq_imp]
QED

Definition node_args_def:
  node_args ns u =
  case ALOOKUP ns u of
    NONE => []
  | SOME n => scpn_args n
End

Theorem index_scp_thm:
  ∀ns pos neg pos' neg'.
  index_scp nv ns pos neg = (pos',neg') ∧
  ALL_DISTINCT (MAP FST ns) ∧
  LENGTH pos = nv + 1 ∧ LENGTH neg = nv + 1 ⇒
  LENGTH pos' = nv + 1 ∧ LENGTH neg' = nv + 1 ∧
  ∀l u.
    LENGTH (FILTER ($= u) (lit_nodes nv pos' neg' l)) =
    LENGTH (FILTER ($= u) (lit_nodes nv pos neg l)) +
    if var_ilit l ≤ nv then LENGTH (FILTER ($= l) (node_args ns u)) else 0
Proof
  Induct
  >- (
    rpt gen_tac>>
    simp[index_scp_def,node_args_def]>>
    strip_tac>>
    gvs[])>>
  Cases>>
  rename1`(v,n)::ns`>>
  rpt gen_tac>>
  strip_tac>>
  gvs[index_scp_def]>>
  pairarg_tac>>
  gvs[]>>
  drule index_lits_thm>>
  simp[]>>
  strip_tac>>
  first_x_assum drule>>
  strip_tac>>
  simp[]>>
  rpt gen_tac>>
  Cases_on`u = v`>>
  gvs[node_args_def,GSYM ALOOKUP_NONE]>>
  rw[]
QED

(* What the index has to satisfy: each node is listed as often as it has the
  literal as an argument *)
Definition index_ok_def:
  index_ok nv ns pos neg ⇔
  ∀l u.
    LENGTH (FILTER ($= u) (lit_nodes nv pos neg l)) =
    if var_ilit l ≤ nv then LENGTH (FILTER ($= l) (node_args ns u)) else 0
End

Theorem index_ok_MEM:
  index_ok nv ns pos neg ⇒
  (MEM u (FLAT (MAP (lit_nodes nv pos neg) C)) ⇔
  EXISTS (λl. MEM l C ∧ var_ilit l ≤ nv) (node_args ns u))
Proof
  strip_tac>>
  `∀l. MEM u (lit_nodes nv pos neg l) ⇔
    var_ilit l ≤ nv ∧ MEM l (node_args ns u)` by (
    simp[MEM_LENGTH_FILTER]>>
    fs[index_ok_def]>>
    rw[])>>
  simp[MEM_FLAT,MEM_MAP,PULL_EXISTS,EXISTS_MEM]>>
  metis_tac[]
QED

Theorem LENGTH_FILTER_MEM_CONS:
  ¬MEM c C ⇒
  LENGTH (FILTER (λl. (l = c ∨ MEM l C) ∧ P l) ls) =
  (if P c then LENGTH (FILTER ($= c) ls) else 0) +
  LENGTH (FILTER (λl. MEM l C ∧ P l) ls)
Proof
  strip_tac>>
  Induct_on`ls`>>
  rw[]>>
  gvs[]
QED

Theorem index_ok_LENGTH:
  index_ok nv ns pos neg ⇒
  ∀C.
  ALL_DISTINCT C ⇒
  LENGTH (FILTER ($= u) (FLAT (MAP (lit_nodes nv pos neg) C))) =
  LENGTH (FILTER (λl. MEM l C ∧ var_ilit l ≤ nv) (node_args ns u))
Proof
  strip_tac>>
  Induct>>
  rw[FILTER_APPEND]>>
  fs[index_ok_def,LENGTH_FILTER_MEM_CONS]
QED

(*** The sweep ***)

Theorem sweep_APPEND:
  ∀xs vals clash.
  sweep conj (xs ++ ys) vals clash =
    let (vals,clash) = sweep conj xs vals clash in
      sweep conj ys vals clash
Proof
  Induct>>
  rw[sweep_def]>>
  PairCases_on`h`>>
  rw[sweep_def]>>
  TOP_CASE_TAC>>
  rw[]>>
  rpt (pairarg_tac>>gvs[])
QED

Theorem to_nodes_APPEND:
  ∀ns acc.
  to_nodes nv ns acc = to_nodes nv ns [] ++ acc
Proof
  Induct>>
  rw[to_nodes_def]>>
  PairCases_on`h`>>
  simp_tac std_ss [to_nodes_def]>>
  pop_assum (fn th => once_rewrite_tac[th])>>
  simp[]
QED

Theorem sweep_and_thm:
  ∀ns vals clash vals' clash'.
  sweep_and v ns vals clash = (vals',clash') ∧
  v < LENGTH vals ∧ ¬MEM v ns ⇒
  LENGTH vals' = LENGTH vals ∧
  (∀u. u ≠ v ⇒ EL u vals' = EL u vals) ∧
  (∀i.
    BIT i (EL v vals') ⇔
    BIT i (EL v vals) ∨ EXISTS (λn. BIT i (EL n vals)) ns) ∧
  (∀i.
    BIT i clash' ⇔
    BIT i clash ∨
    1 < (if BIT i (EL v vals) then 1 else 0) +
      LENGTH (FILTER (λn. BIT i (EL n vals)) ns))
Proof
  Induct
  >- (
    rpt gen_tac>>
    simp[sweep_and_def]>>
    strip_tac>>
    gvs[]>>
    rw[COND_RAND])>>
  qx_gen_tac`n`>>
  rpt gen_tac>>
  strip_tac>>
  gvs[sweep_and_def]>>
  first_x_assum drule>>
  `∀i z.
    FILTER (λm. BIT i (if m = v then z else EL m vals)) ns =
    FILTER (λm. BIT i (EL m vals)) ns` by (
    rw[FILTER_EQ]>>
    rw[]>>
    gvs[])>>
  simp[EL_LUPDATE,EXISTS_LENGTH_FILTER]>>
  strip_tac>>
  rw[]>>
  gvs[ADD1,DISJ_ASSOC]
QED

Theorem sweep_or_thm:
  ∀ns vals.
  v < LENGTH vals ∧ ¬MEM v ns ⇒
  LENGTH (sweep_or conj v ns vals) = LENGTH vals ∧
  (∀u. u ≠ v ⇒ EL u (sweep_or conj v ns vals) = EL u vals) ∧
  (∀i.
    BIT i (EL v (sweep_or conj v ns vals)) ⇔
    if conj then BIT i (EL v vals) ∧ EVERY (λn. BIT i (EL n vals)) ns
    else BIT i (EL v vals) ∨ EXISTS (λn. BIT i (EL n vals)) ns)
Proof
  Induct
  >- rw[sweep_or_def]>>
  qx_gen_tac`n`>>
  rpt gen_tac>>
  strip_tac>>
  gvs[sweep_or_def]>>
  simp[EL_LUPDATE]>>
  `∀i z.
    (EVERY (λm. BIT i (if m = v then z else EL m vals)) ns ⇔
      EVERY (λm. BIT i (EL m vals)) ns) ∧
    (EXISTS (λm. BIT i (if m = v then z else EL m vals)) ns ⇔
      EXISTS (λm. BIT i (EL m vals)) ns)` by (
    rw[EVERY_MEM,EXISTS_MEM]>>
    metis_tac[])>>
  rw[]>>
  metis_tac[]
QED

Theorem child_nodes_thm:
  ∀nv ls i.
  child_nodes nv ls i = FILTER ($< nv) (MAP var_ilit (DROP i (toList ls)))
Proof
  ho_match_mp_tac child_nodes_ind>>
  rpt gen_tac>>
  strip_tac>>
  once_rewrite_tac[child_nodes_def]>>
  reverse IF_CASES_TAC
  >- (
    `DROP i (toList ls) = []` by simp[DROP_EQ_NIL,length_toList]>>
    simp[])>>
  `DROP i (toList ls) = sub ls i::DROP (i+1) (toList ls)` by
    simp[DROP_EL_CONS,length_toList,EL_toList]>>
  gvs[]>>
  rw[]
QED

Theorem LENGTH_FILTER_nodes:
  (∀l. f l ⇒ var_ilit l ≤ nv) ⇒
  ∀ls.
  (∀l. MEM l ls ⇒ (g l ⇔ if nv < var_ilit l then h (var_ilit l) else f l)) ⇒
  LENGTH (FILTER g ls) =
  LENGTH (FILTER f ls) +
  LENGTH (FILTER h (FILTER ($< nv) (MAP var_ilit ls)))
Proof
  strip_tac>>
  Induct>>
  rw[]>>
  gvs[SF DNF_ss]>>
  metis_tac[NOT_LESS]
QED

(* This needs the restriction to one input literal *)
Theorem EVERY_nodes:
  (∀l. f l ⇒ var_ilit l ≤ nv) ⇒
  ∀ls.
  (∀l. MEM l ls ⇒ (g l ⇔ if nv < var_ilit l then h (var_ilit l) else f l)) ∧
  one_input nv ls ⇒
  (EVERY g ls ⇔
    (EXISTS f ls ∨ EVERY (λl. nv < var_ilit l) ls) ∧
    EVERY h (FILTER ($< nv) (MAP var_ilit ls)))
Proof
  strip_tac>>
  Induct>>
  rw[]>>
  gvs[SF DNF_ss,one_input_def]
  >- metis_tac[NOT_LESS]>>
  `LENGTH (FILTER (λl. var_ilit l ≤ nv) ls) = 0` by decide_tac>>
  `EVERY (λl. nv < var_ilit l) ls ∧ ∀l. MEM l ls ⇒ ¬f l` by (
    fs[FILTER_EQ_NIL,EVERY_MEM,NOT_LESS_EQUAL]>>
    metis_tac[NOT_LESS])>>
  metis_tac[EXISTS_MEM]
QED

(* The nodes are numbered above the variables, each node comes after its
  arguments, and a sum has at most one input literal *)
Definition scp_ok_def:
  (scp_ok nv [] ⇔ T) ∧
  (scp_ok nv ((v,n)::ns) ⇔
    nv < v ∧ ¬MEM v (MAP FST ns) ∧
    one_input_sum nv (v,n) ∧
    EVERY (λl. var_ilit l ≤ nv ∨ MEM (var_ilit l) (MAP FST ns)) (scpn_args n) ∧
    scp_ok nv ns)
End

Theorem scp_ok_lt:
  ∀ns.
  scp_ok nv ns ∧ MEM v (MAP FST ns) ⇒
  nv < v
Proof
  Induct>>
  rw[]>>
  PairCases_on`h`>>
  gvs[scp_ok_def]
QED

Theorem eval_scp_input:
  scp_ok nv ns ∧ var_ilit l ≤ nv ⇒
  (eval_scp Q f l ns ⇔ f l)
Proof
  rw[]>>
  irule eval_scp_ALOOKUP_NONE>>
  rw[ALOOKUP_NONE]>>
  metis_tac[scp_ok_lt,NOT_LESS]
QED

(* The step for one node, if the bits of its arguments are right *)
Theorem sweep_node_thm:
  (∀l. f l ⇒ var_ilit l ≤ nv) ∧
  Q = (if conj then EVERY else EXISTS) ∧
  (∀l. MEM l (scpn_args n) ⇒
    (eval_scp Q f l ns ⇔
      if nv < var_ilit l then BIT i (EL (var_ilit l) vals) else f l)) ∧
  one_input_sum nv (v,n) ∧
  v < LENGTH vals ∧ ¬MEM v (child_nodes nv (scpn_vec n) 0) ∧
  (BIT i (EL v vals) ⇔ EXISTS f (scpn_args n) ∨ conj ∧ no_input nv n) ∧
  (¬conj ∧ 1 < LENGTH (FILTER f (scpn_args n)) ⇒ BIT i clash) ∧
  (¬conj ∧ overlap_scp EXISTS f ns ⇒ BIT i clash) ∧
  sweep conj [(v,to_scpnv nv n)] vals clash = (vals',clash') ⇒
  LENGTH vals' = LENGTH vals ∧
  (∀u. u ≠ v ⇒ EL u vals' = EL u vals) ∧
  (BIT i (EL v vals') ⇔ eval_scp Q f (&v) ((v,n)::ns)) ∧
  (¬conj ⇒
    (BIT i clash' ⇔ BIT i clash ∨ overlap_scp EXISTS f ((v,n)::ns)))
Proof
  strip_tac>>
  `LENGTH (FILTER (λl. eval_scp Q f l ns) (scpn_args n)) =
    LENGTH (FILTER f (scpn_args n)) +
    LENGTH (FILTER (λu. BIT i (EL u vals)) (child_nodes nv (scpn_vec n) 0))` by (
    rewrite_tac[child_nodes_thm,DROP_0,GSYM scpn_args_def]>>
    irule LENGTH_FILTER_nodes>>
    simp[])>>
  Cases_on`∃ls. n = Sum ls`
  >- (
    pop_assum strip_assume_tac>>
    namedCases_on`ls` ["args"]>>
    gvs[sweep_def,to_scpnv_def,scpn_args_def,scpn_vec_def,no_input_def,
      one_input_sum_def,all_thm,toList_thm]>>
    simp[eval_scp_def,overlap_scp_def,sweep_or_thm]>>
    reverse (Cases_on`conj`)>>
    gvs[]
    >- (
      fs[EXISTS_LENGTH_FILTER,ZERO_LESS_ADD]>>
      metis_tac[])>>
    `EVERY (λl. eval_scp EVERY f l ns) args ⇔
      (EXISTS f args ∨ EVERY (λl. nv < var_ilit l) args) ∧
      EVERY (λu. BIT i (EL u vals)) (child_nodes nv (Vector args) 0)` by (
      rewrite_tac[child_nodes_thm,DROP_0,toList_thm]>>
      irule EVERY_nodes>>
      simp[])>>
    metis_tac[])>>
  `to_scpnv nv n = Andv (child_nodes nv (scpn_vec n) 0) ∧
    ¬no_input nv n ∧
    (eval_scp Q f (&v) ((v,n)::ns) ⇔
      EXISTS (λl. eval_scp Q f l ns) (scpn_args n)) ∧
    (overlap_scp EXISTS f ((v,n)::ns) ⇔
      1 < LENGTH (FILTER (λl. eval_scp EXISTS f l ns) (scpn_args n)) ∨
      overlap_scp EXISTS f ns)` by (
    namedCases_on`n` ["ls","ls","ls"]>>
    Cases_on`ls`>>
    gvs[to_scpnv_def,scpn_args_def,scpn_vec_def,no_input_def,eval_scp_def,
      overlap_scp_def,toList_thm])>>
  gvs[sweep_def]>>
  pairarg_tac>>
  gvs[]>>
  drule sweep_and_thm>>
  simp[EXISTS_LENGTH_FILTER]>>
  ntac 2 strip_tac>>
  Cases_on`BIT i clash`>>
  fs[]
QED

(* The sweep computes eval_scp and overlap_scp in bit i, if the bits before it
  say which nodes have a true input literal *)
Theorem sweep_thm:
  (∀l. f l ⇒ var_ilit l ≤ nv) ∧
  Q = (if conj then EVERY else EXISTS) ⇒
  ∀ns vals clash vals' clash'.
  sweep conj (to_nodes nv ns []) vals clash = (vals',clash') ∧
  scp_ok nv ns ∧
  EVERY (λv. v < LENGTH vals) (MAP FST ns) ∧
  (∀v n. MEM (v,n) ns ⇒
    (BIT i (EL v vals) ⇔
      EXISTS f (scpn_args n) ∨ conj ∧ no_input nv n)) ∧
  (¬conj ⇒
    ∀v n. MEM (v,n) ns ∧ 1 < LENGTH (FILTER f (scpn_args n)) ⇒
      BIT i clash) ⇒
  LENGTH vals' = LENGTH vals ∧
  (∀u. ¬MEM u (MAP FST ns) ⇒ EL u vals' = EL u vals) ∧
  (∀l. MEM (var_ilit l) (MAP FST ns) ⇒
    (BIT i (EL (var_ilit l) vals') ⇔ eval_scp Q f l ns)) ∧
  (¬conj ⇒
    (BIT i clash' ⇔ BIT i clash ∨ overlap_scp EXISTS f ns))
Proof
  strip_tac>>
  qpat_x_assum`Q = _` (assume_tac o SYM)>>
  Induct
  >- (
    rpt gen_tac>>
    simp[to_nodes_def,sweep_def,overlap_scp_def]>>
    strip_tac>>
    gvs[])>>
  Cases>>
  rename1`(v,n)::ns`>>
  rpt gen_tac>>
  simp[to_nodes_def]>>
  once_rewrite_tac[to_nodes_APPEND]>>
  simp[sweep_APPEND]>>
  pairarg_tac>>
  simp[]>>
  strip_tac>>
  rename1`sweep conj (to_nodes nv ns []) vals clash = (vals1,clash1)`>>
  first_x_assum drule>>
  impl_tac >- (
    gvs[scp_ok_def]>>
    metis_tac[])>>
  strip_tac>>
  fs[scp_ok_def]>>
  `∀l. MEM l (scpn_args n) ⇒
    (eval_scp Q f l ns ⇔
      if nv < var_ilit l then BIT i (EL (var_ilit l) vals1) else f l)` by (
    rw[]>>
    fs[EVERY_MEM]
    >- metis_tac[NOT_LESS]>>
    metis_tac[eval_scp_input,NOT_LESS])>>
  `¬MEM v (child_nodes nv (scpn_vec n) 0)` by (
    fs[child_nodes_thm,GSYM scpn_args_def,MEM_FILTER,MEM_MAP,EVERY_MEM]>>
    metis_tac[NOT_LESS])>>
  `LENGTH vals' = LENGTH vals1 ∧
    (∀u. u ≠ v ⇒ EL u vals' = EL u vals1) ∧
    (BIT i (EL v vals') ⇔ eval_scp Q f (&v) ((v,n)::ns)) ∧
    (¬conj ⇒
      (BIT i clash' ⇔ BIT i clash1 ∨ overlap_scp EXISTS f ((v,n)::ns)))` by (
    match_mp_tac sweep_node_thm>>
    simp[]>>
    metis_tac[])>>
  simp[]>>
  CONJ_TAC >- (
    rpt strip_tac
    >- gvs[eval_scp_def]>>
    `v ≠ var_ilit l` by metis_tac[]>>
    simp[eval_scp_def]>>
    metis_tac[])>>
  strip_tac>>
  fs[overlap_scp_def]>>
  metis_tac[]
QED

(*** One batch: correctness ***)

Theorem scp_ok_node_args:
  ∀ns.
  scp_ok nv ns ∧ MEM (v,n) ns ⇒
  node_args ns v = scpn_args n
Proof
  simp[node_args_def]>>
  Induct>>
  rw[]>>
  gvs[scp_ok_def]>>
  PairCases_on`h`>>
  gvs[scp_ok_def]>>
  rw[]>>
  gvs[MEM_MAP]
QED

Theorem index_ok_lt:
  index_ok nv ns pos neg ∧
  EVERY (λv. v < k:num) (MAP FST ns) ⇒
  EVERY (λv. v < k) (lit_nodes nv pos neg l)
Proof
  rw[EVERY_MEM]>>
  first_x_assum irule>>
  CCONTR_TAC>>
  gvs[GSYM ALOOKUP_NONE,index_ok_def,MEM_LENGTH_FILTER,node_args_def]
QED

(* Two true input literals are an overlap by themselves *)
Theorem overlap_scp_inputs:
  (∀l. f l ⇒ var_ilit l ≤ nv) ⇒
  ∀ns.
  scp_ok nv ns ∧ MEM (v,n) ns ∧
  1 < LENGTH (FILTER f (scpn_args n)) ⇒
  overlap_scp EXISTS f ns
Proof
  strip_tac>>
  Induct
  >- rw[]>>
  Cases>>
  rename1`(u,m)::ns`>>
  reverse (rw[scp_ok_def,overlap_scp_def])
  >- metis_tac[]>>
  `LENGTH (FILTER f (scpn_args m)) ≤
    LENGTH (FILTER (λl. eval_scp EXISTS f l ns) (scpn_args m)) ∧
    LENGTH (FILTER f (scpn_args m)) ≤
    LENGTH (FILTER (λl. var_ilit l ≤ nv) (scpn_args m))` by (
    rw[]>>
    irule LENGTH_FILTER_LEQ_MONO>>
    simp[]>>
    metis_tac[eval_scp_input])>>
  namedCases_on`m` ["ls","ls","ls"]>>
  Cases_on`ls`>>
  gvs[scpn_args_def,scpn_vec_def,one_input_sum_def,one_input_def,toList_thm]
QED

(* What the run has to find out for a clause *)
Definition clause_ok_def:
  clause_ok conj root nv scp C ⇔
  let f = (λl. MEM l (toList C) ∧ var_ilit l ≤ nv) in
  if conj then eval_scp EVERY f (&root) scp
  else ¬overlap_scp EXISTS f scp
End

(* What the values before a batch have to satisfy *)
Definition blank_ok_def:
  blank_ok conj nv scp blank ⇔
  EVERY (λv. v < LENGTH blank) (MAP FST scp) ∧
  ∀v n i. MEM (v,n) scp ⇒
    (BIT i (EL v blank) ⇔ conj ∧ i < 30 ∧ no_input nv n)
End

Theorem batch_bits:
  index_ok nv scp pos neg ∧ scp_ok nv scp ∧
  blank_ok conj nv scp blank ∧
  (conj ⇒ i < 30 ∧ MEM root (MAP FST scp)) ∧
  (¬conj ⇒ EVERY (λC. ALL_DISTINCT (toList C)) batch) ∧
  fill nv pos neg 1 batch blank 0 = (vals,clash) ∧
  sweep conj (to_nodes nv scp []) vals clash = (vals',clash') ∧
  f = (λl. i < LENGTH batch ∧ MEM l (toList (EL i batch)) ∧ var_ilit l ≤ nv) ⇒
  if conj
  then BIT i (EL root vals') ⇔ eval_scp EVERY f (&root) scp
  else BIT i clash' ⇔ overlap_scp EXISTS f scp
Proof
  strip_tac>>
  `∀l. EVERY (λv. v < LENGTH blank) (lit_nodes nv pos neg l)` by (
    fs[blank_ok_def]>>
    metis_tac[index_ok_lt])>>
  `∀l. f l ⇒ var_ilit l ≤ nv` by simp[]>>
  `∀v. MEM v (clause_nodes nv pos neg batch i) ⇔
    EXISTS f (node_args scp v)` by (
    drule index_ok_MEM>>
    rw[clause_nodes_def])>>
  `¬conj ⇒ ∀v.
    LENGTH (FILTER ($= v) (clause_nodes nv pos neg batch i)) =
    LENGTH (FILTER f (node_args scp v))` by (
    drule index_ok_LENGTH>>
    rw[clause_nodes_def]>>
    gvs[EVERY_EL])>>
  qpat_x_assum`f = _` kall_tac>>
  mp_tac (fill_thm |> Q.SPECL [`batch`,`0`,`blank`,`0`,`vals`,`clash`])>>
  simp[]>>
  strip_tac>>
  `∀v n. MEM (v,n) scp ⇒
    v < LENGTH blank ∧
    (BIT i (EL v blank) ⇔ conj ∧ no_input nv n) ∧
    node_args scp v = scpn_args n` by (
    fs[blank_ok_def,EVERY_MEM,MEM_MAP,PULL_EXISTS,FORALL_PROD]>>
    metis_tac[scp_ok_node_args])>>
  `¬conj ∧ BIT i clash ⇒
    ∃v n. MEM (v,n) scp ∧ 1 < LENGTH (FILTER f (scpn_args n))` by (
    rw[]>>
    Cases_on`ALOOKUP scp v`
    >- (
      gvs[node_args_def]>>
      Cases_on`BIT i (EL v blank)`>>
      gvs[])>>
    imp_res_tac ALOOKUP_MEM>>
    first_x_assum drule>>
    strip_tac>>
    gvs[]>>
    metis_tac[])>>
  `∃Q. Q = if conj then EVERY else EXISTS : (int -> bool) -> int list -> bool` by
    simp[]>>
  drule sweep_thm>>
  disch_then drule>>
  disch_then drule>>
  disch_then (qspec_then`i` mp_tac)>>
  impl_tac >- (
    simp[]>>
    CONJ_TAC >- fs[blank_ok_def]>>
    CONJ_TAC >- metis_tac[]>>
    rw[]>>
    qexists_tac`v`>>
    res_tac>>
    simp[])>>
  strip_tac>>
  Cases_on`conj`>>
  gvs[]
  >- (
    first_x_assum (qspec_then`&root` mp_tac)>>
    simp[var_ilit_def])>>
  metis_tac[overlap_scp_inputs]
QED

Theorem batch_thm:
  index_ok nv scp pos neg ∧ scp_ok nv scp ∧
  blank_ok conj nv scp blank ∧
  (conj ⇒ MEM root (MAP FST scp)) ∧
  (¬conj ⇒ EVERY (λC. ALL_DISTINCT (toList C)) batch) ∧
  LENGTH batch ≤ 30 ∧
  fill nv pos neg 1 batch blank 0 = (vals,clash) ∧
  sweep conj (to_nodes nv scp []) vals clash = (vals',clash') ⇒
  ((if conj then
      batch_mask batch - smallnum_and (batch_mask batch) (EL root vals')
    else clash') = 0 ⇔
  EVERY (clause_ok conj root nv scp) batch)
Proof
  strip_tac>>
  `∀i f. (conj ⇒ i < 30) ∧
    f = (λl. i < LENGTH batch ∧ MEM l (toList (EL i batch)) ∧
      var_ilit l ≤ nv) ⇒
    if conj
    then BIT i (EL root vals') ⇔ eval_scp EVERY f (&root) scp
    else BIT i clash' ⇔ overlap_scp EXISTS f scp` by (
    rpt strip_tac>>
    irule batch_bits>>
    simp[]>>
    metis_tac[])>>
  Cases_on`conj`>>
  rewrite_tac[batch_mask_def,mask_sub_eq_0]>>
  gvs[EVERY_EL,clause_ok_def]>>
  simp[Once eq_0_BIT]>>
  eq_tac>>
  rw[]
  >- (
    first_x_assum (qspec_then`n` mp_tac)>>
    simp[])>>
  Cases_on`n < LENGTH batch`>>
  simp[overlap_scp_EXISTS_F]
QED

(*** All batches: correctness ***)

Theorem run_thm:
  index_ok nv scp pos neg ∧ scp_ok nv scp ∧
  blank_ok conj nv scp blank ∧
  (conj ⇒ MEM root (MAP FST scp)) ⇒
  ∀Cs.
  (¬conj ⇒ EVERY (λC. ALL_DISTINCT (toList C)) Cs) ⇒
  (run conj root (to_nodes nv scp []) nv pos neg blank Cs = NONE ⇔
    EVERY (clause_ok conj root nv scp) Cs)
Proof
  strip_tac>>
  gen_tac>>
  completeInduct_on`LENGTH Cs`>>
  rw[]>>
  once_rewrite_tac[run_def]>>
  Cases_on`Cs = []`>>
  simp[]>>
  rpt (pairarg_tac>>simp[])>>
  `EVERY (clause_ok conj root nv scp) Cs ⇔
    EVERY (clause_ok conj root nv scp) (TAKE 30 Cs) ∧
    EVERY (clause_ok conj root nv scp) (DROP 30 Cs)` by
    metis_tac[TAKE_DROP,EVERY_APPEND]>>
  `run conj root (to_nodes nv scp []) nv pos neg blank (DROP 30 Cs) = NONE ⇔
    EVERY (clause_ok conj root nv scp) (DROP 30 Cs)` by (
    first_x_assum irule>>
    Cases_on`Cs`>>
    gvs[]>>
    metis_tac[EVERY_DROP,EVERY_DEF])>>
  drule_at (Pos last) batch_thm>>
  disch_then (drule_at (Pos last))>>
  disch_then (qspec_then`root` mp_tac)>>
  impl_tac >- (
    simp[LENGTH_TAKE_EQ]>>
    metis_tac[EVERY_TAKE])>>
  simp[]
QED

(* The variable check goes through every variable from x to n *)
Theorem EVERY_var_clauses:
  ∀x n.
  EVERY P (var_clauses x n) ⇔
  ∀y. x ≤ y ∧ y ≤ n ⇒ P (Vector [&y;-&y])
Proof
  ho_match_mp_tac var_clauses_ind>>
  rw[]>>
  once_rewrite_tac[var_clauses_def]>>
  rw[]>>
  eq_tac>>
  rw[]>>
  Cases_on`x = y`>>
  gvs[]
QED

(*** The first pass ***)

Theorem MEM_to_nodes:
  ∀ns acc.
  MEM v (MAP FST (to_nodes nv ns acc)) ⇔
  MEM v (MAP FST ns) ∨ MEM v (MAP FST acc)
Proof
  Induct
  >- simp[to_nodes_def]>>
  Cases>>
  rw[to_nodes_def]>>
  metis_tac[]
QED

Theorem max_num_thm:
  ∀xs m.
  m ≤ max_num xs m ∧ EVERY (λx. x ≤ max_num xs m) xs
Proof
  Induct>>
  rw[max_num_def]>>
  metis_tac[LESS_EQ_TRANS,LESS_OR_EQ,NOT_LESS]
QED

Theorem max_node_thm:
  ∀ns m.
  m ≤ max_node ns m ∧
  EVERY (λ(v,n). EVERY (λu. u ≤ max_node ns m) (v::scpnv_args n)) ns
Proof
  Induct
  >- simp[max_node_def]>>
  Cases>>
  rename1`(v,n)`>>
  gen_tac>>
  simp[max_node_def]>>
  qspecl_then [`v::scpnv_args n`,`m`] strip_assume_tac max_num_thm>>
  qmatch_goalsub_abbrev_tac`max_node ns k`>>
  first_x_assum (qspec_then`k` strip_assume_tac)>>
  fs[EVERY_MEM]>>
  metis_tac[LESS_EQ_TRANS]
QED

Theorem LENGTH_blank_sums[simp]:
  ∀ns vals. LENGTH (blank_sums nv ns vals) = LENGTH vals
Proof
  Induct
  >- rw[blank_sums_def]>>
  Cases>>
  rw[blank_sums_def]
QED

Theorem BIT_all_ones:
  BIT i all_ones ⇔ i < 30
Proof
  `all_ones = 2 ** 30 - 1` by simp[all_ones_def]>>
  pop_assum SUBST1_TAC>>
  rewrite_tac[BIT_EXP_SUB1]
QED

Theorem blank_sums_thm:
  ∀ns vals u.
  ALL_DISTINCT (MAP FST ns) ∧
  EVERY (λv. v < LENGTH vals) (MAP FST ns) ⇒
  EL u (blank_sums nv ns vals) =
  case ALOOKUP ns u of
    NONE => EL u vals
  | SOME n => if no_input nv n then all_ones else EL u vals
Proof
  Induct
  >- rw[blank_sums_def]>>
  Cases>>
  rename1`(v,n)::ns`>>
  rw[blank_sums_def]>>
  gvs[GSYM ALOOKUP_NONE,EL_LUPDATE]
QED

Theorem conf_inv_scp_ok:
  good_pc pc ∧ conf_inv pc sc ⇒
  scp_ok pc.nv sc.scp
Proof
  rw[conf_inv_def]>>
  `∀v. v ∈ domain sc.Ev ⇒ pc.nv < v` by (
    gvs[EXTENSION]>>
    metis_tac[NOT_LESS_EQUAL,LESS_EQ_IFF_LESS_SUC,ADD1])>>
  `∀v. v ∈ get_data_vars pc ⇒ v ≤ pc.nv` by (
    fs[good_pc_def,SUBSET_DEF]>>
    rw[]>>
    res_tac>>
    simp[])>>
  qpat_x_assum`domain _ = _` kall_tac>>
  qpat_x_assum`count _ ∩ _ = _` kall_tac>>
  qpat_x_assum`EVERY wf_scp _` kall_tac>>
  qpat_x_assum`∀r. deterministic_scp _ _ _` kall_tac>>
  rpt (pop_assum mp_tac)>>
  qspec_tac (`sc.scp`,`ns`)>>
  Induct
  >- simp[scp_ok_def]>>
  Cases>>
  rename1`(v,n)::ns`>>
  rw[scp_ok_def,dir_scp_def]>>
  namedCases_on`n` ["ls","ls","ls"]>>
  Cases_on`ls`>>
  gvs[scpn_args_def,scpn_vec_def,EVERY_MEM,is_data_ext_lit_def,toList_thm]>>
  metis_tac[LE_LT1]
QED

(*** Both checks: correctness ***)

Theorem all_contain_thm:
  ∀Cs. all_contain r Cs ⇔ EVERY (λC. MEM r (toList C)) Cs
Proof
  Induct>>
  rw[all_contain_def]
QED

Theorem check_circuit_thm:
  good_pc pc ∧ conf_inv pc sc ∧ r ≠ 0 ∧
  is_data_ext_lit_run pc sc.Ev r ⇒
  (check_circuit r pc.nv sc.scp Cs ⇔
    (∀x. 1 ≤ x ∧ x ≤ pc.nv ⇒
      ¬overlap_scp EXISTS (λl. var_ilit l = x) sc.scp) ∧
    EVERY (λC.
      eval_scp EVERY (λl. MEM l (toList C) ∧ var_ilit l ≤ pc.nv)
        r sc.scp) Cs)
Proof
  strip_tac>>
  drule_all conf_inv_scp_ok>>
  strip_tac>>
  simp[check_circuit_def]>>
  pairarg_tac>>
  rename1`index_scp _ _ _ _ = (ps,qs)`>>
  simp[]>>
  qmatch_goalsub_abbrev_tac`REPLICATE sz 0`>>
  `EVERY (λv. v < sz) (MAP FST sc.scp) ∧ var_ilit r < sz` by (
    qspecl_then [`to_nodes pc.nv sc.scp []`,`var_ilit r`] strip_assume_tac
      max_node_thm>>
    `∀v. MEM v (MAP FST sc.scp) ⇔
      MEM v (MAP FST (to_nodes pc.nv sc.scp []))` by simp[MEM_to_nodes]>>
    fs[Abbr`sz`,EVERY_MEM,MEM_MAP,FORALL_PROD,PULL_EXISTS,GSYM LE_LT1]>>
    metis_tac[])>>
  `index_ok pc.nv sc.scp ps qs` by (
    drule index_scp_thm>>
    impl_tac >- fs[conf_inv_def]>>
    simp[index_ok_def]>>
    rw[]>>
    rw[lit_nodes_def,EL_REPLICATE])>>
  `blank_ok F pc.nv sc.scp (REPLICATE sz 0)` by (
    fs[blank_ok_def,EVERY_MEM,MEM_MAP,PULL_EXISTS,FORALL_PROD]>>
    rw[]>>
    res_tac>>
    simp[EL_REPLICATE])>>
  `run F (var_ilit r) (to_nodes pc.nv sc.scp []) pc.nv ps qs
      (REPLICATE sz 0) (var_clauses 1 pc.nv) = NONE ⇔
    ∀x. 1 ≤ x ∧ x ≤ pc.nv ⇒
      ¬overlap_scp EXISTS (λl. var_ilit l = x) sc.scp` by (
    drule run_thm>>
    disch_then drule>>
    disch_then drule>>
    disch_then (qspecl_then [`var_ilit r`,`var_clauses 1 pc.nv`] mp_tac)>>
    `∀y. y ≤ pc.nv ⇒
      (λl. (l = &y ∨ l = -&y) ∧ var_ilit l ≤ pc.nv) =
      (λl. var_ilit l = y)` by (
      rw[FUN_EQ_THM,var_ilit_def]>>
      intLib.ARITH_TAC)>>
    simp[EVERY_var_clauses,toList_thm,clause_ok_def])>>
  simp[]>>
  Cases_on`var_ilit r ≤ pc.nv`
  >- (
    drule_all eval_scp_input>>
    simp[all_contain_thm])>>
  `MEM (var_ilit r) (MAP FST sc.scp) ∧ &(var_ilit r) = r` by (
    `var_ilit r ∉ get_data_vars pc` by (
      fs[good_pc_def,SUBSET_DEF]>>
      strip_tac>>
      res_tac>>
      fs[])>>
    fs[is_data_ext_lit_run_def,is_data_var_get_data_vars,conf_inv_def]>>
    `var_ilit r ∈ domain sc.Ev` by (
      Cases_on`lookup (var_ilit r) sc.Ev`>>
      fs[domain_lookup])>>
    gvs[])>>
  `blank_ok T pc.nv sc.scp (blank_sums pc.nv sc.scp (REPLICATE sz 0))` by (
    fs[blank_ok_def]>>
    rpt strip_tac>>
    `v < sz ∧ ALOOKUP sc.scp v = SOME n` by (
      fs[EVERY_MEM,MEM_MAP,PULL_EXISTS,FORALL_PROD,conf_inv_def]>>
      metis_tac[ALOOKUP_ALL_DISTINCT_MEM])>>
    `ALL_DISTINCT (MAP FST sc.scp)` by fs[conf_inv_def]>>
    rw[blank_sums_thm,BIT_all_ones]>>
    metis_tac[])>>
  drule run_thm>>
  disch_then drule>>
  disch_then drule>>
  simp[]>>
  disch_then drule>>
  simp[EVERY_MEM,clause_ok_def]
QED

(*** Bounds ***)

(* There are n values, each fits in an unboxed integer *)
Definition vals_ok_def:
  vals_ok n vals ⇔
  LENGTH vals = n ∧ EVERY (λx:num. x < 2 ** 30) vals
End

Theorem vals_ok_EL:
  vals_ok n vals ∧ v < n ⇒
  v < LENGTH vals ∧ EL v vals < 2 ** 30
Proof
  rw[vals_ok_def,EVERY_EL]
QED

Theorem vals_ok_LUPDATE:
  vals_ok n vals ∧ x < 2 ** 30 ⇒
  vals_ok n (LUPDATE x v vals)
Proof
  rw[vals_ok_def,EVERY_EL,EL_LUPDATE]>>
  rw[]
QED

Theorem blank_sums_vals_ok:
  ∀ns vals.
  vals_ok n vals ⇒ vals_ok n (blank_sums nv ns vals)
Proof
  Induct
  >- simp[blank_sums_def]>>
  Cases>>
  rw[blank_sums_def]>>
  first_x_assum irule>>
  irule vals_ok_LUPDATE>>
  simp[all_ones_def]
QED

(* The index has a list for every variable, of nodes below n *)
Definition index_bnd_def:
  index_bnd nv n ps qs ⇔
  LENGTH ps = nv + 1 ∧ LENGTH qs = nv + 1 ∧
  EVERY (EVERY (λv. v < n:num)) ps ∧
  EVERY (EVERY (λv. v < n)) qs
End

Theorem index_lits_bnd:
  ∀ls ps qs.
  index_bnd nv n ps qs ∧ v < n ∧
  index_lits nv v ls ps qs = (ps1,qs1) ⇒
  index_bnd nv n ps1 qs1
Proof
  Induct
  >- simp[index_lits_def]>>
  rw[index_lits_def]>>
  first_x_assum (drule_at_then (Pos last) irule)>>
  gvs[index_bnd_def]>>
  irule IMP_EVERY_LUPDATE>>
  gvs[EVERY_EL]
QED

Theorem index_scp_bnd:
  ∀ns ps qs.
  index_bnd nv n ps qs ∧
  EVERY (λv. v < n) (MAP FST ns) ∧
  index_scp nv ns ps qs = (ps1,qs1) ⇒
  index_bnd nv n ps1 qs1
Proof
  Induct
  >- simp[index_scp_def]>>
  Cases>>
  rw[index_scp_def]>>
  pairarg_tac>>
  gvs[]>>
  metis_tac[index_lits_bnd]
QED

(* All nodes and their arguments are below n *)
Definition nodes_bnd_def:
  nodes_bnd n nodes ⇔
  EVERY (λ(v,node). EVERY (λu. u < n:num) (v::scpnv_args node)) nodes
End

Theorem nodes_bnd_CONS:
  nodes_bnd n ((v,node)::nodes) ⇔
  v < n ∧ EVERY (λu. u < n) (scpnv_args node) ∧ nodes_bnd n nodes
Proof
  simp[nodes_bnd_def,CONJ_ASSOC]
QED

Theorem batch_mask_bounds:
  LENGTH batch ≤ 30 ⇒
  batch_mask batch < 2 ** 30 ∧
  smallnum_and (batch_mask batch) x ≤ batch_mask batch
Proof
  strip_tac>>
  `2 ** LENGTH batch ≤ 2 ** 30` by simp[]>>
  `batch_mask batch < 2 ** LENGTH batch` by simp[batch_mask_def]>>
  drule smallnum_and_lt>>
  disch_then (qspec_then`x` assume_tac)>>
  conj_tac
  >- (
    irule LESS_LESS_EQ_TRANS>>
    first_assum (irule_at Any)>>
    simp[])>>
  fs[batch_mask_def]
QED
