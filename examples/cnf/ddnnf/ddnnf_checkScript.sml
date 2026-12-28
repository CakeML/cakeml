(*
  Checks a circuit against a CNF in one pass over its nodes: every node gets
  a row of bits, for the variables below it and the clauses it implies, and a
  count of its models. Defines the clauses of a proof that a circuit has every
  model of a CNF, and decodes the steps of such a proof.
*)
Theory ddnnf_check
Ancestors
  misc mlstring mlvector mlint bit pred_set cnf ccnf smallnum_bits ddnnf
Libs
  preamble

val _ = numLib.temp_prefer_num ();

(***
  Bits. A number holds 30 of them.
 ***)

Definition bit_masks_def:
  bit_masks = Vector [
    1n; 2; 4; 8; 16; 32; 64; 128; 256; 512; 1024; 2048; 4096; 8192; 16384;
    32768; 65536; 131072; 262144; 524288; 1048576; 2097152; 4194304; 8388608;
    16777216; 33554432; 67108864; 134217728; 268435456; 536870912]
End

(* The mask of bit i of a sequence of numbers, in number i DIV 30 *)
Definition bit_mask_def:
  bit_mask i = sub bit_masks (i MOD 30)
End

Definition get_bit_def:
  get_bit v i ⇔ smallnum_and (sub v (i DIV 30)) (bit_mask i) ≠ 0
End

(***
  The index of the clauses. A row has vw numbers for the variables, whose
  bit x is for variable x, followed by the numbers for the clauses. An
  occurrence (w,m) of a literal says that the clauses of the bits m of number
  w contain it.
 ***)

Definition add_occ_def:
  add_occ w m occs =
  case occs of
    [] => [(w,m)]
  | (w',m')::rest =>
    if w' = w then (w,smallnum_or m' m)::rest else (w,m)::occs
End

(* A clause with a literal and its negation *)
Definition is_taut_def:
  is_taut (ls:int list) ⇔ EXISTS (λl. MEM (-l) ls) ls
End

(* Clauses that are not tautologies *)
(* TMC *)
Definition drop_tauts_def:
  (drop_tauts [] = []) ∧
  (drop_tauts (c::cs) =
    let ls = toList c in
    if is_taut ls then drop_tauts cs else ls::drop_tauts cs)
End

(***
  Counting
 ***)

(* 2 ** k by repeated squaring *)
Definition exp2_def:
  exp2 k =
  if k < 30n then bit_mask k
  else
    let h = exp2 (k DIV 2) in
      if k MOD 2 = 0 then h * h else 2 * (h * h)
End

(* n doubled k times *)
Definition double_times_def:
  double_times n k = if k = 0n then n else n * exp2 k
End

(* k and the number of shown variables among vs *)
Definition num_shown_def:
  (num_shown xm [] k = k) ∧
  (num_shown xm (v::vs) k =
    num_shown xm vs (if get_bit xm v then k + 1n else k))
End

(* k and the number of shown variables from 1 to x that are not in the row *)
Definition num_missing_def:
  num_missing xm row x k =
  if x = 0 then k
  else
    num_missing xm row (x-1)
      (if get_bit xm x ∧ ¬get_bit row x then k + 1n else k)
End

(* Doubled for every shown variable among vs *)
Definition double_shown_def:
  double_shown xm vs n = double_times n (num_shown xm vs 0)
End

(* Doubled for every shown variable from 1 to x that is not in the row *)
Definition double_missing_def:
  double_missing xm row x n = double_times n (num_missing xm row x 0)
End

(***
  Checks on single nodes and on the root
 ***)

(* Two lists of literals, both in increasing order of variables, have opposite
  literals of a shown variable *)
Definition lits_clash_def:
  (lits_clash xm (l::ls) (l'::ls') ⇔
    let v = var_lit l in
    let v' = var_lit l' in
    if v < v' then lits_clash xm ls (l'::ls')
    else if v' < v then lits_clash xm (l::ls) ls'
    else
      (l ≠ l' ∧ get_bit xm v) ∨ lits_clash xm ls ls') ∧
  (lits_clash xm _ _ ⇔ F)
Termination
  WF_REL_TAC`measure (λ(xm,ls,ls'). LENGTH ls + LENGTH ls')`>>
  simp[]
End

Definition clash_all_def:
  (clash_all xm ls [] ⇔ T) ∧
  (clash_all xm ls ((ls',c:num)::arcs) ⇔
    lits_clash xm ls ls' ∧ clash_all xm ls arcs)
End

(* Any two arcs have opposite literals of a shown variable *)
Definition arcs_clash_def:
  (arcs_clash xm [] ⇔ T) ∧
  (arcs_clash xm ((ls,c:num)::arcs) ⇔
    clash_all xm ls arcs ∧ arcs_clash xm arcs)
End

(* The first k bits from number w on are set *)
Definition all_set_def:
  all_set row w k ⇔
  if k = 0 then T
  else if k < 30
  then
    let m = bit_mask k - 1 in smallnum_and m (sub row w) = m
  else
    sub row w = all_ones ∧ all_set row (w+1) (k-30)
End

(***
  The bits of a number
 ***)

Theorem bit_mask_EXP:
  bit_mask i = 2 ** (i MOD 30)
Proof
  `EVERY (λk. sub bit_masks k = 2 ** k) (COUNT_LIST 30)` by EVAL_TAC>>
  pop_assum mp_tac>>
  rewrite_tac[EVERY_MEM,rich_listTheory.MEM_COUNT_LIST,bit_mask_def]>>
  disch_then (qspec_then`i MOD 30` mp_tac)>>
  simp[]
QED

Theorem bit_mask_lt:
  bit_mask i < 2 ** 30
Proof
  rewrite_tac[bit_mask_EXP]>>
  irule bitTheory.TWOEXP_MONO>>
  simp[]
QED

Theorem BIT_bit_mask:
  BIT b (bit_mask i) ⇔ b = i MOD 30
Proof
  simp[bit_mask_EXP,BIT_TWO_POW]>>
  metis_tac[]
QED

Theorem and_bit_mask:
  smallnum_and x (bit_mask i) ≠ 0 ⇔ BIT (i MOD 30) x
Proof
  `smallnum_and x (bit_mask i) = 0 ⇔ ¬BIT (i MOD 30) x` suffices_by simp[]>>
  CONV_TAC (LAND_CONV (REWR_CONV eq_BIT))>>
  simp[BIT_bit_mask,BIT_ZERO]>>
  metis_tac[]
QED

(***
  Rows. The first vw numbers of a row have the variables of a node, the others
  the clauses that it implies.
 ***)

Definition row_vars_def:
  row_vars vw xs =
  {x | x DIV 30 < vw ∧ x DIV 30 < LENGTH xs ∧
       BIT (x MOD 30) (EL (x DIV 30) xs)}
End

Definition row_clauses_def:
  row_clauses vw xs =
  {j | vw + j DIV 30 < LENGTH xs ∧ BIT (j MOD 30) (EL (vw + j DIV 30) xs)}
End

Definition row_ok_def:
  row_ok vw w xs V J ⇔
  LENGTH xs = w ∧ vw ≤ w ∧ EVERY (λx. x < 2 ** 30) xs ∧
  row_vars vw xs = V ∧ row_clauses vw xs = J
End

Theorem row_ok_LENGTH:
  row_ok vw w xs V J ⇒ LENGTH xs = w ∧ vw ≤ w
Proof
  rw[row_ok_def]
QED

Theorem row_ok_EL:
  row_ok vw w xs V J ∧ k < w ⇒ EL k xs < 2 ** 30
Proof
  rw[row_ok_def,EVERY_EL]
QED

(* Replacing a number of the variables *)
Theorem row_ok_bounds:
  row_ok vw w xs V J ⇒
  (∀x. x ∈ V ⇒ x DIV 30 < vw) ∧ (∀j. j ∈ J ⇒ vw + j DIV 30 < w)
Proof
  rw[row_ok_def,row_vars_def,row_clauses_def]>>
  fs[]
QED

(* A row without variables whose numbers for the clauses are all y *)
Theorem row_ok_const:
  vw ≤ w ∧ y < 2 ** 30 ⇒
  row_ok vw w (REPLICATE vw 0 ++ REPLICATE (w - vw) y) {}
    {j | vw + j DIV 30 < w ∧ BIT (j MOD 30) y}
Proof
  rw[row_ok_def,row_vars_def,row_clauses_def,EVERY_REPLICATE,EXTENSION,
    EL_APPEND_EQN,EL_REPLICATE]>>
  rename1`x DIV 30`>>
  Cases_on`vw + x DIV 30 < w`>>
  Cases_on`x DIV 30 < vw`>>
  simp[EL_REPLICATE,BIT_ZERO]
QED

Theorem row_ok_zeros:
  vw ≤ w ⇒ row_ok vw w (REPLICATE w 0) {} {}
Proof
  strip_tac>>
  qspec_then `0` mp_tac (Q.GEN `y` row_ok_const)>>
  simp[BIT_ZERO,REPLICATE_APPEND]
QED

Theorem row_ok_ones:
  vw ≤ w ⇒
  row_ok vw w (REPLICATE vw 0 ++ REPLICATE (w - vw) all_ones) {}
    {j | vw + j DIV 30 < w}
Proof
  strip_tac>>
  qspec_then `all_ones` mp_tac (Q.GEN `y` row_ok_const)>>
  simp[BIT_all_ones]>>
  simp[all_ones_def]
QED

Theorem row_ok_update_vars:
  row_ok vw w xs V J ∧ k < vw ∧ y < 2 ** 30 ⇒
  row_ok vw w (LUPDATE y k xs)
    {x | if x DIV 30 = k then BIT (x MOD 30) y else x ∈ V} J
Proof
  rw[row_ok_def]
  >- (gvs[EVERY_EL,EL_LUPDATE]>>rw[])>>
  rw[row_vars_def,row_clauses_def,EXTENSION,EL_LUPDATE]>>
  rw[]>>
  gvs[]
QED

(* Replacing a number of the clauses *)
Theorem row_ok_update_clauses:
  row_ok vw w xs V J ∧ vw ≤ k ∧ k < w ∧ y < 2 ** 30 ⇒
  row_ok vw w (LUPDATE y k xs) V
    {j | if vw + j DIV 30 = k then BIT (j MOD 30) y else j ∈ J}
Proof
  rw[row_ok_def]
  >- (gvs[EVERY_EL,EL_LUPDATE]>>rw[])>>
  rw[row_vars_def,row_clauses_def,EXTENSION,EL_LUPDATE]>>
  rw[]>>
  gvs[]
QED

Theorem row_ok_vars:
  row_ok vw w xs V J ∧ x DIV 30 < vw ⇒
  (BIT (x MOD 30) (EL (x DIV 30) xs) ⇔ x ∈ V)
Proof
  rw[row_ok_def,row_vars_def]>>
  simp[]
QED

Theorem row_ok_clauses:
  row_ok vw w xs V J ∧ vw + j DIV 30 < w ⇒
  (BIT (j MOD 30) (EL (vw + j DIV 30) xs) ⇔ j ∈ J)
Proof
  rw[row_ok_def,row_clauses_def]>>
  simp[]
QED

(* The clauses of a number w and a mask m of a row *)
Definition occ_clauses_def:
  occ_clauses vw occs =
  {j | ∃m. MEM (vw + j DIV 30,m) occs ∧ BIT (j MOD 30) m}
End

Theorem row_ok_occ:
  row_ok vw w xs V J ∧ vw ≤ k ∧ k < w ∧ m < 2 ** 30 ⇒
  row_ok vw w (LUPDATE (smallnum_or (EL k xs) m) k xs) V
    (J ∪ occ_clauses vw [(k,m)])
Proof
  strip_tac>>
  `smallnum_or (EL k xs) m < 2 ** 30` by (
    irule smallnum_or_lt>>
    metis_tac[row_ok_EL])>>
  drule_all row_ok_update_clauses>>
  qmatch_goalsub_abbrev_tac`row_ok _ _ _ _ J1 ⇒ row_ok _ _ _ _ J2`>>
  `J1 = J2` suffices_by simp[]>>
  `∀j. vw + j DIV 30 = k ⇒ (BIT (j MOD 30) (EL k xs) ⇔ j ∈ J)` by (
    rw[]>>
    irule row_ok_clauses>>
    metis_tac[])>>
  simp[Abbr`J1`,Abbr`J2`,EXTENSION,occ_clauses_def]>>
  gen_tac>>
  Cases_on`vw + x DIV 30 = k`>>
  simp[]
QED

Theorem row_ok_var:
  row_ok vw w xs V J ∧ v DIV 30 < vw ⇒
  row_ok vw w
    (LUPDATE (smallnum_or (EL (v DIV 30) xs) (bit_mask v)) (v DIV 30) xs)
    (v INSERT V) J ∧
  (smallnum_and (EL (v DIV 30) xs) (bit_mask v) = 0 ⇔ v ∉ V)
Proof
  strip_tac>>
  `v DIV 30 < w` by (drule row_ok_LENGTH>>simp[])>>
  `smallnum_or (EL (v DIV 30) xs) (bit_mask v) < 2 ** 30` by (
    irule smallnum_or_lt>>
    metis_tac[row_ok_EL,bit_mask_lt])>>
  conj_tac
  >- (
    drule_all row_ok_update_vars>>
    qmatch_goalsub_abbrev_tac`row_ok _ _ _ V1 _ ⇒ row_ok _ _ _ V2 _`>>
    `V1 = V2` suffices_by simp[]>>
    `∀x. x DIV 30 = v DIV 30 ⇒
      (BIT (x MOD 30) (EL (v DIV 30) xs) ⇔ x ∈ V) ∧
      (x MOD 30 = v MOD 30 ⇔ x = v)` by (
      rw[]
      >- (
        qpat_x_assum`_ = v DIV 30` (SUBST_ALL_TAC o SYM)>>
        irule row_ok_vars>>
        metis_tac[])>>
      `x = x DIV 30 * 30 + x MOD 30 ∧ v = v DIV 30 * 30 + v MOD 30` by
        simp[DIVISION]>>
      metis_tac[])>>
    simp[Abbr`V1`,Abbr`V2`,EXTENSION,BIT_bit_mask]>>
    gen_tac>>
    Cases_on`x DIV 30 = v DIV 30`>>
    simp[]
    >- metis_tac[]>>
    metis_tac[])>>
  drule_all row_ok_vars>>
  strip_tac>>
  metis_tac[and_bit_mask]
QED

(* Number i of the variables, bit by bit *)
Theorem row_ok_var_word:
  row_ok vw w xs V J ∧ i < vw ⇒
  (BIT b (EL i xs) ⇔ b < 30 ∧ 30 * i + b ∈ V)
Proof
  strip_tac>>
  Cases_on`b < 30`
  >- (
    `(30 * i + b) DIV 30 = i ∧ (30 * i + b) MOD 30 = b` by
      intLib.ARITH_TAC>>
    drule row_ok_vars>>
    disch_then (qspec_then`30 * i + b` mp_tac)>>
    simp[])>>
  `EL i xs < 2 ** 30` by (
    drule row_ok_LENGTH>>
    strip_tac>>
    irule row_ok_EL>>
    qexistsl_tac [`J`,`V`,`vw`,`w`]>>
    simp[])>>
  metis_tac[lt_exp_BIT,NOT_LESS]
QED

Theorem DIV_MOD_eq:
  x DIV 30 = i ⇔ ∃b. b < 30 ∧ x = 30 * i + b
Proof
  eq_tac>>
  strip_tac
  >- (
    qexists_tac`x MOD 30`>>
    intLib.ARITH_TAC)>>
  intLib.ARITH_TAC
QED

(* Joining the variables of number i of a row *)
Theorem row_ok_join_vars:
  row_ok vw w xs V J ∧ row_ok vw w ys V' J' ∧ i < vw ⇒
  row_ok vw w (LUPDATE (smallnum_or (EL i xs) (EL i ys)) i xs)
    (V ∪ {x | x ∈ V' ∧ x DIV 30 = i}) J ∧
  (smallnum_and (EL i xs) (EL i ys) = 0 ⇔
    DISJOINT V {x | x ∈ V' ∧ x DIV 30 = i})
Proof
  strip_tac>>
  `i < w` by (drule row_ok_LENGTH>>simp[])>>
  conj_tac
  >- (
    `smallnum_or (EL i xs) (EL i ys) < 2 ** 30` by (
      irule smallnum_or_lt>>
      metis_tac[row_ok_EL])>>
    qmatch_goalsub_abbrev_tac`LUPDATE y i xs`>>
    `row_ok vw w (LUPDATE y i xs)
      {x | if x DIV 30 = i then BIT (x MOD 30) y else x ∈ V} J` by
      metis_tac[row_ok_update_vars]>>
    pop_assum mp_tac>>
    qmatch_goalsub_abbrev_tac`row_ok _ _ _ V1 _ ⇒ row_ok _ _ _ V2 _`>>
    `V1 = V2` suffices_by simp[]>>
    simp[Abbr`V1`,Abbr`V2`,Abbr`y`,EXTENSION]>>
    gen_tac>>
    Cases_on`x DIV 30 = i`>>
    gvs[]>>
    metis_tac[row_ok_vars])>>
  `(∀b. BIT b (EL i xs) ⇔ b < 30 ∧ 30 * i + b ∈ V) ∧
   (∀b. BIT b (EL i ys) ⇔ b < 30 ∧ 30 * i + b ∈ V')` by
    metis_tac[row_ok_var_word]>>
  CONV_TAC (LAND_CONV (REWR_CONV eq_BIT))>>
  simp[BIT_ZERO,DISJOINT_ALT,DIV_MOD_eq,PULL_EXISTS]>>
  metis_tac[ADD_COMM]
QED

Theorem row_ok_join_clauses:
  row_ok vw w xs V J ∧ row_ok vw w ys V' J' ∧ vw ≤ i ∧ i < w ⇒
  row_ok vw w (LUPDATE (smallnum_or (EL i xs) (EL i ys)) i xs)
    V (J ∪ {j | j ∈ J' ∧ vw + j DIV 30 = i})
Proof
  strip_tac>>
  `smallnum_or (EL i xs) (EL i ys) < 2 ** 30` by (
    irule smallnum_or_lt>>
    metis_tac[row_ok_EL])>>
  qmatch_goalsub_abbrev_tac`LUPDATE y i xs`>>
  `row_ok vw w (LUPDATE y i xs) V
    {j | if vw + j DIV 30 = i then BIT (j MOD 30) y else j ∈ J}` by
    metis_tac[row_ok_update_clauses]>>
  pop_assum mp_tac>>
  qmatch_goalsub_abbrev_tac`row_ok _ _ _ _ J1 ⇒ row_ok _ _ _ _ J2`>>
  `J1 = J2` suffices_by simp[]>>
  simp[Abbr`J1`,Abbr`J2`,Abbr`y`,EXTENSION]>>
  gen_tac>>
  Cases_on`vw + x DIV 30 = i`>>
  gvs[]>>
  metis_tac[row_ok_clauses]
QED

Theorem row_ok_meet_clauses:
  row_ok vw w xs V J ∧ row_ok vw w ys V' J' ∧ vw ≤ i ∧ i < w ⇒
  row_ok vw w (LUPDATE (smallnum_and (EL i xs) (EL i ys)) i xs)
    V {j | j ∈ J ∧ (vw + j DIV 30 = i ⇒ j ∈ J')}
Proof
  strip_tac>>
  `smallnum_and (EL i xs) (EL i ys) < 2 ** 30` by (
    irule smallnum_and_lt>>
    metis_tac[row_ok_EL])>>
  qmatch_goalsub_abbrev_tac`LUPDATE y i xs`>>
  `row_ok vw w (LUPDATE y i xs) V
    {j | if vw + j DIV 30 = i then BIT (j MOD 30) y else j ∈ J}` by
    metis_tac[row_ok_update_clauses]>>
  pop_assum mp_tac>>
  qmatch_goalsub_abbrev_tac`row_ok _ _ _ _ J1 ⇒ row_ok _ _ _ _ J2`>>
  `J1 = J2` suffices_by simp[]>>
  simp[Abbr`J1`,Abbr`J2`,Abbr`y`,EXTENSION]>>
  gen_tac>>
  Cases_on`vw + x DIV 30 = i`>>
  gvs[]>>
  metis_tac[row_ok_clauses]
QED

(* Two rows have the same variables of number i among those of a mask *)
Theorem row_ok_same_shown:
  row_ok vw w xs V J ∧ row_ok vw w ys V' J' ∧ row_ok vw vw ms X Jx ∧ i < vw ⇒
  (smallnum_and (EL i xs) (EL i ms) = smallnum_and (EL i ys) (EL i ms) ⇔
    ∀x. x DIV 30 = i ∧ x ∈ X ⇒ (x ∈ V ⇔ x ∈ V'))
Proof
  strip_tac>>
  `(∀b. BIT b (EL i xs) ⇔ b < 30 ∧ 30 * i + b ∈ V) ∧
   (∀b. BIT b (EL i ys) ⇔ b < 30 ∧ 30 * i + b ∈ V') ∧
   (∀b. BIT b (EL i ms) ⇔ b < 30 ∧ 30 * i + b ∈ X)` by
    metis_tac[row_ok_var_word]>>
  CONV_TAC (LAND_CONV (REWR_CONV eq_BIT))>>
  simp[DIV_MOD_eq,PULL_EXISTS]>>
  metis_tac[ADD_COMM]
QED

(***
  The checks on literals and rows
 ***)

Theorem get_bit_row:
  row_ok vw w xs V J ∧ x DIV 30 < vw ⇒
  (get_bit (Vector xs) x ⇔ x ∈ V)
Proof
  strip_tac>>
  drule_all row_ok_vars>>
  simp[get_bit_def,sub_def,and_bit_mask]
QED

Theorem opposite_mono:
  opposite X ls ls' ∧ set ls ⊆ set ks ∧ set ls' ⊆ set ks' ⇒
  opposite X ks ks'
Proof
  rw[opposite_def,SUBSET_DEF]>>
  metis_tac[]
QED

Theorem lits_clash_opposite:
  ∀xm ls ls'.
  (∀l. MEM l ls ∧ get_bit xm (var_lit l) ⇒ var_lit l ∈ X) ∧
  lits_clash xm ls ls' ⇒
  opposite X ls ls'
Proof
  ho_match_mp_tac lits_clash_ind>>
  simp[lits_clash_def]>>
  rpt gen_tac>>
  strip_tac>>
  strip_tac>>
  pop_assum mp_tac>>
  IF_CASES_TAC
  >- (
    strip_tac>>
    irule opposite_mono>>
    qexistsl_tac [`ls`,`l'::ls'`]>>
    simp[SUBSET_DEF]>>
    metis_tac[])>>
  IF_CASES_TAC
  >- (
    strip_tac>>
    irule opposite_mono>>
    qexistsl_tac [`l::ls`,`ls'`]>>
    simp[SUBSET_DEF]>>
    metis_tac[])>>
  strip_tac
  >- (
    simp[opposite_def]>>
    `var_lit l = var_lit l'` by simp[]>>
    metis_tac[])>>
  irule opposite_mono>>
  qexistsl_tac [`ls`,`ls'`]>>
  simp[SUBSET_DEF]>>
  metis_tac[]
QED

Theorem arcs_clash_opposite:
  ∀arcs.
  (∀ls c l. MEM (ls,c) arcs ∧ MEM l ls ∧ get_bit xm (var_lit l) ⇒
    var_lit l ∈ X) ∧
  arcs_clash xm arcs ⇒
  all_opposite X arcs
Proof
  Induct
  >- simp[all_opposite_def]>>
  simp[FORALL_PROD,arcs_clash_def,all_opposite_def]>>
  rw[]
  >- (
    `∀arcs'. clash_all xm p_1 arcs' ⇒
      EVERY (λ(ls',c'). opposite X p_1 ls') arcs'` by (
      Induct>>
      simp[FORALL_PROD,clash_all_def]>>
      rw[]>>
      irule lits_clash_opposite>>
      metis_tac[])>>
    metis_tac[])>>
  first_x_assum irule>>
  metis_tac[]
QED

Theorem exp2_EXP:
  ∀k. exp2 k = 2 ** k
Proof
  recInduct exp2_ind>>
  rw[]>>
  simp[Once exp2_def]>>
  Cases_on`k < 30`>>
  simp[bit_mask_EXP]>>
  fs[]>>
  rewrite_tac[GSYM EXP_EXP_MULT,GSYM EXP]>>
  IF_CASES_TAC>>
  AP_TERM_TAC>>
  intLib.ARITH_TAC
QED

Theorem double_times_EXP:
  double_times n k = n * 2 ** k
Proof
  rw[double_times_def,exp2_EXP]
QED

Theorem num_shown_add[local]:
  ∀vs k m. num_shown xm vs (k + m) = k + num_shown xm vs m
Proof
  Induct>>
  rw[num_shown_def]>>
  first_x_assum (qspecl_then [`k`,`m + 1`] mp_tac)>>
  simp[]
QED

Theorem num_missing_add[local]:
  ∀x k m. num_missing xm row x (k + m) = k + num_missing xm row x m
Proof
  Induct>>
  ONCE_REWRITE_TAC[num_missing_def]>>
  rw[]>>
  first_x_assum (qspecl_then [`k`,`m + 1`] mp_tac)>>
  simp[]
QED

Theorem double_shown_FOLDR:
  ∀vs n.
  (∀v. MEM v vs ⇒ (get_bit xm v ⇔ v ∈ X)) ⇒
  double_shown xm vs n =
  n * FOLDR (λv m. (if v ∈ X then 2 else 1) * m) 1 vs
Proof
  simp[double_shown_def,double_times_EXP]>>
  Induct>>
  rw[num_shown_def]>>
  qspecl_then [`vs`,`1`,`0`] mp_tac num_shown_add>>
  simp[EXP_ADD]
QED

Theorem double_missing_SUC[local]:
  double_missing xm row (SUC x) n =
  double_missing xm row x
    (if get_bit xm (SUC x) ∧ ¬get_bit row (SUC x) then 2 * n else n)
Proof
  simp[double_missing_def,double_times_EXP,Once num_missing_def]>>
  rw[]>>
  qspecl_then [`x`,`1`,`0`] mp_tac num_missing_add>>
  simp[EXP_ADD]
QED

Theorem double_missing_part_ok:
  ∀x V n.
  part_ok X holds P V J n ∧
  (∀y. 1 ≤ y ∧ y ≤ x ⇒
    (get_bit xm y ⇔ y ∈ X) ∧ (get_bit row y ⇔ y ∈ V)) ⇒
  part_ok X holds P (V ∪ {y | 1 ≤ y ∧ y ≤ x}) J (double_missing xm row x n)
Proof
  Induct
  >- (
    rw[]>>
    `V ∪ {y | 1 ≤ y ∧ y = 0} = V` by rw[EXTENSION]>>
    simp[double_missing_def,double_times_EXP,Once num_missing_def])>>
  rpt gen_tac>>
  strip_tac>>
  simp[double_missing_SUC]>>
  qmatch_goalsub_abbrev_tac`double_missing xm row x n1`>>
  `part_ok X holds P (SUC x INSERT V) J n1` by (
    simp_tac bool_ss [Abbr`n1`]>>
    irule part_ok_add_var>>
    first_assum ACCEPT_TAC)>>
  first_x_assum (qspecl_then [`SUC x INSERT V`,`n1`] mp_tac)>>
  impl_tac
  >- (rw[]>>gvs[])>>
  `(SUC x INSERT V) ∪ {y | 1 ≤ y ∧ y ≤ x} = V ∪ {y | 1 ≤ y ∧ y ≤ SUC x}` by (
    simp[EXTENSION]>>
    qx_gen_tac`y`>>
    Cases_on`y ∈ V`>>
    simp[])>>
  simp[]
QED

Theorem all_set_BIT:
  ∀row w k j.
  all_set row w k ∧ j < k ⇒
  BIT (j MOD 30) (sub row (w + j DIV 30))
Proof
  ho_match_mp_tac all_set_ind>>
  rpt strip_tac>>
  qpat_x_assum`all_set _ _ _` mp_tac>>
  Cases_on`k < 30`>>
  simp[Once all_set_def]
  >- (
    `BIT j (bit_mask k - 1)` by
      simp[bit_mask_EXP,BIT_EXP_SUB1]>>
    strip_tac>>
    `BIT j (smallnum_and (bit_mask k - 1) (sub row w))` by metis_tac[]>>
    `j DIV 30 = 0 ∧ j MOD 30 = j` by simp[LESS_DIV_EQ_ZERO]>>
    fs[])>>
  strip_tac>>
  Cases_on`j < 30`
  >- (
    `j DIV 30 = 0 ∧ j MOD 30 = j` by simp[LESS_DIV_EQ_ZERO]>>
    simp[BIT_all_ones])>>
  `(j - 30) MOD 30 = j MOD 30 ∧ j DIV 30 = (j - 30) DIV 30 + 1` by
    intLib.ARITH_TAC>>
  qpat_x_assum`_ ⇒ _` mp_tac>>
  simp[]>>
  disch_then (qspec_then`j-30` mp_tac)>>
  simp[]
QED

(***
  The index of the clauses
 ***)

(* The occurrences occs of literal l in the clauses cs *)
Definition occs_ok_def:
  occs_ok vw w cs l occs ⇔
  EVERY (λ(k,m). vw ≤ k ∧ k < w ∧ m < 2 ** 30) occs ∧
  ∀j. j ∈ occ_clauses vw occs ⇒ j < LENGTH cs ∧ MEM (to_ilit l) (EL j cs)
End

Theorem occ_clauses_NIL:
  occ_clauses vw [] = {}
Proof
  simp[occ_clauses_def]
QED

Theorem occ_clauses_CONS:
  occ_clauses vw (x::occs) = occ_clauses vw [x] ∪ occ_clauses vw occs
Proof
  rw[occ_clauses_def,EXTENSION]>>
  metis_tac[]
QED

Theorem occ_clauses_bit_mask:
  occ_clauses vw [(vw + j DIV 30,bit_mask j)] = {j}
Proof
  rw[occ_clauses_def,EXTENSION,BIT_bit_mask]>>
  intLib.ARITH_TAC
QED

Theorem occ_clauses_or:
  occ_clauses vw [(k,smallnum_or m m')] =
  occ_clauses vw [(k,m)] ∪ occ_clauses vw [(k,m')]
Proof
  rw[occ_clauses_def,EXTENSION]>>
  metis_tac[]
QED

Theorem occ_clauses_add_occ:
  occ_clauses vw (add_occ (vw + j DIV 30) (bit_mask j) occs) =
  j INSERT occ_clauses vw occs
Proof
  Cases_on`occs`
  >- simp[add_occ_def,occ_clauses_bit_mask,occ_clauses_NIL]>>
  Cases_on`h`>>
  rename1`(k,m)::rest`>>
  simp[add_occ_def]>>
  IF_CASES_TAC
  >- (
    once_rewrite_tac[occ_clauses_CONS]>>
    gvs[occ_clauses_or,occ_clauses_bit_mask]>>
    simp[EXTENSION]>>
    metis_tac[])>>
  CONV_TAC (LAND_CONV (REWR_CONV occ_clauses_CONS))>>
  simp[occ_clauses_bit_mask,INSERT_UNION_EQ]
QED

Theorem occs_ok_add_occ:
  occs_ok vw w cs l occs ∧ j < LENGTH cs ∧ MEM (to_ilit l) (EL j cs) ∧
  vw + j DIV 30 < w ⇒
  occs_ok vw w cs l (add_occ (vw + j DIV 30) (bit_mask j) occs)
Proof
  rewrite_tac[occs_ok_def,occ_clauses_add_occ]>>
  strip_tac>>
  reverse conj_tac
  >- (
    rw[]>>
    simp[])>>
  `bit_mask j < 2 ** 30` by simp_tac bool_ss [bit_mask_lt]>>
  Cases_on`occs`
  >- fs[add_occ_def]>>
  Cases_on`h`>>
  rename1`(k,m)::rest`>>
  qpat_x_assum`EVERY _ _` mp_tac>>
  simp_tac (srw_ss()) [add_occ_def]>>
  strip_tac>>
  IF_CASES_TAC>>
  fs[]>>
  qspecl_then [`bit_mask j`,`m`,`30`] mp_tac
    (Q.GENL [`y`,`x`,`k`] smallnum_or_lt)>>
  simp[]
QED

Theorem is_taut_satisfied:
  is_taut c ∧ ¬MEM 0 c ⇒ satisfies_cclause w c
Proof
  rw[is_taut_def,EXISTS_MEM,satisfies_cclause_def]>>
  `l ≠ 0` by metis_tac[]>>
  metis_tac[satisfies_ilit_neg]
QED

Theorem drop_tauts_thm:
  ∀cs.
  EVERY (λc. ¬MEM 0 (toList c)) cs ⇒
  (EVERY (satisfies_vcclause w) cs ⇔
   EVERY (satisfies_cclause w) (drop_tauts cs))
Proof
  Induct>>
  rw[drop_tauts_def,satisfies_vcclause_def]>>
  gvs[satisfies_vcclause_def]>>
  metis_tac[is_taut_satisfied]
QED

(* Clause j of cs holds *)
Definition clause_holds_def:
  clause_holds cs j w ⇔ satisfies_cclause w (EL j cs)
End

Theorem occs_ok_holds:
  occs_ok vw w cs l occs ∧ var_lit l ≠ 0 ∧
  j ∈ occ_clauses vw occs ∧ satisfies_lit v l ⇒
  clause_holds cs j v
Proof
  rw[occs_ok_def,clause_holds_def,satisfies_cclause_def]>>
  first_x_assum drule>>
  rw[]>>
  first_x_assum (irule_at Any)>>
  simp[satisfies_ilit_to_ilit]
QED

(*** The occurrences of all literals ***)

(* ps has the occurrences of the literals Pos x, qs those of Neg x *)
Definition occ_index_def:
  occ_index vw w cs nv ps qs ⇔
  LENGTH ps = nv + 1 ∧ LENGTH qs = nv + 1 ∧
  ∀x. x ≤ nv ⇒
    occs_ok vw w cs (Pos x) (EL x ps) ∧ occs_ok vw w cs (Neg x) (EL x qs)
End

Theorem occ_index_update_pos:
  occ_index vw w cs nv ps qs ∧ occs_ok vw w cs (Pos x) os ⇒
  occ_index vw w cs nv (LUPDATE os x ps) qs
Proof
  rw[occ_index_def,EL_LUPDATE]>>
  rw[]
QED

Theorem occ_index_update_neg:
  occ_index vw w cs nv ps qs ∧ occs_ok vw w cs (Neg x) os ⇒
  occ_index vw w cs nv ps (LUPDATE os x qs)
Proof
  rw[occ_index_def,EL_LUPDATE]>>
  rw[]
QED

Definition occ_of_def:
  (occ_of ps qs (Pos x) = EL x ps) ∧
  (occ_of ps qs (Neg x) = EL x qs)
End

(* The clauses with literal l *)
Definition lit_clauses_def:
  lit_clauses vw ps qs l = occ_clauses vw (occ_of ps qs l)
End

Theorem occ_index_occ_of:
  occ_index vw w cs nv ps qs ∧ var_lit l ≤ nv ⇒
  occs_ok vw w cs l (occ_of ps qs l)
Proof
  Cases_on`l`>>
  rw[occ_index_def,occ_of_def]
QED

Theorem lit_clauses_holds:
  occ_index vw w cs nv ps qs ∧ var_lit l ≤ nv ∧ var_lit l ≠ 0 ∧
  j ∈ lit_clauses vw ps qs l ∧ satisfies_lit v l ⇒
  clause_holds cs j v
Proof
  metis_tac[occs_ok_holds,occ_index_occ_of,lit_clauses_def]
QED

(***
  The rows of the nodes. vals has a row and a count for every node, or an
  empty row
 ***)

Definition child_row_def:
  child_row vals c = toList (FST (EL c vals))
End

Definition child_vars_def:
  child_vars vw vals c = row_vars vw (child_row vals c)
End

Definition child_clauses_def:
  child_clauses vw vals c = row_clauses vw (child_row vals c)
End

Definition child_count_def:
  child_count vals c = SND (EL c vals)
End

(* What the row and the count for a conjunction of the children ls, the
  literals us and the free variables fs say when they pass the checks *)
Definition and_row_ok_def:
  and_row_ok vw w vals ps qs X cs us fs V J n ⇔
  EVERY (λc. LENGTH (child_row vals c) = w) cs ∧
  all_disjoint
    (MAP (child_vars vw vals) cs ++ MAP (λl. {var_lit l}) us ++
     MAP (λv. {v}) fs) ∧
  V =
    BIGUNION (set (MAP (child_vars vw vals) cs)) ∪ set (MAP var_lit us) ∪
    set fs ∧
  J =
    BIGUNION (set (MAP (child_clauses vw vals) cs)) ∪
    BIGUNION (set (MAP (lit_clauses vw ps qs) us)) ∧
  n =
    FOLDR (λc m. child_count vals c * m) 1 cs *
    FOLDR (λv m. (if v ∈ X then 2 else 1) * m) 1 fs
End

(* The rows and counts are right for the nodes of ns *)
Definition vals_ok_def:
  vals_ok X cs vw w vals ns ⇔
  LENGTH ns ≤ LENGTH vals ∧
  ∀c. c < LENGTH vals ∧ LENGTH (child_row vals c) = w ⇒
    c < LENGTH ns ∧
    row_ok vw w (child_row vals c) (vars ns c) (child_clauses vw vals c) ∧
    part_ok X (clause_holds cs) (λw. sat w ns c) (vars ns c)
      (child_clauses vw vals c) (child_count vals c) ∧
    ddnnf X ns c
End

(* The rows of vals are well formed *)
Definition rows_ok_def:
  rows_ok vw w vals ⇔
  ∀c. c < LENGTH vals ∧ LENGTH (child_row vals c) = w ⇒
    row_ok vw w (child_row vals c) (child_vars vw vals c)
      (child_clauses vw vals c)
End

Theorem vals_ok_rows_ok:
  vals_ok X cs vw w vals ns ⇒ rows_ok vw w vals
Proof
  rw[vals_ok_def,rows_ok_def]>>
  first_x_assum drule>>
  rw[child_vars_def,child_clauses_def]>>
  fs[row_ok_def]
QED

Theorem vals_ok_child_vars:
  vals_ok X cs vw w vals ns ∧ c < LENGTH vals ∧
  LENGTH (child_row vals c) = w ⇒
  child_vars vw vals c = vars ns c
Proof
  rw[vals_ok_def]>>
  first_x_assum drule>>
  rw[child_vars_def]>>
  fs[row_ok_def]
QED

(* The literals of a node are in range *)
Definition lits_ok_def:
  lits_ok nv ls ⇔ EVERY (λl. var_lit l ≠ 0 ∧ var_lit l ≤ nv) ls
End

Theorem and_row_ok_And:
  and_row_ok vw w vals ps qs X ds us fs V J n ∧
  vals_ok X cs vw w vals ns ∧ occ_index vw w cs nv ps qs ∧
  EVERY (λc. c < LENGTH vals) ds ∧ lits_ok nv us ⇒
  decomposable_node ns (And ds us fs) ∧
  V = node_vars (vars ns) (And ds us fs) ∧
  part_ok X (clause_holds cs)
    (λw. node_val (bool_alg w) (sat w ns) (And ds us fs)) V J n
Proof
  strip_tac>>
  fs[and_row_ok_def]>>
  `MAP (child_vars vw vals) ds = MAP (vars ns) ds` by (
    rw[MAP_EQ_f]>>
    fs[EVERY_MEM]>>
    metis_tac[vals_ok_child_vars])>>
  `decomposable_node ns (And ds us fs)` by gvs[decomposable_node_def]>>
  `V = node_vars (vars ns) (And ds us fs)` by
    gvs[node_vars_def,ETA_AX]>>
  `part_ok X (clause_holds cs)
    (λw. node_val (bool_alg w) (sat w ns) (And ds us fs))
    (node_vars (vars ns) (And ds us fs))
    (BIGUNION (set (MAP (child_clauses vw vals) ds)) ∪
      BIGUNION (set (MAP (lit_clauses vw ps qs) us)))
    (FOLDR (λc m. child_count vals c * m) 1 ds *
      FOLDR (λv m. (if v ∈ X then 2 else 1) * m) 1 fs)` by (
    irule part_ok_And>>
    rw[]
    >- (
      fs[lits_ok_def,EVERY_MEM]>>
      metis_tac[lit_clauses_holds])>>
    fs[vals_ok_def,EVERY_MEM])>>
  gvs[]
QED

Definition arc_row_vars_def:
  arc_row_vars vw vals (ls,c) = child_vars vw vals c ∪ set (MAP var_lit ls)
End

Definition arc_row_clauses_def:
  arc_row_clauses vw vals ps qs (ls,c) =
  child_clauses vw vals c ∪ BIGUNION (set (MAP (lit_clauses vw ps qs) ls))
End

(* The same for the arcs of a disjunction: every arc passes the checks and
  has the shown variables V *)
Definition arcs_row_ok_def:
  arcs_row_ok vw w vals ps qs X V arcs ⇔
  EVERY (λ(ls,c).
    and_row_ok vw w vals ps qs X [c] ls []
      (arc_row_vars vw vals (ls,c)) (arc_row_clauses vw vals ps qs (ls,c))
      (child_count vals c) ∧
    arc_row_vars vw vals (ls,c) ∩ X = V) arcs
End

Theorem and_row_ok_arc:
  and_row_ok vw w vals ps qs X [c] ls [] V J n ⇒
  V = arc_row_vars vw vals (ls,c) ∧
  J = arc_row_clauses vw vals ps qs (ls,c) ∧
  n = child_count vals c
Proof
  rw[and_row_ok_def,arc_row_vars_def,arc_row_clauses_def]
QED

Theorem arcs_row_ok_Or:
  arcs_row_ok vw w vals ps qs X V arcs ∧ arcs ≠ [] ∧
  all_opposite X arcs ∧
  vals_ok X cs vw w vals ns ∧ occ_index vw w cs nv ps qs ∧
  EVERY (λ(ls,c). c < LENGTH vals ∧ lits_ok nv ls) arcs ⇒
  decomposable_node ns (Or arcs) ∧ deterministic_node X ns (Or arcs) ∧
  BIGUNION (set (MAP (arc_row_vars vw vals) arcs)) =
    node_vars (vars ns) (Or arcs) ∧
  part_ok X (clause_holds cs)
    (λw. node_val (bool_alg w) (sat w ns) (Or arcs))
    (node_vars (vars ns) (Or arcs))
    (BIGINTER (set (MAP (arc_row_clauses vw vals ps qs) arcs)))
    (SUM (MAP (child_count vals o SND) arcs))
Proof
  strip_tac>>
  `∀ls c. MEM (ls,c) arcs ⇒
    decomposable_node ns (And [c] ls []) ∧
    arc_row_vars vw vals (ls,c) = arc_vars (vars ns) (ls,c) ∧
    part_ok X (clause_holds cs)
      (λw. arc_val (bool_alg w) (sat w ns) (ls,c))
      (arc_vars (vars ns) (ls,c)) (arc_row_clauses vw vals ps qs (ls,c))
      (child_count vals c)` by (
        rpt gen_tac>>
        strip_tac>>
        fs[arcs_row_ok_def,EVERY_MEM]>>
        rpt (first_x_assum drule)>>
        simp[]>>
        rpt strip_tac>>
        drule and_row_ok_And>>
        rpt (disch_then drule)>>
        simp[arc_And,ETA_AX]>>
        strip_tac>>
        gvs[])>>
  `∀a. MEM a arcs ⇒
    arc_row_vars vw vals a = arc_vars (vars ns) a ∧
    part_ok X (clause_holds cs) (λw. arc_val (bool_alg w) (sat w ns) a)
      (arc_vars (vars ns) a) (arc_row_clauses vw vals ps qs a)
      ((child_count vals o SND) a) ∧
    arc_vars (vars ns) a ∩ X = V` by (
      namedCases ["ls c"]>>
      strip_tac>>
      first_x_assum drule>>
      fs[arcs_row_ok_def,EVERY_MEM]>>
      res_tac>>
      fs[]>>
      rw[]>>
      gvs[])>>
  `MAP (arc_row_vars vw vals) arcs = MAP (arc_vars (vars ns)) arcs` by
    simp[MAP_EQ_f]>>
  `∀a. MEM a arcs ⇒
    part_ok X (clause_holds cs) (λw. arc_val (bool_alg w) (sat w ns) a)
      (arc_vars (vars ns) a) (arc_row_clauses vw vals ps qs a)
      ((child_count vals o SND) a) ∧
    arc_vars (vars ns) a ∩ X = V` by simp[]>>
  drule_all part_ok_Or>>
  simp[decomposable_arcs,node_vars_def]>>
  metis_tac[]
QED

(* What the row xs and the count n say about a node that passes the checks *)
Definition node_row_ok_def:
  node_row_ok vw w vals ps qs X nd xs n ⇔
  ∃V J.
    row_ok vw w xs V J ∧
    case nd of
      And cs us fs => and_row_ok vw w vals ps qs X cs us fs V J n
    | Or arcs =>
      if arcs = [] then V = {} ∧ J = {j | vw + j DIV 30 < w} ∧ n = 0
      else
        all_opposite X arcs ∧
        (∃S. arcs_row_ok vw w vals ps qs X S arcs) ∧
        V = BIGUNION (set (MAP (arc_row_vars vw vals) arcs)) ∧
        J = BIGINTER (set (MAP (arc_row_clauses vw vals ps qs) arcs)) ∧
        n = SUM (MAP (child_count vals o SND) arcs)
End

(* The children of node i come before it and its literals are in range *)
Definition node_ok_def:
  (node_ok nv i (And cs us fs) ⇔
    EVERY (λc. c < i) cs ∧ lits_ok nv us ∧ EVERY (λf. f ≠ 0 ∧ f ≤ nv) fs) ∧
  (node_ok nv i (Or arcs) ⇔ EVERY (λ(ls,c). c < i ∧ lits_ok nv ls) arcs)
End

Theorem part_ok_clauses_SUBSET:
  part_ok X holds P V J n ∧ J' ⊆ J ⇒ part_ok X holds P V J' n
Proof
  rw[part_ok_def,SUBSET_DEF]>>
  metis_tac[]
QED

Theorem node_row_ok_node:
  node_row_ok vw w vals ps qs X nd xs n ∧
  vals_ok X cs vw w vals ns ∧ occ_index vw w cs nv ps qs ∧
  node_ok nv (LENGTH ns) nd ⇒
  ∃J.
    row_ok vw w xs (node_vars (vars ns) nd) J ∧
    part_ok X (clause_holds cs) (λw. node_val (bool_alg w) (sat w ns) nd)
      (node_vars (vars ns) nd) J n ∧
    decomposable_node ns nd ∧ deterministic_node X ns nd ∧
    EVERY (ddnnf X ns) (children nd)
Proof
  strip_tac>>
  `LENGTH ns ≤ LENGTH vals` by fs[vals_ok_def]>>
  fs[node_row_ok_def]>>
  Cases_on`nd`
  >- (
    rename1`And ds us fs`>>
    fs[node_ok_def]>>
    drule and_row_ok_And>>
    rpt (disch_then drule)>>
    impl_tac
    >- (
      fs[EVERY_MEM]>>
      rw[]>>
      res_tac>>
      simp[])>>
    rw[]>>
    first_assum (irule_at Any)>>
    simp[deterministic_node_def]>>
    fs[EVERY_MEM,and_row_ok_def,vals_ok_def]>>
    rw[]>>
    res_tac>>
    fs[])>>
  rename1`Or arcs`>>
  Cases_on`arcs = []`
  >- (
    gvs[node_vars_def,decomposable_node_def,deterministic_node_def,
      all_disjoint_CONS]>>
    first_assum (irule_at Any)>>
    simp[sat_node]>>
    irule part_ok_clauses_SUBSET>>
    irule_at Any part_ok_F>>
    simp[])>>
  gvs[]>>
  drule arcs_row_ok_Or>>
  rpt (disch_then drule)>>
  impl_tac
  >- (
    fs[EVERY_MEM,node_ok_def,FORALL_PROD]>>
    rw[]>>
    res_tac>>
    simp[])>>
  rw[]>>
  first_assum (irule_at Any)>>
  gvs[]>>
  fs[EVERY_MEM,FORALL_PROD,arcs_row_ok_def,and_row_ok_def,vals_ok_def,
    node_ok_def,MEM_MAP]>>
  rw[]>>
  rename1`SND a`>>
  Cases_on`a`>>
  fs[]>>
  res_tac>>
  fs[]
QED

Theorem ddnnf_CONS:
  ddnnf X ((i,nd)::ns) r ⇔
  if i = r then
    decomposable_node ns nd ∧ deterministic_node X ns nd ∧
    EVERY (ddnnf X ns) (children nd)
  else ddnnf X ns r
Proof
  rw[ddnnf_def,decomposable_def,deterministic_def,every_node_def,EVERY_MEM]>>
  metis_tac[]
QED

(* A node without a row *)
Theorem vals_ok_skip:
  vals_ok X cs vw w vals ns ∧ LENGTH ns < LENGTH vals ⇒
  vals_ok X cs vw w vals ((LENGTH ns,nd)::ns)
Proof
  rw[vals_ok_def]>>
  first_x_assum drule>>
  simp[]>>
  strip_tac>>
  simp[vars_def,sat_CONS,ddnnf_CONS]
QED

Theorem vals_ok_store:
  vals_ok X cs vw w vals ns ∧ c < LENGTH ns ∧
  row_ok vw w xs (vars ns c) J ∧
  part_ok X (clause_holds cs) (λw. sat w ns c) (vars ns c) J n ∧
  ddnnf X ns c ⇒
  vals_ok X cs vw w (LUPDATE (Vector xs,n) c vals) ns
Proof
  strip_tac>>
  `row_clauses vw xs = J` by fs[row_ok_def]>>
  fs[vals_ok_def]>>
  qx_gen_tac`d`>>
  strip_tac>>
  Cases_on`d = c`
  >- (
    gvs[child_clauses_def,child_row_def,child_count_def,EL_LUPDATE,
      toList_thm])>>
  `child_row (LUPDATE (Vector xs,n) c vals) d = child_row vals d ∧
   child_count (LUPDATE (Vector xs,n) c vals) d = child_count vals d ∧
   child_clauses vw (LUPDATE (Vector xs,n) c vals) d =
     child_clauses vw vals d` by
    simp[child_clauses_def,child_row_def,child_count_def,EL_LUPDATE]>>
  fs[]
QED

Theorem vals_ok_drop:
  vals_ok X cs vw w vals ns ∧ 0 < w ⇒
  vals_ok X cs vw w (LUPDATE (Vector [],n) c vals) ns
Proof
  strip_tac>>
  fs[vals_ok_def]>>
  qx_gen_tac`d`>>
  strip_tac>>
  Cases_on`d = c`
  >- gvs[child_row_def,EL_LUPDATE,toList_thm]>>
  `child_row (LUPDATE (Vector [],n) c vals) d = child_row vals d ∧
   child_count (LUPDATE (Vector [],n) c vals) d = child_count vals d ∧
   child_clauses vw (LUPDATE (Vector [],n) c vals) d =
     child_clauses vw vals d` by
    simp[child_clauses_def,child_row_def,child_count_def,EL_LUPDATE]>>
  fs[]
QED

Theorem vals_ok_grow:
  vals_ok X cs vw w vals ns ∧ 0 < w ⇒
  vals_ok X cs vw w (vals ++ REPLICATE k (Vector [],n)) ns
Proof
  strip_tac>>
  fs[vals_ok_def]>>
  qx_gen_tac`c`>>
  strip_tac>>
  reverse (Cases_on`c < LENGTH vals`)
  >- gvs[child_row_def,EL_APPEND2,EL_REPLICATE,toList_thm]>>
  `child_row (vals ++ REPLICATE k (Vector [],n)) c = child_row vals c ∧
   child_count (vals ++ REPLICATE k (Vector [],n)) c = child_count vals c ∧
   child_clauses vw (vals ++ REPLICATE k (Vector [],n)) c =
     child_clauses vw vals c` by
    simp[child_clauses_def,child_row_def,child_count_def,EL_APPEND1]>>
  fs[]
QED

(* Node LENGTH ns with row xs and count n, in an array that grows if needed *)
Theorem vals_ok_resize:
  node_row_ok vw w vals ps qs X nd xs n ∧
  vals_ok X cs vw w vals ns ∧ occ_index vw w cs nv ps qs ∧
  node_ok nv (LENGTH ns) nd ∧ 0 < w ⇒
  vals_ok X cs vw w
    (update_resize vals (Vector [],0) (Vector xs,n) (LENGTH ns))
    ((LENGTH ns,nd)::ns)
Proof
  strip_tac>>
  drule_all node_row_ok_node>>
  strip_tac>>
  rw[update_resize_def]>>
  irule vals_ok_store>>
  simp[vals_ok_skip,vals_ok_grow,vars_def,sat_CONS,ddnnf_CONS,ETA_AX]>>
  metis_tac[]
QED

(***
  The root
 ***)

Definition nodes_ok_def:
  (nodes_ok nv [] ⇔ T) ∧
  (nodes_ok nv ((i,nd)::ns) ⇔
    i = LENGTH ns ∧ node_ok nv i nd ∧ nodes_ok nv ns)
End

Theorem nodes_ok_append:
  ∀l. nodes_ok nv (l ++ ns) ⇒ nodes_ok nv ns
Proof
  Induct>>
  simp[FORALL_PROD,nodes_ok_def]
QED

(* The last checks on the row of the root r, where X is the set of the shown
  variables *)
Theorem root_ok:
  vals_ok X cs vw w vals ns ∧ r < LENGTH vals ∧
  child_row vals r = xs ∧ LENGTH xs = w ∧
  all_set (Vector xs) vw (LENGTH cs) ∧
  w = vw + (LENGTH cs + 29) DIV 30 ∧ nv DIV 30 < vw ∧
  row_ok vw vw ms X Jx ∧ X ⊆ count (nv + 1) ∧ 0 ∉ X ⇒
  r < LENGTH ns ∧ ddnnf X ns r ∧
  (∀a. sat a ns r ⇒ EVERY (satisfies_cclause a) cs) ∧
  double_missing (Vector ms) (Vector xs) nv (child_count vals r) =
    CARD (models X {a | sat a ns r})
Proof
  strip_tac>>
  `r < LENGTH ns ∧ ddnnf X ns r ∧
    row_ok vw w xs (vars ns r) (child_clauses vw vals r) ∧
    part_ok X (clause_holds cs) (λa. sat a ns r) (vars ns r)
      (child_clauses vw vals r) (child_count vals r)` by (
    fs[vals_ok_def]>>
    first_x_assum (qspec_then `r` mp_tac)>>
    simp[])>>
  simp[]>>
  conj_tac
  >- (
    rw[EVERY_EL]>>
    rename1`j < LENGTH cs`>>
    `j ∈ child_clauses vw vals r` by (
      drule_all all_set_BIT>>
      `j DIV 30 < (LENGTH cs + 29) DIV 30` by intLib.ARITH_TAC>>
      simp[child_clauses_def,row_clauses_def,sub_def])>>
    fs[part_ok_def,clause_holds_def])>>
  `∀y. 1 ≤ y ∧ y ≤ nv ⇒
    (get_bit (Vector ms) y ⇔ y ∈ X) ∧
    (get_bit (Vector xs) y ⇔ y ∈ vars ns r)` by (
    ntac 2 strip_tac>>
    `y DIV 30 < vw` by (
      irule LESS_EQ_LESS_TRANS>>
      first_assum (irule_at Any)>>
      simp[DIV_LE_MONOTONE])>>
    metis_tac[get_bit_row])>>
  drule_all double_missing_part_ok>>
  `(vars ns r ∪ {y | 1 ≤ y ∧ y ≤ nv}) ∩ X = X` by (
    `X ⊆ {y | 1 ≤ y ∧ y ≤ nv}` by (
      fs[SUBSET_DEF]>>
      rw[]>>
      res_tac>>
      Cases_on`x = 0`>>
      fs[])>>
    simp[SET_EQ_SUBSET,SUBSET_DEF]>>
    fs[SUBSET_DEF])>>
  simp[part_ok_def]
QED

(***
  The start of a pass
 ***)

Theorem vals_ok_start:
  occ_index vw w cs nv ps qs ∧ 0 < w ∧ vw ≤ w ∧ 2 ≤ n ⇒
  vals_ok X cs vw w
    (LUPDATE (Vector (REPLICATE vw 0 ++ REPLICATE (w - vw) all_ones),0) 0
      (LUPDATE (Vector (REPLICATE w 0),1) 1 (REPLICATE n (Vector [],0))))
    [(1, And [] [] []); (0, Or [])]
Proof
  strip_tac>>
  qabbrev_tac`vs = REPLICATE n (Vector ([]:num list),0n)`>>
  `vals_ok X cs vw w vs []` by (
    simp[vals_ok_def,Abbr`vs`,child_row_def]>>
    qx_gen_tac`c`>>
    Cases_on`c < n`>>
    simp[EL_REPLICATE,toList_thm])>>
  qabbrev_tac`ones = REPLICATE vw 0 ++ REPLICATE (w - vw) all_ones`>>
  `vals_ok X cs vw w
    (update_resize vs (Vector [],0) (Vector ones,0)
      (LENGTH ([]:(num # num node) list)))
    [(LENGTH ([]:(num # num node) list),Or [])]` by (
    irule vals_ok_resize>>
    simp[node_ok_def]>>
    first_assum (irule_at Any)>>
    simp[node_row_ok_def,Abbr`ones`,row_ok_ones])>>
  `LENGTH vs = n` by simp[Abbr`vs`]>>
  `vals_ok X cs vw w
    (update_resize (LUPDATE (Vector ones,0) 0 vs) (Vector [],0)
      (Vector (REPLICATE w 0),1) (LENGTH [(0n,Or [] :num node)]))
    [(LENGTH [(0n,Or [] :num node)],And [] [] []); (0,Or [])]` by (
    irule vals_ok_resize>>
    gvs[node_ok_def,lits_ok_def,update_resize_def]>>
    first_assum (irule_at Any)>>
    simp[node_row_ok_def,and_row_ok_def,row_ok_zeros,all_disjoint_CONS])>>
  gvs[update_resize_def]>>
  metis_tac[LUPDATE_commutes,DECIDE``0n ≠ 1``]
QED

Theorem drop_tauts_EVERY:
  ∀cs. EVERY (λc. P (toList c)) cs ⇒ EVERY P (drop_tauts cs)
Proof
  Induct>>
  rw[drop_tauts_def]
QED

Theorem occ_index_start:
  occ_index vw w cs nv (REPLICATE (nv + 1) []) (REPLICATE (nv + 1) [])
Proof
  rw[occ_index_def]>>
  simp[EL_REPLICATE,occs_ok_def,occ_clauses_def]
QED

(***
  The steps of a proof
 ***)

(* The variable of node i in the clauses of a proof. The variables of the
  formula are 1..nv, and i ≥ 2. *)
Definition node_var_def:
  node_var nv i = nv + i:num
End

(* A step of a proof. The clause ids in it are absolute. *)
Datatype:
  pstep =
  | Lemma (int list) (num list) (* a clause, implied by those with the ids *)
  | Arc num num                 (* a node, or not its arc of this number *)
  | Notroot                     (* the root is false *)
  | Delete (num list)
End

(* Codes below 2 ** 30 are taken apart with masks and shifts *)
Definition half_def:
  half c = smallnum_shift_right c 1
End

Definition is_odd_def:
  is_odd c ⇔ smallnum_eq (smallnum_and c 1) 1
End

Theorem half_eq:
  half c = c DIV 2
Proof
  simp[half_def,smallnum_shift_right_def]
QED

Theorem is_odd_eq:
  is_odd c ⇔ c MOD 2 ≠ 0
Proof
  `smallnum_and c 1 = c MOD 2` by
    metis_tac[smallnum_and_mod,EVAL ``2 ** 1 - 1n``,EVAL ``2n ** 1``]>>
  `c MOD 2 < 2` by simp[]>>
  simp[is_odd_def,smallnum_eq_def]
QED

Definition quarter_def:
  quarter c = smallnum_shift_right c 2
End

Definition is_neg_def:
  is_neg c ⇔ smallnum_eq (smallnum_and c 2) 2
End

(***
  Numbers in the string s. A reader returns what it read at position j and the
  position after it, or position 0 if the string ends too early.
 ***)

Definition has_byte_def:
  has_byte s j ⇔ smallnum_lt_str j (strlen s) s
End

Definition byte_at_def:
  byte_at s j = ORD (strsub_unsafe s j)
End

Definition next_pos_def:
  next_pos s j = smallnum_add_str j 1 s
End

(* A number is in LEB128: 7 bits in every byte, the lowest ones first, and 128
  is added to all bytes but the last one. In the following, p is 128 to the
  number of the bytes before, and n is their value. *)
Definition one_byte_def:
  one_byte c ⇔ smallnum_lt c 128
End

Definition last_byte_def:
  last_byte n c p = smallnum_add n (smallnum_mul c p)
End

Definition more_byte_def:
  more_byte n c p = smallnum_add n (smallnum_mul (smallnum_sub c 128) p)
End

Definition next_weight_def:
  next_weight p = smallnum_mul p 128
End

(* Is there room for one more byte below 2 ** 28? *)
Definition room_def:
  room p ⇔ smallnum_lt p 2097152
End

(* The value and the end of the number at position j, for numbers of any size *)
Definition rd_big_def:
  rd_big p n s j =
  if has_byte s j then
    let c = byte_at s j in
    let j = next_pos s j in
    if one_byte c then (n + c * p,j)
    else rd_big (p * 128) (n + (c - 128) * p) s j
  else (0,0)
Termination
  WF_REL_TAC`measure (λ(p,n,s,j). strlen s - j)`>>
  rw[has_byte_def,next_pos_def,smallnum_lt_str_def,smallnum_add_str_def]
End

Theorem rd_big_range:
  ∀p n s j h j'.
    rd_big p n s j = (h,j') ⇒ j' ≤ strlen s ∧ (j' ≠ 0 ⇒ j < j')
Proof
  recInduct rd_big_ind>>
  rpt gen_tac>>
  strip_tac>>
  rpt gen_tac>>
  simp[Once rd_big_def]>>
  rw[]>>
  gvs[has_byte_def,next_pos_def,smallnum_lt_str_def,smallnum_add_str_def]>>
  first_x_assum drule>>
  simp[]
QED

(* The end of the number at position j *)
Definition num_end_def:
  num_end s j =
  if has_byte s j then
    if one_byte (byte_at s j) then next_pos s j else num_end s (next_pos s j)
  else 0
Termination
  WF_REL_TAC`measure (λ(s,j). strlen s - j)`>>
  rw[has_byte_def,next_pos_def,smallnum_lt_str_def,smallnum_add_str_def]
End

(* The value of the number at position j *)
Definition num_loop_def:
  num_loop p n s j =
  if has_byte s j then
    let c = byte_at s j in
    let j = next_pos s j in
    if one_byte c then last_byte n c p
    else if room p then num_loop (next_weight p) (more_byte n c p) s j
    else FST (rd_big 268435456 (more_byte n c p) s j)
  else 0
Termination
  WF_REL_TAC`measure (λ(p,n,s,j). strlen s - j)`>>
  rw[has_byte_def,next_pos_def,smallnum_lt_str_def,smallnum_add_str_def]
End

Definition num_at_def:
  num_at s j = num_loop 1 0 s j
End

(* The position after k numbers *)
Definition skip_nums_def:
  skip_nums k s j =
  if k = 0 then j
  else if has_byte s j then
    skip_nums (if one_byte (byte_at s j) then k - 1 else k) s (next_pos s j)
  else 0
Termination
  WF_REL_TAC`measure (λ(k,s,j). strlen s - j)`>>
  rw[has_byte_def,next_pos_def,smallnum_lt_str_def,smallnum_add_str_def]
End

(***
  Decoding the steps of a proof. This rejects nothing: a clause is justified by
  the checks of its step, whatever its bytes were.
 ***)

(* The node at a distance from node i that is given as a zigzag number: 2 * d
  for d, 2 * d - 1 for -d *)
Definition node_at_def:
  node_at i x =
  if x < 1073741823 then
    let d = half (smallnum_add x 1) in
    if is_odd x then i - d else i + d
  else
    let d = (x + 1) DIV 2 in
    if x MOD 2 = 1 then i - d else i + d
End

Definition lit_on_def:
  lit_on neg (v:num) = if neg then -&v else (&v):int
End

(* The k literals before acc of a clause, the last one first, the node
  mentioned last and the position after them. A literal is 4 * x, and 1 more
  for a node at the distance x from the one before, i, and not a variable at
  the distance x from the one before, u, and 2 more if it is negative. *)
Definition rd_clause_def:
  rd_clause nv u i k p n acc s j =
  if k = 0 then (acc,(i,j))
  else if has_byte s j then
    let c = byte_at s j in
    let j = next_pos s j in
    if one_byte c then
      let h = last_byte n c p in
      let x = quarter h in
      if is_odd h then
        let i = node_at i x in
          rd_clause nv u i (k - 1) 1 0
            (lit_on (is_neg h) (node_var nv i)::acc) s j
      else
        let u = u + x in
          rd_clause nv u i (k - 1) 1 0 (lit_on (is_neg h) u::acc) s j
    else if room p then
      rd_clause nv u i k (next_weight p) (more_byte n c p) acc s j
    else
      case rd_big 268435456 (more_byte n c p) s j of (h,j) =>
      if j = 0 then ([],(0,0))
      else
        let x = h DIV 4 in
        let neg = (2 ≤ h MOD 4) in
        if h MOD 2 = 1 then
          let i = node_at i x in
            rd_clause nv u i (k - 1) 1 0
              (lit_on neg (node_var nv i)::acc) s j
        else
          let u = u + x in
            rd_clause nv u i (k - 1) 1 0 (lit_on neg u::acc) s j
  else ([],(0,0))
Termination
  WF_REL_TAC`measure (λ(nv,u,i,k,p,n,acc,s,j). strlen s - j)`>>
  rw[has_byte_def,next_pos_def,smallnum_lt_str_def,
    smallnum_add_str_def]>>
  imp_res_tac rd_big_range>>
  gvs[]
End

(* A clause id in the step with the id id: x itself, or at the distance x *)
Definition hint_id_def:
  hint_id id absolute x = if absolute then x else id - x:num
End

(* The clause ids up to position e. One is 2 * x, and 1 more if it is x
  itself. *)
(* TMC *)
Definition rd_ids_def:
  rd_ids id e p n s j =
  if smallnum_lt_str j e s then
    let c = byte_at s j in
    let j = next_pos s j in
    if one_byte c then
      let h = last_byte n c p in
      let x = hint_id id (is_odd h) (half h) in
        x :: rd_ids id e 1 0 s j
    else if room p then rd_ids id e (next_weight p) (more_byte n c p) s j
    else
      case rd_big 268435456 (more_byte n c p) s j of (h,j) =>
      if j = 0 then []
      else
        let x = hint_id id (h MOD 2 = 1) (h DIV 2) in
          x :: rd_ids id e 1 0 s j
  else []
Termination
  WF_REL_TAC`measure (λ(id,e,p,n,s,j). e - j)`>>
  rw[next_pos_def,smallnum_lt_str_def,smallnum_add_str_def]>>
  imp_res_tac rd_big_range>>
  gvs[]
End

(* The end of a list of clause ids at position j, which starts with their
  number, and the ids of one that ends at position e *)
Definition ids_end_def:
  ids_end s j =
  let j1 = num_end s j in
  if j1 = 0 then 0 else skip_nums (num_at s j) s j1
End

Definition ids_at_def:
  ids_at id e s j = rd_ids id e 1 0 s (num_end s j)
End

(* Next has the step, the id of its clause, the node mentioned last, the next
  new clause id and the position, all after the step. Cut says that the string
  ends inside the step. *)
Datatype:
  step_result = Cut | Next pstep num num num num
End

Definition mod4_def:
  mod4 h = if h < 1073741824 then smallnum_and h 3 else h MOD 4
End

Definition div4_def:
  div4 h = if h < 1073741824 then quarter h else h DIV 4
End

(* The step with the clause id id, after its first number h. next1 is the next
  new id after it, and next the one before it. *)
Definition step_body_def:
  step_body nv i next id next1 h s j =
  let kind = mod4 h in
  let x = div4 h in
  if kind = 0 then
    case rd_clause nv 0 i x 1 0 [] s j of (ls,(i,j)) =>
    if j = 0 then Cut
    else
      let e = ids_end s j in
      if e = 0 then Cut else Next (Lemma ls (ids_at id e s j)) id i next1 e
  else if kind = 1 then
    let e = num_end s j in
    if e = 0 then Cut
    else let i = node_at i x in Next (Arc i (num_at s j)) id i next1 e
  else if kind = 2 then Next Notroot id i next1 j
  else
    let e = ids_end s j in
    if e = 0 then Cut else Next (Delete (ids_at next e s j)) id i next e
End

(* The step at position j. Its clause gets the id next, or an id x that is
  given before the step as the number 4 * x + 2. The next new id stays above
  all ids that were used. *)
Definition step_at_def:
  step_at nv i next s j =
  let j1 = num_end s j in
  if j1 = 0 then Cut
  else
    let h = num_at s j in
    if 2 < h ∧ mod4 h = 2 then
      let j2 = num_end s j1 in
      if j2 = 0 then Cut
      else
        let id = div4 h in
          step_body nv i next id (if id < next then next else id + 1)
            (num_at s j1) s j2
    else step_body nv i next next (next + 1) h s j1
End

(* The positions are in the string *)
Theorem num_end_range:
  ∀s j. num_end s j ≤ strlen s ∧ (num_end s j ≠ 0 ⇒ j < num_end s j)
Proof
  recInduct num_end_ind>>
  rpt gen_tac>>
  strip_tac>>
  ONCE_REWRITE_TAC[num_end_def]>>
  rw[]>>
  gvs[has_byte_def,next_pos_def,smallnum_lt_str_def,smallnum_add_str_def]
QED

Theorem skip_nums_range:
  ∀k s j.
    j ≤ strlen s ⇒
    skip_nums k s j ≤ strlen s ∧ (skip_nums k s j ≠ 0 ⇒ j ≤ skip_nums k s j)
Proof
  recInduct skip_nums_ind>>
  rpt gen_tac>>
  ntac 2 strip_tac>>
  ONCE_REWRITE_TAC[skip_nums_def]>>
  rw[]>>
  gvs[has_byte_def,next_pos_def,smallnum_lt_str_def,smallnum_add_str_def]
QED

Theorem has_byte_next:
  has_byte s j ⇒ j < strlen s ∧ next_pos s j = j + 1
Proof
  simp[has_byte_def,next_pos_def,smallnum_lt_str_def,smallnum_add_str_def]
QED

Theorem byte_at_lt:
  byte_at s j < 256
Proof
  simp[byte_at_def,ORD_BOUND]
QED

Theorem num_end_has_byte:
  num_end s j ≠ 0 ⇒ has_byte s j
Proof
  simp[Once num_end_def]>>
  IF_CASES_TAC>>
  simp[]
QED

Theorem num_loop_big:
  ∀p n s j.
    (p = 1 ∨ p = 128 ∨ p = 16384 ∨ p = 2097152) ⇒
    num_loop p n s j = FST (rd_big p n s j)
Proof
  recInduct num_loop_ind>>
  rpt gen_tac>>
  ntac 2 strip_tac>>
  CONV_TAC (RHS_CONV (ONCE_REWRITE_CONV [rd_big_def]))>>
  simp[Once num_loop_def]>>
  gvs[room_def,next_weight_def,last_byte_def,more_byte_def,one_byte_def,
    smallnum_lt_def,smallnum_add_def,smallnum_sub_def,smallnum_mul_def]>>
  rw[]>>
  gvs[]
QED

Theorem rd_big_end:
  ∀p n s j. SND (rd_big p n s j) = num_end s j
Proof
  recInduct rd_big_ind>>
  rpt gen_tac>>
  strip_tac>>
  simp[Once rd_big_def,Once num_end_def]>>
  rw[]>>
  gvs[]
QED

Theorem one_byte_num:
  has_byte s j ∧ one_byte (byte_at s j) ⇒
  num_end s j = next_pos s j ∧ num_at s j = byte_at s j
Proof
  simp[Once num_end_def,num_at_def,Once num_loop_def]>>
  simp[last_byte_def,smallnum_add_def,smallnum_mul_def]
QED

Theorem skip_nums_SUC:
  ∀s j.
    skip_nums (SUC k) s j =
    if num_end s j = 0 then 0 else skip_nums k s (num_end s j)
Proof
  recInduct num_end_ind>>
  rpt gen_tac>>
  strip_tac>>
  simp[Once skip_nums_def,Once num_end_def]>>
  simp[Once num_end_def,SimpRHS]>>
  rw[]>>
  gvs[has_byte_def,next_pos_def,smallnum_lt_str_def,smallnum_add_str_def]
QED

Theorem ids_end_range:
  ids_end s j ≤ strlen s ∧ (ids_end s j ≠ 0 ⇒ j < ids_end s j)
Proof
  rw[ids_end_def]>>
  metis_tac[num_end_range,skip_nums_range,LESS_LESS_EQ_TRANS]
QED

Theorem rd_clause_range:
  ∀nv u i k p n acc s j ls i' j'.
    rd_clause nv u i k p n acc s j = (ls,(i',j')) ∧ j ≤ strlen s ⇒
    j' ≤ strlen s ∧ (j' ≠ 0 ⇒ j ≤ j')
Proof
  `∀m nv u i k p n acc s j ls i' j'.
    m = strlen s - j ∧ rd_clause nv u i k p n acc s j = (ls,(i',j')) ∧
    j ≤ strlen s ⇒
    j' ≤ strlen s ∧ (j' ≠ 0 ⇒ j ≤ j')` suffices_by metis_tac[]>>
  completeInduct_on`m`>>
  fs[PULL_FORALL]>>
  rpt gen_tac>>
  ONCE_REWRITE_TAC[rd_clause_def]>>
  `has_byte s j ⇒ next_pos s j = j + 1 ∧ j < strlen s` by
    rw[has_byte_def,next_pos_def,smallnum_lt_str_def,smallnum_add_str_def]>>
  strip_tac>>
  gvs[AllCaseEqs()]>>
  imp_res_tac rd_big_range>>
  first_x_assum (drule_at (Pos (el 2)))>>
  simp[]
QED

Theorem step_body_range:
  step_body nv i next id next1 h s j = Next step id' i' next' j' ∧
  j ≤ strlen s ⇒
  j ≤ j' ∧ j' ≤ strlen s
Proof
  simp[step_body_def]>>
  strip_tac>>
  gvs[AllCaseEqs()]>>
  metis_tac[rd_clause_range,num_end_range,ids_end_range,LESS_EQ_TRANS,
    LESS_IMP_LESS_OR_EQ]
QED

Theorem step_at_range:
  step_at nv i next s j = Next step id i' next' j' ⇒ j < j' ∧ j' ≤ strlen s
Proof
  simp[step_at_def]>>
  strip_tac>>
  gvs[AllCaseEqs()]>>
  drule step_body_range>>
  metis_tac[num_end_range,LESS_TRANS,LESS_LESS_EQ_TRANS]
QED

(* The negations of the literals on shown variables, before the literals in
  acc *)
(* TMC *)
Definition neg_shown_def:
  (neg_shown xm [] acc = acc) ∧
  (neg_shown xm (l::ls) acc =
    if get_bit xm (var_lit l) then
      (case l of Pos v => -&v | Neg v => (&v:int))::neg_shown xm ls acc
    else neg_shown xm ls acc)
End

(* The negations of children, without the true node *)
(* TMC *)
Definition neg_children_def:
  (neg_children nv [] = []) ∧
  (neg_children nv (c::cs) =
    if c = 1 then neg_children nv cs
    else -&(node_var nv c)::(neg_children nv cs:int list))
End

(* Node i, or not its arc k; literals on other than shown variables are left
  out. NONE if there is no such arc or a child is the false node, which has
  no variable. *)
Definition arc_clause_def:
  arc_clause xm nv i (nd:num node) k =
  case nd of
    And cs us fs =>
    if k = 0 ∧ ¬MEM 0 cs then
      SOME (&(node_var nv i)::neg_shown xm us (neg_children nv cs))
    else NONE
  | Or arcs =>
    (case LLOOKUP arcs k of
      NONE => NONE
    | SOME (ls,c) =>
      if c = 0 then NONE
      else SOME (&(node_var nv i)::neg_shown xm ls (neg_children nv [c])))
End

(* The clause that says that the root is false *)
Definition notroot_clause_def:
  notroot_clause nv root = [-&(node_var nv root):int]
End

(***
  The clauses hold when the variable of a node says whether the node can be
  true for the given values of the shown variables
 ***)

(* w on the variables of the formula, N on the nodes *)
Definition node_ext_def:
  node_ext nv N (w:num -> bool) x = if x ≤ nv then w x else N (x - nv)
End

Theorem node_ext_node_var:
  c ≠ 0 ⇒ (node_ext nv N w (node_var nv c) ⇔ N c)
Proof
  rw[node_ext_def,node_var_def]
QED

Theorem satisfies_ilit_node:
  c ≠ 0 ⇒
  (satisfies_ilit (node_ext nv N w) (&(node_var nv c)) ⇔ N c) ∧
  (satisfies_ilit (node_ext nv N w) (-&(node_var nv c)) ⇔ ¬N c)
Proof
  strip_tac>>
  `node_var nv c ≠ 0` by simp[node_var_def]>>
  simp[satisfies_ilit_num,satisfies_ilit_neg_num,node_ext_node_var]
QED

Theorem satisfies_cclause_node_ext:
  EVERY (λl. var_ilit l ≤ nv) c ⇒
  (satisfies_cclause (node_ext nv N w) c ⇔ satisfies_cclause w c)
Proof
  rw[satisfies_cclause_def,EVERY_MEM]>>
  eq_tac>>
  rw[]>>
  first_assum (irule_at Any)>>
  res_tac>>
  `satisfies_ilit (node_ext nv N w) i ⇔ satisfies_ilit w i` by (
    irule satisfies_ilit_eq>>
    simp[node_ext_def])>>
  fs[]
QED

Theorem neg_children_sound:
  ∀cs.
  ¬satisfies_cclause (node_ext nv N w) (neg_children nv cs) ∧ N 1 ∧
  ¬MEM 0 cs ⇒
  EVERY N cs
Proof
  Induct>>
  rw[neg_children_def]>>
  gvs[AllCaseEqs(),satisfies_cclause_CONS,satisfies_ilit_node]
QED

Theorem neg_shown_sound:
  ∀ls acc.
  lits_ok nv ls ∧ (∀v. v ≤ nv ⇒ (get_bit xm v ⇔ v ∈ X)) ∧
  ¬satisfies_cclause (node_ext nv N w) (neg_shown xm ls acc) ⇒
  EVERY (λl. var_lit l ∈ X ⇒ satisfies_lit w l) ls ∧
  ¬satisfies_cclause (node_ext nv N w) acc
Proof
  Induct>>
  simp[neg_shown_def,lits_ok_def]>>
  rpt gen_tac>>
  strip_tac>>
  rename1`var_lit l ∈ X`>>
  gvs[lits_ok_def]>>
  Cases_on`var_lit l ∈ X`>>
  gvs[satisfies_cclause_CONS]>>
  Cases_on`l`>>
  gvs[var_lit_def,satisfies_lit_def,satisfies_ilit_num,satisfies_ilit_neg_num,
    node_ext_def]>>
  res_tac>>
  simp[]
QED

Theorem arc_clause_sound:
  arc_clause xm nv i nd k = SOME c ∧ node_ok nv i nd ∧ i ≠ 0 ∧
  (∀v. v ≤ nv ⇒ (get_bit xm v ⇔ v ∈ X)) ∧ N 1 ∧
  (node_val (lit_alg (λl. var_lit l ∈ X ⇒ satisfies_lit w l)) N nd ⇒ N i) ⇒
  satisfies_cclause (node_ext nv N w) c
Proof
  strip_tac>>
  CCONTR_TAC>>
  Cases_on`nd`
  >- (
    gvs[arc_clause_def,AllCaseEqs(),satisfies_cclause_CONS,
      satisfies_ilit_node,node_ok_def]>>
    drule_all neg_shown_sound>>
    strip_tac>>
    drule_all neg_children_sound>>
    strip_tac>>
    gvs[node_val_lit_alg]>>
    fs[EXISTS_MEM,EVERY_MEM,satisfies_lit_def]>>
    res_tac)>>
  rename1`Or arcs`>>
  gvs[arc_clause_def,AllCaseEqs(),satisfies_cclause_CONS,satisfies_ilit_node,
    node_ok_def,LLOOKUP_THM]>>
  rename1`EL k arcs = (ls,c)`>>
  `MEM (ls,c) arcs` by metis_tac[MEM_EL]>>
  `lits_ok nv ls` by (
    fs[EVERY_MEM]>>
    res_tac>>
    fs[])>>
  drule_all neg_shown_sound>>
  strip_tac>>
  drule neg_children_sound>>
  simp[]>>
  strip_tac>>
  qpat_x_assum`¬node_val _ _ _` mp_tac>>
  simp[node_val_lit_alg,EXISTS_MEM]>>
  qexists_tac`(ls,c)`>>
  fs[]
QED

(***
  The nodes of a circuit
 ***)

Theorem nodes_ok_dag_ok:
  ∀ns. nodes_ok nv ns ⇒ dag_ok ns
Proof
  Induct>>
  simp[FORALL_PROD,nodes_ok_def,dag_ok_def]>>
  rw[]>>
  Cases_on`p_2`>>
  fs[node_ok_def,EVERY_MAP]>>
  irule EVERY_MONOTONIC>>
  first_assum (irule_at Any)>>
  simp[FORALL_PROD]
QED

Theorem shown_sat_node:
  dag_ok (ms ++ (i,nd)::ns) ⇒
  (shown_sat X w (ms ++ (i,nd)::ns) i ⇔
    node_val (lit_alg (λl. var_lit l ∈ X ⇒ satisfies_lit w l))
      (shown_sat X w (ms ++ (i,nd)::ns)) nd)
Proof
  strip_tac>>
  qabbrev_tac`dag = ms ++ (i,nd)::ns`>>
  `dag = (ms ++ [(i,nd)]) ++ ns` by simp[Abbr`dag`]>>
  `i = LENGTH ns ∧ EVERY (λc. c < i) (children nd)` by (
    qunabbrev_tac`dag`>>
    drule dag_ok_APPEND>>
    simp[dag_ok_def])>>
  `∀c. c < i ⇒ (shown_sat X w dag c ⇔ shown_sat X w ns c)` by (
    rw[shown_sat_def]>>
    irule eval_APPEND>>
    fs[])>>
  `shown_sat X w dag i ⇔ shown_sat X w ((i,nd)::ns) i` by (
    qpat_x_assum`dag = _` kall_tac>>
    qunabbrev_tac`dag`>>
    PURE_REWRITE_TAC[shown_sat_def]>>
    irule eval_APPEND>>
    fs[])>>
  simp[]>>
  simp[Once shown_sat_def,eval_def]>>
  simp[GSYM shown_sat_def]>>
  Cases_on`nd`>>
  fs[node_val_lit_alg,EVERY_MEM,EXISTS_MEM,EXISTS_PROD,MEM_MAP,PULL_EXISTS,
    FORALL_PROD]>>
  metis_tac[]
QED

(* The assignments for which the proof derives a contradiction *)
Definition missing_def:
  missing nv X ns root fml =
  {node_ext nv (shown_sat X w ns) w | w |
    EVERY (satisfies_vcclause w) fml ∧ ¬shown_sat X w ns root}
End

Theorem missing_empty:
  missing nv X ns root fml = {} ⇔
  ∀w. EVERY (satisfies_vcclause w) fml ⇒ shown_sat X w ns root
Proof
  simp_tac std_ss [missing_def,Once EXTENSION,GSPECIFICATION,NOT_IN_EMPTY]>>
  metis_tac[]
QED

Theorem formula_clauses_missing:
  a ∈ missing nv X ns root fml ∧
  EVERY (λc. EVERY (λl. var_ilit l ≤ nv) (toList c)) fml ⇒
  EVERY (satisfies_vcclause a) fml
Proof
  rw[missing_def]>>
  fs[EVERY_MEM,satisfies_vcclause_def]>>
  rw[]>>
  res_tac>>
  fs[satisfies_cclause_node_ext,EVERY_MEM]
QED

Theorem notroot_clause_missing:
  a ∈ missing nv X ns root fml ∧ root ≠ 0 ⇒
  satisfies_cclause a (notroot_clause nv root)
Proof
  rw[missing_def]>>
  simp[notroot_clause_def,satisfies_cclause_CONS,satisfies_ilit_node]
QED

Theorem arc_clause_missing:
  a ∈ missing nv X (ms ++ (i,nd)::ns) root fml ∧
  nodes_ok nv (ms ++ (i,nd)::ns) ∧ i ≠ 0 ∧
  (∀w. shown_sat X w (ms ++ (i,nd)::ns) 1) ∧
  (∀v. v ≤ nv ⇒ (get_bit xm v ⇔ v ∈ X)) ∧
  arc_clause xm nv i nd k = SOME c ⇒
  satisfies_cclause a c
Proof
  rw[missing_def]>>
  irule arc_clause_sound>>
  conj_tac
  >- simp[]>>
  qexistsl_tac [`X`,`i`,`k`,`nd`,`xm`]>>
  imp_res_tac nodes_ok_dag_ok>>
  imp_res_tac nodes_ok_append>>
  fs[nodes_ok_def]>>
  metis_tac[shown_sat_node]
QED

(***
  What the proof says about the models of the circuit
 ***)

Theorem shown_sat_models:
  decomposable ns r ∧ (∀w. w ∈ ws ⇒ shown_sat X w ns r) ⇒
  models X ws ⊆ models X {w | sat w ns r}
Proof
  rw[SUBSET_DEF,IN_models]>>
  first_x_assum drule>>
  strip_tac>>
  drule_all shown_sat_extends>>
  rw[extends_def]>>
  first_assum (irule_at Any)>>
  simp[INTER_fun,agree_on_def]
QED
