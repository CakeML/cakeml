(*
  Stored form of a formula constraint (a slot) and the RUP check on it,
  against a stamped assignment array.
*)
Theory npbc_slot
Ancestors
  npbc npbc_check mlvector mlint ccnf_dm pb_misc
Libs
  preamble

(* A formula slot: no constraint, or a constraint stored as its
  coefficients, its variables, its degree, its largest absolute
  coefficient, the sum of its absolute coefficients, its core flag and a
  hint: 0, or a literal (as hint_lit) that a satisfaction check tries
  first. *)
Datatype:
  slot = Empty | Stored (int vector) (num vector) int num num bool int
End

Definition max_coeff_def:
  max_coeff ([]:(int # num) list) = 0n ∧
  max_coeff ((i,n)::xs) = MAX (Num (ABS i)) (max_coeff xs)
End

Definition enc_def:
  enc ((l,d):npbc) b h =
  Stored (Vector (MAP FST l)) (Vector (MAP SND l)) d (max_coeff l) (lslack l)
    b h
End

Definition enc_opt_def:
  enc_opt NONE h = Empty ∧
  enc_opt (SOME (c,b)) h = enc c b h
End

Definition core_slot_def:
  core_slot s =
  case s of
    Empty => F
  | Stored cs vs d mc sm b _ => b
End

Definition set_core_slot_def:
  set_core_slot s b =
  case s of
    Empty => Empty
  | Stored cs vs d mc sm b0 h => Stored cs vs d mc sm b h
End

Definition hint_slot_def:
  hint_slot s =
  case s of
    Empty => 0
  | Stored cs vs d mc sm b h => h
End

Definition set_hint_slot_def:
  set_hint_slot s h =
  case s of
    Empty => Empty
  | Stored cs vs d mc sm b h0 => Stored cs vs d mc sm b h
End

(* Executable reads use sub_unsafe; their indices are in bounds *)
Theorem sub_unsafe_sub[simp]:
  sub_unsafe v n = sub v n
Proof
  Cases_on`v`>>simp[mlvectorTheory.sub_unsafe_def,mlvectorTheory.sub_def]
QED

Definition dec_terms_def:
  dec_terms cs vs i acc =
  if i = 0 then acc
  else
    let i1 = i - 1 in
    dec_terms cs vs i1 ((sub_unsafe cs i1, sub_unsafe vs i1)::acc)
End

Definition dec_def:
  dec s =
  case s of
    Empty => ([],0)
  | Stored cs vs d mc sm b _ => (dec_terms cs vs (length cs) [], d)
End

(* A slot is well-formed if its vectors have the same length and its
  metadata are the largest and the sum of the absolute coefficients of
  the decoded terms; wf_slot_eq_enc shows that these are the encodings *)
Definition wf_slot_def:
  wf_slot Empty = T ∧
  wf_slot (Stored cs vs d mc sm b _) =
  (length cs = length vs ∧
   mc = max_coeff (dec_terms cs vs (length cs) []) ∧
   sm = lslack (dec_terms cs vs (length cs) []))
End

(* Merges of slot vectors and term lists for linear combinations.  Each
  computes FST (add_lists xs ys) of the slot suffixes [i, length vs),
  decoded and scaled by their factor, and of the lists.  The arithmetic
  is on small integers: callers ensure that every coefficient sum and
  product, and every variable, is below 2 ** 29. *)

(* A slot suffix scaled by k, as a term list *)
(* TMC *)
Definition vterms_def:
  vterms cs vs (i:num) (k:int) =
  if smallnum_lt_vec i (length vs) vs then
    let c = smallint_mul k (sub_unsafe cs i) in
    let v = sub_unsafe vs i in
    let t = (c,v) in
      t :: vterms cs vs (smallnum_add_vec i 1 vs) k
  else []
Termination
  WF_REL_TAC `measure (λ(cs,vs,i,k). length vs - i)` >>
  rw[smallnum_lt_vec_def,smallnum_add_vec_def]
End

(* TMC *)
Definition vmerge_def:
  vmerge cs1 vs1 (i:num) (k1:int) cs2 vs2 (j:num) (k2:int) =
  if smallnum_lt_vec i (length vs1) vs1 then
    if smallnum_lt_vec j (length vs2) vs2 then
      let x = sub_unsafe vs1 i in
      let y = sub_unsafe vs2 j in
      if smallnum_lt x y then
        let c = smallint_mul k1 (sub_unsafe cs1 i) in
        let t = (c,x) in
          t :: vmerge cs1 vs1 (smallnum_add_vec i 1 vs1) k1 cs2 vs2 j k2
      else if smallnum_lt y x then
        let c = smallint_mul k2 (sub_unsafe cs2 j) in
        let t = (c,y) in
          t :: vmerge cs1 vs1 i k1 cs2 vs2 (smallnum_add_vec j 1 vs2) k2
      else
        let c = smallint_add (smallint_mul k1 (sub_unsafe cs1 i))
                  (smallint_mul k2 (sub_unsafe cs2 j)) in
        let i1 = smallnum_add_vec i 1 vs1 in
        let j1 = smallnum_add_vec j 1 vs2 in
        if smallint_eq c 0 then vmerge cs1 vs1 i1 k1 cs2 vs2 j1 k2
        else
          let t = (c,x) in
            t :: vmerge cs1 vs1 i1 k1 cs2 vs2 j1 k2
    else vterms cs1 vs1 i k1
  else vterms cs2 vs2 j k2
Termination
  WF_REL_TAC `measure (λ(cs1,vs1,i,k1,cs2,vs2,j,k2).
    (length vs1 - i) + (length vs2 - j))` >>
  rw[smallnum_lt_vec_def,smallnum_add_vec_def,smallnum_lt_def]
End

(* TMC *)
Definition lmerge_def:
  lmerge (xs:(int # num) list) (ys:(int # num) list) =
  case xs of
    [] => ys
  | (x::xr) =>
    case ys of
      [] => xs
    | (y::yr) =>
      let (cx,vx) = x in
      let (cy,vy) = y in
      if smallnum_lt vx vy then x :: lmerge xr ys
      else if smallnum_lt vy vx then y :: lmerge xs yr
      else
        let c = smallint_add cx cy in
        if smallint_eq c 0 then lmerge xr yr
        else
          let t = (c,vx) in
            t :: lmerge xr yr
Termination
  WF_REL_TAC `measure (λ(xs,ys). LENGTH xs + LENGTH ys)`>>
  simp[]
End

(* The sum of the absolute coefficients of a term list *)
Definition abs_sum_def:
  (abs_sum [] (acc:int) = acc) ∧
  (abs_sum ((c:int,v:num)::l) acc =
    abs_sum l (if smallint_lt c 0 then smallint_sub acc c
               else smallint_add acc c))
End

(* TMC *)
Definition lmerge_round_def:
  (lmerge_round (x::y::xs) = let h = lmerge x y in h :: lmerge_round xs) ∧
  (lmerge_round xs = xs)
End

Theorem lmerge_round_eq:
  ∀xs. lmerge_round xs = bal_round lmerge xs
Proof
  ho_match_mp_tac lmerge_round_ind>>
  rw[lmerge_round_def,bal_round_def]
QED

Definition bal_lmerge_def:
  bal_lmerge xs =
  case xs of
    [] => []
  | [x] => x
  | _ => bal_lmerge (lmerge_round xs)
Termination
  WF_REL_TAC ‘measure LENGTH’>>
  simp[lmerge_round_eq,bal_round_def,GSYM LESS_EQ_IFF_LESS_SUC,
    LENGTH_bal_round]
End

Theorem bal_lmerge_eq:
  ∀xs. bal_lmerge xs = bal lmerge [] xs
Proof
  ho_match_mp_tac bal_lmerge_ind>>
  rpt strip_tac>>
  ONCE_REWRITE_TAC[bal_lmerge_def,bal_def]>>
  Cases_on`xs`>>simp[]>>
  rename1`_::rest`>>
  Cases_on`rest`>>gvs[lmerge_round_eq]
QED

(* The start index of an operand: a zero factor makes it empty *)
Definition vstart_def:
  vstart (vs:num vector) (k:num) = if k = 0 then length vs else 0
End

(* The first round over the stored operands of a linear combination *)
(* TMC *)
Definition lincomb_r1_def:
  (lincomb_r1 ((s1,k1)::(s2,k2)::rest) =
    let h =
      (case s1 of
        Stored cs1 vs1 d1 mc1 sm1 b1 _ =>
        (case s2 of
          Stored cs2 vs2 d2 mc2 sm2 b2 _ =>
            vmerge cs1 vs1 (vstart vs1 k1) (&k1) cs2 vs2 (vstart vs2 k2) (&k2)
        | _ => [])
      | _ => []) in
      h :: lincomb_r1 rest) ∧
  (lincomb_r1 [(s,k)] =
    case s of
      Stored cs vs d mc sm b _ => [vterms cs vs (vstart vs k) (&k)]
    | _ => [[]]) ∧
  (lincomb_r1 [] = [])
End

(* The sum of k·sm and of k·d over the stored operands; NONE for an
  empty cell or a factor of 2 ** 29 or more *)
Definition lincomb_bound_def:
  (lincomb_bound [] (g:num) (dd:int) = SOME (g,dd)) ∧
  (lincomb_bound ((s,k:num)::rest) g dd =
    case s of
      Stored cs vs d mc sm b _ =>
      if k < 536870912 then
        lincomb_bound rest (g + k * sm) (dd + &k * d)
      else NONE
    | _ => NONE)
End

(* Ensures that the assignment has at least sz entries *)
Definition grow_assg_def:
  grow_assg dml (b:num) sz =
  if LENGTH dml < sz then
    (REPLICATE (2 * sz) (0:num), 1)
  else
    (dml,b)
End

(* The slack of a constraint under the assignment, over its terms from
  index i down, stopping once it reaches lim; the flag records that every
  variable read was within the assignment *)
Definition rup_pass1_slot_def:
  rup_pass1_slot (assg:num list) (b:num) cs vs lim i (acc:num) =
  if lim ≤ acc then (acc,T)
  else if i = 0 then (acc,T)
  else
    let i1 = i - 1 in
    let n = sub_unsafe vs i1 in
    if n < LENGTH assg then
      let c = sub_unsafe cs i1 in
      let v = EL n assg in
      rup_pass1_slot assg b cs vs lim i1
        (if v < b ∨ (v = b + 1 ⇔ 0 ≤ c) then acc + Num (ABS c) else acc)
    else (acc,F)
End

(* Assigns the unassigned variables whose literals the slack forces, over
  the terms from index i down *)
Definition rup_pass2_slot_def:
  rup_pass2_slot (assg:num list) (b:num) max cs vs l i =
  if i = 0 then (assg,T)
  else
    let i1 = i - 1 in
    let n = sub_unsafe vs i1 in
    if n < LENGTH assg then
      let c = sub_unsafe cs i1 in
      if EL n assg < b ∧ max < l + Num (ABS (c:int)) then
        rup_pass2_slot (LUPDATE (if 0 ≤ c then b + 1 else b) n assg)
          b max cs vs l i1
      else
        rup_pass2_slot assg b max cs vs l i1
    else (assg,F)
End

(* (conflict found, updated assignment, all reads within the assignment) *)
Definition update_assg_slot_def:
  update_assg_slot assg b s =
  case s of
    Empty => (F,assg,T)
  | Stored cs vs d mc sm core _ =>
    if d ≤ 0 then (F,assg,T)
    else
      let l = Num (ABS d) in
      let lim = l + mc in
      let (max,pre) = rup_pass1_slot assg b cs vs lim (length cs) 0 in
      if lim ≤ max then (F,assg,pre)
      else if max < l then (T,assg,pre)
      else
        let (assg',pre') = rup_pass2_slot assg b max cs vs l (length cs) in
        (F,assg',pre ∧ pre')
End

Definition max_var_def:
  max_var ([]:(int # num) list) = 0n ∧
  max_var ((i,n)::xs) = MAX n (max_var xs)
End

(* The sum and the largest of the absolute coefficients, the largest
  variable and the length, in one pass *)
Definition sum_max_abs_def:
  (sum_max_abs [] (s:num) (m:num) (mv:num) (n:num) = (s,m,mv,n)) ∧
  (sum_max_abs ((c:int,v:num)::l) s m mv n =
    let k = Num (ABS c) in
    sum_max_abs l (s + k) (if m < k then k else m) (if mv < v then v else mv)
      (n + 1))
End

(* Charge-free addition of term lists with known Σ|c| g and degree sum dd:
  the degree drops by half of the decrease in Σ|c| *)
Definition merge_degree_def:
  merge_degree (dd:int) (g:int) (l:(int # num) list) =
  dd - (g - abs_sum l 0) / 2
End

(* The linear combination as bal_add computes it on the decoded operands *)
Definition lincomb_slow_def:
  lincomb_slow sks (ncs:npbc list) =
  bal_add (bal_add (MAP (λ(s,k). multiply (dec s) k) sks) :: ncs)
End

(* A linear combination: the stored operands sks (slot, factor) and the
  evaluated nested parts ncs (already scaled), = lincomb_slow sks ncs.
  A single stored operand is read from its vectors (its degree is k·d:
  no addition, no charge).  With more, if every slot variable is below
  vb ≤ 2 ** 29, every factor and Σ k·sm are below 2 ** 29, the stored
  operands are merged from their vectors without the charge and the
  degree follows from the Σ|c| identity; the nested parts are then added
  by bal_add. *)
Definition lincomb_eval_def:
  lincomb_eval (vb:num) sks (ncs:npbc list) =
  case sks of
    [(Stored cs vs d mc sm b _, k)] =>
    if k < 536870912 ∧ k * sm < 536870912 then
      bal_add ((vterms cs vs (vstart vs k) (&k), &k * d) :: ncs)
    else lincomb_slow sks ncs
  | _ =>
    case (if vb ≤ 536870912 then lincomb_bound sks 0 0 else NONE) of
      SOME (g,dd) =>
      if g < 536870912 then
        let l1 = bal_lmerge (lincomb_r1 sks) in
          bal_add ((l1, merge_degree dd (&g) l1) :: ncs)
      else lincomb_slow sks ncs
    | NONE => lincomb_slow sks ncs
End

Definition terms_fst_def:
  terms_fst [] = [] ∧
  terms_fst ((c:int,v:num)::l) = c :: terms_fst l
End

Definition terms_snd_def:
  terms_snd [] = [] ∧
  terms_snd ((c:int,v:num)::l) = v :: terms_snd l
End

Definition terms_neg_fst_def:
  terms_neg_fst [] = [] ∧
  terms_neg_fst ((c:int,v:num)::l) = let d = -c in d :: terms_neg_fst l
End

(* every variable of the slot is below n *)
Definition slot_bound_def:
  slot_bound Empty n = T ∧
  slot_bound (Stored cs vs d mc sm b _) n = (∀j. j < length vs ⇒ sub vs j < n)
End

(* Documentation: the spec's second pass without the guard on assigned
  variables; rup_pass2_compact shows that the guard does not change the
  result when the variables are distinct and unassigned *)
Definition rup_pass2_unguarded_def:
  rup_pass2_unguarded assg max [] l = SOME assg ∧
  rup_pass2_unguarded assg max ((k:num,i:int,n:num)::ys) l =
    if max < l + k then
      rup_pass2_unguarded (assg |+ (n,0 ≤ i)) max ys l
    else
      rup_pass2_unguarded assg max ys l
End

(* Interface *)

Theorem enc_NOT_Empty[simp]:
  enc c b h ≠ Empty
Proof
  PairCases_on`c`>>
  simp[enc_def]
QED

Theorem dec_terms_GENLIST:
  ∀cs vs i acc.
  dec_terms cs vs i acc = GENLIST (λj. (sub cs j, sub vs j)) i ++ acc
Proof
  ho_match_mp_tac dec_terms_ind>>
  rw[]>>
  simp[Once dec_terms_def]>>
  rw[]>>
  Cases_on`i`>>
  gvs[GENLIST,SNOC_APPEND]
QED

Theorem dec_enc[simp]:
  dec (enc c b h) = c
Proof
  PairCases_on`c`>>
  simp[enc_def,dec_def,dec_terms_GENLIST,mlvectorTheory.length_def,
    mlvectorTheory.sub_def,LIST_EQ_REWRITE,EL_MAP]
QED

Theorem dec_terms_MAP:
  dec_terms (Vector (MAP FST l)) (Vector (MAP SND l)) (LENGTH l) [] = l
Proof
  simp[dec_terms_GENLIST,mlvectorTheory.sub_def,LIST_EQ_REWRITE,EL_MAP]
QED

Theorem wf_slot_enc[simp]:
  wf_slot (enc c b h)
Proof
  PairCases_on`c`>>
  simp[enc_def,wf_slot_def,mlvectorTheory.length_def,dec_terms_MAP]
QED

(* The well-formed stored slots are exactly the encodings *)
Theorem wf_slot_eq_enc:
  wf_slot s ⇔ s = Empty ∨ s = enc (dec s) (core_slot s) (hint_slot s)
Proof
  eq_tac
  >- (
    namedCases_on`s`["","cs vs d mc sm b h"]>>
    rw[wf_slot_def,enc_def,dec_def,core_slot_def,hint_slot_def]>>
    Cases_on`cs`>>Cases_on`vs`>>
    gvs[dec_terms_GENLIST,mlvectorTheory.length_def,mlvectorTheory.sub_def,
      LIST_EQ_REWRITE,EL_MAP])>>
  rw[]>>
  simp[wf_slot_def]>>
  pop_assum SUBST1_TAC>>
  simp[]
QED

Theorem sum_max_abs_thm:
  ∀l s m mv n.
  sum_max_abs l s m mv n =
  (s + lslack l, MAX m (max_coeff l), MAX mv (max_var l), n + LENGTH l)
Proof
  Induct>>
  simp[sum_max_abs_def,lslack_def,max_coeff_def,max_var_def,FORALL_PROD]>>
  rw[MAX_DEF]
QED

(* The sum as it appears in not *)
Theorem SUM_MAP_ABS_lslack:
  SUM (MAP (λi. Num (ABS (FST i))) l) = lslack l
Proof
  simp[lslack_def,combinTheory.o_DEF]
QED

Theorem terms_fst_MAP:
  ∀l. terms_fst l = MAP FST l
Proof
  Induct>>simp[terms_fst_def,FORALL_PROD]
QED

Theorem terms_snd_MAP:
  ∀l. terms_snd l = MAP SND l
Proof
  Induct>>simp[terms_snd_def,FORALL_PROD]
QED

Theorem terms_neg_fst_MAP:
  ∀l. terms_neg_fst l = MAP (λ(c:int,v:num). -c) l
Proof
  Induct>>simp[terms_neg_fst_def,FORALL_PROD]
QED

(* Encoding with one metadata pass and two maps for vector contents *)
Theorem enc_thm:
  enc ((l,d):npbc) b h =
  let (s,mc,mv,n) = sum_max_abs l 0 0 0 0 in
  Stored (Vector (terms_fst l)) (Vector (terms_snd l)) d mc s b h
Proof
  simp[enc_def,sum_max_abs_thm,terms_fst_MAP,terms_snd_MAP]
QED

Theorem enc_opt_eq_Empty[simp]:
  enc_opt x h = Empty ⇔ x = NONE
Proof
  Cases_on`x`>>
  simp[enc_opt_def]>>
  rename1`enc_opt (SOME p)`>>
  PairCases_on`p`>>
  simp[enc_opt_def]
QED

Theorem core_slot_enc[simp]:
  core_slot (enc c b h) = b ∧
  ¬core_slot Empty
Proof
  PairCases_on`c`>>
  simp[core_slot_def,enc_def]
QED

Theorem set_core_slot_enc[simp]:
  set_core_slot (enc c b0 h) b = enc c b h ∧
  set_core_slot Empty b = Empty
Proof
  PairCases_on`c`>>
  simp[set_core_slot_def,enc_def]
QED

Theorem set_core_slot_eq_Empty[simp]:
  set_core_slot s b = Empty ⇔ s = Empty
Proof
  Cases_on`s`>>simp[set_core_slot_def]
QED

Theorem hint_slot_enc[simp]:
  hint_slot (enc c b h) = h
Proof
  PairCases_on`c`>>
  simp[hint_slot_def,enc_def]
QED

Theorem set_hint_slot_enc[simp]:
  set_hint_slot (enc c b h0) h = enc c b h ∧
  set_hint_slot Empty h = Empty
Proof
  PairCases_on`c`>>
  simp[set_hint_slot_def,enc_def]
QED

Theorem set_hint_slot_eq_Empty[simp]:
  set_hint_slot s h = Empty ⇔ s = Empty
Proof
  Cases_on`s`>>simp[set_hint_slot_def]
QED

Theorem set_hint_slot_set_hint_slot[simp]:
  set_hint_slot (set_hint_slot s h0) h = set_hint_slot s h
Proof
  Cases_on`s`>>simp[set_hint_slot_def]
QED

Theorem set_hint_slot_hint_slot[simp]:
  set_hint_slot s (hint_slot s) = s
Proof
  Cases_on`s`>>simp[set_hint_slot_def,hint_slot_def]
QED

Theorem dec_set_core_slot[simp]:
  dec (set_core_slot s b) = dec s
Proof
  Cases_on`s`>>simp[set_core_slot_def,dec_def]
QED

Theorem slot_bound_set_core_slot[simp]:
  slot_bound (set_core_slot s b) n ⇔ slot_bound s n
Proof
  Cases_on`s`>>simp[set_core_slot_def,slot_bound_def]
QED

Theorem dec_set_hint_slot[simp]:
  dec (set_hint_slot s h) = dec s
Proof
  Cases_on`s`>>simp[set_hint_slot_def,dec_def]
QED

Theorem slot_bound_set_hint_slot[simp]:
  slot_bound (set_hint_slot s h) n ⇔ slot_bound s n
Proof
  Cases_on`s`>>simp[set_hint_slot_def,slot_bound_def]
QED

Theorem core_slot_set_hint_slot[simp]:
  core_slot (set_hint_slot s h) = core_slot s
Proof
  Cases_on`s`>>simp[set_hint_slot_def,core_slot_def]
QED

Theorem slot_CASE_default:
  (case s of
     Empty => x
   | Stored cs vs d mc sm b h => f (Stored cs vs d mc sm b h)) =
  if s = Empty then x else f s
Proof
  Cases_on`s`>>simp[]
QED

Theorem slot_bound_enc:
  slot_bound (enc c b h) n ⇔ EVERY (λ(i,v). v < n) (FST c)
Proof
  PairCases_on`c`>>
  simp[enc_def,slot_bound_def,mlvectorTheory.length_def,mlvectorTheory.sub_def,
    EVERY_EL,EL_MAP,pairTheory.ELIM_UNCURRY]
QED

Theorem slot_bound_mono:
  slot_bound s n ∧ n ≤ m ⇒ slot_bound s m
Proof
  Cases_on`s`>>rw[slot_bound_def]>>
  first_x_assum drule>>
  simp[]
QED

Theorem max_var_bound:
  ∀l. EVERY (λ(i,v). v < max_var l + 1) l
Proof
  Induct>>
  simp[max_var_def,FORALL_PROD]>>
  rw[]
  >- simp[MAX_DEF]>>
  irule MONO_EVERY>>
  first_x_assum (irule_at Any)>>
  simp[FORALL_PROD,MAX_DEF]
QED

Theorem slot_bound_enc_max_var:
  slot_bound (enc c b h) (max_var (FST c) + 1)
Proof
  simp[slot_bound_enc,max_var_bound]
QED

Theorem max_var_not:
  max_var (FST (not c)) = max_var (FST c)
Proof
  PairCases_on`c`>>
  simp[not_def]>>
  Induct_on`c0`>>
  simp[max_var_def,FORALL_PROD]
QED

(* Linear combinations *)

Theorem lmerge_eq:
  ∀xs ys. lmerge xs ys = FST (add_lists xs ys)
Proof
  ho_match_mp_tac lmerge_ind>>
  rpt strip_tac>>
  simp[Once lmerge_def]>>
  Cases_on`xs`>>Cases_on`ys`>>
  simp[add_lists_def]>>
  rename1`add_lists (x::xr) (y::yr)`>>
  PairCases_on`x`>>PairCases_on`y`>>
  gvs[add_lists_def,smallnum_lt_def,smallint_add_def,smallint_eq_def]>>
  rw[UNCURRY,add_terms_def]
QED

Theorem vterms_eq:
  ∀cs vs i k.
  vterms cs vs i k =
  GENLIST (λj. (k * sub cs (i + j), sub vs (i + j))) (length vs - i)
Proof
  ho_match_mp_tac vterms_ind>>
  rw[]>>
  simp[Once vterms_def,smallnum_lt_vec_def,smallnum_add_vec_def,
    smallint_mul_def]>>
  rw[]
  >- (
    `length vs − i = SUC (length vs − (i + 1))` by decide_tac>>
    pop_assum SUBST1_TAC>>
    simp[GENLIST_CONS,combinTheory.o_DEF,ADD1])>>
  `length vs − i = 0` by decide_tac>>
  simp[]
QED

Theorem vterms_cons:
  i < length vs ⇒
  vterms cs vs i k = (k * sub cs i, sub vs i)::vterms cs vs (i + 1) k
Proof
  simp[Once vterms_def,smallnum_lt_vec_def,smallnum_add_vec_def,
    smallint_mul_def]
QED

Theorem vterms_nil:
  ¬(i < length vs) ⇒ vterms cs vs i k = []
Proof
  simp[Once vterms_def,smallnum_lt_vec_def]
QED

Theorem vmerge_eq:
  ∀cs1 vs1 i k1 cs2 vs2 j k2.
  vmerge cs1 vs1 i k1 cs2 vs2 j k2 =
  lmerge (vterms cs1 vs1 i k1) (vterms cs2 vs2 j k2)
Proof
  ho_match_mp_tac vmerge_ind>>
  rpt strip_tac>>
  simp[Once vmerge_def,smallnum_lt_vec_def,smallnum_add_vec_def,
    smallnum_lt_def,smallint_mul_def,smallint_add_def,smallint_eq_def]>>
  rw[]>>
  simp[vterms_cons,vterms_nil]>>
  simp[SimpRHS,Once lmerge_def,smallnum_lt_def,smallint_add_def,
    smallint_eq_def]
QED

Theorem abs_sum_eq:
  ∀l acc. abs_sum l acc = acc + &lslack l
Proof
  Induct>>
  simp[abs_sum_def,lslack_def,FORALL_PROD,smallint_lt_def,smallint_sub_def,
    smallint_add_def]>>
  rw[]>>
  intLib.ARITH_TAC
QED

(* The scaled terms of a stored operand, read from its vectors *)
Theorem vterms_multiply:
  wf_slot (Stored cs vs d mc sm b h) ⇒
  vterms cs vs (vstart vs k) (&k) =
  FST (multiply (dec (Stored cs vs d mc sm b h)) k)
Proof
  rw[vterms_eq,vstart_def,multiply_def,dec_def,wf_slot_def,
    dec_terms_GENLIST,MAP_GENLIST,combinTheory.o_DEF]>>
  simp[Once integerTheory.INT_MUL_COMM]
QED

Theorem lincomb_r1_eq:
  ∀sks.
  EVERY (λ(s,k). wf_slot s ∧ s ≠ Empty) sks ⇒
  lincomb_r1 sks =
  bal_round lmerge (MAP (λ(s,k). FST (multiply (dec s) k)) sks)
Proof
  ho_match_mp_tac lincomb_r1_ind>>
  rw[lincomb_r1_def,bal_round_def]
  >- (
    Cases_on`s1`>>Cases_on`s2`>>
    gvs[vmerge_eq]>>
    imp_res_tac vterms_multiply>>
    simp[])>>
  Cases_on`s`>>gvs[]>>
  imp_res_tac vterms_multiply>>
  simp[]
QED

(* Bounds on the merged lists: their sum of absolute coefficients is at
  most their operands', and their variables are their operands' *)
Theorem lmerge_lslack:
  ∀xs ys. lslack (lmerge xs ys) ≤ lslack xs + lslack ys
Proof
  rpt gen_tac>>
  simp[lmerge_eq]>>
  Cases_on`add_lists xs ys`>>
  drule add_lists_lslack>>
  simp[]
QED

Theorem lmerge_vars:
  ∀xs ys.
  EVERY (λ(c,v). v < n) xs ∧ EVERY (λ(c,v). v < n) ys ⇒
  EVERY (λ(c,v). v < n) (lmerge xs ys)
Proof
  ho_match_mp_tac lmerge_ind>>
  rpt strip_tac>>
  simp[Once lmerge_def]>>
  Cases_on`xs`>>Cases_on`ys`>>gvs[]>>
  rename1`x::lmerge xr (y::yr)`>>
  PairCases_on`x`>>PairCases_on`y`>>
  gvs[]>>
  rw[]
QED

Theorem lmerge_round_lslack:
  ∀L. SUM (MAP lslack (lmerge_round L)) ≤ SUM (MAP lslack L)
Proof
  ho_match_mp_tac lmerge_round_ind>>
  rw[lmerge_round_def]>>
  rename1`lmerge x y`>>
  qspecl_then[`x`,`y`] assume_tac lmerge_lslack>>
  decide_tac
QED

Theorem lmerge_round_vars:
  ∀L.
  EVERY (EVERY (λ(c,v). v < n)) L ⇒
  EVERY (EVERY (λ(c,v). v < n)) (lmerge_round L)
Proof
  ho_match_mp_tac lmerge_round_ind>>
  rw[lmerge_round_def,lmerge_vars]
QED

Theorem bal_lmerge_lslack:
  ∀L. lslack (bal_lmerge L) ≤ SUM (MAP lslack L)
Proof
  ho_match_mp_tac bal_lmerge_ind>>
  rw[]>>
  simp[Once bal_lmerge_def]>>
  Cases_on`L`
  >- simp[lslack_def]>>
  rename1`_::rest`>>
  Cases_on`rest`>>gvs[]>>
  rename1`lmerge_round (x::y::zs)`>>
  irule LESS_EQ_TRANS>>
  first_x_assum (irule_at Any)>>
  qspec_then`x::y::zs` mp_tac lmerge_round_lslack>>
  simp[]
QED

Theorem bal_lmerge_vars:
  ∀L.
  EVERY (EVERY (λ(c,v). v < n)) L ⇒
  EVERY (λ(c,v). v < n) (bal_lmerge L)
Proof
  ho_match_mp_tac bal_lmerge_ind>>
  rw[]>>
  simp[Once bal_lmerge_def]>>
  Cases_on`L`>>gvs[]>>
  rename1`_::rest`>>
  Cases_on`rest`>>gvs[]>>
  first_x_assum irule>>
  irule lmerge_round_vars>>
  simp[]
QED

Theorem slot_bound_multiply_vars:
  wf_slot s ∧ slot_bound s n ⇒
  EVERY (λ(c,v). v < n) (FST (multiply (dec s) k))
Proof
  Cases_on`s`>>
  rw[dec_def,multiply_def,slot_bound_def,wf_slot_def,dec_terms_GENLIST,
    EVERY_MAP,EVERY_GENLIST]
QED

Theorem lincomb_bound_sum:
  ∀sks g dd g' dd'.
  EVERY (λ(s,k). wf_slot s) sks ∧
  lincomb_bound sks g dd = SOME (g',dd') ⇒
  g' = g + SUM (MAP (λ(s,k). k * lslack (FST (dec s))) sks) ∧
  EVERY (λ(s,k). s ≠ Empty ∧ k < 536870912) sks
Proof
  Induct>>
  simp[lincomb_bound_def,FORALL_PROD]>>
  qx_gen_tac`s`>>qx_gen_tac`k`>>
  rpt gen_tac>>
  namedCases_on`s`["","cs vs d mc sm b h"]>>
  simp[lincomb_bound_def]>>
  rw[]>>
  first_x_assum drule_all>>
  strip_tac>>
  `lslack (FST (dec (Stored cs vs d mc sm b h))) = sm` by
    fs[wf_slot_def,dec_def]>>
  simp[]
QED

(* The first round's lists: their sum of absolute coefficients is at most
  that of the scaled operands, and their variables are the operands' *)
Theorem lincomb_r1_bounds:
  EVERY (λ(s,k). wf_slot s ∧ s ≠ Empty ∧ slot_bound s n) sks ⇒
  SUM (MAP lslack (lincomb_r1 sks)) ≤
    SUM (MAP (λ(s,k). k * lslack (FST (dec s))) sks) ∧
  EVERY (EVERY (λ(c,v). v < n)) (lincomb_r1 sks)
Proof
  strip_tac>>
  `EVERY (λ(s,k). wf_slot s ∧ s ≠ Empty) sks` by
    (fs[EVERY_MEM,FORALL_PROD]>>metis_tac[])>>
  simp[lincomb_r1_eq,GSYM lmerge_round_eq]>>
  conj_tac
  >- (
    irule LESS_EQ_TRANS>>
    irule_at Any lmerge_round_lslack>>
    simp[MAP_MAP_o,combinTheory.o_DEF,LAMBDA_PROD,lslack_multiply])>>
  irule lmerge_round_vars>>
  simp[EVERY_MAP]>>
  irule EVERY_MONOTONIC>>
  qpat_x_assum`EVERY (λ(s,k). _ ∧ _ ∧ slot_bound _ _) _` (irule_at Any)>>
  simp[FORALL_PROD,slot_bound_multiply_vars]
QED

(* The sums that lincomb_bound accumulates: those of k·sm and of k·d, so
  that twice the second less the first is the sum of 2·degree − Σ|c|
  over the scaled operands *)
Theorem lincomb_bound_SOME:
  ∀sks g dd g' dd'.
  EVERY (λ(s,k). wf_slot s) sks ∧
  lincomb_bound sks g dd = SOME (g',dd') ⇒
  EVERY (λ(s,k). s ≠ Empty) sks ∧
  FOLDR (λc a. 2 * SND c - &lslack (FST c) + a) 0
    (MAP (λ(s,k). multiply (dec s) k) sks) =
  2 * (dd' - dd) - (&g' - &g)
Proof
  Induct>>
  simp[lincomb_bound_def,FORALL_PROD]>>
  qx_gen_tac`s`>>qx_gen_tac`k`>>
  rpt gen_tac>>
  namedCases_on`s`["","cs vs d mc sm b h"]>>
  simp[lincomb_bound_def]>>
  rw[]>>
  first_x_assum drule_all>>
  strip_tac>>
  simp[lslack_multiply]>>
  `lslack (FST (dec (Stored cs vs d mc sm b h))) = sm` by
    fs[wf_slot_def,dec_def]>>
  `SND (multiply (dec (Stored cs vs d mc sm b h)) k) = &k * d` by
    rw[multiply_def,dec_def,integerTheory.INT_MUL_COMM]>>
  simp[GSYM integerTheory.INT_ADD]>>
  qabbrev_tac`kd = &k * d`>>
  qabbrev_tac`ks = k * sm`>>
  intLib.ARITH_TAC
QED

(* The terms of a balanced sum are the balanced merge of its operands' *)
Theorem FST_bal_add:
  ∀L. FST (bal_add L) = bal_lmerge (MAP FST L)
Proof
  gen_tac>>
  `∀x y. FST (add x y) = lmerge (FST x) (FST y)` by (
    Cases>>Cases>>
    simp[add_def,lmerge_eq,UNCURRY])>>
  drule bal_hom>>
  simp[bal_add_eq,bal_lmerge_eq]
QED

(* Merging the stored operands from their vectors is their balanced sum,
  with the degree from the Σ|c| identity *)
Theorem lincomb_merge_eq:
  EVERY (λ(s,k). wf_slot s) sks ∧
  lincomb_bound sks 0 0 = SOME (g,dd) ⇒
  bal_add (MAP (λ(s,k). multiply (dec s) k) sks) =
  (bal_lmerge (lincomb_r1 sks),
   merge_degree dd (&g) (bal_lmerge (lincomb_r1 sks)))
Proof
  strip_tac>>
  drule_all lincomb_bound_SOME>>
  strip_tac>>
  `EVERY (λ(s,k). wf_slot s ∧ s ≠ Empty) sks` by
    (fs[EVERY_MEM,FORALL_PROD]>>metis_tac[])>>
  qabbrev_tac`L = MAP (λ(s,k). multiply (dec s) k) sks`>>
  `FST (bal_add L) = bal_lmerge (lincomb_r1 sks)` by
    simp[FST_bal_add,lincomb_r1_eq,bal_lmerge_eq,bal_bal_round,Abbr`L`,
      MAP_MAP_o,combinTheory.o_DEF,LAMBDA_PROD]>>
  qspec_then`L` assume_tac bal_add_degree_lslack>>
  Cases_on`bal_add L`>>
  gvs[merge_degree_def,abs_sum_eq]>>
  rename1`2 * r − &lslack l`>>
  `&g − &lslack l = 2 * (dd − r)` by intLib.ARITH_TAC>>
  simp[integerTheory.INT_DIV_LMUL]
QED

Theorem lincomb_eval_eq:
  EVERY (λ(s,k). wf_slot s) sks ⇒
  lincomb_eval vb sks ncs = lincomb_slow sks ncs
Proof
  strip_tac>>
  `∀g dd.
    lincomb_bound sks 0 0 = SOME (g,dd) ⇒
    bal_add ((bal_lmerge (lincomb_r1 sks),
      merge_degree dd (&g) (bal_lmerge (lincomb_r1 sks)))::ncs) =
    lincomb_slow sks ncs` by (
    rw[lincomb_slow_def]>>
    drule_all lincomb_merge_eq>>
    simp[])>>
  simp[lincomb_eval_def]>>
  rpt TOP_CASE_TAC>>
  gvs[]>>
  rename1`bal_add ((vterms cs vs (vstart vs k) (&k),&k * d)::ncs)`>>
  imp_res_tac vterms_multiply>>
  `∀x. bal_add [x] = x` by simp[Once bal_add_def]>>
  simp[lincomb_slow_def]>>
  simp[dec_def,multiply_def]>>
  rw[]>>
  `&k * d = d * &k` by simp[integerTheory.INT_MUL_COMM]>>
  simp[]
QED

(* RUP *)

Theorem dm_rel_grow_assg:
  dm_rel dm dml b ∧
  grow_assg dml b sz = (dml',b') ⇒
  (∃dm'. dm_rel dm' dml' b') ∧
  sz ≤ LENGTH dml' ∧ LENGTH dml ≤ LENGTH dml'
Proof
  rw[grow_assg_def]>>
  gvs[]>>
  metis_tac[dm_rel_FEMPTY_REPLICATE]
QED

Theorem grow_assg_LENGTH:
  grow_assg dml b sz = (dml',b') ⇒
  sz ≤ LENGTH dml' ∧ LENGTH dml ≤ LENGTH dml'
Proof
  rw[grow_assg_def]>>
  simp[]
QED

Theorem stamps_ok_grow_assg:
  stamps_ok dml b ∧
  grow_assg dml b sz = (dml',b') ⇒
  stamps_ok dml' b'
Proof
  rw[grow_assg_def]>>
  simp[]
QED

Theorem max_coeff_MEM:
  ∀ls i n. MEM (i,n) ls ⇒ Num (ABS i) ≤ max_coeff ls
Proof
  Induct>>
  gvs[max_coeff_def,FORALL_PROD]>>
  rw[]>>
  res_tac>>
  gvs[]
QED

Theorem max_coeff_lslack:
  ∀l. max_coeff l ≤ lslack l
Proof
  Induct>>
  simp[max_coeff_def,lslack_def,FORALL_PROD]>>
  fs[lslack_def]
QED

(* The metadata of a well-formed slot, read off its coefficient vector *)
Theorem wf_slot_sm:
  wf_slot (Stored cs vs d mc sm b h) ⇒
  sm = SUM (GENLIST (λj. Num (ABS (sub cs j))) (length cs)) ∧ mc ≤ sm
Proof
  rw[wf_slot_def,max_coeff_lslack]>>
  simp[lslack_def,dec_terms_GENLIST,MAP_GENLIST,combinTheory.o_DEF]
QED

Theorem wf_slot_coeff:
  wf_slot (Stored cs vs d mc sm b h) ∧ j < length cs ⇒
  Num (ABS (sub cs j)) ≤ mc ∧ mc ≤ sm
Proof
  strip_tac>>
  drule wf_slot_sm>>
  rw[]>>
  gvs[wf_slot_def]>>
  irule max_coeff_MEM>>
  qexists_tac`sub vs j`>>
  simp[dec_terms_GENLIST,MEM_GENLIST]>>
  metis_tac[]
QED

Theorem rup_pass1_acc:
  ∀xs acc ys a y.
    rup_pass1 dm xs 0 [] = (a,y) ⇒
    rup_pass1 dm xs acc ys = (acc + a, y ++ ys)
Proof
  Induct>>
  simp[rup_pass1_def,FORALL_PROD]>>
  rpt gen_tac>>
  Cases_on`rup_pass1 dm xs 0 []`>>
  fs[]>>
  Cases_on`FLOOKUP dm p_2`>>
  simp[]>>
  rw[]
QED

Theorem rup_pass1_append:
  ∀xs acc ys zs.
    rup_pass1 dm (xs ++ zs) acc ys =
    rup_pass1 dm zs (FST (rup_pass1 dm xs acc ys)) (SND (rup_pass1 dm xs acc ys))
Proof
  Induct>>
  simp[rup_pass1_def,FORALL_PROD]>>
  rw[]>>
  Cases_on`FLOOKUP dm p_2`>>
  simp[]>>
  rename1`FLOOKUP dm p_2 = SOME v`>>
  Cases_on`v`>>simp[]
QED

Theorem rup_pass1_ys_MEM:
  ∀xs acc ys k i n.
    MEM (k,i,n) (SND (rup_pass1 dm xs acc ys)) ⇒
    MEM (k,i,n) ys ∨ (MEM (i,n) xs ∧ k = Num (ABS i))
Proof
  Induct>>
  simp[rup_pass1_def,FORALL_PROD]>>
  rpt gen_tac>>
  Cases_on`FLOOKUP dm p_2`>>
  simp[]
  >- (
    strip_tac>>
    first_x_assum drule>>
    rw[]>>
    gvs[])>>
  rename1`FLOOKUP dm p_2 = SOME v`>>
  Cases_on`v`>>
  simp[]>>
  strip_tac>>
  first_x_assum drule>>
  rw[]>>
  gvs[]
QED

Theorem rup_pass2_no_prop:
  ∀ys assg max l mc.
    EVERY (λ(k,i,n). k ≤ mc) ys ∧ l + mc ≤ max ⇒
    rup_pass2 assg max ys l = SOME assg
Proof
  Induct>>
  simp[rup_pass2_def,FORALL_PROD]>>
  rw[]>>
  last_x_assum irule>>
  qexists_tac`mc`>>
  gvs[]
QED

Theorem dm_rel_update:
  dm_rel dm assg b ∧ x < LENGTH assg ⇒
  dm_rel (dm |+ (x,v)) (LUPDATE (if v then b + 1 else b) x assg) b
Proof
  rw[dm_rel_def,FLOOKUP_UPDATE,any_el_ALT,EL_LUPDATE]>>
  Cases_on`x = n`>>
  gvs[]
QED

Theorem rup_pass1_TAKE_SUC:
  i < LENGTH l ⇒
  rup_pass1 dm (TAKE (SUC i) l) 0 [] =
  (FST (rup_pass1 dm (TAKE i l) 0 []) + FST (rup_pass1 dm [EL i l] 0 []),
   SND (rup_pass1 dm [EL i l] 0 []) ++ SND (rup_pass1 dm (TAKE i l) 0 []))
Proof
  strip_tac>>
  simp[GSYM SNOC_EL_TAKE,SNOC_APPEND,rup_pass1_append]>>
  Cases_on`rup_pass1 dm (TAKE i l) 0 []`>>
  Cases_on`rup_pass1 dm [EL i l] 0 []`>>
  drule rup_pass1_acc>>
  simp[]
QED

Theorem rup_pass1_one_dm_rel:
  dm_rel dm assg b ∧ n < LENGTH assg ⇒
  rup_pass1 dm [(c,n)] 0 [] =
  if EL n assg < b then (Num (ABS c),[(Num (ABS c),c,n)])
  else if (EL n assg = b + 1 ⇔ 0 ≤ c) then (Num (ABS c),[])
  else (0,[])
Proof
  strip_tac>>
  `(FLOOKUP dm n = NONE ⇔ EL n assg < b) ∧
   (FLOOKUP dm n = SOME F ⇔ EL n assg = b) ∧
   (FLOOKUP dm n = SOME T ⇔ EL n assg = b + 1)` by
    gvs[dm_rel_def,any_el_ALT]>>
  simp[rup_pass1_def]>>
  Cases_on`FLOOKUP dm n`>>
  gvs[]>>
  rename1`FLOOKUP dm n = SOME v`>>
  Cases_on`v`>>
  gvs[]>>
  Cases_on`c < 0`>>
  gvs[GSYM integerTheory.INT_NOT_LT]
QED

Theorem rup_pass1_slot_thm:
  ∀assg b cs vs lim i acc l r pre.
    cs = Vector (MAP FST l) ∧ vs = Vector (MAP SND l) ∧
    dm_rel dm assg b ∧ i ≤ LENGTH l ∧
    (∀j. j < i ⇒ SND (EL j l) < LENGTH assg) ∧
    rup_pass1_slot assg b cs vs lim i acc = (r,pre) ⇒
    pre ∧
    (r < lim ⇒ r = acc + FST (rup_pass1 dm (TAKE i l) 0 [])) ∧
    (lim ≤ r ⇒ lim ≤ acc + FST (rup_pass1 dm (TAKE i l) 0 []))
Proof
  ho_match_mp_tac rup_pass1_slot_ind>>
  rpt gen_tac>>
  strip_tac>>
  rpt gen_tac>>
  strip_tac>>
  qpat_x_assum`rup_pass1_slot _ _ _ _ _ _ _ = _` mp_tac>>
  simp[Once rup_pass1_slot_def]>>
  IF_CASES_TAC
  >- (
    rw[]>>
    simp[])>>
  IF_CASES_TAC
  >- (
    rw[]>>
    gvs[rup_pass1_def])>>
  gvs[mlvectorTheory.sub_def,EL_MAP]>>
  `SND (EL (i-1) l) < LENGTH assg` by simp[]>>
  simp[]>>
  strip_tac>>
  qpat_x_assum`∀l' r pre. _` (qspec_then`l` mp_tac)>>
  simp[]>>
  strip_tac>>
  `i - 1 < LENGTH l` by simp[]>>
  drule_then (qspec_then`dm` mp_tac) rup_pass1_TAKE_SUC>>
  `SUC (i - 1) = i` by simp[]>>
  Cases_on`EL (i-1) l`>>
  rename1`EL (i-1) l = (c,n)`>>
  gvs[EL_MAP]>>
  drule_then (drule_then (qspec_then`c` assume_tac)) rup_pass1_one_dm_rel>>
  simp[]>>
  strip_tac>>
  Cases_on`EL n assg < b`>>
  Cases_on`(EL n assg = b + 1 ⇔ 0 ≤ c)`>>
  gvs[]
QED

Theorem rup_pass2_slot_thm:
  ∀assg b max cs vs l0 i l dme dm0.
    cs = Vector (MAP FST l) ∧ vs = Vector (MAP SND l) ∧
    dm_rel dme assg b ∧ dm0 SUBMAP dme ∧ i ≤ LENGTH l ∧
    (∀j. j < i ⇒ SND (EL j l) < LENGTH assg) ⇒
    ∃assg' dm'.
      rup_pass2_slot assg b max cs vs l0 i = (assg',T) ∧
      rup_pass2 dme max (SND (rup_pass1 dm0 (TAKE i l) 0 [])) l0 = SOME dm' ∧
      dm_rel dm' assg' b ∧ LENGTH assg' = LENGTH assg
Proof
  ho_match_mp_tac rup_pass2_slot_ind>>
  rpt gen_tac>>
  strip_tac>>
  rpt gen_tac>>
  strip_tac>>
  simp[Once rup_pass2_slot_def]>>
  IF_CASES_TAC
  >- gvs[rup_pass1_def,rup_pass2_def]>>
  gvs[mlvectorTheory.sub_def,EL_MAP]>>
  `SND (EL (i-1) l) < LENGTH assg` by simp[]>>
  `i - 1 < LENGTH l` by simp[]>>
  drule_then (qspec_then`dm0` assume_tac) rup_pass1_TAKE_SUC>>
  `SUC (i - 1) = i` by simp[]>>
  Cases_on`EL (i-1) l`>>
  rename1`EL (i-1) l = (c,n)`>>
  gvs[EL_MAP]>>
  `(FLOOKUP dme n = NONE ⇔ EL n assg < b)` by gvs[dm_rel_def,any_el_ALT]>>
  Cases_on`FLOOKUP dm0 n`
  >- (
    simp[rup_pass1_def,rup_pass2_def]>>
    IF_CASES_TAC
    >- (
      simp[]>>
      qpat_x_assum`EL n assg < b ∧ _ ⇒ _` mp_tac>>
      simp[]>>
      disch_then (qspecl_then [`l`,`dme |+ (n,0 ≤ c)`,`dm0`] mp_tac)>>
      impl_tac
      >- (
        simp[dm_rel_update]>>
        irule SUBMAP_TRANS>>
        qexists_tac`dme`>>
        simp[SUBMAP_FUPDATE_EXTENDED]>>
        gvs[flookup_thm])>>
      strip_tac>>
      `i - 1 < LENGTH l` by simp[]>>
      gvs[EL_MAP])>>
    qpat_x_assum`¬(EL n assg < b) ∨ _ ⇒ _` mp_tac>>
    simp[]>>
    disch_then (qspecl_then [`l`,`dme`,`dm0`] mp_tac)>>
    simp[])>>
  rename1`FLOOKUP dm0 n = SOME v`>>
  `FLOOKUP dme n = SOME v` by metis_tac[FLOOKUP_SUBMAP]>>
  `SND (rup_pass1 dm0 [(c,n)] 0 []) = []` by (
    Cases_on`v`>>
    simp[rup_pass1_def])>>
  gvs[]
QED

(* every variable of the constraint is within the assignment *)
Theorem update_assg_slot_thm:
  dm_rel dm assg b ∧
  EVERY (λ(i,n). n < LENGTH assg) (FST c) ⇒
  ∃res assg'.
    update_assg_slot assg b (enc c b0 h) = (res,assg',T) ∧
    LENGTH assg' = LENGTH assg ∧
    case update_assg dm c of
      NONE => res ∧ assg' = assg
    | SOME dm' => ¬res ∧ dm_rel dm' assg' b
Proof
  Cases_on`c`>>
  rename1`(l,d)`>>
  rw[enc_def,update_assg_slot_def,update_assg_def,mlvectorTheory.length_def]>>
  `∀j. j < LENGTH l ⇒ SND (EL j l) < LENGTH assg` by (
    rw[]>>
    gvs[EVERY_EL]>>
    first_x_assum drule>>
    Cases_on`EL j l`>>
    simp[])>>
  rpt (pairarg_tac>>gvs[])>>
  rename1`rup_pass1_slot _ _ _ _ _ _ _ = (mx,pre)`>>
  rename1`rup_pass1 dm l 0 [] = (smx,ys)`>>
  rename1`rup_pass2_slot _ _ _ _ _ _ _ = (assg2,pre2)`>>
  qspecl_then [`assg`,`b`,`Vector (MAP FST l)`,`Vector (MAP SND l)`,
    `Num (ABS d) + max_coeff l`,`LENGTH l`,`0`,`l`,`mx`,`pre`]
    mp_tac rup_pass1_slot_thm>>
  simp[]>>
  strip_tac>>
  Cases_on`Num (ABS d) + max_coeff l ≤ mx`
  >- (
    `rup_pass2 dm smx ys (Num (ABS d)) = SOME dm` by (
      irule rup_pass2_no_prop>>
      qexists_tac`max_coeff l`>>
      simp[EVERY_MEM,FORALL_PROD]>>
      rw[]>>
      rename1`MEM (k,i,n) ys`>>
      qspecl_then [`l`,`0`,`[]`,`k`,`i`,`n`] mp_tac rup_pass1_ys_MEM>>
      rw[]>>
      metis_tac[max_coeff_MEM])>>
    gvs[])>>
  gvs[]>>
  Cases_on`mx < Num (ABS d)`>>
  simp[]>>
  qspecl_then [`assg`,`b`,`mx`,`Vector (MAP FST l)`,`Vector (MAP SND l)`,
    `Num (ABS d)`,`LENGTH l`,`l`,`dm`,`dm`] mp_tac rup_pass2_slot_thm>>
  simp[]>>
  strip_tac>>
  gvs[]
QED

(* Copies of the two passes and of update_assg_slot for the CakeML code:
  each term is split on the sign of its coefficient, b1 = b + 1 is
  computed once, and pass 2 compares against gap = max - l and reads a
  coefficient only for an unassigned variable *)
Definition rup_pass1_fast_def:
  rup_pass1_fast (assg:num list) (b:num) b1 cs vs lim i (acc:num) =
  if lim ≤ acc then (acc,T)
  else if i = 0 then (acc,T)
  else
    let i1 = i - 1 in
    let n = sub_unsafe vs i1 in
    if n < LENGTH assg then
      let c = sub_unsafe cs i1 in
      let v = EL n assg in
      if 0 ≤ c then
        rup_pass1_fast assg b b1 cs vs lim i1
          (if v < b ∨ v = b1 then acc + Num c else acc)
      else
        rup_pass1_fast assg b b1 cs vs lim i1
          (if v = b1 then acc else acc + Num (-c))
    else (acc,F)
End

Definition rup_pass2_fast_def:
  rup_pass2_fast (assg:num list) (b:num) b1 (gap:num) cs vs i =
  if i = 0 then (assg,T)
  else
    let i1 = i - 1 in
    let n = sub_unsafe vs i1 in
    if n < LENGTH assg then
      if EL n assg < b then
        let c = sub_unsafe cs i1 in
        if 0 ≤ c then
          if gap < Num c then
            rup_pass2_fast (LUPDATE b1 n assg) b b1 gap cs vs i1
          else rup_pass2_fast assg b b1 gap cs vs i1
        else if gap < Num (-c) then
          rup_pass2_fast (LUPDATE b n assg) b b1 gap cs vs i1
        else rup_pass2_fast assg b b1 gap cs vs i1
      else rup_pass2_fast assg b b1 gap cs vs i1
    else (assg,F)
End

Definition update_assg_fast_def:
  update_assg_fast assg b s =
  case s of
    Empty => (F,assg,T)
  | Stored cs vs d mc sm core _ =>
    if d ≤ 0 then (F,assg,T)
    else
      let l = Num d in
      let lim = l + mc in
      let b1 = b + 1 in
      let (max,pre) = rup_pass1_fast assg b b1 cs vs lim (length cs) 0 in
      if lim ≤ max then (F,assg,pre)
      else if max < l then (T,assg,pre)
      else
        let (assg',pre') =
          rup_pass2_fast assg b b1 (max - l) cs vs (length cs) in
        (F,assg',pre ∧ pre')
End

Theorem rup_pass1_fast_eq:
  ∀assg b b1 cs vs lim i acc.
  b1 = b + 1 ⇒
  rup_pass1_fast assg b b1 cs vs lim i acc =
  rup_pass1_slot assg b cs vs lim i acc
Proof
  ho_match_mp_tac rup_pass1_fast_ind >> rw[] >>
  once_rewrite_tac[rup_pass1_fast_def] >>
  once_rewrite_tac[rup_pass1_slot_def] >>
  rw[] >>
  gvs[intLib.ARITH_PROVE ``∀c:int. 0 ≤ c ⇒ ABS c = c``,
      intLib.ARITH_PROVE ``∀c:int. ¬(0 ≤ c) ⇒ ABS c = -c``]
QED

Theorem rup_pass2_fast_eq:
  ∀assg b b1 gap cs vs i.
  b1 = b + 1 ∧ l ≤ max ∧ gap = max - l ⇒
  rup_pass2_fast assg b b1 gap cs vs i =
  rup_pass2_slot assg b max cs vs l i
Proof
  ho_match_mp_tac rup_pass2_fast_ind >> rw[] >>
  once_rewrite_tac[rup_pass2_fast_def] >>
  once_rewrite_tac[rup_pass2_slot_def] >>
  rw[] >>
  gvs[intLib.ARITH_PROVE ``∀c:int. 0 ≤ c ⇒ ABS c = c``,
      intLib.ARITH_PROVE ``∀c:int. ¬(0 ≤ c) ⇒ ABS c = -c``]
QED

Theorem update_assg_fast_eq:
  update_assg_fast assg b s = update_assg_slot assg b s
Proof
  Cases_on `s` >> rw[update_assg_fast_def,update_assg_slot_def] >>
  `Num i = Num (ABS i)` by intLib.ARITH_TAC >>
  simp[rup_pass1_fast_eq] >>
  rpt (pairarg_tac >> gvs[]) >>
  rw[] >>
  `rup_pass2_fast assg b (b + 1) (max' − Num (ABS i)) v v0 (length v) =
   rup_pass2_slot assg b max' v v0 (Num (ABS i)) (length v)` by
    (irule rup_pass2_fast_eq >> simp[]) >>
  gvs[]
QED

(* The reads of the passes stay within the assignment when every variable
  of the slot is below its length *)
Theorem rup_pass1_slot_pre:
  ∀i acc.
    i ≤ length cs ∧ i ≤ length vs ∧
    (∀j. j < i ⇒ sub vs j < LENGTH assg) ⇒
    SND (rup_pass1_slot assg b cs vs lim i acc)
Proof
  Induct>>
  rw[Once rup_pass1_slot_def]
QED

(* The slack found is at most acc plus the absolute coefficients read *)
Theorem rup_pass1_slot_le:
  ∀i acc.
    FST (rup_pass1_slot assg b cs vs lim i acc) ≤
    acc + SUM (GENLIST (λj. Num (ABS (sub cs j))) i)
Proof
  Induct>>
  rw[Once rup_pass1_slot_def,GENLIST,SUM_SNOC]>>
  irule LESS_EQ_TRANS>>
  first_x_assum (irule_at Any)>>
  simp[]
QED

Theorem LENGTH_rup_pass2_slot:
  ∀i assg.
    LENGTH (FST (rup_pass2_slot assg b max cs vs l i)) = LENGTH assg
Proof
  Induct>>
  rw[Once rup_pass2_slot_def]
QED

Theorem rup_pass2_slot_pre:
  ∀i assg.
    i ≤ length cs ∧ i ≤ length vs ∧
    (∀j. j < i ⇒ sub vs j < LENGTH assg) ⇒
    SND (rup_pass2_slot assg b max cs vs l i)
Proof
  Induct>>
  rw[Once rup_pass2_slot_def]
QED

Theorem LENGTH_update_assg_slot:
  LENGTH (FST (SND (update_assg_slot assg b s))) = LENGTH assg
Proof
  Cases_on`s`>>
  rw[update_assg_slot_def]>>
  rpt (pairarg_tac>>gvs[])>>
  rw[]>>
  metis_tac[LENGTH_rup_pass2_slot,FST]
QED

(* The passes write only the stamp b and b + 1 *)
Theorem stamps_ok_rup_pass2_slot:
  ∀i assg.
    stamps_ok assg b ⇒
    stamps_ok (FST (rup_pass2_slot assg b max cs vs l i)) b
Proof
  Induct>>
  rw[Once rup_pass2_slot_def]>>
  first_x_assum irule>>
  irule stamps_ok_LUPDATE>>
  rw[]
QED

Theorem stamps_ok_update_assg_slot:
  stamps_ok assg b ⇒
  stamps_ok (FST (SND (update_assg_slot assg b s))) b
Proof
  Cases_on`s`>>
  rw[update_assg_slot_def]>>
  rpt (pairarg_tac>>gvs[])>>
  rw[]>>
  metis_tac[stamps_ok_rup_pass2_slot,FST]
QED

Theorem update_assg_slot_pre:
  wf_slot s ∧ slot_bound s (LENGTH assg) ⇒
  SND (SND (update_assg_slot assg b s))
Proof
  Cases_on`s`>>
  rw[update_assg_slot_def,wf_slot_def,slot_bound_def]>>
  rpt (pairarg_tac>>gvs[])>>
  rw[]>>
  metis_tac[rup_pass1_slot_pre,rup_pass2_slot_pre,SND,LESS_EQ_REFL]
QED

(* Documentation: on a list with no repeated variable, none of them
  assigned (which is what the first pass leaves for a normalised
  constraint), the guard in rup_pass2 never fires *)
Theorem rup_pass2_compact:
  ∀ys assg.
    ALL_DISTINCT (MAP (λ(k,i,n). n) ys) ∧
    EVERY (λ(k,i,n). FLOOKUP assg n = NONE) ys ⇒
    rup_pass2 assg max ys l = rup_pass2_unguarded assg max ys l
Proof
  Induct>>
  simp[rup_pass2_def,rup_pass2_unguarded_def,FORALL_PROD]>>
  rw[]>>
  first_x_assum irule>>
  gvs[EVERY_MEM,FORALL_PROD,MEM_MAP,FLOOKUP_UPDATE]>>
  rw[]>>
  metis_tac[]
QED

(* Readers *)

Definition contr_slot_def:
  contr_slot s =
  case s of
    Empty => F
  | Stored cs vs d mc sm b _ => &sm < d
End

Theorem contr_slot_enc:
  contr_slot (enc c b h) ⇔ check_contradiction c
Proof
  PairCases_on`c`>>
  simp[contr_slot_def,enc_def,check_contradiction_thm]
QED

Definition eq_terms_def:
  eq_terms cs vs n i [] = (i = n) ∧
  eq_terms cs vs n i ((c,v)::xs) =
    (i < n ∧ sub_unsafe cs i = c ∧ sub_unsafe vs i = (v:num) ∧
     eq_terms cs vs n (i+1) xs)
End

Definition eq_slot_def:
  eq_slot ((l,d):npbc) s =
  case s of
    Empty => (l = [] ∧ d = 0)
  | Stored cs vs d' mc sm b _ => d = d' ∧ eq_terms cs vs (length cs) 0 l
End

Definition check_lslack_slot_def:
  check_lslack_slot cs n i (rhs:int) =
  if rhs ≤ 0 then F
  else if n ≤ i then T
  else check_lslack_slot cs n (i+1) (rhs - ABS (sub_unsafe cs i))
Termination
  WF_REL_TAC ‘measure (λ(cs,n,i,rhs). n - i)’
End

Definition check_imp_slot_def:
  check_imp_slot drhs cs vs n i ys rhs =
  case ys of
    [] => check_lslack_slot cs n i rhs
  | (d,y)::ys' =>
    if n ≤ i then T
    else
      let x = sub_unsafe vs i in
      if x < y then
        let rhs = rhs - ABS (sub_unsafe cs i) in
        if 0 < rhs then check_imp_slot drhs cs vs n (i+1) ys rhs
        else F
      else if y < (x:num) then
        check_imp_slot drhs cs vs n i ys' rhs
      else
        let c = sub_unsafe cs i in
        if match_sign c d then
          let rhs = rhs - imp_terms drhs c d in
          if 0 < rhs then check_imp_slot drhs cs vs n (i+1) ys' rhs
          else F
        else
          let rhs = rhs - ABS c in
          if 0 < rhs then check_imp_slot drhs cs vs n (i+1) ys rhs
          else F
Termination
  WF_REL_TAC ‘measure (λ(drhs,cs,vs,n,i,ys,rhs). (n - i) + LENGTH ys)’>>
  rw[]
End

Definition imp_slot_def:
  imp_slot s ((dls,drhs):npbc) ⇔
  drhs ≤ 0 ∨
  case s of
    Empty => F
  | Stored cs vs crhs mc sm b _ =>
    &sm < crhs ∨
    let rhs = crhs - drhs + 1 in
    0 < rhs ∧ check_imp_slot drhs cs vs (length cs) 0 dls rhs
End

Theorem eq_terms_enc:
  ∀l i.
  eq_terms (Vector (MAP FST l')) (Vector (MAP SND l')) (LENGTH l') i l ⇔
  i ≤ LENGTH l' ∧ l = DROP i l'
Proof
  Induct>>
  simp[eq_terms_def,FORALL_PROD,mlvectorTheory.sub_def,DROP_NIL]>>
  rw[]>>
  Cases_on`i < LENGTH l'`>>
  gvs[DROP_EL_CONS,EL_MAP,ADD1,DROP_LENGTH_TOO_LONG]>>
  Cases_on`EL i l'`>>
  gvs[]>>
  metis_tac[]
QED

Theorem eq_slot_enc:
  eq_slot c (enc c' b h) ⇔ c = c'
Proof
  PairCases_on`c`>>PairCases_on`c'`>>
  simp[eq_slot_def,enc_def,mlvectorTheory.length_def,eq_terms_enc]>>
  metis_tac[]
QED

Theorem check_lslack_slot_enc:
  ∀cs n i rhs.
  cs = Vector (MAP FST l) ∧ n = LENGTH l ⇒
  (check_lslack_slot cs n i rhs ⇔ check_lslack (DROP i l) rhs)
Proof
  ho_match_mp_tac check_lslack_slot_ind>>
  rw[]>>
  rw[Once check_lslack_slot_def]>>
  Cases_on`i < LENGTH l`
  >- (
    `DROP i l = EL i l :: DROP (i+1) l` by simp[DROP_EL_CONS,ADD1]>>
    Cases_on`EL i l`>>
    gvs[mlvectorTheory.sub_def,EL_MAP]>>
    simp[Once check_lslack_def]>>
    Cases_on`rhs ≤ 0`>>
    gvs[])>>
  `DROP i l = []` by simp[DROP_LENGTH_TOO_LONG]>>
  simp[Once check_lslack_def]
QED

Theorem check_imp_slot_enc:
  ∀drhs cs vs n i ys rhs.
  cs = Vector (MAP FST l) ∧ vs = Vector (MAP SND l) ∧ n = LENGTH l ⇒
  (check_imp_slot drhs cs vs n i ys rhs ⇔
    check_imp_lists drhs (DROP i l) ys rhs)
Proof
  ho_match_mp_tac check_imp_slot_ind>>
  rw[]>>
  Cases_on`ys`
  >- simp[Once check_imp_slot_def,Once check_imp_lists_def,
      check_lslack_slot_enc]>>
  rename1`check_imp_lists drhs (DROP i l) (h::ys)`>>
  PairCases_on`h`>>
  Cases_on`i < LENGTH l`
  >- (
    simp[Once check_imp_slot_def]>>
    `DROP i l = EL i l :: DROP (i+1) l` by simp[DROP_EL_CONS,ADD1]>>
    Cases_on`EL i l`>>
    gvs[mlvectorTheory.sub_def,EL_MAP]>>
    simp[Once check_imp_lists_def]>>
    rw[]>>
    gvs[]>>
    metis_tac[LESS_ANTISYM])>>
  `DROP i l = []` by simp[DROP_LENGTH_TOO_LONG]>>
  simp[Once check_imp_slot_def,Once check_imp_lists_def]
QED

Theorem imp_slot_enc:
  imp_slot (enc c b h) d ⇔ imp c d
Proof
  PairCases_on`c`>>PairCases_on`d`>>
  `∀rhs.
    check_imp_slot d1 (Vector (MAP FST c0)) (Vector (MAP SND c0))
      (LENGTH c0) 0 d0 rhs ⇔
    check_imp_lists d1 c0 d0 rhs` by
    metis_tac[check_imp_slot_enc,DROP_0]>>
  gvs[imp_slot_def,imp_def,check_trivial_def,check_imp_def,enc_def,
    mlvectorTheory.length_def,check_contradiction_thm]>>
  metis_tac[]
QED

(* The substitution's value at variable n (subst_fun s n) *)
Definition subst_fun_slot_def:
  subst_fun_slot (s:subst) n =
  case s of
    Dense lo vec =>
      if lo ≤ n ∧ n - lo < length vec then sub_unsafe vec (n - lo) else NONE
  | Sorted vec => bsearch vec n 0 (length vec)
End

Definition subst_aux_slot_def:
  subst_aux_slot s cs vs i old new (k:int) =
  if i = 0 then (old,new,k)
  else
    let i1 = i - 1 in
    let c = sub_unsafe cs i1 in
    let l = sub_unsafe vs i1 in
    case subst_fun_slot s l of
      NONE => subst_aux_slot s cs vs i1 ((c,l)::old) new k
    | SOME (INL b) =>
      subst_aux_slot s cs vs i1 old new (if is_Pos c = b then k + ABS c else k)
    | SOME (INR (Pos n)) => subst_aux_slot s cs vs i1 old ((c,n)::new) k
    | SOME (INR (Neg n)) => subst_aux_slot s cs vs i1 old ((0-c,n)::new) k
End

Definition subst_same_slot_def:
  subst_same_slot s cs vs i len =
  if i < len then
    case subst_fun_slot s (sub_unsafe vs i) of
      NONE => subst_same_slot s cs vs (i+1) len
    | SOME (INL b) =>
      is_Pos (sub_unsafe cs i) = b ∧ subst_same_slot s cs vs (i+1) len
    | SOME (INR _) => F
  else T
Termination
  WF_REL_TAC`measure (λ(s,cs,vs,i,len). len - i)`
End

Definition subst_slot_def:
  subst_slot s sl =
  case sl of
    Empty => subst (subst_fun s) ([],0)
  | Stored cs vs d mc sm b _ =>
    let (old,new,k) = subst_aux_slot s cs vs (length cs) [] [] 0 in
    let (sorted,k2) = clean_up new in
    let (result,k3) = add_lists old sorted in
    (result, d - (k + k2 + &k3))
End

Definition subst_opt_slot_def:
  subst_opt_slot s sl =
  case sl of
    Empty => NONE
  | Stored cs vs d mc sm b _ =>
    if subst_same_slot s cs vs 0 (length cs) then NONE
    else
      let res = subst_slot s sl in
      if SND res = 0 ∨ imp_slot sl res then NONE
      else SOME res
End

Theorem subst_fun_slot_thm[simp]:
  subst_fun_slot s n = subst_fun s n
Proof
  Cases_on`s`>>
  simp[subst_fun_slot_def,subst_fun_def,spt_to_vecTheory.map_lookup_def]
QED

Theorem subst_aux_APPEND:
  ∀xs.
  subst_aux f (xs ++ ys) =
    (FST (subst_aux f xs) ++ FST (subst_aux f ys),
     FST (SND (subst_aux f xs)) ++ FST (SND (subst_aux f ys)),
     SND (SND (subst_aux f xs)) + SND (SND (subst_aux f ys)))
Proof
  Induct>>
  simp[subst_aux_def,FORALL_PROD]>>
  rw[]>>
  rpt (pairarg_tac>>gvs[])>>
  every_case_tac>>gvs[]>>
  rw[]>>
  intLib.ARITH_TAC
QED

Theorem subst_aux_slot_thm:
  ∀i old new k.
  i ≤ LENGTH l ⇒
  subst_aux_slot s (Vector (MAP FST l)) (Vector (MAP SND l)) i old new k =
  (FST (subst_aux (subst_fun s) (TAKE i l)) ++ old,
   FST (SND (subst_aux (subst_fun s) (TAKE i l))) ++ new,
   SND (SND (subst_aux (subst_fun s) (TAKE i l))) + k)
Proof
  Induct>>
  rw[Once subst_aux_slot_def,subst_aux_def]>>
  `TAKE (SUC i) l = TAKE i l ++ [EL i l]` by
    simp[GSYM SNOC_EL_TAKE,SNOC_APPEND]>>
  Cases_on`EL i l`>>
  gvs[subst_aux_APPEND,subst_aux_def,mlvectorTheory.sub_def,EL_MAP]>>
  every_case_tac>>gvs[]>>
  rw[]>>
  intLib.ARITH_TAC
QED

Theorem subst_slot_enc:
  subst_slot s (enc c b h) = subst (subst_fun s) c
Proof
  PairCases_on`c`>>
  simp[subst_slot_def,enc_def,subst_def,subst_lhs_def,
    mlvectorTheory.length_def,subst_aux_slot_thm]>>
  rpt (pairarg_tac>>gvs[])
QED

Theorem subst_opt_aux_same_APPEND:
  ∀xs.
  SND (SND (SND (subst_opt_aux f (xs ++ ys)))) ⇔
  SND (SND (SND (subst_opt_aux f xs))) ∧ SND (SND (SND (subst_opt_aux f ys)))
Proof
  Induct>>
  simp[subst_opt_aux_def,FORALL_PROD]>>
  rw[]>>
  rpt (pairarg_tac>>gvs[])>>
  every_case_tac>>gvs[]>>
  metis_tac[]
QED

Theorem subst_same_slot_thm:
  ∀s cs vs i len.
  cs = Vector (MAP FST l) ∧ vs = Vector (MAP SND l) ∧ len = LENGTH l ⇒
  (subst_same_slot s cs vs i len ⇔
    SND (SND (SND (subst_opt_aux (subst_fun s) (DROP i l)))))
Proof
  ho_match_mp_tac subst_same_slot_ind>>
  rw[]>>
  simp[Once subst_same_slot_def]>>
  reverse (Cases_on`i < LENGTH l`)
  >- (
    `DROP i l = []` by simp[DROP_LENGTH_TOO_LONG]>>
    simp[subst_opt_aux_def])>>
  `DROP i l = [EL i l] ++ DROP (i+1) l` by simp[DROP_EL_CONS,ADD1]>>
  pop_assum SUBST1_TAC>>
  simp[subst_opt_aux_same_APPEND]>>
  Cases_on`EL i l`>>
  gvs[subst_opt_aux_def,mlvectorTheory.sub_def,EL_MAP]>>
  every_case_tac>>gvs[]>>
  metis_tac[]
QED

Theorem subst_opt_slot_enc:
  subst_opt_slot s (enc c b h) = subst_opt (subst_fun s) c
Proof
  PairCases_on`c`>>
  `subst_opt_slot s (enc (c0,c1) b h) =
    if subst_same_slot s (Vector (MAP FST c0)) (Vector (MAP SND c0))
      0 (LENGTH c0)
    then NONE
    else
      let res = subst_slot s (enc (c0,c1) b h) in
      if SND res = 0 ∨ imp_slot (enc (c0,c1) b h) res then NONE
      else SOME res` by
    simp[subst_opt_slot_def,enc_def,mlvectorTheory.length_def]>>
  pop_assum SUBST1_TAC>>
  `subst_same_slot s (Vector (MAP FST c0)) (Vector (MAP SND c0))
      0 (LENGTH c0) ⇔
    SND (SND (SND (subst_opt_aux (subst_fun s) c0)))` by
    metis_tac[subst_same_slot_thm,DROP_0]>>
  simp[subst_slot_enc,imp_slot_enc,subst_opt_eq,
    subst_def,subst_lhs_def]>>
  rpt (pairarg_tac>>gvs[])>>
  imp_res_tac subst_opt_aux_thm_1>>
  gvs[]
QED

(* Hashing *)

Definition h_base_def:
  h_base = 32768:num
End

Definition h_base_sq_def:
  h_base_sq = 1073741824:num
End

Definition h_mod_def:
  h_mod = 1000000009:num
End

Definition hash_term_def:
  hash_term (i:int) (n:num) =
  if i ≤ 0 then 2 * Num (ABS i) + h_base * n
  else 2 * Num (ABS i) - 1 + h_base * n
End

(* The terms folded into acc, first to last *)
Definition hash_list_def:
  (hash_list acc [] = acc:num) ∧
  (hash_list acc ((i,n)::xs) =
    hash_list ((h_base_sq * acc + hash_term i n) MOD h_mod) xs)
End

Definition hash_constraint_def:
  hash_constraint (c,n) =
  (Num (ABS n) + h_base * hash_list 0 c) MOD h_mod
End

(* As hash_list, over the terms of the slot from index i, of n *)
Definition hash_terms_slot_def:
  hash_terms_slot cs vs n i acc =
  if i < n then
    hash_terms_slot cs vs n (i+1)
      ((h_base_sq * acc + hash_term (sub_unsafe cs i) (sub_unsafe vs i))
        MOD h_mod)
  else acc
Termination
  WF_REL_TAC`measure (λ(cs,vs,n,i,acc). n - i)`
End

Definition hash_slot_def:
  hash_slot s =
  case s of
    Empty => hash_constraint ([],0)
  | Stored cs vs d mc sm b _ =>
    (Num (ABS d) + h_base * hash_terms_slot cs vs (length cs) 0 0) MOD h_mod
End

Theorem hash_terms_slot_thm:
  ∀cs vs n i acc.
  hash_terms_slot cs vs n i acc =
  hash_list acc (DROP i (GENLIST (λj. (sub cs j, sub vs j)) n))
Proof
  ho_match_mp_tac hash_terms_slot_ind>>
  rw[]>>
  rw[Once hash_terms_slot_def]
  >- simp[DROP_EL_CONS,hash_list_def,sub_unsafe_def]>>
  simp[DROP_LENGTH_TOO_LONG,hash_list_def]
QED

Theorem hash_slot_thm:
  hash_slot s = hash_constraint (dec s)
Proof
  Cases_on`s`
  >- simp[hash_slot_def,dec_def]>>
  simp[hash_slot_def,dec_def,dec_terms_GENLIST,hash_constraint_def,
    hash_terms_slot_thm]
QED

(* The table of the formula's ids *)

(* The slot s, or Empty when b asks for core constraints only and s is not one *)
Definition core_only_def:
  core_only b s = if ¬b ∨ core_slot s then s else Empty
End

(* returns the stored slot itself *)
Definition lookup_core_only_list_def:
  lookup_core_only_list b fml n = core_only b (any_el n fml Empty)
End

(* The table (hw,a,d,tbl) holds formula ids in the places of tbl, each id
  put by linear probing from the place of its slot's hash, hash MOD LENGTH
  tbl; 0 marks a free place (ids start at 1). a places are taken, d counts
  the deletions of ids below hw since tbl was built (a repeated id counts
  again; d decides the reset and the size of a rebuild, never a, and
  2 * d ≤ a), and every id below hw has been considered. A lookup reads
  the slot at each id it visits again, so tbl may hold deleted ids. *)
Definition ht_empty_def:
  ht_empty = (0n,0n,0n,[]:num list)
End

(* The place after j, of n places *)
Definition ht_next_def:
  ht_next n j = if j + 1 < n then j + 1 else 0n
End

(* Puts i in the first free place from j, trying at most fuel places *)
Definition ht_put_def:
  ht_put i tbl j fuel =
  if fuel = 0n then tbl
  else if EL j tbl = 0n then LUPDATE i j tbl
  else ht_put i tbl (ht_next (LENGTH tbl) j) (fuel - 1)
End

(* Some id from place j up to the first free place, trying at most fuel
  places, whose slot (core only, if b) matches c *)
(* c is the constraint stored in slot s *)
Definition eq_stored_def:
  eq_stored c s ⇔
  case s of
    Empty => F
  | _ => eq_slot c s
End

Theorem eq_stored_thm:
  eq_stored c s ⇔ s ≠ Empty ∧ eq_slot c s
Proof
  Cases_on`s`>>
  simp[eq_stored_def]
QED

Definition ht_mem_def:
  ht_mem b fml c tbl j fuel ⇔
  if fuel = 0n then F
  else
    let i = EL j tbl in
    if i = 0n then F
    else
      eq_stored c (lookup_core_only_list b fml i) ∨
      ht_mem b fml c tbl (ht_next (LENGTH tbl) j) (fuel - 1)
End

(* Some id in tbl, probing from the place of the hash h, whose slot (core
  only, if b) matches c *)
Definition ht_probe_def:
  ht_probe b fml c h tbl ⇔
  ht_mem b fml c tbl (h MOD LENGTH tbl) (LENGTH tbl)
End

(* The number of stored ids at the head of inds, down to the first id
  below hw *)
Definition ht_count_def:
  (ht_count fml hw [] n = n:num) ∧
  (ht_count fml hw ((i:num)::is) n =
    if i < hw then n
    else
    case any_el i fml Empty of
      Empty => ht_count fml hw is n
    | _ => ht_count fml hw is (n+1))
End

(* Inserts the stored ids at the head of inds, down to the first id
  below hw *)
Definition ht_insert_def:
  (ht_insert fml hw [] tbl = tbl) ∧
  (ht_insert fml hw ((i:num)::is) tbl =
    if i < hw then tbl
    else
    case any_el i fml Empty of
      Empty => ht_insert fml hw is tbl
    | s =>
      ht_insert fml hw is
        (ht_put i tbl (hash_slot s MOD LENGTH tbl) (LENGTH tbl)))
End

Theorem LENGTH_ht_put:
  ∀i tbl j fuel. LENGTH (ht_put i tbl j fuel) = LENGTH tbl
Proof
  ho_match_mp_tac ht_put_ind>>
  rw[]>>
  rw[Once ht_put_def]
QED

Theorem LENGTH_ht_insert:
  ∀inds tbl. LENGTH (ht_insert fml hw inds tbl) = LENGTH tbl
Proof
  Induct>>
  rw[ht_insert_def]>>
  TOP_CASE_TAC>>
  simp[LENGTH_ht_put]
QED

(* A table of m places, a of them taken, is rebuilt when there is none or
  when new ids would fill more than three quarters of its places *)
Definition ht_regrow_def:
  ht_regrow (m:num) a new ⇔ m = 0 ∨ 3 * m < 4 * (a + new)
End

(* A rebuilt table has twice as many places as live ids, live = (a - d) + new,
  and at least one *)
Definition ht_size_def:
  ht_size (a:num) d new = MAX (2 * ((a - d) + new)) 1
End

(* Inserts the stored ids of inds at or above hw, all of them below base
  (inds is decreasing), rebuilding from all of inds when ht_regrow says so;
  a rebuild puts at most a + new ≤ ht_size a d new ids, since 2 * d ≤ a, and
  records the number put as a *)
Definition ht_fill_def:
  ht_fill fml inds base (hw,a,d,tbl) =
  let new = ht_count fml hw inds 0 in
  if ht_regrow (LENGTH tbl) a new then
    (base:num, ht_count fml 0 inds 0, 0n,
      ht_insert fml 0 inds (REPLICATE (ht_size a d new) 0))
  else
    (base, a + new, d, ht_insert fml hw inds tbl)
End

(* The number of ids of ls stored in fml below hw *)
Definition ht_del_count_def:
  (ht_del_count fml hw [] n = n:num) ∧
  (ht_del_count fml hw ((i:num)::is) n =
    if i < hw then
      case any_el i fml Empty of
        Empty => ht_del_count fml hw is n
      | _ => ht_del_count fml hw is (n+1)
    else ht_del_count fml hw is n)
End

(* Before the ids ls are deleted from fml: the table is reset once the
  deletions counted exceed half of a *)
Definition ht_del_def:
  ht_del fml ls (hw,a,d,tbl) =
  if hw = 0 then (hw,a,d,tbl)
  else
    let d = ht_del_count fml hw ls d in
    if a < 2 * d then ht_empty else (hw,a,d,tbl)
End

(* Output check against the table *)

(* Marks every id from place j up to the first free place, trying at most
  fuel places, whose slot (core only) matches c *)
Definition ht_mark_def:
  ht_mark fml c tbl j fuel (mk:bool list) =
  if fuel = 0n then mk
  else
    let i = EL j tbl in
    if i = 0n then mk
    else
      ht_mark fml c tbl (ht_next (LENGTH tbl) j) (fuel - 1)
        (if eq_stored c (lookup_core_only_list T fml i)
         then LUPDATE T i mk else mk)
End

(* Every constraint of cs matches a core slot in the table *)
Definition ht_include_def:
  ht_include fml tbl cs ⇔
  EVERY (λc. ht_probe T fml c (hash_constraint c) tbl) cs
End

(* Marks every core slot in the table that matches a constraint of cs *)
Definition ht_marks_def:
  (ht_marks fml tbl [] mk = mk) ∧
  (ht_marks fml tbl (c::cs) mk =
    ht_marks fml tbl cs
      (ht_mark fml c tbl (hash_constraint c MOD LENGTH tbl) (LENGTH tbl) mk))
End

(* Every core slot below n is marked *)
Definition all_marked_def:
  all_marked fml mk n ⇔
  if n = 0 then T
  else
    let n1 = n - 1 in
    (lookup_core_only_list T fml n1 = Empty ∨ EL n1 mk) ∧
    all_marked fml mk n1
End

(* Solutions and objective *)

Definition vec_lookup_d_def:
  vec_lookup_d d vec n =
    if n < length vec then sub_unsafe vec n else d
End

(* The assignment of a cube vector (entries as for cube_dec): its
  variables set true *)
Definition cube_assg_def:
  cube_assg cv v ⇔ vec_lookup_d 0n cv v = 1
End

(* The position of the term at which the terms from p below len reach r
  under the cube vector cv (entries as for cube_dec; free variables
  contribute nothing); len when they do not reach r *)
Definition cube_scan_def:
  cube_scan cv cs vs (len:num) p (r:int) =
  if len ≤ p then len
  else
    let v = sub_unsafe vs p in
    let e = (if v < length cv then sub_unsafe cv v else 0n) in
    let p1 = smallnum_add_vec p 1 cs in
    if e = 2 then cube_scan cv cs vs len p1 r
    else
      let c = sub_unsafe cs p in
      if e = 1 then
        if 0 < c then
          (if r ≤ c then p else cube_scan cv cs vs len p1 (r - c))
        else cube_scan cv cs vs len p1 r
      else if c < 0 then
        (if r ≤ -c then p else cube_scan cv cs vs len p1 (r + c))
      else cube_scan cv cs vs len p1 r
Termination
  WF_REL_TAC`measure (λ(cv,cs,vs,len,p,r). len - p)` >>
  rw[smallnum_add_vec_def]
End

Definition cube_slot_def:
  cube_slot cv s =
  case s of
    Empty => T
  | Stored cs vs d mc sm b _ =>
    d ≤ 0 ∨
    let len = length cs in
    cube_scan cv cs vs len 0 d < len
End

(* The hint of the literal of the term with coefficient c and variable v:
  v + 1 for v, -(v + 1) for its negation *)
Definition hint_lit_def:
  hint_lit (c:int) (v:num) = if 0 < c then &(v + 1) else -&(v + 1) : int
End

(* The literal of the hint h is true under the cube vector cv (entries as
  for cube_dec) *)
Definition hint_true_def:
  hint_true cv (h:int) ⇔
  if 0 < h then vec_lookup_d 0n cv (Num (h - 1)) = 1
  else h < 0 ∧ vec_lookup_d 0n cv (Num (-1 - h)) = 0
End

(* A slot's hint is 0 or the literal of one of its terms that reaches its
  degree on its own *)
Definition hint_ok_def:
  hint_ok s ⇔
  case s of
    Empty => T
  | Stored cs vs d mc sm b h =>
    h = 0 ∨
    ∃p. p < length cs ∧ h = hint_lit (sub cs p) (sub vs p) ∧
      d ≤ ABS (sub cs p)
End

(* The check of a slot under the cube vector cv when it is core (other
  slots pass): NONE when it fails, otherwise the slot after the check. A
  slot whose hinted literal is true passes as it is; otherwise its terms
  are scanned, and the term where the scan stopped becomes its hint when
  that term reaches the degree on its own *)
Definition slot_hint_def:
  slot_hint cv s =
  case s of
    Empty => SOME s
  | Stored cs vs d mc sm b h =>
    if ¬b ∨ d ≤ 0 ∨ hint_true cv h then SOME s
    else
      let len = length cs in
      let p = cube_scan cv cs vs len 0 d in
      if len ≤ p then NONE
      else
        let c = sub_unsafe cs p in
        if d ≤ ABS c then SOME (set_hint_slot s (hint_lit c (sub_unsafe vs p)))
        else SOME s
End

(* The objective check of the assignment with cube vector cv over the
  slots ss *)
Definition check_obj_slots_def:
  check_obj_slots obj cv ss bopt =
  let new = eval_obj obj (cube_assg cv) in
  if EVERY (cube_slot cv) ss
  then
    case bopt of NONE => SOME new
    | SOME b =>
      if b = new then SOME new else NONE
  else NONE
End

Theorem cube_scan_thm:
  ∀cv cs vs len p r.
  0 < r ⇒
  (cube_scan cv cs vs len p r < len ⇔
    r ≤ &SUM (MAP (λx.
      case cube_dec (vec_lookup_d 0 cv (SND x)) of
        NONE => 0
      | SOME b => eval_term (K b) x)
      (GENLIST (λj. (sub cs (p + j), sub vs (p + j))) (len - p))))
Proof
  ho_match_mp_tac cube_scan_ind>>
  rpt gen_tac>>strip_tac>>strip_tac>>
  simp[Once cube_scan_def]>>
  Cases_on`len ≤ p`
  >- (
    `len - p = 0` by simp[]>>
    simp[integerTheory.INT_NOT_LE])>>
  gvs[smallnum_add_vec_def]>>
  `len - p = SUC (len - (p + 1))` by simp[]>>
  pop_assum SUBST1_TAC>>
  REWRITE_TAC[GENLIST_CONS]>>
  `(λj. (sub cs (j + p), sub vs (j + p))) o SUC =
    (λj. (sub cs (j + (p + 1)), sub vs (j + (p + 1))))` by
    simp[FUN_EQ_THM,ADD1]>>
  pop_assum SUBST1_TAC>>
  simp[]>>
  qmatch_goalsub_abbrev_tac`SUM (MAP _ rest)`>>
  `(if sub vs p < length cv then sub cv (sub vs p) else 0) =
    vec_lookup_d 0 cv (sub vs p)` by simp[vec_lookup_d_def]>>
  gvs[]>>
  qabbrev_tac`e = vec_lookup_d 0 cv (sub vs p)`>>
  `cube_dec e = if e = 2 then NONE else SOME (e = 1)` by simp[cube_dec_def]>>
  Cases_on`e = 2`>>gvs[]>>
  Cases_on`e = 1`>>gvs[]>>
  rw[GSYM integerTheory.INT_ADD,integerTheory.Num_EQ_ABS]>>
  qmatch_goalsub_abbrev_tac`&SUM ls`>>
  `0 ≤ &SUM ls` by simp[]>>
  Cases_on`r ≤ ABS (sub cs p)`>>
  gvs[integerTheory.INT_ABS,integerTheory.INT_NOT_LE,
    intLib.ARITH_PROVE ``∀a b:int. (0 < a - b ⇔ b < a) ∧ (0 < a + b ⇔ -b < a)``,
    intLib.ARITH_PROVE ``∀c:int. 0 < c ⇒ (c < 0 ⇔ F)``]>>
  intLib.ARITH_TAC
QED

(* A scan returns a position, or len when it finds no witness *)
Theorem cube_scan_le:
  ∀cv cs vs len p r. cube_scan cv cs vs len p r ≤ len
Proof
  ho_match_mp_tac cube_scan_ind>>
  rpt gen_tac>>strip_tac>>
  simp[Once cube_scan_def]>>
  rw[]>>
  gvs[smallnum_add_vec_def]
QED

Theorem cube_slot_thm:
  cube_slot cv s ⇔ check_cube (vec_lookup_d 0 cv) (dec s)
Proof
  Cases_on`s`
  >- simp[cube_slot_def,dec_def,check_cube_correct]>>
  rename1`Stored cs vs d mc sm b h`>>
  simp[cube_slot_def,dec_def,dec_terms_GENLIST,check_cube_correct]>>
  Cases_on`d ≤ 0`
  >- (simp[]>>intLib.ARITH_TAC)>>
  `0 < d` by intLib.ARITH_TAC>>
  simp[cube_scan_thm]
QED

(* A slot whose hinted literal is true passes the cube check *)
Theorem hint_ok_hint_true:
  hint_ok (Stored cs vs d mc sm b h) ∧ hint_true cv h ⇒
  cube_slot cv (Stored cs vs d mc sm b h)
Proof
  rw[hint_ok_def]
  >- gvs[hint_true_def]>>
  simp[cube_slot_thm,dec_def,dec_terms_GENLIST,check_cube_correct]>>
  qmatch_goalsub_abbrev_tac`SUM (MAP f _)`>>
  `f (sub cs p, sub vs p) = Num (ABS (sub cs p))` by (
    Cases_on`0 < sub cs p`>>
    gvs[Abbr`f`,hint_true_def,hint_lit_def,cube_dec_def,eval_term_def]>>
    `&(sub vs p + 1) − 1 = &(sub vs p) : int` by intLib.ARITH_TAC>>
    gvs[]>>
    Cases_on`sub cs p < 0`>>
    gvs[]>>
    intLib.ARITH_TAC)>>
  `f (sub cs p, sub vs p) ≤
    SUM (MAP f (GENLIST (λj. (sub cs j,sub vs j)) (length cs)))` by (
    irule SUM_MAP_MEM_bound>>
    simp[MEM_GENLIST]>>
    metis_tac[])>>
  qmatch_goalsub_abbrev_tac`&SUM ls`>>
  `Num (ABS (sub cs p)) ≤ SUM ls` by gvs[]>>
  intLib.ARITH_TAC
QED

(* The hinted check changes only the hint *)
Theorem slot_hint_set_hint_slot:
  slot_hint cv s = SOME s' ⇒ ∃h. s' = set_hint_slot s h
Proof
  Cases_on`s`>>
  rw[slot_hint_def]>>
  gvs[AllCaseEqs(),set_hint_slot_def]
QED

Theorem hint_ok_simps[simp]:
  hint_ok Empty ∧ hint_ok (enc c b 0) ∧
  (hint_ok (set_core_slot s b) ⇔ hint_ok s)
Proof
  Cases_on`c`>>Cases_on`s`>>
  simp[hint_ok_def,enc_def,set_core_slot_def]
QED

Theorem slot_hint_hint_ok:
  hint_ok s ∧ slot_hint cv s = SOME s' ⇒ hint_ok s'
Proof
  Cases_on`s`>>
  rw[slot_hint_def]>>
  gvs[AllCaseEqs(),set_hint_slot_def]>>
  rw[hint_ok_def]>>
  metis_tac[NOT_LESS_EQUAL]
QED

(* The hinted check is the check of the core slot *)
Theorem slot_hint_NONE:
  hint_ok s ⇒
  (slot_hint cv s = NONE ⇔ ¬cube_slot cv (core_only T s))
Proof
  Cases_on`s`
  >- simp[slot_hint_def,core_only_def,cube_slot_def]>>
  rename1`Stored cs vs d mc sm b h`>>
  strip_tac>>
  Cases_on`b`
  >- (
    Cases_on`d ≤ 0`
    >- simp[slot_hint_def,core_only_def,core_slot_def,cube_slot_def]>>
    Cases_on`hint_true cv h`
    >- simp[slot_hint_def,core_only_def,core_slot_def,hint_ok_hint_true]>>
    rw[slot_hint_def,core_only_def,core_slot_def,cube_slot_def])>>
  simp[slot_hint_def,core_only_def,core_slot_def,cube_slot_def]
QED

(* Negation *)

(* Encoding with the largest variable, from the same pass *)
Definition enc_mv_def:
  enc_mv ((l,d):npbc) b =
  let (s,mc,mv,n) = sum_max_abs l 0 0 0 0 in
  (Stored (Vector (terms_fst l)) (Vector (terms_snd l)) d mc s b 0, mv)
End

Theorem enc_mv_enc:
  enc_mv c b = (enc c b 0, max_var (FST c))
Proof
  PairCases_on`c`>>
  simp[enc_mv_def,sum_max_abs_thm,enc_def,terms_fst_MAP,terms_snd_MAP]
QED

(* The negation and its largest variable *)
Definition neg_slot_def:
  neg_slot ((l,d):npbc) b =
  let (s,mc,mv,n) = sum_max_abs l 0 0 0 0 in
  (Stored (Vector (terms_neg_fst l)) (Vector (terms_snd l))
    (&s + 1 - d) mc s b 0, mv)
End

Theorem max_coeff_negate:
  ∀l. max_coeff (MAP (λ(c,l). (-c,l)) l) = max_coeff l
Proof
  Induct>>simp[max_coeff_def,FORALL_PROD]
QED

Theorem lslack_negate:
  ∀l. lslack (MAP (λ(c,l). (-c,l)) l) = lslack l
Proof
  Induct>>fs[lslack_def,FORALL_PROD]
QED

Theorem neg_slot_enc:
  neg_slot c b = (enc (not c) b 0, max_var (FST c))
Proof
  PairCases_on`c`>>
  simp[neg_slot_def,sum_max_abs_thm,enc_def,not_def,MAP_MAP_o,
    combinTheory.o_DEF,LAMBDA_PROD,max_coeff_negate,lslack_negate,
    SUM_MAP_ABS_lslack,terms_snd_MAP,terms_neg_fst_MAP]>>
  simp[MAP_EQ_f,FORALL_PROD]
QED

(* Largest variable *)

Definition max_var_vs_def:
  max_var_vs vs i (m:num) =
  if i = 0 then m
  else
    let i1 = i - 1 in
    let n = sub_unsafe vs i1 in
    max_var_vs vs i1 (if m < n then n else m)
End

Definition slot_max_var_def:
  slot_max_var s =
  case s of
    Empty => 0
  | Stored cs vs d mc sm b _ => max_var_vs vs (length vs) 0
End

Theorem max_var_SNOC:
  ∀l. max_var (SNOC x l) = MAX (SND x) (max_var l)
Proof
  Induct>>
  simp[max_var_def,FORALL_PROD]>>
  PairCases_on`x`>>
  rw[max_var_def,MAX_DEF]
QED

Theorem max_var_vs_thm:
  ∀i m.
  i ≤ LENGTH l ⇒
  max_var_vs (Vector (MAP SND l)) i m = MAX m (max_var (TAKE i l))
Proof
  Induct
  >- simp[Once max_var_vs_def,max_var_def,MAX_DEF]>>
  rw[]>>
  simp[Once max_var_vs_def,mlvectorTheory.sub_def,EL_MAP]>>
  qpat_x_assum`∀m. _` (fn th => simp[th])>>
  `TAKE (SUC i) l = SNOC (EL i l) (TAKE i l)` by simp[TAKE_SUC_BY_TAKE]>>
  gvs[max_var_SNOC]>>
  rw[MAX_DEF]
QED

Theorem slot_max_var_enc[simp]:
  slot_max_var (enc c b h) = max_var (FST c)
Proof
  PairCases_on`c`>>
  simp[slot_max_var_def,enc_def,mlvectorTheory.length_def,max_var_vs_thm]
QED

Theorem max_var_vs_bound:
  ∀i m.
  m ≤ max_var_vs vs i m ∧
  ∀j. j < i ⇒ sub vs j ≤ max_var_vs vs i m
Proof
  Induct>>
  ONCE_REWRITE_TAC[max_var_vs_def]>>
  simp[]>>
  rpt gen_tac>>
  qmatch_goalsub_abbrev_tac`max_var_vs vs i m'`>>
  first_x_assum (qspec_then`m'` strip_assume_tac)>>
  `m ≤ m' ∧ sub vs i ≤ m'` by rw[Abbr`m'`]>>
  rw[]>>
  `j = i ∨ j < i` by decide_tac>>
  metis_tac[LESS_EQ_TRANS]
QED

Theorem slot_bound_slot_max_var:
  slot_bound s (slot_max_var s + 1)
Proof
  Cases_on`s`>>
  rw[slot_bound_def,slot_max_var_def]>>
  rename1`sub vs j`>>
  `sub vs j ≤ max_var_vs vs (length vs) 0` by metis_tac[max_var_vs_bound]>>
  simp[]
QED


(* Negation of a stored slot, sharing its variable vector *)

(* The negated coefficients *)
Definition neg_terms_def:
  neg_terms cs i acc =
  if i = 0 then acc
  else
    let i1 = i - 1 in
    let c:int = sub_unsafe cs i1 in
    neg_terms cs i1 ((-c)::acc)
End

Definition not_slot_def:
  not_slot s b =
  case s of
    Empty => Empty
  | Stored cs vs d mc sm b0 _ =>
    Stored (Vector (neg_terms cs (length cs) [])) vs (&sm + 1 - d) mc sm b 0
End

Theorem neg_terms_thm:
  ∀i acc.
  i ≤ LENGTH l ⇒
  neg_terms (Vector (MAP FST l)) i acc =
  MAP (λ(c,v). -c) (TAKE i l) ++ acc
Proof
  Induct>>
  rw[Once neg_terms_def]>>
  `TAKE (SUC i) l = SNOC (EL i l) (TAKE i l)` by simp[TAKE_SUC_BY_TAKE]>>
  simp[mlvectorTheory.sub_def,EL_MAP,MAP_SNOC]>>
  Cases_on`EL i l`>>
  simp[SNOC_APPEND]
QED

Theorem not_slot_enc:
  not_slot (enc c b0 h) b = enc (not c) b 0
Proof
  PairCases_on`c`>>
  simp[not_slot_def,enc_def,not_def,mlvectorTheory.length_def,
    neg_terms_thm,MAP_MAP_o,combinTheory.o_DEF,
    LAMBDA_PROD,max_coeff_negate,lslack_negate,SUM_MAP_ABS_lslack]>>
  simp[MAP_EQ_f,FORALL_PROD]
QED

Theorem LENGTH_neg_terms:
  ∀i acc.
  LENGTH (neg_terms cs i acc) = i + LENGTH acc
Proof
  Induct>>
  rw[Once neg_terms_def]
QED

Theorem wf_slot_not_slot:
  wf_slot s ⇒ wf_slot (not_slot s b)
Proof
  rw[]>>
  `s = Empty ∨ s = enc (dec s) (core_slot s) (hint_slot s)` by
    fs[GSYM wf_slot_eq_enc]
  >- simp[not_slot_def,wf_slot_def]>>
  pop_assum SUBST1_TAC>>
  simp[not_slot_enc]
QED

Theorem slot_bound_not_slot[simp]:
  slot_bound (not_slot s b) n ⇔ slot_bound s n
Proof
  Cases_on`s`>>
  rw[not_slot_def,slot_bound_def]
QED

(* A new constraint, its negation (sharing the variable vector) and its
  largest variable *)
Definition neg_pos_slot_def:
  neg_pos_slot ((l,n):npbc) b1 b2 =
  let vs = Vector (terms_snd l) in
  let (s,mc,mv,len) = sum_max_abs l 0 0 0 0 in
  (Stored (Vector (terms_fst l)) vs n mc s b1 0,
   Stored (Vector (terms_neg_fst l)) vs (&s + 1 - n) mc s b2 0,
   mv)
End

Theorem neg_pos_slot_enc:
  neg_pos_slot c b1 b2 = (enc c b1 0, enc (not c) b2 0, max_var (FST c))
Proof
  PairCases_on`c`>>
  simp[neg_pos_slot_def,sum_max_abs_thm,enc_def,not_def,MAP_MAP_o,
    combinTheory.o_DEF,LAMBDA_PROD,max_coeff_negate,lslack_negate,
    SUM_MAP_ABS_lslack,terms_fst_MAP,terms_snd_MAP,terms_neg_fst_MAP]>>
  simp[MAP_EQ_f,FORALL_PROD]
QED

Definition fresh_vs_def:
  fresh_vs asv vs i =
  if i = 0 then T
  else
    let i1 = i - 1 in
    map_lookup asv (sub_unsafe vs i1) = NONE ∧ fresh_vs asv vs i1
End

Definition check_fresh_aux_constr_slot_def:
  check_fresh_aux_constr_slot asv s =
  case s of
    Empty => T
  | Stored cs vs d mc sm b _ => fresh_vs asv vs (length vs)
End

Theorem fresh_vs_thm:
  ∀i.
  i ≤ LENGTH l ⇒
  (fresh_vs asv (Vector (MAP SND l)) i ⇔
    EVERY (λx. map_lookup asv x = NONE) (MAP SND (TAKE i l)))
Proof
  Induct>>
  rw[Once fresh_vs_def]>>
  `TAKE (SUC i) l = SNOC (EL i l) (TAKE i l)` by simp[TAKE_SUC_BY_TAKE]>>
  simp[mlvectorTheory.sub_def,EL_MAP,MAP_SNOC,EVERY_SNOC]>>
  metis_tac[]
QED

Theorem check_fresh_aux_constr_slot_enc:
  check_fresh_aux_constr_slot asv (enc c b h) ⇔
  check_fresh_aux_constr asv c
Proof
  PairCases_on`c`>>
  simp[check_fresh_aux_constr_slot_def,check_fresh_aux_constr_def,enc_def,
    mlvectorTheory.length_def,fresh_vs_thm]
QED

(* nfc is the slot of the negated constraint *)
Definition lookup_hash_imp_slot_def:
  lookup_hash_imp_slot r nfc skipped (id,cs) =
  case sptree$lookup id r of
    NONE => EXISTS (λnc. imp_slot nfc (not nc)) cs ∨ MEM id skipped
  | SOME _ => T
End

Definition check_hash_goals_slot_def:
  check_hash_goals_slot nfc skipped r rsubs =
  EVERY (lookup_hash_imp_slot r nfc skipped) (enumerate 0 rsubs)
End

Theorem check_hash_goals_slot_enc:
  check_hash_goals_slot (enc (not c) b h) skipped r rsubs ⇔
  check_hash_goals c skipped r rsubs
Proof
  simp[check_hash_goals_slot_def,check_hash_goals_def,check_hash_imp_def]>>
  irule EVERY_CONG>>
  simp[FORALL_PROD,lookup_hash_imp_slot_def,imp_slot_enc]>>
  rw[]>>
  every_case_tac>>
  simp[]
QED
