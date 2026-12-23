(*
  A concrete CNF representation as lists of integers that will be packed.
*)
Theory ccnf
Ancestors
  cnf syntax_helper input_lex dimacs mlvector mllist
Libs
  preamble

(* In the concrete format, we consider assignments w: num -> bool
  In the standard formats, the special case of 0:num is ignored. *)

(* Each literal is represented as an integer in a list.
  The formula is still represented as a set.

  We'll first verify the algorithms on list, then transfer them to
  vectors (which we'll actually use).
*)
Type ilit = ``:int``;
Type cclause = ``:ilit list``;
Type vcclause = ``:ilit vector``;
Type cfml = ``:cclause set``;

Definition satisfies_ilit_def:
  satisfies_ilit w (i:ilit) =
  if i = 0 then F
  else if i > 0 then w (Num i)
  else ¬ w (Num (-i))
End

Theorem satisfies_ilit_0:
  ¬satisfies_ilit w 0
Proof
  simp[satisfies_ilit_def]
QED

Definition satisfies_cclause_def:
  satisfies_cclause w ls ⇔
    ∃i. MEM i ls ∧ satisfies_ilit w i
End

Definition satisfies_vcclause_def:
  satisfies_vcclause w =
    satisfies_cclause w o toList
End

Definition satisfies_cfml_def:
  satisfies_cfml = satisfies_fml_gen satisfies_cclause
End

Definition satisfies_vcfml_def:
  satisfies_vcfml = satisfies_fml_gen satisfies_vcclause
End

Theorem satisfies_vcfml_eq:
  satisfies_vcfml w = satisfies_cfml w o IMAGE toList
Proof
  rw[FUN_EQ_THM,satisfies_vcfml_def,satisfies_cfml_def,satisfies_fml_gen_def,satisfies_vcclause_def]>>
  simp[PULL_EXISTS]
QED

Theorem satisfies_cfml_SUBSET:
  fml' ⊆ fml ∧
  satisfies_cfml w fml ⇒
  satisfies_cfml w fml'
Proof
  rw[satisfies_cfml_def,satisfies_fml_gen_def,SUBSET_DEF]
QED

Theorem satisfies_cfml_INSERT:
  satisfies_cfml w (C INSERT fml) ⇔
  satisfies_cclause w C ∧ satisfies_cfml w fml
Proof
  rw[satisfies_cfml_def,satisfies_fml_gen_def]>>
  metis_tac[]
QED

Theorem satisfies_cfml_UNION:
  satisfies_cfml w (fml ∪ fml') ⇔
  satisfies_cfml w fml ∧ satisfies_cfml w fml'
Proof
  rw[satisfies_cfml_def,satisfies_fml_gen_def]>>
  metis_tac[]
QED

Theorem satsifies_cclause_SUBSET:
  satisfies_cclause w c ∧ set c ⊆ set d ⇒
  satisfies_cclause w d
Proof
  rw[satisfies_cclause_def,SUBSET_DEF]>>
  metis_tac[]
QED

Theorem satisfies_cclause_CONS:
  satisfies_cclause w (x::xs) ⇔
  satisfies_ilit w x ∨
  satisfies_cclause w xs
Proof
  rw[satisfies_cclause_def]>>
  metis_tac[]
QED

Theorem satisfies_cclause_REVERSE:
  satisfies_cclause w (REVERSE cs) ⇔
  satisfies_cclause w cs
Proof
  rw[satisfies_cclause_def]
QED

Theorem satisfies_ilit_neg:
  l ≠ 0 ⇒
  (satisfies_ilit w (-l) ⇔ ¬ satisfies_ilit w l)
Proof
  rw[satisfies_ilit_def]>>
  `F` by intLib.ARITH_TAC
QED

Theorem satisfies_ilit_negate:
  satisfies_ilit w l ⇒
  ¬satisfies_ilit w (-l)
Proof
  strip_tac>>
  `l ≠ 0` by (strip_tac>>gvs[satisfies_ilit_def])>>
  metis_tac[satisfies_ilit_neg]
QED

(* The variable of a literal, phrased with ABS so that it matches the
  bitstring index computed by xor$conv_xor_aux *)
Theorem satisfies_ilit_ABS:
  satisfies_ilit w l ⇔
  l ≠ 0 ∧ (if l > 0 then w (Num (ABS l)) else ¬ w (Num (ABS l)))
Proof
  Cases_on`l = 0`>>simp[satisfies_ilit_def]>>
  Cases_on`l > 0`>>simp[]
  >- (`Num (ABS l) = Num l` by intLib.ARITH_TAC>>simp[])>>
  `Num (ABS l) = Num (-l)` by intLib.ARITH_TAC>>
  simp[]
QED

(* The variable of a literal *)
Definition var_ilit_def:
  var_ilit (l:ilit) = Num (ABS l)
End

Theorem var_ilit_num[simp]:
  var_ilit (&n) = n
Proof
  rw[var_ilit_def]
QED

Theorem var_ilit_eq_0[simp]:
  var_ilit l = 0 ⇔ l = 0
Proof
  rw[var_ilit_def]>>
  intLib.ARITH_TAC
QED

Theorem var_ilit_int[simp]:
  n > 0 ⇒
  &var_ilit n = n
Proof
  rw[var_ilit_def]>>
  intLib.ARITH_TAC
QED

Theorem satisfies_ilit_eq:
  w (var_ilit e) = w' (var_ilit e)
  ⇒
  (satisfies_ilit w e ⇔ satisfies_ilit w' e)
Proof
  rw[satisfies_ilit_ABS,var_ilit_def]
QED

Theorem satisfies_ilit_num:
  v ≠ 0 ⇒
  (satisfies_ilit w (&v) ⇔ w v)
Proof
  strip_tac>>
  `&v > 0:int` by intLib.ARITH_TAC>>
  rw[satisfies_ilit_def]
QED

Theorem satisfies_ilit_neg_num:
  v ≠ 0 ⇒
  (satisfies_ilit w (-&v) ⇔ ¬w v)
Proof
  rw[satisfies_ilit_neg,satisfies_ilit_num]
QED

(* The variables of a clause and of a formula *)
Definition vars_clause_def:
  vars_clause C = IMAGE var_ilit (set C) DELETE 0n
End

Definition vars_fml_def:
  vars_fml fml = BIGUNION (IMAGE vars_clause fml)
End

Theorem vars_fml_SUBSET:
  x ⊆ y ⇒
  vars_fml x ⊆ vars_fml y
Proof
  rw[vars_fml_def]>>
  match_mp_tac SUBSET_BIGUNION>>
  simp[]
QED

Theorem vars_fml_INSERT[simp]:
  vars_fml (C INSERT fml) =
  vars_clause C ∪ vars_fml fml
Proof
  rw[vars_fml_def]
QED

Theorem vars_fml_UNION[simp]:
  vars_fml (fml ∪ fml') =
  vars_fml fml ∪ vars_fml fml'
Proof
  rw[vars_fml_def]
QED

Theorem satisfies_vcclause_length_1:
  length v = 1 ⇒
  (satisfies_vcclause w v ⇔ satisfies_ilit w (sub v 0))
Proof
  Cases_on`v`>>
  rename1`Vector ls`>>
  rw[satisfies_vcclause_def,satisfies_cclause_def,
    length_def,sub_def,toList_thm]>>
  Cases_on`ls`>>gvs[]
QED

Definition insert_vcc_def:
  insert_vcc fml n v = fml |+ (n, v)
End

Definition build_cfml_def:
  build_cfml k ls = build_fml k ls
End

Theorem range_build_cfml:
  FRANGE (build_cfml k ls) = set ls
Proof
  rw[build_cfml_def,range_build_fml]
QED

(* Conversions *)
Definition to_cclause_def:
  to_cclause (c:num clause) =
  (MAP to_ilit c):cclause
End

Theorem satisfies_ilit_to_ilit:
  var_lit l ≠ 0 ⇒
  (satisfies_ilit w (to_ilit l) ⇔
  satisfies_lit w l)
Proof
  rw[satisfies_ilit_def,satisfies_lit_def,to_ilit_def]>>
  TOP_CASE_TAC>>
  gvs[var_lit_def]>>
  `F` by intLib.ARITH_TAC
QED

Theorem satisfies_lit_mk_lit:
  l ≠ 0 ⇒
  (satisfies_lit w (mk_lit l) ⇔ satisfies_ilit w l)
Proof
  rw[mk_lit_def,satisfies_lit_def,satisfies_ilit_def]>>
  AP_TERM_TAC>>
  intLib.ARITH_TAC
QED

Theorem satisfies_cclause_to_cclause:
  0 ∉ clause_vars c ⇒
  (satisfies_cclause w (to_cclause c) ⇔
  satisfies_clause w c)
Proof
  rw[satisfies_cclause_def,satisfies_clause_def,to_cclause_def,clause_vars_def]>>
  fs[MEM_MAP]>>
  metis_tac[satisfies_ilit_to_ilit]
QED

(* As a general pattern, we will traverse
  clauses from back-to-front to ease the related
  vector index computations*)
Definition all_assigned_def:
  (all_assigned dm k [] = T) ∧
  (all_assigned dm k (c::cs) =
    if c < 0
    then
      case FLOOKUP dm (Num (-c)) of
        SOME F => all_assigned dm k cs
      | _ => if c = k then all_assigned dm k cs else F
    else
      case FLOOKUP dm (Num c) of
        SOME T => all_assigned dm k cs
      | _ => if c = k then all_assigned dm k cs else F)
End

Definition all_assigned_vec_def:
  (all_assigned_vec dm k v (i:num) =
  if i = 0 then T
  else
    let i1 = i - 1 in
    let c = sub v i1 in
    if c < 0
    then
      case FLOOKUP dm (Num (-c)) of
        SOME F => all_assigned_vec dm k v i1
      | _ => if c = k then all_assigned_vec dm k v i1 else F
    else
      case FLOOKUP dm (Num c) of
        SOME T => all_assigned_vec dm k v i1
      | _ => if c = k then all_assigned_vec dm k v i1 else F
  )
End

Theorem all_assigned_vec:
  ∀dm k v i ds.
  v = Vector ds ∧ i ≤ LENGTH ds ⇒
  all_assigned_vec dm k v i =
  all_assigned dm k (REVERSE (TAKE i ds))
Proof
  ho_match_mp_tac all_assigned_vec_ind>>rw[]>>
  simp[Once all_assigned_vec_def]>>
  Cases_on`i`
  >- simp[all_assigned_def]>>
  gvs[ADD1]>>
  DEP_REWRITE_TAC[TAKE_EL_SNOC]>>
  fs[REVERSE_SNOC,all_assigned_def,sub_def]>>
  rw[]>>gvs[]>>
  rpt TOP_CASE_TAC>>gvs[]>>
  metis_tac[]
QED

(*
  Part of the optimization for RUP,
  we take d to be a mapping num |-> bool option.

  The result is NONE if the clause is neither falsified nor unit under dm.
  Otherwise it is SOME (r,dm'):
  - r = 0 when the clause is falsified (a conflict), or when its one
    remaining literal is 0, which no assignment satisfies;
  - r = v, the variable of the remaining literal, when v was unassigned;
    dm' assigns v so that the literal is true;
  - r = -v when the remaining literal was already true; then dm' = dm.
*)
Definition delete_literals_sing_def:
  (delete_literals_sing dm [] = SOME (0,dm)) ∧
  (delete_literals_sing dm ((c:int)::cs) =
  if c < 0
  then
    (let nc = Num (-c) in
    case FLOOKUP dm nc of
      SOME F => delete_literals_sing dm cs
    | SOME T =>
        if all_assigned dm c cs
        then SOME (c, dm)
        else NONE
    | NONE =>
        if all_assigned dm c cs
        then SOME (-c, dm |+ (nc,T))
        else NONE)
  else
    let nc = Num c in
    case FLOOKUP dm nc of
      SOME T => delete_literals_sing dm cs
    | SOME F =>
        if all_assigned dm c cs
        then SOME (-c, dm)
        else NONE
    | NONE =>
        if all_assigned dm c cs
        then SOME (c, dm |+ (nc,F))
        else NONE)
End

Definition delete_literals_sing_vec_def:
  (delete_literals_sing_vec dm v i =
  if i = 0 then SOME (0,dm)
  else
    let i1 = i - 1 in
    let c = sub v i1 in
    if c < 0
    then
      (let nc = Num (-c) in
      case FLOOKUP dm nc of
        SOME F => delete_literals_sing_vec dm v i1
      | SOME T =>
          if all_assigned_vec dm c v i1
          then SOME (c, dm)
          else NONE
      | NONE =>
          if all_assigned_vec dm c v i1
          then SOME (-c, dm |+ (nc,T))
          else NONE)
    else
      let nc = Num c in
      case FLOOKUP dm nc of
        SOME T => delete_literals_sing_vec dm v i1
      | SOME F =>
          if all_assigned_vec dm c v i1
          then SOME (-c, dm)
          else NONE
      | NONE =>
          if all_assigned_vec dm c v i1
          then SOME (c, dm |+ (nc,F))
          else NONE)
End

Theorem delete_literals_sing_vec':
  ∀dm v i ds.
  v = Vector ds ∧ i ≤ LENGTH ds ⇒
  delete_literals_sing_vec dm v i =
  delete_literals_sing dm (REVERSE (TAKE i ds))
Proof
  ho_match_mp_tac delete_literals_sing_vec_ind>>rw[]>>
  simp[Once delete_literals_sing_vec_def]>>
  Cases_on`i`
  >- simp[Once delete_literals_sing_def]>>
  gvs[ADD1]>>
  DEP_REWRITE_TAC[TAKE_EL_SNOC]>>
  fs[REVERSE_SNOC,delete_literals_sing_def,sub_def]>>
  IF_CASES_TAC>>gvs[]>>
  DEP_REWRITE_TAC[all_assigned_vec]>>simp[]>>
  rpt TOP_CASE_TAC>>gvs[]
QED

Theorem delete_literals_sing_vec:
  i ≤ LENGTH ds ⇒
  delete_literals_sing_vec dm (Vector ds) i =
  delete_literals_sing dm (REVERSE (TAKE i ds))
Proof
  metis_tac[delete_literals_sing_vec']
QED

Definition unit_prop_def:
  (unit_prop fml dm [] = SOME (F,dm)) ∧
  (unit_prop fml dm (i::is) =
  case FLOOKUP fml i of
    NONE => NONE
  | SOME c =>
  case delete_literals_sing dm (REVERSE c) of
    NONE => NONE
  | SOME (r,dm') =>
    if r = 0 then SOME (T,dm') else unit_prop fml dm' is)
End

Definition unit_prop_vec_def:
  (unit_prop_vec fml dm [] = SOME (F,dm)) ∧
  (unit_prop_vec fml dm (i::is) =
  case FLOOKUP fml i of
    NONE => NONE
  | SOME c =>
  case delete_literals_sing_vec dm c (length c) of
    NONE => NONE
  | SOME (r,dm') =>
    if r = 0 then SOME (T,dm') else unit_prop_vec fml dm' is)
End

Theorem unit_prop_vec:
  ∀is dm.
  unit_prop_vec (Vector o_f fml) dm is =
  unit_prop fml dm is
Proof
  Induct>>rw[unit_prop_vec_def,unit_prop_def]>>
  simp[FLOOKUP_o_f] >>
  rename1`FLOOKUP fml h`>>
  Cases_on `FLOOKUP fml h`>>
  simp[] >>
  DEP_REWRITE_TAC[delete_literals_sing_vec]>>
  simp[length_def]
QED

Theorem Vector_o_toList_I[local]:
  Vector ∘ toList = I
Proof
    (simp[FUN_EQ_THM] >>
     Cases >> simp[mlvectorTheory.toList_thm])
QED

Theorem unit_prop_vec':
  unit_prop (toList o_f fml) dm is =
  unit_prop_vec fml dm is
Proof
  rw[GSYM unit_prop_vec,Vector_o_toList_I]>>
  simp[I_EQ_IDABS]
QED

(* The return is either
    SOME i (which means need to continue from index i)
  or NONE (which means it was proved, and we can discard the remainder of the hints) *)
Definition unit_prop_vb_vec_def:
  (unit_prop_vb_vec fml dm s i1 len =
   let (m,i) = parse_vb_int s i1 len in
   if m <= 0 then SOME(SOME i1,dm)
   else
   case FLOOKUP fml (Num m) of
     NONE => NONE
   | SOME c =>
   case delete_literals_sing_vec dm c (length c) of
     NONE => NONE
   | SOME (r,dm') =>
     if r = 0 then SOME(NONE,dm') else unit_prop_vb_vec fml dm' s i len)
Termination
  WF_REL_TAC `measure (\(fml,dm,s,i,len) . len - i)` >>
  rw[] >>
  drule_then strip_assume_tac parse_vb_int_i >>
  gvs[]
End

Theorem unit_prop_vb_vec:
  unit_prop_vb_vec fml dm s i len = SOME (res,dm') ==>
  ?is.
  unit_prop_vec fml dm is = SOME (IS_NONE res,dm')
Proof
  MAP_EVERY qid_spec_tac $ List.rev [`fml`,`dm`,`s`,`i`,`len`,`i'`,`res`] >>
  ho_match_mp_tac unit_prop_vb_vec_ind >>
  rpt gen_tac >> disch_tac >>
  simp[Once unit_prop_vb_vec_def] >>
  rpt strip_tac >> gvs[AllCaseEqs(),UNCURRY_EQ]
  >- (
    qexists_tac `[]` >> fs[unit_prop_vec_def]
     )
  >- (
    simp[Once $ oneline unit_prop_vec_def] >>
    simp[AllCaseEqs()] >>
    first_x_assum (irule_at (Pos hd)) >>
    first_x_assum (irule_at (Pos hd)) >>
    fs[])
  >- (
    simp[Once $ oneline unit_prop_vec_def] >>
    simp[AllCaseEqs(),SF DNF_ss] >>
    metis_tac[])
QED

Definition lit_map_def:
  lit_map d dm ⇔
  ∀n b.
    FLOOKUP dm n = SOME b ⇒
    if b then MEM (&n) d
    else MEM (-&n) d
End

Theorem lit_map_all_assigned:
  ∀cs.
  lit_map d dm ∧
  all_assigned dm k cs ⇒
  set cs ⊆ set (k::d)
Proof
  Induct>>rw[all_assigned_def]>>
  gvs[AllCasePreds(),lit_map_def]>>
  first_x_assum drule>>gvs[]>>
  qmatch_goalsub_abbrev_tac`MEM hh d`>>
  `hh = h` by (unabbrev_all_tac >> intLib.ARITH_TAC)>>
  simp[]
QED

Theorem delete_literals_sing_SOME_T:
  ∀ls.
  lit_map d dm ∧
  satisfies_cclause w ls ∧
  delete_literals_sing dm ls = SOME (0,dm') ⇒
  satisfies_cclause w d
Proof
  Induct
  >-
    rw[delete_literals_sing_def,satisfies_cclause_def]>>
  rw[]>>
  gvs[delete_literals_sing_def,AllCaseEqs()]
  >>~- (
    [`all_assigned dm 0 ls`],
    drule_all lit_map_all_assigned>>
    gvs[satisfies_cclause_CONS,satisfies_cclause_def,SUBSET_DEF,
        satisfies_ilit_0]>>
    metis_tac[satisfies_ilit_0])
  >- (
    fs[lit_map_def]>>
    first_x_assum drule>>
    fs[satisfies_cclause_CONS]>>
    `-&Num (-h) = h` by intLib.ARITH_TAC>>
    simp[satisfies_cclause_def]>>
    metis_tac[])
  >- (
    fs[lit_map_def]>>
    first_x_assum drule>>
    fs[satisfies_cclause_CONS]>>
    `&Num (h) = h` by intLib.ARITH_TAC>>
    simp[satisfies_cclause_def]>>
    metis_tac[])
QED

Theorem lit_map_cons:
  lit_map xs dm ∧
  Num (ABS x) = n ∧
  (b ⇔ x > 0)
  ⇒
  lit_map (x::xs) (dm |+ (n,b))
Proof
  rw[lit_map_def,FLOOKUP_UPDATE]>>
  gvs[AllCaseEqs()]>>rw[]
  >- (DISJ1_TAC>>intLib.ARITH_TAC)
  >- (DISJ1_TAC>>intLib.ARITH_TAC)>>
  first_x_assum drule>>simp[]
QED

Theorem lit_map_snoc:
  lit_map xs dm ∧
  Num (ABS x) = n ∧
  (b ⇔ x > 0)
  ⇒
  lit_map (xs++[x]) (dm |+ (n,b))
Proof
  rw[lit_map_def,FLOOKUP_UPDATE]>>
  gvs[AllCaseEqs()]>>rw[]
  >- (DISJ2_TAC>>intLib.ARITH_TAC)
  >- (DISJ2_TAC>>intLib.ARITH_TAC)>>
  first_x_assum drule>>simp[]
QED

Theorem FUPDATE_EQ:
  a = x ∧ b = y ⇒
  dm |+ (a,b) = dm |+ (x,y)
Proof
  rw[]
QED

Theorem delete_literals_sing_SOME_F:
  ∀ls.
  lit_map d dm ∧
  delete_literals_sing dm ls = SOME (r,dm') ∧ r ≠ 0 ⇒
  ∃h.
  set ls DIFF set d ⊆ {h} ∧
  dm' = (dm |+ (Num (ABS h), h < 0))
Proof
  Induct
  >-
    rw[delete_literals_sing_def,satisfies_cclause_def]>>
  rpt strip_tac>>
  gvs[delete_literals_sing_def,AllCaseEqs()]
  >>~-(
    [`FLOOKUP dm _ = SOME _`,`all_assigned`],
    `Num (ABS h) = if h < 0 then Num (-h) else Num h` by intLib.ARITH_TAC>>
    `dm |+ (Num (ABS h), h < 0) = dm` by (
      irule FUPDATE_ELIM>>
      gvs[FLOOKUP_DEF])>>
    qexists_tac`h`>>
    simp[]>>
    drule_all lit_map_all_assigned>>
    rw[EXTENSION,SUBSET_DEF]>>
    metis_tac[])
  >>~-(
    [`all_assigned`],
    irule_at Any FUPDATE_EQ>>simp[]>>
    qexists_tac`h`>>simp[]>>
    drule_all lit_map_all_assigned>>
    rw[EXTENSION,SUBSET_DEF]
    >- intLib.ARITH_TAC
    >- metis_tac[]
    >- intLib.ARITH_TAC
    >- metis_tac[])
  >- (
    `MEM h d` by (
      fs[lit_map_def]>>first_x_assum drule>>
      simp[]>>
      `-&Num (-h) = h` by intLib.ARITH_TAC>>
      simp[])>>
    irule_at Any FUPDATE_EQ>>simp[]>>
    qexists_tac`h'`>>simp[])
  >- (
    `MEM h d` by (
      fs[lit_map_def]>>first_x_assum drule>>
      simp[]>>
      `&Num h = h` by intLib.ARITH_TAC>>
      simp[])>>
    irule_at Any FUPDATE_EQ>>simp[]>>
    qexists_tac`h'`>>simp[])
QED

(* The step changes dm only by assigning the variable it returns, and only
  when that variable was unassigned *)
Theorem delete_literals_sing_assigns:
  ∀ls dm r dm'.
  delete_literals_sing dm ls = SOME (r,dm') ⇒
  (r ≤ 0 ∧ dm' = dm) ∨
  ∃n b. r = &n ∧ FLOOKUP dm n = NONE ∧ dm' = dm |+ (n,b)
Proof
  Induct
  >- simp[delete_literals_sing_def]>>
  rpt strip_tac>>
  gvs[delete_literals_sing_def,AllCaseEqs()]
  >- (
    DISJ2_TAC>>
    qexistsl_tac[`Num (-h)`,`T`]>>
    simp[]>>
    intLib.ARITH_TAC)
  >- (
    DISJ2_TAC>>
    qexistsl_tac[`Num h`,`F`]>>
    simp[]>>
    intLib.ARITH_TAC)>>
  DISJ1_TAC>>
  intLib.ARITH_TAC
QED

Theorem unit_prop_SOME_T:
  ∀is d dm.
  lit_map d dm ∧
  unit_prop fml dm is = SOME (T,dm') ∧
  satisfies_cfml w (FRANGE fml) ⇒
  satisfies_cclause w d
Proof
  Induct>>rw[unit_prop_def]>>
  gvs[AllCaseEqs()]>>
  fs[satisfies_cfml_def]>>
  drule_all satisfies_fml_gen_lookup>>
  strip_tac
  >-
    metis_tac[delete_literals_sing_SOME_T,satisfies_cclause_REVERSE]>>
  drule_all delete_literals_sing_SOME_F>>
  strip_tac>>
  first_x_assum $ drule_at Any>>
  gvs[]>>
  rename1`hh < 0` >>
  disch_then (qspec_then `-hh :: d` mp_tac)>>
  impl_tac >- (
    irule lit_map_cons>>simp[]>>
    intLib.ARITH_TAC)>>
  rw[]>>
  gvs[SUBSET_DEF,satisfies_cclause_def]>>
  drule satisfies_ilit_negate>>
  rw[]>>metis_tac[]
QED

Theorem unit_prop_SOME_F:
  ∀is d dm.
  lit_map d dm ∧
  unit_prop fml dm is = SOME (F,dm') ∧
  satisfies_cfml w (FRANGE fml) ∧
  ¬ satisfies_cclause w d ⇒
  ∃d'.
  lit_map d' dm' ∧
  ¬ satisfies_cclause w d'
Proof
  Induct>>rw[unit_prop_def]
  >- metis_tac[]>>
  gvs[AllCaseEqs()]>>
  fs[satisfies_cfml_def]>>
  drule_all satisfies_fml_gen_lookup>>
  strip_tac>>
  drule_all delete_literals_sing_SOME_F>>
  strip_tac>>
  first_x_assum $ drule_at (Pos (el 2))>>
  gvs[]>>
  disch_then irule>>
  rename1`hh < 0` >>
  qexists_tac `-hh :: d`>>
  rw[]
  >- (
    gvs[SUBSET_DEF,satisfies_cclause_def]>>
    drule satisfies_ilit_negate>>
    rw[]>>metis_tac[])>>
  irule lit_map_cons>>simp[]>>
  intLib.ARITH_TAC
QED

Definition init_lit_map_def:
  (init_lit_map [] dm = dm) ∧
  (init_lit_map (d::ds) dm =
    init_lit_map ds (dm |+ (Num (ABS d), d > 0)))
End

Definition init_lit_map_vec_def:
  (init_lit_map_vec i v dm =
  if i = 0
  then dm
  else
    let i1 = i - 1 in
    let d = sub v i1 in
    init_lit_map_vec i1 v (dm |+ (Num (ABS d), d > 0)))
End

Theorem init_lit_map_vec:
  ∀i v dm ds.
  v = Vector ds ∧ i ≤ LENGTH ds ⇒
  init_lit_map_vec i v dm =
  init_lit_map (REVERSE (TAKE i ds)) dm
Proof
  ho_match_mp_tac init_lit_map_vec_ind>>rw[]>>
  simp[Once init_lit_map_vec_def]>>
  Cases_on`i`
  >- simp[init_lit_map_def]>>
  gvs[ADD1]>>
  DEP_REWRITE_TAC[TAKE_EL_SNOC]>>
  fs[REVERSE_SNOC,init_lit_map_def,sub_def]
QED

Theorem init_lit_map_lit_map:
  ∀cs d dm dm'.
  lit_map d dm ∧
  init_lit_map cs dm = dm' ⇒
  lit_map (d++cs) dm'
Proof
  Induct>>rw[init_lit_map_def]>>
  fs[]>>
  `d++h::cs = (d++[h])++cs` by fs[]>>
  pop_assum SUBST_ALL_TAC>>
  first_x_assum irule>>
  irule lit_map_snoc>>
  simp[]
QED

Theorem unit_prop_vec_SOME_T:
  lit_map (toList d) dm ∧
  unit_prop_vec fml dm is = SOME (T,dm') ∧
  satisfies_vcfml w (FRANGE fml) ⇒
  satisfies_vcclause w d
Proof
  rw[]>>
  gvs[satisfies_vcfml_eq]>>
  drule unit_prop_SOME_T>>
  fs[IMAGE_FRANGE] >>
  disch_then $ drule_at Any>>
  simp[unit_prop_vec']>>
  disch_then $ drule_at Any>>
  simp[satisfies_vcclause_def]
QED

Theorem unit_prop_vec_SOME_F:
  lit_map (toList d) dm ∧
  unit_prop_vec fml dm is = SOME (F,dm') ∧
  satisfies_vcfml w (FRANGE fml) ∧
  ¬ satisfies_vcclause w d ⇒
  ∃d'.
  lit_map (toList d') dm' ∧
  ¬ satisfies_vcclause w d'
Proof
  rw[]>>
  gvs[satisfies_vcfml_eq,satisfies_vcclause_def]>>
  drule unit_prop_SOME_F>>
  fs[IMAGE_FRANGE]>>
  disch_then $ drule_at Any>>
  disch_then $ drule_at Any>>
  simp[unit_prop_vec']>>
  disch_then $ drule_at Any>>
  rw[]>>
  metis_tac[toList_thm]
QED

(* RUP directly defined for vectors *)
Definition is_rup_def:
  is_rup fml v is =
  let dm = init_lit_map_vec (length v) v FEMPTY in
  case unit_prop_vec fml dm is of
    SOME (T,_) => T
  | _ => F
End

(* RUP directly defined for vb enc string *)
Definition is_rup_vb_def:
  is_rup_vb fml v s =
  let dm = init_lit_map_vec (length v) v FEMPTY in
  case unit_prop_vb_vec fml dm s 0 (strlen s) of
    SOME (NONE,_) => T
  | _ => F
End

Theorem lit_map_REVERSE[simp]:
  lit_map (REVERSE ds) dm ⇔
  lit_map ds dm
Proof
  rw[lit_map_def]
QED

Theorem is_rup_sound:
  is_rup fml v is ∧
  satisfies_vcfml w (FRANGE fml) ⇒
  satisfies_vcclause w v
Proof
  rw[is_rup_def]>>
  gvs[AllCasePreds()]>>
  irule unit_prop_vec_SOME_T>>
  first_x_assum $ irule_at Any>>
  first_x_assum $ irule_at Any>>
  `∃ds. v = Vector ds` by
    (Cases_on`v`>>fs[])>>
  DEP_REWRITE_TAC [init_lit_map_vec]>>
  gvs[length_def,toList_thm]>>
  `lit_map [] FEMPTY` by rw[lit_map_def]>>
  drule init_lit_map_lit_map>>
  simp[]>>
  metis_tac[lit_map_REVERSE]
QED

(* Unit propagation reads only the hinted clauses *)
Theorem unit_prop_vec_DRESTRICT:
  ∀is dm.
  EVERY (λi. i ∈ s) is ⇒
  unit_prop_vec (DRESTRICT fml s) dm is = unit_prop_vec fml dm is
Proof
  Induct>>rw[unit_prop_vec_def,FLOOKUP_DRESTRICT]
QED

Theorem is_rup_DRESTRICT:
  EVERY (λi. i ∈ s) is ⇒
  (is_rup (DRESTRICT fml s) v is ⇔ is_rup fml v is)
Proof
  rw[is_rup_def,unit_prop_vec_DRESTRICT]
QED

Theorem is_rup_vb_sound:
  is_rup_vb fml v s ∧
  satisfies_vcfml w (FRANGE fml) ⇒
  satisfies_vcclause w v
Proof
  rpt strip_tac >>
  fs[is_rup_vb_def,AllCasePreds()] >>
  rveq >>
  irule $ INST_TYPE[Type.alpha |-> numSyntax.num] is_rup_sound >>
  drule_then strip_assume_tac unit_prop_vb_vec >>
  qexists_tac `fml` >>
  fs[is_rup_def] >>
  qexists_tac `is` >>
  fs[]
QED

(* Delete the clauses whose ids are encoded in s between i and len.
  Ids are doubled, so parse_vb_int reads one back directly and a
  non-positive value ends the record, as in unit_prop_vb_vec. *)
Definition delete_ids_vb_def:
  delete_ids_vb fml s i len =
  let (m,i) = parse_vb_int s i len in
  if m <= 0
  then fml
  else delete_ids_vb (fml \\ (Num m)) s i len
Termination
  WF_REL_TAC` measure (λ(f,x,i,r). r-i)`>>
  rw[] >>
  drule_then strip_assume_tac parse_vb_int_i >>
  gvs[]
End

Theorem satisfies_fml_gen_delete_ids_vb:
  ∀fml s i len.
  satisfies_fml_gen f w (FRANGE fml) ⇒
  satisfies_fml_gen f w (FRANGE (delete_ids_vb fml s i len))
Proof
  ho_match_mp_tac delete_ids_vb_ind>>
  rw[]>>
  simp[Once delete_ids_vb_def]>>
  pairarg_tac>>
  rw[]>>
  first_x_assum irule>>
  metis_tac[satisfies_fml_gen_delete]
QED

Theorem FRANGE_delete_ids_vb_SUBSET:
  ∀fml s i len.
  FRANGE (delete_ids_vb fml s i len) ⊆ FRANGE fml
Proof
  ho_match_mp_tac delete_ids_vb_ind>>
  rw[]>>
  simp[Once delete_ids_vb_def]>>
  pairarg_tac>>
  rw[]>>
  irule SUBSET_TRANS>>
  first_x_assum (irule_at Any)>>
  simp[FRANGE_DOMSUB_SUBSET]
QED

(* Empty clause representation *)
Definition contains_emp_def:
  contains_emp fml =
  let ls = MAP SND (fmap_to_alist fml) in
  MEM (Vector []) ls
End

Theorem contains_emp_unsat:
  contains_emp fml ⇒
  ¬satisfies_vcfml w (FRANGE fml)
Proof
  rw[satisfies_vcfml_def,contains_emp_def,IN_FRANGE_FLOOKUP,MEM_MAP,satisfies_cfml_def,satisfies_fml_gen_def]>>
  simp[PULL_EXISTS]>>
  rename1`MEM y _`>>
  Cases_on`y`>>
  gvs[]>>
  first_x_assum (irule_at Any)>>
  EVAL_TAC>>
  simp[]
QED

Theorem contains_emp_FRANGE:
  contains_emp fml ⇔ Vector [] ∈ FRANGE fml
Proof
  rw[contains_emp_def,MEM_MAP,MEM_fmap_to_alist_FLOOKUP,FRANGE_FLOOKUP]>>
  metis_tac[FST,SND,PAIR]
QED

(*** Converting a parsed formula into the checker's representation ***)

Definition conv_cfml_def:
  conv_cfml cfml = MAP (Vector o to_cclause) cfml
End

Theorem conv_cfml_sound:
  EVERY (EVERY nz_lit) cfml ⇒
  (satisfies_vcfml w (set (conv_cfml cfml)) ⇔
   satisfies_cnf w (set cfml))
Proof
  rw[satisfies_vcfml_def,satisfies_cnf_def,satisfies_fml_gen_def,conv_cfml_def,
    MEM_MAP,PULL_EXISTS,EVERY_MEM]>>
  simp[GSYM EVERY_MEM]>>
  match_mp_tac EVERY_CONG>>rw[]>>
  simp[satisfies_vcclause_def,toList_thm]>>
  match_mp_tac satisfies_cclause_to_cclause>>
  gvs[EVERY_MEM,clause_vars_def,MEM_MAP]>>
  metis_tac[]
QED

(* A DIMACS body line read directly into the checker's representation,
  without the intermediate num lit list *)
Definition parse_vclause_def:
  parse_vclause maxvar ls =
  case parse_until_zero ls of
    SOME (ls,[]) =>
    if EVERY (λl. Num (ABS l) ≤ maxvar) ls
    then SOME ((Vector ls):vcclause)
    else NONE
  | _ => NONE
End

Theorem var_lit_mk_lit[local]:
  var_lit (mk_lit l) = Num (ABS l)
Proof
  rw[mk_lit_def]
QED

Theorem parse_vclause:
  parse_vclause maxvar ls =
  OPTION_MAP (Vector o to_cclause) (parse_lits maxvar ls)
Proof
  rw[parse_vclause_def,parse_lits_def]>>
  rpt TOP_CASE_TAC>>
  gvs[check_maxvar_def,EVERY_MAP,var_lit_mk_lit,to_cclause_def,
    MAP_MAP_o,o_DEF,to_ilit_mk_lit]>>
  fs[EVERY_MEM,EXISTS_MEM]>>
  metis_tac[]
QED

(* The whole body lifts through the conversion *)
Theorem parse_body_gen_parse_vclause:
  ∀ss mv acc.
  parse_body_gen parse_vclause mv ss (conv_cfml acc) =
  OPTION_MAP conv_cfml (parse_body_gen parse_lits mv ss acc)
Proof
  Induct>>rw[parse_body_gen_def]
  >- simp[conv_cfml_def,MAP_REVERSE]>>
  simp[parse_vclause]>>
  Cases_on`parse_lits mv h`>>simp[]>>
  first_x_assum (qspecl_then [`mv`,`x::acc`] mp_tac)>>
  simp[conv_cfml_def]
QED

Theorem parse_dimacs_toks_gen_parse_vclause:
  parse_dimacs_toks_gen parse_vclause tokss =
  OPTION_MAP (λ(v,n,cs). (v,n,conv_cfml cs))
    (parse_dimacs_toks_gen parse_lits tokss)
Proof
  simp[parse_dimacs_toks_gen_def,
    parse_body_gen_parse_vclause |> Q.SPECL [`ss`,`mv`,`[]`]
      |> REWRITE_RULE [conv_cfml_def,MAP]]>>
  rpt TOP_CASE_TAC>>gvs[]
QED

(*** Recovering the parsed formula from the checker's representation ***)

Definition unconv_cfml_def:
  unconv_cfml vcfml = MAP (MAP mk_lit o toList) vcfml
End

Theorem unconv_cfml_conv_cfml:
  EVERY (EVERY nz_lit) cfml ⇒
  unconv_cfml (conv_cfml cfml) = cfml
Proof
  rw[unconv_cfml_def,conv_cfml_def,MAP_MAP_o,o_DEF,toList_thm,
    to_cclause_def]>>
  gvs[MAP_EQ_ID,EVERY_MEM]>>
  metis_tac[mk_lit_to_ilit]
QED

(***
  The CNF input, delivered in the checker's clause representation
 ***)

Definition parse_vcnf_toks_def:
  parse_vcnf_toks tokss = parse_dimacs_toks_gen parse_vclause tokss
End

Theorem parse_vcnf_toks:
  parse_vcnf_toks tokss =
  OPTION_MAP (λ(v,n,cs). (v,n,conv_cfml cs)) (parse_cnf_toks tokss)
Proof
  rw[parse_vcnf_toks_def,parse_cnf_toks_def,
    parse_dimacs_toks_gen_parse_vclause]
QED

val cnf_raw = ``[
  «c this is a comment»;
  «p cnf 5 4 »;
  «    1  4 0»;
  «c this is a comment»;
  «»;
  «    2  2  4 0»;
  «-1 -2 -3 0»;
  «   -4 -5 0»;
  ]``;

(* Blank lines are skipped, and a clause is stored as it was written,
  repeated literal and all *)
Theorem parse_vcnf_toks_test[local]:
  parse_vcnf_toks (MAP toks ^(cnf_raw)) =
  SOME (5,4,
    [Vector [1; 4]; Vector [2; 2; 4]; Vector [-1; -2; -3]; Vector [-4; -5]])
Proof
  EVAL_TAC
QED

(* A run that echoes its input prints unconv_cfml of what it stored, so
  the echoed formula is the one that was written, repeated literal and all *)
Theorem unconv_cfml_test[local]:
  OPTION_MAP (λ(mv,ncl,vcfml). unconv_cfml vcfml)
    (parse_vcnf_toks (MAP toks ^(cnf_raw))) =
  SOME [[Pos 1; Pos 4]; [Pos 2; Pos 2; Pos 4];
        [Neg 1; Neg 2; Neg 3]; [Neg 4; Neg 5]]
Proof
  EVAL_TAC
QED
