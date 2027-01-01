(*
  Syntax and semantics of CNF
*)
Theory cnf
Ancestors
  misc
Libs
  preamble

Datatype:
  lit = Pos 'a | Neg 'a
End

(* Clauses and their semantics *)
Type clause = ``:'a lit list``;
Type assignment = ``:'a -> bool``;

Definition satisfies_lit_def:
  satisfies_lit (w:'a assignment) l ⇔
  (case l of Pos x => w x | Neg x => ¬w x)
End

Definition satisfies_clause_def:
  satisfies_clause w (c:'a clause) ⇔
  (∃l. l ∈ set c ∧ satisfies_lit w l)
End

Definition satisfies_fml_gen_def:
  satisfies_fml_gen sem w fml ⇔
  (∀c. c ∈ fml ⇒ sem w c)
End

Definition satisfies_cnf_def:
  satisfies_cnf = satisfies_fml_gen satisfies_clause
End

Definition satisfiable_cnf_def:
  satisfiable_cnf fml ⇔
  (∃w. satisfies_cnf w fml)
End

Definition unsatisfiable_cnf_def:
  unsatisfiable_cnf fml ⇔
  ¬ satisfiable_cnf fml
End

(* The assignments in ws, each restricted to the variables in D *)
Definition models_def:
  models D (ws:'a assignment -> bool) = IMAGE (λw. D ∩ w) ws
End

(* Assignments that agree on the variables in D *)
Definition agree_on_def:
  agree_on D w w' ⇔
  ∀x. x ∈ D ⇒ w x = w' x
End

Theorem agree_on_refl[simp]:
  agree_on D X X
Proof
  rw[agree_on_def]
QED

Theorem agree_on_trans:
  agree_on D w w' ∧ agree_on D w' w'' ⇒
  agree_on D w w''
Proof
  rw[agree_on_def]
QED

Theorem agree_on_SUBSET:
  agree_on s w w' ∧
  t ⊆ s ⇒
  agree_on t w w'
Proof
  rw[agree_on_def,SUBSET_DEF]
QED

(* The sets in a list are disjoint, any two of them *)
Definition all_disjoint_def:
  all_disjoint ls ⇔
  (∀i j.
    i < LENGTH ls ∧ j < LENGTH ls ∧ i ≠ j ⇒
    DISJOINT (EL i ls) (EL j ls))
End

Theorem all_disjoint_NIL[simp]:
  all_disjoint []
Proof
  rw[all_disjoint_def]
QED

Theorem all_disjoint_CONS:
  all_disjoint (x::ys) ⇔
  ((∀y. MEM y ys ⇒ DISJOINT x y) ∧
  all_disjoint ys)
Proof
  rw[all_disjoint_def]>>eq_tac>>rw[]
  >- (
    gvs[MEM_EL]>>
    first_x_assum(qspecl_then[`0`,`SUC n`] mp_tac)>>
    simp[])
  >- (
    first_x_assum(qspecl_then[`SUC i`,`SUC j`] mp_tac)>>
    simp[])>>
  rw[EL_CONS_IF]>>gvs[]
  >- (
    first_x_assum match_mp_tac>>
    simp[MEM_EL]>>
    Cases_on`j`>>fs[]>>
    metis_tac[])
  >- (
    simp[Once DISJOINT_SYM]>>
    first_x_assum match_mp_tac>>
    simp[MEM_EL]>>
    Cases_on`i`>>fs[]>>
    metis_tac[]) >>
  first_x_assum match_mp_tac>>
  simp[]>>
  Cases_on`i`>>Cases_on`j`>>gvs[]
QED

Theorem all_disjoint_APPEND:
  all_disjoint (xs ++ ys) ⇔
  all_disjoint xs ∧ all_disjoint ys ∧
  DISJOINT (BIGUNION (set xs)) (BIGUNION (set ys))
Proof
  Induct_on`xs`>>
  rw[all_disjoint_CONS]>>
  eq_tac>>
  rw[]>>
  gvs[]>>
  metis_tac[DISJOINT_SYM]
QED

Theorem all_disjoint_2:
  all_disjoint [X;Y] ⇔
  DISJOINT X Y
Proof
  rw[all_disjoint_def]>>
  `∀i. i < 2 ⇔ i = 0n ∨ i = 1` by
    intLib.ARITH_TAC>>
  rw[SF DNF_ss]>>
  metis_tac[DISJOINT_SYM]
QED

Theorem all_disjoint_SUBSET:
  LIST_REL (λx y. y ⊆ x) xs ys ∧
  all_disjoint xs ⇒
  all_disjoint ys
Proof
  rw[all_disjoint_def,LIST_REL_EL_EQN]>>
  metis_tac[DISJOINT_SYM,DISJOINT_SUBSET]
QED

Theorem all_disjoint_FILTER:
  ∀ls.
  (∀x. LENGTH (FILTER (λi. x ∈ f i) ls) ≤ 1) ⇒
  all_disjoint (MAP f ls)
Proof
  Induct
  >- rw[all_disjoint_def]>>
  rw[all_disjoint_CONS,MEM_MAP]
  >- (
    rw[DISJOINT_ALT]>>
    strip_tac>>
    first_x_assum(qspec_then`x` mp_tac)>>
    simp[DECIDE``1 ≤ n ⇔ n ≠ 0n``,FILTER_EQ_NIL,EXISTS_MEM]>>
    metis_tac[])>>
  first_x_assum irule>>
  rw[]>>
  first_x_assum(qspec_then`x` mp_tac)>>
  rw[]
QED

(* Free variables *)
Definition var_lit_def[simp]:
  (var_lit (Pos v) = v) ∧
  (var_lit (Neg v) = v)
End

Definition clause_vars_def:
  (clause_vars (c:'a clause) = set (MAP var_lit c))
End

(* Helpers *)
Theorem satisfies_fml_gen_lookup:
  FLOOKUP fml h = SOME c ∧
  satisfies_fml_gen sem w (FRANGE fml) ⇒
  sem w c
Proof
  rw[satisfies_fml_gen_def,FRANGE_FLOOKUP]>>
  metis_tac[]
QED

Theorem satisfies_fml_gen_delete:
  satisfies_fml_gen sem w (FRANGE fml) ⇒
  satisfies_fml_gen sem w (FRANGE (fml \\ n))
Proof
  rw[satisfies_fml_gen_def]>>
  fs[FRANGE_FLOOKUP,DOMSUB_FLOOKUP_THM] >>
  metis_tac[]
QED

Definition delete_ids_def:
  delete_ids fml ls =
  FOLDL (\a b. a \\ b) (fml :α |-> β) ls
End

Theorem satisfies_fml_gen_delete_ids:
  satisfies_fml_gen f w (FRANGE fml) ⇒
  satisfies_fml_gen f w (FRANGE (delete_ids fml ls))
Proof
  simp[delete_ids_def]>>
  qid_spec_tac`fml`>>
  Induct_on`ls`>>rw[]>>
  first_x_assum irule>>
  metis_tac[satisfies_fml_gen_delete]
QED

Theorem FRANGE_delete_ids_SUBSET:
  ∀ls fml.
  FRANGE (delete_ids fml ls) ⊆ FRANGE fml
Proof
  simp[delete_ids_def]>>
  Induct>>rw[]>>
  irule SUBSET_TRANS>>
  first_x_assum (irule_at Any)>>
  simp[FRANGE_DOMSUB_SUBSET]
QED

Theorem satisfies_fml_gen_insert:
  satisfies_fml_gen f w (FRANGE fml) ∧
  f w vc ⇒
  satisfies_fml_gen f w (FRANGE (fml |+ (n, vc) ))
Proof
  rw[satisfies_fml_gen_def]>>
  gvs[FRANGE_FLOOKUP,PULL_EXISTS,DOMSUB_FLOOKUP_THM,AllCaseEqs()]>>
  metis_tac[]
QED

(* Build a fmap from a list *)
Definition build_fml_def:
  (build_fml (id:num) [] = FEMPTY) ∧
  (build_fml id (cl::cls) =
     (build_fml (id+1) cls) |+ (id,cl))
End

Theorem lookup_build_fml:
  ∀ls n acc i.
  FLOOKUP (build_fml n ls) i =
  if n ≤ i ∧ i < n + LENGTH ls
  then SOME (EL (i-n) ls)
  else NONE
Proof
  Induct>>rw[build_fml_def,FLOOKUP_UPDATE]>>
  `i-n = SUC(i-(n+1))` by DECIDE_TAC>>
  simp[]
QED

Theorem range_build_fml:
  ∀ls id. FRANGE (build_fml id ls) = set ls
Proof
  Induct>>fs[build_fml_def]>>
  fs[EXTENSION]>>
  rw[EQ_IMP_THM]
  >- (
    fs[FRANGE_FLOOKUP,DOMSUB_FLOOKUP_THM]>>
    metis_tac[]) >>
  first_x_assum(qspecl_then[`id+1`,`x`] mp_tac)>>
  rw[] >>
  fs[FRANGE_FLOOKUP,DOMSUB_FLOOKUP_THM] >>
  Cases_on `x = h` >> fs[] >>
  qexists_tac`k`>>simp[] >>
  fs[lookup_build_fml]
QED

Definition negate_def:
  negate (Pos n) = Neg n ∧
  negate (Neg n) = Pos n
End

Theorem var_lit_negate[simp]:
  var_lit (negate x) = var_lit x
Proof
  Cases_on ‘x’ \\ gvs [negate_def, var_lit_def]
QED

Theorem satisfies_lit_negate:
  satisfies_lit w (negate y) = ~ satisfies_lit w y
Proof
  Cases_on ‘y’ \\ gvs [negate_def, satisfies_lit_def]
QED

(* Satisfaction of finite formulas *)
Theorem satisfies_cnf_INSERT:
  satisfies_cnf w (x INSERT s) ⇔
  satisfies_clause w x ∧ satisfies_cnf w s
Proof
  fs [satisfies_cnf_def, satisfies_fml_gen_def, SF DNF_ss]
QED

Theorem satisfies_cnf_set:
  satisfies_cnf w (set xs) = EVERY (satisfies_clause w) xs
Proof
  fs [satisfies_cnf_def, satisfies_fml_gen_def, EVERY_MEM]
QED

Theorem satisfies_cnf_UNION_IMP:
  satisfies_cnf w (x ∪ y) ⇒
  satisfies_cnf w x ∧ satisfies_cnf w y
Proof
  fs [satisfies_cnf_def, satisfies_fml_gen_def]
QED

Theorem IMP_satisfies_cnf_UNION:
  satisfies_cnf w x ∧ satisfies_cnf w y ⇒
  satisfies_cnf w (x ∪ y)
Proof
  fs [satisfies_cnf_def, satisfies_fml_gen_def, SF DNF_ss]
QED

Theorem satisfies_cnf_SUBSET:
  satisfies_cnf w s ∧ t ⊆ s ⇒ satisfies_cnf w t
Proof
  fs [satisfies_cnf_def, satisfies_fml_gen_def, SUBSET_DEF]
QED

