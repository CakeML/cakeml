(*
  Defines one Boolean evaluation of an SCPOG, from a truth value for each
  literal. It is used to show that a circuit implies a clause, and that it is
  decomposable.
*)
Theory scpog_eval
Ancestors
  misc cnf ccnf scpog_cnf
Libs
  preamble

(* A product or Skolem node is true if some argument is, a sum if Q holds of
  its arguments. A literal that is not a node has the value given by f.

  With Q = EVERY this follows falsity: if f only holds of false literals,
  eval_scp only holds of false nodes.
  With Q = EXISTS it follows occurrence: if f holds of the literals of a
  variable, eval_scp holds of the nodes above it. *)
Definition eval_scp_def:
  (eval_scp Q f (r:int) [] = f r) ∧
  (eval_scp Q f r ((v,n)::ns) =
    if v = var_ilit r then
      case n of
        Pro (Vector ls) => EXISTS (λi. eval_scp Q f i ns) ls
      | Sum (Vector ls) => Q (λi. eval_scp Q f i ns) ls
      | Sko (Vector ls) => EXISTS (λi. eval_scp Q f i ns) ls
    else
      eval_scp Q f r ns)
End

(* Some product or Skolem node has two argument positions that are true *)
Definition overlap_scp_def:
  (overlap_scp Q f [] = F) ∧
  (overlap_scp Q f ((v,n)::ns) =
    ((case n of
        Pro (Vector ls) => 1 < LENGTH (FILTER (λi. eval_scp Q f i ns) ls)
      | Sum (Vector ls) => F
      | Sko (Vector ls) => 1 < LENGTH (FILTER (λi. eval_scp Q f i ns) ls)) ∨
    overlap_scp Q f ns))
End

Theorem eval_scp_ALOOKUP_NONE:
  ∀ns.
  ALOOKUP ns (var_ilit r) = NONE ⇒
  (eval_scp Q f r ns ⇔ f r)
Proof
  Induct>-rw[eval_scp_def]>>
  Cases>>
  rw[eval_scp_def]
QED

(* If f only holds of literals that w falsifies, then so does eval_scp *)
Theorem eval_scp_EVERY_not_sat_scp:
  D ∩ E = {} ∧ Y ∩ E = {} ∧
  (∀l. f l ⇒ ¬satisfies_ilit w l) ⇒
  ∀ns r.
  dir_scp D Y E ns ∧
  (var_ilit r ∈ E ⇒ r > 0) ∧
  eval_scp EVERY f r ns ⇒
  ¬sat_scp T r ns w
Proof
  strip_tac>>
  Induct
  >- rw[eval_scp_def,sat_scp_def]>>
  Cases>>
  rename1`(v,n)::ns`>>
  rw[eval_scp_def,sat_scp_def,dir_scp_def]>>
  gvs[match_lit_def]>>
  namedCases_on`n` ["ls","ls","ls"]>>
  Cases_on`ls`>>
  gvs[EVERY_MEM,EXISTS_MEM,is_data_ext_lit_def,EXTENSION]>>
  metis_tac[]
QED

Theorem eval_scp_EXISTS_vars_scp:
  ∀ns r.
  eval_scp EXISTS (λl. var_ilit l = x) r ns ⇔
  x ∈ vars_scp T r ns
Proof
  Induct
  >- (rw[eval_scp_def,vars_scp_def]>>metis_tac[])>>
  Cases>>
  rw[eval_scp_def,vars_scp_def]>>
  ntac 2 TOP_CASE_TAC>>
  rw[EXISTS_MEM,PULL_EXISTS]>>
  metis_tac[]
QED

(* Only the variables in D and Y have to be tested *)
Theorem overlap_scp_decomposable_scp:
  ∀ns r.
  (∀x. x ∈ D ∪ Y ⇒ ¬overlap_scp EXISTS (λl. var_ilit l = x) ns) ∧
  dir_scp D Y E ns ⇒
  decomposable_scp T r ns
Proof
  Induct
  >- rw[decomposable_scp_def]>>
  Cases>>
  rename1`(v,n)::ns`>>
  rw[]>>
  `∀r. decomposable_scp T r ns` by (
    rw[]>>
    first_x_assum irule>>
    gvs[dir_scp_def,overlap_scp_def]>>
    metis_tac[])>>
  rw[decomposable_scp_def]>>
  `∀ls. EVERY (λl. var_ilit l ∈ D ∪ Y ∨ MEM (var_ilit l) (MAP FST ns)) ls ∧
    (∀x. x ∈ D ∪ Y ⇒
      LENGTH (FILTER (λi. x ∈ vars_scp T i ns) ls) ≤ 1) ⇒
    all_disjoint (MAP (λi. vars_scp T i ns) ls)` by (
    rw[]>>
    irule all_disjoint_FILTER>>
    rw[]>>
    Cases_on`x ∈ D ∪ Y`
    >- gvs[]>>
    `FILTER (λi. x ∈ vars_scp T i ns) ls = []` by (
      rw[FILTER_EQ_NIL,EVERY_MEM]>>
      rename1`MEM i ls`>>
      `vars_scp T i ns ⊆ D ∪ Y` by (
        irule vars_scp_SUBSET>>
        fs[dir_scp_def,EVERY_MEM]>>
        metis_tac[])>>
      metis_tac[SUBSET_DEF])>>
    simp[])>>
  ntac 2 TOP_CASE_TAC>>
  gvs[dir_scp_def,overlap_scp_def,eval_scp_EXISTS_vars_scp,NOT_LESS]>>
  first_x_assum irule>>
  gvs[EVERY_MEM,is_data_ext_lit_def]>>
  metis_tac[]
QED

Theorem eval_scp_EXISTS_F:
  ∀ns r. ¬eval_scp EXISTS (λl. F) r ns
Proof
  Induct
  >- rw[eval_scp_def]>>
  Cases>>
  rw[eval_scp_def]>>
  ntac 2 TOP_CASE_TAC>>
  rw[]
QED

Theorem overlap_scp_EXISTS_F:
  ∀ns. ¬overlap_scp EXISTS (λl. F) ns
Proof
  Induct
  >- rw[overlap_scp_def]>>
  Cases>>
  rw[overlap_scp_def,eval_scp_EXISTS_F]>>
  ntac 2 TOP_CASE_TAC>>
  rw[]
QED
