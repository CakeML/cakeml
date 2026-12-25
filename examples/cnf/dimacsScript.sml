(*
  Syntax and semantics of CNF in the DIMACS format
*)
Theory dimacs
Ancestors
  misc cnf syntax_helper input_lex mlstring mlint
Libs
  preamble

(* This file provides a surface syntax and semantics that closely resembles
  the meaning of CNF DIMACS files.

  Clauses, literals and their semantics are inherited from cnf; the DIMACS
  header, comment stripping and body engine from input_lex; literal
  print/parse from syntax_helper. *)

(***
  A parser and printer for CNF in CakeML
 ***)

Definition parse_cnf_toks_def:
  parse_cnf_toks tokss = parse_dimacs_toks_gen parse_lits tokss
End

Definition parse_cnf_def:
  parse_cnf strs =
  let tokss = MAP toks strs in
  case parse_cnf_toks tokss of
    NONE => NONE
  | SOME (nvars, nclauses, ls) => SOME ls
End

(* CNF printer *)

(* The largest variable occurring in cs *)
Definition max_cnf_def:
  max_cnf cs = max_list 0 (MAP (max_list 0 o MAP var_lit) cs)
End

(* The header declares v as the variable count *)
Definition print_cnf_def:
  print_cnf v cs =
  print_header_line v (LENGTH cs) ::
  MAP (print_lits #"\n") cs
End

(***
  Round trip: parsing the printed formula returns it unchanged, when the
  declared variable count bounds every variable
 ***)

Theorem max_cnf_clause:
  MEM c cs ∧ MEM l c ⇒
  var_lit l ≤ max_cnf cs
Proof
  rw[max_cnf_def]>>
  irule le_max_list>>
  simp[MEM_MAP,PULL_EXISTS]>>
  irule_at Any le_max_list>>
  simp[MEM_MAP,PULL_EXISTS]>>
  metis_tac[LESS_EQ_REFL]
QED

Theorem LIST_REL_parse_lits_print[local]:
  EVERY (EVERY nz_lit) cs ∧
  EVERY (EVERY (λl. var_lit l ≤ v)) cs ⇒
  LIST_REL (λs c. parse_lits v s = SOME c)
    (MAP toks (MAP (print_lits #"\n") cs)) cs
Proof
  strip_tac>>
  simp[LIST_REL_MAP1,LIST_REL_EL_EQN]>>
  rw[]>>
  DEP_REWRITE_TAC[parse_lits_print_lits]>>
  gvs[EVERY_EL]
QED

Theorem parse_cnf_toks_print_cnf_toks:
  EVERY (EVERY nz_lit) cs ∧
  EVERY (EVERY (λl. var_lit l ≤ v)) cs
  ⇒
  ∃mv cl.
  parse_cnf_toks (MAP toks (print_cnf v cs)) = SOME (mv,cl,cs)
Proof
  strip_tac>>
  simp[parse_cnf_toks_def,parse_dimacs_toks_gen_def,print_cnf_def]>>
  qmatch_goalsub_abbrev_tac`print_header_line a b`>>
  simp[Once toks_def]>>
  assume_tac print_header_line_first>>fs[]>>
  pop_assum sym_sub_tac>>
  `tokenize «p» = INL «p»` by EVAL_TAC>>
  simp[keep_line_def]>>
  simp[GSYM toks_def,parse_header_line_print_header_line]>>
  simp[FILTER_keep_line_print_lits]>>
  simp[Abbr`b`]>>
  qmatch_goalsub_abbrev_tac`parse_body_gen _ _ ss []`>>
  `LIST_REL (λs c. parse_lits a s = SOME c) ss cs` by
    simp[Abbr`ss`,LIST_REL_parse_lits_print]>>
  drule parse_body_gen_LIST_REL>>
  disch_then(qspec_then`[]` mp_tac)>>
  simp[]
QED

Theorem parse_cnf_print_cnf:
  EVERY (EVERY nz_lit) cs ∧
  EVERY (EVERY (λl. var_lit l ≤ v)) cs
  ⇒
  parse_cnf (print_cnf v cs) = SOME cs
Proof
  rw[parse_cnf_def]>>
  assume_tac parse_cnf_toks_print_cnf_toks>>
  gvs[]
QED

(***
  Everything the parser accepts uses non-zero literals
 ***)

Theorem parse_cnf_toks_nz_lit:
  parse_cnf_toks tokss = SOME (v,n,cs) ⇒
  EVERY (EVERY nz_lit) cs
Proof
  strip_tac>>
  gvs[parse_cnf_toks_def,parse_dimacs_toks_gen_def,AllCaseEqs()]>>
  drule parse_body_gen_EVERY>>
  disch_then match_mp_tac>>
  simp[]>>
  metis_tac[parse_lits_nz_lit]
QED

Theorem parse_cnf_nz_lit:
  parse_cnf ls = SOME cs ⇒
  EVERY (EVERY nz_lit) cs
Proof
  strip_tac>>gvs[parse_cnf_def,AllCaseEqs()]>>
  metis_tac[parse_cnf_toks_nz_lit]
QED

(***
  Every literal the parser accepts is bounded by the declared variable count
 ***)

Theorem parse_cnf_toks_bound:
  parse_cnf_toks tokss = SOME (v,n,cs) ⇒
  EVERY (EVERY (λl. var_lit l ≤ v)) cs
Proof
  strip_tac>>
  gvs[parse_cnf_toks_def,parse_dimacs_toks_gen_def,AllCaseEqs()]>>
  drule parse_body_gen_EVERY>>
  disch_then match_mp_tac>>
  simp[]>>
  rw[]>>
  gvs[parse_lits_def,AllCaseEqs(),check_maxvar_def]
QED

(***
  Projected CNF: the projection set is declared by "c p show v1 .. vn 0"
  comment lines
 ***)

(* The variables of a "c p show v1 .. vn 0" line: NONE when the line is not
  a show line, SOME NONE when it is a malformed one *)
Definition show_line_def:
  (show_line (INL c :: INL p :: INL s :: rest) =
    if c = «c» ∧ p = «p» ∧ s = «show» then
      SOME (case parse_until_zero_nn rest of
              SOME (vs,[]) => SOME vs
            | _ => NONE)
    else NONE) ∧
  (show_line _ = NONE)
End

(* Show lines are comment lines *)
Theorem keep_line_show_line:
  keep_line l ⇒ show_line l = NONE
Proof
  Cases_on`show_line l`>>
  gvs[oneline show_line_def,AllCaseEqs(),keep_line_def]
QED

Definition add_proj_def:
  add_proj vs D =
    SOME (case D of NONE => vs | SOME us => vs ++ us)
End

(* The projection read so far, updated by one line: NONE once a malformed
  show line is seen, SOME NONE while there is no show line *)
Definition proj_line_def:
  proj_line l P =
    case show_line l of
      NONE => P
    | SOME NONE => NONE
    | SOME (SOME vs) => OPTION_MAP (add_proj vs) P
End

Definition parse_proj_def:
  (parse_proj [] P = P) ∧
  (parse_proj (l::ls) P = parse_proj ls (proj_line l P))
End

(* Every shown variable is declared *)
Definition proj_bounded_def:
  proj_bounded nv D ⇔
    case D of NONE => T | SOME vs => EVERY (λv:num. v ≤ nv) vs
End

(* The data variables: the shown ones, or every declared variable when
  there is no show line *)
Definition data_vars_def:
  data_vars nv D =
    case D of NONE => count (nv + 1) DELETE 0 | SOME vs => set vs
End

(* The projection, when every show line is well formed and shows only
  declared variables *)
Definition check_proj_def:
  check_proj nv P =
    case P of
      NONE => NONE
    | SOME D => if proj_bounded nv D then SOME D else NONE
End

(* A projected CNF: the number of variables, the projection and the
  clauses *)
Definition parse_pcnf_toks_def:
  parse_pcnf_toks tokss =
  case parse_cnf_toks tokss of
    NONE => NONE
  | SOME (nv,ncl,cs) =>
    case check_proj nv (parse_proj tokss (SOME NONE)) of
      NONE => NONE
    | SOME D => SOME (nv,D,cs)
End

Definition parse_pcnf_def:
  parse_pcnf strs = parse_pcnf_toks (MAP toks strs)
End

Theorem parse_pcnf_toks_nz_lit:
  parse_pcnf_toks tokss = SOME (nv,D,cs) ⇒
  EVERY (EVERY nz_lit) cs
Proof
  rw[parse_pcnf_toks_def,AllCaseEqs()]>>
  metis_tac[parse_cnf_toks_nz_lit]
QED

Theorem parse_pcnf_toks_bound:
  parse_pcnf_toks tokss = SOME (nv,D,cs) ⇒
  EVERY (EVERY (λl. var_lit l ≤ nv)) cs ∧
  data_vars nv D ⊆ count (nv + 1)
Proof
  rw[parse_pcnf_toks_def,check_proj_def,AllCaseEqs()]
  >- metis_tac[parse_cnf_toks_bound]>>
  Cases_on`D`>>
  gvs[data_vars_def,proj_bounded_def,SUBSET_DEF,EVERY_MEM]>>
  rw[]>>
  first_x_assum drule>>
  simp[]
QED

Theorem parse_proj_nz_var[local]:
  ∀tokss P.
  parse_proj tokss P = SOME (SOME vs) ∧ (∀us. P = SOME (SOME us) ⇒ ¬MEM 0 us) ⇒
  ¬MEM 0 vs
Proof
  Induct>>
  simp[parse_proj_def]>>
  rpt gen_tac>>
  strip_tac>>
  first_x_assum drule>>
  disch_then irule>>
  rpt gen_tac>>
  simp[proj_line_def,oneline show_line_def,AllCaseEqs(),add_proj_def]>>
  strip_tac>>
  gvs[]>>
  imp_res_tac parse_until_zero_nn_nz
QED

(* No variable is called 0 *)
Theorem parse_pcnf_toks_nz_var:
  parse_pcnf_toks tokss = SOME (nv,D,cs) ⇒
  0 ∉ data_vars nv D
Proof
  rw[parse_pcnf_toks_def,check_proj_def,AllCaseEqs()]>>
  Cases_on`D`>>
  simp[data_vars_def]>>
  drule parse_proj_nz_var>>
  simp[]
QED
