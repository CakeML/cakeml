(*
  Formalization of the CP to ILP phase (graph constraints)
*)
Theory cp_to_ilp_graph
Libs
  preamble
Ancestors
  pbc cp ilp cp_to_ilp

(* Subgraph:
   For edge i = (u,v) with selector Es[i],
     sgf<i>: Es[i] = 1 ⇒ Ns[u] = 1, and
     sgt<i>: Es[i] = 1 ⇒ Ns[v] = 1;
   Ns and Es are kept to 0/1 by bound rows
*)

(* E = 1 ⇒ N = 1 *)
Definition sg_row_def:
  sg_row E N =
    ([], [(1i, Neg (INL (Eq E 1))); (1, Pos (INL (Eq N 1)))], 1i)
End

Theorem sg_row_sem:
  iconstraint_sem (sg_row E N) (wi,wb) ⇔
  (wb (INL (Eq E 1)) ⇒ wb (INL (Eq N 1)))
Proof
  simp[sg_row_def,iconstraint_sem_def]>>
  Cases_on ‘wb (INL (Eq E 1))’>>
  Cases_on ‘wb (INL (Eq N 1))’>>
  simp[]
QED

(* the flag of X = 1 *)
Theorem encode_reif_gen_eq1_sem[local]:
  valid_assignment bnd wi ∧
  EVERY (λx. iconstraint_sem x (wi,wb)) (encode_reif_gen bnd (X,Equal,1)) ⇒
  (wb (INL (Eq X 1)) ⇔ varc wi X = 1)
Proof
  strip_tac>>
  drule_all encode_reif_gen_sem_lit>>
  simp[reif_gen_def,cmpop_val_def]
QED

(* the flags and rows of one edge, with nm the nodes keyed by index *)
Definition encode_subgraph_edge_def:
  encode_subgraph_edge bnd nm ((u,v),E) =
  case (lookup u nm, lookup v nm) of
    (SOME Nu, SOME Nv) =>
      encode_reif_gen bnd (E,Equal,1) ++
      encode_reif_gen bnd (Nu,Equal,1) ++
      encode_reif_gen bnd (Nv,Equal,1) ++
      [sg_row E Nu; sg_row E Nv]
  | _ => []
End

Definition cencode_subgraph_edge_def:
  cencode_subgraph_edge bnd nm name (i,((u,v),E)) ec =
  case (lookup u nm, lookup v nm) of
    (SOME Nu, SOME Nv) =>
      let
        (x1,ec1) = cencode_reif_gen bnd (E,Equal,1) ec;
        (x2,ec2) = cencode_reif_gen bnd (Nu,Equal,1) ec1;
        (x3,ec3) = cencode_reif_gen bnd (Nv,Equal,1) ec2
      in
        (Append (Append (Append x1 x2) x3)
          (List (mk_annotate
            [mk_name name («sgf» ^ toString i);
             mk_name name («sgt» ^ toString i)]
            [sg_row E Nu; sg_row E Nv])), ec3)
  | _ => (Nil, ec)
End

Definition encode_subgraph_def:
  encode_subgraph bnd edges Ns Es name =
  let n = LENGTH Ns in
  if LENGTH Es = LENGTH edges ∧ EVERY (λ(u,v). u < n ∧ v < n) edges then
    let nm = fromList Ns in
      FLAT (MAP (encode_subgraph_edge bnd nm) (ZIP (edges,Es))) ++
      abstr (cmk_bounds_all bnd name «N_» Ns 0 1) ++
      abstr (cmk_bounds_all bnd name «E_» Es 0 1)
  else [false_constr]
End

Theorem encode_subgraph_sem_1:
  valid_assignment bnd wi ∧
  subgraph_sem edges Ns Es wi ⇒
  EVERY (λx. iconstraint_sem x (wi,reify_avar cs wi))
    (encode_subgraph bnd edges Ns Es name)
Proof
  strip_tac>>
  fs[subgraph_sem_def]>>
  ‘EVERY (λ(u,v). u < LENGTH Ns ∧ v < LENGTH Ns) edges’ by (
    fs[EVERY_EL]>>
    rw[]>>
    rename1 ‘i < LENGTH edges’>>
    qpat_x_assum ‘∀n. n < LENGTH edges ∧ _ ⇒ _’ (qspec_then ‘i’ mp_tac)>>
    simp[EL_ZIP]>>
    Cases_on ‘EL i edges’>>
    simp[])>>
  simp[encode_subgraph_def,EVERY_FLAT,EVERY_MAP,cmk_bounds_all_sem]>>
  rpt conj_tac
  >~[‘encode_subgraph_edge’]
  >- (
    irule EVERY_MONOTONIC>>
    qpat_assum ‘EVERY _ (ZIP _)’ (irule_at Any)>>
    simp[FORALL_PROD]>>
    rw[encode_subgraph_edge_def,lookup_fromList]>>
    simp[encode_reif_gen_sem_reify_avar,sg_row_sem,reify_avar_def,
      reify_reif_def])>>
  fs[EVERY_MEM]>>
  rw[]>>
  res_tac>>
  intLib.ARITH_TAC
QED

Theorem encode_subgraph_sem_2:
  valid_assignment bnd wi ∧
  EVERY (λx. iconstraint_sem x (wi,wb))
    (encode_subgraph bnd edges Ns Es name) ⇒
  subgraph_sem edges Ns Es wi
Proof
  simp[encode_subgraph_def]>>
  IF_CASES_TAC
  >~[‘[false_constr]’]
  >- simp[]>>
  strip_tac>>
  gvs[subgraph_sem_def,EVERY_FLAT,EVERY_MAP,cmk_bounds_all_sem]>>
  rpt conj_tac
  >~[‘varc _ (EL _ Ns) = 1’]
  >- (
    simp[EVERY_MEM,FORALL_PROD]>>
    rpt strip_tac>>
    rename1 ‘MEM ((u,v),E) (ZIP _)’>>
    ‘MEM (u,v) edges’ by (
      qpat_x_assum ‘MEM _ (ZIP _)’ mp_tac>>
      simp[MEM_ZIP]>>
      strip_tac>>
      simp[EL_MEM])>>
    ‘u < LENGTH Ns ∧ v < LENGTH Ns’ by (
      qpat_x_assum ‘EVERY _ edges’ mp_tac>>
      simp[EVERY_MEM]>>
      disch_then drule>>
      simp[])>>
    qpat_x_assum ‘EVERY _ (ZIP _)’ mp_tac>>
    simp[Once EVERY_MEM]>>
    disch_then drule>>
    simp[encode_subgraph_edge_def,lookup_fromList,sg_row_sem]>>
    strip_tac>>
    imp_res_tac encode_reif_gen_eq1_sem>>
    gvs[])>>
  rw[EVERY_MEM]>>
  res_tac>>
  intLib.ARITH_TAC
QED

Definition cencode_subgraph_def:
  cencode_subgraph bnd edges Ns Es name ec =
  let n = LENGTH Ns in
  if LENGTH Es = LENGTH edges ∧ EVERY (λ(u,v). u < n ∧ v < n) edges then
    let
      nm = fromList Ns;
      (xs,ec') =
        fold_cenc (cencode_subgraph_edge bnd nm name)
          (enumerate 0 (ZIP (edges,Es))) ec
    in
      (Append (Append xs (cmk_bounds_all bnd name «N_» Ns 0 1))
        (cmk_bounds_all bnd name «E_» Es 0 1), ec')
  else (cfalse_constr, ec)
End

Theorem cencode_subgraph_edge_sem[local]:
  valid_assignment bnd wi ∧
  cencode_subgraph_edge bnd nm name h ec = (ys,ec') ⇒
  enc_rel wi ys ((λ(i,e). encode_subgraph_edge bnd nm e) h) ec ec'
Proof
  PairCases_on ‘h’>>
  rename1 ‘cencode_subgraph_edge _ _ _ (i,(u,v),E)’>>
  rw[cencode_subgraph_edge_def,encode_subgraph_edge_def]>>
  Cases_on ‘lookup u nm’>>
  Cases_on ‘lookup v nm’>>
  gvs[UNCURRY_EQ]>>
  imp_res_tac enc_rel_encode_reif_gen>>
  irule enc_rel_Append>>
  irule_at Any enc_rel_List_mk_annotate>>
  ntac 2 (
    irule enc_rel_Append>>
    first_assum (irule_at Any))>>
  simp[]
QED

Theorem encode_subgraph_edges_enumerate[local]:
  FLAT (MAP (encode_subgraph_edge bnd nm) ls) =
  FLAT (MAP (λ(i,e). encode_subgraph_edge bnd nm e) (enumerate 0 ls))
Proof
  simp[MAP_enumerate_MAPi]>>
  AP_TERM_TAC>>
  simp[MAP_EQ_f]
QED

Theorem cencode_subgraph_sem:
  valid_assignment bnd wi ∧
  cencode_subgraph bnd edges Ns Es name ec = (es, ec') ⇒
  enc_rel wi es (encode_subgraph bnd edges Ns Es name) ec ec'
Proof
  rw[cencode_subgraph_def,encode_subgraph_def]>>
  gvs[UNCURRY_EQ]>>
  irule enc_rel_Append>>
  irule_at Any enc_rel_abstr>>
  irule enc_rel_Append>>
  irule_at Any enc_rel_abstr>>
  simp[encode_subgraph_edges_enumerate]>>
  irule enc_rel_fold_cenc>>
  first_assum (irule_at Any)>>
  metis_tac[cencode_subgraph_edge_sem]
QED

Definition encode_graph_constr_def:
  encode_graph_constr bnd c name =
  case c of
    Subgraph edges Ns Es => encode_subgraph bnd edges Ns Es name
End

Theorem encode_graph_constr_sem_1:
  valid_assignment bnd wi ∧
  ALOOKUP cs name = SOME (Graph c) ∧
  graph_constr_sem c wi ⇒
  EVERY (λx. iconstraint_sem x (wi,reify_avar cs wi))
    (encode_graph_constr bnd c name)
Proof
  Cases_on`c`>>
  rw[encode_graph_constr_def,graph_constr_sem_def]>>
  metis_tac[encode_subgraph_sem_1]
QED

Theorem encode_graph_constr_sem_2:
  valid_assignment bnd wi ∧
  EVERY (λx. iconstraint_sem x (wi,wb))
    (encode_graph_constr bnd c name) ⇒
  graph_constr_sem c wi
Proof
  Cases_on`c`>>
  rw[encode_graph_constr_def,graph_constr_sem_def]>>
  metis_tac[encode_subgraph_sem_2]
QED

(* Concrete encodings *)
Definition cencode_graph_constr_def:
  cencode_graph_constr bnd c name ec =
  case c of
    Subgraph edges Ns Es => cencode_subgraph bnd edges Ns Es name ec
End

Theorem cencode_graph_constr_sem:
  valid_assignment bnd wi ∧
  cencode_graph_constr bnd c name ec = (es, ec') ⇒
  enc_rel wi es (encode_graph_constr bnd c name) ec ec'
Proof
  Cases_on‘c’>>
  rw[cencode_graph_constr_def,encode_graph_constr_def]>>
  metis_tac[cencode_subgraph_sem]
QED
