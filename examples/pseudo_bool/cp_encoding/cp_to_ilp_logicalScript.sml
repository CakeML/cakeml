(*
  Formalization of the CP to ILP phase (logical constraints)
*)
Theory cp_to_ilp_logical
Libs
  preamble
Ancestors
  pbc pbc_encode cp ilp cp_to_ilp

(* The reification term inside a one-sided (INL) or full (INR) tag *)
Definition reif_term_def[simp]:
  (reif_term (INL Y) = Y) ∧
  (reif_term (INR Y) = Y)
End

(* And constraint: Y ⇒ ∀i. Xs[i] (INL Y), Y ⇔ ∀i. Xs[i] (INR Y)
  where Y and the Xs[i] are reification terms (Z,cmp,v).
  The pos row is Y ⇒ ∀i. Xs[i]; the neg row, for INR only, is the converse. *)
Definition encode_and_aux_def:
  encode_and_aux bnd Xs Yr =
  let
    Y = reif_term Yr;
    pos = ([], (-&LENGTH Xs, reif_gen Y) :: MAP (λX. (1, reif_gen X)) Xs, 0);
    neg = ([], (-1, negate (reif_gen Y)) :: MAP (λX. (1, negate (reif_gen X))) Xs, 0)
  in
    case Yr of
      INL _ => [pos]
    | INR _ => [pos; neg]
End

Definition encode_and_def:
  encode_and bnd Xs Yr =
  FLAT (MAP (λX. encode_reif_gen bnd X) Xs) ++
  encode_reif_gen bnd (reif_term Yr) ++
  encode_and_aux bnd Xs Yr
End

Theorem neg_add_ge_0[local]:
  -b + a ≥ 0 ⇔ a ≥ (b:int)
Proof
  intLib.ARITH_TAC
QED

Theorem iSUM_MAP_b2i_ge_0[local]:
  iSUM (MAP (λp. b2i (f p)) ls) ≥ 0
Proof
  simp[integerTheory.int_ge,iSUM_MAP_b2i_bound]
QED

(* The and rows, read on the literals: Y ⇒ ∀i. Xs[i] (pos), and for INR also
  the converse (neg). *)
Theorem encode_and_aux_sem:
  EVERY (λx. iconstraint_sem x (wi,wb)) (encode_and_aux bnd Xs Yr) ⇔
  case Yr of
    INL Y => (lit wb (reif_gen Y) ⇒ EVERY (λX. lit wb (reif_gen X)) Xs)
  | INR Y => (lit wb (reif_gen Y) ⇔ EVERY (λX. lit wb (reif_gen X)) Xs)
Proof
  Cases_on ‘Yr’>>
  simp[encode_and_aux_def,eval_lin_term_def,MAP_MAP_o,o_DEF,lit_negate,
    pbcTheory.neg_b2i]>>
  rename1 ‘lit wb (reif_gen Y)’>>
  Cases_on ‘lit wb (reif_gen Y)’>>
  simp[neg_add_ge_0,iSUM_MAP_b2i_ge_0,EVERY_MEM,EXISTS_MEM]
QED

Theorem encode_and_sem_1:
  valid_assignment bnd wi ∧
  and_sem Xs Y wi ⇒
  EVERY (λx. iconstraint_sem x (wi,reify_avar cs wi))
    (encode_and bnd Xs Y)
Proof
  rw[encode_and_def,EVERY_FLAT,EVERY_MAP,encode_reif_gen_sem_reify_avar,
    encode_and_aux_sem]>>
  Cases_on ‘Y’>>
  gs[and_sem_def,reify_sem_def,lit_reify_avar_reif_gen_alt,EVERY_MEM]
QED

Theorem encode_and_sem_2:
  valid_assignment bnd wi ∧
  EVERY (λx. iconstraint_sem x (wi,wb))
    (encode_and bnd Xs Y) ⇒
  and_sem Xs Y wi
Proof
  rw[encode_and_def,EVERY_FLAT,encode_and_aux_sem]>>
  ‘lit wb (reif_gen (reif_term Y)) ⇔ reify_cmp_val wi (reif_term Y)’ by
    metis_tac[encode_reif_gen_sem_lit]>>
  ‘∀X. MEM X Xs ⇒ (lit wb (reif_gen X) ⇔ reify_cmp_val wi X)’ by
    metis_tac[encode_reif_gen_sem_lit,EVERY_MEM,MEM_MAP]>>
  Cases_on ‘Y’>>
  gs[and_sem_def,reify_sem_def,EVERY_MEM]
QED

Definition cencode_and_aux_def:
  cencode_and_aux bnd Xs Yr name =
  List $ mk_annotate
    [mk_name name $ «pos»; mk_name name $ «neg»]
    (encode_and_aux bnd Xs Yr)
End

Definition cencode_and_def:
  cencode_and bnd Xs Yr name ec =
  let
    (xs,ec') = fold_cenc (λX ec. cencode_reif_gen bnd X ec) Xs ec;
    (xs',ec'') = cencode_reif_gen bnd (reif_term Yr) ec'
  in
    (Append
      (Append xs xs')
      (cencode_and_aux bnd Xs Yr name),
    ec'')
End

Theorem cencode_and_sem:
  valid_assignment bnd wi ∧
  cencode_and bnd Xs Y name ec = (es, ec') ⇒
  enc_rel wi es (encode_and bnd Xs Y) ec ec'
Proof
  rw[cencode_and_def,encode_and_def]>>
  gvs[AllCaseEqs(),UNCURRY_EQ]>>
  irule enc_rel_Append>>
  irule_at Any enc_rel_Append>>
  rename1 ‘cencode_reif_gen _ _ ec''’>>
  qexists ‘ec''’>>
  qexists ‘ec'’>>
  CONJ_TAC
  >-(
    qmatch_goalsub_abbrev_tac ‘MAP f _’>>
    qmatch_asmsub_abbrev_tac ‘fold_cenc cf _ _’>>
    irule enc_rel_fold_cenc>>
    qexists ‘cf’>>
    simp[Abbr ‘f’,Abbr ‘cf’]>>
    simp[enc_rel_encode_reif_gen])>>
  CONJ_TAC
  >-simp[enc_rel_encode_reif_gen]>>
  simp[cencode_and_aux_def,encode_and_aux_def,enc_rel_List_refl_mul]
QED

(* Or constraint: Y ⇒ ∃i. Xs[i] (INL Y), Y ⇔ ∃i. Xs[i] (INR Y)
  where Y and the Xs[i] are reification terms (Z,cmp,v).
  The pos row is Y ⇒ ∃i. Xs[i]; the neg row, for INR only, is the converse. *)
Definition encode_or_aux_def:
  encode_or_aux bnd Xs Yr =
  let
    Y = reif_term Yr;
    pos = ([], (-1, reif_gen Y) :: MAP (λX. (1, reif_gen X)) Xs, 0);
    neg = ([], (-&LENGTH Xs, negate (reif_gen Y)) :: MAP (λX. (1, negate (reif_gen X))) Xs, 0)
  in
    case Yr of
      INL _ => [pos]
    | INR _ => [pos; neg]
End

Definition encode_or_def:
  encode_or bnd Xs Yr =
  FLAT (MAP (λX. encode_reif_gen bnd X) Xs) ++
  encode_reif_gen bnd (reif_term Yr) ++
  encode_or_aux bnd Xs Yr
End

(* The or rows, read on the literals: Y ⇒ ∃i. Xs[i] (pos), and for INR also
  the converse (neg). *)
Theorem encode_or_aux_sem:
  EVERY (λx. iconstraint_sem x (wi,wb)) (encode_or_aux bnd Xs Yr) ⇔
  case Yr of
    INL Y => (lit wb (reif_gen Y) ⇒ EXISTS (λX. lit wb (reif_gen X)) Xs)
  | INR Y => (lit wb (reif_gen Y) ⇔ EXISTS (λX. lit wb (reif_gen X)) Xs)
Proof
  Cases_on ‘Yr’>>
  simp[encode_or_aux_def,eval_lin_term_def,MAP_MAP_o,o_DEF,lit_negate,
    pbcTheory.neg_b2i]>>
  rename1 ‘lit wb (reif_gen Y)’>>
  Cases_on ‘lit wb (reif_gen Y)’>>
  simp[neg_add_ge_0,iSUM_MAP_b2i_ge_0,EVERY_MEM,EXISTS_MEM,IMP_DISJ_THM]
QED

Theorem encode_or_sem_1:
  valid_assignment bnd wi ∧
  or_sem Xs Y wi ⇒
  EVERY (λx. iconstraint_sem x (wi,reify_avar cs wi))
    (encode_or bnd Xs Y)
Proof
  rw[encode_or_def,EVERY_FLAT,EVERY_MAP,encode_reif_gen_sem_reify_avar,
    encode_or_aux_sem]>>
  Cases_on ‘Y’>>
  gs[or_sem_def,reify_sem_def,lit_reify_avar_reif_gen_alt,EXISTS_MEM]
QED

Theorem encode_or_sem_2:
  valid_assignment bnd wi ∧
  EVERY (λx. iconstraint_sem x (wi,wb))
    (encode_or bnd Xs Y) ⇒
  or_sem Xs Y wi
Proof
  rw[encode_or_def,EVERY_FLAT,encode_or_aux_sem]>>
  ‘lit wb (reif_gen (reif_term Y)) ⇔ reify_cmp_val wi (reif_term Y)’ by
    metis_tac[encode_reif_gen_sem_lit]>>
  ‘∀X. MEM X Xs ⇒ (lit wb (reif_gen X) ⇔ reify_cmp_val wi X)’ by
    metis_tac[encode_reif_gen_sem_lit,EVERY_MEM,MEM_MAP]>>
  Cases_on ‘Y’>>
  gs[or_sem_def,reify_sem_def,EXISTS_MEM,SF CONJ_ss]
QED

Definition cencode_or_aux_def:
  cencode_or_aux bnd Xs Yr name =
  List $ mk_annotate
    [mk_name name $ «pos»; mk_name name $ «neg»]
    (encode_or_aux bnd Xs Yr)
End

Definition cencode_or_def:
  cencode_or bnd Xs Yr name ec =
  let
    (xs,ec') = fold_cenc (λX ec. cencode_reif_gen bnd X ec) Xs ec;
    (xs',ec'') = cencode_reif_gen bnd (reif_term Yr) ec'
  in
    (Append
      (Append xs xs')
      (cencode_or_aux bnd Xs Yr name),
    ec'')
End

Theorem cencode_or_sem:
  valid_assignment bnd wi ∧
  cencode_or bnd Xs Y name ec = (es, ec') ⇒
  enc_rel wi es (encode_or bnd Xs Y) ec ec'
Proof
  rw[cencode_or_def,encode_or_def]>>
  gvs[AllCaseEqs(),UNCURRY_EQ]>>
  irule enc_rel_Append>>
  irule_at Any enc_rel_Append>>
  rename1 ‘cencode_reif_gen _ _ ec''’>>
  qexists ‘ec''’>>
  qexists ‘ec'’>>
  CONJ_TAC
  >-(
    qmatch_goalsub_abbrev_tac ‘MAP f _’>>
    qmatch_asmsub_abbrev_tac ‘fold_cenc cf _ _’>>
    irule enc_rel_fold_cenc>>
    qexists ‘cf’>>
    simp[Abbr ‘f’,Abbr ‘cf’]>>
    simp[enc_rel_encode_reif_gen])>>
  CONJ_TAC
  >-simp[enc_rel_encode_reif_gen]>>
  simp[cencode_or_aux_def,encode_or_aux_def,enc_rel_List_refl_mul]
QED

(* encodes that the Boolean variables X, Z and the literal l satisfy:
   X xor l = Z
*)
Definition encode_xor_def:
  encode_xor X l Z =
  [
    ([],[(1,Pos X);(1,l);(1,Neg Z)], 1);
    ([],[(1,Neg X);(1,negate l);(1,Neg Z)], 1);
    ([],[(1,Neg X);(1,l);(1,Pos Z)], 1);
    ([],[(1,Pos X);(1,negate l);(1,Pos Z)], 1)
  ]
End

Theorem encode_xor_sem[simp]:
  EVERY (λx. iconstraint_sem x (wi,wb)) (encode_xor X l Z) ⇔
  wb Z = (wb X ≠ lit wb l)
Proof
  simp[encode_xor_def,iconstraint_sem_def,lit_negate]>>
  Cases_on‘wb X’>>
  Cases_on‘lit wb l’>>
  Cases_on‘wb Z’>>
  fs[]
QED

(* Parity constraint:
   Y ⇔ ODD number of indices i for which Xs[i] holds,
   where Y and the Xs[i] are reification terms (Z,cmp,v)
*)
(* The steps of a parity chain over Xs with accumulators acc 0, …, acc n:
   acc (i+1) ⇔ acc i XOR Xs[i] *)
Definition cencode_parity_chain_def:
  cencode_parity_chain acc pre Xs name =
  flat_app $ MAPi
    (λi X. List $
      mk_annotate
        [
          mk_name name (pre ^ toString (i+1) ^ «_0_0»);
          mk_name name (pre ^ toString (i+1) ^ «_1_1»);
          mk_name name (pre ^ toString (i+1) ^ «_1_0»);
          mk_name name (pre ^ toString (i+1) ^ «_0_1»)
        ]
        (encode_xor (acc i) (reif_gen X) (acc (i+1)))
    )
    Xs
End

Theorem cencode_parity_chain_sem:
  EVERY (λx. iconstraint_sem x (wi,wb))
    (abstr (cencode_parity_chain acc pre Xs name)) ⇔
  ∀i. i < LENGTH Xs ⇒
    (wb (acc (i+1)) ⇔ (wb (acc i) ⇎ lit wb (reif_gen (EL i Xs))))
Proof
  simp[cencode_parity_chain_def,EVERY_FLAT,MAP_MAPi,o_DEF]>>
  simp[EVERY_MEM,MEM_MAPi,PULL_EXISTS]>>
  simp[GSYM EVERY_MEM]
QED

(* The accumulators count the Xs[i] that hold, modulo 2 *)
Theorem parity_chain_acc:
  ∀wb acc Xs.
  (∀i. i < LENGTH Xs ⇒
    (wb (acc (i+1)) ⇔ (wb (acc i) ⇎ lit wb (reif_gen (EL i Xs))))) ⇒
  ∀k. k ≤ LENGTH Xs ⇒
    (wb (acc k) ⇔
      (wb (acc 0) ⇔
        EVEN (SUM (MAP (λX. if lit wb (reif_gen X) then 1n else 0n)
          (TAKE k Xs)))))
Proof
  qx_genl_tac [‘wb’,‘acc’,‘Xs’]>>
  strip_tac>>
  Induct>>
  simp[]>>
  strip_tac>>
  rename1 ‘SUC k ≤ LENGTH Xs’>>
  last_x_assum (qspec_then ‘k’ mp_tac)>>
  simp[ADD1,TAKE_EL_SNOC,MAP_SNOC,SUM_SNOC,EVEN_ADD]>>
  IF_CASES_TAC>>
  Cases_on ‘wb (acc 0)’>>
  simp[]
QED

Definition cencode_parity_aux_def:
  cencode_parity_aux bnd Y Xs name =
  Append
    (Append
      (List [(SOME $ mk_name name $ «acc»,
        [], [(-1,Pos (arri name $ LENGTH Xs))], 0)])
      (List $ mk_annotate
        [
          mk_name name («0ge»);
          mk_name name («0le»)
        ]
        (encode_bvar_lit (reif_gen Y) (arri name 0))))
    (cencode_parity_chain (arri name) «» Xs name)
End

Definition encode_parity_aux_def:
  encode_parity_aux bnd Y Xs name =
  abstr $ cencode_parity_aux bnd Y Xs name
End

Definition encode_parity_def:
  encode_parity bnd Xs Y name =
  FLAT (MAP (λX. encode_reif_gen bnd X) (Y::Xs)) ++
  encode_parity_aux bnd Y Xs name
End

Definition cencode_parity_def:
  cencode_parity bnd Xs Y name ec =
  let
    (xs,ec') = fold_cenc (λX ec. cencode_reif_gen bnd X ec) (Y::Xs) ec
  in
    (Append xs (cencode_parity_aux bnd Y Xs name),ec')
End

Theorem encode_parity_sem_1:
  valid_assignment bnd wi ∧
  ALOOKUP cs name = SOME (Logical (Parity Xs Y)) ∧
  parity_sem Xs Y wi ⇒
  EVERY (λx. iconstraint_sem x (wi,reify_avar cs wi))
    (encode_parity bnd Xs Y name)
Proof
  rw[parity_sem_def,encode_parity_def,reify_sem_def]
  >-simp[encode_reif_gen_sem_reify_avar]
  >-simp[EVERY_FLAT,EVERY_MAP,encode_reif_gen_sem_reify_avar]>>
  simp[encode_parity_aux_def,cencode_parity_aux_def,cencode_parity_chain_def,
    iconstraint_sem_def]>>
  rpt CONJ_TAC
  >~[‘EVERY _ _’]
  >-(
    simp[EVERY_FLAT,o_ABS_R]>>
    qmatch_goalsub_abbrev_tac‘EVERY P _’>>
    simp[EVERY_MEM,MEM_MAPi,SF DNF_ss]>>
    rw[Abbr‘P’]>>
    simp[lit_reify_avar_reif_gen_alt,reify_avar_def,reify_flag_def,
      TAKE_EL_SNOC,MAP_SNOC,SNOC_APPEND,SUM_APPEND]>>
    rename1‘ODD (s + (t + if b then _ else _)) ⇔ _’>>
    Cases_on‘b’>>
    simp[ODD_EVEN,EVEN_ADD]>>
    metis_tac[])>>
  simp[lit_reify_avar_reif_gen_alt,reify_avar_def,reify_flag_def]>>
  rename1‘if ODD s then _ else _’>>
  simp[ODD_EVEN,EVEN_ADD]>>
  Cases_on‘EVEN s’>>
  simp[]
QED

Theorem encode_parity_sem_2:
  valid_assignment bnd wi ∧
  EVERY (λx. iconstraint_sem x (wi,wb))
    (encode_parity bnd Xs Y name) ⇒
  parity_sem Xs Y wi
Proof
  simp[parity_sem_def,reify_sem_def,EVERY_FLAT,o_ABS_R,
    encode_parity_def,encode_parity_aux_def,cencode_parity_aux_def,
    cencode_parity_chain_def]>>
  qmatch_goalsub_abbrev_tac‘P _ ∧ EVERY P _’>>
  rw[EVERY_MEM,MEM_MAP,MEM_MAPi,SF DNF_ss,iconstraint_sem_def]>>
  gs[Abbr‘P’]>>
  ‘lit wb (reif_gen Y) ⇔ reify_cmp_val wi Y’ by
    metis_tac[encode_reif_gen_sem_lit]>>
  ‘∀X. MEM X Xs ⇒ (lit wb (reif_gen X) ⇔ reify_cmp_val wi X)’ by
    metis_tac[encode_reif_gen_sem_lit,EVERY_MEM]>>
  qmatch_asmsub_abbrev_tac‘b2i b’>>
  ‘¬b’ by (Cases_on‘b’>>fs[])>>
  unabbrev_all_tac>>
  ‘∀m. m ≤ LENGTH Xs ⇒
    wb (INR (Index name m)) =
    ODD (SUM (MAP
      (λX. if lit wb (reif_gen X) then 1 else 0)
      (TAKE (m+1) (Y::Xs))))’ by (
    Induct
    >-(simp[]>>rename1‘if b then _ else _’>>Cases_on‘b’>>fs[])>>
    simp[ADD1]>>
    strip_tac>>
    simp[TAKE_EL_SNOC,MAP_SNOC,SNOC_APPEND,SUM_APPEND,ODD_EVEN,EVEN_ADD]>>
    qmatch_goalsub_abbrev_tac‘((P ⇎ Q) ⇔ R) ⇔ _’>>
    Cases_on‘R’>>
    fs[]>>
    metis_tac[])>>
  pop_assum $ qspec_then‘LENGTH Xs’ mp_tac>>
  simp[ODD_EVEN,EVEN_ADD]>>
  qmatch_goalsub_abbrev_tac‘(P1 ⇔ Q1) ⇒ (P2 ⇔ Q2)’>>
  ‘(¬P1 ⇔ Q2) ∧ (¬P2 ⇔ Q1)’ suffices_by metis_tac[]>>
  CONJ_TAC>>
  unabbrev_all_tac
  >-(cong_tac NONE>>simp[]>>metis_tac[MEM_TAKE])
  >-(rename1‘¬b ⇔ _’>>Cases_on‘b’>>fs[])
QED

Theorem cencode_parity_sem:
  valid_assignment bnd wi ∧
  cencode_parity bnd Xs Y name ec = (es, ec') ⇒
  enc_rel wi es (encode_parity bnd Xs Y name) ec ec'
Proof
  rw[cencode_parity_def,encode_parity_def]>>
  gvs[UNCURRY_EQ]>>
  irule enc_rel_Append>>
  fs[fold_cenc_def]>>
  gvs[AllCaseEqs(),UNCURRY_EQ]>>
  irule_at Any enc_rel_Append>>
  irule_at Any enc_rel_fold_cenc>>
  pop_assum $ irule_at Any>>
  simp[enc_rel_encode_reif_gen,encode_parity_aux_def,enc_rel_abstr]
QED

(* ParitySystem: one parity chain per row r, with accumulators
   x[name][r][k]; the first is fixed to true and the last to false *)
Definition cencode_parity_system_rows_def:
  cencode_parity_system_rows Xss name =
  flat_app $ MAPi
    (λr Xs.
      let pre = «r» ^ toString r ^ «_» in
      let acc = (λk. INR (name, Indices [r;k] NONE)) in
      Append
        (Append
          (List
            [(SOME (mk_name name (pre ^ «0ge»)), [], [(-1,Pos (acc 0))], -1);
             (SOME (mk_name name (pre ^ «0le»)), [], [(1,Pos (acc 0))], 1)])
          (cencode_parity_chain acc pre Xs name))
        (List
          [(SOME (mk_name name (pre ^ «acc»)), [],
            [(-1,Pos (acc (LENGTH Xs)))], 0)]))
    Xss
End

Definition encode_parity_system_def:
  encode_parity_system bnd Xss name =
  FLAT (MAP (λX. encode_reif_gen bnd X) (FLAT Xss)) ++
  abstr (cencode_parity_system_rows Xss name)
End

Definition cencode_parity_system_def:
  cencode_parity_system bnd Xss name ec =
  let
    (xs,ec') = fold_cenc (λX ec. cencode_reif_gen bnd X ec) (FLAT Xss) ec
  in
    (Append xs (cencode_parity_system_rows Xss name),ec')
End

Theorem encode_parity_system_sem_1:
  valid_assignment bnd wi ∧
  ALOOKUP cs name = SOME (Logical (ParitySystem Xss)) ∧
  parity_system_sem Xss wi ⇒
  EVERY (λx. iconstraint_sem x (wi,reify_avar cs wi))
    (encode_parity_system bnd Xss name)
Proof
  strip_tac>>
  simp[encode_parity_system_def]>>
  conj_tac
  >- simp[EVERY_FLAT,EVERY_MAP,encode_reif_gen_sem_reify_avar,EVERY_MEM]>>
  fs[parity_system_sem_def]>>
  simp[cencode_parity_system_rows_def,EVERY_FLAT,MAP_MAPi,o_DEF]>>
  simp[EVERY_MEM,MEM_MAPi,PULL_EXISTS]>>
  rw[]
  >~[‘MEM _ (abstr (cencode_parity_chain _ _ _ _))’]
  >- (
    qmatch_asmsub_rename_tac ‘MEM row (abstr _)’>>
    pop_assum mp_tac>>
    qid_spec_tac ‘row’>>
    simp[GSYM EVERY_MEM,cencode_parity_chain_sem]>>
    rw[lit_reify_avar_reif_gen_alt,reify_avar_def,reify_flag_def,
      TAKE_EL_SNOC,MAP_SNOC,SUM_SNOC,EVEN_ADD])
  >~[‘Indices [_; LENGTH _] NONE’]
  >- (
    fs[EVERY_EL]>>
    first_x_assum drule>>
    simp[iconstraint_sem_def,reify_avar_def,reify_flag_def,ODD_EVEN])>>
  simp[iconstraint_sem_def,reify_avar_def,reify_flag_def]
QED

Theorem encode_parity_system_sem_2:
  valid_assignment bnd wi ∧
  EVERY (λx. iconstraint_sem x (wi,wb))
    (encode_parity_system bnd Xss name) ⇒
  parity_system_sem Xss wi
Proof
  simp[encode_parity_system_def,parity_system_sem_def]>>
  strip_tac>>
  simp[EVERY_EL]>>
  rpt strip_tac>>
  rename1 ‘r < LENGTH Xss’>>
  qpat_x_assum ‘EVERY _ (abstr _)’ mp_tac>>
  simp[cencode_parity_system_rows_def,EVERY_FLAT,MAP_MAPi,o_DEF]>>
  simp[Once EVERY_MEM,MEM_MAPi,PULL_EXISTS]>>
  disch_then drule>>
  simp[iconstraint_sem_def,cencode_parity_chain_sem]>>
  strip_tac>>
  qspecl_then [‘wb’,‘λk. INR (name,Indices [r;k] NONE)’,‘EL r Xss’]
    mp_tac parity_chain_acc>>
  simp[]>>
  disch_then (qspec_then ‘LENGTH (EL r Xss)’ mp_tac)>>
  ‘wb (INR (name,Indices [r; 0] NONE)) ∧
   ¬wb (INR (name,Indices [r; LENGTH (EL r Xss)] NONE))’ by (
    Cases_on ‘wb (INR (name,Indices [r; 0] NONE))’>>
    Cases_on ‘wb (INR (name,Indices [r; LENGTH (EL r Xss)] NONE))’>>
    gs[])>>
  ‘∀X. MEM X (EL r Xss) ⇒ (lit wb (reif_gen X) ⇔ reify_cmp_val wi X)’ by (
    rw[]>>
    irule encode_reif_gen_sem_lit>>
    first_assum (irule_at Any)>>
    fs[EVERY_FLAT,EVERY_MAP,EVERY_MEM,MEM_FLAT,PULL_EXISTS]>>
    metis_tac[EL_MEM])>>
  ‘MAP (λX. if lit wb (reif_gen X) then 1n else 0n) (EL r Xss) =
   MAP (λX. if reify_cmp_val wi X then 1 else 0) (EL r Xss)’ by (
    irule MAP_CONG>>
    simp[])>>
  simp[ODD_EVEN]
QED

Theorem cencode_parity_system_sem:
  valid_assignment bnd wi ∧
  cencode_parity_system bnd Xss name ec = (es, ec') ⇒
  enc_rel wi es (encode_parity_system bnd Xss name) ec ec'
Proof
  rw[cencode_parity_system_def,encode_parity_system_def]>>
  gvs[UNCURRY_EQ]>>
  irule enc_rel_Append>>
  irule_at Any enc_rel_abstr>>
  irule enc_rel_fold_cenc>>
  first_assum (irule_at Any)>>
  simp[enc_rel_encode_reif_gen]
QED

Definition encode_logical_constr_def:
  encode_logical_constr bnd c name =
  case c of
    And Xs Y => encode_and bnd Xs Y
  | Or Xs Y => encode_or bnd Xs Y
  | Parity Xs Y => encode_parity bnd Xs Y name
  | ParitySystem Xss => encode_parity_system bnd Xss name
End

Theorem encode_logical_constr_sem_1:
  valid_assignment bnd wi ∧
  ALOOKUP cs name = SOME (Logical c) ∧
  logical_constr_sem c wi ⇒
  EVERY (λx. iconstraint_sem x (wi,reify_avar cs wi))
    (encode_logical_constr bnd c name)
Proof
  Cases_on`c`>>
  rw[encode_logical_constr_def,logical_constr_sem_def]
  >- metis_tac[encode_and_sem_1]
  >- metis_tac[encode_or_sem_1]
  >- metis_tac[encode_parity_sem_1]
  >- metis_tac[encode_parity_system_sem_1]
QED

Theorem encode_logical_constr_sem_2:
  valid_assignment bnd wi ∧
  EVERY (λx. iconstraint_sem x (wi,wb))
    (encode_logical_constr bnd c name) ⇒
  logical_constr_sem c wi
Proof
  Cases_on`c`>>
  rw[encode_logical_constr_def,logical_constr_sem_def]
  >- metis_tac[encode_and_sem_2]
  >- metis_tac[encode_or_sem_2]
  >- metis_tac[encode_parity_sem_2]
  >- metis_tac[encode_parity_system_sem_2]
QED

(* Concrete encodings *)
Definition cencode_logical_constr_def:
  cencode_logical_constr bnd c name ec =
  case c of
  | And Xs Y => cencode_and bnd Xs Y name ec
  | Or Xs Y => cencode_or bnd Xs Y name ec
  | Parity Xs Y => cencode_parity bnd Xs Y name ec
  | ParitySystem Xss => cencode_parity_system bnd Xss name ec
End

Theorem cencode_logical_constr_sem:
  valid_assignment bnd wi ∧
  cencode_logical_constr bnd c name ec = (es, ec') ⇒
  enc_rel wi es (encode_logical_constr bnd c name) ec ec'
Proof
  Cases_on‘c’>>
  rw[cencode_logical_constr_def,encode_logical_constr_def]
  >- metis_tac[cencode_and_sem]
  >- metis_tac[cencode_or_sem]
  >- metis_tac[cencode_parity_sem]
  >- metis_tac[cencode_parity_system_sem]
QED
