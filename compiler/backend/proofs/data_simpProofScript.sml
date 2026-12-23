(*
  Correctness proof for data_simp
*)
Theory data_simpProof
Ancestors
  data_simp dataSem dataProps
Libs
  preamble

Theorem evaluate_Seq_Skip[local]:
  !c s. evaluate (Seq c Skip,s) = evaluate (c,s)
Proof
  fs [evaluate_def,LET_DEF] \\ REPEAT STRIP_TAC
  \\ Cases_on `evaluate (c,s)` \\ fs [] \\ SRW_TAC [] []
QED

Theorem evaluate_pSeq[local]:
  evaluate (pSeq c1 c2, s) = evaluate (Seq c1 c2, s)
Proof
  SRW_TAC [] [pSeq_def] \\ fs [evaluate_Seq_Skip]
QED

Theorem evaluate_Seq_cong[local]:
  evaluate (c1,s) = evaluate (c2,s) ==>
  evaluate (Seq c1 c,s) = evaluate (Seq c2 c,s)
Proof
  rw [evaluate_def]
QED

(* The Seq-with-Skip continuation is the identity on a result pair: the
   inner lambda from unfolding `evaluate (Seq _ Skip)` collapses. *)
Theorem lam_skip_id[local]:
  (λ(res,s1). if res = NONE then evaluate (Skip,s1) else (res,s1)) x = x
Proof
  Cases_on `x` \\ Cases_on `q` \\ rw[evaluate_def]
QED

Theorem evaluate_simp[local]:
  !c1 s c2. evaluate (simp c1 c2,s) = evaluate (Seq c1 c2,s)
Proof
  recInduct evaluate_ind \\ reverse (REPEAT STRIP_TAC)
  >~ [`Join`]
  >- (
    fs [simp_def,evaluate_pSeq]
    \\ irule evaluate_Seq_cong
    \\ simp [Once evaluate_def] \\ simp [Once evaluate_def,SimpRHS]
    \\ rpt (CASE_TAC \\ gvs [evaluate_Seq_Skip]))
  >~ [`Exit`]
  >- fs [simp_def,evaluate_def]
  THEN1
   (Cases_on `handler` \\ fs [simp_def,evaluate_pSeq]
    \\ Cases_on `x` \\ fs [simp_def,evaluate_pSeq]
    \\ fs [evaluate_def]
    \\ every_case_tac >> fs[evaluate_def,LET_THM]
    \\ rpt (pairarg_tac \\ fs []) \\ rveq
    \\ rename1 `evaluate (r,set_var q a r'') = (hres,hst)`
    \\ Cases_on `hres` \\ gvs [])
  \\ fs [simp_def,evaluate_def,LET_DEF,evaluate_pSeq,evaluate_pSeq]
  \\ Cases_on `evaluate (c1,s)` \\ fs [lam_skip_id]
  \\ Cases_on `evaluate (c2,r)` \\ fs [lam_skip_id]
  \\ Cases_on `evaluate (c2,set_var n a r)` \\ fs [lam_skip_id]
  \\ rw[] >> every_case_tac \\ fs [evaluate_def,lam_skip_id] \\ fs []
  \\ CONV_TAC (DEPTH_CONV (PairRules.PBETA_CONV))
  \\ every_case_tac >> fs[evaluate_def,lam_skip_id]
QED

Theorem simp_correct:
   !c s. evaluate (simp c Skip,s) = evaluate (c,s)
Proof
  SIMP_TAC std_ss [evaluate_simp,evaluate_Seq_Skip]
QED

Theorem get_code_labels_simp:
   ∀x y. get_code_labels (simp x y) ⊆ get_code_labels x ∪ get_code_labels y
Proof
  recInduct data_simpTheory.simp_ind
  \\ rw[data_simpTheory.simp_def]
  \\ fs[SUBSET_DEF, data_simpTheory.pSeq_def] \\ rw[]
  \\ metis_tac[]
QED

