(*
  The context printed with a kernel theorem: the pruned context if the
  guard accepts it, otherwise the full context. The printed context
  proves the theorem.
*)
Theory holPruneContext
Ancestors
  holKernel holPrune holPruneSimple holPruneSound
Libs
  preamble

(* The pruned context, if removing the other updates is known to be safe. *)
Definition shrink_context_def:
  shrink_context ctxt (Sequent h c) =
    let small = prune (sequent_deps h c) ctxt in
      if protected_count simple_drop small = protected_count simple_drop ctxt ∨
         (good_axioms ctxt ∧ protected_count may_drop small = protected_count may_drop ctxt)
      then SOME small else NONE
End

Definition prune_context_def:
  prune_context ctxt th =
    case shrink_context ctxt th of
    | NONE => ctxt
    | SOME small_ctxt => small_ctxt
End

Theorem prune_context_example[local]:
  let a = Var «a» (Tyapp «unit» []) ;
      d = TypeDefn «unit» (Comb (Equal Bool) True) «abs» «rep» ;
      base = REVERSE choice_basis ++ init_ctxt ;
      ctxt = d::base ;
      bad = NewAxiom (Var «x» (Tyvar «A») === Var «x» (Tyvar «A»)) :: ctxt
  in prune_context ctxt (Sequent [] True) = base ∧
     prune_context ctxt (Sequent [] (a === a)) = ctxt ∧
     prune_context bad (Sequent [] True) = bad
Proof
  EVAL_TAC
QED

Theorem prune_context_sound:
  ctxt extends init_ctxt ∧ (thyof ctxt,h) |- c ⇒
  prune_context ctxt (Sequent h c) extends init_ctxt ∧
  (thyof (prune_context ctxt (Sequent h c)),h) |- c
Proof
  strip_tac >> simp[prune_context_def, shrink_context_def, LET_THM]
  >> IF_CASES_TAC >> simp[]
  >> pop_assum strip_assume_tac
  >- (
    `safe_drops simple_drop ctxt` by metis_tac[safe_drops_def, simple_conservative]
    >> mp_tac (Q.INST [`allow` |-> `simple_drop`] prune_when_safe) >> simp[])
  >> mp_tac (Q.INST [`allow` |-> `may_drop`] prune_when_safe)
  >> simp[good_axioms_safe]
QED
