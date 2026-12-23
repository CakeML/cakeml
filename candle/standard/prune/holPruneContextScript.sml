(*
  The context printed with a kernel theorem: the pruned context if the
  guard accepts it, otherwise the full context.
*)
Theory holPruneContext
Ancestors
  holKernel holPrune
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
