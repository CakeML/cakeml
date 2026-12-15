(*
  Regression tests on the recorded HOL Light session. The three
  sequents require neither subtype, the singleton type, and the
  product type, respectively.
*)
Theory holLightPrune
Ancestors
  holSyntax holSyntaxExtra holBoolSyntax holLightConsistency
  holPrune
Libs
  preamble


Theorem measured_pruning:
  good_axioms measured_prefix ∧
  LENGTH (print_context measured_prefix [] True) = 17
Proof
  EVAL_TAC
QED

Theorem measured_subtypes:
  let one = Const «one» (Tyapp «1» []) ;
      pair = Const «,» (Fun Bool (Fun Bool (Tyapp «prod» [Bool;Bool]))) ;
      base = print_context measured_prefix [] True ;
      with_one = print_context measured_prefix [one === one] True ;
      with_pair = print_context measured_prefix [] (pair === pair)
  in axexts base = axexts measured_prefix ∧
     with_one = TAKE 4 base ++ TAKE 2 (DROP 21 measured_prefix) ++ DROP 4 base ∧
     with_pair = TAKE 4 base ++ TAKE 3 (DROP 9 measured_prefix) ++ DROP 4 base
Proof
  EVAL_TAC
QED
