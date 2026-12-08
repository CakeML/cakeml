(*
  Generic helpers, independent of pseudo-Boolean constraints
*)
Theory pb_misc
Ancestors
  misc
Libs
  preamble

(* Balanced combination of a list:
  rounds that combine neighbouring pairs *)
Definition bal_round_def:
  (bal_round f (x::y::xs) = f x y :: bal_round f xs) ∧
  (bal_round f xs = xs)
End

Theorem LENGTH_bal_round:
  ∀f xs. LENGTH (bal_round f xs) ≤ LENGTH xs ∧
    (2 ≤ LENGTH xs ⇒ LENGTH (bal_round f xs) < LENGTH xs)
Proof
  ho_match_mp_tac bal_round_ind>>
  rw[bal_round_def]
QED

Definition bal_def:
  bal f e xs =
  case xs of
    [] => e
  | [x] => x
  | _ => bal f e (bal_round f xs)
Termination
  WF_REL_TAC ‘measure (LENGTH o SND o SND)’>>
  simp[bal_round_def,GSYM LESS_EQ_IFF_LESS_SUC,LENGTH_bal_round]
End

Theorem EVERY_bal_round:
  ∀f xs.
  (∀x y. P x ∧ P y ⇒ P (f x y)) ∧ EVERY P xs ⇒
  EVERY P (bal_round f xs)
Proof
  ho_match_mp_tac bal_round_ind>>
  rw[bal_round_def]
QED

Theorem bal_pres:
  ∀f e xs.
  P e ∧ (∀x y. P x ∧ P y ⇒ P (f x y)) ∧ EVERY P xs ⇒
  P (bal f e xs)
Proof
  ho_match_mp_tac bal_ind>>
  rpt strip_tac>>
  ONCE_REWRITE_TAC[bal_def]>>
  Cases_on`xs`>>gvs[]>>
  rename1`_::rest`>>
  Cases_on`rest`>>gvs[]>>
  first_x_assum irule>>
  irule EVERY_bal_round>>
  simp[]
QED

Theorem bal_bal_round:
  bal f e (bal_round f xs) = bal f e xs
Proof
  Cases_on`xs`>>simp[bal_round_def]>>
  rename1`_::rest`>>
  Cases_on`rest`>>simp[bal_round_def]>>
  simp[SimpRHS,Once bal_def,bal_round_def]
QED

Theorem MAP_bal_round:
  ∀f xs.
  (∀x y. h (f x y) = g (h x) (h y)) ⇒
  MAP h (bal_round f xs) = bal_round g (MAP h xs)
Proof
  ho_match_mp_tac bal_round_ind>>
  rw[bal_round_def]
QED

Theorem FOLDR_bal_round:
  ∀f xs.
  (∀x y z. f x (f y z) = f (f x y) z) ⇒
  FOLDR f e (bal_round f xs) = FOLDR f e xs
Proof
  ho_match_mp_tac bal_round_ind>>
  rw[bal_round_def]
QED

(* A map that turns f into g commutes with the balanced combination *)
Theorem bal_hom:
  (∀x y. h (f x y) = g (h x) (h y)) ⇒
  ∀e xs. h (bal f e xs) = bal g (h e) (MAP h xs)
Proof
  strip_tac>>
  gen_tac>>
  completeInduct_on`LENGTH xs`>>
  rw[]>>
  ONCE_REWRITE_TAC[bal_def]>>
  Cases_on`xs`>>simp[]>>
  rename1`x::rest`>>
  Cases_on`rest`>>simp[]>>
  rename1`x::y::t`>>
  first_x_assum (qspec_then`LENGTH (bal_round f (x::y::t))` mp_tac)>>
  impl_tac >- (irule (CONJUNCT2 (SPEC_ALL LENGTH_bal_round))>>simp[])>>
  disch_then (qspec_then`bal_round f (x::y::t)` mp_tac)>>
  drule MAP_bal_round>>
  simp[]
QED

(* For an associative f with right unit e, the balanced combination is
  the fold *)
Theorem bal_FOLDR:
  (∀x y z. f x (f y z) = f (f x y) z) ∧ (∀x. f x e = x) ⇒
  ∀xs. bal f e xs = FOLDR f e xs
Proof
  strip_tac>>
  completeInduct_on`LENGTH xs`>>
  rw[]>>
  ONCE_REWRITE_TAC[bal_def]>>
  Cases_on`xs`>>simp[]>>
  rename1`x::rest`>>
  Cases_on`rest`>>simp[]>>
  rename1`x::y::t`>>
  first_x_assum (qspec_then`LENGTH (bal_round f (x::y::t))` mp_tac)>>
  impl_tac >- (irule (CONJUNCT2 (SPEC_ALL LENGTH_bal_round))>>simp[])>>
  disch_then (qspec_then`bal_round f (x::y::t)` mp_tac)>>
  drule FOLDR_bal_round>>
  simp[]
QED

(* TODO: populate with generic material that can be shared beyond pseudo_bool *)
