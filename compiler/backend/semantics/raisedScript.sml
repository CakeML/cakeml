(*
  Payloads for Rraise in the semantics of languages with join points.

  Join xs rhs body evaluates body, in which an Exit n args jumps to the n:th
  enclosing Join and evaluates its rhs with xs bound to the values of args.
  In the semantics, an Exit propagates the same way as an exception.
*)
Theory raised
Ancestors
  semanticPrimitives semanticPrimitivesProps
Libs
  preamble

Datatype:
  raised = Exn 'a               (* an exception raised by the program *)
         | ExitTo num ('a list) (* a jump to an enclosing join point *)
End

(* the result of a primitive operation, which never is an exit *)
Definition exn_result_def[simp]:
  exn_result (Rval x) = Rval x ∧
  exn_result (Rerr (Rraise v)) = Rerr (Rraise (Exn v)) ∧
  exn_result (Rerr (Rabort a)) = Rerr (Rabort a)
End

(* Exits must not escape function bodies, handlers or declarations. *)
Definition stop_exits_def[simp]:
  stop_exits (s,Rval x) = (s,Rval x) ∧
  stop_exits (s,Rerr (Rabort a)) = (s,Rerr (Rabort a)) ∧
  stop_exits (s,Rerr (Rraise (Exn v))) = (s,Rerr (Rraise (Exn v))) ∧
  stop_exits (s,Rerr (Rraise (ExitTo n vs))) = (s,Rerr (Rabort Rtype_error))
End

Definition raised_rel_def[simp]:
  raised_rel R (Exn v) (Exn w) = R v w ∧
  raised_rel R (ExitTo m vs) (ExitTo n ws) = (m = n ∧ LIST_REL R vs ws) ∧
  raised_rel R _ _ = F
End

Theorem exn_result_eq[simp]:
  (exn_result r = Rval x ⇔ r = Rval x) ∧
  (exn_result r = Rerr (Rabort a) ⇔ r = Rerr (Rabort a)) ∧
  (exn_result r = Rerr (Rraise (Exn v)) ⇔ r = Rerr (Rraise v)) ∧
  exn_result r ≠ Rerr (Rraise (ExitTo n vs))
Proof
  Cases_on ‘r’ \\ simp [] \\ Cases_on ‘e’ \\ simp []
QED

Theorem FST_stop_exits[simp]:
  FST (stop_exits x) = FST x
Proof
  PairCases_on ‘x’ \\ Cases_on ‘x1’ \\ simp []
  \\ Cases_on ‘e’ \\ simp [] \\ Cases_on ‘a’ \\ simp []
QED

Theorem stop_exits_eq[simp]:
  (stop_exits x = (s,Rval y) ⇔ x = (s,Rval y)) ∧
  (stop_exits x = (s,Rerr (Rraise (Exn v))) ⇔ x = (s,Rerr (Rraise (Exn v)))) ∧
  (stop_exits x = (s,Rerr (Rabort Rtimeout_error)) ⇔
   x = (s,Rerr (Rabort Rtimeout_error))) ∧
  (stop_exits x = (s,Rerr (Rabort (Rffi_error f))) ⇔
   x = (s,Rerr (Rabort (Rffi_error f)))) ∧
  stop_exits x ≠ (s,Rerr (Rraise (ExitTo n vs)))
Proof
  PairCases_on ‘x’ \\ Cases_on ‘x1’ \\ simp []
  \\ Cases_on ‘e’ \\ simp [] \\ Cases_on ‘a’ \\ simp []
QED

Theorem stop_exits_cases:
  stop_exits x = (s,r) ⇔
    x = (s,r) ∧ (∀n vs. r ≠ Rerr (Rraise (ExitTo n vs))) ∨
    ∃n vs. x = (s,Rerr (Rraise (ExitTo n vs))) ∧ r = Rerr (Rabort Rtype_error)
Proof
  PairCases_on ‘x’ \\ Cases_on ‘∃n vs. x1 = Rerr (Rraise (ExitTo n vs))’
  >- (gvs [] \\ eq_tac \\ rw [] \\ simp [])
  \\ ‘stop_exits (x0,x1) = (x0,x1)’ by
    (Cases_on ‘x1’ \\ gvs [] \\ rename1 ‘Rerr e’
     \\ Cases_on ‘e’ \\ gvs [] \\ rename1 ‘Rraise v’ \\ Cases_on ‘v’ \\ gvs [])
  \\ simp [] \\ eq_tac \\ rw [] \\ gvs []
QED

(* when the source does not end in a type error, no exit was stopped *)
Theorem stop_exits_no_type_error:
  stop_exits x = (s,r) ∧ r ≠ Rerr (Rabort Rtype_error) ⇔
  x = (s,r) ∧ r ≠ Rerr (Rabort Rtype_error) ∧
  ∀n vs. r ≠ Rerr (Rraise (ExitTo n vs))
Proof
  rw [stop_exits_cases] \\ metis_tac []
QED
