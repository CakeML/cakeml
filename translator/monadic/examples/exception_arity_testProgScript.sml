(*
  A test file for the support of exceptions
*)
Theory exception_arity_testProg
Libs
  preamble ml_monad_translator_interfaceLib
Ancestors
  ml_monad_translator

val _ = set_up_monadic_translator ();


(* Data type for the exceptions *)
Datatype:
  state_exn = Fail1
            | Fail2 int
            | Fail3 string bool
            | Fail4 int num string
End

(* Translator configuration *)
val config = global_state_config |>
             with_exception ``:state_exn``;

(* Parser overloadings for exceptions *)
Overload failwith = ``raise_Fail1``
Overload handle_fail = ``handle_Fail1``

(* TRANSLATION: initialisation *)
val _ = start_translation config;

(* Translate *)
Definition raise1_def:
  raise1 x = if x then return 1n else raise_Fail1
End
val r1 = cml_m_trans raise1_def

Definition raise2_def:
  raise2 x = raise_Fail2 x
End
val r2 = cml_m_trans raise2_def

Definition raise3_def:
  raise3 x y = raise_Fail3 x y
End
val r3 = cml_m_trans raise3_def

Definition raise4_def:
  raise4 x y z = raise_Fail4 x y z
End
val r4 = cml_m_trans raise4_def

Definition handle1_def:
  handle1 n = handle_Fail1 (return n) (return n)
End
val rh1 = cml_m_trans handle1_def

Definition handle2_def:
  handle2 n = handle_Fail2 (return n) (\x. return n)
End
val rh2 = cml_m_trans handle2_def

Definition handle3_def:
  handle3 n = handle_Fail3 (return n) (\x y. return n)
End
val rh3 = cml_m_trans handle3_def

Definition handle4_def:
  handle4 n = handle_Fail4 (return n) (\x y z. return n)
End
val rh4 = cml_m_trans handle4_def

(* ... *)
