(*
  Loads the theories and libraries from outside this directory that the
  translations in this directory use. The HOL heap of this directory,
  bootstrap-heap, is built from it, so that the theories here do not each
  have to load these when they start.
*)
structure bootstrap_heap = struct
local open
  reg_allocProofTheory backend_asmTheory errorLogMonadTheory
  repl_init_envProgTheory ml_sptreeTheory monadic_enc64Theory
  repl_check_and_tweakTheory repl_init_typesTheory
  ml_monad_translatorLib blastLib basisFunctionsLib MapProgLib ml_sptreeLib
in end
end
