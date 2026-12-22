(*
  Close the kernel module from ml_hol_kernel_funsProg
*)
Theory ml_hol_kernelProg
Ancestors
  ml_hol_kernel_funsProg ml_pmatch holKernel
  holKernelPmatch[qualified]
Libs
  preamble ml_translatorLib ml_monad_translatorLib ml_progLib

val _ = m_translation_extends "ml_hol_kernel_funsProg"

(* Translation of functions used by e.g. the OpenTheory checker. *)

val def = cml_m_trans mk_eq_def;

(* TODO Maybe it would be more elegant to export it from the Kernel? *)
val res = cml_trans_pre "aconv_pre" aconv_def;

Theorem aconv_pre:
  welltyped t1 ∨ welltyped t2 ⇒ aconv_pre t1 t2
Proof
  rw [definition "aconv_pre_def"]
  >> irule raconv_pre >> simp []
QED
val _ = aconv_pre |> update_precondition;
val res = cml_trans holKernelPmatchTheory.is_eq_def;
val def = cml_trans mk_fun_ty_def;

val _ = next_ml_names := ["SYM"];
val def = cml_m_trans holKernelPmatchTheory.SYM_def;

val _ = next_ml_names := ["PROVE_HYP"];
val def = cml_m_trans PROVE_HYP_def;

val _ = next_ml_names := ["ALPHA_THM"];
val def = cml_m_trans_pre "alpha_thm_pre" ALPHA_THM_def;

Theorem alpha_thm_pre:
  sequent_ok_syn th ⇒ alpha_thm_pre st th x
Proof
  Cases_on ‘th’ \\ Cases_on ‘x’
  \\ rw [definition "alpha_thm_pre_def",
         holKernelProofTheory.sequent_ok_syn_def]
  \\ irule aconv_pre \\ gvs [EVERY_MEM]
QED
val _ = alpha_thm_pre |> update_precondition;

val def = cml_m_trans context_def;

val _ = ml_prog_update close_local_blocks;
val _ = ml_prog_update (close_module NONE);

(* extract the interesting theorem *)

val _ = Globals.max_print_depth := 10;

fun define_abbrev_conv name tm = let
  val def = define_abbrev true name tm
  in GSYM def |> SPEC_ALL end

Theorem candle_prog_thm =
  get_Decls_thm (get_ml_prog_state())
  |> CONV_RULE ((RATOR_CONV o RATOR_CONV o RAND_CONV)
                (EVAL THENC define_abbrev_conv "candle_code"))
  |> CONV_RULE ((RATOR_CONV o RAND_CONV)
                (EVAL THENC define_abbrev_conv "candle_init_env"))
  |> CONV_RULE ((RAND_CONV)
                (EVAL THENC define_abbrev_conv "candle_init_state"));

(* extract some other other theorems *)

Theorem EqualityType_TYPE_TYPE = EqualityType_rule [] “:type”;

Theorem EqualityType_TERM_TYPE = EqualityType_rule [] “:term”;

Theorem EqualityType_THM_TYPE = EqualityType_rule [] “:thm”;

Theorem EqualityType_UPDATE_TYPE = EqualityType_rule [] “:update”;

val _ = (print_asts := true);
