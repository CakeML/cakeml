(*
  Translation of the to_data compiler function. The passes it consists of are
  translated in to_flat_cv, flat_to_bvl_cv and bvl_to_data_cv.
*)
Theory to_data_cv[no_sig_docs]
Ancestors
  cv_std basis_cv source_cv backend backend_asm namespace_cv
  backend_types_cv to_flat_cv flat_to_bvl_cv bvl_to_data_cv
Libs
  preamble cv_transLib

val _ = cv_memLib.use_long_names := true;

Theorem list_mem[local,cv_inline] = listTheory.MEM;

(* to_clos *)

val _ = cv_trans backendTheory.to_clos_def

(* to_bvl *)

val _ = cv_auto_trans backendTheory.to_bvl_def;

(* to_bvi *)

val _ = cv_auto_trans backendTheory.to_bvi_def;

(* to_data *)

val _ = cv_trans backendTheory.to_data_def;

(* versions that record the intermediate programs *)

val _ = cv_trans backend_passesTheory.to_flat_all_def;
val _ = cv_trans backend_passesTheory.to_clos_all_def;
val _ = cv_trans backend_passesTheory.to_bvl_all_def;
val _ = cv_auto_trans (backend_passesTheory.to_bvi_all_def
                         |> REWRITE_RULE [bvl_inlineTheory.remove_ticks_sing,HD]);

Theorem bvi_to_data_compile_sing[local]:
  FST (bvi_to_data$compile n env t l js [x]) = FST (compile_sing n env t l js x)
Proof
  ‘∃y. compile_sing n env t l js x = y’ by gvs []
  \\ PairCases_on ‘y’ \\ gvs []
  \\ imp_res_tac bvi_to_dataTheory.compile_sing_eq \\ gvs []
QED

val _ = cv_auto_trans (backend_passesTheory.to_data_all_def |> REWRITE_RULE [bvi_to_data_compile_sing]);
