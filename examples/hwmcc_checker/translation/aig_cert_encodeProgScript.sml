(*
  Translates xaig_cert_encode.
*)
Theory aig_cert_encodeProg
Ancestors
  ml_translator (* for MEMBER_INTRO *)
  xaig_cert xaig_cert_encode aig_parseProg
Libs
  preamble ml_translatorLib ml_sptreeLib

val _ = translation_extends "aig_parseProg";

val r = cml_trans xaig_certTheory.bvar_latches_def;
val r = cml_trans xaig_certTheory.var_latches_def;
val r = cml_trans xaig_certTheory.lit_latches_def;
val r = cml_trans xaig_certTheory.gty_latches_def;
val r = cml_trans xaig_certTheory.gate_latches_def;
val r = cml_trans xaig_certTheory.xaig_latches_def;

val r = cml_trans xaig_cert_encodeTheory.qinterv_lit_def;
val r = cml_trans xaig_cert_encodeTheory.qinterv_gty_def;
val r = cml_trans xaig_cert_encodeTheory.qinterv_gate_def;

val r = cml_trans xaig_cert_encodeTheory.mapi_xori_num_aux_def;
val r = cml_trans xaig_cert_encodeTheory.mapi_xori_num_def;
val r = cml_trans xaig_cert_encodeTheory.and_genlist_num_aux_def;
val r = cml_trans xaig_cert_encodeTheory.and_genlist_num_def;
val r = cml_trans xaig_cert_encodeTheory.encode_xis_next_num_def;

val r = cml_trans xaig_cert_encodeTheory.latch_reset_pairs_gen_def;

(* instantiate to avoid weird translation error *)
val r = cml_trans
          (xaig_cert_encodeTheory.encode_xis_reset_gen_num_def
           |> INST_TYPE [alpha |-> “:num”, beta |-> “:num”]);

val r = cml_trans xaig_cert_encodeTheory.mapi_impi_num_aux_def;
val r = cml_trans xaig_cert_encodeTheory.mapi_impi_num_def;
val r = cml_trans
          (xaig_cert_encodeTheory.encode_signal_imply_num_def
           |> INST_TYPE [alpha |-> “:num”, beta |-> “:num”]);

val r = cml_trans xaig_cert_encodeTheory.mapi_ori_num_aux_def;
val r = cml_trans xaig_cert_encodeTheory.mapi_ori_num_def;
val r = cml_trans
          (xaig_cert_encodeTheory.encode_lives_hold_num_def
           |> INST_TYPE [alpha |-> “:num”, beta |-> “:num”]);

val r = cml_trans xaig_cert_encodeTheory.encode_reset_cond_num_fused;
val r = cml_trans xaig_cert_encodeTheory.encode_transition_cond_num_fused;
val r = cml_trans xaig_cert_encodeTheory.encode_safety_cond_num_fused;
val r = cml_trans xaig_cert_encodeTheory.encode_base_cond_num_fused;
val r = cml_trans xaig_cert_encodeTheory.encode_induction_cond_num_fused;

val r = cml_trans xaig_cert_encodeTheory.encode_liveness_cond_num_fused;
val r = cml_trans xaig_cert_encodeTheory.encode_decrease_cond_num_fused;
val r = cml_trans xaig_cert_encodeTheory.encode_closure_cond_num_fused;
val r = cml_trans xaig_cert_encodeTheory.encode_stable_cond_num_fused;

val r = cml_trans xaig_cert_encodeTheory.xaig_lookup_def;
val r = cml_trans xaig_cert_encodeTheory.latch_deps_def;
val r = cml_trans xaig_cert_encodeTheory.reset_edges_def;
val r = cml_trans xaig_cert_encodeTheory.reset_graph_def;

val _ = ml_sptreeLib.translate_sptree_funs
  ["inter","union","map","spt_fold","spt_left","spt_center","spt_right",
   "subspt"];

val r = cml_trans spt_closureTheory.closure_spt_def;

val r = cml_trans topological_sortTheory.trans_clos_def;
val r = cml_trans topological_sortTheory.needs_def;
val r = cml_trans topological_sortTheory.partition_def;
val r = cml_trans topological_sortTheory.top_sort_aux_def;
val r = cml_trans topological_sortTheory.top_sort_def;

val r = cml_trans topological_sortTheory.to_nums_def;
val r = cml_trans_pre "top_sort_any_pre" topological_sortTheory.top_sort_any_def;

Theorem top_sort_any_pre[local]:
  ∀x. top_sort_any_pre x ⇔ T
Proof
  rw [definition "top_sort_any_pre_def", NULL_EQ_NIL]
QED
val _ = top_sort_any_pre |> update_precondition;

val r = cml_trans
          (topological_sortTheory.has_cycle_def |> REWRITE_RULE [MEMBER_INTRO]);

val r = cml_trans xaig_cert_encodeTheory.stratified_cond_def;
