(*
  Translate ag32-specialised functions to cv equations.
*)
Theory backend_ag32_cv[no_sig_docs]
Ancestors
  cv_std backend_cv word_to_word_cv backend_word_cv backend_ag32 ag32
  ag32_target to_data_cv presLang_cv export_ag32 ag32_config
Libs
  preamble cv_transLib

(*---------------------------------------------------------------------------*
  Translation of instruction encoder
 *---------------------------------------------------------------------------*)

Theorem IN_INSERT[cv_inline,local] = IN_INSERT;
Theorem NOT_IN_EMPTY[cv_inline,local] = NOT_IN_EMPTY;

val _ = cv_trans ag32Theory.funcT2num_thm;
val _ = cv_trans ag32Theory.shiftT2num_thm;
val _ = cv_trans ag32Theory.ri2bits_def;
val _ = cv_trans ag32Theory.enc_def;
val _ = cv_trans ag32Theory.encShift_def;
val _ = cv_trans ag32Theory.Encode_def;
val _ = cv_trans ag32_targetTheory.ag32_encode1_def;
val _ = cv_trans ag32_targetTheory.ag32_constant_def;
val _ = cv_trans ag32_targetTheory.ag32_jump_constant_def;
val _ = cv_trans ag32_targetTheory.ag32_cmp_def;
val _ = cv_trans ag32_targetTheory.ag32_bop_def;
val _ = cv_trans ag32_targetTheory.ag32_sh_def;

val _ = cv_auto_trans (ag32_targetTheory.ag32_encode_def
                         |> SRULE [LIST_BIND_def,FUN_EQ_THM]);

val _ = cv_trans ag32_targetTheory.ag32_enc_def;

(* The target-specific backend definitions are polymorphic in the word
   size; fix it to the target's word size before translating. *)
fun word_tyvars ty =
  case total dest_thy_type ty of
    NONE => []
  | SOME {Thy="fcp",Tyop="cart",Args=[_,v]} =>
      if is_vartype v then [v] else word_tyvars v
  | SOME {Args,...} => List.concat (map word_tyvars Args);

fun arch_spec th =
  find_terms (K true) (concl th)
  |> List.concat o map (word_tyvars o type_of) |> mk_set
  |> map (fn v => v |-> “:32”)
  |> (fn s => INST_TYPE s th);

(*---------------------------------------------------------------------------*
  Remaining ag32-specific functions
 *---------------------------------------------------------------------------*)

val pre = cv_auto_trans_pre "" (comp_ag32_def |> arch_spec);

Theorem comp_ag32_pre[cv_pre,local]:
  ∀perf v bs kf. comp_ag32_pre perf v bs kf
Proof
  gen_tac \\ gen_tac \\ completeInduct_on ‘prog_size v’
  \\ rw [] \\ gvs [PULL_FORALL]
  \\ rw [] \\ simp [Once pre]
  \\ rw [] \\ gvs []
  \\ last_x_assum irule
  \\ gvs []
QED

val _ = cv_auto_trans (compile_prog_ag32_def |> arch_spec);

val pre = cv_auto_trans_pre "" (compile_word_to_stack_ag32_def |> arch_spec);

Theorem compile_word_to_stack_ag32_pre[cv_pre]:
  ∀perf k v bitmaps. compile_word_to_stack_ag32_pre perf k v bitmaps
Proof
  Induct_on`v`
  \\ rw [] \\ simp [Once pre]
QED

Theorem fp_ok_false[local]:
  fp_ok_ag32 v = F
Proof
  Cases_on ‘v’ \\ gvs [fp_ok_ag32_def |> SRULE [fp_reg_ok_ag32_def]]
QED

val _ = cv_auto_trans ((inst_ok_ag32_def |> arch_spec)
          |> SRULE [fp_ok_false,alignmentTheory.aligned_w2n,LET_THM]);

val _ = cv_auto_trans ((asm_ok_ag32_def |> arch_spec)
          |> SRULE [alignmentTheory.aligned_w2n,LET_THM]);

val pre = cv_auto_trans_pre "" (asm_asms_ok_ag32_def |> arch_spec);

Theorem asm_asms_ok_ag32_pre[cv_pre,local]:
  ∀v. asm_asms_ok_ag32_pre v
Proof
  Induct \\ rw [] \\ simp [Once pre]
QED

val pre = cv_auto_trans_pre "" (enc_asms_ag32_def |> arch_spec);

Theorem enc_asms_ag32_pre[cv_pre,local]:
  ∀v. enc_asms_ag32_pre v
Proof
  Induct \\ rw [] \\ simp [Once pre] \\ rw [] \\ gvs []
QED

val _ = cv_trans (link_reg_of_ag32_def |> arch_spec);
val _ = cv_auto_trans (call_asm_ag32_def |> arch_spec);
val _ = cv_auto_trans (instr_code_ag32_def |> arch_spec);
val _ = cv_auto_trans (asm_enc_code_ag32_def |> arch_spec);
val _ = cv_auto_trans (asm_code_ok_ag32_def |> arch_spec);
val _ = cv_auto_trans (asm_upd_bytes_ag32_def |> arch_spec);
val pre = cv_auto_trans_pre "" (asm_upd_instrs_ag32_def |> arch_spec);

Theorem asm_upd_instrs_ag32_pre[cv_pre,local]:
  ∀v nop ffis labs pos. asm_upd_instrs_ag32_pre nop ffis labs pos v
Proof
  Induct \\ rw [] \\ simp [Once pre]
QED

val pre = cv_auto_trans_pre "" (asm_upd_blocks_ag32_def |> arch_spec);

Theorem asm_upd_blocks_ag32_pre[cv_pre,local]:
  ∀v nop ffis labs pos. asm_upd_blocks_ag32_pre nop ffis labs pos v
Proof
  Induct \\ rw [] \\ simp [Once pre]
QED

val pre = cv_auto_trans_pre "" (asm_upd_secs_ag32_def |> arch_spec);

Theorem asm_upd_secs_ag32_pre[cv_pre,local]:
  ∀v nop ffis labs pos. asm_upd_secs_ag32_pre nop ffis labs pos v
Proof
  Induct \\ rw [] \\ simp [Once pre]
QED


val pre = cv_auto_trans_pre "" (asm_remove_labels_loop_ag32_def |> arch_spec);

Theorem asm_remove_labels_loop_ag32_pre[cv_pre]:
  ∀clock nop ffis pos init_labs aprog.
    asm_remove_labels_loop_ag32_pre clock nop ffis pos init_labs aprog
Proof
  Induct_on ‘clock’ \\ simp [Once pre]
QED

val pre = cv_auto_trans_pre "" (asm_instrs_ok_ag32_def |> arch_spec);

Theorem asm_instrs_ok_ag32_pre[cv_pre,local]:
  ∀v ffis labs pos. asm_instrs_ok_ag32_pre ffis labs pos v
Proof
  Induct \\ rw [] \\ simp [Once pre]
QED

val _ = cv_auto_trans (pool_ok_ag32_def |> arch_spec);
val pre = cv_auto_trans_pre "" (asm_blocks_ok_ag32_def |> arch_spec);

Theorem asm_blocks_ok_ag32_pre[cv_pre,local]:
  ∀v ffis labs pos. asm_blocks_ok_ag32_pre ffis labs pos v
Proof
  Induct \\ rw [] \\ simp [Once pre]
QED

val pre = cv_auto_trans_pre "" (asm_secs_ok_ag32_def |> arch_spec);

Theorem asm_secs_ok_ag32_pre[cv_pre,local]:
  ∀v ffis labs pos. asm_secs_ok_ag32_pre ffis labs pos v
Proof
  Induct \\ rw [] \\ simp [Once pre]
QED

val _ = cv_auto_trans (asm_check_aprog_ag32_def |> arch_spec);
val _ = cv_auto_trans (asm_remove_labels_ag32_def |> arch_spec);
val _ = cv_auto_trans (lab_to_target_ag32_def |> arch_spec);
val pre = cv_auto_trans_pre "" (asm_first_bad_sec_ag32_def |> arch_spec);

Theorem asm_first_bad_sec_ag32_pre[cv_pre,local]:
  ∀v ffis labs pos. asm_first_bad_sec_ag32_pre ffis labs pos v
Proof
  Induct \\ rw [] \\ simp [Once pre]
QED

val _ = cv_auto_trans (asm_assemble_error_ag32_def |> arch_spec);
val _ = cv_trans from_lab_ag32_def;

val _ = cv_trans ((from_stack_ag32_def |> arch_spec)
  |> SRULE [data_to_wordTheory.max_heap_limit_def,backend_commonTheory.word_shift_def]);

val _ = cv_auto_trans (from_word_ag32_def |> arch_spec);

val pre = cv_trans_pre "" (get_forced_ag32_def |> arch_spec);
Theorem get_forced_ag32_pre[cv_pre,local]:
  ∀v acc. get_forced_ag32_pre v acc
Proof
  gen_tac \\ completeInduct_on ‘prog_size v’
  \\ rw [] \\ gvs [PULL_FORALL]
  \\ simp [Once pre] \\ rw []
  \\ gvs [] \\ last_x_assum $ irule
  \\ gvs []
QED

val _ = cv_trans (word_alloc_inlogic_ag32_def |> arch_spec);

val pre = cv_trans_pre "" (inst_select_exp_ag32_def |> arch_spec);
Theorem inst_select_exp_ag32_pre[cv_pre]:
  ∀bits v tar temp. inst_select_exp_ag32_pre bits tar temp v
Proof
  gen_tac \\ gen_tac \\ completeInduct_on ‘exp_size v’
  \\ rw [] \\ gvs [PULL_FORALL]
  \\ rw [] \\ simp [Once pre]
  \\ rw [] \\ gvs []
  \\ last_x_assum irule
  \\ gvs []
QED

val pre = cv_trans_pre "" (inst_select_ag32_def |> arch_spec);
Theorem inst_select_ag32_pre[cv_pre,local]:
  ∀bits v temp. inst_select_ag32_pre bits temp v
Proof
  gen_tac \\ gen_tac \\ completeInduct_on ‘prog_size v’
  \\ rw [] \\ gvs [PULL_FORALL]
  \\ simp [Once pre] \\ rw []
  \\ first_x_assum irule \\ gvs []
QED

val pre = (each_inlogic_ag32_def |> arch_spec) |> cv_trans_pre "";
Theorem each_inlogic_ag32_pre[cv_pre,local]:
  ∀v. each_inlogic_ag32_pre v
Proof
  Induct \\ rw [] \\ simp [Once pre]
QED

val _ = cv_trans (word_to_word_inlogic_ag32_def |> arch_spec);
val _ = cv_trans (from_word_0_ag32_def |> arch_spec);

Theorem stubs_md_def[cv_inline,local] =
  data_to_wordTheory.stubs_md_def |> arch_spec;

val _ = cv_auto_trans ((compile_0_ag32_def |> arch_spec)
                    |> SRULE [stubs_md_def,data_to_wordTheory.stubs_def,
                              backend_word_cvTheory.inline,
                              to_map_compile_part]);

val _ = cv_trans (backend_ag32Theory.to_word_0_ag32_def |> arch_spec);
val _ = cv_auto_trans (backend_ag32Theory.to_livesets_0_ag32_def
                        |> arch_spec |> INST_TYPE [beta |-> “:metadata”]);

(* export *)

val _ = cv_auto_trans
        (export_ag32Theory.ag32_export_def
           |> REWRITE_RULE [to_words_line_word,
                            to_words_line_byte,
                            split16_eq_chunks16]);

(* main translations below *)

val _ = cv_trans (backend_ag32Theory.to_livesets_ag32_def |> arch_spec);
val _ = cv_auto_trans ((backend_ag32Theory.compile_cake_ag32_def |> arch_spec)
                    |> SRULE [stubs_md_def,data_to_wordTheory.stubs_def,
                              backend_word_cvTheory.inline]);
val _ = cv_auto_trans (backend_ag32Theory.compile_cake_explore_ag32_def |> arch_spec);

