(*
  Translate the backend from labelled assembly to target code.
*)
Theory from_labProg[no_sig_docs]
Ancestors
  evaluate ml_translator explorerProg std_prelude lab_to_target
  asm monadic_enc monadic_enc64 backend_asm backend[qualified]
Libs
  preamble ml_translatorLib ml_monad_translatorLib

val _ = temp_delsimps ["NORMEQ_CONV", "lift_disj_eq", "lift_imp_disj"]

val _ = translation_extends "explorerProg";
val _ = ml_translatorLib.use_sub_check true;

(* Monadic runners share these top-level result constructors. *)
val _ = register_type “:('a, 'b) ml_monadBase$exc”;

val _ = ml_translatorLib.ml_prog_update (ml_progLib.open_module "from_labProg");

val _ = computeLib.upd_compset (fn c => computeLib.set_skip c “COND” (SOME 1));

val RW = REWRITE_RULE

val _ = add_preferred_thy "-";

Theorem NOT_NIL_AND_LEMMA[local]:
  (b <> [] /\ x) = if b = [] then F else x
Proof
  Cases_on `b` THEN FULL_SIMP_TAC std_ss []
QED

val extra_preprocessing = ref [MEMBER_INTRO,MAP];

fun def_of_const tm = let
  val {Thy,Name,...} = dest_thy_const tm
  val def = DB.fetch Thy (Name ^ "_pmatch") handle HOL_ERR _ =>
            DB.fetch Thy (Name ^ "_def") handle HOL_ERR _ =>
            DB.fetch Thy (Name ^ "_DEF") handle HOL_ERR _ =>
            DB.fetch Thy (Name ^ "_thm") handle HOL_ERR _ =>
            DB.fetch Thy Name
  val insts = match_type (type_of (prim_mk_const {Thy = Thy, Name = Name}))
                         (type_of tm)
  in def |> INST_TYPE insts |> REWRITE_RULE (!extra_preprocessing)
         |> CONV_RULE (DEPTH_CONV BETA_CONV)
         |> REWRITE_RULE [NOT_NIL_AND_LEMMA] end;

val _ = find_def_for_const := def_of_const;
val _ = use_long_names := true;

val _ = cml_trans asmTheory.arch_width_bits_def;
val _ = cml_trans asmTheory.arch_bytes_def;
val _ = cml_trans asmTheory.arch_shift_def;

val _ = cml_trans (asmTheory.offset_ok_def |> SIMP_RULE (srw_ss()) [alignmentTheory.aligned_bitwise_and, integerTheory.INT_DIVIDES_MOD0])
(* The record types used for the monadic state and exceptions *)
val exn_type   = ``:monadic_enc64$state_exn_64``;
val _          = register_exn_type exn_type;
val STATE_EXN_TYPE_def =  theorem "MONADIC_ENC64_STATE_EXN_64_TYPE_def"
val exn_ri_def         = STATE_EXN_TYPE_def;

val exn_functions = [
    (monadic_enc64Theory.raise_Fail_def, monadic_enc64Theory.handle_Fail_def),
    (monadic_enc64Theory.raise_Subscript_def, monadic_enc64Theory.handle_Subscript_def)
];
val refs_manip_list = [] : (string * thm * thm) list;
val rarrays_manip_list = [] : (string * thm * thm * thm * thm * thm * thm) list;

val add_type_theories  = ([] : string list);
val store_pinv_def_opt = NONE : thm option;

val state_type_64 = ``:enc_state_64``;
val store_hprop_name_64   = "ENC_STATE_64";
val farrays_manip_list_64 = [
    ("hash_tab_64", monadic_enc64Theory.get_hash_tab_64_def,
     monadic_enc64Theory.set_hash_tab_64_def,
     monadic_enc64Theory.hash_tab_64_length_def,
     monadic_enc64Theory.hash_tab_64_sub_def,
     monadic_enc64Theory.update_hash_tab_64_def)];

val _ = cml_trans_pre "monadic_enc_hash_reg_imm_pre" (monadic_encTheory.hash_reg_imm_def)
val _ = cml_trans monadic_encTheory.hash_binop_def
val _ = cml_trans monadic_encTheory.hash_cmp_def
val _ = cml_trans monadic_encTheory.hash_shift_def
val _ = cml_trans_pre "monadic_enc_hash_arith_pre"
          (monadic_encTheory.hash_arith_def
           |> SIMP_RULE std_ss [monadic_encTheory.roll_hash_def])
val _ = cml_trans monadic_encTheory.hash_memop_def
val _ = cml_trans (monadic_encTheory.hash_fp_def |> SIMP_RULE std_ss [monadic_encTheory.roll_hash_def])
val _ = cml_trans_pre "monadic_enc_hash_inst_pre"
          (monadic_encTheory.hash_inst_def
           |> SIMP_RULE std_ss [monadic_encTheory.roll_hash_def])
val _ = cml_trans_pre "monadic_enc_hash_asm_pre"
          (monadic_encTheory.hash_asm_def
           |> SIMP_RULE std_ss [monadic_encTheory.roll_hash_def])

(* Initialization *)

val res = start_dynamic_init_fixed_store_translation
            refs_manip_list
            rarrays_manip_list
            farrays_manip_list_64
            store_hprop_name_64
            state_type_64
            exn_ri_def
            exn_functions
            add_type_theories
            store_pinv_def_opt;

(* the pure parts of the assembler loop *)

(* pad_nops with no padding for an empty nop, so that its precondition
   always holds *)
Theorem pad_nops_alt[local]:
  pad_nops nop len bytes =
    if len ≤ LENGTH bytes ∨ NULL nop then bytes
    else bytes ++ FLAT (REPLICATE ((len - LENGTH bytes) DIV LENGTH nop) nop)
Proof
  rw[lab_to_targetTheory.pad_nops_def] >> gvs[NULL_EQ] >>
  simp[FLAT_REPLICATE_NIL]
QED

val _ = cml_auto_trans_pre "lab_to_target_pad_nops_pre" pad_nops_alt;

Theorem lab_to_target_pad_nops_pre[local]:
  lab_to_target_pad_nops_pre nop len bytes
Proof
  simp[fetch "-" "lab_to_target_pad_nops_pre_def"] >> Cases_on `nop` >> simp[]
QED
val _ = cml_auto_trans lab_to_targetTheory.instr_code_def;
val _ = cml_trans lab_to_targetTheory.term_code_def;
val _ = cml_trans lab_to_targetTheory.sec_pad_def;
val _ = cml_auto_trans lab_to_targetTheory.compute_labels_def;
val _ = cml_auto_trans lab_to_targetTheory.entry_labels_eq;

(* the assembler loop, with the encodings cached in a hash table *)

val _ = cml_m_trans_pre "monadic_enc64_lookup_ins_table_64_pre"
          monadic_enc64Theory.lookup_ins_table_64_def;
val _ = cml_m_trans_pre "monadic_enc64_enc_asms_hash_64_pre"
          monadic_enc64Theory.enc_asms_hash_64_def;
val _ = cml_m_trans_pre "monadic_enc64_enc_code_hash_64_pre"
          monadic_enc64Theory.enc_code_hash_64_def;
val _ = cml_m_trans_pre "monadic_enc64_upd_bytes_hash_64_pre"
          monadic_enc64Theory.upd_bytes_hash_64_def;
val _ = cml_m_trans_pre "monadic_enc64_upd_instrs_hash_64_pre"
          monadic_enc64Theory.upd_instrs_hash_64_def;
val _ = cml_m_trans_pre "monadic_enc64_upd_blocks_hash_64_pre"
          monadic_enc64Theory.upd_blocks_hash_64_def;
val _ = cml_m_trans_pre "monadic_enc64_upd_secs_hash_64_pre"
          monadic_enc64Theory.upd_secs_hash_64_def;
val _ = cml_m_trans_pre "monadic_enc64_remove_labels_loop_hash_64_pre"
          monadic_enc64Theory.remove_labels_loop_hash_64_def;

val _ = cml_m_trans_run_pre "" monadic_enc64Theory.remove_labels_loop_64_aux_def;

val _ = cml_trans_pre "monadic_enc64_remove_labels_loop_64_pre"
          monadic_enc64Theory.remove_labels_loop_64_def;

(* the preconditions hold for a non-empty hash table *)

Theorem monadic_enc_hash_asm_pre[local]:
  n ≠ 0 ⇒ monadic_enc_hash_asm_pre n a
Proof
  simp[fetch "-" "monadic_enc_hash_asm_pre_def",
       fetch "-" "monadic_enc_hash_inst_pre_def",
       fetch "-" "monadic_enc_hash_arith_pre_def",
       fetch "-" "monadic_enc_hash_reg_imm_pre_def"]
QED

Theorem lookup_ins_table_64_pre[local]:
  n ≠ 0 ⇒ monadic_enc64_lookup_ins_table_64_pre st ec n a
Proof
  simp[fetch "-" "monadic_enc64_lookup_ins_table_64_pre_def",
       monadic_enc_hash_asm_pre]
QED

Theorem enc_asms_hash_64_pre[local]:
  ∀as st. n ≠ 0 ⇒ monadic_enc64_enc_asms_hash_64_pre st ec n as
Proof
  Induct >>
  simp[Once (fetch "-" "monadic_enc64_enc_asms_hash_64_pre_def"),
       lookup_ins_table_64_pre]
QED

Theorem enc_code_hash_64_pre[local]:
  n ≠ 0 ⇒ monadic_enc64_enc_code_hash_64_pre st ec n a
Proof
  rw[fetch "-" "monadic_enc64_enc_code_hash_64_pre_def",
     enc_asms_hash_64_pre, lookup_ins_table_64_pre]
QED

Theorem upd_bytes_hash_64_pre[local]:
  n ≠ 0 ⇒ monadic_enc64_upd_bytes_hash_64_pre st ec n nop a1 a bs
Proof
  simp[fetch "-" "monadic_enc64_upd_bytes_hash_64_pre_def",
       enc_code_hash_64_pre, lab_to_target_pad_nops_pre]
QED

Theorem upd_instrs_hash_64_pre[local]:
  ∀xs st pos.
    n ≠ 0 ⇒ monadic_enc64_upd_instrs_hash_64_pre st c n nop ffis labs pos xs
Proof
  Induct >>
  rw[Once (fetch "-" "monadic_enc64_upd_instrs_hash_64_pre_def"),
     upd_bytes_hash_64_pre]
QED

Theorem upd_blocks_hash_64_pre[local]:
  ∀bs st pos.
    n ≠ 0 ⇒ monadic_enc64_upd_blocks_hash_64_pre st c n nop ffis labs pos bs
Proof
  Induct >>
  rw[Once (fetch "-" "monadic_enc64_upd_blocks_hash_64_pre_def"),
     upd_bytes_hash_64_pre, upd_instrs_hash_64_pre]
QED

Theorem upd_secs_hash_64_pre[local]:
  ∀ss st pos.
    n ≠ 0 ⇒ monadic_enc64_upd_secs_hash_64_pre st c n nop ffis labs pos ss
Proof
  Induct >>
  rw[Once (fetch "-" "monadic_enc64_upd_secs_hash_64_pre_def"),
     upd_blocks_hash_64_pre]
QED

Theorem remove_labels_loop_hash_64_pre[local]:
  ∀clock st aprog.
    n ≠ 0 ⇒
    monadic_enc64_remove_labels_loop_hash_64_pre st clock c n nop ffis pos
      init_labs aprog
Proof
  Induct >>
  rw[Once (fetch "-" "monadic_enc64_remove_labels_loop_hash_64_pre_def"),
     upd_secs_hash_64_pre]
QED

Theorem monadic_enc64_remove_labels_loop_64_pre_def[allow_rebind] = Q.prove(`
  monadic_enc64_remove_labels_loop_64_pre clock c n nop ffis pos init_labs
    aprog ⇔ T`,
  rw[fetch "-" "monadic_enc64_remove_labels_loop_64_pre_def",
     fetch "-" "remove_labels_loop_64_aux_pre_def",
     remove_labels_loop_hash_64_pre])
  |> update_precondition;

(* the check of the result of the loop *)

Theorem word_2compl_eq[local]:
    !w:'a word. -w = 0w - w
Proof
  fs []
QED

val _ = cml_auto_trans (asmTheory.reg_imm_ok_def |> SIMP_RULE std_ss [IN_INSERT,NOT_IN_EMPTY,
                                               word_2compl_eq])

val _ = cml_auto_trans (asmTheory.arith_ok_def |> SIMP_RULE std_ss [IN_INSERT,NOT_IN_EMPTY])

val _ = cml_auto_trans (asmTheory.fp_ok_def)
val _ = cml_auto_trans (asmTheory.inst_ok_def |> SIMP_RULE std_ss [IN_INSERT,NOT_IN_EMPTY])

val _ = cml_auto_trans (asmTheory.asm_ok_def)

val _ = cml_trans backend_asmTheory.asm_asms_ok_def;
val _ = cml_trans backend_asmTheory.asm_code_ok_def;
val _ = cml_auto_trans backend_asmTheory.asm_code_lits_ok_def;
val _ = cml_auto_trans backend_asmTheory.labs_defined_def;
val _ = cml_auto_trans lab_to_targetTheory.pool_ok_def;
val _ = cml_auto_trans backend_asmTheory.asm_instrs_ok_def;
val _ = cml_auto_trans backend_asmTheory.asm_blocks_ok_def;
val _ = cml_auto_trans backend_asmTheory.asm_secs_ok_def;
val _ = cml_trans backend_asmTheory.fresh_names_def;
val _ = cml_auto_trans backend_asmTheory.asm_check_aprog_def;

val _ = cml_trans lab_to_targetTheory.init_instrs_def;
val _ = cml_auto_trans backend_asmTheory.asm_init_sec_def;

(* remove_labels with the cached loop and a hidden hash size argument *)
Definition remove_labels_hash_def:
  remove_labels_hash init_clock c pos init_labs ffis hash_size prog =
    let nop = c.encode (Inst Skip) in
    case remove_labels_loop_64 init_clock c hash_size nop ffis pos init_labs
           (MAP asm_init_sec prog) of
    | NONE => NONE
    | SOME (aprog,labs) =>
        if asm_check_aprog c ffis pos init_labs labs aprog then
          SOME (aprog, labs)
        else NONE
End

Theorem remove_labels_hash_correct[local]:
  remove_labels_hash c.init_clock ac c.pos c.labels ffis c.hash_size prog =
  remove_labels c.init_clock ac (asm_assembler ac) c.pos c.labels ffis prog
Proof
  simp [remove_labels_hash_def, backend_asmTheory.remove_labels_asm,
        monadic_enc64Theory.remove_labels_loop_64_correct]
QED

val res = cml_trans (remove_labels_hash_def);

val res = cml_trans $ INST_TYPE[alpha|->``:8``] $ lab_to_targetTheory.get_memop_info_def;

val res = cml_auto_trans lab_to_targetTheory.get_shmem_info_def;

val compile_lab_thm = lab_to_targetTheory.compile_lab_def
  |> SIMP_RULE std_ss [lab_to_targetTheory.assemble_def]
  |> REWRITE_RULE [GSYM remove_labels_hash_correct];

val res = cml_auto_trans compile_lab_thm;

val res = cml_trans (lab_to_targetTheory.compile_def);

val _ = cml_trans backendTheory.attach_bitmaps_def;

(* the error message for when lab_to_target fails *)

val _ = cml_trans lab_to_targetTheory.first_missing_ffi_def;
val _ = cml_trans lab_to_targetTheory.ffi_name_str_def;
val _ = cml_trans lab_to_targetTheory.assemble_error_msg_def;
val _ = cml_trans backend_asmTheory.asm_first_bad_sec_def;

Definition assemble_error_hash_def:
  assemble_error_hash c lc prog =
    let current_ffis = find_ffi_names prog [] in
    let ffis = (case lc.ffi_names of SOME ffis => ffis | NONE => current_ffis) in
    let missing = first_missing_ffi ffis current_ffis in
    if IS_SOME missing then assemble_error_msg missing NONE else
      let nop = c.encode (Inst Skip) in
      case remove_labels_loop_64 lc.init_clock c lc.hash_size nop ffis lc.pos
             lc.labels (MAP asm_init_sec prog) of
      | NONE => assemble_error_msg NONE NONE
      | SOME (aprog,labs) =>
          assemble_error_msg NONE
            (SOME (asm_check_aprog c ffis lc.pos lc.labels labs aprog,
                   asm_first_bad_sec c ffis labs lc.pos aprog))
End

Theorem assemble_error_hash_correct:
  assemble_error_hash c lc prog = assemble_error (asm_assembler c) c lc prog
Proof
  simp [assemble_error_hash_def,backend_asmTheory.assemble_error_asm,
        monadic_enc64Theory.remove_labels_loop_64_correct]
QED

val _ = cml_trans assemble_error_hash_def;

val _ = cml_trans (backendTheory.from_lab_def
                   |> REWRITE_RULE [GSYM assemble_error_hash_correct]);

(* explorer specific functions *)

val r = presLangTheory.num_to_hex_def |> cml_trans;
val r = presLangTheory.word_to_display_def |> cml_trans;
val r = presLangTheory.item_with_word_def |> cml_trans;
val r = presLangTheory.asm_binop_to_display_def |> cml_trans;
val r = presLangTheory.asm_reg_imm_to_display_def |> cml_trans;
val r = presLangTheory.asm_arith_to_display_def |> cml_trans;
val r = presLangTheory.asm_inst_to_display_def |> cml_auto_trans;
val res = presLangTheory.asm_cmp_to_display_def |> cml_trans;
val res = presLangTheory.asm_asm_to_display_def |> cml_trans;
val res = presLangTheory.lab_lab_to_display_def |> cml_trans;
val res = presLangTheory.lab_instr_to_display_def
          |> REWRITE_RULE [presLangTheory.string_imp_def] |> cml_trans;
val res = presLangTheory.lab_term_to_display_def |> cml_trans;
val res = presLangTheory.lab_block_to_display_def |> cml_trans;
val res = presLangTheory.lab_fun_to_display_def |> cml_trans;

val _ = ml_translatorLib.ml_prog_update (ml_progLib.close_module NONE);
val _ = ml_translatorLib.clean_on_exit := true;
