(*
  Translate the pan_to_target part of the compiler for all targets.
*)
Theory from_pancakeProg
Ancestors
  ml_translator pancake_parseProg std_prelude panLang crepLang
  pan_simp loopLang loop_to_word pan_to_crep
  loop_call loop_live crep_arith crep_to_loop pan_to_word
  word_to_word backend pan_to_target panPtreeConversion
  pan_globals crep_inline pan_structs panStatic pan_passes
Libs
  preamble ml_translatorLib

val _ = translation_extends "pancake_parseProg";

val _ = ml_translatorLib.ml_prog_update (ml_progLib.open_module "from_pancakeProg");
val _ = ml_translatorLib.use_sub_check true;

val RW = REWRITE_RULE

val _ = add_preferred_thy "-";

Theorem NOT_NIL_AND_LEMMA[local]:
  (b <> [] /\ x) = if b = [] then F else x
Proof
  Cases_on `b` THEN FULL_SIMP_TAC std_ss []
QED

Theorem option_map_thm[local]:
  OPTION_MAP f x = case x of NONE => NONE | SOME y => SOME(f y)
Proof
  Cases_on `x` \\ rw[]
QED

Definition pancake_log2_def:
  pancake_log2 n =
    if n < 2 then 0 else SUC (pancake_log2 (n DIV 2))
End

Theorem pancake_log2_correct[local]:
  0 < n ==> pancake_log2 n = LOG2 n
Proof
  completeInduct_on `n`
  \\ rw [Once pancake_log2_def]
  >- (
    `n = 1` by decide_tac
    \\ simp[]
  )
  \\ `0 < n DIV 2 /\ n DIV 2 < n` by
       simp[bitTheory.DIV_GT0, arithmeticTheory.DIV_LESS]
  \\ `pancake_log2 (n DIV 2) = LOG2 (n DIV 2)` by metis_tac[]
  \\ `LOG2 n = SUC (LOG2 (n DIV 2))` by (
    mp_tac (Q.SPECL [`2`,`n`] logrootTheory.LOG_RWT)
    \\ simp[GSYM bitTheory.LOG2_def]
  )
  \\ simp[]
QED

Theorem mul_const_pancake_log2[local]:
  mul_const aw exp c =
    let u = Num (c % &(2 ** arch_width_bits aw)) in
    if u = 0 then Const 0
    else if u = 1 then exp
    else if u = 2 ** pancake_log2 u then
      Shift Lsl exp (Const (&(pancake_log2 u)))
    else Crepop Mul [exp; Const c]
Proof
  Cases_on `Num (c % &(2 ** arch_width_bits aw)) = 0`
  \\ simp [mul_const_def, pancake_log2_correct]
QED

val extra_preprocessing = ref [MEMBER_INTRO,MAP,(oneline optionTheory.OPTION_BIND_def),option_map_thm];

fun preprocess def =
def |> RW (!extra_preprocessing)
    |> CONV_RULE (DEPTH_CONV BETA_CONV)
    |> SIMP_RULE bool_ss [IN_INSERT,NOT_IN_EMPTY]
    |> REWRITE_RULE [NOT_NIL_AND_LEMMA];

fun def_of_const tm = let
val res = dest_thy_const tm handle HOL_ERR _ =>
  failwith ("Unable to translate: " ^ term_to_string tm)
val name = (#Name res)
fun def_from_thy thy name =
DB.fetch thy (name ^ "_pmatch") handle HOL_ERR _ =>
  DB.fetch thy (name ^ "_def") handle HOL_ERR _ =>
    DB.fetch thy (name ^ "_DEF") handle HOL_ERR _ =>
      DB.fetch thy (name ^ "_thm") handle HOL_ERR _ =>
        DB.fetch thy name
val def = def_from_thy (#Thy res) name handle HOL_ERR _ =>
  failwith ("Unable to find definition of " ^ name)

val insts = match_type
  (type_of (prim_mk_const {Thy = #Thy res, Name = name})) (type_of tm)

val def = def |> RW (!extra_preprocessing)
              |> INST_TYPE insts
              |> CONV_RULE (DEPTH_CONV BETA_CONV)
              (* TODO: This ss messes up defs containing if-then-else
                with constant branches
                |> SIMP_RULE bool_ss [IN_INSERT,NOT_IN_EMPTY]*)
              |> REWRITE_RULE [NOT_NIL_AND_LEMMA]
                      in def end

val _ = (find_def_for_const := def_of_const);

val _ = use_long_names:=true;

val _ = register_type ``:panLang$exp``;

val _ = register_type ``:panLang$prog``;

val _ = register_type ``:panLang$decl``;

val _ = cml_trans $ panLangTheory.size_of_sh_with_ctxt_def;

val _ = cml_trans $ panLangTheory.shape_to_str_def;

val _ = cml_trans $ panLangTheory.exp_ids_def;

val _ = register_type ``:crepLang$exp``;

val _ = register_type ``:crepLang$prog``;

val _ = cml_trans $ crepLangTheory.var_cexp_def;

val _ = cml_trans $ crepLangTheory.nested_decs_def;

val _ = cml_trans $ crepLangTheory.nested_seq_def;

val _ = cml_trans $ crepLangTheory.stores_def;

val _ = cml_trans $ crepLangTheory.store_globals_def;

val _ = cml_trans $ crepLangTheory.load_globals_def;

val _ = cml_auto_trans $ crepLangTheory.assign_ret_def;

val _ = cml_trans $ crepLangTheory.load_shape_def;

val _ = cml_trans $ pan_simpTheory.SmartSeq_def;

val _ = cml_trans $ pan_simpTheory.seq_assoc_def;

val _ = cml_trans $ pan_simpTheory.seq_call_ret_def;

val _ = cml_trans $ pan_simpTheory.ret_to_tail_def;

val _ = cml_trans $ pan_simpTheory.compile_def;

val _ = cml_trans $ pan_simpTheory.compile_prog_def;

val _ = cml_trans $ pan_structsTheory.compile_shape_def;

val _ = cml_trans $ pan_structsTheory.afindi_def;

val _ = cml_auto_trans $ pan_structsTheory.old_exp_shape_def;

val _ = cml_trans $ pan_structsTheory.compile_exp_def;

val _ = cml_trans $ pan_structsTheory.compile_def;

val _ = cml_trans $ pan_structsTheory.compile_decs_def;

val _ = cml_trans $ pan_structsTheory.get_names_def;

val _ = cml_trans $ pan_structsTheory.compile_top_def;

val _ = register_type ``:pan_globals$context``;

val _ = cml_trans $ pan_globalsTheory.compile_exp_def;

val _ = cml_trans $ pan_globalsTheory.fresh_name_def;

val _ = cml_trans $ panLangTheory.var_exp_def;

val _ = cml_trans $ panLangTheory.free_var_ids_def;

val _ = cml_trans $ panLangTheory.shape_val_def;

val _ = cml_trans $ pan_globalsTheory.compile_def;

val _ = cml_trans panLangTheory.size_of_shape_def;

val _ = cml_auto_trans_pre "pan_globals_compile_decs_pre" $ pan_globalsTheory.compile_decs_def;

Theorem pan_globals_compile_decs_pre[local]:
  ∀ctxt ds. pan_globals_compile_decs_pre ctxt ds
Proof
  ho_match_mp_tac (latest_ind ())
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "pan_globals_compile_decs_pre_def"]
  \\ rpt strip_tac
  \\ gvs [FORALL_PROD,bytes_in_word_def]
QED

val _ = pan_globals_compile_decs_pre |> update_precondition;

val _ = cml_trans $ panLangTheory.is_function_def;

val _ = cml_trans $ panLangTheory.is_decl_def;

val _ = cml_trans $ panLangTheory.is_exn_decl_def;

val _ = cml_trans $ panLangTheory.is_name_def;

val _ = cml_trans $ pan_globalsTheory.resort_decls_def;

val _ = cml_trans pan_globalsTheory.fperm_name_def;

val _ = cml_trans $ pan_globalsTheory.fperm_def;

val _ = cml_trans $ pan_globalsTheory.fperm_decs_def;

val _ = cml_trans $ panLangTheory.functions_def;

val _ = cml_trans $ panLangTheory.exceptions_def;

val _ = cml_trans $ pan_globalsTheory.new_main_name_def;

val _ = cml_trans $ pan_globalsTheory.dec_shapes_def;

val _ = cml_trans $ panLangTheory.nested_seq_def;

val _ = cml_trans $ pan_globalsTheory.compile_top_def;

val _ = register_type ``:loopLang$exp``;

val _ = register_type ``:loopLang$prog``;

val _ = cml_trans $ loopLangTheory.acc_vars_def;

val _ = cml_trans $ loopLangTheory.nested_seq_def;

val _ = cml_auto_trans $ loop_to_wordTheory.comp_exp_def;

val _ = cml_trans $ loop_to_wordTheory.find_reg_imm_def;

val _ = cml_auto_trans $ loop_to_wordTheory.comp_def;

val _ = cml_auto_trans $ loop_to_wordTheory.comp_func_def;

val _ = cml_trans $ loop_to_wordTheory.compile_prog_def;

val _ = cml_trans $ loop_to_wordTheory.compile_def;

val _ = cml_trans $ panLangTheory.inlinable_def;

val _ = cml_trans $ crep_inlineTheory.var_prog_def;

val _ = cml_trans $ crep_inlineTheory.vmax_prog_def;

val _ = cml_trans $ crep_inlineTheory.has_return_def;

val _ = cml_trans $ crep_inlineTheory.arg_load_def;

val _ = cml_trans $ crep_inlineTheory.not_branch_ret_def;

val _ = cml_trans $ crep_inlineTheory.unreach_elim_def;

val _ = cml_trans $ crep_inlineTheory.transform_eoc_def;

val _ = cml_trans $ crep_inlineTheory.transform_branch_def;

val _ = cml_trans $ crep_inlineTheory.inline_tail_def;

val _ = cml_auto_trans $ crep_inlineTheory.inline_nontail_def;

val _ = cml_trans $ crep_inlineTheory.inline_prog_def;

val _ = cml_trans $ INST_TYPE[alpha|->``:num list``] crep_inlineTheory.compile_inl_prog_def;

val _ = cml_trans $ crep_inlineTheory.compile_inl_top_def;

val _ = cml_trans $ pan_to_crepTheory.ret_hdl_def;

val _ = cml_auto_trans $ INST_TYPE[alpha|->``:num``] pan_to_crepTheory.ret_var_def;

val _ = cml_trans $ INST_TYPE[alpha|->``:crepLang$exp``] pan_to_crepTheory.cexp_heads_def;

val _ = cml_trans $ pan_to_crepTheory.comp_field_def;

val _ = cml_trans $ INST_TYPE[alpha|->``:mlstring``,beta|->``:shape``] pan_to_crepTheory.exp_hdl_def;

val _ = cml_auto_trans $ pan_to_crepTheory.compile_exp_def;

val res = cml_auto_trans_pre "pan_to_crep_compile_pre" $ pan_to_crepTheory.compile_def;

Theorem pan_to_crep_compile_pre[local]:
  ∀ctxt p. pan_to_crep_compile_pre ctxt p
Proof
  ho_match_mp_tac (latest_ind ())
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "pan_to_crep_compile_pre_def"]
  \\ rpt strip_tac
  \\ FULL_SIMP_TAC bool_ss[panLangTheory.prog_11, panLangTheory.prog_distinct]
  \\ rveq
  \\ metis_tac []
QED

val _ = update_precondition pan_to_crep_compile_pre;

val _ = cml_trans $ pan_to_crepTheory.mk_ctxt_def;

val _ = cml_auto_trans (pan_to_crepTheory.make_vmap_def |> INST_TYPE[alpha|->``:mlstring``]
                                 |> REWRITE_RULE [FUPDATE_LIST]);

val _ = cml_trans $ pan_to_crepTheory.comp_func_def;

val _ = cml_auto_trans $ INST_TYPE[alpha|->``:mlstring``] pan_to_crepTheory.make_funcs_def;

val _ = cml_auto_trans $ pan_to_crepTheory.get_eids_from_decls_def;

val _ = cml_auto_trans $ pan_to_crepTheory.compile_to_crep_def;

val _ = cml_trans $ pan_to_crepTheory.compile_prog_def;

val _ = cml_auto_trans $ loop_callTheory.comp_def;

val _ = cml_trans $ loop_liveTheory.vars_of_exp_def;

val res = cml_auto_trans $ loop_liveTheory.shrink_def;

val _ = cml_trans $ loop_liveTheory.mark_all_def;

val _ = cml_trans $ loop_liveTheory.comp_def;

val _ = cml_trans $ loop_liveTheory.optimise_def;

val _ = cml_trans $ crep_arithTheory.dest_const_def;

val _ = cml_trans pancake_log2_def;

val _ = cml_trans_pre "crep_arith_mul_const_pre" mul_const_pancake_log2;

Theorem crep_arith_mul_const_pre_total[local]:
  ∀aw e c. crep_arith_mul_const_pre aw e c
Proof
  simp [fetch "-" "crep_arith_mul_const_pre_def",
        integerTheory.INT_MOD_BOUNDS]
  \\ rpt gen_tac
  \\ mp_tac (Q.SPECL [`c`, `&(2 ** arch_width_bits aw)`]
               integerTheory.INT_MOD_BOUNDS)
  \\ simp[]
QED

val _ = update_precondition crep_arith_mul_const_pre_total;

val _ = cml_trans $ crep_arithTheory.simp_exp_def;

val _ = cml_trans $ crep_arithTheory.simp_prog_def;

val _ = cml_trans $ crep_to_loopTheory.prog_if_def;

val _ = cml_trans $ crep_to_loopTheory.compile_crepop_def;

val _ = cml_auto_trans $ crep_to_loopTheory.compile_exp_def;

val _ = cml_trans $ INST_TYPE[alpha|->``:crepLang$varname``] crep_to_loopTheory.rt_vars_def;

val _ = cml_trans (crep_to_loopTheory.make_vmap_def |> INST_TYPE[alpha|->``:crepLang$varname``]
                                 |> REWRITE_RULE [FUPDATE_LIST]);

val _ = cml_auto_trans $ crep_to_loopTheory.compile_def;

val _ = cml_auto_trans $ crep_to_loopTheory.comp_func_def;

val _ = cml_auto_trans $ INST_TYPE[alpha|->``:crepLang$funname``] crep_to_loopTheory.make_funcs_def;

val _ = cml_auto_trans $ crep_to_loopTheory.compile_prog_def;

val _ = cml_trans $ pan_to_wordTheory.compile_prog_def;

val _ = cml_trans $ pan_to_targetTheory.exports_def;

val _ = cml_trans $ pan_to_targetTheory.compile_prog_def;

(* ptree conversion *)

val res = cml_trans panPtreeConversionTheory.argsNT_def;

val res = cml_trans panPtreeConversionTheory.destLf_def;

val res = cml_trans panPtreeConversionTheory.destTOK_def;

val res = cml_trans panPtreeConversionTheory.conv_ident_def;

val res = cml_trans panPtreeConversionTheory.conv_ffi_ident_def;

val res = cml_trans panPtreeConversionTheory.isNT_def;

val res = cml_trans panPtreeConversionTheory.conv_int_def;

Theorem conv_const_thm:
  conv_const t =
  case conv_int t of NONE => (NONE:panLang$exp option)
                  | SOME x => SOME(Const x)
Proof
  Cases_on `conv_int t` \\ rw[panPtreeConversionTheory.conv_const_def]
QED

val res = cml_trans $ conv_const_thm;

val res = cml_trans_pre "panptreeconversion_conv_nat_pre" panPtreeConversionTheory.conv_nat_def;

Theorem conv_nat_pre[local]:
  ∀x. panptreeconversion_conv_nat_pre x
Proof
  rw [fetch "-" "panptreeconversion_conv_nat_pre_def"]
  >> gs[integerTheory.INT_GE_CALCULATE]
QED

val _ = update_precondition conv_nat_pre;

val res = cml_trans $ PURE_REWRITE_RULE [option_map_thm] $ panPtreeConversionTheory.conv_var_def;

val res = cml_auto_trans $ panPtreeConversionTheory.conv_shift_def;

Overload ptree_size[local] = ``parsetree_size (K 0) (K 0) (K 0)``;

val res = cml_trans $ panPtreeConversionTheory.conv_default_shape_def;

Theorem OPT_MMAP_eq_MAP[local]:
  OPT_MMAP f xs = (OPT_MMAP I o MAP f) xs
Proof
  simp [miscTheory.OPT_MMAP_MAP_o]
QED

val res = panPtreeConversionTheory.conv_Shape_def
  |> REWRITE_RULE [OPT_MMAP_eq_MAP, (oneline optionTheory.OPTION_BIND_def), option_map_thm]
  |> SIMP_RULE bool_ss [o_DEF]
  |> cml_auto_trans_pre "panptreeconversion_conv_shape_pre"

Theorem panptreeconversion_conv_shape_pre[local]:
  !sh. panptreeconversion_conv_shape_pre sh
Proof
  recInduct panPtreeConversionTheory.conv_Shape_ind
  >> rw []
  >> ONCE_REWRITE_TAC [fetch "-" "panptreeconversion_conv_shape_pre_def"]
  >> rw []
  >> intLib.COOPER_TAC
QED

val _ = update_precondition panptreeconversion_conv_shape_pre;

val res = cml_trans $ panPtreeConversionTheory.conv_binop_def;

Theorem OPTION_MAP2_thm[local]:
  OPTION_MAP2 f x y =
  case x of
    NONE => NONE
  | SOME x =>
      (case y of
         NONE => NONE
       | SOME y => SOME(f x y))
Proof
  Cases_on `x` \\ Cases_on `y` \\ rw[]
QED

Theorem FOLDR_eta[local]:
  FOLDR (λt. f t) = FOLDR (λt e. f t e)
Proof
  CONV_TAC(DEPTH_CONV ETA_CONV) \\ rw[]
QED

val res = cml_trans panPtreeConversionTheory.conv_cmp_def;

val res = cml_trans panPtreeConversionTheory.kw_def;

val res = cml_trans $ panPtreeConversionTheory.isSubOp_def;

val res = cml_trans $ panPtreeConversionTheory.conv_panop_def;

val res = panPtreeConversionTheory.conv_Exp_def
  |> REWRITE_RULE [OPT_MMAP_eq_MAP, (oneline optionTheory.OPTION_BIND_def), option_map_thm]
  |> SIMP_RULE bool_ss [o_DEF]
  |> time (cml_auto_trans_pre
       ("panptreeconversion_conv_arglist_pre " ^
        "panptreeconversion_conv_fieldlist_pre " ^
        "panptreeconversion_conv_field_pre panptreeconversion_conv_exp_pre " ^
        "panptreeconversion_conv_binaryexps_pre " ^
        "panptreeconversion_conv_panops_pre " ^
        "panptreeconversion_conv_shifts_pre"))

Theorem panptreeconversion_conv_arglist_pre[local]:
  (∀t:(panLexer$token, pancakeNT, α) parsetree. panptreeconversion_conv_arglist_pre t) ∧
  (∀t:(panLexer$token, pancakeNT, α) parsetree. panptreeconversion_conv_fieldlist_pre t) ∧
  (∀t:(panLexer$token, pancakeNT, α) parsetree. panptreeconversion_conv_field_pre t) ∧
  (∀t:(panLexer$token, pancakeNT, α) parsetree. panptreeconversion_conv_exp_pre t) ∧
  (∀(ts:(panLexer$token, pancakeNT, α) parsetree list) e.
     panptreeconversion_conv_binaryexps_pre ts e) ∧
  (∀(ts:(panLexer$token, pancakeNT, α) parsetree list) e.
     panptreeconversion_conv_panops_pre ts e) ∧
  (∀(ts:(panLexer$token, pancakeNT, α) parsetree list) e.
     panptreeconversion_conv_shifts_pre ts e)
Proof
  ho_match_mp_tac panPtreeConversionTheory.conv_Exp_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "panptreeconversion_conv_arglist_pre_def"]
  \\ rpt strip_tac
  \\ gs [DISJ_IMP_THM]
QED

val _ = update_precondition panptreeconversion_conv_arglist_pre;

val res = cml_auto_trans $ SIMP_RULE std_ss [option_map_thm, OPTION_MAP2_thm] panPtreeConversionTheory.conv_NonRecStmt_def;

val res = cml_auto_trans $ panPtreeConversionTheory.add_locs_annot_def;

val res = cml_trans panPtreeConversionTheory.butlast_def;

val res = cml_trans $ panPtreeConversionTheory.conv_Dec_def;

val res = cml_trans $ panPtreeConversionTheory.conv_GlobalDec_def;

val res = cml_trans $ panPtreeConversionTheory.conv_DecCall_def;

val res = preprocess $ panPtreeConversionTheory.conv_Ret_def;

val res = preprocess $ panPtreeConversionTheory.conv_Prog_def
          |> cml_auto_trans_pre "panptreeconversion_conv_prog_pre";

Theorem panptreeconversion_conv_prog_pre[local]:
  ∀t. panptreeconversion_conv_prog_pre t
Proof
  ho_match_mp_tac (latest_ind ())
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "panptreeconversion_conv_prog_pre_def"]
  \\ rpt strip_tac \\ simp[]
  \\ fs[]
QED

val _ = panptreeconversion_conv_prog_pre |> update_precondition;

val res = cml_trans $ panPtreeConversionTheory.conv_inline_def;

val res  = cml_trans $ panPtreeConversionTheory.conv_export_def;

val res = cml_auto_trans $ panPtreeConversionTheory.conv_FieldNameList_def;

val res = cml_trans $ panPtreeConversionTheory.conv_StructName_def;

val res = cml_auto_trans $ panPtreeConversionTheory.conv_TopDec_def;

val res = cml_auto_trans_pre "panptreeconversion_conv_topdeclist_pre" $
            panPtreeConversionTheory.conv_TopDecList_def;

Theorem panptreeconversion_conv_topdeclist_pre[local]:
  ∀t. panptreeconversion_conv_topdeclist_pre t
Proof
  ho_match_mp_tac panPtreeConversionTheory.conv_TopDecList_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "panptreeconversion_conv_topdeclist_pre_def"]
  \\ rpt strip_tac
  \\ gvs [FORALL_PROD]
QED

val _ = panptreeconversion_conv_topdeclist_pre |> update_precondition;

val res = cml_trans $ panLexerTheory.dest_lexErrorT_def;

val res = cml_trans $ panPtreeConversionTheory.collect_globals_def;

val res = cml_trans $ panPtreeConversionTheory.localise_exp_def;

val res = cml_auto_trans_pre "panptreeconversion_localise_prog_pre" $
            preprocess $ panPtreeConversionTheory.localise_prog_def;

Theorem panptreeconversion_localise_prog_pre[local]:
  ∀m p. panptreeconversion_localise_prog_pre m p
Proof
  ho_match_mp_tac panPtreeConversionTheory.localise_prog_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "panptreeconversion_localise_prog_pre_def"]
  \\ rpt strip_tac
  \\ gvs [FORALL_PROD]
QED

val _ = panptreeconversion_localise_prog_pre |> update_precondition;

val res = cml_trans $ panPtreeConversionTheory.localise_topdec_def;

val res = cml_trans $ panPtreeConversionTheory.localise_topdecs_def;

val res = cml_auto_trans $ panPtreeConversionTheory.parse_topdecs_to_ast_def;

(* move recursion out of OPT_MMAP to aid the translator *)
val res = panStaticTheory.sh_bd_from_sh_def
  |> REWRITE_RULE [OPT_MMAP_eq_MAP]
  |> SIMP_RULE std_ss [o_DEF]
  |> cml_trans;

val res = cml_trans $ panStaticTheory.sh_bd_from_bd_def;
val res = cml_trans $ panStaticTheory.sh_bd_has_shape_def;
val res = cml_trans $ panStaticTheory.sh_bd_eq_shapes_def;
val res = cml_auto_trans $ panStaticTheory.index_sh_bd_def;
val res = cml_trans $ panStaticTheory.field_sh_bd_def;
val res = cml_trans $ panStaticTheory.based_merge_def;
val res = cml_trans $ panStaticTheory.sh_bd_branch_def;
val res = cml_trans $ panStaticTheory.branch_loc_inf_def;
val res = cml_trans $ panStaticTheory.seq_loc_inf_def;

val res = cml_trans $ panStaticTheory.last_to_str_def;
val res = cml_trans $ panStaticTheory.next_is_reachable_def;
val res = cml_trans $ panStaticTheory.next_now_unreachable_def;
val res = cml_trans $ panStaticTheory.reached_warnable_def;
val res = cml_trans $ panStaticTheory.branch_last_stmt_def;
val res = cml_trans $ panStaticTheory.seq_last_stmt_def;

val res = cml_trans $ panStaticTheory.get_scope_desc_def;
val res = cml_trans $ panStaticTheory.get_scope_msg_def;
val res = cml_trans $ panStaticTheory.get_redec_msg_def;
val res = cml_trans $ panStaticTheory.get_memop_msg_def;
val res = cml_trans $ panStaticTheory.get_oparg_msg_def;
val res = cml_trans $ panStaticTheory.get_unreach_msg_def;
val res = cml_trans $ panStaticTheory.get_rogue_msg_def;
val res = cml_trans $ panStaticTheory.get_non_word_msg_def;
val res = cml_trans $ panStaticTheory.get_shape_mismatch_msg_def;
val res = cml_trans $ panStaticTheory.get_inline_ignore_msg_def;
val res = cml_trans $ panStaticTheory.get_implementation_err_msg_def;

val res = cml_trans $ panStaticTheory.first_repeat_def;
val res = cml_trans $ panStaticTheory.binop_to_str_def;
val res = cml_trans $ panStaticTheory.panop_to_str_def;
val res = cml_trans $ panStaticTheory.primop_to_str_def;
val res = cml_trans $ panStaticTheory.sh_bd_to_str_def;

val res = cml_trans $ panStaticTheory.primitive_idents_def;
val res = cml_trans $ panStaticTheory.add_primitive_hint_def;

val res = cml_trans $ panStaticTheory.check_fun_name_def;
val res = cml_trans $ panStaticTheory.check_global_var_def;
val res = cml_trans $ panStaticTheory.check_local_var_def;
val res = cml_trans $ panStaticTheory.check_redec_var_def;
val res = cml_trans $ panStaticTheory.check_exn_name_def;
val res = cml_trans $ panStaticTheory.check_export_params_def;
val res = cml_trans $ panStaticTheory.check_operands_def;
val res = cml_trans $ panStaticTheory.check_primitive_args_def;
val res = cml_trans $ panStaticTheory.check_func_args_def;
val res = cml_trans $ panStaticTheory.check_struct_fields_def;
val res = cml_trans $ panStaticTheory.check_shape_def;
val res = cml_trans $ panStaticTheory.check_id_shapes_def;

val res = cml_trans $ panStaticTheory.static_check_exp_def;
val res = cml_trans $ panStaticTheory.static_check_prog_def;
val res = cml_trans $ panStaticTheory.static_check_progs_def;
val res = cml_trans $ panStaticTheory.static_check_decls_def;
val res = cml_trans $ INST_TYPE[alpha|->``:staterr``] $
  panStaticTheory.static_check_names_def;
val res = cml_trans $ panStaticTheory.static_check_def;

val _ = res |> hyp |> null orelse
        failwith ("Unproved precondition in the translation of " ^
                  "panStaticTheory.static_check_def.");

val r = pan_passesTheory.pan_to_target_all_def
          |> REWRITE_RULE [NULL_EQ] |> cml_trans;

val r = pan_passesTheory.opsize_to_display_def |> cml_trans;
val r = pan_passesTheory.insert_es_def |> cml_trans;
val r = pan_passesTheory.varkind_to_str_def |> cml_trans;
val r = pan_passesTheory.primop_to_display_def |> cml_trans;
val r = pan_passesTheory.pan_exp_to_display_def |> cml_trans;
val r = pan_passesTheory.crep_exp_to_display_def |> cml_trans;
val r = pan_passesTheory.loop_exp_to_display_def |> cml_trans;

val r = pan_passesTheory.dest_annot_def |> cml_trans;
val r = pan_passesTheory.pan_seqs_def |> cml_trans;
val r = pan_passesTheory.crep_seqs_def |> cml_trans;
val r = pan_passesTheory.loop_seqs_def |> cml_trans;
val r = pan_passesTheory.pan_prog_to_display_def |> cml_trans;
val r = pan_passesTheory.crep_prog_to_display_def |> cml_trans;
val r = pan_passesTheory.loop_prog_to_display_def |> cml_trans;
val r = pan_passesTheory.pan_fun_to_display_def |> cml_trans;
val r = pan_passesTheory.crep_fun_to_display_def |> cml_trans;
val r = pan_passesTheory.loop_fun_to_display_def |> cml_trans;
val r = pan_passesTheory.pan_to_strs_def |> cml_auto_trans;
val r = pan_passesTheory.crep_to_strs_def |> cml_auto_trans;
val r = pan_passesTheory.loop_to_strs_def |> cml_auto_trans;
val r = pan_passesTheory.any_pan_prog_pp_def |> cml_trans;
val r = pan_passesTheory.any_pan_prog_lang_def |> cml_auto_trans;
val r = pan_passesTheory.pan_keep_pass_def
          |> REWRITE_RULE [MEMBER_INTRO] |> cml_auto_trans;
val r = pan_passesTheory.pan_explore_pp_def |> cml_trans;
val r = pan_passesTheory.pan_compile_tap_def |> cml_trans;

val _ = r |> hyp |> null orelse
        failwith ("Unproved precondition in the translation of " ^
                  "pan_passesTheory.pan_compile_tap_def.");

val _ = ml_translatorLib.ml_prog_update (ml_progLib.close_module NONE);
