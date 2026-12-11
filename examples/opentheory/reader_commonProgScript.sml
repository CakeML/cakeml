(*
  There are two 'frontends' to the OpenTheory reader. This theory contains
  translations of the functions which are used by both versions so that we
  do not translate more than once.
*)
Theory reader_commonProg
Ancestors
  ml_monadBase cfMonad holKernel holKernelProof
  ml_hol_kernel_funsProg ml_hol_kernelProg reader readerProof
  reader_init pretty
Libs
  preamble basis ml_monad_translator_interfaceLib cfMonadLib

val _ = temp_delsimps ["NORMEQ_CONV"]
val _ = temp_delsimps ["lift_disj_eq", "lift_imp_disj"]

val _ = m_translation_extends "ml_hol_kernelProg"

val _ = use_full_type_names := true;

(* ------------------------------------------------------------------------- *)
(* Translate prettyTheory                                                    *)
(* ------------------------------------------------------------------------- *)

(* printer functions *)

val r = translate newline_def;
val r = translate breakdist_def;
val r = translate REPLICATE;
val r = translate (blanks_def |> REWRITE_RULE [GSYM sub_check_def]);
val r = translate SmartAppend_def;
val r = translate_no_ind (print_list_def |> REWRITE_RULE [GSYM sub_check_def]);

Theorem print_list_ind[local]:
  print_list_ind
Proof
  once_rewrite_tac [fetch "-" "print_list_ind_def"]
  \\ rpt gen_tac
  \\ rpt (disch_then strip_assume_tac)
  \\ match_mp_tac prettyTheory.print_list_ind
  \\ rpt strip_tac
  \\ last_x_assum match_mp_tac
  \\ rpt strip_tac
  \\ gvs [FORALL_PROD,sub_check_def]
QED

val _ = print_list_ind |> update_precondition;

val r = translate pr_def;
val r = translate tlength_def;
val r = translate mk_blo_def;
val r = translate mk_str_def;
val r = translate mk_brk_def;
val r = translate pp_margin_def;

(* type printer *)

val r = translate pp_tyop_aux_def;
val r = translate pp_with_sep_def;
val r = translate pp_type_def;

(* term printer *)

val r = translate fixity_of_def;
val r = translate name_of_def;
val r = translate is_binop_PMATCH;
val r = translate is_binder_PMATCH;
val r = translate is_cond_PMATCH;
val r = translate is_neg_PMATCH;
val r = translate collect_vars_PMATCH;
val r = translate dest_binary_PMATCH;
val r = translate dest_binder_PMATCH;
val r = translate pp_paren_blk_def;
val r = translate pp_seq_def;
val r = translate interleave_def;
val r = translate pp_term_def;

Theorem pp_term_side[local]:
  ∀x y. pp_term_side x y
Proof
  recInduct pp_term_ind \\ rw []
  \\ rw [Once (fetch "-" "pp_term_side_def")]
  \\ TRY strip_tac \\ rw []
  \\ fs [is_binop_def, is_binder_def, is_cond_def]
QED

val _ = update_precondition pp_term_side;

(* theorem printer *)

val r = translate pp_thm_def;

val r = translate term2str_applist_def;
val r = translate thm2str_applist_def;

(* ------------------------------------------------------------------------- *)
(* Translate readerTheory                                                    *)
(* ------------------------------------------------------------------------- *)

val r = translate init_state_def;
val r = translate mk_BN_def;
val r = translate mk_BS_def;
val r = translate insert_def;
val r = translate delete_def;
val r = translate lookup_def;
val r = translate push_def;
val r = translate insert_dict_def;
val r = translate delete_dict_def;
val r = translate first_def;
val r = translate stringTheory.isDigit_def;

(* TODO This could be done in the Kernel module *)

val _ = (use_mem_intro := true);
val _ = translate rev_assocd_def
Theorem tymatch_ind =
  REWRITE_RULE [GSYM rev_assocd_thm] holSyntaxExtraTheory.tymatch_ind
val _ = add_preferred_thy"-";
val r = holSyntaxExtraTheory.tymatch_def
        |> REWRITE_RULE [GSYM rev_assocd_thm]
        |> translate;
val _ = (use_mem_intro := false);
val r = translate OPTION_MAP_DEF;
val r = translate FOLDL;
val r = translate holSyntaxExtraTheory.match_type_def;

val r = m_translate find_axiom_def;

Theorem find_axiom_side:
  EVERY welltyped (FST x) ∧ welltyped (SND x) ⇒ find_axiom_side st x
Proof
  once_rewrite_tac [fetch "-" "find_axiom_side_def"]
  >> rw [aconv_1_side_def]
  >> match_mp_tac raconv_side
  >> gvs [EVERY_MEM]
QED
val _ = update_precondition find_axiom_side

val r = m_translate getNum_PMATCH;
val r = m_translate getName_PMATCH;
val r = m_translate getList_PMATCH;
val r = m_translate getTypeOp_PMATCH;
val r = m_translate getType_PMATCH;
val r = m_translate getConst_PMATCH;
val r = m_translate getVar_PMATCH;
val r = m_translate getTerm_PMATCH;
val r = m_translate getThm_PMATCH;
val r = m_translate pop_def;
val r = m_translate peek_def;
val r = m_translate getPair_PMATCH;
val r = m_translate getNvs_def;
val r = m_translate getCns_def;
val r = m_translate getTys_def;
val r = m_translate getTms_def;
val r = m_translate BETA_CONV_def;

Theorem beta_conv_side:
  STATE defs st ∧ TERM defs x ⇒ beta_conv_side st x
Proof
  rw [fetch "-" "beta_conv_side_def"]
  \\ match_mp_tac inst_side
  \\ drule_all BETA_thm \\ rw []
  \\ Cases_on ‘x’ \\ gvs [dest_comb_def, raise_Failure_def, st_ex_return_def]
  \\ rename [‘dest_abs f st’]
  \\ Cases_on ‘f’ \\ gvs [dest_abs_def, raise_Failure_def, st_ex_return_def]
  \\ drule TERM_Comb \\ strip_tac
  \\ drule TERM_Abs \\ strip_tac
  \\ rename [‘mk_comb (Abs v b, v) st’]
  \\ Cases_on ‘mk_comb (Abs v b, v) st’ \\ gvs []
  \\ drule_all mk_comb_thm \\ rw []
  \\ qmatch_asmsub_abbrev_tac ‘FST (BETA tm s0)’
  \\ Cases_on ‘BETA tm s0’ \\ gvs []
  \\ drule_all BETA_thm \\ rw []
  \\ irule THM_sequent_ok_syn \\ metis_tac []
QED
val _ = update_precondition beta_conv_side;

(* stack and dictionary dumping *)
val r = translate commas_def;
val r = translate listof_def;
val r = translate obj_t_def;
val r = translate sptreeTheory.lrnext_def;
val r = translate foldi_def;
val r = translate toAList_def;
val r = translate obj2str_applist_def;
val r = translate st2str_applist_def;

val r = m_translate holKernelTheory.map_def;
val r = m_translate readLine_def;

(* The reader's stack and object accessors leave the kernel state unchanged. *)

Theorem get_st[local]:
  (∀r s'. getName obj s = (r, s') ⇒ s' = s) ∧
  (∀r s'. getType obj s = (r, s') ⇒ s' = s) ∧
  (∀r s'. getList obj s = (r, s') ⇒ s' = s) ∧
  (∀r s'. getTerm obj s = (r, s') ⇒ s' = s) ∧
  (∀r s'. getThm obj s = (r, s') ⇒ s' = s)
Proof
  Cases_on ‘obj’
  \\ rw [getName_def, getType_def, getList_def, getTerm_def, getThm_def,
         raise_Failure_def, st_ex_return_def]
  \\ gvs []
QED

Theorem getPair_st[local]:
  ∀obj s r s'. getPair obj s = (r, s') ⇒ s' = s
Proof
  ho_match_mp_tac getPair_ind
  \\ rw [getPair_def, raise_Failure_def, st_ex_return_def]
QED

Theorem map_getTys_st[local]:
  ∀xs s r s'. map getTys xs s = (r, s') ⇒ s' = s
Proof
  Induct
  \\ simp [Once holKernelTheory.map_def, getTys_def, st_ex_bind_def,
           st_ex_return_def, UNCURRY, AllCaseEqs()]
  \\ rw [] \\ imp_res_tac getPair_st \\ imp_res_tac get_st \\ res_tac \\ gvs []
QED

Theorem reader_SND[local,simp]:
  SND (pop l s) = s ∧ SND (getList obj s) = s ∧ SND (getTerm obj s) = s ∧
  SND (getThm obj s) = s ∧ SND (getPair obj s) = s ∧
  SND (map getTys xs s) = s
Proof
  rpt conj_tac
  >- (rw [pop_def, raise_Failure_def, st_ex_return_def] \\ CASE_TAC \\ simp [])
  \\ metis_tac [PAIR, get_st, getPair_st, map_getTys_st]
QED

(* The same facts as in readerProofTheory, for the FST-style hypotheses that
   the translator's side conditions produce. *)

Theorem pop_FST[local]:
  FST (pop l s) = M_success (a, l') ⇒
  READER_STATE defs l ⇒
    OBJ defs a ∧ READER_STATE defs l'
Proof
  Cases_on ‘pop l s’ \\ rpt strip_tac \\ gvs []
  \\ drule_all pop_thm \\ rw []
QED

Theorem getThm_FST[local]:
  FST (getThm obj s) = M_success th ⇒ OBJ defs obj ⇒ THM defs th
Proof
  Cases_on ‘getThm obj s’ \\ rpt strip_tac \\ gvs []
  \\ drule_all getThm_thm \\ rw []
QED

Theorem getTerm_FST[local]:
  FST (getTerm obj s) = M_success tm ⇒ OBJ defs obj ⇒ TERM defs tm
Proof
  Cases_on ‘getTerm obj s’ \\ rpt strip_tac \\ gvs []
  \\ drule_all getTerm_thm \\ rw []
QED

Theorem getList_FST[local]:
  FST (getList obj s) = M_success ls ⇒ OBJ defs obj ⇒ EVERY (OBJ defs) ls
Proof
  Cases_on ‘getList obj s’ \\ rpt strip_tac \\ gvs []
  \\ drule_all getList_thm \\ rw []
QED

Theorem getPair_FST[local]:
  FST (getPair obj s) = M_success (a, b) ⇒ OBJ defs obj ⇒
    OBJ defs a ∧ OBJ defs b
Proof
  Cases_on ‘getPair obj s’ \\ rpt strip_tac \\ gvs []
  \\ drule_all getPair_thm \\ rw []
QED

Theorem map_getTerm_FST[local]:
  FST (map getTerm xs s) = M_success tms ⇒ EVERY (OBJ defs) xs ⇒
    EVERY (TERM defs) tms
Proof
  Cases_on ‘map getTerm xs s’ \\ rpt strip_tac \\ gvs []
  \\ drule_all map_getTerm_thm \\ rw []
QED

Theorem map_getTys_FST[local]:
  FST (map getTys xs s) = M_success tys ⇒ STATE defs s ⇒
  EVERY (OBJ defs) xs ⇒
    EVERY (λ(ty1,ty2). TYPE defs ty1 ∧ TYPE defs ty2) tys
Proof
  Cases_on ‘map getTys xs s’ \\ rpt strip_tac \\ gvs []
  \\ drule_all map_getTys_thm \\ rw []
QED

Theorem INST_TYPE_FST[local]:
  FST (case INST_TYPE theta th s of
         (M_success y,st') => (M_success y,st')
       | (M_failure (Failure e1),st') => (M_failure (Failure e1),st')
       | (M_failure (Clash v),st') =>
           (M_failure (Failure «the impossible»),st')) = M_success th' ⇒
  STATE defs s ⇒ THM defs th ⇒
  EVERY (λ(t1,t2). TYPE defs t1 ∧ TYPE defs t2) theta ⇒
    THM defs th'
Proof
  Cases_on ‘INST_TYPE theta th s’ \\ rpt strip_tac
  \\ drule_all INST_TYPE_thm \\ rw [] \\ gvs []
QED

Theorem TERM_welltyped[local]:
  TERM defs tm ⇒ welltyped tm
Proof
  rw [TERM_def] \\ metis_tac [holSyntaxExtraTheory.term_ok_welltyped]
QED

(* Forward reasoning with the first of lemmas whose antecedents all hold. *)
fun fwd_tac lemmas th =
  FIRST (map (fn l => fn g =>
    drule_all_then strip_assume_tac (MATCH_MP l th) g) lemmas);

Theorem readline_side[local]:
  ∀st1 l s. STATE defs st1 ∧ READER_STATE defs l ⇒ readline_side st1 l s
Proof
  rw [fetch "-" "readline_side_def"] \\ gvs []
  \\ TRY intLib.COOPER_TAC
  \\ rpt (first_x_assum (fwd_tac
       [pop_FST, getThm_FST, getTerm_FST, getList_FST, getPair_FST,
        map_getTerm_FST, map_getTys_FST, INST_TYPE_FST]))
  \\ TRY (match_mp_tac find_axiom_side
           \\ gvs [EVERY_MEM] \\ metis_tac [TERM_welltyped])
  \\ TRY (match_mp_tac beta_conv_side \\ metis_tac [])
  \\ TRY (FIRST (map match_mp_tac
            [inst_side, eq_mp_side, trans_side, inst_type_side,
             alpha_thm_side]))
  \\ irule THM_sequent_ok_syn \\ metis_tac []
QED

val _ = update_precondition readline_side;

Theorem readline_spec = mk_app_of_ArrowP (theorem "readline_v_thm");

val r = translate unescape_PMATCH;
val r = translate unescape_ml_def;
val r = translate fix_fun_typ_def;
val r = translate current_line_def;
val r = translate lines_read_def;
val r = translate next_line_def;
val r = translate line_Fail_def;
val r = translate strh_aux_def;

val r = translate strh_def;
val r = translate (s2c_def |> REWRITE_RULE [GSYM sub_check_def]);

Theorem s2c_side[local]:
  ∀s. s2c_side s
Proof
  namedCases ["x"]
  \\ rw [fetch "-" "s2c_side_def"]
  \\ Cases_on ‘x’ \\ fs [sub_check_def]
QED
val _ = update_precondition s2c_side;

val r = translate (str_prefix_def |> REWRITE_RULE [GSYM sub_check_def]);

val r = translate tokenize_def;

val r = m_translate readLines_def;
Theorem readlines_side:
  ∀st1 l s. STATE defs st1 ∧ READER_STATE defs l ⇒ readlines_side st1 l s
Proof
  qsuff_tac ‘∀s defs st1 l.
               STATE defs st1 ∧ READER_STATE defs l ⇒ readlines_side st1 l s’
  >- metis_tac []
  \\ Induct
  \\ rw [Once (fetch "-" "readlines_side_def")]
  >- (irule readline_side \\ metis_tac [])
  \\ Cases_on ‘readLine l h st1’
  \\ drule_all readLine_thm \\ strip_tac
  \\ gvs [handle_Failure_def]
  \\ Cases_on ‘q’ \\ gvs [raise_Failure_def]
  >- (first_x_assum irule \\ qexists ‘ds ++ defs’ \\ simp [next_line_thm])
  \\ Cases_on ‘b’ \\ gvs []
QED

Theorem readLines_spec = mk_app_of_ArrowP (theorem "readlines_v_thm");

(* ------------------------------------------------------------------------- *)
(* Translate reader_initTheory                                               *)
(* ------------------------------------------------------------------------- *)

val r = m_translate mk_true_def;
val r = m_translate mk_univ_def;
val r = m_translate mk_forall_def;
val r = m_translate mk_eta_ax_def;
val r = translate select_const_def;
val r = m_translate mk_conj_const_def;
val r = m_translate mk_conj_def;
val r = m_translate mk_imp_const_def;
val r = m_translate mk_imp_def;
val r = m_translate mk_select_ax_def;
val r = m_translate mk_ex_def;
val r = m_translate mk_exists_def;
val r = m_translate mk_surj_def;
val r = m_translate mk_inj_def;
val r = m_translate mk_false_def;
val r = m_translate mk_neg_const_def;
val r = m_translate mk_neg_def;
val r = m_translate mk_infinity_ax_def;
val r = translate select_sym_def;
val r = translate ind_type_def;
val r = m_translate init_reader_def;

Theorem init_reader_spec = mk_app_of_ArrowP (theorem "init_reader_v_thm");

val r = translate pp_namepair_def;
val r = translate pp_update_def;
val r = translate upd2str_applist_def;

val r = translate msg_success_def;
val r = translate msg_usage_def;
val r = translate msg_bad_name_def;

(* ------------------------------------------------------------------------- *)
(* Things needed by whole_prog_spec                                          *)
(* ------------------------------------------------------------------------- *)

val st = get_state (get_ml_prog_state ())
val refs = EVAL ``(^st).refs`` |> concl |> rhs |> listSyntax.strip_append
  |> List.concat o map (fn t =>
       map (fn x => listSyntax.mk_list ([x], type_of x))
         (fst (listSyntax.dest_list t)) handle HOL_ERR _ => [t]);
val t = `` init_type_constants_v``;
fun prior_length t = let
    val refv_t = mk_Refv t
    val n = index (can (find_term (term_eq refv_t))) refs
    val xs = List.take (refs, n)
    val ns = mapfilter (length o fst o listSyntax.dest_list) xs
    val ys = filter (not o can (listSyntax.dest_list)) xs
  in if null ys then numSyntax.term_of_int (sum ns) else
       numSyntax.mk_plus (numSyntax.term_of_int (sum ns),
                          listSyntax.mk_length (listSyntax.list_mk_append ys))
  end

Theorem HOL_STORE_init_precond:
   HOL_STORE init_refs
   {Mem (^(prior_length ``init_type_constants_v``))
        (Refv init_type_constants_v);
    Mem (^(prior_length ``init_term_constants_v``))
        (Refv init_term_constants_v);
    Mem (^(prior_length ``init_axioms_v``))
        (Refv init_axioms_v);
    Mem (^(prior_length ``init_context_v``))
        (Refv init_context_v)}
Proof
  rw[HOL_STORE_def,ml_monad_translatorBaseTheory.REF_REL_def,init_refs_def]
  \\ rw[STAR_def,SEP_EXISTS_THM]
  \\ qmatch_goalsub_abbrev_tac`Mem 2 v1`
  \\ qmatch_goalsub_abbrev_tac`Mem 3 v2`
  \\ qmatch_goalsub_abbrev_tac`Mem 4 v3`
  \\ qmatch_goalsub_abbrev_tac`Mem 5 v4`
  \\ qexists_tac`{Mem 2 v1;Mem 3 v2;Mem 4 v3}`
  \\ qexists_tac`{Mem 5 v4}`
  \\ conj_tac >- SPLIT_TAC
  \\ reverse conj_tac
  >- (
    rw[REF_def,SEP_EXISTS_THM,the_context_def,cond_STAR,
       ml_monad_translatorBaseTheory.CELL_HPROP_SAT_EQ,ADD1]
    \\ rw[cond_def]
    \\ qexists_tac`init_context_v`
    \\ simp[init_context_v_thm]
    \\ unabbrev_all_tac
    \\ SPLIT_TAC )
  \\ qexists_tac`{Mem 2 v1;Mem 3 v2}`
  \\ qexists_tac`{Mem 4 v3}`
  \\ conj_tac >- SPLIT_TAC
  \\ reverse conj_tac
  >- (
    rw[REF_def,SEP_EXISTS_THM,the_axioms_def,cond_STAR,
       ml_monad_translatorBaseTheory.CELL_HPROP_SAT_EQ,ADD1]
    \\ rw[cond_def]
    \\ qexists_tac`init_axioms_v`
    \\ simp[init_axioms_v_thm]
    \\ unabbrev_all_tac
    \\ SPLIT_TAC )
  \\ qexists_tac`{Mem 2 v1}`
  \\ qexists_tac`{Mem 3 v2}`
  \\ conj_tac >- SPLIT_TAC
  \\ reverse conj_tac
  >- (
    rw[REF_def,SEP_EXISTS_THM,the_term_constants_def,cond_STAR,
       ml_monad_translatorBaseTheory.CELL_HPROP_SAT_EQ,ADD1]
    \\ rw[cond_def]
    \\ qexists_tac`init_term_constants_v`
    \\ simp[init_term_constants_v_thm]
    \\ unabbrev_all_tac
    \\ SPLIT_TAC ) \\
  rw[REF_def,SEP_EXISTS_THM,the_type_constants_def,cond_STAR,
     ml_monad_translatorBaseTheory.CELL_HPROP_SAT_EQ,ADD1]
  \\ rw[cond_def]
  \\ qexists_tac`init_type_constants_v`
  \\ simp[init_type_constants_v_thm]
  \\ unabbrev_all_tac
  \\ SPLIT_TAC
QED

(* ------------------------------------------------------------------------- *)
(* Generate app theorem for 'context'.                                       *)
(* Should really be in ml_hol_kernelProgTheory.                              *)
(* ------------------------------------------------------------------------- *)

Theorem context_spec =
  mk_app_of_ArrowP (fetch "ml_hol_kernelProg" "context_v_thm");
