(*
  Translation of the functions that display intermediate programs.
*)
Theory presLang_cv[no_sig_docs]
Ancestors
  cv_std basis_cv source_cv backend backend_asm namespace_cv
  backend_types_cv
Libs
  preamble cv_transLib

val _ = cv_memLib.use_long_names := true;

Theorem list_mem[local,cv_inline] = listTheory.MEM;

val _ = cv_trans_pre "" jsonLangTheory.num_to_hex_digit_def;

Theorem jsonLang_num_to_hex_digit_pre[cv_pre]:
  ∀n. jsonLang_num_to_hex_digit_pre n
Proof
  rw[fetch "-" "jsonLang_num_to_hex_digit_pre_cases"]
QED

val pre = cv_trans_pre_rec "" presLangTheory.num_to_hex_def
  (WF_REL_TAC ‘measure cv_size’
   \\ cv_termination_tac
   \\ Cases_on`cv_n`
   \\ gvs[cvTheory.cv_div_def,cvTheory.c2b_def]
   \\ intLib.ARITH_TAC);

Theorem presLang_num_to_hex_pre[cv_pre]:
  ∀n. presLang_num_to_hex_pre n
Proof
  completeInduct_on`n`>>
  rw[Once pre]
QED

val _ = cv_auto_trans presLangTheory.ast_t_to_display_def;

val _ = cv_auto_trans presLangTheory.pat_to_display_def;

val pre = cv_auto_trans_pre "" presLangTheory.exp_to_display_def;

Theorem presLang_exp_to_display_pre[cv_pre]:
  (∀c. presLang_exp_to_display_pre c) ∧
  (∀v. presLang_exp_to_display_list_pre v) ∧
  (∀v. presLang_pat_exp_to_display_list_pre v) ∧
  (∀v. presLang_fun_to_display_list_pre v)
Proof
  ho_match_mp_tac presLangTheory.exp_to_display_ind>>
  rw[] \\ simp[Once pre]
QED

val _ = cv_auto_trans presLangTheory.source_to_display_dec_def;

val _ = cv_auto_trans presLangTheory.flat_pat_to_display_def;

val pre = cv_auto_trans_pre "" presLangTheory.flat_to_display_def;

Theorem presLang_flat_to_display_pre[cv_pre]:
  (∀v. presLang_flat_to_display_pre v) ∧
  (∀v. presLang_flat_to_display_list_pre v) ∧
  (∀v. presLang_pat_flat_to_display_list_pre v) ∧
  (∀v. presLang_fun_flat_to_display_list_pre v)
Proof
  ho_match_mp_tac presLangTheory.flat_to_display_ind >>
  rw[] \\ simp[Once pre]
QED

val _ = cv_auto_trans displayLangTheory.display_to_str_tree_def;

val pre = cv_trans_pre_rec "" presLangTheory.num_to_varn_aux_def
  (WF_REL_TAC ‘measure cv_size’
   \\ cv_termination_tac
   \\ Cases_on`cv_n`
   \\ gvs[cvTheory.cv_div_def,cvTheory.c2b_def]
   \\ intLib.ARITH_TAC);

Theorem presLang_num_to_varn_aux_pre[cv_pre]:
  ∀n. presLang_num_to_varn_aux_pre n
Proof
  completeInduct_on`n`>>
  rw[Once pre]
  >- (
    first_x_assum match_mp_tac>>
    intLib.ARITH_TAC)>>
  intLib.ARITH_TAC
QED

val _ = cv_auto_trans presLangTheory.num_to_varn_def;

val pre = cv_trans_pre_rec "" presLangTheory.num_to_varn_list_def
  (WF_REL_TAC ‘measure (cv_size o SND)’
   \\ cv_termination_tac
   \\ Cases_on`cv_n`
   \\ gvs[cvTheory.cv_div_def,cvTheory.c2b_def]);

Theorem presLang_num_to_varn_list_pre[cv_pre]:
  ∀ls n. presLang_num_to_varn_list_pre ls n
Proof
  completeInduct_on`n`>>
  rw[Once pre]
QED

val _ = cv_auto_trans presLangTheory.const_to_display_def;

val pre = cv_auto_trans_pre "" (presLangTheory.clos_to_display_def |> measure_args [2,2,3,4]);

Theorem presLang_clos_to_display_pre[cv_pre]:
  (∀ns h v. presLang_clos_to_display_pre ns h v) ∧
  (∀ns h v. presLang_clos_to_display_list_pre ns h v) ∧
  (∀ns h i v. presLang_clos_to_display_lets_pre ns h i v) ∧
  (∀ns h i len v. presLang_clos_to_display_letrecs_pre ns h i len v)
Proof
  ho_match_mp_tac presLangTheory.clos_to_display_ind \\
  rw[] \\ simp[Once pre]
QED

val pre = cv_auto_trans_pre "" (presLangTheory.bvl_to_display_def |> measure_args [2,2,3]);

Theorem presLang_bvl_to_display_pre[cv_pre]:
  (∀ns h v. presLang_bvl_to_display_pre ns h v) ∧
  (∀ns h v. presLang_bvl_to_display_list_pre ns h v) ∧
  (∀ns h i v. presLang_bvl_to_display_lets_pre ns h i v)
Proof
  ho_match_mp_tac presLangTheory.bvl_to_display_ind \\
  rw[] \\ simp[Once pre]
QED

val pre = cv_auto_trans_pre "" (presLangTheory.bvi_to_display_def |> measure_args [2,2,3]);

Theorem presLang_bvi_to_display_pre[cv_pre]:
  (∀ns h v. presLang_bvi_to_display_pre ns h v) ∧
  (∀ns h v. presLang_bvi_to_display_list_pre ns h v) ∧
  (∀ns h i v. presLang_bvi_to_display_lets_pre ns h i v)
Proof
  ho_match_mp_tac presLangTheory.bvi_to_display_ind \\
  rw[] \\ simp[Once pre]
QED

val _ = cv_auto_trans (presLangTheory.data_prog_to_display_def |> measure_args [0,0]);

val _ = cv_auto_trans presLangTheory.word_exp_to_display_def;

val pre = cv_auto_trans_pre "" presLangTheory.word_prog_to_display_def;

Theorem presLang_word_prog_to_display_pre[cv_pre]:
  (∀k ns v. presLang_word_prog_to_display_pre k ns v) ∧
  (∀k ns v. presLang_word_prog_to_display_list_pre k ns v) ∧
  (∀k ns v. presLang_word_prog_to_display_ret_pre k ns v) ∧
  (∀k ns v. presLang_word_prog_to_display_handler_pre k ns v)
Proof
  ho_match_mp_tac presLangTheory.word_prog_to_display_ind \\
  rw[] \\ simp[Once pre]
QED

val pre = cv_auto_trans_pre "" presLangTheory.stack_prog_to_display_def;

Theorem presLang_stack_prog_to_display_pre[cv_pre]:
  (∀k ns v. presLang_stack_prog_to_display_pre k ns v) ∧
  (∀k ns v. presLang_stack_prog_to_display_list_pre k ns v)
Proof
  ho_match_mp_tac presLangTheory.stack_prog_to_display_ind \\
  rw[] \\ simp[Once pre]
QED

val _ = cv_auto_trans backend_passesTheory.explore_pp_def;
