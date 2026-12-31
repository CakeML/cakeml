(*
  Translate non-target-specific backend functions to cv equations.
*)
Theory backend_cv[no_sig_docs]
Libs
  preamble cv_transLib
Ancestors
  mllist mergesort cv_std backend backend_types_cv export unify_cv
  infer_cv basis_cv backend_asm

val _ = cv_memLib.use_long_names := true;

(* Deduplicate constructor uses within a scope, retaining local-open boundaries.
   An open is checked even when its body contains no constructor uses. *)
Datatype:
  con_check = ConCheck ((mlstring, mlstring) id) num
            | OpenCheck (mlstring list) (con_check list)
End

Definition collect_conses_def:
  (collect_conses p (Raise e) = collect_conses p e) ∧
  (collect_conses p (Handle e pes) =
     collect_conses_list2 (collect_conses p e) pes) ∧
  (collect_conses p (Mat e pes) =
     collect_conses_list2 (collect_conses p e) pes) ∧
  (collect_conses p (ast$Lit l) = p) ∧
  (collect_conses p (Con cn es) =
     case cn of
     | NONE => collect_conses_list p es
     | SOME c =>
         let x = ConCheck c (LENGTH es) in
           collect_conses_list (if MEM x p then p else x::p) es) ∧
  (collect_conses p (Var v) = p) ∧
  (collect_conses p (Fun x e) = collect_conses p e) ∧
  (collect_conses p (App op es) = collect_conses_list p es) ∧
  (collect_conses p (Log lop e1 e2) =
     collect_conses (collect_conses p e2) e1) ∧
  (collect_conses p (If e1 e2 e3) =
     collect_conses (collect_conses (collect_conses p e3) e2) e1) ∧
  (collect_conses p (Let x e1 e2) =
     collect_conses (collect_conses p e2) e1) ∧
  (collect_conses p (Tannot e a) = collect_conses p e) ∧
  (collect_conses p (Lannot e a) = collect_conses p e) ∧
  (collect_conses p (Assert e sa) = collect_conses p e) ∧
  (collect_conses p (Open path e) = OpenCheck path (collect_conses [] e)::p) ∧
  (collect_conses p (Letrec funs e) =
     collect_conses_list3 (collect_conses p e) funs) ∧
  (collect_conses_list p [] = p) ∧
  (collect_conses_list p (e::es) =
     collect_conses_list (collect_conses p e) es) ∧
  (collect_conses_list2 p [] = p) ∧
  (collect_conses_list2 p ((v,e)::es) =
     collect_conses_list2 (collect_conses p e) es) ∧
  (collect_conses_list3 p [] = p) ∧
  (collect_conses_list3 p ((v,x,e)::es) =
     collect_conses_list3 (collect_conses p e) es)
Termination
  WF_REL_TAC ‘measure $ λx. case x of
                | INL (p,e) => exp_size e
                | INR (INL (p,e)) => list_size exp_size e
                | INR (INR (INL (p,e))) => list_size (exp_size o SND) e
                | INR (INR (INR (p,e))) => list_size (exp_size o SND o SND) e’
  \\ gvs []
  \\ rw[list_size_pair_size_MAP_FST_SND]
End

val pre = cv_trans_pre "" $ measure_args [1,1,1,1] collect_conses_def;

Theorem collect_conses_pre[cv_pre]:
  (∀p v. collect_conses_pre p v) ∧
  (∀p v. collect_conses_list_pre p v) ∧
  (∀p v. collect_conses_list2_pre p v) ∧
  (∀p v. collect_conses_list3_pre p v)
Proof
  ho_match_mp_tac collect_conses_ind \\ rpt strip_tac
  \\ once_rewrite_tac [pre] \\ simp []
QED

Definition do_con_checks_def:
  do_con_checks cenv [] = T ∧
  do_con_checks cenv (ConCheck c n::rest) =
    (do_con_check cenv (SOME c) n ∧ do_con_checks cenv rest) ∧
  do_con_checks cenv (OpenCheck path checks::rest) =
    ((case nsOpen path cenv of
      | NONE => F
      | SOME opened => do_con_checks (nsAppend opened cenv) checks) ∧
     do_con_checks cenv rest)
End

val _ = cv_auto_trans semanticPrimitivesTheory.do_con_check_def;
val pre = cv_trans_pre "" do_con_checks_def;
Theorem do_con_checks_pre[cv_pre]:
  ∀cenv v. do_con_checks_pre cenv v
Proof
  ho_match_mp_tac do_con_checks_ind
  \\ rw [] \\ simp [Once pre]
QED

Theorem do_con_checks_cons:
  do_con_checks cenv (check::checks) =
  (do_con_checks cenv [check] ∧ do_con_checks cenv checks)
Proof
  Cases_on ‘check’ \\ simp [do_con_checks_def]
QED

Theorem collect_conses_acc_lemma[local]:
  (∀(p:con_check list) v q p.
     collect_conses p v = q ⇒
     set p ∪ set (collect_conses [] v) = set q) ∧
  (∀(p:con_check list) v q p.
     collect_conses_list p v = q ⇒
     set p ∪ set (collect_conses_list [] v) = set q) ∧
  (∀(p:con_check list) v q p.
     collect_conses_list2 p v = q ⇒
     set p ∪ set (collect_conses_list2 [] v) = set q) ∧
  (∀(p:con_check list) v q p.
     collect_conses_list3 p v = q ⇒
     set p ∪ set (collect_conses_list3 [] v) = set q)
Proof
  ho_match_mp_tac collect_conses_ind \\ rpt strip_tac
  \\ gvs [collect_conses_def]
  \\ rpt $ pop_assum $ mp_tac o SRULE [Once EQ_SYM_EQ]
  \\ rpt strip_tac
  >~ [‘NONE = _’] >-
   (CASE_TAC \\ gvs []
    \\ gvs [collect_conses_def] \\ rw []
    \\ rpt $ pop_assum $ mp_tac o SRULE [Once EQ_SYM_EQ]
    \\ rpt strip_tac
    \\ once_asm_rewrite_tac []
    \\ simp_tac (srw_ss()) [AC UNION_ASSOC UNION_COMM,EXTENSION]
    \\  metis_tac [])
  \\ once_asm_rewrite_tac []
  \\ once_asm_rewrite_tac []
  \\ once_asm_rewrite_tac []
  \\ simp_tac (srw_ss()) [AC UNION_ASSOC UNION_COMM]
  \\ simp [EXTENSION, DISJ_COMM]
QED

Theorem collect_conses_acc[local] =
  collect_conses_acc_lemma |> SRULE [] |> GSYM;

Theorem do_con_checks_set:
  ∀xs. do_con_checks cenv xs =
       ∀check. MEM check xs ⇒ do_con_checks cenv [check]
Proof
  Induct \\ simp [Once do_con_checks_cons, do_con_checks_def,
                  DISJ_IMP_THM, FORALL_AND_THM]
QED

Theorem do_con_checks_collect_conses_thm:
  (∀p v env_c.
     do_con_checks env_c (collect_conses p v) =
     (do_con_checks env_c p ∧ check_exp_constructors env_c v)) ∧
  (∀p v env_c.
     do_con_checks env_c (collect_conses_list p v) =
     (do_con_checks env_c p ∧ EVERY (check_exp_constructors env_c) v)) ∧
  (∀p v env_c.
     do_con_checks env_c (collect_conses_list2 p v) =
     (do_con_checks env_c p ∧ EVERY (λ(x,e). check_exp_constructors env_c e) v)) ∧
  (∀p v env_c.
     do_con_checks env_c (collect_conses_list3 p v) =
     (do_con_checks env_c p ∧ EVERY (λ(x,y,e). check_exp_constructors env_c e) v))
Proof
  ho_match_mp_tac collect_conses_ind
  \\ rw []
  \\ simp [collect_conses_def, semanticPrimitivesTheory.check_exp_constructors_def,
           do_con_checks_def, SF ETA_ss, AC CONJ_ASSOC CONJ_COMM]
  \\ Cases_on ‘cn’ \\ gvs [semanticPrimitivesTheory.do_con_check_def]
  \\ rename1 ‘MEM (ConCheck constructor_id (LENGTH arguments)) checks’
  \\ Cases_on ‘MEM (ConCheck constructor_id (LENGTH arguments)) checks’
  \\ gvs [do_con_checks_def, semanticPrimitivesTheory.do_con_check_def,
          AC CONJ_ASSOC CONJ_COMM]
  \\ ‘do_con_checks env_c checks ⇒
      do_con_checks env_c [ConCheck constructor_id (LENGTH arguments)]’ by
    metis_tac [do_con_checks_set]
  \\ fs [do_con_checks_def, semanticPrimitivesTheory.do_con_check_def]
  \\ metis_tac []
QED

Theorem to_do_con_checks_list3:
  EVERY (λ(f,n,e). check_exp_constructors env_c e) funs =
  do_con_checks env_c (collect_conses_list3 [] funs)
Proof
  simp [do_con_checks_collect_conses_thm, do_con_checks_def]
QED

Theorem to_do_con_checks:
  check_exp_constructors env_c e =
  do_con_checks env_c (collect_conses [] e)
Proof
  simp [do_con_checks_collect_conses_thm, do_con_checks_def]
QED

val _ = cv_auto_trans semanticPrimitivesTheory.build_tdefs_def;

val pre = cv_trans_pre "" (evaluate_decTheory.check_cons_dec_list_def
                          |> REWRITE_RULE [to_do_con_checks_list3]
                          |> REWRITE_RULE [to_do_con_checks]);

Theorem evaluate_dec_check_cons_dec_list_pre[cv_pre]:
  (∀env_c v. evaluate_dec_check_cons_dec_list_pre env_c v) ∧
  (∀env_c v. evaluate_dec_check_cons_dec_pre env_c v)
Proof
  ho_match_mp_tac evaluate_decTheory.check_cons_dec_list_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val _ = cv_trans (ml_progTheory.prog_syntax_ok_def
                    |> SRULE [ml_progTheory.init_env_def]);

val _ = cv_auto_trans lab_to_targetTheory.get_ffi_index_def;
val _ = cv_auto_trans lab_to_targetTheory.find_ffi_names_def;
val _ = cv_auto_trans lab_to_targetTheory.first_missing_ffi_def;
val _ = cv_auto_trans lab_to_targetTheory.assemble_error_msg_def;
val _ = cv_trans (lab_to_targetTheory.get_memop_info_def
                    |> INST_TYPE [alpha|->“:8”]);

val _ = cv_trans num_list_enc_decTheory.append_rev_def;

Theorem make_cv_term_provable[local]:
  (if n < 30 then x else y) = (if n = 0n then x else if 30 ≤ n then y else x)
Proof
  rw [] \\ gvs []
QED

val pre = cv_trans_pre "" $
  SRULE [make_cv_term_provable] num_list_enc_decTheory.num_to_chars_def;

Theorem num_list_enc_dec_num_to_chars_pre[cv_pre,local]:
  ∀n. num_list_enc_dec_num_to_chars_pre n
Proof
  completeInduct_on ‘n’ \\ simp [Once pre] \\ rw []
  \\ ‘n MOD 30 < 30’ by gs [] \\ decide_tac
QED

val _ = cv_trans num_list_enc_decTheory.rev_nums_to_chars_def;

Theorem spt_enc_def[local,cv_inline] = num_list_enc_decTheory.spt_enc_def;

Theorem num_fmap_enc_def[local,cv_inline] = num_list_enc_decTheory.num_fmap_enc_def;

Theorem cv_rep_fmap_to_sorted_alist_num_cmp[cv_rep]:
  cv_rep p c (from_fmap f_a) m ∧ from_to f_a t_a ⇒
  cv_rep p (cv_toSortedAList c)
    (from_list (from_pair cv$Num f_a)) (fmap_to_sorted_alist num_cmp m)
Proof
  rewrite_tac [cv_repTheory.cv_rep_def, from_fmap_def]
  \\ rpt strip_tac
  \\ first_x_assum drule
  \\ disch_then (rewrite_tac o single o GSYM)
  \\ drule (cv_stdTheory.cv_toSortedAList_thm |> DISCH_ALL |> GEN_ALL)
  \\ disch_then (rewrite_tac o single o GSYM)
  \\ AP_TERM_TAC
  \\ irule fmap_to_sorted_alist_unique
  \\ ‘(λx y. num_cmp x y = LESS) = $<’ by
       simp [FUN_EQ_THM, num_cmp_thm, AllCaseEqs()]
  \\ simp [TotOrd_num_cmp, MEM_toSortedAList, SORTED_toSortedAList,
           lookup_fromAList]
QED

Definition num_alist_to_fmap_def:
  num_alist_to_fmap [] = FEMPTY /\
  num_alist_to_fmap ((n:num,x)::xs) = num_alist_to_fmap xs |+ (n,x)
End

val _ = cv_trans num_alist_to_fmap_def;

Theorem alist_to_fmap_num[cv_inline]:
  alist_to_fmap = num_alist_to_fmap
Proof
  simp [FUN_EQ_THM] \\ Induct
  \\ simp [num_alist_to_fmap_def, FORALL_PROD]
QED

val _ = cv_auto_trans (num_list_enc_decTheory.num_unit_fmap_enc_def
                         |> SIMP_RULE std_ss [FUN_EQ_THM]);

val _ = cv_auto_trans backend_enc_decTheory.data_to_word_config_enc_def;
val _ = cv_auto_trans backend_enc_decTheory.word_to_word_config_enc_def;
val _ = cv_auto_trans backend_enc_decTheory.word_to_stack_config_enc_def;
val _ = cv_auto_trans backend_enc_decTheory.stack_to_lab_config_enc_def;
val _ = cv_auto_trans backend_enc_decTheory.lab_to_target_config_enc_def;
val _ = cv_auto_trans backend_enc_decTheory.presLang_tap_config_enc_def;

(* environment encoding *)

val tms = backend_enc_decTheory.source_to_flat_environment_enc_def
            |> concl |> find_terms (can (match_term “mlstring_namespace_enc _”))
            |> map rand;
val tm1 = el 1 tms;
val tm2 = el 2 tms;

fun spec_balanced_map_enc' tm suffix = let
  val name = "balanced_map_enc'" ^ suffix
  val r = “balanced_map_enc' mlstring_enc ^tm”
  val v = mk_var(name,type_of r)
  val def_tm = num_list_enc_decTheory.balanced_map_enc'_def
    |> CONJUNCTS
    |> map (ISPECL [“mlstring_enc”, tm] o Q.GENL [‘ke’, ‘e’] o SPEC_ALL)
    |> LIST_CONJ |> concl |> subst [r |-> v]
  val def = Define [ANTIQUOTE def_tm]
  val _ = cv_auto_trans def
  val c = def |> CONJUNCTS |> hd |> SPEC_ALL |> concl |> lhs |> rator
  in prove(mk_eq(r,c),
           simp [FUN_EQ_THM] \\ Induct
           \\ simp [def, num_list_enc_decTheory.balanced_map_enc'_def]) end

fun spec_mlstring_namespace_enc' tm suffix = let
  val tree = spec_balanced_map_enc' tm suffix
  val name = "mlstring_namespace_enc'" ^ suffix
  val name_list = "mlstring_namespace_enc'" ^ suffix ^ "_list"
  val r = “mlstring_namespace_enc' ^tm”
  val r_list = “mlstring_namespace_enc'_list ^tm”
  val v = mk_var(name,type_of r)
  val v_list = mk_var(name_list,type_of r_list)
  val def_tm = num_list_enc_decTheory.mlstring_namespace_enc'_def
    |> CONJUNCTS |> map (ISPEC tm o Q.GEN ‘e’ o SPEC_ALL) |> LIST_CONJ
    |> SRULE [LET_THM, num_list_enc_decTheory.balanced_map_enc_def,
              num_list_enc_decTheory.prod_enc_def, tree]
    |> concl |> subst [r |-> v, r_list |-> v_list]
  val def = Define [ANTIQUOTE def_tm]
  val _ = cv_auto_trans def
  val cs = def |> CONJUNCTS |> map (fst o strip_comb o lhs o concl o SPEC_ALL)
  val c = hd cs
  val c_list = last cs
  val goal = mk_conj(mk_eq(r,c),mk_eq(r_list,c_list))
  in prove(goal,
           simp [FUN_EQ_THM]
           \\ ho_match_mp_tac (fetch "-" (name ^ "_ind"))
           \\ simp [def, num_list_enc_decTheory.mlstring_namespace_enc'_def,
                    num_list_enc_decTheory.balanced_map_enc_def,
                    num_list_enc_decTheory.prod_enc_def, tree]) end

val _ = cv_auto_trans num_list_enc_decTheory.balanced_map_depth_def;
val _ = cv_auto_trans num_list_enc_decTheory.mlstring_namespace_depth_def;

val res1 = spec_mlstring_namespace_enc' tm1 "_1";
val res2 = spec_mlstring_namespace_enc' tm2 "_2";

val _ = cv_trans (backend_enc_decTheory.source_to_flat_environment_enc_def
                    |> SRULE [res1, res2,
                              num_list_enc_decTheory.mlstring_namespace_enc_def,
                              num_list_enc_decTheory.prod_enc_def]);

val _ = cv_auto_trans backend_enc_decTheory.source_to_flat_config_enc_def;

(* closLang const encoding *)

val const_exp = backend_enc_decTheory.closLang_const_enc'_def
                |> SRULE [SF ETA_ss, num_tree_enc_decTheory.list_enc'_def];
val const_exps = MAP |> CONJUNCTS |> map (Q.ISPEC ‘closLang_const_enc'’);

val name = "const_enc_aux"
val c = “closLang_const_enc'”
val r = mk_var(name,type_of c)
val c_list = “MAP closLang_const_enc'”
val r_list = mk_var(name ^ "_list",type_of c_list)

Definition const_enc_aux_def:
  ^(LIST_CONJ (CONJUNCTS const_exp @ const_exps |> map SPEC_ALL)
           |> concl |> subst [c|->r,c_list|->r_list])
End

val _ = cv_auto_trans const_enc_aux_def;

Theorem const_enc_aux_thm[cv_inline,local]:
  closLang_const_enc' = const_enc_aux ∧
  MAP closLang_const_enc' = const_enc_aux_list
Proof
  gvs [FUN_EQ_THM] \\ ho_match_mp_tac const_enc_aux_ind
  \\ gvs [const_enc_aux_def,backend_enc_decTheory.closLang_const_enc'_def,
          num_tree_enc_decTheory.list_enc'_def,SF ETA_ss]
QED

(* bvl_exp encoding *)

val bvl_exp = backend_enc_decTheory.bvl_exp_enc'_def
                |> SRULE [SF ETA_ss, num_tree_enc_decTheory.list_enc'_def];
val bvl_exps = MAP |> CONJUNCTS |> map (Q.ISPEC ‘bvl_exp_enc'’);

val name = "bvl_exp_enc_aux"
val c = “bvl_exp_enc'”
val r = mk_var(name,type_of c)
val c_list = “MAP bvl_exp_enc'”
val r_list = mk_var(name ^ "_list",type_of c_list)

Definition bvl_exp_enc_aux_def:
  ^(LIST_CONJ (CONJUNCTS bvl_exp @ bvl_exps |> map SPEC_ALL)
           |> concl |> subst [c|->r,c_list|->r_list])
End

val pre = cv_auto_trans_pre "" bvl_exp_enc_aux_def;

Theorem bvl_exp_enc_aux_pre[cv_pre,local]:
  (∀v. bvl_exp_enc_aux_pre v) ∧
  (∀v. bvl_exp_enc_aux_list_pre v)
Proof
  ho_match_mp_tac bvl_exp_enc_aux_ind \\ rw [] \\ simp [Once pre]
QED

Theorem bvl_exp_enc_aux_thm[cv_inline,local]:
  bvl_exp_enc' = bvl_exp_enc_aux ∧
  MAP bvl_exp_enc' = bvl_exp_enc_aux_list
Proof
  gvs [FUN_EQ_THM] \\ ho_match_mp_tac bvl_exp_enc_aux_ind
  \\ gvs [bvl_exp_enc_aux_def,backend_enc_decTheory.bvl_exp_enc'_def,
          num_tree_enc_decTheory.list_enc'_def,SF ETA_ss]
QED

(* bvi_exp encoding *)

(* the handler recurses under an option, so [option_enc'] is unfolded
   here too, unlike the blocks above. *)
val bvi_exp = backend_enc_decTheory.bvi_exp_enc'_def
                |> SRULE [SF ETA_ss, num_tree_enc_decTheory.list_enc'_def,
                          oneline num_tree_enc_decTheory.option_enc'_def];
val bvi_exps = MAP |> CONJUNCTS |> map (Q.ISPEC ‘bvi_exp_enc'’);

val name = "bvi_exp_enc_aux"
val c = “bvi_exp_enc'”
val r = mk_var(name,type_of c)
val c_list = “MAP bvi_exp_enc'”
val r_list = mk_var(name ^ "_list",type_of c_list)

Definition bvi_exp_enc_aux_def:
  ^(LIST_CONJ (CONJUNCTS bvi_exp @ bvi_exps |> map SPEC_ALL)
           |> concl |> subst [c|->r,c_list|->r_list])
End

val pre = cv_auto_trans_pre "" bvi_exp_enc_aux_def;

Theorem bvi_exp_enc_aux_pre[cv_pre,local]:
  (∀v. bvi_exp_enc_aux_pre v) ∧
  (∀v. bvi_exp_enc_aux_list_pre v)
Proof
  ho_match_mp_tac bvi_exp_enc_aux_ind \\ rw [] \\ simp [Once pre]
QED

Theorem bvi_exp_enc_aux_thm[cv_inline,local]:
  bvi_exp_enc' = bvi_exp_enc_aux ∧
  MAP bvi_exp_enc' = bvi_exp_enc_aux_list
Proof
  gvs [FUN_EQ_THM] \\ ho_match_mp_tac bvi_exp_enc_aux_ind
  \\ gvs [bvi_exp_enc_aux_def,backend_enc_decTheory.bvi_exp_enc'_def,
          num_tree_enc_decTheory.list_enc'_def,SF ETA_ss,
          oneline num_tree_enc_decTheory.option_enc'_def]
  \\ rw [] \\ every_case_tac \\ gvs []
QED

val _ = cv_auto_trans backend_enc_decTheory.bvl_to_bvi_config_enc_def;

(* closLang_exp encoding *)

val closLang_exp = backend_enc_decTheory.closLang_exp_enc'_def
                |> SRULE [SF ETA_ss, num_tree_enc_decTheory.list_enc'_def];
val closLang_exps = MAP |> CONJUNCTS |> map (Q.ISPEC ‘closLang_exp_enc'’);
val closLang_exps1 = MAP |> CONJUNCTS |> map (Q.ISPEC ‘pair_enc' num_enc' closLang_exp_enc'’);

val name = "closLang_exp_enc_aux"
val c = “closLang_exp_enc'”
val r = mk_var(name,type_of c)
val c_list = “MAP closLang_exp_enc'”
val r_list = mk_var(name ^ "_list",type_of c_list)
val c_list1 = “MAP $ pair_enc' num_enc' closLang_exp_enc'”
val r_list1 = mk_var(name ^ "_list1",type_of c_list1)

Definition closLang_exp_enc_aux_def:
  ^(CONJUNCTS closLang_exp @ closLang_exps @ closLang_exps1
    |> map (SPEC_ALL o SIMP_RULE bool_ss [FORALL_PROD,
              num_tree_enc_decTheory.pair_enc'_def]) |> LIST_CONJ
    |> concl |> subst [c|->r,c_list|->r_list,c_list1|->r_list1])
End

val pre = cv_auto_trans_pre "" closLang_exp_enc_aux_def;

Theorem closLang_exp_enc_aux_pre[cv_pre,local]:
  (∀v. closLang_exp_enc_aux_pre v) ∧
  (∀v. closLang_exp_enc_aux_list_pre v) ∧
  (∀v. closLang_exp_enc_aux_list1_pre v)
Proof
  ho_match_mp_tac closLang_exp_enc_aux_ind \\ rw [] \\ simp [Once pre]
QED

Theorem closLang_exp_enc_aux_thm[cv_inline,local]:
  closLang_exp_enc' = closLang_exp_enc_aux ∧
  MAP closLang_exp_enc' = closLang_exp_enc_aux_list ∧
  MAP (pair_enc' num_enc' closLang_exp_enc') = closLang_exp_enc_aux_list1
Proof
  gvs [FUN_EQ_THM] \\ ho_match_mp_tac closLang_exp_enc_aux_ind
  \\ gvs [closLang_exp_enc_aux_def,SF ETA_ss,
          backend_enc_decTheory.closLang_exp_enc'_def,
          num_tree_enc_decTheory.pair_enc'_def,
          num_tree_enc_decTheory.list_enc'_def]
QED

(* closLang val_approx encoding *)

val val_approx_exp = backend_enc_decTheory.clos_known_val_approx_enc'_def
                |> SRULE [SF ETA_ss, num_tree_enc_decTheory.list_enc'_def];
val val_approx_exps = MAP |> CONJUNCTS |> map (Q.ISPEC ‘clos_known_val_approx_enc'’);

val name = "val_approx_enc_aux"
val c = “clos_known_val_approx_enc'”
val r = mk_var(name,type_of c)
val c_list = “MAP clos_known_val_approx_enc'”
val r_list = mk_var(name ^ "_list",type_of c_list)

Definition val_approx_enc_aux_def:
  ^(LIST_CONJ (CONJUNCTS val_approx_exp @ val_approx_exps |> map SPEC_ALL)
           |> concl |> subst [c|->r,c_list|->r_list])
End

val _ = cv_auto_trans val_approx_enc_aux_def;

Theorem val_approx_enc_aux_thm[cv_inline,local]:
  clos_known_val_approx_enc' = val_approx_enc_aux ∧
  MAP clos_known_val_approx_enc' = val_approx_enc_aux_list
Proof
  gvs [FUN_EQ_THM] \\ ho_match_mp_tac val_approx_enc_aux_ind
  \\ gvs [val_approx_enc_aux_def,backend_enc_decTheory.clos_known_val_approx_enc'_def,
          num_tree_enc_decTheory.list_enc'_def,SF ETA_ss]
QED

val _ = cv_auto_trans backend_enc_decTheory.clos_to_bvl_config_enc_def;

val _ = cv_auto_trans backend_enc_decTheory.backend_config_enc_def;
val _ = cv_trans backend_enc_decTheory.encode_backend_config_def;
val _ = cv_auto_trans backend_asmTheory.attach_bitmaps_def;

(* ------------------------------------------------------------------------ *)

Theorem offset_ok_cv_def =
  asmTheory.offset_ok_def |> SRULE [integerTheory.INT_DIVIDES_MOD0];
val offset_ok_pre = cv_trans_pre "" offset_ok_cv_def;
Theorem asm_offset_ok_pre[cv_pre]:
  ∀a offset i. asm_offset_ok_pre a offset i
Proof
  simp [Once offset_ok_pre]
QED
val _ = cv_trans lab_to_targetTheory.ffi_offset_def;
val _ = cv_auto_trans lab_to_targetTheory.prog_length_def;
val _ = cv_auto_trans lab_to_targetTheory.prog_bytes_def;
val _ = cv_auto_trans lab_to_targetTheory.lab_pos_def;
val _ = cv_auto_trans lab_to_targetTheory.lab_defined_def;
val pre = cv_auto_trans_pre "" lab_to_targetTheory.compute_labels_def;
Theorem lab_to_target_compute_labels_pre[cv_pre]:
  ∀pos v labs. lab_to_target_compute_labels_pre pos v labs
Proof
  Induct_on ‘v’ \\ rpt strip_tac \\ simp [Once pre]
QED
val _ = cv_auto_trans lab_to_targetTheory.term_code_def;
val _ = cv_trans lab_to_targetTheory.pad_nops_def;
val _ = cv_trans lab_to_targetTheory.sec_pad_def;
val _ = cv_trans lab_to_targetTheory.init_instrs_def;
val _ = cv_trans backend_asmTheory.asm_init_blocks_def;
val _ = cv_trans backend_asmTheory.asm_init_sec_def;
val _ = cv_trans lab_to_targetTheory.can_fall_def;
val _ = cv_trans lab_to_targetTheory.icode_offs_def;
val _ = cv_trans backend_asmTheory.asm_code_lits_ok_def;
val _ = cv_trans lab_to_targetTheory.term_lab_def;
val _ = cv_trans lab_to_targetTheory.instr_lab_def;
val _ = cv_trans lab_to_targetTheory.block_labels_def;
val _ = cv_trans lab_to_targetTheory.asec_num_def;
val _ = cv_auto_trans lab_to_targetTheory.first_sec_ok_def;
val _ = cv_auto_trans lab_to_targetTheory.get_symbols_def;

Definition entry_label_def:
  entry_label (l:num |-> num) =
    case FLOOKUP l 0 of NONE => FEMPTY | SOME p => FEMPTY |+ (0n,p)
End

Definition map_entry_label_def:
  map_entry_label [] = [] ∧
  map_entry_label ((k:num,l)::xs) = (k,entry_label l) :: map_entry_label xs
End

Theorem entry_labels_cv[cv_inline]:
  entry_labels labs =
    num_alist_to_fmap (map_entry_label (fmap_to_sorted_alist num_cmp labs))
Proof
  rewrite_tac [lab_to_targetTheory.entry_labels_eq, GSYM alist_to_fmap_num]
  \\ AP_TERM_TAC
  \\ qspec_tac (`fmap_to_sorted_alist num_cmp labs`,`xs`)
  \\ Induct \\ simp [map_entry_label_def, FORALL_PROD, entry_label_def]
QED

val _ = cv_auto_trans entry_label_def;
val _ = cv_trans map_entry_label_def;

Theorem to_shmem_info_num[local]:
  <| entry_pc := ep ; nbytes := nb ; addr_reg := ar ; addr_off := ao ;
     reg := r ; exit_pc := ex |> = shmem_info_num ep nb ar ao r ex
Proof
  gvs [lab_to_targetTheory.shmem_info_num_component_equality]
QED

val pre = cv_trans_pre "" (lab_to_targetTheory.instrs_shmem_info_def
                          |> SRULE [to_shmem_info_num]);
Theorem lab_to_target_instrs_shmem_info_pre[cv_pre]:
  ∀v0 pos v. lab_to_target_instrs_shmem_info_pre v0 pos v
Proof
  Induct \\ simp [Once pre] \\ rw [] \\ fs []
QED

val _ = cv_trans lab_to_targetTheory.blocks_shmem_info_def;
val _ = cv_trans lab_to_targetTheory.secs_shmem_info_def;
val _ = cv_trans lab_to_targetTheory.get_shmem_info_def;

val _ = cv_trans backendTheory.set_oracle_def;

val _ = cv_trans (exportTheory.escape_sym_char_def |> SRULE [GREATER_EQ]);
val _ = cv_auto_trans exportTheory.emit_symbol_def;
val _ = cv_auto_trans exportTheory.emit_symbols_def;
val _ = cv_auto_trans exportTheory.data_section_def;
val _ = cv_trans (exportTheory.data_buffer_def |> SRULE []);
val _ = cv_trans (exportTheory.code_buffer_def |> SRULE []);

Theorem eq_toChar[local]:
  ∀n. n < 16 ⇒ EL n "0123456789ABCDEF" = toChar n
Proof
  Cases \\ gvs [] \\ EVAL_TAC
  \\ ntac 10 (Cases_on ‘n'’ \\ gvs [] \\ Cases_on ‘n’ \\ gvs [])
QED

Theorem byte_to_string_eq_toChar_toChar:
  byte_to_string b =
    strlit (STRING #"0" (STRING #"x" (STRING (toChar (w2n b DIV 16))
                                     (STRING (toChar (w2n b MOD 16)) []))))
Proof
  simp [exportTheory.byte_to_string_def]
  \\ DEP_REWRITE_TAC [eq_toChar]
  \\ gvs [DIV_LT_X]
  \\ irule LESS_LESS_EQ_TRANS
  \\ irule_at Any w2n_lt \\ gvs []
QED

val pre = cv_trans_pre "" byte_to_string_eq_toChar_toChar;
Theorem export_byte_to_string_pre[cv_pre]:
  ∀b. export_byte_to_string_pre b
Proof
  simp [pre] \\ gen_tac
  \\ rpt $ irule_at Any basis_cvTheory.IMP_toChar_pre \\ gvs []
  \\ gvs [DIV_LT_X]
  \\ irule LESS_LESS_EQ_TRANS
  \\ irule_at Any w2n_lt \\ gvs []
QED

val _ = cv_trans exportTheory.preamble_def

Definition chunks16_def:
  chunks16 f xs =
    case xs of
      [] => Nil
    | (x0::x1::x2::x3::x4::x5::x6::x7::
       x8::x9::x10::x11::x12::x13::x14::x15::ys) =>
         SmartAppend
           (f [x0;x1;x2;x3;x4;x5;x6;x7;x8;x9;x10;x11;x12;x13;x14;x15])
           (chunks16 f ys)
    | other => f other
End

Theorem split16_eq_chunks16:
  ∀f xs. split16 f xs = chunks16 f xs
Proof
  rpt gen_tac
  \\ completeInduct_on ‘LENGTH xs’
  \\ rw [] \\ gvs [PULL_FORALL]
  \\ simp [Once chunks16_def]
  \\ every_case_tac \\ gvs []
  \\ simp [Once split16_def]
  \\ simp [Once chunks16_def,SmartAppend_Nil]
QED

Definition comma_cat_byte_to_string_def:
  comma_cat_byte_to_string x =
   case x of
     [] => [newl_strlit]
   | [x] => [byte_to_string x; newl_strlit]
   | (x::xs) => byte_to_string x::comm_strlit::comma_cat_byte_to_string xs
End

Definition comma_cat_word_to_string_def:
  comma_cat_word_to_string x =
   case x of
     [] => [newl_strlit]
   | [x] => [word_to_string x; newl_strlit]
   | (x::xs) => word_to_string x::comm_strlit::comma_cat_word_to_string xs
End

val _ = cv_trans word_to_string_def;
val _ = cv_trans newl_strlit_def;
val _ = cv_trans comm_strlit_def;
val _ = cv_trans comma_cat_byte_to_string_def;
val _ = cv_trans comma_cat_word_to_string_def;

Theorem to_comma_cat_byte_to_string:
  ∀xs. comma_cat byte_to_string xs =
       comma_cat_byte_to_string xs
Proof
  ho_match_mp_tac comma_cat_byte_to_string_ind
  \\ rw []
  \\ simp [Once comma_cat_def, Once comma_cat_byte_to_string_def]
  \\ Cases_on ‘xs’ \\ gvs []
  \\ Cases_on ‘t’ \\ gvs []
QED

Theorem to_comma_cat_word_to_string:
  ∀xs. comma_cat word_to_string xs =
       comma_cat_word_to_string xs
Proof
  ho_match_mp_tac comma_cat_word_to_string_ind
  \\ rw []
  \\ simp [Once comma_cat_def, Once comma_cat_word_to_string_def]
  \\ Cases_on ‘xs’ \\ gvs []
  \\ Cases_on ‘t’ \\ gvs []
QED

Definition words_line_byte_def:
  words_line_byte word_directive ls =
    List (word_directive :: comma_cat_byte_to_string ls)
End

Definition words_line_word_def:
  words_line_word word_directive ls =
    List (word_directive :: comma_cat_word_to_string ls)
End

val _ = cv_trans words_line_byte_def;
val _ = cv_trans words_line_word_def;

Theorem to_words_line_byte:
  words_line wd byte_to_string = words_line_byte wd
Proof
  gvs [FUN_EQ_THM,words_line_byte_def,
       to_comma_cat_byte_to_string,words_line_def]
QED

Theorem to_words_line_word:
  words_line wd word_to_string = words_line_word wd
Proof
  gvs [FUN_EQ_THM,words_line_word_def,
       to_comma_cat_word_to_string,words_line_def]
QED
