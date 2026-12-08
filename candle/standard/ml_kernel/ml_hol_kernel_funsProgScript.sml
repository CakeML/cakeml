(*
  Apply the monadic translator to the Candle kernel to generate the
  deeply embedded CakeML code for the kernel. As a side effect, the
  monadic translator proves certificate theorems that state a formal
  connection between the generated code and the input HOL functions.
*)
Theory ml_hol_kernel_funsProg
Ancestors
  ml_translator ml_pmatch patternMatches ast evaluate
  semanticPrimitives ml_prog evaluate set_sep cf cfStore
  cfHeapsBase ml_monadBase ml_monad_translator ml_monad_oracle holKernel
  basisProg
  holAxiomsSyntax (* for setting up the context *)
  runtime_check (* Adds runtime type checks *)
  holKernelPmatch[qualified]
  holKernelProof[qualified]
Libs
  preamble ml_translatorLib ml_progLib cfTacticsLib Satisfy
  basisFunctionsLib ml_monadStoreLib ml_monad_translatorLib
  runtime_checkLib (* Adds runtime type checks *)

(* TODO Move? *)
(* Syntactic well-formedness of a term. *)
Definition term_ok_syn_def:
  (term_ok_syn (Comb tm1 tm2) ⇔
     term_ok_syn tm1 ∧
     term_ok_syn tm2 ∧
     welltyped (Comb tm1 tm2)) ∧
  (term_ok_syn (Abs v tm) ⇔
     ∃x ty. v = Var x ty ∧ term_ok_syn tm) ∧
  (term_ok_syn _ ⇔ T)
End

(* Syntactic well-formedness of a sequent. *)
Definition sequent_ok_syn_def:
  (sequent_ok_syn (Sequent tms tm) ⇔
     hypset_ok tms ∧ EVERY term_ok_syn tms ∧ term_ok_syn tm)
End

val _ = temp_delsimps ["NORMEQ_CONV"]

val _ = temp_delsimps ["lift_disj_eq", "lift_imp_disj"]

val _ = translation_extends "basisProg"

val _ = (use_full_type_names := false);

val _ = hide "abs";

Type state = ``:'ffi semanticPrimitives$state``

(* construct type refinement invariants *)

val _ = register_type “:type”;
val _ = register_type “:term”;
val _ = register_type “:thm”;

(* check ``:type`` is known to be an EqualityType *)
val EqualityType_TYPE = EqualityType_rule [] ``:type``;

val _ = register_exn_type ``:hol_exn``;
val _ = register_type ``:update``;
val HOL_EXN_TYPE_def = theorem"HOL_EXN_TYPE_def";

(* add an abbreviation mapping hol_type to type for HOL Light *)

val _ = ml_prog_update
  (add_Dtabbrev “NoLocs” “[]:mlstring list” “«hol_type»”
                “Atapp [] (Short «type»)”);

val _ = ml_prog_update (open_module "Kernel");

val _ = ml_prog_update open_local_block;

(* Initialize the translation *)

Definition init_type_constants_def:
  init_type_constants = [(«bool»,0); («fun»,2:num)]
End

Definition init_term_constants_def:
  init_term_constants = [(«=»,
    Tyapp «fun»
      [Tyvar «A»;
       Tyapp «fun»
         [Tyvar «A»;
          Tyapp «bool» []]])]
End

Definition init_axioms_def:
  init_axioms = []:thm list
End

Theorem init_axioms_alt[local]:
  init_axioms = case [Sequent [] (Var «» (Tyvar «»))] of
                | [] => []
                | (_ :: xs) => xs
Proof
  EVAL_TAC
QED

Definition init_context_def:
  init_context = ^(rhs(concl(holSyntaxTheory.init_ctxt_def)))
End

val refs_init_list = [
  ("the_type_constants", init_type_constants_def, get_the_type_constants_def,
  set_the_type_constants_def),
  ("the_term_constants", init_term_constants_def, get_the_term_constants_def,
  set_the_term_constants_def),
  ("the_axioms", init_axioms_alt, get_the_axioms_def, set_the_axioms_def),
  ("the_context", init_context_def, get_the_context_def, set_the_context_def)
];

val rarrays_init_list = [] : (string * thm * thm * thm * thm * thm * thm * thm) list;
val farrays_init_list = [] : (string * (int * thm) * thm * thm * thm * thm * thm) list;

val raise_functions = [raise_Failure_def, raise_Clash_def];
val handle_functions = [handle_Failure_def, handle_Clash_def];
val exn_functions = zip raise_functions handle_functions;

val store_hprop_name = "HOL_STORE";
val state_type = ``:hol_refs``
val exn_ri_def = HOL_EXN_TYPE_def

val (monad_parameters, store_translation, exn_specs) =
    start_static_init_fixed_store_translation refs_init_list
                                              rarrays_init_list
                                              farrays_init_list
                                              store_hprop_name
                                              state_type
                                              exn_ri_def
                                              exn_functions
                                              []
                                              NONE
                                              NONE;

(* The oracle field is not part of the store, so same_ptr can be translated
   with ml_monad_oracleLib (not yet used by any kernel function) *)
Theorem hol_refs_oracle_accessors:
  ORACLE_ACCESSORS hol_refs_oracle (λoracle s. s with oracle := oracle)
    (HOL_STORE, p:'ffi ffi_proj)
Proof
  simp [ORACLE_ACCESSORS_def, definition "HOL_STORE_def"]
QED

val _ = ml_monad_oracleLib.start_oracle_translation hol_refs_oracle_accessors;

(* Translate type-checking code from checkTheory *)

val res = translate check_ty_def;
val res = translate check_tm_def;
val res = translate check_thm_def;
val res = translate check_ty_ty_def;
val res = translate check_tm_tm_def;

(**************************************************************************************************)
(**************************************************************************************************)
(* --- perform translation --- *)

(* TODO: want builtin support for these *)
(*
val res = translate mlstringTheory.explode_aux_def;
val res = translate mlstringTheory.explode_def;
Theorem explode_aux_side_thm[local]:
  ∀s n m. n + m = strlen s ==> explode_aux_side s n m
Proof
  Induct_on`m` \\ rw[Once (theorem"explode_aux_side_def")]
QED
val explode_side_thm = Q.prove(
  `explode_side x`,
  rw[definition"explode_side_def",explode_aux_side_thm])
  |> update_precondition
val res = translate mlstringTheory.strcat_def;
*) (* TODO temporary *)

val res = translate stringTheory.string_lt_def
val res = translate stringTheory.string_le_def
val res = translate totoTheory.TO_of_LinearOrder

(* -- *)
val res = translate (subset_def |> REWRITE_RULE [MEMBER_INTRO]);
val res = translate (holSyntaxExtraTheory.subtract_def |> REWRITE_RULE [MEMBER_INTRO]);
val res = translate (holSyntaxExtraTheory.insert_def |> REWRITE_RULE [MEMBER_INTRO]);
val res = translate holSyntaxExtraTheory.itlist_def;
val res = translate holSyntaxExtraTheory.union_def;

val _ = ml_prog_update open_local_in_block;

val res = translate (check [‘v’] mk_vartype_def);
val res = translate (check [‘t’] is_type_def);
val res = translate (check [‘t’] is_vartype_def);

val _ = ml_prog_update open_local_block;

val res = translate rev_assocd_def;

Definition call_type_subst_def[simp]:
  call_type_subst i ty = holKernel$type_subst i ty
End
val _ = (next_ml_names := ["type_subst_aux"]);
val res = translate holKernelTheory.type_subst_def;
val _ = (next_ml_names := ["type_subst"]);

val _ = ml_prog_update open_local_in_block;

val res = translate (check [‘i’,‘ty’] call_type_subst_def);

val _ = ml_prog_update open_local_block;

val res = translate alphavars_def;

val res = translate_no_ind holKernelPmatchTheory.raconv_def;
Theorem raconv_ind[local]:
  raconv_ind
Proof
  rewrite_tac [definition "raconv_ind_def"]
  >> rpt gen_tac >> strip_tac
  >> suff ‘∀t1 env t2. P env t1 t2’
  >- (pop_assum kall_tac >> simp [])
  >> Induct
  >> rpt gen_tac
  >> first_x_assum match_mp_tac
  >> rpt strip_tac >> gvs []
QED
val _ = raconv_ind |> update_precondition;


Theorem alphavars_refl[local]:
  ∀env v. (∀x y. MEM (x,y) env ⇒ x = y) ⇒ alphavars env v v
Proof
  Induct >> simp [alphavars_def, FORALL_PROD]
QED

Theorem raconv_side[local]:
  ∀t1 env t2. term_ok_syn t2 ⇒ raconv_side env t1 t2
Proof
  Induct
  >> once_rewrite_tac [theorem "raconv_side_def"]
  >> rpt gen_tac >> strip_tac
  >> Cases_on ‘t2’
  (* srw_ss is slow on the PMATCH, so evaluate it with std_ss *)
  >> full_simp_tac std_ss
       [term_ok_syn_def, holSyntaxTheory.term_distinct, PMATCH_EVAL,
        PMATCH_ROW_COND_def, TRUE_def, FALSE_def, EXISTS_PROD]
  >> rw []
  >> rpt (SELECT_ELIM_TAC >> simp [EXISTS_PROD, FORALL_PROD] >> rw [])
  >> gvs [Once raconv_def, ptr_eq_def, EVERY_MEM, FORALL_PROD, alphavars_refl]
QED
val _ = raconv_side |> update_precondition;

val res = translate (check [‘tm1’,‘tm2’] aconv_def);

val _ = ml_prog_update open_local_in_block;

val res = translate (check [‘x’] holKernelPmatchTheory.is_var_def);
val res = translate (check [‘x’] holKernelPmatchTheory.is_const_def);
val res = translate (check [‘x’] holKernelPmatchTheory.is_abs_def);
val res = translate (check [‘x’] holKernelPmatchTheory.is_comb_def);
val res = translate (check [‘v’,‘ty’] mk_var_def);

val _ = ml_prog_update open_local_block;

Definition call_frees_def[simp]:
  call_frees tm = holSyntaxExtra$frees tm
End
val _ = (next_ml_names := ["frees_aux"]);
val res = translate holSyntaxExtraTheory.frees_def;
val _ = (next_ml_names := ["frees"]);

Definition call_freesin_def[simp]:
  call_freesin acc tm = freesin acc tm
End
val _ = (next_ml_names := ["freesin_aux"]);
val res = translate (freesin_def |> REWRITE_RULE [MEMBER_INTRO]);
val _ = (next_ml_names := ["freesin"]);

Definition call_vfree_in_def[simp]:
  call_vfree_in v tm = vfree_in v tm
End
val _ = (next_ml_names := ["vfree_in_aux"]);
val res = translate holKernelPmatchTheory.vfree_in_def;
val _ = (next_ml_names := ["vfree_in"]);

Definition call_tyvars_def[simp]:
  call_tyvars x = holKernel$tyvars x
End
val _ = (next_ml_names := ["tyvars_aux"]);
val res = translate holKernelTheory.tyvars_def;
val _ = (next_ml_names := ["tyvars"]);

Definition call_type_vars_in_term_def[simp]:
  call_type_vars_in_term tm = type_vars_in_term tm
End
val _ = (next_ml_names := ["type_vars_in_term_aux"]);
val res = translate type_vars_in_term_def;
val _ = (next_ml_names := ["type_vars_in_term"]);

Definition call_variant_def[simp]:
  call_variant avoid v = variant avoid v
End
val _ = (next_ml_names := ["variant_aux"]);
val res = translate holSyntaxExtraTheory.variant_def;
val _ = (next_ml_names := ["variant"]);

val res = translate vsubst_aux_def;

val _ = ml_prog_update open_local_in_block;

val res = translate (check [‘v’,‘tm’] call_vfree_in_def);
val res = translate (check [‘acc’,‘tm’] call_freesin_def);
val res = translate (check [‘tm’] call_frees_def);
val res = translate (check [‘tml’] freesl_def);
val res = translate (check [‘x’] call_tyvars_def);
val res = translate (check [‘tm’] call_type_vars_in_term_def);
val res = translate (check [‘avoid’,‘v’] call_variant_def);

val _ = ml_prog_update open_local_block;

val res = translate (check [‘tm’ ]holKernelPmatchTheory.is_eq_def);

val _ = ml_prog_update open_local_in_block;

val res = translate dest_thm_def;
val res = translate hyp_def;
val res = translate concl_def;

val _ = ml_prog_update open_local_block;

Definition type_compare_def:
  (type_compare t1 t2 =
     case (t1,t2) of
     | (Tyvar x1,Tyvar x2) => mlstring$compare x1 x2
     | (Tyvar x1,Tyapp _ _) => Less
     | (Tyapp x1 a1,Tyvar _) => Greater
     | (Tyapp x1 a1,Tyapp x2 a2) =>
         case mlstring$compare x1 x2 of
         | Equal => type_list_compare a1 a2
         | other => other) /\
  (type_list_compare ts1 ts2 =
     case (ts1,ts2) of
     | ([],[]) => Equal
     | ([],t2::ts2) => Less
     | (t1::ts1,[]) => Greater
     | (t1::ts1,t2::ts2) =>
         (case type_compare t1 t2 of
          | Equal => type_list_compare ts1 ts2
          | other => other))
End

val type_cmp_thm = Q.prove(
  `(type_cmp = type_compare) /\
    (list_cmp type_cmp = type_list_compare)`,
  fs [FUN_EQ_THM]
  \\ HO_MATCH_MP_TAC (fetch "-" "type_compare_ind")
  \\ REPEAT STRIP_TAC \\ fs []
  \\ ONCE_REWRITE_TAC [holSyntaxExtraTheory.type_cmp_thm]
  \\ ONCE_REWRITE_TAC [type_compare_def]
  \\ REPEAT BasicProvers.CASE_TAC
  \\ fs [comparisonTheory.pair_cmp_def,ternaryComparisonsTheory.list_compare_def])
  |> CONJUNCT1;

val _ = add_preferred_thy "-";
Theorem type_cmp_ind =
  (fetch "-" "type_compare_ind") |> RW [GSYM type_cmp_thm]
val res = translate (type_compare_def |> RW [GSYM type_cmp_thm]);

Definition term_compare_def:
  term_compare t1 t2 =
     case (t1,t2) of
       (Var x1 ty1,Var x2 ty2) =>
         (case mlstring$compare x1 x2 of
            Less => Less
          | Equal => type_cmp ty1 ty2
          | Greater => Greater)
     | (Var x1 ty1,Const v52 v53) => Less
     | (Var x1 ty1,Comb v54 v55) => Less
     | (Var x1 ty1,Abs v56 v57) => Less
     | (Const x1' ty1',Var v66 v67) => Greater
     | (Const x1' ty1',Const x2' ty2') =>
         (case mlstring$compare x1' x2' of
            Less => Less
          | Equal => type_cmp ty1' ty2'
          | Greater => Greater)
     | (Const x1' ty1',Comb v70 v71) => Less
     | (Const x1' ty1',Abs v72 v73) => Less
     | (Comb s1 t1,Var v82 v83) => Greater
     | (Comb s1 t1,Const v84 v85) => Greater
     | (Comb s1 t1,Comb s2 t2) =>
         (case term_compare s1 s2 of
            Less => Less
          | Equal => term_compare t1 t2
          | Greater => Greater)
     | (Comb s1 t1,Abs v88 v89) => Less
     | (Abs s1' t1',Var v98 v99) => Greater
     | (Abs s1' t1',Const v100 v101) => Greater
     | (Abs s1' t1',Comb v102 v103) => Greater
     | (Abs s1' t1',Abs s2' t2') =>
         case term_compare s1' s2' of
           Less => Less
         | Equal => term_compare t1' t2'
         | Greater => Greater
End

Theorem term_cmp_thm[local]:
 term_cmp = term_compare
Proof
  fs [FUN_EQ_THM]
  \\ HO_MATCH_MP_TAC (fetch "-" "term_compare_ind")
  \\ REPEAT STRIP_TAC \\ fs []
  \\ ONCE_REWRITE_TAC [holSyntaxExtraTheory.term_cmp_thm]
  \\ ONCE_REWRITE_TAC [term_compare_def]
  \\ REPEAT BasicProvers.CASE_TAC
  \\ fs [comparisonTheory.pair_cmp_def]
QED

val _ = add_preferred_thy "-";
Theorem term_cmp_ind =
  (fetch "-" "term_compare_ind") |> RW [GSYM term_cmp_thm]
val res = translate (term_compare_def |> RW [GSYM term_cmp_thm]);

val res = translate (check [‘ty’] holKernelPmatchTheory.codomain_def);
val res = translate holSyntaxTheory.typeof_def;
val res = translate holSyntaxTheory.ordav_def;

val res = translate_no_ind holKernelTheory.orda_def;
Theorem orda_ind[local]:
  orda_ind
Proof
  once_rewrite_tac [definition "orda_ind_def"]
  >> rpt gen_tac >> strip_tac
  >> suff ‘∀t1 env t2. P env t1 t2’
  >- simp []
  >> Induct >> rw []
QED
val _ = orda_ind |> update_precondition;

Theorem ordav_refl[local]:
  ∀env v. (∀x y. MEM (x,y) env ⇒ x = y) ⇒ ordav env v v = EQUAL
Proof
  Induct >> simp [holSyntaxTheory.ordav_def, FORALL_PROD, DISJ_IMP_THM]
QED

Theorem orda_refl[local]:
  ∀env t. (∀x y. MEM (x,y) env ⇒ x = y) ⇒ orda env t t = EQUAL
Proof
  rw [Once orda_def, ptr_eq_def, EVERY_MEM, FORALL_PROD]
QED

Theorem orda_side[local]:
  ∀t1 env t2. orda_side env t1 t2
Proof
  Induct
  >> once_rewrite_tac [theorem "orda_side_def"]
  >> rw []
  >> gvs [EVERY_MEM, FORALL_PROD, DISJ_IMP_THM, ordav_refl, orda_refl]
QED
val _ = orda_side |> update_precondition;

val res = translate holKernelTheory.term_remove_def;

val res = translate holKernelTheory.term_union_def;

val def = try_def |> m_translate;
val def = holKernelTheory.assoc_def  (* rec *) |> m_translate;
val def = holKernelTheory.map_def    (* rec *) |> m_translate;
val def = holKernelTheory.forall_def (* rec *) |> m_translate;

val _ = ml_prog_update open_local_in_block;

val def = dest_type_def |> check [‘t’] |> m_translate;
val def = dest_vartype_def |> check [‘t’] |> m_translate;
val def = holKernelPmatchTheory.dest_var_def |> check [‘tm’] |> m_translate;
val def = holKernelPmatchTheory.dest_const_def |> check [‘tm’] |> m_translate;
val def = holKernelPmatchTheory.dest_comb_def |> check [‘tm’] |> m_translate;
val def = holKernelPmatchTheory.dest_abs_def |> check [‘tm’] |> m_translate;
val def = holKernelPmatchTheory.rator_def |> check [‘tm’] |> m_translate;
val def = holKernelPmatchTheory.rand_def |> check [‘tm’] |> m_translate;
val def = holKernelPmatchTheory.dest_eq_def |> check [‘tm’] |> m_translate;

val def = holKernelPmatchTheory.mk_abs_def |> check [‘bvar’,‘bod’] |> m_translate;
val def = get_type_arity_def |> check [‘s’] |> m_translate;
val def = mk_type_def |> check [‘tyop’,‘args’] |> m_translate;

val _ = ml_prog_update open_local_block;

val def = bool_ty_def |> translate;
val def = mk_fun_ty_def |> check [‘ty1’,‘ty2’] |> translate;
val def = aty_def |> translate;
val def = bty_def |> translate;

Definition call_type_of_def[simp]:
  call_type_of tm = type_of tm
End
val _ = (next_ml_names := ["type_of_aux"]);
val def = holKernelPmatchTheory.type_of_def |> m_translate; (* PMATCH *)
val _ = (next_ml_names := ["type_of"]);

val def = can_def |> m_translate;
val def = term_image_def |> m_translate;

Theorem term_image_side[local]:
  ∀z x y. hypset_ok z ⇒ term_image_side x y z
Proof
  Induct
  >> once_rewrite_tac [theorem "term_image_side_def"]
  >> rw []
  >- (fs [holSyntaxExtraTheory.hypset_ok_cons])
  >> simp [
      holKernelProofTheory.term_union_eq_TERM_UNION,
      holKernelProofTheory.TERM_UNION_sing_cons
    ]
QED
val _ = term_image_side |> update_precondition;


val _ = ml_prog_update open_local_in_block;

val res = m_translate (check [‘tm’] call_type_of_def);
val def = get_const_type_def |> check [‘s’] |> m_translate;
val def = holKernelPmatchTheory.mk_comb_def |> check [‘f’,‘a’] |> m_translate;
val def = mk_const_def |> Q.SPEC ‘n’ |> check [‘n’,‘theta’] |> m_translate;

val _ = ml_prog_update open_local_block;

Definition check_for_dups_def:
  check_for_dups ls cs =
    case ls of
    | [] => st_ex_return ()
    | (x::xs) => if MEMBER x cs then
                   raise_Failure
                      («add_constants: » ^ x ^
                       « appears twice or has already been declared»)
                 else check_for_dups xs (x::cs)
End

Theorem add_constants_alt:
  add_constants ls =
       st_ex_bind get_the_term_constants (λcs.
       st_ex_bind (check_for_dups (MAP FST ls) (MAP FST cs)) (λ_.
         (set_the_term_constants (ls ++ cs))))
Proof
  fs [add_constants_def]
  \\ AP_TERM_TAC \\ fs [FUN_EQ_THM]
  \\ strip_tac
  \\ qspec_tac (‘MAP FST cs’,‘ys’)
  \\ qspec_tac (‘MAP FST ls’,‘xs’)
  \\ Induct_on ‘xs’
  \\ simp [Once first_dup_def,Once check_for_dups_def,st_ex_return_def,
           st_ex_bind_def,MEMBER_INTRO]
  \\ rw [] \\ fs [raise_Failure_def]
  \\ simp [Once first_dup_def,st_ex_bind_def]
QED

val res = m_translate check_for_dups_def
val res = m_translate add_constants_alt

val def = add_def_def |> m_translate

val _ = ml_prog_update open_local_in_block;

val def = new_constant_def |> Q.SPEC ‘n’ |> check [‘n’,‘ty’] |> m_translate

val _ = ml_prog_update open_local_block;

val def = add_type_def |> m_translate

Definition call_new_type_def[simp]:
  call_new_type (n:mlstring, arity:int) =
    if 0 ≤ arity then new_type (n, Num (ABS arity))
    else raise_Failure «negative arity»
End

val _ = next_ml_names := ["new_type_num"];
val def = new_type_def |> m_translate

val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["new_type"];
val def = call_new_type_def |> check [‘n’] |> m_translate

val _ = next_ml_names := ["EQ_MP", "ASSUME"];
val def = holKernelPmatchTheory.EQ_MP_def |> m_translate
Theorem eq_mp_side[local]:
  sequent_ok_syn y ⇒ eq_mp_side st x y
Proof
  rw [definition "eq_mp_side_def", definition "aconv_side_def"]
  >> fs [sequent_ok_syn_def]
  >> match_mp_tac raconv_side
  >> simp []
QED
val _ = eq_mp_side |> update_precondition

val def = ASSUME_def |> check [‘tm’] |> m_translate

val def = new_axiom_def |> check [‘tm’] |> m_translate
val def = vsubst_def |> check [‘theta’,‘tm’] |> m_translate

val _ = ml_prog_update open_local_block;

val def = inst_aux_def (* rec *) |> m_translate

val _ = ml_prog_update open_local_in_block;

val def = inst_def |> check [‘tyin’,‘tm’] |> m_translate

val _ = ml_prog_update open_local_block;

val def = safe_mk_eq_def |> check [‘l’,‘r’] |> m_translate
val def = mk_eq_def |> check [‘l’,‘r’] |> m_translate
val def = list_to_hypset_def |> translate

val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names :=
  ["REFL", "TRANS", "MK_COMB", "ABS", "BETA"];
val def = REFL_def |> check [‘tm’] |> m_translate
val def = holKernelPmatchTheory.TRANS_def |> m_translate

Theorem trans_side[local]:
  sequent_ok_syn y ⇒ trans_side st x y
Proof
  rw [definition "trans_side_def", definition "aconv_side_def"]
  >> gvs [sequent_ok_syn_def, term_ok_syn_def]
  >> match_mp_tac raconv_side
  >> simp []
QED
val _ = trans_side |> update_precondition


val MK_COMB_lemma = prove(
  ``MK_COMB x = case x of (Sequent asl1 c1,Sequent asl2 c2) =>
                  MK_COMB (Sequent asl1 c1,Sequent asl2 c2)``,
  every_case_tac)
  |> CONV_RULE (RAND_CONV (SIMP_CONV std_ss [holKernelPmatchTheory.MK_COMB_def]));
val def = MK_COMB_lemma |> m_translate

val def = holKernelPmatchTheory.ABS_def |> check [‘v’] |> m_translate
(* workaround contamination of translator's guts by DoubleProg.abs *)
Overload abs_v = “abs_1_v”
Theorem abs_v_def = DB.fetch "-" "abs_1_v_def"
Theorem abs_v_thm = DB.fetch "-" "abs_1_v_thm"

val def = holKernelPmatchTheory.BETA_def |> check [‘tm’] |> m_translate

val _ = next_ml_names := ["DEDUCT_ANTISYM_RULE"];
val def = DEDUCT_ANTISYM_RULE_def |> m_translate
val def = new_specification_def |> m_translate
val def = new_basic_definition_def |> check [‘tm’] |> m_translate

val _ = next_ml_names := ["INST_TYPE", "INST"];
val def = (INST_TYPE_def |> SIMP_RULE std_ss [LET_DEF]) |> check [‘theta’] |> m_translate
Theorem inst_type_side[local]:
  sequent_ok_syn y ⇒ inst_type_side st x y
Proof
  rw [definition "inst_type_side_def"]
  >> match_mp_tac term_image_side
  >> fs [sequent_ok_syn_def]
QED
val _ = inst_type_side |> update_precondition

val def = (INST_def |> SIMP_RULE std_ss [LET_DEF]) |> check [‘theta’] |> m_translate
Theorem inst_side[local]:
  sequent_ok_syn y ⇒ inst_1_side st x y
Proof
  rw [definition "inst_1_side_def"]
  >> match_mp_tac term_image_side
  >> fs [sequent_ok_syn_def]
QED
val _ = inst_side |> update_precondition

val def = new_basic_type_definition_def |> check [‘tyname’,‘absname’,‘repname’]  |> m_translate

val _ = ml_prog_update open_local_block;

val def = list_to_hypset_def |> translate

val _ = ml_prog_update open_local_in_block;

Theorem axioms_eq[local]:
  axioms u = one_CASE u get_the_axioms
Proof
  fs [axioms_def]
QED

Theorem types_eq[local]:
  types u = one_CASE u get_the_type_constants
Proof
  fs [types_def]
QED

Theorem constants_eq[local]:
  constants u = one_CASE u get_the_term_constants
Proof
  fs [constants_def]
QED

val def = m_translate axioms_eq;
val def = m_translate types_eq;
val def = m_translate constants_eq;

(* The kernel module is closed in subsequent script files:
   ml_hol_kernelProgScript.sml and candle_kernelProgScript.sml *)

val _ = Globals.max_print_depth := 10;
val _ = print_asts := false;
