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

(**************************************************************************************************)
(**************************************************************************************************)
(* --- perform translation --- *)

(* TODO: want builtin support for these *)
(*
val res = cml_trans mlstringTheory.explode_aux_def;
val res = cml_trans mlstringTheory.explode_def;
Theorem explode_aux_pre_thm[local]:
  ∀s n m. n + m = strlen s ==> explode_aux_pre s n m
Proof
  Induct_on`m` \\ rw[Once (theorem"explode_aux_pre_def")]
QED
val explode_pre_thm = Q.prove(
  `explode_pre x`,
  rw[definition"explode_pre_def",explode_aux_pre_thm])
  |> update_precondition
val res = cml_trans mlstringTheory.strcat_def;
*) (* TODO temporary *)

val res = cml_trans stringTheory.string_lt_def
val res = cml_trans stringTheory.string_le_def

(* -- *)

val res = cml_trans_pre "type_eq_pre type_list_eq_pre" holKernelTheory.type_eq_def;

Theorem type_eq_ind'[local]:
  ∀P0 P1.
    (∀t1 t2.
       (∀s1 ts1. t1 = Tyapp s1 ts1 ⇒
          ∀s2 ts2. t2 = Tyapp s2 ts2 ⇒ s1 = s2 ⇒ P1 ts1 ts2) ⇒
       P0 t1 t2) ∧
    (∀l1 l2.
       (∀x xs. l1 = x::xs ⇒
          ∀y ys. l2 = y::ys ⇒ P0 x y ∧ (type_eq x y ⇒ P1 xs ys)) ⇒
       P1 l1 l2) ⇒
    (∀t1 t2. P0 t1 t2) ∧ ∀l1 l2. P1 l1 l2
Proof
  rpt gen_tac >> strip_tac
  >> have ‘∀ts1 ts2. (∀t1. MEM t1 ts1 ⇒ (∀t2. P0 t1 t2)) ⇒ P1 ts1 ts2’
  >- (Induct >> rw [])
  >> have ‘∀t1 t2. P0 t1 t2’
  >- (Induct >> rw [])
  >> simp []
QED

Theorem type_eq_pre[local]:
  (∀x y. type_eq_pre x y) ∧ (∀xs ys. type_list_eq_pre xs ys)
Proof
  ho_match_mp_tac type_eq_ind'

  >> once_rewrite_tac [fetch "-" "type_eq_pre_def"]
  >> rw [type_eq_thm, TRUE_def, FALSE_def]
  >> every_case_tac >> gvs []
  >> once_rewrite_tac [fetch "-" "type_eq_pre_def"]
  >> rw [type_eq_thm, TRUE_def]
QED
val _ = type_eq_pre |> update_precondition

val res = cml_trans_pre "term_eq_pre" holKernelTheory.term_eq_def;

Theorem term_eq_pre[local]:
  ∀x y. term_eq_pre x y
Proof
  Induct >> rw []
  >> once_rewrite_tac [fetch "-" "term_eq_pre_def"]
  >> rw [term_eq_thm, type_eq_thm, TRUE_def]
  >> simp []
QED
val _ = term_eq_pre |> update_precondition

val res = cml_trans holSyntaxExtraTheory.itlist_def;
val res = cml_trans mlstring_mem_def;
val res = cml_trans term_mem_def;
val res = cml_trans term_list_subtract_def;
val res = cml_trans term_list_insert_def;
val res = cml_trans term_list_union_def;
val res = cml_trans mlstring_list_insert_def;
val res = cml_trans mlstring_list_union_def;
val res = cml_trans mlstring_list_subset_def;

val _ = ml_prog_update open_local_in_block;

val res = cml_trans (assert_check [‘v’] mk_vartype_def);
val res = cml_trans (assert_check [‘t’] is_type_def);
val res = cml_trans (assert_check [‘t’] is_vartype_def);

val _ = ml_prog_update open_local_block;

val res = cml_trans holKernelTheory.rev_assocd_type_def;
val res = cml_trans holKernelTheory.rev_assocd_term_def;

Definition call_type_subst_def[simp]:
  call_type_subst i ty = holKernel$type_subst i ty
End
val _ = (next_ml_names := ["type_subst_aux"]);
val res = cml_trans holKernelTheory.type_subst_def;
val _ = (next_ml_names := ["type_subst"]);

val _ = ml_prog_update open_local_in_block;

val res = cml_trans (assert_check [‘i’,‘ty’] call_type_subst_def);

val _ = ml_prog_update open_local_block;

val res = cml_trans alphavars_def;

val res = cml_trans_pre "raconv_pre" holKernelPmatchTheory.raconv_def;


Theorem alphavars_refl[local]:
  ∀env v. (∀x y. MEM (x,y) env ⇒ x = y) ⇒ alphavars env v v
Proof
  Induct >> simp [alphavars_def, FORALL_PROD, term_eq_thm]
QED

Theorem raconv_pre:
  ∀t1 env t2. welltyped t1 ∨ welltyped t2 ⇒ raconv_pre env t1 t2
Proof
  Induct
  >> once_rewrite_tac [theorem "raconv_pre_def"]
  >> rpt gen_tac >> strip_tac
  >> Cases_on ‘t2’
  (* srw_ss is slow on the PMATCH, so evaluate it with std_ss *)
  >> full_simp_tac std_ss
       [holSyntaxExtraTheory.WELLTYPED_CLAUSES, holSyntaxTheory.term_distinct, PMATCH_EVAL,
        PMATCH_ROW_COND_def, TRUE_def, FALSE_def, EXISTS_PROD]
  >> rw []
  >> rpt (SELECT_ELIM_TAC >> simp [EXISTS_PROD, FORALL_PROD] >> rw [])
  >> gvs [Once raconv_def, ptr_eq_def, EVERY_MEM, FORALL_PROD, alphavars_refl,
          term_eq_thm, type_eq_thm]
QED
val _ = raconv_pre |> update_precondition;

val res = cml_trans_pre "aconv_pre" (assert_check [‘tm1’,‘tm2’] aconv_def);

val _ = ml_prog_update open_local_in_block;

val res = cml_trans (assert_check [‘x’] holKernelPmatchTheory.is_var_def);
val res = cml_trans (assert_check [‘x’] holKernelPmatchTheory.is_const_def);
val res = cml_trans (assert_check [‘x’] holKernelPmatchTheory.is_abs_def);
val res = cml_trans (assert_check [‘x’] holKernelPmatchTheory.is_comb_def);
val res = cml_trans (assert_check [‘v’,‘ty’] mk_var_def);

val _ = ml_prog_update open_local_block;

Definition call_frees_def[simp]:
  call_frees tm = holKernel$frees tm
End
val _ = (next_ml_names := ["frees_aux"]);
val res = cml_trans holKernelTheory.frees_def;
val _ = (next_ml_names := ["frees"]);

Definition call_freesin_def[simp]:
  call_freesin acc tm = freesin acc tm
End
val _ = (next_ml_names := ["freesin_aux"]);
val res = cml_trans freesin_def;
val _ = (next_ml_names := ["freesin"]);

Definition call_vfree_in_def[simp]:
  call_vfree_in v tm = vfree_in v tm
End
val _ = (next_ml_names := ["vfree_in_aux"]);
val res = cml_trans holKernelPmatchTheory.vfree_in_def;
val _ = (next_ml_names := ["vfree_in"]);

Definition call_tyvars_def[simp]:
  call_tyvars x = holKernel$tyvars x
End
val _ = (next_ml_names := ["tyvars_aux"]);
val res = cml_trans holKernelTheory.tyvars_def;
val _ = (next_ml_names := ["tyvars"]);

Definition call_type_vars_in_term_def[simp]:
  call_type_vars_in_term tm = type_vars_in_term tm
End
val _ = (next_ml_names := ["type_vars_in_term_aux"]);
val res = cml_trans type_vars_in_term_def;
val _ = (next_ml_names := ["type_vars_in_term"]);

Definition call_variant_def[simp]:
  call_variant avoid v = holKernel$variant avoid v
End
val _ = (next_ml_names := ["variant_aux"]);
val res = cml_trans holKernelTheory.variant_def;
val _ = (next_ml_names := ["variant"]);

val res = cml_trans vsubst_aux_def;

val _ = ml_prog_update open_local_in_block;

val res = cml_trans (assert_check [‘v’,‘tm’] call_vfree_in_def);
val res = cml_trans (assert_check [‘acc’,‘tm’] call_freesin_def);
val res = cml_trans (assert_check [‘tm’] call_frees_def);
val res = cml_trans (assert_check [‘tml’] freesl_def);
val res = cml_trans (assert_check [‘x’] call_tyvars_def);
val res = cml_trans (assert_check [‘tm’] call_type_vars_in_term_def);
val res = cml_trans (assert_check [‘avoid’,‘v’] call_variant_def);

val _ = ml_prog_update open_local_block;

val res = cml_trans (assert_check [‘tm’ ]holKernelPmatchTheory.is_eq_def);

val _ = ml_prog_update open_local_in_block;

val res = cml_trans dest_thm_def;
val res = cml_trans hyp_def;
val res = cml_trans concl_def;

val _ = ml_prog_update open_local_block;

val res = cml_trans_pre "type_cmp_pre type_list_cmp_pre" holKernelTheory.type_cmp_def;
Theorem type_cmp_ind[local]:
  ∀P0 P1.
    (∀t1 t2.
       (∀s1 ts1. t1 = Tyapp s1 ts1 ⇒
          ∀s2 ts2. t2 = Tyapp s2 ts2 ⇒ compare s1 s2 = Equal ⇒
          P1 ts1 ts2) ⇒
       P0 t1 t2) ∧
    (∀l1 l2.
       (∀x xs. l1 = x::xs ⇒
          ∀y ys. l2 = y::ys ⇒
          P0 x y ∧ (type_cmp x y = Equal ⇒ P1 xs ys)) ⇒
       P1 l1 l2) ⇒
    (∀t1 t2. P0 t1 t2) ∧ ∀l1 l2. P1 l1 l2
Proof
  rpt gen_tac >> strip_tac

  >> have ‘∀l. (∀t. MEM t l ⇒ ∀t2. P0 t t2) ⇒ ∀l2. P1 l l2’
  >- (Induct >> rw [])
  >> have ‘∀t t2. P0 t t2’
  >- (ho_match_mp_tac $ TypeBase.induction_of “:type” >> rw [])
  >> simp []
QED

Theorem mlstring_compare_refl[local]:
  ∀s:mlstring. compare s s = Equal
Proof
  assume_tac mlstringTheory.good_cmp_compare
  >> fs [comparisonTheory.good_cmp_def]
QED

Theorem type_cmp_refl[local]:
  (∀t. type_cmp t t = Equal) ∧ (∀ts. type_list_cmp ts ts = Equal)
Proof
  rw [] >> simp [Once type_cmp_def, ptr_eq_def]
QED

Theorem type_cmp_pre[local]:
  (∀t1 t2. type_cmp_pre t1 t2) ∧ (∀ts1 ts2. type_list_cmp_pre ts1 ts2)
Proof
  ho_match_mp_tac type_cmp_ind

  >> rpt strip_tac
  >> once_rewrite_tac [fetch "-" "type_cmp_pre_def"]
  >> rw [] >> gvs []
  >> every_case_tac >> gvs [mlstring_compare_refl, type_cmp_refl]
QED
val _ = type_cmp_pre |> update_precondition;

val res = cml_trans_pre "term_cmp_pre" holKernelTheory.term_cmp_def;

Theorem term_cmp_refl[local]:
  term_cmp t t = Equal
Proof
  simp [Once term_cmp_def, ptr_eq_def]
QED

Theorem term_cmp_pre[local]:
  ∀t1 t2. term_cmp_pre t1 t2
Proof
  Induct >> simp [Once $ fetch "-" "term_cmp_pre_def"]
  >> simp [mlstring_compare_refl, type_cmp_refl, term_cmp_refl]
QED
val _ = term_cmp_pre |> update_precondition;


val res = cml_trans (assert_check [‘ty’] holKernelPmatchTheory.codomain_def);
val res = cml_trans holSyntaxTheory.typeof_def;
val res = cml_trans holKernelTheory.ordav_def;

val res = cml_trans_pre "orda_pre" holKernelTheory.orda_def;

Theorem ordav_refl[local]:
  ∀env v. (∀x y. MEM (x,y) env ⇒ x = y) ⇒ ordav env v v = EQUAL
Proof
  Induct >> simp [ordav_def, term_cmp_refl, FORALL_PROD, DISJ_IMP_THM]
QED

Theorem orda_refl[local]:
  ∀env t. (∀x y. MEM (x,y) env ⇒ x = y) ⇒ orda env t t = EQUAL
Proof
  rw [Once orda_def, ptr_eq_def, EVERY_MEM, FORALL_PROD, term_eq_thm]
QED

Theorem orda_pre[local]:
  ∀t1 env t2. orda_pre env t1 t2
Proof
  Induct
  >> once_rewrite_tac [theorem "orda_pre_def"]
  >> rpt strip_tac
  >> gvs [term_cmp_refl, type_cmp_refl, orda_refl, ordav_refl,
          EVERY_MEM, FORALL_PROD, DISJ_IMP_THM, term_eq_thm]
QED
val _ = orda_pre |> update_precondition;

val res = cml_trans holKernelTheory.term_remove_def;

val res = cml_trans holKernelTheory.term_union_def;

val def = try_def |> cml_m_trans;
val def = holKernelTheory.assoc_def  (* rec *) |> cml_m_trans;
val def = holKernelTheory.map_def    (* rec *) |> cml_m_trans;
val def = holKernelTheory.forall_def (* rec *) |> cml_m_trans;

val _ = ml_prog_update open_local_in_block;

val def = dest_type_def |> assert_check [‘t’] |> cml_m_trans;
val def = dest_vartype_def |> assert_check [‘t’] |> cml_m_trans;
val def = holKernelPmatchTheory.dest_var_def |> assert_check [‘tm’] |> cml_m_trans;
val def = holKernelPmatchTheory.dest_const_def |> assert_check [‘tm’] |> cml_m_trans;
val def = holKernelPmatchTheory.dest_comb_def |> assert_check [‘tm’] |> cml_m_trans;
val def = holKernelPmatchTheory.dest_abs_def |> assert_check [‘tm’] |> cml_m_trans;
val def = holKernelPmatchTheory.rator_def |> assert_check [‘tm’] |> cml_m_trans;
val def = holKernelPmatchTheory.rand_def |> assert_check [‘tm’] |> cml_m_trans;
val def = holKernelPmatchTheory.dest_eq_def |> assert_check [‘tm’] |> cml_m_trans;

val def = holKernelPmatchTheory.mk_abs_def |> assert_check [‘bvar’,‘bod’] |> cml_m_trans;
val def = get_type_arity_def |> assert_check [‘s’] |> cml_m_trans;
val def = mk_type_def |> assert_check [‘tyop’,‘args’] |> cml_m_trans;

val _ = ml_prog_update open_local_block;

val def = bool_ty_def |> cml_trans;
val def = mk_fun_ty_def |> assert_check [‘ty1’,‘ty2’] |> cml_trans;
val def = aty_def |> cml_trans;
val def = bty_def |> cml_trans;

Definition call_type_of_def[simp]:
  call_type_of tm = type_of tm
End
val _ = (next_ml_names := ["type_of_aux"]);
val def = holKernelPmatchTheory.type_of_def |> cml_m_trans; (* PMATCH *)
val _ = (next_ml_names := ["type_of"]);

val def = can_def |> cml_m_trans;
val def = term_image_def |> cml_m_trans_pre "term_image_pre";

Theorem term_image_pre:
  ∀z x y. hypset_ok z ⇒ term_image_pre x y z
Proof
  Induct
  >> once_rewrite_tac [theorem "term_image_pre_def"]
  >> rw []
  >- (fs [holSyntaxExtraTheory.hypset_ok_cons])
  >> simp [
      holKernelProofTheory.term_union_eq_TERM_UNION,
      holSyntaxExtraTheory.TERM_UNION_sing_cons
    ]
QED
val _ = term_image_pre |> update_precondition;


val _ = ml_prog_update open_local_in_block;

val res = cml_m_trans (assert_check [‘tm’] call_type_of_def);
val def = get_const_type_def |> assert_check [‘s’] |> cml_m_trans;
val def = holKernelPmatchTheory.mk_comb_def |> assert_check [‘f’,‘a’] |> cml_m_trans;
val def = mk_const_def |> Q.SPEC ‘n’ |> assert_check [‘n’,‘theta’] |> cml_m_trans;

val _ = ml_prog_update open_local_block;

Definition check_for_dups_def:
  check_for_dups ls cs =
    case ls of
    | [] => st_ex_return ()
    | (x::xs) => if mlstring_mem x cs then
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

val res = cml_m_trans check_for_dups_def
val res = cml_m_trans add_constants_alt

val def = add_def_def |> cml_m_trans

val _ = ml_prog_update open_local_in_block;

val def = new_constant_def |> Q.SPEC ‘n’ |> assert_check [‘n’,‘ty’] |> cml_m_trans

val _ = ml_prog_update open_local_block;

val def = add_type_def |> cml_m_trans

Definition call_new_type_def[simp]:
  call_new_type (n:mlstring, arity:int) =
    if 0 ≤ arity then new_type (n, Num (ABS arity))
    else raise_Failure «negative arity»
End

val _ = next_ml_names := ["new_type_num"];
val def = new_type_def |> cml_m_trans

val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names := ["new_type"];
val def = call_new_type_def |> assert_check [‘n’] |> cml_m_trans

val _ = next_ml_names := ["EQ_MP", "ASSUME"];
val def = holKernelPmatchTheory.EQ_MP_def |> cml_m_trans_pre "eq_mp_pre"
Theorem eq_mp_pre:
  sequent_ok_syn y ⇒ eq_mp_pre st x y
Proof
  rw [definition "eq_mp_pre_def", definition "aconv_pre_def"]
  >> fs [holKernelProofTheory.sequent_ok_syn_def]
  >> match_mp_tac raconv_pre
  >> simp []
QED
val _ = eq_mp_pre |> update_precondition

val def = ASSUME_def |> assert_check [‘tm’] |> cml_m_trans

val def = new_axiom_def |> assert_check [‘tm’] |> cml_m_trans
val def = vsubst_def |> assert_check [‘theta’,‘tm’] |> cml_m_trans

val _ = ml_prog_update open_local_block;

val def = inst_aux_def (* rec *) |> cml_m_trans

val _ = ml_prog_update open_local_in_block;

val def = inst_def |> assert_check [‘tyin’,‘tm’] |> cml_m_trans

val _ = ml_prog_update open_local_block;

val def = safe_mk_eq_def |> assert_check [‘l’,‘r’] |> cml_m_trans
val def = mk_eq_def |> assert_check [‘l’,‘r’] |> cml_m_trans
val def = list_to_hypset_def |> cml_trans

val _ = ml_prog_update open_local_in_block;

val _ = next_ml_names :=
  ["REFL", "TRANS", "MK_COMB", "ABS", "BETA"];
val def = REFL_def |> assert_check [‘tm’] |> cml_m_trans
val def = holKernelPmatchTheory.TRANS_def |> cml_m_trans_pre "trans_pre"

Theorem trans_pre:
  sequent_ok_syn y ⇒ trans_pre st x y
Proof
  rw [definition "trans_pre_def", definition "aconv_pre_def"]
  >> gvs [holKernelProofTheory.sequent_ok_syn_def]
  >> match_mp_tac raconv_pre
  >> simp []
QED
val _ = trans_pre |> update_precondition


val MK_COMB_lemma = prove(
  ``MK_COMB x = case x of (Sequent asl1 c1,Sequent asl2 c2) =>
                  MK_COMB (Sequent asl1 c1,Sequent asl2 c2)``,
  every_case_tac)
  |> CONV_RULE (RAND_CONV (SIMP_CONV std_ss [holKernelPmatchTheory.MK_COMB_def]));
val def = MK_COMB_lemma |> cml_m_trans

val def = holKernelPmatchTheory.ABS_def |> assert_check [‘v’] |> cml_m_trans
(* workaround contamination of translator's guts by DoubleProg.abs *)
Overload abs_v = “abs_1_v”
Theorem abs_v_def = DB.fetch "-" "abs_1_v_def"
Theorem abs_v_thm = DB.fetch "-" "abs_1_v_thm"

val def = holKernelPmatchTheory.BETA_def |> assert_check [‘tm’] |> cml_m_trans

val _ = next_ml_names := ["DEDUCT_ANTISYM_RULE"];
val def = DEDUCT_ANTISYM_RULE_def |> cml_m_trans
val def = new_specification_def |> cml_m_trans
val def = new_basic_definition_def |> assert_check [‘tm’] |> cml_m_trans

val _ = next_ml_names := ["INST_TYPE", "INST"];
val def = (INST_TYPE_def |> SIMP_RULE std_ss [LET_DEF]) |> assert_check [‘theta’]
          |> cml_m_trans_pre "inst_type_pre"
Theorem inst_type_pre:
  sequent_ok_syn y ⇒ inst_type_pre st x y
Proof
  rw [definition "inst_type_pre_def"]
  >> match_mp_tac term_image_pre
  >> fs [holKernelProofTheory.sequent_ok_syn_def]
QED
val _ = inst_type_pre |> update_precondition

val def = (INST_def |> SIMP_RULE std_ss [LET_DEF]) |> assert_check [‘theta’]
          |> cml_m_trans_pre "inst_pre"
Theorem inst_pre:
  sequent_ok_syn y ⇒ inst_pre st x y
Proof
  rw [definition "inst_pre_def"]
  >> match_mp_tac term_image_pre
  >> fs [holKernelProofTheory.sequent_ok_syn_def]
QED
val _ = inst_pre |> update_precondition

val def = new_basic_type_definition_def |> assert_check [‘tyname’,‘absname’,‘repname’]  |> cml_m_trans

val _ = ml_prog_update open_local_block;

val def = list_to_hypset_def |> cml_trans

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

val def = cml_m_trans axioms_eq;
val def = cml_m_trans types_eq;
val def = cml_m_trans constants_eq;

(* The kernel module is closed in subsequent script files:
   ml_hol_kernelProgScript.sml and candle_kernelProgScript.sml *)

val _ = Globals.max_print_depth := 10;
val _ = print_asts := false;
