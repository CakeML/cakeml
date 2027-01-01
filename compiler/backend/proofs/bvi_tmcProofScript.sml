(*
  Correctness proof for bvi_tailrec
*)
Theory bvi_tmcProof
Ancestors
  bvi_tmc bviProps bviSem bvlSem[qualified] backend_common[qualified]
Libs
  preamble

val s = “s : (num # γ, 'ffi) bviSem$state”;

Overload in_ns_3[local] = “λn. n MOD bvl_to_bvi_namespaces = 3”

Inductive v_rel:
[~Number:]
  ∀f i. v_rel f (Number i) (Number i)
[~Word64:]
  ∀f w. v_rel f (Word64 w) (Word64 w)
[~Block:]
  ∀f n xs ys.
    LIST_REL (v_rel f) xs ys ⇒
    v_rel f (Block n xs) (Block n ys)
[~CodePtr:]
  ∀f n. v_rel f (CodePtr n) (CodePtr n)
[~RefPtr:]
  ∀f n m b.
    FLOOKUP f n = SOME m ⇒
    v_rel f (RefPtr b n) (RefPtr b m)
End

Inductive ref_rel:
[~ByteArray:]
  ref_rel f (ByteArray b bs) (ByteArray b bs)
[~ValueArray:]
  LIST_REL (v_rel f) xs ys ⇒
  ref_rel f (ValueArray xs) (ValueArray ys)
[~Thunk:]
  v_rel f x y ⇒
  ref_rel f (Thunk tm x) (Thunk tm y)
End

Definition env_rel_def:
  env_rel opt f env1 env2 <=>
  ∃xs ys.
    env2 = xs ++ ys ∧
    LIST_REL (v_rel f) env1 xs ∧
    (opt ⇒
      LENGTH ys = 2 ∧
      ∃hole_ptr hole_idx.
        EL 0 ys = RefPtr F hole_ptr ∧
        EL 1 ys = Number hole_idx ∧
        backend_common$small_enough_int hole_idx)
End

Definition no_mutcons_op_def:
  no_mutcons_op op ⇔ ∀tag i. op ≠ MemOp (MutCons tag i)
End

Definition no_mutcons_def[simp]:
  (no_mutcons (Var n) ⇔ T) ∧
  (no_mutcons (If x1 x2 x3) ⇔ no_mutcons x1 ∧ no_mutcons x2 ∧ no_mutcons x3) ∧
  (no_mutcons (Let xs x) ⇔ EVERY no_mutcons xs ∧ no_mutcons x) ∧
  (no_mutcons (Raise x) ⇔ no_mutcons x) ∧
  (no_mutcons (Tick x) ⇔ no_mutcons x) ∧
  (no_mutcons (Call ticks dest xs handler) ⇔
     EVERY no_mutcons xs ∧ (case handler of NONE => T | SOME x => no_mutcons x)) ∧
  (no_mutcons (Force loc n) ⇔ T) ∧
  (no_mutcons (LetCall rets ticks dest xs y) ⇔ EVERY no_mutcons xs ∧ no_mutcons y) ∧
  (no_mutcons (Return xs) ⇔ EVERY no_mutcons xs) ∧
  (no_mutcons (Join k x y) ⇔ no_mutcons x ∧ no_mutcons y) ∧
  (no_mutcons (Exit k xs) ⇔ EVERY no_mutcons xs) ∧
  (no_mutcons (Op op xs) ⇔ no_mutcons_op op ∧ EVERY no_mutcons xs)
Termination
  WF_REL_TAC ‘measure exp_size’
End

Definition code_rel_def:
  code_rel c1 c2 ⇔
    ∀loc arity exp md.
      lookup loc c1 = SOME (arity, exp, md) ⇒
      no_mutcons exp ∧
      ∃n.
        (compile_exp loc n arity exp = NONE ⇒
         lookup loc c2 = SOME (arity, exp, md)) ∧
        ∀wrap work.
          compile_exp loc n arity exp = SOME (wrap,work) ⇒
          lookup loc c2 = SOME (arity, wrap, md) ∧
          lookup n c2 = SOME (arity + 2, work, add_annotation BVI_Worker md)
End

Theorem code_rel_domain:
   ∀c1 c2.
     code_rel c1 c2 ⇒ domain c1 ⊆ domain c2
Proof
  rw [code_rel_def, SUBSET_DEF]
  >> CCONTR_TAC >> fs []
  >> Cases_on `lookup x c1`
  >- fs [lookup_NONE_domain]
  >> fs [GSYM lookup_NONE_domain]
  >> rename1 `SOME z`
  >> PairCases_on `z`
  >> rename [‘lookup x c1 = SOME (arity,exp,md)’]
  >> first_x_assum drule
  >> strip_tac >> pop_assum mp_tac
  >> fs [compile_exp_def]
  >> rpt strip_tac
  >> CASE_TAC >> fs []
QED

Definition free_names_def:
  free_names n (name: num) ⇔ ∀k. n + bvl_to_bvi_namespaces*k ≠ name
End

Definition namespace_rel_def:
  namespace_rel (c1:'a spt) (c2:'a spt) ⇔
    (∀n. n ∈ domain c2 ∧ bvl_num_stubs ≤ n ⇒ if in_ns_3 n then n ∉ domain c1 else n ∈ domain c1) ∧
    (∀n. n ∈ domain c1 ∧ bvl_num_stubs ≤ n ⇒ ¬(in_ns_3 n)) ∧
    (∀n. n ∈ domain c2 ∧ n < bvl_num_stubs ⇒ n ∈ domain c1)
End

(* This should say: expression in prog satisfies no-mutblock property *)
Definition input_condition_def:
  input_condition next prog ⇔
    EVERY (free_names next o FST) prog ∧
    EVERY (no_mutcons o FST o SND o SND) prog ∧
    ALL_DISTINCT (MAP FST prog) ∧
    EVERY ($~ o in_ns_3 o FST) (FILTER ((<=) bvl_num_stubs o FST) prog) ∧
    bvl_num_stubs ≤ next ∧ in_ns_3 next
End

Definition state_ref_rel_def:
  state_ref_rel f (s_refs : num |-> bvlSem$v ref) (t_refs : num |-> bvlSem$v ref) ⇔
    FDOM f = FDOM s_refs ∧
    ∀i v.
      FLOOKUP s_refs i = SOME v ⇒
       ∃j w. FLOOKUP f i = SOME j ∧
             ref_rel f v w ∧
             FLOOKUP t_refs j = SOME w
End

Definition fmap_inj_def:
  fmap_inj (f : num |-> num) ⇔
    ∀p1 p2 q. FLOOKUP f p1 = SOME q ∧ FLOOKUP f p2 = SOME q ⇒ p1 = p2
End

Theorem fmap_inj_FEMPTY[simp]:
  fmap_inj FEMPTY
Proof
  rw [fmap_inj_def]
QED

Theorem fmap_inj_update:
  ∀f k v.
    fmap_inj f ∧ v ∉ FRANGE f ⇒
    fmap_inj (f⟨k ↦ v⟩)
Proof
  rw [fmap_inj_def, FLOOKUP_SIMP]
  >> gvs [AllCaseEqs ()]
  >> gvs [FRANGE_FLOOKUP]
QED

Definition state_rel_def:
  state_rel f s (t:('a,'ffi) bviSem$state) ⇔
    state_ref_rel f s.refs t.refs ∧
    t.clock = s.clock ∧
    t.arch_width = s.arch_width ∧
    OPTREL (λp p'. FLOOKUP f p = SOME p') s.global t.global ∧
    t.ffi = s.ffi ∧
    t.compile_oracle = state_co compile_each s.compile_oracle ∧
    s.compile = state_cc compile_each t.compile ∧
    code_rel s.code t.code ∧
    namespace_rel s.code t.code ∧
    (∀n. let ((next,cfg),prog) = s.compile_oracle n in
            input_condition next prog) ∧
    (∀n. n ∈ domain t.code ∧ in_ns_3 n ⇒ n < FST(FST(s.compile_oracle 0))) ∧
    fmap_inj f ∧
    t.ptr_eq_oracle = s.ptr_eq_oracle
End

(* Structural facts about compile_each and the namespace allocation.
   These follow bvi_tailrecProof; they only depend on the recursion shape of
   compile_each (NONE keeps an entry, SOME emits wrapper + worker). *)

Theorem more_free_names[local]:
  free_names n name ⇒ free_names (n + bvl_to_bvi_namespaces) name
Proof
  fs [free_names_def] >> rpt strip_tac
  >> first_x_assum (qspec_then `k + 1` mp_tac) >> strip_tac >> rw []
QED

Theorem is_free_name[local]:
  free_names n name ⇒ n ≠ name
Proof
  fs [free_names_def] >> strip_tac
  >> first_x_assum (qspec_then `0` mp_tac) >> strip_tac >> rw []
QED

Theorem EVERY_free_names_SUCSUC[local]:
  ∀xs. EVERY (free_names n o FST) xs ⇒
       EVERY (free_names (n + bvl_to_bvi_namespaces) o FST) xs
Proof
  Induct >> strip_tac >> fs [] >> strip_tac >> imp_res_tac more_free_names
QED

Theorem EVERY_free_names_thm[local]:
  EVERY (free_names next o FST) prog ∧ lookup loc (fromAList prog) = SOME x ⇒
  free_names next loc
Proof
  rw [lookup_fromAList, EVERY_MEM] >> imp_res_tac ALOOKUP_MEM
  >> first_x_assum (qspec_then `(loc, x)` mp_tac) >> rw []
QED

Theorem free_names_mult_F[local,simp]:
  free_names n (n + k * bvl_to_bvi_namespaces) ⇔ F
Proof
  simp [free_names_def] >> qexists_tac `k` >> simp []
QED

Theorem free_names_refl_F[local,simp]:
  free_names n n ⇔ F
Proof
  simp [free_names_def] >> qexists_tac `0` >> simp []
QED

Theorem free_names_succ_F[local,simp]:
  free_names n (n + (bvl_to_bvi_namespaces + k * bvl_to_bvi_namespaces)) ⇔ F
Proof
  simp [free_names_def] >> qexists_tac `k + 1` >> simp []
QED

Theorem rewrite_wrapper_NONE_irrel[local]:
  ∀loc lo1 n exp lo2.
    rewrite_wrapper loc lo1 n exp = NONE ⇒ rewrite_wrapper loc lo2 n exp = NONE
Proof
  recInduct bvi_tmcTheory.rewrite_wrapper_ind
  >> rw [bvi_tmcTheory.rewrite_wrapper_def]
  >> gvs [AllCaseEqs ()] >> every_case_tac >> gvs []
  >> metis_tac [option_CASES, NOT_SOME_NONE, optionTheory.option_nchotomy]
QED

Theorem compile_exp_next_addr[local]:
  compile_exp loc next args exp = NONE ⇒
  compile_exp loc (next + bvl_to_bvi_namespaces) args exp = NONE
Proof
  fs [bvi_tmcTheory.compile_exp_def] >> every_case_tac >> gvs []
  >> metis_tac [rewrite_wrapper_NONE_irrel, NOT_SOME_NONE]
QED

Theorem compile_exp_SOME_irrel[local]:
  compile_exp loc next args exp = SOME w ⇒
  ∃w'. compile_exp loc next2 args exp = SOME w'
Proof
  fs [bvi_tmcTheory.compile_exp_def] >> every_case_tac >> gvs []
  >> metis_tac [rewrite_wrapper_NONE_irrel, NOT_SOME_NONE, optionTheory.option_CASES]
QED

Theorem compile_each_LENGTH:
  ∀n prog. LENGTH (SND (compile_each n prog)) ≥ LENGTH prog
Proof
  recInduct bvi_tmcTheory.compile_each_ind >> conj_tac
  >- fs [bvi_tmcTheory.compile_each_def]
  >> rw [] >> Cases_on `compile_exp loc next arity exp` >> fs []
  >- (fs [bvi_tmcTheory.compile_each_def] >> pairarg_tac >> fs [])
  >> PairCases_on `x` >> fs [bvi_tmcTheory.compile_each_def] >> pairarg_tac >> fs []
QED

Theorem compile_each_next_mono:
  ∀n xs n1 ys. compile_each n xs = (n1,ys) ⇒ ∃k. n1 = n + bvl_to_bvi_namespaces * k
Proof
  recInduct bvi_tmcTheory.compile_each_ind >> rw [bvi_tmcTheory.compile_each_def]
  >> rpt (pairarg_tac >> fs [bvlPropsTheory.case_eq_thms]) >> rveq >> fs []
  >> TRY (qexists_tac `0` >> simp [] >> NO_TAC)
  >> TRY (qexists_tac `k` >> simp [] >> NO_TAC)
  >> TRY (qexists_tac `k+1` >> simp [] >> NO_TAC)
QED

Theorem compile_prog_next_mono:
  ∀b n xs n1 ys. compile_prog b n xs = (n1,ys) ⇒ ∃k. n1 = n + bvl_to_bvi_namespaces * k
Proof
  rpt gen_tac \\ Cases_on `b` \\ gvs [bvi_tmcTheory.compile_prog_def]
  >- (strip_tac \\ imp_res_tac compile_each_next_mono \\ qexists_tac `k` \\ simp [])
  \\ rw [] \\ qexists_tac `0` \\ simp []
QED

Theorem compile_each_MEM:
  compile_each n xs = (n1,ys) /\ MEM e (MAP FST ys) ==>
  MEM e (MAP FST xs) \/ (n <= e /\ e < n1 /\ (∃k. e = n + k * bvl_to_bvi_namespaces))
Proof
  qspec_tac (`e`,`e`) >> qspec_tac (`n1`,`n1`) >> qspec_tac (`ys`,`ys`)
  >> qspec_tac (`n`,`n`) >> qspec_tac (`xs`,`xs`) >> Induct
  >- fs [bvi_tmcTheory.compile_each_def]
  >> gen_tac >> PairCases_on `h` >> rename1 `(name, arity, exp, md)`
  >> simp [bvi_tmcTheory.compile_each_def] >> rpt gen_tac
  >> rpt (pairarg_tac >> fs []) >> PURE_CASE_TAC >> fs []
  >> TRY (PURE_CASE_TAC >> fs []) >> fs [MEM_MAP, PULL_EXISTS, FORALL_PROD]
  >> rpt strip_tac >> rveq >> fs [] >> TRY (metis_tac []) >> rveq
  >> imp_res_tac compile_each_next_mono >> fs []
  >> first_x_assum drule
  >> TRY (simp [backend_commonTheory.bvl_to_bvi_namespaces_def] >> rw []
          >> rpt disj2_tac >> qexists_tac `0` >> simp [] >> NO_TAC)
  >> disch_then drule >> strip_tac >- metis_tac []
  >> fs [] >> rpt disj2_tac >> qexists_tac `k'' + 1` >> simp []
QED

Theorem compile_prog_MEM:
  compile_prog b n xs = (n1,ys) /\ MEM e (MAP FST ys) ==>
  MEM e (MAP FST xs) \/ (n <= e /\ e < n1 /\ (∃k. e = n + k * bvl_to_bvi_namespaces))
Proof
  rw [bvi_tmcTheory.compile_prog_def] \\ gvs []
  \\ metis_tac [compile_each_MEM]
QED

Theorem compile_each_intro[local]:
  ∀xs n ys n1 name.
    ¬MEM name (MAP FST xs) ∧ free_names n name ∧
    compile_each n xs = (n1, ys) ⇒
      ¬MEM name (MAP FST ys) ∧ free_names n1 name
Proof
  Induct >- fs [bvi_tmcTheory.compile_each_def]
  >> gen_tac >> PairCases_on `h` >> rpt gen_tac >> simp [bvi_tmcTheory.compile_each_def]
  >> rpt (pairarg_tac >> fs []) >> PURE_TOP_CASE_TAC >> fs []
  >- (rpt strip_tac >> rveq >> fs [] >> metis_tac [])
  >> PURE_CASE_TAC >> fs [] >> rpt strip_tac >> rveq >> fs []
  >> metis_tac [is_free_name, more_free_names]
QED

Theorem compile_each_ALL_DISTINCT:
  compile_each n xs = (n1,ys) /\ ALL_DISTINCT (MAP FST xs) /\
  EVERY (free_names n o FST) xs ==>
  ALL_DISTINCT (MAP FST ys) /\ EVERY (free_names n1 o FST) ys
Proof
  qspec_tac (`n1`,`n1`) >> qspec_tac (`ys`,`ys`) >> qspec_tac (`n`,`n`)
  >> qspec_tac (`xs`,`xs`) >> Induct >- fs [bvi_tmcTheory.compile_each_def]
  >> gen_tac >> PairCases_on `h` >> rename1 `(name, arity, exp, md)`
  >> simp [bvi_tmcTheory.compile_each_def] >> rpt gen_tac
  >> rpt (pairarg_tac >> fs []) >> PURE_CASE_TAC >> fs []
  >- (rpt strip_tac >> fs [] >> rveq >> qpat_x_assum `_ = (_, ys'')` kall_tac
      >> res_tac >> simp [MAP] >> metis_tac [more_free_names, compile_each_intro])
  >> PURE_CASE_TAC >> fs [] >> reverse (rpt strip_tac) >> rveq
  >> fs [is_free_name] >> imp_res_tac EVERY_free_names_SUCSUC >> res_tac >> simp []
  >- (fs [free_names_def] >> imp_res_tac compile_each_next_mono >> rveq >> fs []
      >> `bvl_to_bvi_namespaces ≠ 0` by EVAL_TAC >> CCONTR_TAC >> fs [] >> rveq >> fs []
      >> first_x_assum (qspec_then `k+k''+1` mp_tac) >> simp [])
  >> reverse conj_tac
  >- (CCONTR_TAC >> fs [] >> drule (GEN_ALL compile_each_MEM) >> disch_then drule
      >> simp [MEM_MAP] >> fs [EVERY_MEM] >> `0 < bvl_to_bvi_namespaces` by EVAL_TAC >> fs []
      >> gen_tac >> Cases_on `MEM y xs` >> fs [] >> res_tac >> fs [is_free_name])
  >> CCONTR_TAC >> fs [] >> drule (GEN_ALL compile_each_MEM) >> disch_then drule
  >> simp [MEM_MAP] >> metis_tac [compile_each_intro, more_free_names]
QED

Theorem compile_prog_ALL_DISTINCT:
  compile_prog b n xs = (n1,ys) /\ ALL_DISTINCT (MAP FST xs) /\
  EVERY (free_names n o FST) xs ==>
  ALL_DISTINCT (MAP FST ys) /\ EVERY (free_names n1 o FST) ys
Proof
  rw [bvi_tmcTheory.compile_prog_def] \\ gvs []
  \\ metis_tac [compile_each_ALL_DISTINCT]
QED

Theorem compile_each_namespace_rel:
  compile_each next prog = (next1,prog2) ∧ in_ns_3 next ∧ bvl_num_stubs ≤ next ∧
  EVERY ($~ o in_ns_3 o FST) (FILTER ((<=) bvl_num_stubs o FST) prog) ⇒
  namespace_rel (fromAList prog) (fromAList prog2)
Proof
  rw [namespace_rel_def,EVERY_MEM,domain_fromAList,MEM_MAP,PULL_EXISTS,MEM_FILTER]
  >> imp_res_tac compile_each_MEM >> fs [MEM_MAP,PULL_EXISTS]
  >> res_tac >> fs [] >> fs [backend_commonTheory.bvl_to_bvi_namespaces_def]
  >> CCONTR_TAC >> fs []
  >> (metis_tac []
      ORELSE (qpat_x_assum `FST _ = _` (assume_tac o SYM) >> fs []
              >> last_x_assum drule
              >> rpt (qpat_x_assum `_ + _ = FST _` (assume_tac o SYM) >> fs [])))
QED

Theorem namespace_rel_union:
  namespace_rel x y ∧ namespace_rel t s ∧ DISJOINT (domain s) (domain y) ⇒
  namespace_rel (union x t) (union y s)
Proof
  rw [namespace_rel_def,domain_union,IN_DISJOINT] >> metis_tac []
QED

Theorem code_rel_union:
  code_rel x y ∧ code_rel t s ∧ DISJOINT (domain s) (domain y) ⇒
  code_rel (union x t) (union y s)
Proof
  rw [code_rel_def,lookup_union] >> fs [bvlPropsTheory.case_eq_thms]
  >> res_tac >> fs [] >> TRY (qexists_tac `n` >> simp [])
  >> fs [IN_DISJOINT,IN_DIFF,domain_lookup]
  >> metis_tac [option_nchotomy, NOT_SOME_NONE]
QED

Theorem state_rel_code_rel:
  state_rel f s t ⇒ code_rel s.code t.code
Proof
  rw [state_rel_def]
QED

Theorem compile_each_untouched[local]:
  ∀next prog prog2 loc exp arity md.
    free_names next loc ∧ lookup loc (fromAList prog) = SOME (arity, exp, md) ∧
    compile_exp loc next arity exp = NONE ∧
    compile_each next prog = (next1, prog2) ⇒
      lookup loc (fromAList prog2) = SOME (arity, exp, md)
Proof
  ho_match_mp_tac bvi_tmcTheory.compile_each_ind >> rw []
  >> fs [fromAList_def, lookup_def]
  >> Cases_on `loc' = loc` >> rw []
  >- (Cases_on `lookup loc (fromAList xs)` >> fs [bvi_tmcTheory.compile_each_def]
      >> rpt (pairarg_tac >> fs []) >> rfs [] >> rw [] >> simp [fromAList_def])
  >> fs [lookup_insert]
  >> Cases_on `compile_exp loc next arity exp` >> fs []
  >- (fs [bvi_tmcTheory.compile_each_def] >> pairarg_tac >> fs [] >> rw []
      >> fs [fromAList_def, lookup_insert])
  >> PairCases_on `x` >> imp_res_tac more_free_names >> imp_res_tac compile_exp_next_addr
  >> fs [bvi_tmcTheory.compile_each_def] >> pairarg_tac >> fs [] >> rw []
  >> fs [fromAList_def, lookup_insert]
  >> first_x_assum drule >> disch_then drule
  >> rw [fromAList_def, lookup_insert, is_free_name]
QED

Theorem compile_each_touched[local]:
  ∀next prog prog2 loc exp arity md.
    ALL_DISTINCT (MAP FST prog) ∧ EVERY (free_names next o FST) prog ∧
    free_names next loc ∧ lookup loc (fromAList prog) = SOME (arity, exp, md) ∧
    (∃w. compile_exp loc next arity exp = SOME w) ∧
    compile_each next prog = (next1, prog2) ⇒
      ∃k. ∀wrap work.
        compile_exp loc (next + bvl_to_bvi_namespaces * k) arity exp = SOME (wrap, work) ⇒
          lookup loc (fromAList prog2) = SOME (arity, wrap, md) ∧
          lookup (next + bvl_to_bvi_namespaces * k) (fromAList prog2) = SOME (arity + 2, work, add_annotation BVI_Worker md)
Proof
  ho_match_mp_tac bvi_tmcTheory.compile_each_ind >> rw []
  >> fs [fromAList_def, lookup_def]
  >> pop_assum mp_tac >> simp [bvi_tmcTheory.compile_each_def]
  >> rpt (pairarg_tac >> fs []) >> PURE_TOP_CASE_TAC >> fs []
  >- (strip_tac >> rveq
      >> `loc' ≠ loc` by (CCONTR_TAC >> gvs [lookup_insert])
      >> gvs [lookup_insert]
      >> first_x_assum drule >> rpt (disch_then drule) >> impl_tac >- metis_tac []
      >> strip_tac >> qexists_tac `k` >> rw []
      >> `next + k * bvl_to_bvi_namespaces ≠ loc` by (fs [free_names_def] >> metis_tac [MULT_COMM])
      >> gvs [fromAList_def, lookup_insert])
  >> PairCases_on `x` >> strip_tac >> rveq >> Cases_on `loc' = loc`
  >- (rveq >> gvs [lookup_insert] >> qexists_tac `0` >> rw []
      >> gvs [fromAList_def, lookup_insert])
  >> gvs [lookup_insert]
  >> `∃w2. compile_exp loc' (next + bvl_to_bvi_namespaces) arity' exp' = SOME w2`
       by metis_tac [compile_exp_SOME_irrel]
  >> `free_names (next + bvl_to_bvi_namespaces) loc'` by imp_res_tac more_free_names
  >> `EVERY (free_names (next + bvl_to_bvi_namespaces) o FST) prog`
       by imp_res_tac EVERY_free_names_SUCSUC
  >> qpat_x_assum `∀a b c d. _` (qspecl_then [`loc'`,`exp'`,`arity'`,`md'`] mp_tac)
  >> impl_tac >- gvs []
  >> strip_tac >> qexists_tac `k + 1`
  >> `loc' ≠ next` by metis_tac [is_free_name]
  >> `next + bvl_to_bvi_namespaces * (k + 1) ≠ loc`
       by (qpat_x_assum `free_names next loc` mp_tac >> simp [free_names_def]
           >> disch_then (qspec_then `k + 1` mp_tac) >> simp [])
  >> `bvl_to_bvi_namespaces ≠ 0` by EVAL_TAC
  >> gvs []
  >> rw []
  >> qpat_x_assum `∀wrap work. _ ⇒ _` (qspecl_then [`wrap`,`work`] mp_tac)
  >> gvs [arithmeticTheory.MULT_CLAUSES, arithmeticTheory.LEFT_ADD_DISTRIB]
  >> rw [] >> gvs [arithmeticTheory.MULT_CLAUSES, arithmeticTheory.LEFT_ADD_DISTRIB]
QED

Theorem compile_each_code_rel:
  compile_each next prog = (next1, prog2) ∧ ALL_DISTINCT (MAP FST prog) ∧
  EVERY (free_names next o FST) prog ∧ EVERY (no_mutcons o FST o SND o SND) prog ⇒
  code_rel (fromAList prog) (fromAList prog2)
Proof
  rw [code_rel_def]
  >- (gvs [lookup_fromAList] >> imp_res_tac ALOOKUP_MEM
      >> fs [EVERY_MEM] >> res_tac >> fs [])
  >> `free_names next loc` by (drule EVERY_free_names_thm >> disch_then drule >> simp [])
  >> Cases_on `compile_exp loc next arity exp`
  >- (qexists_tac `next` >> rw []
      >- (drule compile_each_untouched >> rpt (disch_then drule) >> simp [])
      >> gvs [])
  >> PairCases_on `x`
  >> `∃w. compile_exp loc next arity exp = SOME w` by metis_tac []
  >> drule compile_each_touched >> rpt (disch_then drule)
  >> strip_tac
  >> first_x_assum (qspecl_then [`next1`,`prog2`] mp_tac) >> impl_tac >- gvs []
  >> strip_tac >> qexists_tac `next + bvl_to_bvi_namespaces * k` >> rw []
  >- (`∃w'. compile_exp loc (next + bvl_to_bvi_namespaces * k) arity exp = SOME w'`
        by metis_tac [compile_exp_SOME_irrel] >> gvs [])
  >> first_x_assum drule >> simp []
QED

Definition eor_rel_def[simp]:
  (eor_rel f (Exn v1) (Exn v2) ⇔ v_rel f v1 v2) ∧
  (eor_rel f (Ret vs1) (Ret vs2) ⇔ LIST_REL (v_rel f) vs1 vs2) ∧
  (eor_rel f (Jump n1 vs1) (Jump n2 vs2) ⇔
     n1 = n2 ∧ LIST_REL (v_rel f) vs1 vs2) ∧
  (eor_rel f _ _ ⇔ F)
End

Definition opt_res_rel_def:
  opt_res_rel f (r1 : (v list, exn_or_ret) result) (r2 : (v list, exn_or_ret) result) =
  case (r1,r2) of
  | (Rval v1,Rval [Block 0 []]) => T
  | (Rerr e1,Rerr e2) => exc_rel (eor_rel f) e1 e2
  | _ => F
End

Theorem v_rel_submap:
  ∀f v1 v2 f'. v_rel f v1 v2 ∧ f SUBMAP f' ⇒ v_rel f' v1 v2
Proof
  Induct_on ‘v_rel’
  >> rpt strip_tac
  >> simp [Once v_rel_cases]
  >- gvs [LIST_REL_EL_EQN]
  >> drule_all FLOOKUP_SUBMAP
  >> fs []
QED

Theorem list_rel_submap:
  LIST_REL (v_rel f) env1 env2 ∧ f SUBMAP f' ⇒ LIST_REL (v_rel f') env1 env2
Proof
  Induct_on ‘LIST_REL (v_rel f) env1 env2’ using LIST_REL_ind
  >> rpt strip_tac
  >> gvs [LIST_REL_def]
  >> irule v_rel_submap
  >> first_x_assum $ irule_at Any
  >> gvs []
QED

Theorem env_rel_submap:
  env_rel opt f env1 env2 ∧ f SUBMAP f' ⇒ env_rel opt f' env1 env2
Proof
  strip_tac
  >> gvs [env_rel_def]
  >> qexistsl [‘xs’, ‘ys’]
  >> gvs []
  >> irule list_rel_submap
  >> first_x_assum $ irule_at Any
  >> gvs []
QED

Theorem env_rel_relax_opt:
  ∀opt f env1 env2.
    env_rel opt f env1 env2 ⇒
    env_rel F f env1 env2
Proof
  rw [env_rel_def]
  >> qexists ‘xs’
  >> gvs []
QED

Theorem env_rel_cons:
  env_rel opt f env1 env2 ∧
  v_rel f a b ⇒
  env_rel opt f (a::env1) (b::env2)
Proof
  rw [env_rel_def]
  >> qexistsl [‘b::xs’, ‘ys’]
  >> gvs []
QED

Theorem env_rel_append:
  env_rel opt f env1 env2 ∧
  LIST_REL (v_rel f) a b ⇒
  env_rel opt f (a ++ env1) (b ++ env2)
Proof
  rw []
  >> gvs [env_rel_def]
  >> qexistsl [‘b ++ xs’, ‘ys’]
  >> gvs [LIST_REL_APPEND_suff]
QED

Theorem env_rel_length_opt:
  ∀f env1 env2.
    env_rel T f env1 env2 ⇒
    LENGTH env2 = LENGTH env1 + 2
Proof
  rw [env_rel_def]
  >> drule LIST_REL_LENGTH
  >> gvs [APPEND_LENGTH_EQ]
QED

(* not a strict equality anymore! *)
Theorem env_rel_length_non_opt:
  ∀f env1 env2.
    env_rel F f env1 env2 ⇒
    LENGTH env2 >= LENGTH env1
Proof
  rw [env_rel_def]
  >> drule LIST_REL_LENGTH
  >> gvs []
QED

Theorem env_rel_length:
  ∀opt f env1 env2.
    env_rel opt f env1 env2 ⇒
    LENGTH env2 >= LENGTH env1
Proof
  rw []
  >> Cases_on ‘opt’
  >- (drule env_rel_length_opt >> gvs [])
  >> drule env_rel_length_non_opt >> gvs []
QED

Theorem env_rel_extras_opt:
  ∀f env env'.
    env_rel T f env env' ⇒
    ∃hole_ptr hole_idx.
      env'❲LENGTH env❳ = RefPtr F hole_ptr ∧
      env'❲LENGTH env + 1❳ = Number hole_idx
Proof
  rw [env_rel_def]
  >> drule LIST_REL_LENGTH
  >> strip_tac
  >> gvs [EL_APPEND_EQN]
QED

Theorem env_rel_el_v_rel:
  ∀opt f env1 env2 n.
    env_rel opt f env1 env2 ∧
    n < LENGTH env1 ⇒
    v_rel f env1❲n❳ env2❲n❳
Proof
  rw []
  >> gvs [env_rel_def]
  >> drule LIST_REL_LENGTH
  >> strip_tac
  >> ‘n < LENGTH xs’ by gvs []
  >> gvs [EL_APPEND_EQN, LIST_REL_EL_EQN]
QED

Theorem env_rel_strip_extras:
  ∀f env1 env2.
    env_rel T f env1 env2 ⇒
    ∃env2' hole_ptr hole_idx.
      env_rel F f env1 env2' ∧
      env2 = env2' ++ [RefPtr F hole_ptr; Number hole_idx] ∧
      backend_common$small_enough_int hole_idx
Proof
  rw []
  >> gvs [env_rel_def]
  >> qexistsl [‘xs’, ‘hole_ptr’, ‘hole_idx’]
  >> gvs []
  >> conj_tac
  >- (qexistsl [‘xs’, ‘[]’] >> gvs [])
  >> gvs []
  >> gvs [LENGTH_EQ_NUM_compute]
QED

Theorem state_rel_dec:
  ∀n t f s s'.
    state_rel f s s' ∧
    s.clock = SUC n ∧
    s'.clock = SUC n ∧
    SUC n >= t ⇒
    state_rel f (dec_clock t s) (dec_clock t s')
Proof
  rw [] >> gvs [state_rel_def, dec_clock_def]
QED

Theorem state_rel_with_clock:
  ∀n f s s'.
    state_rel f s s' ⇒
    state_rel f (s with clock := n) (s' with clock := n)
Proof
  rw [state_rel_def]
QED

Theorem state_ref_rel_filled:
  ∀f refs refs' k v.
    state_ref_rel f refs refs' ∧
    k ∉ FRANGE f ⇒
    state_ref_rel f refs refs'⟨k ↦ v⟩
Proof
  rw [state_ref_rel_def]
  >> gvs [FLOOKUP_SIMP]
  >> first_x_assum drule
  >> strip_tac
  >> gvs []
  >> first_assum $ irule_at Any
  >> IF_CASES_TAC >> gvs []
  >> gvs [FLOOKUP_DEF, FRANGE_DEF]
QED

Theorem state_rel_filled:
  ∀f s s' k v.
    state_rel f s s' ∧
    k ∉ FRANGE f ⇒
    state_rel f s (s' with refs := s'.refs⟨k ↦ v⟩)
Proof
  rw [state_rel_def]
  >> irule state_ref_rel_filled
  >> gvs []
QED

Definition hole_has_val_def:
  hole_has_val (f : num |-> num) (env1 : v list) (env2 : v list) (refs : num |-> v ref) c ⇔
  LENGTH env2 = LENGTH env1 + 2 ∧
  ∃hole_ptr tag finalised left right.
    env2❲LENGTH env1❳ = RefPtr F hole_ptr ∧
    env2❲LENGTH env1 + 1❳ = Number (&LENGTH left) ∧
    backend_common$small_enough_int (&LENGTH left) ∧
    hole_ptr ∉ FRANGE f ∧
    FLOOKUP refs hole_ptr = SOME (MutBlock tag finalised left c right)
End

Definition holes_unchanged_except_def:
  holes_unchanged_except f refs refs' changed ⇔
    ∀ptr tag finalised left child right.
       ptr ∉ FRANGE f ∧
       FLOOKUP refs ptr = SOME (MutBlock tag finalised left child right) ⇒
       ∃finalised' child'.
         FLOOKUP refs' ptr = SOME (MutBlock tag finalised' left child' right) ∧
         (ptr ∉ changed ⇒ child = child')
End

Definition hole_not_finalised_def:
  hole_not_finalised refs ptr ⇔
    ∃tag left child right.
      FLOOKUP refs ptr = SOME (MutBlock tag F left child right)
End

Definition holes_still_not_finalised_def:
  holes_still_not_finalised f (refs :β |-> γ ref) (refs' :β |-> γ ref) ⇔
    ∀ptr.
      ptr ∉ FRANGE f ∧
      hole_not_finalised refs ptr ⇒
      hole_not_finalised refs' ptr
End

Theorem holes_still_not_finalised_refl:
  ∀f refs.
    holes_still_not_finalised f refs refs
Proof
  rw []
  >> gvs [holes_still_not_finalised_def]
QED

Theorem holes_still_not_finalised_ins:
  ∀f refs refs' ptr tag l c r.
    holes_still_not_finalised f refs refs' ⇒
    holes_still_not_finalised f refs refs'⟨ptr ↦ MutBlock tag F l c r⟩
Proof
  rw []
  >> gvs [holes_still_not_finalised_def, hole_not_finalised_def]
  >> rw []
  >> first_x_assum drule
  >> gvs [FLOOKUP_SIMP]
  >> IF_CASES_TAC >> gvs []
QED

Theorem holes_still_not_finalised_del:
  ∀f refs refs' ptr tag l c r.
    holes_still_not_finalised f refs⟨ptr ↦ MutBlock tag F l c r⟩ refs' ⇒
    holes_still_not_finalised f refs refs'
Proof
  rw []
  >> gvs [holes_still_not_finalised_def, hole_not_finalised_def]
  >> rw []
  >> first_x_assum drule
  >> gvs [FLOOKUP_SIMP]
  >> IF_CASES_TAC >> gvs []
QED

Definition only_fresh_def:
  only_fresh (f : num |-> num) (f' : num |-> num) (refs_old : num |-> v ref) =
  ∀n. n ∈ FRANGE f' ∧ ~(n ∈ FRANGE f) ⇒ ~(n ∈ FDOM refs_old)
End

Theorem holes_unchanged_except_refl:
  ∀f refs changed. holes_unchanged_except f refs refs changed
Proof
  rw [holes_unchanged_except_def]
QED

Theorem holes_unchanged_except_submap:
  ∀f f' refs refs' changed.
    holes_unchanged_except f refs refs' changed ∧
    f ⊑ f' ⇒
    holes_unchanged_except f' refs refs' changed
Proof
  rw [holes_unchanged_except_def]
  >> first_x_assum irule
  >> gvs []
  >> spose_not_then assume_tac
  >> drule SUBMAP_FRANGE
  >> strip_tac
  >> gvs [SUBSET_DEF]
QED

Theorem holes_unchanged_except_trans:
  ∀f f' refs refs' refs'' changed.
    holes_unchanged_except f refs refs' changed ∧
    holes_unchanged_except f' refs' refs'' changed ∧
    only_fresh f f' refs ∧
    f ⊑ f' ⇒
    holes_unchanged_except f refs refs'' changed
Proof
  rw [holes_unchanged_except_def]
  >> last_x_assum drule_all
  >> strip_tac
  >> last_x_assum $ drule_at Any
  >> impl_tac
  >-
   (spose_not_then assume_tac
    >> gvs [only_fresh_def]
    >> first_x_assum drule_all
    >> strip_tac
    >> gvs [FLOOKUP_DEF])
  >> strip_tac
  >> gvs []
QED

Theorem holes_still_not_finalised_trans:
  ∀f f' refs refs' refs'' changed.
    holes_still_not_finalised f refs refs' ∧
    holes_still_not_finalised f' refs' refs'' ∧
    only_fresh f f' refs ∧
    f ⊑ f' ⇒
    holes_still_not_finalised f refs refs''
Proof
  rw [holes_still_not_finalised_def]
  >> last_x_assum drule_all
  >> strip_tac
  >> last_x_assum $ drule_at Any
  >> impl_tac
  >-
   (spose_not_then assume_tac
    >> gvs [only_fresh_def]
    >> first_x_assum drule_all
    >> strip_tac
    >> gvs [FLOOKUP_DEF, hole_not_finalised_def])
  >> strip_tac
  >> gvs []
QED

Theorem holes_unchanged_except_subset:
  ∀f refs refs' changed changed'.
    holes_unchanged_except f refs refs' changed ∧
    changed SUBSET changed' ⇒
    holes_unchanged_except f refs refs' changed'
Proof
  rw [holes_unchanged_except_def]
  >> first_x_assum drule_all
  >> strip_tac
  >> gvs []
  >> strip_tac
  >> gvs [SUBSET_DEF]
  >> first_x_assum $ drule_at Concl
  >> strip_tac
  >> gvs []
QED

Theorem holes_unchanged_except_del:
  ∀f refs_old refs_new changed ptr v.
    holes_unchanged_except f refs_old⟨ptr ↦ v⟩ refs_new changed ∧
    ptr ∉ FDOM refs_old ⇒
    holes_unchanged_except f refs_old refs_new (changed DIFF {ptr})
Proof
  rw [holes_unchanged_except_def]
  >> rpt $ first_x_assum $ irule_at Any
  >> Cases_on ‘ptr = ptr'’
  >- gvs [FLOOKUP_SIMP, FLOOKUP_DEF]
  >> gvs [FLOOKUP_SIMP, FLOOKUP_DEF]
QED

Theorem holes_unchanged_except_del_SING:
  ∀f refs_old refs_new changed ptr v.
    holes_unchanged_except f refs_old⟨ptr ↦ v⟩ refs_new {ptr} ∧
    ptr ∉ FDOM refs_old ⇒
    holes_unchanged_except f refs_old refs_new EMPTY
Proof
  rw []
  >> drule_all holes_unchanged_except_del
  >> strip_tac
  >> gvs []
QED

Theorem holes_unchanged_except_changed:
  ∀f refs_old refs_new changed ptr tag fin l c r.
    holes_unchanged_except f refs_old⟨ptr ↦ MutBlock tag fin l c r⟩ refs_new EMPTY ∧
    FLOOKUP refs_old ptr = SOME (MutBlock tag fin' l c' r) ⇒
    holes_unchanged_except f refs_old refs_new {ptr}
Proof
  rw [holes_unchanged_except_def]
  >> first_x_assum drule
  >> Cases_on ‘ptr = ptr'’
  >-
   (gvs [FLOOKUP_DEF, FLOOKUP_SIMP]
    >> strip_tac
    >> gvs [])
  >> gvs [FLOOKUP_DEF, FLOOKUP_SIMP]
QED

Theorem holes_unchanged_except_filled:
  ∀f refs_old refs_new changed ptr tag fin l c r.
    holes_unchanged_except f refs_old refs_new EMPTY ∧
    FLOOKUP refs_old ptr = SOME (MutBlock tag fin' l c' r) ⇒
    holes_unchanged_except f refs_old refs_new⟨ptr ↦ MutBlock tag fin l c r⟩ {ptr}
Proof
  rw []
  >> irule holes_unchanged_except_changed
  >> first_assum $ irule_at Any
  >> qexistsl [‘fin’, ‘c’]
  >> gvs [holes_unchanged_except_def]
  >> rw []
  >> gvs [FLOOKUP_SIMP]
  >> IF_CASES_TAC
  >- gvs []
  >> gvs []
QED

Theorem unchanged_hole_has_val:
  ∀f f' env env' hole_ptr hole_idx refs refs' c changed.
    hole_has_val f env (env' ++ [RefPtr F hole_ptr; Number hole_idx]) refs c ∧
    only_fresh f f' refs ∧
    holes_unchanged_except f refs refs' changed ∧
    hole_ptr ∉ changed ⇒
    hole_has_val f' env (env' ++ [RefPtr F hole_ptr; Number hole_idx]) refs' c
Proof
  rw [hole_has_val_def]
  >> gvs [EL_APPEND_EQN, holes_unchanged_except_def]
  >> first_x_assum drule_all
  >> strip_tac
  >> gvs []
  >> spose_not_then assume_tac
  >> gvs [only_fresh_def]
  >> first_x_assum drule_all
  >> strip_tac
  >> gvs [FLOOKUP_DEF]
QED

Theorem hole_has_val_submap:
  ∀f f' env1 env2 refs c.
    hole_has_val f' env1 env2 refs c ∧
    f ⊑ f' ⇒
    hole_has_val f env1 env2 refs c
Proof
  rw [hole_has_val_def]
  >> qexistsl [‘hole_ptr’, ‘tag’, ‘finalised’, ‘left’, ‘right’]
  >> gvs []
  >> drule SUBMAP_FRANGE
  >> strip_tac
  >> spose_not_then assume_tac
  >> gvs [SUBSET_DEF]
QED

Theorem hole_has_val_append:
  ∀f env env' refs c vs vs'.
    hole_has_val f env env' refs c ∧
    LIST_REL (v_rel f) vs vs' ⇒
    hole_has_val f (vs ++ env) (vs' ++ env') refs c
Proof
  rw [hole_has_val_def]
  >> drule LIST_REL_LENGTH
  >> strip_tac
  >> gvs [EL_APPEND_EQN]
QED

Theorem hole_has_val_unappend:
  ∀f.
    hole_has_val f (vs ++ env) (vs' ++ env') refs c ∧
    LIST_REL (v_rel f) vs vs' ⇒
    hole_has_val f env env' refs c
Proof
  rw [hole_has_val_def]
  >> drule LIST_REL_LENGTH
  >> strip_tac
  >> gvs [EL_APPEND_EQN]
QED

Theorem hole_has_val_dec:
  ∀f env env' s c n.
    hole_has_val f env env' s.refs c ∧
    s.clock = SUC n ⇒
    hole_has_val f env env' (dec_clock 1 s).refs c
Proof
  rw [hole_has_val_def]
QED

Theorem only_fresh_refl:
  ∀f refs. only_fresh f f refs
Proof
  rw [only_fresh_def]
QED

Theorem only_fresh_trans:
  ∀f f' f'' refs refs'.
    only_fresh f f' refs ∧
    only_fresh f' f'' refs' ∧
    FDOM refs SUBSET FDOM refs' ⇒
    only_fresh f f'' refs
Proof
  rw [only_fresh_def]
  >> rpt $ first_x_assum $ qspec_then ‘n’ mp_tac
  >> rpt strip_tac
  >> gvs [SUBSET_DEF]
QED

Theorem only_fresh_submap:
  ∀f f' f'' refs.
    only_fresh f f'' refs ∧
    f' ⊑ f'' ⇒
    only_fresh f f' refs
Proof
  rw [only_fresh_def]
  >> first_assum $ irule_at Any
  >> gvs []
  >> drule SUBMAP_FRANGE
  >> strip_tac
  >> gvs [SUBSET_DEF]
QED

Theorem non_fresh_not_in_frange:
  ptr ∈ FDOM refs_old ∧
  ptr ∉ FRANGE f ∧
  only_fresh f f' refs_old ⇒
  ptr ∉ FRANGE f'
Proof
  rw [only_fresh_def]
  >> first_x_assum $ drule_at Concl
  >> strip_tac
  >> gvs []
QED

Theorem fresh_ptr_fresh:
  ∀refs.
    (LEAST ptr. ptr ∉ FDOM refs) ∉ FDOM refs
Proof
  rw []
  >> numLib.LEAST_ELIM_TAC
  >> conj_tac
  >-
   (qexists ‘SUC (MAX_SET (FDOM refs))’
    >> spose_not_then assume_tac
    >> imp_res_tac X_LE_MAX_SET
    >> qspec_then ‘FDOM refs’ mp_tac X_LE_MAX_SET
    >> impl_tac
    >- gvs []
    >> disch_then drule
    >> strip_tac
    >> gvs [])
  >> rw []
QED

Theorem fresh_not_in_range_f:
  ∀f s_refs t_refs.
    state_ref_rel f s_refs t_refs ⇒
    (LEAST ptr. ptr ∉ FDOM t_refs) ∉ FRANGE f
Proof
  rw []
  >> spose_not_then assume_tac
  >> qspec_then ‘t_refs’ mp_tac fresh_ptr_fresh
  >> strip_tac
  >> gvs [state_ref_rel_def, FRANGE_DEF]
  >> Cases_on ‘FLOOKUP s_refs x’
  >- gvs [FLOOKUP_DEF]
  >> first_x_assum drule
  >> strip_tac
  >> gvs [FLOOKUP_DEF]
QED

Theorem only_fresh_del:
  ∀f f' refs ptr v.
    only_fresh f f' refs⟨ptr ↦ v⟩ ∧
    ptr ∉ FRANGE f ⇒
    only_fresh f f' refs
Proof
  rw []
  >> gvs [only_fresh_def]
QED

Theorem flookup_com_neq:
  ∀m k1 v1 k2 v2.
    k1 ≠ k2 ⇒
    m⟨k1 ↦ v1; k2 ↦ v2⟩ = m⟨k2 ↦ v2; k1 ↦ v1⟩
Proof
  rw []
  >> irule $ iffRL fmap_eq_flookup
  >> rw []
  >> gvs [FLOOKUP_SIMP, FLOOKUP_DEF]
  >> IF_CASES_TAC
  >- gvs []
  >> gvs []
QED

Definition mb_rel_def:
  (mb_rel f (refs_old : num |-> v ref) refs (Block tag xs) (RefPtr b ptr) =
   if b ∨ ptr ∈ FRANGE f ∨ ptr ∈ FDOM refs_old then F else
     case FLOOKUP refs ptr of
     | SOME (MutBlock tag' fin' left' child' right') =>
         (tag = tag' ∧
          fin' = F ∧
          ∃left child right.
            xs = left ++ [child] ++ right ∧
            LIST_REL (v_rel f) left left' ∧
            mb_rel f refs_old (refs \\ ptr) child child' ∧
            LIST_REL (v_rel f) right right')
     | _ => F) ∧
  (mb_rel f _ refs v1 v2 = v_rel f v1 v2)
Termination
  wf_rel_tac ‘measure $ CARD o FDOM o FST o SND o SND’
  >> rpt gen_tac
  >> strip_tac
  >> gvs [finite_mapTheory.FDOM_DOMSUB, FLOOKUP_DEF]
  >> Cases_on ‘CARD (FDOM refs)’
  >- fs[finite_setTheory.fCARD_EQ0]
  >> gvs []
End

Theorem mb_rel_cons:
  ∀refs_old refs ptr f tag left left' v v' right right'.
    mb_rel f refs_old (refs \\ ptr) v v' ∧
    LIST_REL (v_rel f) left left' ∧
    LIST_REL (v_rel f) right right' ∧
    FLOOKUP refs ptr = SOME (MutBlock tag F left' v' right') ∧
    ptr ∉ FRANGE f ∧
    ptr ∉ FDOM refs_old ⇒
    mb_rel f refs_old refs (Block tag (left ++ [v] ++ right)) (RefPtr F ptr)
Proof
  rw []
  >> simp [mb_rel_def]
  >> qexistsl [‘left’, ‘v’, ‘right’]
  >> gvs []
QED

Theorem mb_rel_del:
  ∀f refs_old refs v1 v2 ptr tag left ptr' right.
    mb_rel f refs_old refs v1 v2 ∧
    FLOOKUP refs ptr = SOME (MutBlock tag F left (RefPtr F ptr') right) ∧
    ptr' ∉ FDOM refs ∧
    ptr' ∉ FDOM refs_old ∧
    ptr' ∉ FRANGE f ⇒
    mb_rel f refs_old (refs \\ ptr) v1 v2
Proof
  recInduct mb_rel_ind
  >> rw [mb_rel_def]
  >> Cases_on ‘FLOOKUP refs ptr’ >> gvs []
  >> Cases_on ‘x’ >> gvs []
  >> Cases_on ‘ptr = ptr'’
  >-
   (gvs []
    >> Cases_on ‘child’ >> gvs [mb_rel_def, v_rel_cases]
    >- gvs [DOMSUB_FLOOKUP_THM, FLOOKUP_DEF]
    >> gvs [FRANGE_DEF, FLOOKUP_DEF])
  >> first_x_assum drule
  >> disch_then $ qspec_then ‘ptr'’ mp_tac
  >> gvs [DOMSUB_FLOOKUP_THM]
  >> strip_tac
  >> simp [DOMSUB_COMMUTES]
  >> rpt $ first_assum $ irule_at Any
  >> gvs []
QED

Theorem state_ref_rel_update:
  ∀f s_refs t_refs ptr ptr' v w.
    state_ref_rel f s_refs t_refs ∧ fmap_inj f ∧
    FLOOKUP f ptr = SOME ptr' ∧ ref_rel f v w ⇒
    state_ref_rel f (s_refs⟨ptr ↦ v⟩) (t_refs⟨ptr' ↦ w⟩)
Proof
  rw [state_ref_rel_def]
  >- (gvs [FLOOKUP_DEF, EXTENSION] >> metis_tac [])
  >> Cases_on ‘i = ptr’ >> gvs [FLOOKUP_SIMP]
  >> first_x_assum drule >> strip_tac
  >> first_assum $ irule_at Any >> first_assum $ irule_at Any
  >> ‘ptr' ≠ j’ by (gvs [fmap_inj_def] >> metis_tac [])
  >> gvs []
QED

Theorem bvl_to_bvi_refs:
  bvl_to_bvi (bvi_to_bvl s with refs := r) s = s with refs := r
Proof
  simp [bvl_to_bvi_def, bvi_to_bvl_def, bviSemTheory.state_component_equality]
QED

Theorem holes_unchanged_except_frange_update:
  ∀f p k v refs.
    FLOOKUP f p = SOME k ⇒
    holes_unchanged_except f refs (refs⟨k ↦ v⟩) ∅
Proof
  rw [holes_unchanged_except_def, FLOOKUP_SIMP]
  >> ‘k ≠ ptr’ by (CCONTR_TAC >> gvs [IN_FRANGE_FLOOKUP] >> metis_tac [])
  >> gvs []
QED

Theorem holes_still_not_finalised_frange_update:
  ∀f p k v refs.
    FLOOKUP f p = SOME k ⇒
    holes_still_not_finalised f refs (refs⟨k ↦ v⟩)
Proof
  rw [holes_still_not_finalised_def, FLOOKUP_SIMP]
  >> gvs [hole_not_finalised_def]
  >> ‘k ≠ ptr’ by (CCONTR_TAC >> gvs [IN_FRANGE_FLOOKUP] >> metis_tac [])
  >> gvs [FLOOKUP_SIMP]
QED

Theorem ref_rel_submap:
  ∀f f' v w. ref_rel f v w ∧ f ⊑ f' ⇒ ref_rel f' v w
Proof
  rw [ref_rel_cases]
  >> gvs [LIST_REL_EL_EQN]
  >> rw []
  >> metis_tac [v_rel_submap, list_rel_submap]
QED

Theorem state_ref_rel_alloc:
  ∀f s_refs t_refs src tgt rv rw.
    state_ref_rel f s_refs t_refs ∧
    src ∉ FDOM s_refs ∧ tgt ∉ FDOM t_refs ∧ tgt ∉ FRANGE f ∧
    ref_rel (f⟨src ↦ tgt⟩) rv rw ⇒
    state_ref_rel (f⟨src ↦ tgt⟩) (s_refs⟨src ↦ rv⟩) (t_refs⟨tgt ↦ rw⟩)
Proof
  rw [state_ref_rel_def]
  >> ‘f ⊑ f⟨src ↦ tgt⟩’ by gvs [SUBMAP_FUPDATE_FLOOKUP, FLOOKUP_DEF]
  >> gvs [FLOOKUP_SIMP]
  >> Cases_on ‘i = src’ >> gvs []
  >> first_x_assum drule >> strip_tac
  >> qexistsl [‘j’, ‘w’] >> gvs []
  >> conj_tac
  >- (irule ref_rel_submap >> first_assum $ irule_at Any
      >> gvs [SUBMAP_FUPDATE_FLOOKUP, FLOOKUP_DEF])
  >> ‘j ≠ tgt’ by (gvs [IN_FRANGE_FLOOKUP] >> metis_tac [])
  >> gvs []
QED

Theorem state_rel_alloc:
  ∀f s s' src tgt rv rw.
    state_rel f s s' ∧
    src ∉ FDOM s.refs ∧ tgt ∉ FDOM s'.refs ∧ tgt ∉ FRANGE f ∧
    ref_rel (f⟨src ↦ tgt⟩) rv rw ⇒
    FLOOKUP (f⟨src ↦ tgt⟩) src = SOME tgt ∧
    state_rel (f⟨src ↦ tgt⟩)
      (s with refs := s.refs⟨src ↦ rv⟩) (s' with refs := s'.refs⟨tgt ↦ rw⟩) ∧
    f ⊑ f⟨src ↦ tgt⟩ ∧
    only_fresh f (f⟨src ↦ tgt⟩) s'.refs ∧
    holes_unchanged_except f s'.refs (s'.refs⟨tgt ↦ rw⟩) ∅ ∧
    holes_still_not_finalised f s'.refs (s'.refs⟨tgt ↦ rw⟩)
Proof
  rpt gen_tac >> strip_tac
  >> ‘src ∉ FDOM f’ by gvs [state_rel_def, state_ref_rel_def]
  >> ‘f ⊑ f⟨src ↦ tgt⟩’ by gvs [SUBMAP_FUPDATE_FLOOKUP, FLOOKUP_DEF]
  >> simp [FLOOKUP_SIMP]
  >> rpt conj_tac
  >- (gvs [state_rel_def]
      >> rpt conj_tac
      >- (irule state_ref_rel_alloc >> gvs [])
      >- (Cases_on ‘s.global’ >> gvs [OPTREL_def]
          >> irule FLOOKUP_SUBMAP >> first_assum $ irule_at Any >> gvs [])
      >> irule fmap_inj_update >> gvs [])
  >- (gvs [only_fresh_def] >> rw [] >> gvs [FRANGE_FUPDATE, DOMSUB_NOT_IN_DOM])
  >- (gvs [holes_unchanged_except_def, FLOOKUP_SIMP] >> rw [] >> gvs [FLOOKUP_DEF])
  >> gvs [holes_still_not_finalised_def, FLOOKUP_SIMP, hole_not_finalised_def, SUBSET_DEF]
  >> rw []
  >> gvs [FLOOKUP_DEF]
QED

Theorem state_ref_rel_lookup:
  ∀f n m refs t_refs.
    FLOOKUP f n = SOME m ∧ state_ref_rel f refs t_refs ⇒
    ∃v w. FLOOKUP refs n = SOME v ∧ FLOOKUP t_refs m = SOME w ∧ ref_rel f v w
Proof
  rw []
  >> ‘n ∈ FDOM refs’ by (gvs [state_ref_rel_def] >> gvs [FLOOKUP_DEF])
  >> Cases_on ‘FLOOKUP refs n’ >- gvs [FLOOKUP_DEF]
  >> gvs [state_ref_rel_def] >> first_x_assum drule >> rw [] >> gvs []
QED

Theorem fmap_inj_flookup_eq:
  ∀f n m n' m'.
    fmap_inj f ∧ FLOOKUP f n = SOME m ∧ FLOOKUP f n' = SOME m' ⇒
    ((m = m') ⇔ (n = n'))
Proof
  rw [] >> eq_tac >> rw [] >> gvs [fmap_inj_def] >> metis_tac []
QED

Theorem v_to_list_v_rel:
  ∀lv xs lw f.
    bvlSem$v_to_list lv = SOME xs ∧ v_rel f lv lw ⇒
    ∃ys. bvlSem$v_to_list lw = SOME ys ∧ LIST_REL (v_rel f) xs ys
Proof
  recInduct bvlSemTheory.v_to_list_ind
  >> rw [bvlSemTheory.v_to_list_def]
  >> qpat_x_assum ‘v_rel f _ _’ mp_tac
  >> simp [Once v_rel_cases] >> strip_tac >> gvs []
  >> gvs [bvlSemTheory.v_to_list_def, AllCaseEqs ()]
  >> first_x_assum drule >> strip_tac >> gvs []
QED

Theorem list_to_v_v_rel:
  ∀xs ys f.
    LIST_REL (v_rel f) xs ys ⇒
    v_rel f (list_to_v xs) (list_to_v ys)
Proof
  Induct >> Cases_on ‘ys’ >> rw [bvlSemTheory.list_to_v_def]
  >> simp [Once v_rel_cases]
QED

Theorem do_cmp_v_rel:
  (∀refs x1 x2 t_refs y1 y2.
     v_rel f x1 y1 ∧ v_rel f x2 y2 ∧ state_ref_rel f refs t_refs ∧ fmap_inj f ⇒
     do_cmp refs x1 x2 = do_cmp t_refs y1 y2) ∧
  (∀refs x1s x2s t_refs y1s y2s.
     LIST_REL (v_rel f) x1s y1s ∧ LIST_REL (v_rel f) x2s y2s ∧
     state_ref_rel f refs t_refs ∧ fmap_inj f ⇒
     do_cmp_list refs x1s x2s = do_cmp_list t_refs y1s y2s)
Proof
  ho_match_mp_tac bvlSemTheory.do_cmp_ind >> rpt strip_tac
  >> gvs [Excl "do_cmp_def"]
  >~ [‘do_cmp_list refs (_::_) (_::_)’] >- (
    qmatch_goalsub_rename_tac
      ‘do_cmp_list t_refs (target_head_left::target_tail_left)
         (target_head_right::target_tail_right)’
    >> qpat_x_assum ‘∀target_refs target_left target_right. _’ drule_all
    >> strip_tac
    >> simp [Once bvlSemTheory.do_cmp_def]
    >> namedCases_on ‘do_cmp t_refs target_head_left target_head_right’
         ["head_cmp", ""]
    >> gvs [Excl "do_cmp_def"]
    >> IF_CASES_TAC >> gvs [Excl "do_cmp_def"]
    >> first_x_assum irule >> gvs [Excl "do_cmp_def"])
  >~ [‘do_cmp refs (RefPtr _ _) (RefPtr _ _)’] >- (
    gvs [v_rel_cases, Excl "do_cmp_def"]
    >> qmatch_goalsub_rename_tac
         ‘do_cmp refs (RefPtr left_flag source_left) (RefPtr right_flag source_right)’
    >> qmatch_goalsub_rename_tac
         ‘do_cmp t_refs (RefPtr _ target_left) (RefPtr _ target_right)’
    >> qspecl_then [‘f’,‘source_left’,‘target_left’,‘source_right’,‘target_right’]
         mp_tac fmap_inj_flookup_eq
    >> impl_tac >- gvs [Excl "do_cmp_def"]
    >> strip_tac
    >> imp_res_tac state_ref_rel_lookup
    >> gvs [ref_rel_cases, Excl "do_cmp_def"]
    >> gvs [Once bvlSemTheory.do_cmp_def])
  >~ [‘do_cmp refs (Block _ _) (Block _ _)’] >- (
    gvs [v_rel_cases, Excl "do_cmp_def"]
    >> imp_res_tac LIST_REL_LENGTH
    >> pure_rewrite_tac [bvlSemTheory.do_cmp_def]
    >> full_simp_tac bool_ss [bvlSemTheory.isClos_def, GSYM NULL_EQ, NULL_LENGTH]
    >> rpt (IF_CASES_TAC >> full_simp_tac bool_ss [])
    >> first_x_assum irule >> gvs [Excl "do_cmp_def"])
  >> gvs [v_rel_cases]
QED

Theorem do_word_app_v_rel:
  ∀w vs res vs' f.
    bvlSem$do_word_app w vs = SOME res ∧ LIST_REL (v_rel f) vs vs' ⇒
    vs' = vs
Proof
  recInduct bvlSemTheory.do_word_app_ind
  >> rw [bvlSemTheory.do_word_app_def]
  >> gvs [AllCaseEqs (), v_rel_cases]
QED

Theorem do_word_app_v_rel_refl:
  ∀w vs res f.
    bvlSem$do_word_app w vs = SOME res ⇒ v_rel f res res
Proof
  recInduct bvlSemTheory.do_word_app_ind
  >> rw [bvlSemTheory.do_word_app_def]
  >> gvs [AllCaseEqs (), v_rel_cases, bvlSemTheory.Boolv_def]
QED

Theorem no_mutblock:
  ∀f refs t_refs ptr tag fin l c r.
    state_ref_rel f refs t_refs ∧ FLOOKUP refs ptr = SOME (MutBlock tag fin l c r) ⇒ F
Proof
  rw [] >> fs [state_ref_rel_def] >> rw []
  >> qexistsl [‘ptr’, ‘MutBlock tag fin l c r’] >> gvs [ref_rel_cases]
QED

(* Install reads byte/word vectors out of values; these are lists of Numbers
   resp. Word64s, which v_rel relates exactly. *)

Theorem list_rel_v_rel_number[local]:
  ∀g ns ys f. LIST_REL (v_rel f) (MAP (Number o g) ns) ys ⇒ ys = MAP (Number o g) ns
Proof
  Induct_on `ns` >> rw [] >> gvs [] >> qpat_x_assum `v_rel _ _ _` mp_tac
  >> simp [Once v_rel_cases] >> rw [] >> res_tac >> gvs []
QED

Theorem list_rel_v_rel_word[local]:
  ∀ns ys f. LIST_REL (v_rel f) (MAP Word64 ns) ys ⇒ ys = MAP Word64 ns
Proof
  Induct_on `ns` >> rw [] >> gvs [] >> qpat_x_assum `v_rel _ _ _` mp_tac
  >> simp [Once v_rel_cases] >> rw [] >> res_tac >> gvs []
QED

Theorem v_to_words_eq[local]:
  (v_to_words lv = SOME ws) ⇔ (v_to_list lv = SOME (MAP Word64 ws))
Proof
  simp [bvlSemTheory.v_to_words_def] >> DEEP_INTRO_TAC some_intro >> rw []
  >> eq_tac >> rw [] >> gvs [LIST_EQ_REWRITE, EL_MAP]
QED

Theorem v_to_mlstring_v_rel:
  v_to_mlstring refs lv = SOME str ∧ v_rel f lv lw ∧
  state_ref_rel f refs refs' ⇒
  v_to_mlstring refs' lw = SOME str
Proof
  simp [bvlSemTheory.v_to_mlstring_def, AllCaseEqs ()] >> rw []
  >> gvs [Once v_rel_cases, state_ref_rel_def]
  >> res_tac
  >> gvs [ref_rel_cases]
QED

Theorem v_to_words_v_rel:
  v_to_words lv = SOME ws ∧ v_rel f lv lw ⇒ v_to_words lw = SOME ws
Proof
  rw [v_to_words_eq] >> drule_all v_to_list_v_rel >> strip_tac
  >> imp_res_tac list_rel_v_rel_word >> gvs []
QED

Theorem do_build_v_rel:
  ∀parts m i refs1 v refs1' f m' refs2.
    do_build m i parts refs1 = (v, refs1') ∧ state_ref_rel f refs1 refs2 ∧
    fmap_inj f ∧ (∀j. v_rel f (m j) (m' j)) ⇒
    ∃f' v' refs2'.
      do_build m' i parts refs2 = (v', refs2') ∧ v_rel f' v v' ∧
      state_ref_rel f' refs1' refs2' ∧ fmap_inj f' ∧ f ⊑ f' ∧
      only_fresh f f' refs2 ∧ holes_unchanged_except f refs2 refs2' ∅ ∧
      holes_still_not_finalised f refs2 refs2'
Proof
  Induct_on ‘parts’ >> rw [bvlSemTheory.do_build_def]
  >- (qexists ‘f’ >> gvs [only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl])
  >> Cases_on ‘h’ >> gvs [bvlSemTheory.do_part_def]
  >- (last_x_assum (qspecl_then [‘m⦇i↦Block n (MAP m l)⦈’,‘i+1’,‘refs1’,‘v’,
        ‘refs1'’,‘f’,‘m'⦇i↦Block n (MAP m' l)⦈’,‘refs2’] mp_tac)
      >> impl_tac
      >- (rw [combinTheory.APPLY_UPDATE_THM] >> gvs []
          >> simp [Once v_rel_cases] >> gvs [LIST_REL_EL_EQN, EL_MAP])
      >> strip_tac >> qexists ‘f'’ >> gvs [])
  >- (last_x_assum (qspecl_then [‘m⦇i↦Number i'⦈’,‘i+1’,‘refs1’,‘v’,
        ‘refs1'’,‘f’,‘m'⦇i↦Number i'⦈’,‘refs2’] mp_tac)
      >> impl_tac
      >- (rw [combinTheory.APPLY_UPDATE_THM] >> gvs [] >> simp [Once v_rel_cases])
      >> strip_tac >> qexists ‘f'’ >> gvs [])
  >- (qabbrev_tac ‘src = LEAST ptr. ptr ∉ FDOM refs1’
      >> qabbrev_tac ‘tgt = LEAST ptr. ptr ∉ FDOM refs2’
      >> ‘src ∉ FDOM refs1’ by (unabbrev_all_tac >> simp [fresh_ptr_fresh])
      >> ‘tgt ∉ FDOM refs2’ by (unabbrev_all_tac >> simp [fresh_ptr_fresh])
      >> ‘tgt ∉ FRANGE f’ by
           (unabbrev_all_tac >> irule fresh_not_in_range_f >> first_assum $ irule_at Any)
      >> ‘FLOOKUP f src = NONE’ by gvs [FLOOKUP_DEF, state_ref_rel_def]
      >> ‘f ⊑ f⟨src↦tgt⟩’ by simp [SUBMAP_FUPDATE_FLOOKUP]
      >> last_x_assum (qspecl_then [‘m⦇i↦RefPtr T src⦈’,‘i+1’,
           ‘refs1⟨src↦ByteArray T (MAP (n2w ∘ ORD) (explode m''))⟩’,‘v’,‘refs1'’,
           ‘f⟨src↦tgt⟩’,‘m'⦇i↦RefPtr T tgt⦈’,
           ‘refs2⟨tgt↦ByteArray T (MAP (n2w ∘ ORD) (explode m''))⟩’] mp_tac)
      >> impl_tac
      >- (rpt conj_tac >- gvs []
          >- (irule state_ref_rel_alloc >> simp [ref_rel_cases] >> gvs [])
          >- (irule fmap_inj_update >> gvs [])
          >> rw [combinTheory.APPLY_UPDATE_THM]
          >- simp [Once v_rel_cases, FLOOKUP_UPDATE]
          >> irule v_rel_submap >> first_assum $ irule_at Any >> simp [])
      >> strip_tac >> qexists ‘f'’
      >> ‘only_fresh f f⟨src↦tgt⟩ refs2’ by
           (rw [only_fresh_def]
            >> gvs [FRANGE_FUPDATE, DOMSUB_NOT_IN_DOM, GSYM FLOOKUP_DEF,
                    IN_FRANGE_FLOOKUP, DOMSUB_FLOOKUP_THM])
      >> ‘holes_unchanged_except f refs2
            (refs2⟨tgt↦ByteArray T (MAP (n2w ∘ ORD) (explode m''))⟩) ∅’ by
           (rw [holes_unchanged_except_def, FLOOKUP_UPDATE] >> gvs []
            >> rw [] >> gvs [FLOOKUP_DEF])
      >> qexistsl [‘v'’,‘refs2'’] >> rpt conj_tac
      >- gvs [] >- gvs [] >- gvs [] >- gvs []
      >- (irule SUBMAP_TRANS >> first_assum $ irule_at Any >> gvs [])
      >- (irule only_fresh_trans >> first_assum $ irule_at Any
          >> first_assum $ irule_at Any >> gvs [SUBSET_DEF])
      >- (irule holes_unchanged_except_trans >> first_assum $ irule_at Any
          >> first_assum $ irule_at Any >> gvs [])
      >> irule holes_still_not_finalised_trans
      >> first_assum $ irule_at $ Pos last
      >> first_assum $ irule_at Any
      >> gvs []
      >-
       (gvs [holes_still_not_finalised_def, hole_not_finalised_def]
        >> rw []
        >> gvs [FLOOKUP_SIMP]
        >> IF_CASES_TAC
        >- gvs [FLOOKUP_DEF]
        >> gvs [])
      >> irule holes_still_not_finalised_frange_update
      >> qexists ‘src’
      >> gvs [FLOOKUP_DEF])
  >> (last_x_assum (qspecl_then [‘m⦇i↦Word64 c⦈’,‘i+1’,‘refs1’,‘v’,
        ‘refs1'’,‘f’,‘m'⦇i↦Word64 c⦈’,‘refs2’] mp_tac)
      >> impl_tac
      >- (rw [combinTheory.APPLY_UPDATE_THM] >> gvs [] >> simp [Once v_rel_cases])
      >> strip_tac >> qexists ‘f'’ >> gvs [])
QED

Theorem do_build_const_v_rel:
  ∀l refs1 v refs1' f refs2.
    do_build_const l refs1 = (v, refs1') ∧ state_ref_rel f refs1 refs2 ∧
    fmap_inj f ⇒
    ∃f' v' refs2'.
      do_build_const l refs2 = (v', refs2') ∧ v_rel f' v v' ∧
      state_ref_rel f' refs1' refs2' ∧ fmap_inj f' ∧ f ⊑ f' ∧
      only_fresh f f' refs2 ∧ holes_unchanged_except f refs2 refs2' ∅ ∧
      holes_still_not_finalised f refs2 refs2'
Proof
  rw [bvlSemTheory.do_build_const_def]
  >> drule do_build_v_rel >> rpt (disch_then drule)
  >> disch_then (qspec_then ‘λx. Number 0’ mp_tac)
  >> impl_tac >- simp [Once v_rel_cases]
  >> strip_tac >> rpt (first_assum $ irule_at Any)
QED

Theorem v_rel_atomic[local]:
  (v_rel f (Number i) w <=> w = Number i) /\
  (v_rel f (Block tag []) w <=> w = Block tag [])
Proof
  simp [v_rel_cases]
QED

Theorem smallnum_witness_bound[local]:
  state_ref_rel f refs target_refs /\ v_rel f v w /\
  bvlSem$smallnum_witness_length refs v = SOME len ==>
  ?limit. bvlSem$smallnum_witness_length target_refs w = SOME limit /\
          len <= limit
Proof
  rpt strip_tac
  \\ Cases_on `v`
  \\ gvs [bvlSemTheory.smallnum_witness_length_def, AllCaseEqs(),
          v_rel_cases]
  >~ [`v_to_list (Block 0 l)`] >- (
    rename1 `LIST_REL (v_rel f) xs ys`
    \\ imp_res_tac LIST_REL_LENGTH
    \\ Cases_on `v_to_list (Block 0 xs)` \\ simp []
    \\ `v_rel f (Block 0 xs) (Block 0 ys)` by simp [v_rel_cases]
    \\ drule_all v_to_list_v_rel \\ strip_tac
    \\ imp_res_tac LIST_REL_LENGTH \\ simp [])
  \\ drule_all state_ref_rel_lookup
  \\ strip_tac
  \\ gvs [ref_rel_cases]
  \\ imp_res_tac LIST_REL_LENGTH
  \\ simp [bvlSemTheory.smallnum_witness_length_def]
QED

Theorem do_app_copybyte_new_rel[local]:
  state_rel f s s' /\ LIST_REL (v_rel f) vs vs' /\
  do_app (MemOp (CopyByte T)) vs s = Rval (v,t) ==>
  ∃f' v' t'.
    do_app (MemOp (CopyByte T)) vs' s' = Rval (v',t') ∧ v_rel f' v v' ∧
    state_rel f' t t' ∧ f ⊑ f' ∧ only_fresh f f' s'.refs ∧
    holes_unchanged_except f s'.refs t'.refs ∅ ∧
    holes_still_not_finalised f s'.refs t'.refs
Proof
  rw []
  \\ gvs [do_app_def,do_app_aux_def,bvlSemTheory.do_app_def,
          AllCaseEqs (),v_rel_cases]
  \\ `state_ref_rel f s.refs s'.refs` by gvs [state_rel_def]
  \\ drule_all state_ref_rel_lookup
  \\ strip_tac
  \\ gvs [ref_rel_cases]
  \\ simp [bvl_to_bvi_refs]
  \\ qmatch_goalsub_abbrev_tac `s.refs |+ (_,bytes)`
  \\ drule state_rel_alloc
  \\ disch_then (qspecl_then
       [`LEAST ptr. ptr ∉ FDOM s.refs`, `LEAST ptr. ptr ∉ FDOM s'.refs`,
        `bytes`,`bytes`] mp_tac)
  \\ impl_tac
  >- (
    simp [fresh_ptr_fresh]
    \\ conj_tac
    >- (
      irule fresh_not_in_range_f
      \\ first_assum (irule_at Any))
    \\ unabbrev_all_tac
    \\ simp [ref_rel_cases])
  \\ strip_tac
  \\ qexists_tac `f |+ ((LEAST ptr. ptr ∉ FDOM s.refs),
                           (LEAST ptr. ptr ∉ FDOM s'.refs))`
  \\ gvs []
QED

Theorem state_rel_values_update[local]:
  state_rel f s t ∧ FLOOKUP f source_pointer = SOME target_pointer ∧
  LIST_REL (v_rel f) source_values target_values ⇒
  state_rel f
    (s with refs := s.refs |+ (source_pointer,ValueArray source_values))
    (t with refs := t.refs |+ (target_pointer,ValueArray target_values)) ∧
  holes_unchanged_except f t.refs
    (t.refs |+ (target_pointer,ValueArray target_values)) ∅ ∧
  holes_still_not_finalised f t.refs
    (t.refs |+ (target_pointer,ValueArray target_values))
Proof
  strip_tac
  >> conj_tac
  >- (
    gvs [state_rel_def]
    >> irule state_ref_rel_update
    >> simp [ref_rel_cases])
  >> conj_tac
  >- (
    irule holes_unchanged_except_frange_update
    >> qexists_tac `source_pointer`
    >> simp [])
  >> irule holes_still_not_finalised_frange_update
  >> qexists_tac `source_pointer`
  >> simp []
QED

Theorem do_app_op_rel:
  ∀f op vs vs' s s' t v.
    do_app op vs s = Rval (v,t) ∧
    no_mutcons_op op ∧
    LIST_REL (v_rel f) vs vs' ∧
    state_rel f s s' ⇒
    ∃f' v' t'.
      do_app op vs' s' = Rval (v',t') ∧
      v_rel f' v v' ∧
      state_rel f' t t' ∧
      f SUBMAP f' ∧
      only_fresh f f' s'.refs ∧
      holes_unchanged_except f s'.refs t'.refs ∅ ∧
      holes_still_not_finalised f s'.refs t'.refs
Proof
  rw []
  >> Cases_on ‘op’
  >~ [‘Label n’] >- suspend "Label"
  >~ [‘FFI m’] >- suspend "FFI"
  >~ [‘IntOp i’] >- suspend "IntOp"
  >~ [‘WordOp w’] >- suspend "WordOp"
  >~ [‘BlockOp b’] >- suspend "BlockOp"
  >~ [‘GlobOp g’] >- suspend "GlobOp"
  >~ [‘MemOp m’] >- suspend "MemOp"
  >~ [‘Install’] >- suspend "Install"
  >~ [‘ThunkOp t’] >- suspend "ThunkOp"
QED

Resume do_app_op_rel[IntOp]:
  `state_ref_rel f s.refs s'.refs` by fs [state_rel_def]
  \\ `s'.arch_width = s.arch_width` by fs [state_rel_def]
  \\ Cases_on `i`
  \\ gvs [do_app_def, do_app_aux_def, bvlSemTheory.do_app_def,
          oneline bvlSemTheory.do_int_app_def, AllCaseEqs(), v_rel_atomic,
          bvl_to_bvi_id, bvlSemTheory.Boolv_def]
  \\ imp_res_tac LIST_REL_LENGTH
  \\ gvs [NULL_LENGTH]
  \\ qexists_tac `f`
  \\ gvs [only_fresh_refl, holes_unchanged_except_refl,
          holes_still_not_finalised_refl]
  \\ drule_all smallnum_witness_bound
  \\ disch_then (qx_choose_then `target_limit` strip_assume_tac)
  \\ drule backendPropsTheory.index_in_bounds_mono
  \\ strip_tac
  \\ drule_all backendPropsTheory.bounded_smallnum_app_mono
  \\ strip_tac
  \\ simp [bvl_to_bvi_id, holes_unchanged_except_refl,
           holes_still_not_finalised_refl]
QED

Resume do_app_op_rel[WordOp]:
  gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def]
  >> drule_all do_word_app_v_rel >> strip_tac >> gvs []
  >> qexists ‘f’
  >> gvs [bvl_to_bvi_id, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
  >> drule do_word_app_v_rel_refl >> simp []
QED

Resume do_app_op_rel[Label]:
  gvs [AllCaseEqs (), v_rel_cases, do_app_def, do_app_aux_def]
  >> first_assum $ irule_at Any
  >> gvs [only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl, state_rel_def, code_rel_def, domain_lookup]
  >> PairCases_on ‘v’
  >> last_x_assum $ drule
  >> strip_tac
  >> Cases_on ‘compile_exp n n' v0 v1’
  >- gvs []
  >> gvs []
  >> Cases_on ‘x’
  >> gvs []
QED

Resume do_app_op_rel[GlobOp]:
  Cases_on ‘g’
  >~ [‘do_app (GlobOp AllocGlobal)’] >-
   gvs [do_app_def, do_app_aux_def, AllCaseEqs ()]
  >~ [‘do_app (GlobOp GlobalsPtr)’] >-
   (gvs [do_app_def, do_app_aux_def, AllCaseEqs (), v_rel_cases]
    >> ‘OPTREL (λp p'. FLOOKUP f p = SOME p') s.global s'.global’ by gvs [state_rel_def]
    >> gvs [OPTREL_def]
    >> qexists ‘f’ >> gvs [only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl])
  >~ [‘do_app (GlobOp SetGlobalsPtr)’] >-
   (gvs [do_app_def, do_app_aux_def, AllCaseEqs (), v_rel_cases]
    >> qexists ‘f’
    >> simp [only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
    >> rpt conj_tac
    >- simp [bvlSemTheory.Unit_def]
    >> gvs [state_rel_def, OPTREL_def])
  >~ [‘do_app (GlobOp (Global _))’] >-
   (gvs [do_app_def, do_app_aux_def, AllCaseEqs (), v_rel_cases]
    >> ‘OPTREL (λp p'. FLOOKUP f p = SOME p') s.global s'.global’ by gvs [state_rel_def]
    >> ‘state_ref_rel f s.refs s'.refs’ by gvs [state_rel_def]
    >> gvs [OPTREL_def]
    >> qpat_assum ‘state_ref_rel f s.refs s'.refs’
         (strip_assume_tac o REWRITE_RULE [state_ref_rel_def])
    >> first_x_assum drule >> strip_tac >> gvs [ref_rel_cases]
    >> ‘n < LENGTH ys’ by (imp_res_tac LIST_REL_LENGTH >> gvs [])
    >> ‘v_rel f (EL n xs) (EL n ys)’ by gvs [LIST_REL_EL_EQN]
    >> qexists ‘f’ >> simp [only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
    >> qpat_x_assum ‘v_rel f (EL n xs) _’ mp_tac
    >> simp [Once v_rel_cases])
  (* SetGlobal *)
  >> gvs [do_app_def, do_app_aux_def, AllCaseEqs (), v_rel_cases]
  >> ‘OPTREL (λp p'. FLOOKUP f p = SOME p') s.global s'.global’ by gvs [state_rel_def]
  >> ‘state_ref_rel f s.refs s'.refs’ by gvs [state_rel_def]
  >> ‘fmap_inj f’ by gvs [state_rel_def]
  >> gvs [OPTREL_def]
  >> qpat_assum ‘state_ref_rel f s.refs s'.refs’
       (strip_assume_tac o REWRITE_RULE [state_ref_rel_def])
  >> first_x_assum drule >> strip_tac >> gvs [ref_rel_cases]
  >> rename1 ‘LIST_REL (v_rel f) xs ws’
  >> ‘n < LENGTH ws’ by (imp_res_tac LIST_REL_LENGTH >> gvs [])
  >> qexists ‘f’ >> simp [only_fresh_refl]
  >> rpt conj_tac
  >> (
    (gvs [state_rel_def] >> irule state_ref_rel_update >> simp [ref_rel_cases]
     >> irule EVERY2_LUPDATE_same >> simp [Once v_rel_cases] >> gvs [])
    ORELSE
    (irule holes_unchanged_except_frange_update >> first_assum $ irule_at Any)
    ORELSE
    (irule holes_still_not_finalised_frange_update >> first_assum $ irule_at Any)
    ORELSE
    simp [bvlSemTheory.Unit_def])
QED

(* Allocating a fresh reference (Ref, RefByte, RefArray). *)
val memop_create_tac =
  simp [bvl_to_bvi_refs]
  >> ‘state_ref_rel f s.refs s'.refs’ by gvs [state_rel_def]
  >> qmatch_goalsub_abbrev_tac ‘s.refs⟨_ ↦ rv⟩’
  >> qmatch_goalsub_abbrev_tac ‘s'.refs⟨_ ↦ rw⟩’
  >> drule state_rel_alloc
  >> disch_then $ qspecl_then
       [‘LEAST ptr. ptr ∉ FDOM s.refs’, ‘LEAST ptr. ptr ∉ FDOM s'.refs’,
        ‘rv’, ‘rw’] mp_tac
  >> impl_tac
  >- (simp [fresh_ptr_fresh]
      >> conj_tac >- (irule fresh_not_in_range_f >> first_assum $ irule_at Any)
      >> ‘f ⊑ f⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ (LEAST ptr. ptr ∉ FDOM s'.refs)⟩’
           by (simp [SUBMAP_FUPDATE_FLOOKUP, FLOOKUP_DEF]
               >> gvs [state_ref_rel_def, fresh_ptr_fresh])
      >> irule ref_rel_submap
      >> first_assum $ irule_at Any
      >> unabbrev_all_tac >> gvs [ref_rel_cases, LIST_REL_REPLICATE_same]
      >> rw [] >> gvs [Once v_rel_cases])
  >> strip_tac
  >> qexists ‘f⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ (LEAST ptr. ptr ∉ FDOM s'.refs)⟩’
  >> gvs [];

(* Reading a reference without changing the state, returning a fresh value
   (Length, LengthByte, DerefByte, BoundsCheckArray, BoundsCheckByte). *)
val memop_read_tac =
  qexists ‘f’
  >> ‘state_ref_rel f s.refs s'.refs’ by gvs [state_rel_def]
  >> drule_all state_ref_rel_lookup >> strip_tac
  >> gvs [ref_rel_cases, bvl_to_bvi_id, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
  >> imp_res_tac LIST_REL_LENGTH >> gvs []
  >> simp [Once v_rel_cases, bvlSemTheory.Boolv_def];

(* Reading an element out of a ValueArray reference (El on a RefPtr). *)
val memop_el_ref_tac =
  qexists ‘f’
  >> ‘state_ref_rel f s.refs s'.refs’ by gvs [state_rel_def]
  >> drule_all state_ref_rel_lookup >> strip_tac >> gvs [ref_rel_cases]
  >> qmatch_asmsub_rename_tac ‘LIST_REL (v_rel f) xs ws’
  >> imp_res_tac LIST_REL_LENGTH
  >> gvs [bvl_to_bvi_id, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
  >> ‘Num i'' < LENGTH xs’ by intLib.ARITH_TAC
  >> ‘v_rel f (EL (Num i'') xs) (EL (Num i'') ws)’ by gvs [LIST_REL_EL_EQN]
  >> pop_assum mp_tac >> simp [Once v_rel_cases];

(* Reading an element out of a Block (El on a Block). *)
val memop_el_block_tac =
  qexists ‘f’
  >> imp_res_tac LIST_REL_LENGTH
  >> gvs [bvl_to_bvi_id, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
  >> ‘v_rel f (EL (Num i'') xs'') (EL (Num i'') ys)’ by gvs [LIST_REL_EL_EQN]
  >> pop_assum mp_tac >> simp [Once v_rel_cases];

(* Updating a ValueArray reference in place (Update). *)
val memop_update_val_tac =
  qexists ‘f’
  >> ‘state_ref_rel f s.refs s'.refs’ by gvs [state_rel_def]
  >> ‘fmap_inj f’ by gvs [state_rel_def]
  >> qpat_assum ‘state_ref_rel f s.refs s'.refs’
       (strip_assume_tac o REWRITE_RULE [state_ref_rel_def])
  >> qpat_x_assum ‘FLOOKUP s.refs _ = SOME (ValueArray _)’ assume_tac
  >> first_x_assum drule >> strip_tac >> gvs [ref_rel_cases]
  >> imp_res_tac LIST_REL_LENGTH
  >> simp [bvl_to_bvi_refs, only_fresh_refl, bvlSemTheory.Unit_def]
  >> rpt conj_tac
  >> (intLib.ARITH_TAC
      ORELSE (irule holes_unchanged_except_frange_update >> first_assum $ irule_at Any)
      ORELSE (irule holes_still_not_finalised_frange_update >> first_assum $ irule_at Any)
      ORELSE (gvs [state_rel_def] >> irule state_ref_rel_update
              >> simp [ref_rel_cases] >> irule EVERY2_LUPDATE_same
              >> simp [Once v_rel_cases] >> gvs []));

(* Updating a ByteArray reference in place (UpdateByte, CopyByte, XorByte).
   The byte arrays are equal on both sides, so the operations agree. *)
val memop_update_byte_tac =
  qexists ‘f’
  >> ‘state_ref_rel f s.refs s'.refs’ by gvs [state_rel_def]
  >> ‘fmap_inj f’ by gvs [state_rel_def]
  >> imp_res_tac state_ref_rel_lookup >> gvs [ref_rel_cases]
  >> simp [bvl_to_bvi_refs, only_fresh_refl, bvlSemTheory.Unit_def]
  >> rpt conj_tac
  >> (intLib.ARITH_TAC
      ORELSE (irule holes_unchanged_except_frange_update >> first_assum $ irule_at Any)
      ORELSE (irule holes_still_not_finalised_frange_update >> first_assum $ irule_at Any)
      ORELSE (gvs [state_rel_def] >> irule state_ref_rel_update >> simp [ref_rel_cases]));

(* UpdateBit: the bool argument is Boolv on both sides. *)
val memop_update_bit_tac =
  gvs [bvlSemTheory.Boolv_def, v_rel_cases] >> memop_update_byte_tac;

(* Turning a stack of mutable conses into a Block (FinaliseCons). *)
val memop_finalise_tac =
  qexists ‘f’
  >> simp [only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
  >> ‘state_ref_rel f s.refs s'.refs’ by gvs [state_rel_def]
  >> gvs [bviSemTheory.finalise_cons_def, AllCaseEqs ()]
  >> imp_res_tac state_ref_rel_lookup
  >> gvs [ref_rel_cases, bviSemTheory.finalise_cons_def]
  >> simp [Once v_rel_cases];

(* Mutating the hole of a MutBlock (UpdateCons) cannot happen: state_ref_rel
   never relates a MutBlock. *)
val memop_mutblock_tac =
  ‘state_ref_rel f s.refs s'.refs’ by gvs [state_rel_def]
  >> drule_all no_mutblock >> simp [];

(* ConfigGC returns Unit and leaves the state unchanged. *)
val memop_configgc_tac =
  qexists ‘f’
  >> gvs [bvl_to_bvi_id, only_fresh_refl, holes_unchanged_except_refl,
          holes_still_not_finalised_refl, bvlSemTheory.Unit_def];

(* Comparing two ByteArray references without changing the state (StringCmp).
   Both byte arrays are equal on the two sides, so the comparison agrees. *)
val memop_strcmp_tac =
  qexists ‘f’
  >> ‘state_ref_rel f s.refs s'.refs’ by gvs [state_rel_def]
  >> imp_res_tac state_ref_rel_lookup
  >> gvs [ref_rel_cases, bvl_to_bvi_id, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
  >> simp [Once v_rel_cases, bvlSemTheory.Boolv_def];

Theorem do_app_op_finalise_rel:
  ∀v1 refs v1' v2 f s s'.
    finalise_cons v1 s.refs = SOME (v2,refs) ∧
    state_rel f s s' ∧
    v_rel f v1 v1' ⇒
    ∃f' v2' refs'.
      finalise_cons v1' s'.refs = SOME (v2',refs') ∧
      f SUBMAP f' ∧
      v_rel f' v2 v2' ∧
      state_rel f' (s with refs := refs) (s' with refs := refs') ∧
      only_fresh f f' s'.refs ∧
      holes_unchanged_except f s'.refs refs' ∅ ∧
      holes_still_not_finalised f s'.refs refs'
Proof
  recInduct finalise_cons_ind
  >> rw [] >> gvs [finalise_cons_def, v_rel_cases]
  >-
   (reverse $ gvs [AllCaseEqs ()]
    >-
     (gvs [state_rel_def, state_ref_rel_def]
      >> last_x_assum drule
      >> strip_tac
      >> gvs [ref_rel_cases])
    >> qrefinel [‘f’, ‘_’, ‘s'.refs’]
    >> gvs [state_rel_def, state_ref_rel_def, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
    >> last_x_assum $ drule
    >> strip_tac
    >> gvs [ref_rel_cases])
  >> qexists ‘f’
  >> gvs [state_rel_def, state_ref_rel_def, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
QED

val memop_finalise_tac =
drule do_app_op_finalise_rel
>> disch_then drule
>> gvs [v_rel_cases]
>> strip_tac
>> rpt $ first_assum $ irule_at Any
>> gvs [v_rel_cases]

val memop_finalise_block_tac =
drule do_app_op_finalise_rel
>> disch_then drule
>> gvs [v_rel_cases]
>> disch_then $ qspec_then ‘Block n ys’ mp_tac
>> gvs []
>> strip_tac
>> rpt $ first_assum $ irule_at Any
>> gvs [v_rel_cases]

Resume do_app_op_rel[MemOp]:
  Cases_on `m = CopyByte T`
  >- (
    gvs []
    \\ irule do_app_copybyte_new_rel
    \\ qexistsl [`s`,`vs`]
    \\ gvs [])
  \\ Cases_on ‘m’
  >~ [`do_app (MemOp El)`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >~ [`FLOOKUP s.refs _ = SOME (ValueArray _)`] >- memop_el_ref_tac
    >> memop_el_block_tac)
  >~ [`do_app (MemOp (CopyWord _))`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> qexists_tac `f`
    >> `state_ref_rel f s.refs s'.refs` by gvs [state_rel_def]
    >> `fmap_inj f` by gvs [state_rel_def]
    >> imp_res_tac state_ref_rel_lookup
    >> gvs [ref_rel_cases]
    >> imp_res_tac LIST_REL_LENGTH
    >> gvs [semanticPrimitivesTheory.copy_array_def, AllCaseEqs(),
            bvl_to_bvi_id, bvl_to_bvi_refs, only_fresh_refl,
            holes_unchanged_except_refl, holes_still_not_finalised_refl,
            LIST_REL_TAKE, LIST_REL_DROP]
    >> simp [bvlSemTheory.Unit_def]
    >> irule state_rel_values_update
    >> simp [LIST_REL_APPEND_suff, LIST_REL_TAKE, LIST_REL_DROP])
  >~ [`do_app (MemOp FinaliseCons)`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >~ [`finalise_cons (Block _ _) _ = SOME _`] >- memop_finalise_block_tac
    >> memop_finalise_tac)
  >~ [`do_app (MemOp Ref)`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> memop_create_tac)
  >~ [`do_app (MemOp Update)`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> memop_update_val_tac)
  >~ [`do_app (MemOp Length)`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> memop_read_tac)
  >~ [`do_app (MemOp LengthByte)`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> memop_read_tac)
  >~ [`do_app (MemOp (RefByte _))`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> memop_create_tac)
  >~ [`do_app (MemOp RefArray)`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> memop_create_tac)
  >~ [`do_app (MemOp DerefByte)`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> memop_read_tac)
  >~ [`do_app (MemOp UpdateByte)`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> memop_update_byte_tac)
  >~ [`do_app (MemOp DerefBit)`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> memop_read_tac)
  >~ [`do_app (MemOp UpdateBit)`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> memop_update_bit_tac)
  >~ [`do_app (MemOp (CopyByte _))`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> memop_update_byte_tac)
  >~ [`do_app (MemOp (StringCmp _))`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> memop_strcmp_tac)
  >~ [`do_app (MemOp (ScanByte _))`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> memop_read_tac)
  >~ [`do_app (MemOp XorByte)`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> memop_update_byte_tac)
  >~ [`do_app (MemOp BoundsCheckArray)`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> memop_read_tac)
  >~ [`do_app (MemOp BoundsCheckBit)`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> memop_read_tac)
  >~ [`do_app (MemOp (BoundsCheckByte _))`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> memop_read_tac)
  >~ [`do_app (MemOp UpdateCons)`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> memop_mutblock_tac)
  >~ [`do_app (MemOp ConfigGC)`] >- (
    gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
         no_mutcons_op_def, v_rel_cases]
    >> memop_configgc_tac)
  >> gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
       no_mutcons_op_def, v_rel_cases]
QED

Theorem dest_thunk_not_thunk_rel:
  ∀v v' refs refs' f.
    bvlSem$dest_thunk v refs = NotThunk ∧
    v_rel f v v' ∧
    state_ref_rel f refs refs' ⇒
    bvlSem$dest_thunk v' refs' = NotThunk
Proof
  rw []
  >> gvs [v_rel_cases, state_ref_rel_def, bvlSemTheory.dest_thunk_def]
  >> Cases_on ‘FLOOKUP refs n’ >- gvs [FLOOKUP_DEF]
  >> first_x_assum drule
  >> strip_tac
  >> gvs [FLOOKUP_DEF]
  >> rpt CASE_TAC >> gvs [ref_rel_cases]
QED

Resume do_app_op_rel[ThunkOp]:
  Cases_on ‘t’
  >> gvs [do_app_def, do_app_aux_def, bvlSemTheory.do_app_def, AllCaseEqs ()]
  >~ [‘Thunk NotEvaluated’] >-
   (* UpdateThunk *)
   (qpat_x_assum ‘v_rel f (RefPtr _ _) _’ mp_tac
    >> simp [Once v_rel_cases] >> strip_tac
    >> ‘state_ref_rel f s.refs s'.refs’ by gvs [state_rel_def]
    >> ‘fmap_inj f’ by gvs [state_rel_def]
    >> qpat_assum ‘state_ref_rel f s.refs s'.refs’
         (strip_assume_tac o REWRITE_RULE [state_ref_rel_def])
    >> first_x_assum drule >> strip_tac
    >> gvs [ref_rel_cases]
    >> simp [bvl_to_bvi_refs] >> qexists ‘f’
    >> simp [only_fresh_refl, bvlSemTheory.Unit_def]
    >> rpt conj_tac
    >-
     (gvs [bvlSemTheory.bad_thunk_update_def]
      >> rw []
      >> imp_res_tac dest_thunk_not_thunk_rel)
    >- simp [Once v_rel_cases]
    >- (gvs [state_rel_def] >> irule state_ref_rel_update >> simp [ref_rel_cases])
    >-
     (gvs [holes_unchanged_except_def, FLOOKUP_SIMP]
      >> rw [] >> gvs [IN_FRANGE_FLOOKUP] >> metis_tac [])
    >> irule holes_still_not_finalised_frange_update
    >> first_assum $ irule_at Any)
  (* AllocThunk *)
  >> qmatch_goalsub_rename_tac ‘Thunk mode v'’
  >> simp [bvl_to_bvi_refs]
  >> qexists ‘f⟨(LEAST ptr. ptr ∉ FDOM s.refs) ↦ (LEAST ptr. ptr ∉ FDOM s'.refs)⟩’
  >> ‘state_ref_rel f s.refs s'.refs’ by gvs [state_rel_def]
  >> ‘(LEAST ptr. ptr ∉ FDOM s'.refs) ∉ FRANGE f’
       by (irule fresh_not_in_range_f >> first_assum $ irule_at Any)
  >> drule state_rel_alloc
  >> disch_then $ qspecl_then
       [‘LEAST ptr. ptr ∉ FDOM s.refs’, ‘LEAST ptr. ptr ∉ FDOM s'.refs’,
        ‘Thunk mode v'’, ‘Thunk mode y’] mp_tac
  >> impl_tac
  >- (simp [fresh_ptr_fresh, ref_rel_cases]
      >> irule v_rel_submap >> first_assum $ irule_at Any
      >> simp [SUBMAP_FUPDATE_FLOOKUP, FLOOKUP_DEF]
      >> gvs [state_ref_rel_def, fresh_ptr_fresh])
  >> strip_tac >> simp [Once v_rel_cases]
  >> gvs [bvlSemTheory.bad_thunk_update_def]
      >> rw []
  >> imp_res_tac dest_thunk_not_thunk_rel
QED

Resume do_app_op_rel[FFI]:
  gvs [do_app_def, do_app_aux_def, bvlSemTheory.do_app_def, AllCaseEqs (), v_rel_cases]
  >> ‘state_ref_rel f s.refs s'.refs’ by gvs [state_rel_def]
  >> ‘s'.ffi = s.ffi’ by gvs [state_rel_def]
  >> fs [state_ref_rel_def]
  >> res_tac
  >> gvs [ref_rel_cases]
  >> qexists ‘f’
  >> ‘fmap_inj f’ by gvs [state_rel_def]
  >> simp [bvl_to_bvi_def, bvi_to_bvl_def, only_fresh_refl, bvlSemTheory.Unit_def]
  >> conj_tac
  >- (‘state_ref_rel f s.refs s'.refs’ by gvs [state_rel_def]
      >> gvs [state_rel_def]
      >> irule state_ref_rel_update
      >> simp [ref_rel_cases]
      >> first_assum $ irule_at Any)
  >> gvs [holes_unchanged_except_def, FLOOKUP_SIMP]
  >> conj_tac
  >- (rw [] >> gvs [IN_FRANGE_FLOOKUP] >> metis_tac [])
  >> irule holes_still_not_finalised_frange_update
  >> first_assum $ irule_at Any
QED

(* Structural block operations with a fresh, state-preserving result
   (Cons, TagLenEq, LenEq, TagEq, LengthBlock, BoolTest, BoundsCheckBlock,
   EqualConst on a Number/Word64). *)
val block_simple_tac =
  qexists ‘f’
  >> rpt (qpat_x_assum ‘v_rel f _ _’ (strip_assume_tac o ONCE_REWRITE_RULE [v_rel_cases]))
  >> gvs [bvl_to_bvi_id, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
  >> imp_res_tac LIST_REL_LENGTH
  >> gvs [bvlSemTheory.Boolv_def]
  >> simp [Once v_rel_cases, bvlSemTheory.Boolv_def];

(* ElemAt reading an element out of a Block value. *)
val block_el_block_tac =
  qexists ‘f’
  >> qpat_x_assum ‘v_rel f (Block _ _) _’ (strip_assume_tac o ONCE_REWRITE_RULE [v_rel_cases])
  >> gvs [bvl_to_bvi_id, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
  >> qmatch_asmsub_rename_tac ‘LIST_REL (v_rel f) aa bb’
  >> imp_res_tac LIST_REL_LENGTH >> gvs []
  >> ‘v_rel f (EL n aa) (EL n bb)’ by gvs [LIST_REL_EL_EQN]
  >> gvs [bvl_to_bvi_id, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl];

(* ElemAt reading an element out of a ValueArray reference. *)
val block_el_ref_tac =
  qexists ‘f’
  >> ‘state_ref_rel f s.refs s'.refs’ by gvs [state_rel_def]
  >> qpat_x_assum ‘v_rel f (RefPtr _ _) _’ (strip_assume_tac o ONCE_REWRITE_RULE [v_rel_cases])
  >> gvs [bvl_to_bvi_id, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
  >> drule_all state_ref_rel_lookup >> strip_tac >> gvs [ref_rel_cases]
  >> qmatch_asmsub_rename_tac ‘LIST_REL (v_rel f) aa bb’
  >> imp_res_tac LIST_REL_LENGTH >> gvs []
  >> ‘v_rel f (EL n aa) (EL n bb)’ by gvs [LIST_REL_EL_EQN]
  >> gvs [bvl_to_bvi_id, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl];

(* ConsExtend: result is an append of (a prefix of) two related blocks. *)
val block_consextend_tac =
  qexists ‘f’
  >> qpat_x_assum ‘v_rel f (Block _ _) _’ (strip_assume_tac o ONCE_REWRITE_RULE [v_rel_cases])
  >> gvs [bvl_to_bvi_id, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
  >> rpt (qpat_x_assum ‘v_rel f (Number _) _’ (strip_assume_tac o ONCE_REWRITE_RULE [v_rel_cases]))
  >> gvs [bvl_to_bvi_id, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
  >> imp_res_tac LIST_REL_LENGTH >> gvs []
  >> simp [Once v_rel_cases]
  >> irule EVERY2_APPEND_suff >> conj_tac
  >> ((irule EVERY2_TAKE >> irule EVERY2_DROP >> gvs []) ORELSE gvs []);

(* FromList: convert a list value to a packed Block. *)
val block_fromlist_tac =
  qexists ‘f’
  >> qpat_x_assum ‘v_rel f (Number _) _’ (strip_assume_tac o ONCE_REWRITE_RULE [v_rel_cases])
  >> drule_all v_to_list_v_rel >> strip_tac
  >> imp_res_tac LIST_REL_LENGTH
  >> gvs [only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
  >> simp [Once v_rel_cases];

(* ListAppend: append two lists. *)
val block_listappend_tac =
  qexists ‘f’
  >> imp_res_tac v_to_list_v_rel
  >> gvs [bvl_to_bvi_id, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
  >> irule list_to_v_v_rel >> irule EVERY2_APPEND_suff >> gvs [];

(* Equality and PolyCompare are preserved by reference renaming. *)
val block_equal_tac =
  qexists ‘f’
  >> ‘state_ref_rel f s.refs s'.refs’ by gvs [state_rel_def]
  >> ‘fmap_inj f’ by gvs [state_rel_def]
  >> qspecl_then [‘s.refs’,‘x1'’,‘x2'’,‘s'.refs’,‘y’,‘y'’] mp_tac (cj 1 do_cmp_v_rel)
  >> impl_tac >- gvs []
  >> strip_tac
  >> gvs [bvl_to_bvi_id, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
  >> simp [Once v_rel_cases, bvlSemTheory.Boolv_def];

val block_ptr_equal_tac =
  qexists ‘f’
  >> ‘state_ref_rel f s.refs s'.refs’ by gvs [state_rel_def]
  >> ‘fmap_inj f ∧ s'.ptr_eq_oracle = s.ptr_eq_oracle’ by gvs [state_rel_def]
  >> imp_res_tac (cj 1 do_cmp_v_rel)
  >> gvs [bvi_to_bvl_def, bvl_to_bvi_def, only_fresh_refl,
          holes_unchanged_except_refl, holes_still_not_finalised_refl]
  >> gvs [state_rel_def]
  >> simp [Once v_rel_cases, bvlSemTheory.Boolv_def];

(* EqualConst on a string constant (a compare-by-contents byte array). *)
val block_equalconst_ba_tac =
  qexists ‘f’
  >> ‘state_ref_rel f s.refs s'.refs’ by gvs [state_rel_def]
  >> qpat_x_assum ‘v_rel f (RefPtr _ _) _’ (strip_assume_tac o ONCE_REWRITE_RULE [v_rel_cases])
  >> gvs [bvl_to_bvi_id, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
  >> drule_all state_ref_rel_lookup >> strip_tac >> gvs [ref_rel_cases]
  >> gvs [bvl_to_bvi_id, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
  >> simp [Once v_rel_cases, bvlSemTheory.Boolv_def];

(* Build: evaluate a constant, possibly allocating byte arrays for strings. *)
val block_build_tac =
  ‘state_ref_rel f s.refs s'.refs’ by gvs [state_rel_def]
  >> ‘fmap_inj f’ by gvs [state_rel_def]
  >> Cases_on ‘do_build_const l s.refs’ >> gvs []
  >> drule_all do_build_const_v_rel >> strip_tac
  >> simp [bvl_to_bvi_refs]
  >> qexists ‘f'’ >> simp [bvl_to_bvi_refs]
  >> gvs [state_rel_def]
  >> gvs [OPTREL_def] >> imp_res_tac FLOOKUP_SUBMAP >> gvs [];

(* BoolNot: negates a boolean; the argument value is a Boolv, equal on both
   sides, so the negation agrees. *)
val block_boolnot_tac =
  qexists ‘f’
  >> qpat_x_assum ‘v_rel f _ y’ mp_tac
  >> simp [Once v_rel_cases, bvlSemTheory.Boolv_def]
  >> strip_tac
  >> gvs [bvlSemTheory.Boolv_def, bvl_to_bvi_id, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
  >> simp [Once v_rel_cases, bvlSemTheory.Boolv_def];

Resume do_app_op_rel[BlockOp]:
  Cases_on ‘b’
  >> gvs [do_app_def, do_app_aux_def, AllCaseEqs (), bvlSemTheory.do_app_def,
          no_mutcons_op_def]
  >> FIRST [block_simple_tac >> NO_TAC, block_el_block_tac >> NO_TAC,
            block_el_ref_tac >> NO_TAC, block_consextend_tac >> NO_TAC,
            block_fromlist_tac >> NO_TAC, block_listappend_tac >> NO_TAC,
            block_equal_tac >> NO_TAC, block_equalconst_ba_tac >> NO_TAC,
            block_ptr_equal_tac >> NO_TAC,
            block_build_tac >> NO_TAC, block_boolnot_tac >> NO_TAC]
QED

Resume do_app_op_rel[Install]:
  gvs [do_app_def, do_install_def, AllCaseEqs (), PULL_EXISTS]
  >> qpat_x_assum `v_rel f (Number (&LENGTH data)) _`
       (strip_assume_tac o ONCE_REWRITE_RULE [v_rel_cases])
  >> gvs []
  >> `state_ref_rel f s.refs s'.refs` by fs [state_rel_def]
  >> drule_all v_to_mlstring_v_rel >> strip_tac
  >> drule_all v_to_words_v_rel >> strip_tac
  >> gvs []
  >> `s'.compile_oracle = state_co compile_each s.compile_oracle ∧
      s.compile = state_cc compile_each s'.compile ∧
      s'.clock = s.clock ∧ s'.arch_width = s.arch_width ∧
      OPTREL (λp p'. FLOOKUP f p = SOME p') s.global s'.global ∧
      s'.ffi = s.ffi ∧ code_rel s.code s'.code ∧
      namespace_rel s.code s'.code ∧ fmap_inj f ∧
      s'.ptr_eq_oracle = s.ptr_eq_oracle ∧
      (∀n. let ((next,cfg),prog) = s.compile_oracle n in
              input_condition next prog) ∧
      (∀n. n ∈ domain s'.code ∧ in_ns_3 n ⇒ n < FST (FST (s.compile_oracle 0)))`
       by fs [state_rel_def]
  >> Cases_on `s.compile_oracle 0` >> PairCases_on `q`
  >> rename1 `s.compile_oracle 0 = ((state0,cfg),progs0)`
  >> gvs [backendPropsTheory.state_co_def, backendPropsTheory.state_cc_def,
          miscTheory.shift_seq_def]
  >> Cases_on `compile_each state0 progs0`
  >> rename1 `compile_each state0 progs0 = (state1,progs1)`
  >> gvs [AllCaseEqs ()]
  >> rename1 `compile_each state0 ((k,prog)::v7) = (state1,progs1)`
  >> `∃w rest. progs1 = (k,w)::rest` by
       (qpat_x_assum `compile_each state0 ((k,prog)::v7) = _` mp_tac
        >> PairCases_on `prog` >> simp [bvi_tmcTheory.compile_each_def]
        >> rpt (pairarg_tac >> simp []) >> CASE_TAC >> simp [] >> rw []
        >> Cases_on `x` >> gvs [])
  >> gvs []
  >> qexists `f` >> gvs []
  >> `input_condition state0 ((k,prog)::v7)` by
       (qpat_x_assum `∀n. (λ((next,cfg),prog). input_condition next prog) _`
          (qspec_then `0` mp_tac) >> simp [])
  >> `in_ns_3 state0 ∧ bvl_num_stubs ≤ state0` by gvs [input_condition_def]
  >> `ALL_DISTINCT (MAP FST ((k,w)::rest))` by
       (irule (cj 1 compile_each_ALL_DISTINCT)
        >> first_x_assum (irule_at Any) >> gvs [input_condition_def])
  >> `code_rel (fromAList ((k,prog)::v7)) (fromAList ((k,w)::rest))` by
       (irule compile_each_code_rel
        >> first_x_assum (irule_at Any) >> gvs [input_condition_def])
  >> `namespace_rel (fromAList ((k,prog)::v7)) (fromAList ((k,w)::rest))` by
       (irule compile_each_namespace_rel
        >> first_x_assum (irule_at Any) >> gvs [input_condition_def])
  >> `DISJOINT (domain s.code) (set (MAP FST ((k,prog)::v7)))` by
       (simp [] >> gvs [pred_setTheory.IN_DISJOINT] >> metis_tac [])
  >> `∀nm. in_ns_3 nm ∧ bvl_num_stubs ≤ nm ⇒
            ¬MEM nm (MAP FST ((k,prog)::v7))` by
       (rw [] >> CCONTR_TAC >> gvs [MEM_MAP]
        >> gvs [input_condition_def, EVERY_MEM, MEM_FILTER]
        >> qpat_x_assum `∀e. bvl_num_stubs ≤ FST e ∧ _ ⇒ _ MOD _ ≠ 3`
             (qspec_then `(k,prog)` mp_tac) >> gvs [])
  >> `DISJOINT (domain s'.code) (set (MAP FST ((k,w)::rest)))` by
       (qabbrev_tac `qq = (k,prog)::v7` >> qabbrev_tac `pp = (k,w)::rest`
        >> fs [pred_setTheory.IN_DISJOINT]
        >> qx_gen_tac `nn` >> spose_not_then strip_assume_tac
        >> Cases_on `in_ns_3 nn ∧ bvl_num_stubs ≤ nn`
        >- (`¬MEM nn (MAP FST qq)` by metis_tac []
            >> drule (GEN_ALL compile_each_MEM) >> disch_then drule >> simp []
            >> CCONTR_TAC >> fs [] >> res_tac >> fs [])
        >> qpat_x_assum `namespace_rel s.code s'.code` mp_tac
        >> simp [namespace_rel_def] >> spose_not_then strip_assume_tac
        >> `nn ∈ domain s.code` by metis_tac [NOT_LESS]
        >> drule (GEN_ALL compile_each_MEM) >> disch_then drule
        >> strip_tac >- metis_tac []
        >> fs [backend_commonTheory.bvl_to_bvi_namespaces_def]
        >> res_tac >> fs [])
  >> rpt conj_tac
  >- (qpat_x_assum `DISJOINT (domain s'.code) (set (MAP FST ((k,w)::rest)))`
        mp_tac >> simp [] >> rw [])
  >- (qpat_x_assum `DISJOINT (domain s'.code) (set (MAP FST ((k,w)::rest)))`
        mp_tac >> simp [] >> rw [])
  >- (qpat_x_assum `ALL_DISTINCT (MAP FST ((k,w)::rest))` mp_tac >> simp [] >> rw [])
  >- (qpat_x_assum `ALL_DISTINCT (MAP FST ((k,w)::rest))` mp_tac >> simp [])
  >- (Cases_on `s.compile_oracle 1` >> PairCases_on `q`
      >> gvs [] >> pairarg_tac >> gvs [])
  >- simp [Once v_rel_cases]
  >- (simp [state_rel_def]
      >> rpt conj_tac
      >- simp [FUN_EQ_THM, backendPropsTheory.state_co_def]
      >- (simp [FUN_EQ_THM, backendPropsTheory.state_cc_def, FORALL_PROD]
          >> rpt (pairarg_tac >> gvs []) >> rw []
          >> rpt (pairarg_tac >> gvs []) >> rw [])
      >- (rewrite_tac [GSYM (cj 2 sptreeTheory.fromAList_def)]
          >> irule code_rel_union >> simp [domain_fromAList]
          >> qpat_x_assum
               `DISJOINT (domain s'.code) (set (MAP FST ((k,w)::rest)))` mp_tac
          >> qpat_x_assum `code_rel (fromAList ((k,prog)::v7)) _` mp_tac
          >> qpat_x_assum `code_rel s.code s'.code` mp_tac
          >> simp [pred_setTheory.DISJOINT_SYM])
      >- (rewrite_tac [GSYM (cj 2 sptreeTheory.fromAList_def)]
          >> irule namespace_rel_union >> simp [domain_fromAList]
          >> qpat_x_assum
               `DISJOINT (domain s'.code) (set (MAP FST ((k,w)::rest)))` mp_tac
          >> qpat_x_assum `namespace_rel (fromAList ((k,prog)::v7)) _` mp_tac
          >> qpat_x_assum `namespace_rel s.code s'.code` mp_tac
          >> simp [pred_setTheory.DISJOINT_SYM])
      >> qpat_x_assum `(state1,cfg1) = FST (s.compile_oracle 1)`
           (assume_tac o SYM)
      >> simp [domain_fromAList]
      >> imp_res_tac compile_each_next_mono
      >> rw []
      >- (res_tac >> simp [])
      >- (`k < bvl_num_stubs` by
            (CCONTR_TAC >> fs [NOT_LESS]
             >> qpat_x_assum
                  `∀nm. in_ns_3 nm ∧ bvl_num_stubs ≤ nm ⇒ nm ≠ k ∧ _`
                  (qspec_then `k` mp_tac) >> simp [])
          >> decide_tac)
      >> `MEM n (MAP FST ((k,w)::rest))` by simp []
      >> drule (GEN_ALL compile_each_MEM) >> disch_then drule >> strip_tac
      >- (Cases_on `bvl_num_stubs ≤ n`
          >- (qpat_x_assum `∀nm. in_ns_3 nm ∧ bvl_num_stubs ≤ nm ⇒ ¬MEM _ _`
                (qspec_then `n` mp_tac) >> simp [])
          >> fs [NOT_LESS_EQUAL] >> decide_tac)
      >> qpat_x_assum `n < state0 + bvl_to_bvi_namespaces * k'`
           (mp_tac o ONCE_REWRITE_RULE [arithmeticTheory.MULT_COMM])
      >> simp [])
  >- simp [only_fresh_refl]
  >> simp [holes_unchanged_except_refl, holes_still_not_finalised_refl]
QED

Finalise do_app_op_rel;

Theorem do_app_op_err_rel:
  do_app (FFI i) vs u = Rerr (Rabort (Rffi_error e)) ∧
  state_rel f u u' ∧
  LIST_REL (v_rel f) vs vs' ⇒
  do_app (FFI i) vs' u' = Rerr (Rabort (Rffi_error e))
Proof
  rw []
  >> gvs [do_app_def, do_app_aux_def, bvlSemTheory.do_app_def, v_rel_cases,
          CaseEq "option", CaseEq "prod", CaseEq "result", CaseEq "list", CaseEq "v", CaseEq "ref"]
  >> ‘state_ref_rel f u.refs u'.refs’ by gvs [state_rel_def]
  >> imp_res_tac state_ref_rel_def
  >> gvs [ref_rel_cases]
  >> IF_CASES_TAC
  >- gvs []
  >> gvs []
  >> reverse IF_CASES_TAC
  >- gvs []
  >> gvs [CaseEq "ffi_result", ffiTheory.call_FFI_def]
  >> reverse IF_CASES_TAC
  >- gvs []
  >> gvs []
  >> ‘u.ffi = u'.ffi’ by gvs [state_rel_def]
  >> gvs [CaseEq "oracle_result"]
QED

Theorem wrapper_strip_if_then:
  rewrite_wrapper loc loc_opt n (If x1 x2 x3) = SOME w ⇒
  ∃w2 w3.
    w = If x1 w2 w3 ∧
    (rewrite_wrapper loc loc_opt n x2 = SOME w2 ∨
     w2 = x2)
Proof
  rw []
  >> gvs [rewrite_wrapper_def]
  >> Cases_on ‘rewrite_wrapper loc loc_opt n x2’
  >> Cases_on ‘rewrite_wrapper loc loc_opt n x3’
  >> gvs []
QED

Theorem wrapper_strip_if_else:
  rewrite_wrapper loc loc_opt n (If x1 x2 x3) = SOME w ⇒
  ∃w2 w3.
    w = If x1 w2 w3 ∧
    (rewrite_wrapper loc loc_opt n x3 = SOME w3 ∨
     w3 = x3)
Proof
  rw []
  >> gvs [rewrite_wrapper_def]
  >> Cases_on ‘rewrite_wrapper loc loc_opt n x2’
  >> Cases_on ‘rewrite_wrapper loc loc_opt n x3’
  >> gvs []
QED

Theorem wrapper_strip_let:
  ∀n loc loc_opt xs x w.
    float_call n loc (Let xs x) = NONE ∧
    rewrite_wrapper loc loc_opt n (Let xs x) = SOME w ⇒
    ∃w'.
      w = Let xs w' ∧
      rewrite_wrapper loc loc_opt (n + LENGTH xs) x = SOME w'
Proof
  rw []
  >> gvs [rewrite_wrapper_def, CaseEq "option"]
QED

Theorem wrapper_strip_tick:
  ∀n loc loc_opt x w.
    rewrite_wrapper loc loc_opt n (Tick x) = SOME w ⇒
    ∃w'.
      w = Tick w' ∧
      rewrite_wrapper loc loc_opt n x = SOME w'
Proof
  rw [] >> gvs [rewrite_wrapper_def]
QED

Theorem wrapper_strip_join:
  rewrite_wrapper loc loc_opt n (Join k x1 x2) = SOME w ⇒
  ∃w1 w2.
    w = Join k w1 w2 ∧
    (rewrite_wrapper loc loc_opt (n + k) x1 = SOME w1 ∨ w1 = x1) ∧
    (rewrite_wrapper loc loc_opt n x2 = SOME w2 ∨ w2 = x2)
Proof
  rw [rewrite_wrapper_def] >> gvs [AllCaseEqs()]
QED

Definition is_block_op_cons_def:
  is_block_op_cons op ⇔
    ∃block_tag.
      op = BlockOp (Cons block_tag)
End

Theorem bvi_to_bvl_refs:
   (bvl_to_bvi s t).refs = s.refs
Proof
  EVAL_TAC
QED

Theorem finalise_cons_refs_SUBSET:
  ∀v1 refs1 v2 refs2.
    finalise_cons v1 refs1 = SOME (v2,refs2) ⇒
    FDOM refs1 ⊆ FDOM refs2
Proof
  recInduct finalise_cons_ind
  >> rw [] >> gvs [finalise_cons_def, AllCaseEqs ()]
  >> imp_res_tac $ iffRL SUBSET_INSERT_DELETE
QED

Theorem do_app_refs_SUBSET:
  (do_app op a r = Rval (q,t)) ⇒ FDOM r.refs SUBSET FDOM t.refs
Proof
  strip_tac >> Cases_on ‘op’ >> gvs [do_app_def,do_app_aux_def,AllCaseEqs()]
  >> imp_res_tac bvlPropsTheory.do_app_refs_SUBSET
  >> gvs [bvi_to_bvl_refs]
  >> gvs [SUBSET_INSERT_RIGHT]
  >- imp_res_tac finalise_cons_refs_SUBSET
  >> Cases_on ‘a’ >> gvs [do_install_def, AllCaseEqs ()]
  >> Cases_on ‘r.compile_oracle 0’
  >> gvs [AllCaseEqs ()]
QED

Theorem evaluate_refs_SUBSET:
  ∀xs env s r t.
    (evaluate (xs,env,s) = (r,t)) ⇒ FDOM s.refs SUBSET FDOM t.refs
Proof
  recInduct evaluate_ind \\ REPEAT STRIP_TAC \\ full_simp_tac(srw_ss())[evaluate_def]
  \\ BasicProvers.EVERY_CASE_TAC \\ full_simp_tac(srw_ss())[]
  \\ REV_FULL_SIMP_TAC std_ss []
  \\ IMP_RES_TAC SUBSET_TRANS
  \\ full_simp_tac(srw_ss())[dec_clock_def] \\ full_simp_tac(srw_ss())[]
  \\ IMP_RES_TAC do_app_refs_SUBSET \\ full_simp_tac(srw_ss())[SUBSET_DEF]
  \\ rw [] \\ rpt (CASE_TAC \\ rw [])
  \\ gvs [AllCaseEqs ()]
QED

Theorem list_rel_reverse:
  ∀r l1 l2. LIST_REL r l1 l2 ⇔ LIST_REL r (REVERSE l1) (REVERSE l2)
Proof
  rw []
QED

Theorem list_rel_last:
  ∀r l1 l2.
    LIST_REL r l1 l2 ∧
    l1 ≠ [] ⇒
    r (LAST l1) (LAST l2)
Proof
  rw []
  >> Cases_on ‘l1’ using SNOC_CASES >> gvs []
  >> Cases_on ‘l2’ using SNOC_CASES >> gvs []
  >> gvs [LIST_REL_SNOC]
QED

Theorem list_rel_front:
  ∀r l1 l2.
    LIST_REL r l1 l2 ⇒
    LIST_REL r (FRONT l1) (FRONT l2)
Proof
  rw []
  >> Cases_on ‘l1’ using SNOC_CASES >> gvs []
  >> Cases_on ‘l2’ using SNOC_CASES >> gvs []
  >> gvs [LIST_REL_SNOC]
QED

Theorem list_rel_env_rel:
  ∀f env1 env2.
    LIST_REL (v_rel f) env1 env2 ⇒
    env_rel F f env1 env2
Proof
  rw [LIST_REL_def, env_rel_def]
  >> qexistsl [‘env2’, ‘[]’]
  >> gvs []
QED

Theorem evaluate_fill_hole:
  ∀exp f f' env1 env2 s t s' t' r r' c.
    evaluate ([exp],env1,s) = (r,t) ∧
    evaluate ([exp],env2,s') = (r',t') ∧
    env_rel T f env1 env2 ∧
    state_rel f s s' ∧
    f ⊑ f' ∧
    result_rel (LIST_REL (v_rel f')) (eor_rel f') r r' ∧
    hole_has_val f env1 env2 s'.refs c ∧
    hole_not_finalised s'.refs hole_ptr ∧
    holes_unchanged_except f s'.refs t'.refs ∅ ∧
    holes_still_not_finalised f s'.refs t'.refs ∧
    only_fresh f f' s'.refs ∧
    state_rel f' t t' ∧
    env2❲LENGTH env1❳ = RefPtr F hole_ptr ⇒
    ∃r_fill f_fill t_fill.
      evaluate ([fill_hole (LENGTH env1) (LENGTH env1 + 1) exp],env2,s') = (r_fill,t_fill) ∧
      opt_res_rel f_fill r r_fill ∧
      state_rel f_fill t t_fill ∧
      f SUBMAP f_fill ∧
      only_fresh f f_fill s'.refs ∧
      holes_unchanged_except f s'.refs t_fill.refs {hole_ptr} ∧
      holes_still_not_finalised f s'.refs t_fill.refs ∧
      ∀v.
        r = Rval [v] ⇒
        ∃v_fill.
          mb_rel f_fill s'.refs (t_fill.refs \\ hole_ptr) v v_fill ∧
          hole_has_val f env1 env2 t_fill.refs v_fill
Proof
  rw []
  >> imp_res_tac env_rel_length_opt
  >> imp_res_tac env_rel_extras_opt
  >> imp_res_tac hole_has_val_def
  >> imp_res_tac holes_unchanged_except_def
  >> simp [evaluate_def, fill_hole_def, do_app_def, do_app_aux_def,
           case_eq_thms, PULL_EXISTS, FLOOKUP_SIMP, bvlSemTheory.Unit_def, backend_commonTheory.tuple_tag_def]
  >> gvs []
  >> reverse $ Cases_on ‘r’
  >-
   (gvs []
    >> first_assum $ irule_at Any
    >> gvs [opt_res_rel_def]
    >> irule holes_unchanged_except_subset
    >> first_assum $ irule_at Any
    >> gvs [])
  >> gvs []
  >> imp_res_tac evaluate_SING_IMP
  >> gvs []
  >> first_x_assum drule
  >> disch_then drule
  >> impl_tac
  >- gvs []
  >> strip_tac
  >> gvs []
  >> ‘¬finalised'’ by
    (imp_res_tac holes_still_not_finalised_def
     >> gvs [hole_not_finalised_def])
  >> gvs []
  >> qexists ‘f'’
  >> gvs [opt_res_rel_def, GSYM PULL_EXISTS]
  >> conj_tac
  >-
   (irule state_rel_filled
    >> gvs []
    >> irule non_fresh_not_in_frange
    >> rpt $ first_assum $ irule_at Any
    >> gvs [FLOOKUP_DEF])
  >> conj_tac
  >-
   (irule holes_unchanged_except_filled
    >> rpt $ first_assum $ irule_at Any)
  >> conj_tac
  >- (irule holes_still_not_finalised_ins >> gvs [])
  >> gvs [hole_has_val_def, FLOOKUP_SIMP]
  >> Cases_on ‘w'’ >> gvs [mb_rel_def]
  >> Cases_on ‘w’ >> gvs [mb_rel_def, v_rel_cases]
QED

Theorem evaluate_fill_hole_val:
  ∀exp f f' env1 env2 s t s' t' v v' c.
    evaluate ([exp],env1,s) = (Rval [v],t) ∧
    evaluate ([exp],env2,s') = (Rval [v'],t') ∧
    env_rel T f env1 env2 ∧
    state_rel f s s' ∧
    f ⊑ f' ∧
    v_rel f' v v' ∧
    hole_has_val f env1 env2 s'.refs c ∧
    hole_not_finalised s'.refs hole_ptr ∧
    holes_unchanged_except f s'.refs t'.refs ∅ ∧
    holes_still_not_finalised f s'.refs t'.refs ∧
    only_fresh f f' s'.refs ∧
    state_rel f' t t' ∧
    env2❲LENGTH env1❳ = RefPtr F hole_ptr ⇒
    ∃r_fill f_fill t_fill.
      evaluate ([fill_hole (LENGTH env1) (LENGTH env1 + 1) exp],env2,s') = (r_fill,t_fill) ∧
      opt_res_rel f_fill (Rval [v]) r_fill ∧
      state_rel f_fill t t_fill ∧
      f SUBMAP f_fill ∧
      only_fresh f f_fill s'.refs ∧
      holes_unchanged_except f s'.refs t_fill.refs {hole_ptr} ∧
      holes_still_not_finalised f s'.refs t_fill.refs ∧
      ∃v_fill.
        mb_rel f_fill s'.refs (t_fill.refs \\ hole_ptr) v v_fill ∧
        hole_has_val f env1 env2 t_fill.refs v_fill
Proof
  rw []
  >> drule evaluate_fill_hole
  >> rpt $ disch_then drule
  >> gvs []
  >> disch_then drule
  >> strip_tac
  >> rpt $ first_assum $ irule_at Any
QED

Theorem evaluate_vars_source:
  ∀vs env (s : (num # γ, 'ffi) state).
    wf_vars (LENGTH env) vs ⇒
    evaluate (MAP (λn. Var n) vs,env,s) = (Rval (MAP (λn. env❲n❳) vs),s)
Proof
  Induct
  >- gvs [evaluate_def]
  >> rw []
  >> gvs [wf_vars_def, evaluate_def, Once evaluate_CONS]
QED

Theorem evaluate_vars_target:
  ∀vs n env (s : (γ, 'ffi) state).
    wf_vars n vs ∧
    LENGTH env >= n ⇒
    evaluate (MAP (λn. Var n) vs,env,s) = (Rval (MAP (λn. env❲n❳) vs),s)
Proof
  Induct
  >- gvs [evaluate_def]
  >> rw []
  >> gvs [wf_vars_def, evaluate_def, Once evaluate_CONS]
  >> first_x_assum drule_all
  >> strip_tac
  >> gvs []
QED

Theorem evaluate_vars_expand_env:
  ∀vs env s v extras.
    evaluate (MAP (λn. Var n) vs,env,s) = (Rval v,s) ⇒
    evaluate (MAP (λn. Var n) vs,env ++ extras,s) = (Rval v,s)
Proof
  Induct
  >- rw [evaluate_def]
  >> rw []
  >> gvs [Once evaluate_CONS, evaluate_def]
  >> simp [Once evaluate_CONS, evaluate_def]
  >> reverse $ Cases_on ‘h < LENGTH env’
  >- gvs [CaseEq "prod", CaseEq "result"]
  >> gvs [CaseEq "prod", CaseEq "result", EL_APPEND_EQN]
QED

Theorem evaluate_var_list:
  ∀ns env s t r.
    evaluate (MAP (λn. Var n) ns,env,s) = (r,t) ∧
    r ≠ Rerr (Rabort Rtype_error) ⇒
    (r,t) = (Rval (MAP (λn. env❲n❳) ns),s)
Proof
  Induct_on ‘ns’
  >- gvs [evaluate_def]
  >> rpt gen_tac
  >> strip_tac
  >> gvs [Once evaluate_CONS, evaluate_def]
  >> Cases_on ‘h < LENGTH env’ >> gvs []
  >> gvs [CaseEq "prod"]
  >> first_x_assum drule
  >> strip_tac
  >> Cases_on ‘v3’ >> gvs []
QED

Theorem evaluate_var_list_binders:
  ∀ns extras env s r t.
    evaluate (MAP (λn. Var n) ns,env,s) = (r,t) ∧
    r ≠ Rerr (Rabort Rtype_error) ⇒
    evaluate (MAP (λn. Var (n + LENGTH extras)) ns,extras ++ env,s) = (r,t)
Proof
  Induct_on ‘ns’
  >- gvs [evaluate_def]
  >> rw []
  >> gvs [evaluate_CONS, evaluate_def]
  >> reverse IF_CASES_TAC >> gvs []
  >> gvs [CaseEq "prod", CaseEq "result", EL_APPEND_EQN]
QED

Theorem evaluate_binders:
  ∀args env s t vs as next next'.
    evaluate (args,env,s) = (Rval as,t) ∧
    bind next args = (vs,next') ⇒
    ∀ys.
      LENGTH ys = next ⇒
      evaluate (MAP (λn. Var n) vs,ys ++ as,t) = (Rval as,t)
Proof
  Induct
  >- gvs [evaluate_def, bind_def]
  >> rw []
  >> gvs [bind_def, CaseEq "prod"]
  >> first_x_assum $ drule_at Any
  >> gvs [Once evaluate_CONS, evaluate_def]
  >> gvs [CaseEq "prod", CaseEq "result"]
  >> disch_then drule
  >> imp_res_tac evaluate_SING_IMP >> gvs []
  >> disch_then $ qspec_then ‘ys ++ [w]’ mp_tac
  >> gvs []
  >> strip_tac
  >> simp [Once evaluate_CONS, evaluate_def]
  >> gvs [CaseEq "prod", CaseEq "result"]
  >> gvs [EL_APPEND_EQN]
  >> ‘ys ++ [w] ++ vs = ys ++ w::vs’ by gvs []
  >> gvs []
QED

Theorem evaluate_shift_vars:
  ∀vs env s bs.
    evaluate (MAP (λn. Var n) (shift_vars (LENGTH bs) vs),bs ++ env,s) =
    evaluate (MAP (λn. Var n) vs,env,s)
Proof
  Induct
  >- gvs [evaluate_def, shift_vars_def]
  >> rw []
  >> gvs [Once evaluate_CONS, evaluate_def]
  >> reverse IF_CASES_TAC
  >- (gvs [Once evaluate_CONS, evaluate_def, shift_vars_def])
  >> CASE_TAC
  >> CASE_TAC
  >> Cases_on ‘q' = Rerr (Rabort Rtype_error)’
  >- gvs [Once evaluate_CONS, evaluate_def, shift_vars_def]
  >> drule evaluate_var_list
  >> impl_tac >- gvs []
  >> strip_tac
  >> gvs []
  >> first_x_assum $ qspecl_then [‘env’, ‘r’, ‘bs’] assume_tac
  >> gvs [shift_vars_def, Once evaluate_CONS, evaluate_def, EL_APPEND_EQN]
QED

Theorem evaluate_shift_vars_sing:
  ∀vs env s b.
    evaluate (MAP (λn. Var n) (shift_vars 1 vs),b::env,s) =
    evaluate (MAP (λn. Var n) vs,env,s)
Proof
  rw []
  >> qspecl_then [‘vs’, ‘env’, ‘s’, ‘[b]’] assume_tac evaluate_shift_vars
  >> gvs []
QED

Theorem evaluate_shift_cb:
  ∀cb loc env s bs.
    evaluate ([cb_to_bvi loc (shift_cb (LENGTH bs) cb)],bs ++ env,s) = evaluate ([cb_to_bvi loc cb],env,s)
Proof
  reverse Induct
  >-
   (rpt gen_tac
    >> gvs [shift_cb_def, cb_to_bvi_def, evaluate_def]
    >> CASE_TAC
    >> rw []
    >> gvs [evaluate_shift_vars])
  >> rw []
  >> gvs [shift_cb_def, cb_to_bvi_def, evaluate_def]
  >> gvs [evaluate_APPEND, evaluate_def]
  >> gvs [evaluate_shift_vars]
  >> CASE_TAC >> gvs []
  >> Cases_on ‘q’ >> gvs []
  >> Cases_on ‘evaluate ([cb_to_bvi loc cb],env,r')’
  >> first_x_assum drule
  >> disch_then $ qspec_then ‘bs’ mp_tac
  >> strip_tac >> gvs []
QED

Theorem evaluate_shift_cb_sing:
  ∀cb loc env s b.
    evaluate ([cb_to_bvi loc (shift_cb 1 cb)],b::env,s) = evaluate ([cb_to_bvi loc cb],env,s)
Proof
  rw []
  >> qspecl_then [‘cb’, ‘loc’, ‘env’, ‘s’, ‘[b]’] mp_tac evaluate_shift_cb
  >> strip_tac
  >> gvs []
QED

Theorem evaluate_pure_exp_lemma[local]:
  (∀n e.
     pure_exp n e ⇒
     ∀env.
       n ≤ LENGTH env ⇒
       ∃v. ∀(s:('c,'ffi) bviSem$state). evaluate ([e],env,s) = (Rval v,s)) ∧
  (∀n xs.
     pure_exps n xs ⇒
     ∀env.
       n ≤ LENGTH env ⇒
       ∃v. ∀(s:('c,'ffi) bviSem$state). evaluate (xs,env,s) = (Rval v,s))
Proof
  ho_match_mp_tac pure_exp_ind
  >> rw []
  >> gvs [pure_exp_def, evaluate_def]
  >~ [‘evaluate ([e],_ ++ env,_)’] >- (
    qpat_x_assum ‘∀env. _ ⇒ ∃v. ∀s. evaluate (xs,_,_) = _’ drule
    >> strip_tac >> gvs []
    >> first_x_assum irule >> simp [])
  >~ [‘do_app op _ _’] >- (
    qpat_x_assum ‘∀env. _ ⇒ ∃v. ∀s. evaluate (xs,_,_) = _’ drule
    >> strip_tac >> gvs []
    >> Cases_on ‘op’ >> gvs [pure_op_def, do_app_def, do_app_aux_def]
    >- (
      rename1 ‘IntOp iop’
      >> Cases_on ‘iop’ >> Cases_on ‘xs’ >> gvs [pure_op_def, evaluate_def])
    >> rename1 ‘BlockOp bop’
    >> Cases_on ‘bop’ >> gvs [pure_op_def, do_app_def, do_app_aux_def, bvl_to_bvi_id])
  >> once_rewrite_tac [evaluate_CONS]
  >> qpat_x_assum ‘∀env. _ ⇒ ∃v. ∀s. evaluate ([e],_,_) = _’ drule
  >> strip_tac
  >> qpat_x_assum ‘∀env. _ ⇒ ∃v. ∀s. evaluate (xs,_,_) = _’ drule
  >> strip_tac >> gvs []
QED

Theorem evaluate_pure_exps:
  ∀n xs.
    pure_exps n xs ⇒
    ∀env.
      n ≤ LENGTH env ⇒
      ∃v.
        ∀s.
          evaluate (xs,env,s) = (Rval v,s)
Proof
  metis_tac [evaluate_pure_exp_lemma]
QED

Theorem evaluate_bvi_to_cb_aux_inl_lemma[local]:
  (∀n loc tag exp bs vs.
     bvi_to_cb_aux_sing n loc tag exp = SOME (bs,INL vs) ⇒
     bs = [exp] ∧
     ∀env.
       n ≤ LENGTH env ⇒
       ∃v.
         ∀(s:('c,'ffi) bviSem$state).
           evaluate ([exp],env,s) = (Rval v,s) ∧
           evaluate (MAP (λn. Var n) vs,v,s) = (Rval v,s)) ∧
  (∀n loc tag args bs vs.
     bvi_to_cb_aux n loc tag args = SOME (bs,INL vs) ⇒
     bs = args ∧
     ∀env.
       n ≤ LENGTH env ⇒
       ∃v.
         ∀(s:('c,'ffi) bviSem$state).
           evaluate (args,env,s) = (Rval v,s) ∧
           evaluate (MAP (λn. Var n) vs,v,s) = (Rval v,s))
Proof
  ho_match_mp_tac bvi_to_cb_aux_ind >> rw [bvi_to_cb_aux_def, call_to_cb_def] >> gvs [evaluate_def]
  >- gvs [CaseEq "prod", CaseEq "option", CaseEq "sum"]
  >- gvs [CaseEq "prod", CaseEq "option", CaseEq "sum"]
  >- gvs [CaseEq "option", CaseEq "prod", CaseEq "sum", evaluate_def]
  >-
   (gvs [AllCaseEqs()]
    >> ‘pure_exps n [Op op args]’ by gvs [pure_exp_def]
    >> ‘∃w. ∀(s:('c,'ffi) bviSem$state). evaluate ([Op op args],env,s) = (Rval w,s)’
         by metis_tac [evaluate_pure_exps]
    >> qexists ‘w’
    >> gen_tac
    >> first_assum $ qspec_then ‘s’ assume_tac
    >> imp_res_tac evaluate_SING_IMP
    >> gvs [evaluate_def, AllCaseEqs()])
  >- gvs [CaseEq "option", CaseEq "prod", CaseEq "sum"]
  >- gvs [CaseEq "option", CaseEq "prod", CaseEq "sum"]
  >~ [‘pure_exp n (Var k)’]
  >- (gvs [pure_exp_def] >> qexists ‘[env❲k❳]’ >> gvs [])
  >~ [‘pure_exp n (Let es e)’]
  >-
   (‘pure_exps n [Let es e]’ by gvs [pure_exp_def]
    >> ‘∃w. ∀(s:('c,'ffi) bviSem$state). evaluate ([Let es e],env,s) = (Rval w,s)’
         by metis_tac [evaluate_pure_exps]
    >> qexists ‘w’
    >> gen_tac
    >> first_assum $ qspec_then ‘s’ assume_tac
    >> imp_res_tac evaluate_SING_IMP
    >> gvs [evaluate_def])
  >> gvs [pure_exp_def]
  >-
   (gvs [CaseEq "option"]
    >> gvs [CaseEq "prod"]
    >> reverse $ gvs [CaseEq "sum"]
    >- (Cases_on ‘cb’ >> gvs [shift_cb_def])
    >> gvs [CaseEq "option"]
    >> gvs [CaseEq "prod"]
    >> gvs [CaseEq "sum"]
    >> gvs [CaseEq "call_block"]
    >> gvs [CaseEq "list"])
  >> gvs [CaseEq "option"]
  >> gvs [CaseEq "prod"]
  >> reverse $ gvs [CaseEq "sum"]
  >- (Cases_on ‘cb’ >> gvs [shift_cb_def])
  >> gvs [CaseEq "option"]
  >> gvs [CaseEq "prod"]
  >> gvs [CaseEq "sum"]
  >> gvs [CaseEq "call_block"]
  >> gvs [CaseEq "list"]
  >> last_x_assum drule
  >> strip_tac
  >> gvs []
  >> first_x_assum drule
  >> strip_tac
  >> qexists ‘v ++ v'’
  >> gen_tac
  >> rpt $ first_x_assum $ qspec_then ‘s’ assume_tac
  >> gvs []
  >> imp_res_tac evaluate_SING_IMP
  >> gvs [evaluate_APPEND, evaluate_shift_vars_sing]
  >> imp_res_tac evaluate_vars_expand_env
  >> pop_assum $ qspec_then ‘v'’ mp_tac
  >> strip_tac
  >> gvs [APPEND]
QED

Theorem evaluate_bvi_to_cb_aux_inl = cj 2 evaluate_bvi_to_cb_aux_inl_lemma;

Theorem evaluate_bvi_to_cb_aux_inr_lemma[local]:
  (∀n loc tag exp env s t r bs cb.
     bvi_to_cb_aux_sing n loc tag exp = SOME (bs,INR cb) ∧
     evaluate ([Op (BlockOp (Cons tag)) [exp]],env,
               (s:('c,'ffi) bviSem$state)) = (r,t) ∧
     n ≤ LENGTH env ⇒
     ∃as u.
       evaluate (bs,env,s) = (as,u) ∧
       (∀vs.
          as = Rval vs ⇒
          evaluate ([cb_to_bvi loc cb],vs,u) = (r,t) ∧
          ∀extras.
            evaluate ([cb_to_bvi loc cb],vs ++ extras,u) = (r,t)) ∧
       (∀e.
          as = Rerr e ⇒
          (as,u) = (r,t))) ∧
  (∀n loc tag args env s t r bs cb.
     bvi_to_cb_aux n loc tag args = SOME (bs,INR cb) ∧
     evaluate ([Op (BlockOp (Cons tag)) args],env,
               (s:('c,'ffi) bviSem$state)) = (r,t) ∧
     n ≤ LENGTH env ⇒
     ∃as u.
       evaluate (bs,env,s) = (as,u) ∧
       (∀vs.
          as = Rval vs ⇒
          evaluate ([cb_to_bvi loc cb],vs,u) = (r,t) ∧
          ∀extras.
            evaluate ([cb_to_bvi loc cb],vs ++ extras,u) = (r,t)) ∧
       (∀e.
          as = Rerr e ⇒
          (as,u) = (r,t)))
Proof
  ho_match_mp_tac bvi_to_cb_aux_ind
  >> rw []
  >> imp_res_tac bvi_to_cb_aux_wf_inr
  >> gvs []
  >- (* call *)
   (gvs [bvi_to_cb_aux_def, call_to_cb_def, CaseEq "prod", CaseEq "option"]
    >> rename [‘bind 0 args = (vs,n')’]
    >> gvs [evaluate_def, cb_to_bvi_def, evaluate_def]
    >> gvs [CaseEq "prod"]
    >> qmatch_asmsub_rename_tac ‘evaluate (args,env,s) = (res,_)’
    >> Cases_on ‘res’ >> gvs []
    >> drule evaluate_binders
    >> disch_then drule
    >> disch_then $ qspec_then ‘[]’ mp_tac
    >> strip_tac
    >> gvs []
    >> rw []
    >> drule evaluate_vars_expand_env
    >> disch_then $ qspec_then ‘extras’ mp_tac
    >> strip_tac
    >> gvs [])
  >- (* op *)
   (gvs [bvi_to_cb_aux_def, evaluate_def, cb_to_bvi_def, CaseEq "option"]
    >> Cases_on ‘op’ >> gvs [dest_Cons_def]
    >> Cases_on ‘b’ >> gvs [dest_Cons_def]
    >> gvs [CaseEq "prod", CaseEq "sum", PULL_EXISTS]
    >> first_x_assum drule
    >> gvs []
    >> strip_tac
    >> first_assum $ irule_at Any
    >> conj_tac
    >-
     (rw []
      >> gvs [cb_to_bvi_def, evaluate_def])
    >> rw []
    >- gvs [CaseEq "result", CaseEq "error_result"]
    >> gvs [CaseEq "result", CaseEq "error_result"])
  >> gvs [bvi_to_cb_aux_def]
  (* Cons *)
  >> rename [‘CallBlock _ left child right’, ‘evaluate ([Op _ (x1::x2::xs)],_,_) = _’]
  >> gvs [bvi_to_cb_aux_def, CaseEq "prod", CaseEq "option", CaseEq "sum", CaseEq "call_block", CaseEq "list"]
  >- (* INL *)
   (first_x_assum $ qspecl_then [‘env’, ‘s’] mp_tac
    >> gvs [evaluate_def, CaseEq "prod"]
    >> CASE_TAC >> gvs []
    >-
     (gvs [CaseEq "call_block", CaseEq "list"]
      >> gvs [do_app_def, do_app_aux_def]
      >> gvs [CaseEq "prod"]
      >> strip_tac
      >> gvs [evaluate_APPEND]
      >> Cases_on ‘as’ >> gvs []
      >> imp_res_tac evaluate_bvi_to_cb_aux_inl
      >> gvs []
      >> gvs [cb_to_bvi_def, evaluate_def]
      >> simp [Once evaluate_CONS, evaluate_def]
      >> first_assum $ qspec_then ‘v’ mp_tac
      >> strip_tac
      >> gvs [CaseEq "prod", CaseEq "result", do_app_def, do_app_aux_def, bvl_to_bvi_id]
      >> gvs [PULL_EXISTS]
      >> gvs [GSYM PULL_FORALL]
      >> first_assum $ qspec_then ‘s'’ mp_tac
      >> strip_tac
      >> imp_res_tac evaluate_IMP_LENGTH
      >> gvs [evaluate_shift_vars]
      >> gen_tac
      >> imp_res_tac evaluate_SING_IMP
      >> gvs []
      >> simp [Once evaluate_CONS]
      >> first_x_assum $ qspec_then ‘v ++ extras’ mp_tac
      >> strip_tac
      >> gvs []
      >> qspecl_then [‘vs2’, ‘v ++ extras’, ‘s'’, ‘a'’] mp_tac evaluate_shift_vars
      >> strip_tac
      >> gvs []
      >> first_x_assum $ qspec_then ‘s'’ mp_tac
      >> strip_tac
      >> drule evaluate_vars_expand_env
      >> disch_then $ qspec_then ‘extras’ mp_tac
      >> strip_tac
      >> gvs [])
    >> strip_tac
    >> gvs [CaseEq "call_block", CaseEq "list"]
    >> gvs [evaluate_APPEND]
    >> Cases_on ‘as’ >> gvs []
    >> imp_res_tac evaluate_bvi_to_cb_aux_inl
    >> gvs []
    >> gvs [cb_to_bvi_def, evaluate_def]
    >> simp [Once evaluate_CONS, evaluate_def]
    >> gvs [CaseEq "prod"]
    >> first_assum $ qspec_then ‘v’ mp_tac
    >> strip_tac
    >> gvs [CaseEq "prod", CaseEq "result", do_app_def, do_app_aux_def, bvl_to_bvi_id]
    >> rw []
    >> simp [Once evaluate_CONS]
    >> first_assum $ qspec_then ‘v ++ extras’ mp_tac
    >> strip_tac
    >> fs [])
  (* INR *)
  >> Cases_on ‘cb’ >> gvs [shift_cb_def]
  >> rename [‘CallBlock tag (0::shift_vars 1 left) (shift_cb 1 child) (shift_vars 1 right)’]
  >> simp [Once evaluate_CONS]
  >> gvs [evaluate_def, CaseEq "prod"]
  >> Cases_on ‘v4’ >> gvs []
  >> gvs [CaseEq "prod"]
  >> gvs [PULL_EXISTS]
  >> first_x_assum drule
  >> CASE_TAC >> gvs []
  >-
   (gvs [do_app_def, do_app_aux_def]
    >> strip_tac
    >> gvs []
    >> CASE_TAC >> gvs []
    >> gvs [cb_to_bvi_def, evaluate_def]
    >> simp [Once evaluate_CONS, evaluate_def]
    >> gvs [evaluate_APPEND]
    >> gvs [evaluate_shift_vars_sing]
    >> CASE_TAC
    >> gvs [CaseEq "prod", CaseEq "result", evaluate_shift_cb_sing]
    >> gvs [do_app_def, do_app_aux_def]
    >> rw []
    >> simp [Once evaluate_CONS, evaluate_def, evaluate_APPEND]
    >> imp_res_tac evaluate_SING_IMP
    >> gvs [bvl_to_bvi_id, evaluate_shift_vars_sing]
    >> first_assum $ qspec_then ‘extras’ mp_tac
    >> strip_tac
    >> gvs [evaluate_shift_cb_sing])
  >> strip_tac
  >> gvs []
  >> reverse CASE_TAC >> gvs []
  >> gvs [cb_to_bvi_def, evaluate_def]
  >> simp [Once evaluate_CONS, evaluate_def]
  >> gvs [evaluate_APPEND, evaluate_def]
  >> gvs [evaluate_shift_vars_sing]
  >> gvs [CaseEq "prod", evaluate_shift_cb_sing]
  >> conj_tac
  >- gvs [CaseEq "prod", CaseEq "result", do_app_def, do_app_aux_def]
  >> rw []
  >> simp [Once evaluate_CONS, evaluate_def, evaluate_APPEND, evaluate_shift_vars_sing]
  >> first_assum $ qspec_then ‘extras’ mp_tac
  >> strip_tac
  >> gvs [CaseEq "prod", CaseEq "result", do_app_def, do_app_aux_def, evaluate_shift_cb_sing]
QED

Theorem evaluate_bvi_to_cb_aux_inr = cj 2 evaluate_bvi_to_cb_aux_inr_lemma;

Theorem evaluate_bvi_to_cb:
  ∀cb n loc x env s t r bs.
    evaluate ([x],env,s) = (r,t) ∧
    bvi_to_cb n loc x = SOME (bs,cb) ∧
    n ≤ LENGTH env ⇒
    evaluate ([Let bs (cb_to_bvi loc cb)],env,s) = (r,t)
Proof
  rw []
  >> Cases_on ‘x’ >> gvs [bvi_to_cb_def, call_to_cb_def, CaseEq "option", CaseEq "prod", CaseEq "sum", CaseEq "exp"]
  >-
   (gvs [evaluate_def, bvi_to_cb_def, cb_to_bvi_def, CaseEq "prod"]
    >> gvs [CaseEq "result"]
    >> drule_then drule evaluate_binders
    >> disch_then $ qspec_then ‘[]’ mp_tac
    >> impl_tac >- gvs []
    >> strip_tac
    >> gvs []
    >> drule evaluate_vars_expand_env
    >> disch_then $ qspec_then ‘env’ mp_tac
    >> strip_tac
    >> gvs [])
  >> rename [‘Op op args’]
  >> Cases_on ‘op’ >> gvs [dest_Cons_def]
  >> Cases_on ‘b’ >> gvs [dest_Cons_def]
  >> drule_all evaluate_bvi_to_cb_aux_inr
  >> strip_tac
  >> simp [evaluate_def]
  >> CASE_TAC >> gvs []
QED

Theorem find_call_SOME[local]:
  ∀xs n loc i j.
    find_call n loc xs i = SOME j ⇒
    i ≤ j ∧ j < i + LENGTH xs ∧
    ∀k. k < LENGTH xs ∧ k ≠ j − i ⇒ pure_exp n (EL k xs)
Proof
  Induct >> simp [find_call_def]
  >> rpt gen_tac >> IF_CASES_TAC
  >- (
    strip_tac >> first_x_assum drule >> strip_tac >> simp []
    >> Cases >> simp [] >> strip_tac >> first_x_assum irule >> simp [])
  >> rw [] >> Cases_on ‘k’ >> gvs [EVERY_EL]
QED

Theorem float_call_SOME:
  ∀n loc x e.
    float_call n loc x = SOME e ⇒
    ∃xs b j op es us.
      x = Let xs b ∧
      j < LENGTH xs ∧
      (∀k. k < LENGTH xs ∧ k ≠ j ⇒ pure_exp n (EL k xs)) ∧
      inline (n + LENGTH xs) b = SOME (Op op es) ∧
      pure_exp (n + LENGTH xs) (Op op es) ∧
      subst xs (Op op es) = SOME (e,us) ∧
      ALL_DISTINCT us ∧ MEM j us
Proof
  rpt gen_tac
  >> Cases_on ‘x’ >> simp [float_call_def, AllCaseEqs ()]
  >> rw []
  >> drule find_call_SOME >> simp [] >> strip_tac
  >> qexists_tac ‘j’ >> simp []
QED

Theorem subst_Op:
  ∀xs op es e us.
    subst xs (Op op es) = SOME (e,us) ⇒ ∃es'. e = Op op es'
Proof
  rw [subst_def, AllCaseEqs ()] >> simp []
QED

Theorem subst_uses_lt_lemma[local]:
  (∀xs E e us.
     subst xs E = SOME (e,us) ⇒ EVERY (λi. i < LENGTH xs) us) ∧
  (∀xs Es es us.
     substs xs Es = SOME (es,us) ⇒ EVERY (λi. i < LENGTH xs) us)
Proof
  ho_match_mp_tac subst_ind
  >> rw [subst_def, AllCaseEqs ()] >> gvs [LLOOKUP_EQ_EL]
  >> res_tac
QED

Theorem subst_pure_fwd_lemma[local]:
  (∀xs E e us n.
     subst xs E = SOME (e,us) ∧ pure_exp (n + LENGTH xs) E ∧
     (∀i. MEM i us ⇒ pure_exp n (EL i xs)) ⇒
     pure_exp n e) ∧
  (∀xs Es es us n.
     substs xs Es = SOME (es,us) ∧ pure_exps (n + LENGTH xs) Es ∧
     (∀i. MEM i us ⇒ pure_exp n (EL i xs)) ⇒
     pure_exps n es)
Proof
  ho_match_mp_tac subst_ind
  >> rw [subst_def, AllCaseEqs ()] >> gvs [pure_exp_def, LLOOKUP_THM]
  >> rename [‘substs xs Es = SOME (es1,us)’, ‘pure_op op Es’]
  >> qpat_x_assum ‘substs _ _ = _’ mp_tac
  >> Cases_on ‘Es’ >> rw [subst_def, AllCaseEqs ()]
  >> Cases_on ‘op’ >> gvs [pure_op_def]
  >~ [‘IntOp i’] >- (Cases_on ‘i’ >> gvs [pure_op_def])
  >> rename1 ‘BlockOp bop’
  >> Cases_on ‘bop’ >> gvs [pure_op_def]
QED

Theorem subst_size_lemma[local]:
  (∀xs E e us.
     subst xs E = SOME (e,us) ⇒
     exp_size e + LENGTH us ≤
     exp_size E + SUM (MAP (λi. exp_size (EL i xs)) us)) ∧
  (∀xs Es es us.
     substs xs Es = SOME (es,us) ⇒
     list_size exp_size es + LENGTH us ≤
     list_size exp_size Es + SUM (MAP (λi. exp_size (EL i xs)) us))
Proof
  ho_match_mp_tac subst_ind
  >> rw [subst_def, AllCaseEqs ()] >> gvs [LLOOKUP_THM, SUM_APPEND]
  >> rpt (first_x_assum drule) >> simp []
QED

Theorem SUM_MAP_EL_distinct[local]:
  ∀us xs (f:α -> num).
    ALL_DISTINCT us ∧ EVERY (λi. i < LENGTH xs) us ⇒
    SUM (MAP (λi. f (EL i xs)) us) ≤ SUM (MAP f xs)
Proof
  rpt strip_tac
  >> ‘SUM (MAP (λi. f (EL i xs)) us) = ∑ (λi. f (EL i xs)) (set us)’ by (
    qpat_x_assum ‘ALL_DISTINCT _’ mp_tac >> qid_spec_tac ‘us’
    >> Induct >> rw [SUM_IMAGE_THM, DELETE_NON_ELEMENT_RWT])
  >> ‘SUM (MAP f xs) = ∑ (λi. f (EL i xs)) (count (LENGTH xs))’
    by simp [SUM_IMAGE_count_SUM_GENLIST, GENLIST_EL_MAP]
  >> simp []
  >> irule SUM_IMAGE_SUBSET_LE
  >> gvs [SUBSET_DEF, EVERY_MEM]
QED

Theorem subst_size_distinct[local]:
  ∀xs E e us.
    subst xs E = SOME (e,us) ∧ ALL_DISTINCT us ⇒
    exp_size e ≤ exp_size E + list_size exp_size xs
Proof
  rpt strip_tac
  >> drule (cj 1 subst_size_lemma) >> strip_tac
  >> drule (cj 1 subst_uses_lt_lemma) >> strip_tac
  >> qspecl_then [‘us’, ‘xs’, ‘exp_size’] mp_tac SUM_MAP_EL_distinct
  >> simp [] >> strip_tac
  >> ‘SUM (MAP exp_size xs) ≤ list_size exp_size xs’
    by (rpt (pop_assum kall_tac) >> Induct_on ‘xs’ >> simp [])
  >> simp []
QED

Theorem inline_size[local]:
  ∀m b E. inline m b = SOME E ⇒ exp_size E ≤ exp_size b
Proof
  recInduct inline_ind
  >> rw [inline_def, AllCaseEqs ()] >> simp []
  >> drule_all subst_size_distinct >> gvs []
QED

Theorem float_call_size:
  ∀n loc x e. float_call n loc x = SOME e ⇒ exp_size e < exp_size x
Proof
  rpt strip_tac
  >> drule float_call_SOME >> strip_tac >> gvs []
  >> drule_all subst_size_distinct >> drule inline_size >> simp []
QED

Theorem subst_no_mutcons_lemma[local]:
  (∀xs E e us.
     subst xs E = SOME (e,us) ∧ EVERY no_mutcons xs ∧ no_mutcons E ⇒
     no_mutcons e) ∧
  (∀xs Es es us.
     substs xs Es = SOME (es,us) ∧ EVERY no_mutcons xs ∧ EVERY no_mutcons Es ⇒
     EVERY no_mutcons es)
Proof
  ho_match_mp_tac subst_ind
  >> rw [subst_def, AllCaseEqs ()] >> gvs [LLOOKUP_THM, ETA_THM]
  >~ [‘no_mutcons (EL _ _)’] >- gvs [EVERY_EL]
  >> rpt (first_x_assum drule) >> simp []
QED

Theorem inline_no_mutcons[local]:
  ∀m b E. inline m b = SOME E ∧ no_mutcons b ⇒ no_mutcons E
Proof
  recInduct inline_ind
  >> rw [inline_def, AllCaseEqs ()] >> gvs [ETA_THM]
  >> drule (cj 1 subst_no_mutcons_lemma) >> simp []
QED

Theorem float_call_no_mutcons:
  ∀n loc x e. float_call n loc x = SOME e ∧ no_mutcons x ⇒ no_mutcons e
Proof
  rpt strip_tac
  >> drule float_call_SOME >> strip_tac >> gvs [ETA_THM]
  >> drule_all inline_no_mutcons >> strip_tac
  >> drule (cj 1 subst_no_mutcons_lemma) >> simp []
QED

Theorem pure_exps_EVERY[local]:
  ∀n xs. pure_exps n xs ⇔ EVERY (pure_exp n) xs
Proof
  Induct_on ‘xs’ >> simp [pure_exp_def]
QED

Theorem evaluate_EL_pure[local]:
  ∀xs n env (s:('c,'ffi) bviSem$state) vs s1 i.
    evaluate (xs,env,s) = (Rval vs,s1) ∧ i < LENGTH xs ∧
    pure_exp n (EL i xs) ∧ n ≤ LENGTH env ⇒
    ∀(t:('c,'ffi) bviSem$state).
      evaluate ([EL i xs],env,t) = (Rval [EL i vs],t)
Proof
  Induct >> simp [] >> rpt gen_tac
  >> simp [Once evaluate_CONS] >> strip_tac
  >> gvs [CaseEq "prod", CaseEq "result"]
  >> drule evaluate_SING_IMP >> strip_tac >> gvs []
  >> Cases_on ‘i’ >> gvs []
  >- (
    drule_all (cj 1 evaluate_pure_exp_lemma) >> strip_tac
    >> first_assum (qspec_then ‘s’ mp_tac) >> simp [])
  >> first_x_assum drule_all >> simp []
QED

Theorem evaluate_bindings_except[local]:
  ∀xs j n env (s:('c,'ffi) bviSem$state).
    j < LENGTH xs ∧
    (∀k. k < LENGTH xs ∧ k ≠ j ⇒ pure_exp n (EL k xs)) ∧
    n ≤ LENGTH env ⇒
    evaluate ([EL j xs],env,s) =
    case evaluate (xs,env,s) of
    | (Rval vs,s1) => (Rval [EL j vs],s1)
    | (Rerr err,s1) => (Rerr err,s1)
Proof
  Induct >> simp [] >> qx_gen_tac ‘x’ >> rpt gen_tac >> strip_tac
  >> CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [evaluate_CONS]))
  >> namedCases_on ‘j’ ["", "i"] >> gvs []
  >- (
    ‘pure_exps n xs’ by (
      simp [pure_exps_EVERY, EVERY_EL] >> rpt strip_tac
      >> rename1 ‘EL k xs’
      >> qpat_x_assum ‘∀k. _ ⇒ pure_exp _ _’ (qspec_then ‘SUC k’ mp_tac)
      >> simp [])
    >> drule_all (cj 2 evaluate_pure_exp_lemma) >> strip_tac
    >> namedCases_on ‘evaluate ([x],env,s)’ ["r s2"]
    >> namedCases_on ‘r’ ["w", "err"] >> gvs []
    >> drule evaluate_SING_IMP >> strip_tac >> gvs [])
  >> ‘pure_exp n x’
    by (qpat_x_assum ‘∀k. _ ⇒ pure_exp _ _’ (qspec_then ‘0’ mp_tac) >> simp [])
  >> drule_all (cj 1 evaluate_pure_exp_lemma) >> strip_tac >> simp []
  >> qpat_x_assum ‘∀j n env s. _’ (qspecl_then [‘i’, ‘n’, ‘env’, ‘s’] mp_tac)
  >> impl_tac >- (
    rw [] >> qpat_x_assum ‘∀k. _ ⇒ pure_exp _ _’ (qspec_then ‘SUC k’ mp_tac)
    >> simp [])
  >> disch_then SUBST1_TAC
  >> namedCases_on ‘evaluate (xs,env,s)’ ["r s1"]
  >> Cases_on ‘r’ >> simp []
QED

Theorem evaluate_subst_0_lemma[local]:
  (∀xs E e us n env (s:('c,'ffi) bviSem$state) vs s1.
     subst xs E = SOME (e,us) ∧
     (∀i. MEM i us ⇒ pure_exp n (EL i xs)) ∧
     evaluate (xs,env,s) = (Rval vs,s1) ∧ n ≤ LENGTH env ⇒
     ∀(t:('c,'ffi) bviSem$state).
       evaluate ([e],env,t) = evaluate ([E],vs ++ env,t)) ∧
  (∀xs Es es us n env (s:('c,'ffi) bviSem$state) vs s1.
     substs xs Es = SOME (es,us) ∧
     (∀i. MEM i us ⇒ pure_exp n (EL i xs)) ∧
     evaluate (xs,env,s) = (Rval vs,s1) ∧ n ≤ LENGTH env ⇒
     ∀(t:('c,'ffi) bviSem$state).
       evaluate (es,env,t) = evaluate (Es,vs ++ env,t))
Proof
  ho_match_mp_tac subst_ind
  >> rw [subst_def, AllCaseEqs ()]
  >~ [‘LLOOKUP xs _ = NONE’] >- (
    gvs [LLOOKUP_THM] >> imp_res_tac evaluate_IMP_LENGTH
    >> rw [evaluate_def, EL_APPEND2])
  >~ [‘LLOOKUP xs _ = SOME _’] >- (
    gvs [LLOOKUP_EQ_EL] >> imp_res_tac evaluate_IMP_LENGTH
    >> drule_all evaluate_EL_pure >> simp [evaluate_def, EL_APPEND1])
  >~ [‘evaluate ([Op _ _],_,_)’] >- (
    first_x_assum drule_all >> strip_tac >> simp [evaluate_def])
  >~ [‘evaluate ([],_,_)’] >- simp [evaluate_def]
  >> gvs [DISJ_IMP_THM, FORALL_AND_THM]
  >> rpt (first_x_assum drule_all >> strip_tac)
  >> once_rewrite_tac [evaluate_CONS] >> simp []
QED

Theorem evaluate_subst_1_lemma[local]:
  (∀xs E e us j n env (s:('c,'ffi) bviSem$state) s1.
     subst xs E = SOME (e,us) ∧ ALL_DISTINCT us ∧ MEM j us ∧
     (∀k. k < LENGTH xs ∧ k ≠ j ⇒ pure_exp n (EL k xs)) ∧
     pure_exp (n + LENGTH xs) E ∧ n ≤ LENGTH env ⇒
     (∀vs. evaluate (xs,env,s) = (Rval vs,s1) ⇒
           evaluate ([e],env,s) = evaluate ([E],vs ++ env,s1)) ∧
     (∀err. evaluate (xs,env,s) = (Rerr err,s1) ⇒
            evaluate ([e],env,s) = (Rerr err,s1))) ∧
  (∀xs Es es us j n env (s:('c,'ffi) bviSem$state) s1.
     substs xs Es = SOME (es,us) ∧ ALL_DISTINCT us ∧ MEM j us ∧
     (∀k. k < LENGTH xs ∧ k ≠ j ⇒ pure_exp n (EL k xs)) ∧
     pure_exps (n + LENGTH xs) Es ∧ n ≤ LENGTH env ⇒
     (∀vs. evaluate (xs,env,s) = (Rval vs,s1) ⇒
           evaluate (es,env,s) = evaluate (Es,vs ++ env,s1)) ∧
     (∀err. evaluate (xs,env,s) = (Rerr err,s1) ⇒
            evaluate (es,env,s) = (Rerr err,s1)))
Proof
  ho_match_mp_tac subst_ind >> simp []
  >> rpt strip_tac
  >> gvs [subst_def, AllCaseEqs (), pure_exp_def]
  >~ [‘evaluate ([Var _],_,_)’] >- (
    gvs [LLOOKUP_EQ_EL]
    >> drule_all evaluate_bindings_except
    >> disch_then (qspec_then ‘s’ mp_tac)
    >> imp_res_tac evaluate_IMP_LENGTH
    >> simp [evaluate_def, EL_APPEND1])
  >~ [‘LLOOKUP _ _ = SOME _’] >- (
    gvs [LLOOKUP_EQ_EL]
    >> drule_all evaluate_bindings_except
    >> disch_then (qspec_then ‘s’ mp_tac)
    >> simp [])
  >~ [‘evaluate ([Op _ _],_,_) = evaluate _’] >- (
    first_x_assum drule_all
    >> disch_then (qspecl_then [‘s’, ‘s1’] strip_assume_tac)
    >> first_x_assum drule >> strip_tac
    >> simp [evaluate_def])
  >~ [‘evaluate ([Op _ _],_,_)’] >- (
    first_x_assum drule_all
    >> disch_then (qspecl_then [‘s’, ‘s1’] strip_assume_tac)
    >> first_x_assum drule >> strip_tac
    >> simp [evaluate_def])
  >> rename [‘subst xs E = SOME (e1,u1)’, ‘substs xs Es = SOME (es1,u2)’]
  >> gvs [ALL_DISTINCT_APPEND]
  >~ [‘evaluate (_::_,_,_) = evaluate _’] >- (
    (* the hole is in the head *)
    qpat_x_assum ‘∀j n env s s1. MEM j u1 ∧ _ ⇒ _’
      (qspecl_then [‘j’, ‘n’, ‘env’, ‘s’, ‘s1’] mp_tac)
    >> impl_tac >- simp []
    >> strip_tac >> first_x_assum drule >> strip_tac
    >> ‘∀i. MEM i u2 ⇒ pure_exp n (EL i xs)’ by (
      drule (cj 2 subst_uses_lt_lemma) >> rw [EVERY_MEM]
      >> qpat_x_assum ‘∀k. _ ⇒ pure_exp _ _’ irule
      >> simp [] >> strip_tac >> gvs [])
    >> drule_all (cj 2 evaluate_subst_0_lemma) >> strip_tac
    >> imp_res_tac evaluate_IMP_LENGTH
    >> drule (cj 1 evaluate_pure_exp_lemma)
    >> disch_then (qspec_then ‘vs ++ env’ mp_tac) >> impl_tac >- simp []
    >> strip_tac
    >> once_rewrite_tac [evaluate_CONS] >> simp [])
  >~ [‘evaluate (_::_,_,_) = evaluate _’] >- (
    (* the hole is in the tail, after a pure head *)
    ‘∀i. MEM i u1 ⇒ pure_exp n (EL i xs)’ by (
      drule (cj 1 subst_uses_lt_lemma) >> rw [EVERY_MEM]
      >> qpat_x_assum ‘∀k. _ ⇒ pure_exp _ _’ irule
      >> simp [] >> strip_tac >> gvs [])
    >> drule_all (cj 1 evaluate_subst_0_lemma) >> strip_tac
    >> qpat_x_assum ‘∀j n env s s1. MEM j u2 ∧ _ ⇒ _’
         (qspecl_then [‘j’, ‘n’, ‘env’, ‘s’, ‘s1’] mp_tac)
    >> impl_tac >- simp []
    >> strip_tac >> first_x_assum drule >> strip_tac
    >> imp_res_tac evaluate_IMP_LENGTH
    >> drule (cj 1 evaluate_pure_exp_lemma)
    >> disch_then (qspec_then ‘vs ++ env’ mp_tac) >> impl_tac >- simp []
    >> strip_tac
    >> once_rewrite_tac [evaluate_CONS] >> simp [])
  >~ [‘evaluate (_::_,_,_)’] >- (
    (* the hole is in the head *)
    qpat_x_assum ‘∀j n env s s1. MEM j u1 ∧ _ ⇒ _’
      (qspecl_then [‘j’, ‘n’, ‘env’, ‘s’, ‘s1’] mp_tac)
    >> impl_tac >- simp []
    >> strip_tac >> first_x_assum drule >> strip_tac
    >> once_rewrite_tac [evaluate_CONS] >> simp [])
  (* the hole is in the tail, after a pure head *)
  >> ‘∀i. MEM i u1 ⇒ pure_exp n (EL i xs)’ by (
    drule (cj 1 subst_uses_lt_lemma) >> rw [EVERY_MEM]
    >> qpat_x_assum ‘∀k. _ ⇒ pure_exp _ _’ irule
    >> simp [] >> strip_tac >> gvs [])
  >> drule_all (cj 1 subst_pure_fwd_lemma) >> strip_tac
  >> drule_all (cj 1 evaluate_pure_exp_lemma) >> strip_tac
  >> qpat_x_assum ‘∀j n env s s1. MEM j u2 ∧ _ ⇒ _’
       (qspecl_then [‘j’, ‘n’, ‘env’, ‘s’, ‘s1’] mp_tac)
  >> impl_tac >- simp []
  >> strip_tac >> first_x_assum drule >> strip_tac
  >> once_rewrite_tac [evaluate_CONS] >> simp []
QED

Theorem evaluate_inline[local]:
  ∀m b E env (s:('c,'ffi) bviSem$state).
    inline m b = SOME E ∧ m ≤ LENGTH env ⇒
    evaluate ([b],env,s) = evaluate ([E],env,s)
Proof
  recInduct inline_ind
  >> rw [inline_def, AllCaseEqs ()]
  >> ‘pure_exps m xs’ by simp [pure_exps_EVERY]
  >> drule_all (cj 2 evaluate_pure_exp_lemma) >> strip_tac
  >> first_assum (qspec_then ‘s’ assume_tac)
  >> imp_res_tac evaluate_IMP_LENGTH
  >> ‘∀i. MEM i us ⇒ pure_exp m (EL i xs)’ by (
    drule (cj 1 subst_uses_lt_lemma) >> rw [EVERY_MEM] >> gvs [EVERY_EL])
  >> drule_all (cj 1 evaluate_subst_0_lemma) >> strip_tac
  >> simp [evaluate_def]
QED

Theorem evaluate_float_call:
  ∀n loc x e env (s:('c,'ffi) bviSem$state).
    float_call n loc x = SOME e ∧ n ≤ LENGTH env ⇒
    evaluate ([x],env,s) = evaluate ([e],env,s)
Proof
  rpt strip_tac
  >> drule float_call_SOME >> strip_tac >> gvs []
  >> drule_all (cj 1 evaluate_subst_1_lemma)
  >> disch_then (qspec_then ‘s’ mp_tac)
  >> namedCases_on ‘evaluate (xs,env,s)’ ["r s1"]
  >> disch_then (qspec_then ‘s1’ strip_assume_tac)
  >> Cases_on ‘r’ >> gvs []
  >> CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [evaluate_def])) >> simp []
  >> imp_res_tac evaluate_IMP_LENGTH
  >> drule evaluate_inline >> disch_then irule >> simp []
QED

Theorem float_call_rewrite:
  ∀n loc x e loc_opt p i.
    float_call n loc x = SOME e ⇒
    rewrite_wrapper loc loc_opt n x = rewrite_wrapper loc loc_opt n e ∧
    rewrite_worker loc loc_opt p i n x = rewrite_worker loc loc_opt p i n e
Proof
  rpt gen_tac >> strip_tac
  >> drule float_call_SOME >> strip_tac
  >> drule subst_Op >> strip_tac
  >> gvs [rewrite_wrapper_def, rewrite_worker_def]
QED

Theorem WF_I_I[local]:
  WF (measure I LEX measure I)
Proof
  irule WF_LEX >> simp [prim_recTheory.WF_measure]
QED

Definition optimised_code_def:
  optimised_code loc loc_opt c1 c2 ⇔
    ∃arity body body_wrap body_work md.
      lookup loc c1 = SOME (arity,body,md) ∧
      lookup loc c2 = SOME (arity,body_wrap,md) ∧
      lookup loc_opt c2 = SOME (arity + 2,body_work,add_annotation BVI_Worker md) ∧
      rewrite_wrapper loc loc_opt arity body = SOME body_wrap ∧
      rewrite_worker loc loc_opt arity (arity + 1) arity body = body_work
End

(* what evaluation preserves about the heap, see evaluate_rewrite_tmc *)
Definition heap_ok_def:
  heap_ok f refs f1 refs1 changed ⇔
    f SUBMAP f1 ∧
    only_fresh f f1 refs ∧
    holes_unchanged_except f refs refs1 changed ∧
    holes_still_not_finalised f refs refs1
End

Theorem heap_ok_trans:
  heap_ok f refs f1 refs1 changed1 ∧
  heap_ok f1 refs1 f2 refs2 changed2 ∧
  changed1 SUBSET changed ∧ changed2 SUBSET changed ∧
  FDOM refs SUBSET FDOM refs1 ⇒
  heap_ok f refs f2 refs2 changed
Proof
  rw [heap_ok_def]
  >- imp_res_tac SUBMAP_TRANS
  >- (irule only_fresh_trans >> rpt $ first_assum $ irule_at Any)
  >- metis_tac [holes_unchanged_except_trans, holes_unchanged_except_subset]
  >> imp_res_tac holes_still_not_finalised_trans
QED

Theorem hole_has_some_val:
  hole_has_val f env1 env2 refs c ∧
  heap_ok f refs f1 refs1 changed ⇒
  ∃c1. hole_has_val f1 env1 env2 refs1 c1
Proof
  rw [hole_has_val_def,heap_ok_def]
  >> gvs [holes_unchanged_except_def]
  >> first_x_assum drule_all
  >> strip_tac >> gvs []
  >> spose_not_then assume_tac
  >> gvs [only_fresh_def]
  >> first_x_assum drule_all
  >> gvs [FLOOKUP_DEF]
QED

Definition leave_join_def[simp]:
  leave_join (Rerr (Rraise (Jump n vs))) = Rerr (Rraise (Jump (n-1) vs)) ∧
  leave_join res = res
End

Theorem evaluate_Join_leave:
  evaluate ([body],env,s) = (res,s1) ∧
  (∀vs. res ≠ Rerr (Rraise (Jump 0 vs))) ⇒
  evaluate ([Join k rhs body],env,s) = (leave_join res,s1)
Proof
  rw [evaluate_def] >> rpt (CASE_TAC >> gvs [])
QED

Theorem evaluate_Join_rhs:
  evaluate ([body],env,s) = (Rerr (Rraise (Jump 0 vs)),s1) ⇒
  evaluate ([Join (LENGTH vs) rhs body],env,s) = evaluate ([rhs],vs ++ env,s1)
Proof
  rw [evaluate_def]
QED

Theorem result_rel_leave_join:
  result_rel (LIST_REL (v_rel f)) (eor_rel f) r r' ⇒
  result_rel (LIST_REL (v_rel f)) (eor_rel f) (leave_join r) (leave_join r') ∧
  ((∃vs. r' = Rerr (Rraise (Jump 0 vs))) ⇔ ∃vs. r = Rerr (Rraise (Jump 0 vs)))
Proof
  Cases_on ‘r’ >> Cases_on ‘r'’ >> gvs []
  >> rename1 ‘exc_rel _ e1 e2’
  >> Cases_on ‘e1’ >> Cases_on ‘e2’ >> gvs []
  >> rename1 ‘eor_rel _ x1 x2’
  >> Cases_on ‘x1’ >> Cases_on ‘x2’ >> gvs [] >> rw []
QED

Theorem opt_res_rel_leave_join:
  opt_res_rel f r r' ⇒
  opt_res_rel f (leave_join r) (leave_join r') ∧
  ((∃vs. r' = Rerr (Rraise (Jump 0 vs))) ⇔ ∃vs. r = Rerr (Rraise (Jump 0 vs))) ∧
  ∀v. leave_join r = Rval v ⇒ r = Rval v
Proof
  Cases_on ‘r’ >> Cases_on ‘r'’ >> gvs [opt_res_rel_def]
  >> rename1 ‘exc_rel _ e1 e2’
  >> Cases_on ‘e1’ >> Cases_on ‘e2’ >> gvs []
  >> rename1 ‘eor_rel _ x1 x2’
  >> Cases_on ‘x1’ >> Cases_on ‘x2’ >> gvs [] >> rw []
QED

Theorem eor_rel_Jump:
  eor_rel f (Jump n vs) v ⇔ ∃vs'. v = Jump n vs' ∧ LIST_REL (v_rel f) vs vs'
Proof
  Cases_on ‘v’ >> gvs [] >> metis_tac []
QED

Theorem opt_res_rel_Jump:
  opt_res_rel f (Rerr (Rraise (Jump n vs))) r ⇔
    ∃vs'. r = Rerr (Rraise (Jump n vs')) ∧ LIST_REL (v_rel f) vs vs'
Proof
  Cases_on ‘r’ >> gvs [opt_res_rel_def, eor_rel_Jump, PULL_EXISTS]
QED

Theorem optimised_code_mono:
  optimised_code loc loc_opt s1.code s2.code ∧
  evaluate (xs,env1,s1) = (r1,u1) ∧
  evaluate (ys,env2,s2) = (r2,u2) ⇒
  optimised_code loc loc_opt u1.code u2.code
Proof
  rw [optimised_code_def]
  >> imp_res_tac evaluate_code_mono
  >> gvs [subspt_def, domain_lookup, PULL_EXISTS]
  >> res_tac >> gvs []
QED

Theorem evaluate_rewrite_tmc:
  ∀n xs ^s env1 r t opt f s' env2 loc.
    evaluate (xs,env1,s) = (r,t) ∧
    n = (s.clock, list_size exp_size xs) ∧
    env_rel opt f env1 env2 ∧ EVERY no_mutcons xs ∧
    state_rel f s s' ∧
    (opt ⇒ LENGTH xs = 1) ∧
    r ≠ Rerr (Rabort Rtype_error) ⇒
    ∃t' f' r'.
      evaluate (xs,env2,s') = (r',t') ∧
      result_rel (LIST_REL (v_rel f')) (eor_rel f') r r' ∧
      state_rel f' t t' ∧
      f SUBMAP f' ∧
      only_fresh f f' s'.refs ∧
      holes_unchanged_except f s'.refs t'.refs ∅ ∧
      holes_still_not_finalised f s'.refs t'.refs ∧
      (∀loc_opt.
         optimised_code loc loc_opt s.code s'.code ⇒
         (∀wrap.
            LENGTH xs = 1 ∧
            rewrite_wrapper loc loc_opt (LENGTH env1) (HD xs) = SOME wrap ⇒
            ∃t_wrap f_wrap r_wrap.
              evaluate ([wrap], env2, s') = (r_wrap,t_wrap) ∧
              result_rel (LIST_REL (v_rel f_wrap)) (eor_rel f_wrap) r r_wrap ∧
              state_rel f_wrap t t_wrap ∧
              f SUBMAP f_wrap ∧
              only_fresh f f_wrap s'.refs ∧
              holes_unchanged_except f s'.refs t_wrap.refs ∅ ∧
              holes_still_not_finalised f s'.refs t_wrap.refs) ∧
         (opt ⇒
          (∀i j hole_ptr work.
             i = LENGTH env1 ∧
             j = LENGTH env1 + 1 ∧
             (∃c. hole_has_val f env1 env2 s'.refs c) ∧
             hole_not_finalised s'.refs hole_ptr ∧
             rewrite_worker loc loc_opt i j (LENGTH env1) (HD xs) = work ∧
             env2❲i❳ = RefPtr F hole_ptr ⇒
             ∃r_work f_work t_work.
               evaluate ([work], env2, s') = (r_work,t_work) ∧
               opt_res_rel f_work r r_work ∧
               state_rel f_work t t_work ∧
               f SUBMAP f_work ∧
               only_fresh f f_work s'.refs ∧
               holes_unchanged_except f s'.refs t_work.refs {hole_ptr} ∧
               holes_still_not_finalised f s'.refs t_work.refs ∧
               ∀res_v.
                 r = Rval [res_v] ⇒
                 ∃res_v'.
                   mb_rel f_work s'.refs (t_work.refs \\ hole_ptr) res_v res_v' ∧
                   hole_has_val f env1 env2 t_work.refs res_v')))
Proof
  ho_match_mp_tac $ MATCH_MP WF_INDUCTION_THM WF_I_I
  >> simp [FORALL_PROD]
  >> rpt gen_tac >> disch_tac
  >> rpt gen_tac >> disch_tac
  >> gvs [LEX_DEF,PULL_FORALL]
  >> ‘∀n0 n1 b. n1 < n0 ∨ n1 = n0 ∧ b ⇔ n1 < n0 ∨ n1 ≤ n0:num ∧ b’ by
    (rw [] >> eq_tac >> rw [] >> fs [])
  >> pop_assum $ fs o single
  (* -- at this point the indfuction is set up -- *)
  >> Cases_on ‘xs’
  >~ [‘evaluate ([],_,_)’] >-
   (gvs [evaluate_def]
    >> first_x_assum $ irule_at Any
    >> fs [only_fresh_def, holes_unchanged_except_def, holes_still_not_finalised_def])
  >> reverse $ Cases_on ‘t'’
  >~ [‘evaluate (x::y::xs,_,_)’] >- suspend "list"
  >> reverse $ Cases_on ‘bvi_to_cb (LENGTH env1) loc h’
  >-
   (Cases_on ‘x’
    >> gvs []
    >> rename [‘bvi_to_cb _ _ x = SOME (bs,cb)’]
    >- suspend "call_block")
  >> Cases_on ‘h’
  >~ [‘Var n’] >- suspend "var"
  >~ [‘If x1 x2 x3’] >- suspend "if"
  >~ [‘Let xs x2’] >- suspend "lett"
  >~ [‘Raise x’] >- suspend "raise"
  >~ [‘Op op xs’] >- suspend "op_non_opt"
  >~ [‘Tick x’] >- suspend "tick"
  >~ [‘Force force_loc n’] >- suspend "force"
  >~ [‘Call ticks dest xs handler’] >- suspend "call_non_opt"
  >~ [‘LetCall rets ticks dest args x’] >- suspend "letcall"
  >~ [‘Return es’] >- suspend "return"
  >~ [‘Join k rhs body’] >- suspend "join"
  >~ [‘Exit k es’] >- suspend "exit"
QED

Resume evaluate_rewrite_tmc[op_non_opt]:
  gvs [evaluate_def]
  >> gvs [CaseEq "prod", PULL_EXISTS]
  >> rename [‘evaluate (xs,env,s) = (rs,u)’]
  >> first_assum $ qspecl_then [‘xs’, ‘s’, ‘env’] mp_tac
  >> impl_tac >- gvs []
  >> disch_then drule
  >> drule_all env_rel_relax_opt
  >> strip_tac
  >> rpt $ disch_then drule
  >> impl_tac >- gvs [CaseEq "prod", CaseEq "result"]
  >> disch_then $ qspec_then ‘loc’ mp_tac
  >> strip_tac
  >> gvs [GSYM PULL_FORALL]
  >> rename [‘evaluate (xs,env2,s') = (rs',u')’]
  >> reverse $ Cases_on ‘rs’ >> gvs []
  >- (* Error evaluating args *)
   (rename [‘evaluate (xs,env2,s') = (Rerr e',t')’]
    >> qexists‘f''’
    >> gvs []
    >> strip_tac >> gvs []
    >> rw []
    >- gvs [rewrite_wrapper_def]
    >> gvs [rewrite_worker_def]
    >> gvs [evaluate_def, fill_hole_def, opt_res_rel_def]
    >> rpt $ first_assum $ irule_at Any
    >> irule holes_unchanged_except_subset
    >> first_assum $ irule_at Any
    >> gvs [])
  >> rename [‘LIST_REL (v_rel f'') vs vs'’]
  >> reverse $ Cases_on ‘do_app op (REVERSE vs) u’ >> gvs []
  >- (* FFI *)
   (qrefinel [‘_’, ‘f''’, ‘_’]
    >> drule do_app_err
    >> strip_tac >> gvs []
    >> rename [‘do_app (FFI i) (REVERSE vs) u = Rerr (Rabort (Rffi_error e))’]
    >> drule do_app_op_err_rel
    >> disch_then $ qspecl_then [‘REVERSE vs'’, ‘u'’, ‘f''’] mp_tac
    >> disch_then drule
    >> drule $ iffLR list_rel_reverse
    >> gvs []
    >> rw []
    >- gvs [rewrite_wrapper_def]
    >> gvs [rewrite_worker_def, evaluate_def, fill_hole_def, opt_res_rel_def]
    >> rpt $ first_assum $ irule_at Any
    >> irule holes_unchanged_except_subset
    >> first_assum $ irule_at Any
    >> gvs [])
  >> rename [‘do_app _ (REVERSE vs) u = Rval v’]
  >> gvs [CaseEq "prod"]
  >> rename [‘do_app op _ _ = Rval (v,r)’]
  >> drule $ iffLR list_rel_reverse
  >> strip_tac
  >> drule_all do_app_op_rel
  >> strip_tac
  >> gvs []
  >> first_assum $ irule_at Any
  >> gvs []
  >> conj_asm1_tac
  >- imp_res_tac SUBMAP_TRANS
  >> conj_asm1_tac
  >-
   (irule only_fresh_trans
    >> rpt $ first_assum $ irule_at Any
    >> imp_res_tac evaluate_refs_SUBSET)
  >> conj_asm1_tac
  >- imp_res_tac holes_unchanged_except_trans
  >> conj_asm1_tac
  >- imp_res_tac holes_still_not_finalised_trans
  >> rw []
  >- gvs [rewrite_wrapper_def]
  >> gvs [rewrite_worker_def]
  >> ho_match_mp_tac evaluate_fill_hole_val
  >> rpt $ first_assum $ irule_at Any
  >> gvs [evaluate_def]
QED

Definition hypothesis_def:
  hypothesis xs' (s'' : (num # γ, 'ffi) bviSem$state) clock ⇔
  s''.clock < clock ⇒
  ∀env1' r' t' opt' f' s'³' env2' loc'.
            evaluate (xs',env1',s'') = (r',t') ∧
            env_rel opt' f' env1' env2' ∧ EVERY no_mutcons xs' ∧
            state_rel f' s'' s'³' ∧
            (opt' ⇒ LENGTH xs' = 1) ∧
            r' ≠ Rerr (Rabort Rtype_error) ⇒
            ∃t'' f'' r''.
              evaluate (xs',env2',s'³') = (r'',t'') ∧
              result_rel (LIST_REL (v_rel f'')) (eor_rel f'') r' r'' ∧
              state_rel f'' t' t'' ∧ f' ⊑ f'' ∧ only_fresh f' f'' s'³'.refs ∧
              holes_unchanged_except f' s'³'.refs t''.refs ∅ ∧
              holes_still_not_finalised f' s'³'.refs t''.refs ∧
              ∀loc_opt.
                optimised_code loc' loc_opt s''.code s'³'.code ⇒
                (∀wrap.
                   LENGTH xs' = 1 ∧
                   rewrite_wrapper loc' loc_opt (LENGTH env1') (HD xs') = SOME wrap ⇒
                   ∃t_wrap f_wrap r_wrap.
                     evaluate ([wrap],env2',s'³') = (r_wrap,t_wrap) ∧
                     result_rel (LIST_REL (v_rel f_wrap)) (eor_rel f_wrap) r'
                       r_wrap ∧ state_rel f_wrap t' t_wrap ∧ f' ⊑ f_wrap ∧
                     only_fresh f' f_wrap s'³'.refs ∧
                     holes_unchanged_except f' s'³'.refs t_wrap.refs ∅ ∧
                     holes_still_not_finalised f' s'³'.refs t_wrap.refs) ∧
                (opt' ⇒
                 ∀hole_ptr.
                   (∃c. hole_has_val f' env1' env2' s'³'.refs c) ∧
                   hole_not_finalised s'³'.refs hole_ptr ∧
                   env2'❲LENGTH env1'❳ = RefPtr F hole_ptr ⇒
                   ∃r_work f_work t_work.
                     evaluate
                       ([rewrite_worker loc' loc_opt (LENGTH env1')
                           (LENGTH env1' + 1) (LENGTH env1') (HD xs')],env2',s'³') =
                     (r_work,t_work) ∧ opt_res_rel f_work r' r_work ∧
                     state_rel f_work t' t_work ∧ f' ⊑ f_work ∧
                     only_fresh f' f_work s'³'.refs ∧
                     holes_unchanged_except f' s'³'.refs t_work.refs {hole_ptr} ∧
                     holes_still_not_finalised f' s'³'.refs t_work.refs ∧
                     ∀res_v.
                       r' = Rval [res_v] ⇒
                       ∃res_v'.
                         mb_rel f_work s'³'.refs (t_work.refs \\ hole_ptr) res_v res_v' ∧
                         hole_has_val f' env1' env2' t_work.refs res_v')
End

Definition alloc_hole_has_val_def:
  alloc_hole_has_val f refs extras i_ptr c_idx c ⇔
    ∃hole_ptr tag left right.
      i_ptr < LENGTH extras ∧
      extras❲i_ptr❳ = RefPtr F hole_ptr ∧
      c_idx = LENGTH left ∧
      backend_common$small_enough_int (&LENGTH left) ∧
      hole_ptr ∉ FRANGE f ∧
      FLOOKUP refs hole_ptr = SOME (MutBlock tag F left c right)
End

Theorem wf_vars_list_rel:
  ∀vars opt f env1 env2.
    env_rel opt f env1 env2 ∧
    wf_vars (LENGTH env1) vars ⇒
    LIST_REL (v_rel f) (MAP (λn. EL n env1) vars) (MAP (λn. EL n env2) vars)
Proof
  Induct
  >- rw []
  >> rw []
  >- gvs [wf_vars_def, env_rel_def, EL_APPEND_EQN, LIST_REL_EL_EQN]
  >> first_x_assum $ irule
  >> first_assum $ irule_at Any
  >> gvs [wf_vars_def]
QED

Theorem wf_vars_env_rel:
  ∀vars opt f env1 env2.
    env_rel opt f env1 env2 ∧
    wf_vars (LENGTH env1) vars ⇒
    env_rel F f (MAP (λn. env1❲n❳) vars) (MAP (λn. env2❲n❳) vars)
Proof
  rw []
  >> imp_res_tac wf_vars_list_rel
  >> gvs [env_rel_def]
  >> first_assum $ irule_at Any
  >> imp_res_tac LIST_REL_LENGTH
  >> gvs [EL_APPEND_EQN]
QED

Theorem wf_vars_env_rel_opt:
  ∀vars opt f env1 env2 ptr idx.
    env_rel opt f env1 env2 ∧
    wf_vars (LENGTH env1) vars ∧
    backend_common$small_enough_int idx ⇒
    env_rel T f (MAP (λn. env1❲n❳) vars) (MAP (λn. env2❲n❳) vars ++ [RefPtr F ptr; Number idx])
Proof
  rw []
  >> imp_res_tac wf_vars_env_rel
  >> simp [env_rel_def]
  >> qexistsl [‘MAP (λn. env2❲n❳) vars’, ‘[RefPtr F ptr; Number idx]’]
  >> gvs []
  >> irule wf_vars_list_rel
  >> rpt $ first_assum $ irule_at Any
QED

Theorem state_ref_rel_sub:
  ∀ptr f s_refs t_refs.
    ptr ∉ FRANGE f ∧
    state_ref_rel f s_refs t_refs ⇒
    state_ref_rel f s_refs (t_refs \\ ptr)
Proof
  rw []
  >> gvs [state_ref_rel_def]
  >> rw []
  >> first_x_assum drule
  >> strip_tac
  >> gvs []
  >> first_assum $ irule_at Any
  >> gvs [DOMSUB_FLOOKUP_THM]
  >> spose_not_then assume_tac
  >> gvs []
  >> ‘j ∈ FRANGE f’ by gvs [FRANGE_FLOOKUP]
QED

Theorem holes_unchanged_except_finalised:
  ∀f p ptr r1 r2 tag fin1 left child right fin2.
    holes_unchanged_except f (r1 \\ ptr) r2 EMPTY ∧
    FLOOKUP r1 ptr = SOME (MutBlock tag fin1 left child right) ∧
    ptr ∉ FRANGE f ⇒
    holes_unchanged_except f r1 r2⟨ptr ↦ MutBlock tag fin2 left child right⟩ EMPTY
Proof
  rw []
  >> gvs [holes_unchanged_except_def]
  >> rw []
  >> Cases_on ‘ptr = ptr'’
  >- gvs [DOMSUB_FLOOKUP, FLOOKUP_SIMP]
  >> gvs [FLOOKUP_SIMP]
  >> first_x_assum irule
  >> gvs [DOMSUB_FLOOKUP_NEQ]
QED

Theorem holes_still_not_finalised_sub:
  ptr ∉ FDOM refs ∧
  holes_still_not_finalised f refs refs' ⇒
  holes_still_not_finalised f refs (refs' \\ ptr)
Proof
  rw [holes_still_not_finalised_def]
  >> first_x_assum drule_all
  >> strip_tac
  >> gvs [hole_not_finalised_def]
  >> Cases_on ‘ptr = ptr'’
  >- gvs [DOMSUB_FLOOKUP, FDOM_DEF, FLOOKUP_DEF]
  >> gvs [DOMSUB_FLOOKUP_NEQ]
QED

Theorem holes_still_not_finalised_non_dom:
  ∀f refs refs' ptr tag l c r.
    holes_still_not_finalised f refs refs' ∧
    ptr ∉ FDOM refs ⇒
    holes_still_not_finalised f refs refs'⟨ptr ↦ MutBlock tag T l c r⟩
Proof
  rw [holes_still_not_finalised_def]
  >> first_x_assum drule_all
  >> strip_tac
  >> gvs [hole_not_finalised_def, FLOOKUP_SIMP]
  >> IF_CASES_TAC
  >- gvs [FLOOKUP_DEF]
  >> gvs []
QED

Theorem evaluate_finalise_cons:
  ∀v2 t_refs (f :num |-> num) f' u_refs v1 (s_refs : num |-> v ref).
    state_ref_rel f' u_refs t_refs ∧
    mb_rel f' s_refs t_refs v1 v2 ∧
    holes_still_not_finalised f s_refs t_refs ⇒
    ∃v3 t_refs'.
      finalise_cons v2 t_refs = SOME (v3,t_refs') ∧
      v_rel f' v1 v3 ∧
      state_ref_rel f' u_refs t_refs' ∧
      holes_unchanged_except f' t_refs t_refs' EMPTY ∧
      holes_still_not_finalised f s_refs t_refs'
Proof
  recInduct finalise_cons_ind
  >> rw []
  >~ [‘RefPtr _ _’] >-
   (reverse $ Cases_on ‘v1’ >> gvs [mb_rel_def, v_rel_cases, finalise_cons_def]
    >-
     (CASE_TAC
      >-
       (gvs [state_ref_rel_def]
        >> ‘n ∈ FDOM u_refs’ by gvs [FLOOKUP_DEF]
        >> Cases_on ‘FLOOKUP u_refs n’
        >- gvs [FLOOKUP_DEF]
        >> first_x_assum drule
        >> strip_tac
        >> gvs [])
      >> CASE_TAC >> gvs []
      >> gvs [state_ref_rel_def, holes_unchanged_except_refl]
      >> Cases_on ‘FLOOKUP u_refs n’
      >- gvs [FLOOKUP_DEF]
      >> last_x_assum drule
      >> strip_tac
      >> gvs [ref_rel_cases, v_rel_cases])
    >> Cases_on ‘FLOOKUP refs ptr’ >> gvs []
    >> Cases_on ‘x’ >> gvs []
    >> imp_res_tac state_ref_rel_sub
    >> imp_res_tac holes_still_not_finalised_sub
    >> first_x_assum drule_all
    >> strip_tac >> gvs [] >> irule_at Any LIST_REL_APPEND_suff >> gvs [v_rel_cases]
    >> irule_at Any state_ref_rel_filled >> gvs []
    >> irule_at Any holes_unchanged_except_finalised >> gvs []
    >> irule holes_still_not_finalised_non_dom
    >> gvs [])
  >~ [‘Number i’] >-
   (Cases_on ‘v1’ >> gvs [mb_rel_def, v_rel_cases, finalise_cons_def, holes_unchanged_except_def])
  >~ [‘Word64 w’] >-
   (Cases_on ‘v1’ >> gvs [mb_rel_def, v_rel_cases, finalise_cons_def, holes_unchanged_except_def])
  >~ [‘Block xs ys’] >-
   (Cases_on ‘v1’ >> gvs [mb_rel_def, v_rel_cases, finalise_cons_def, holes_unchanged_except_def])
  >~ [‘CodePtr p’] >-
   (Cases_on ‘v1’ >> gvs [mb_rel_def, v_rel_cases, finalise_cons_def, holes_unchanged_except_def])
QED

Theorem code_rel_cases:
  ∀loc arity body1 md c1 c2.
    lookup loc c1 = SOME (arity,body1,md) ∧
    code_rel c1 c2 ⇒
    no_mutcons body1 ∧
    ∃loc_opt body2.
      lookup loc c2 = SOME (arity,body2,md) ∧
      (body1 ≠ body2 ⇒
       optimised_code loc loc_opt c1 c2 ∧
       rewrite_wrapper loc loc_opt arity body1 = SOME body2)
Proof
  rw []
  >> gvs [code_rel_def]
  >> first_x_assum drule
  >> strip_tac
  >> Cases_on ‘compile_exp loc n arity body1’
  >- gvs []
  >> gvs []
  >> Cases_on ‘x’
  >> gvs []
  >> qexists ‘n’
  >> strip_tac
  >> gvs [optimised_code_def, compile_exp_def, CaseEq "option"]
QED

Theorem cons_append:
  ∀v l.
    v::l = [v] ++ l
Proof
  rw []
QED

Theorem rw_block_args:
  ∀left child right f.
    REVERSE (MAP f left ++ [child] ++ MAP f right) = MAP f (REVERSE right) ++ [child] ++ MAP f (REVERSE left)
Proof
  rw []
  >> gvs [GSYM MAP_REVERSE, REVERSE_APPEND]
QED

Theorem shift_cb_suc:
  ∀n cb.
    shift_cb (SUC (SUC n)) cb = shift_cb (n + 2) cb
Proof
  rw []
  >> ‘SUC (SUC n) = n + 2’ by gvs []
  >> simp []
QED

Theorem mb_rel_refs_old_subset:
  ∀f r2 r3 v1 v2 r1.
    mb_rel f r2 r3 v1 v2 ∧
    (FDOM r1) SUBSET (FDOM r2) ⇒
    mb_rel f r1 r3 v1 v2
Proof
  recInduct mb_rel_ind
  >> rw [mb_rel_def]
  >-
   (spose_not_then assume_tac
    >> gvs [SUBSET_DEF])
  >> CASE_TAC >- gvs []
  >> CASE_TAC >> gvs []
  >> rpt $ first_assum $ irule_at Any
  >> gvs []
QED

Theorem evaluate_cb:
  ∀cb loc f opt env env2 ^s s' t r clock.
    evaluate ([cb_to_bvi loc cb],env,s) = (r,t) ∧
    wf_cb (LENGTH env) cb ∧
    env_rel opt f env env2 ∧
    state_rel f s s' ∧
    s.clock ≤ clock ∧
    r ≠ Rerr (Rabort Rtype_error) ∧
    (∀xs' (s'' :(num # γ, 'ffi) state).
       hypothesis xs' s'' clock) ⇒
    (∃r' t' f'.
       evaluate ([cb_to_bvi loc cb],env2,s') = (r',t') ∧
       result_rel (LIST_REL (v_rel f')) (eor_rel f') r r' ∧
       state_rel f' t t' ∧
       f ⊑ f' ∧
       only_fresh f f' s'.refs ∧
       holes_unchanged_except f s'.refs t'.refs ∅ ∧
       holes_still_not_finalised f s'.refs t'.refs) ∧
    ∀loc_opt.
      optimised_code loc loc_opt s.code s'.code ⇒
      (∀tag left child right.
         cb = CallBlock tag left child right ⇒
         ∃t_wrap f_wrap r_wrap.
           evaluate ([cb_to_bvi_wrapper tag left child right loc_opt], env2, s') = (r_wrap,t_wrap) ∧
           result_rel (LIST_REL (v_rel f_wrap)) (eor_rel f_wrap) r r_wrap ∧
           state_rel f_wrap t t_wrap ∧
           f SUBMAP f_wrap ∧
           only_fresh f f_wrap s'.refs ∧
           holes_unchanged_except f s'.refs t_wrap.refs ∅ ∧
           holes_still_not_finalised f s'.refs t_wrap.refs) ∧
      (∀refs extras ptr idx hole_ptr.
         state_ref_rel f s.refs refs ∧
         (∃c. alloc_hole_has_val f refs extras ptr idx c) ∧
         (FDOM s'.refs) SUBSET (FDOM refs) ∧
         EL ptr extras = RefPtr F hole_ptr ⇒
         ∃r_aux t_aux f_aux.
           evaluate ([cb_to_bvi_worker_aux (shift_cb (LENGTH extras) cb) loc_opt ptr idx],extras ++ env2,s' with refs := refs) = (r_aux,t_aux) ∧
           opt_res_rel f_aux r r_aux ∧
           state_rel f_aux t t_aux ∧
           f ⊑ f_aux ∧
           only_fresh f f_aux refs ∧
           holes_unchanged_except f refs t_aux.refs {hole_ptr} ∧
           holes_still_not_finalised f refs t_aux.refs ∧
           ∀res_v.
             r = Rval [res_v] ⇒
             ∃res_v'.
               mb_rel f_aux s'.refs (t_aux.refs \\ hole_ptr) res_v res_v' ∧
               alloc_hole_has_val f t_aux.refs extras ptr idx res_v') ∧
      (opt ⇒
       (∀ptr idx work hole_ptr.
          ptr = LENGTH env ∧
          idx = LENGTH env + 1 ∧
          (∃c. hole_has_val f env env2 s'.refs c) ∧
          hole_not_finalised s'.refs hole_ptr ∧
          EL ptr env2 = RefPtr F hole_ptr ⇒
          ∃r_work f_work t_work.
            evaluate ([cb_to_bvi_worker cb loc_opt ptr idx], env2, s') = (r_work,t_work) ∧
            opt_res_rel f_work r r_work ∧
            state_rel f_work t t_work ∧
            f SUBMAP f_work ∧
            only_fresh f f_work s'.refs ∧
            holes_unchanged_except f s'.refs t_work.refs {hole_ptr} ∧
            holes_still_not_finalised f s'.refs t_work.refs ∧
            ∀res_v.
              r = Rval [res_v] ⇒
              ∃res_v'.
                mb_rel f_work s'.refs (t_work.refs \\ hole_ptr) res_v res_v' ∧
                hole_has_val f env env2 t_work.refs res_v'))
Proof
  reverse $ Induct
  >- (rpt gen_tac
      >> strip_tac
      >> rename [‘RCall ts args’]
      >> gvs [wf_cb_def, cb_to_bvi_def, evaluate_def, CaseEq "prod"]
      >> imp_res_tac evaluate_vars_source
      >> gvs []
      >> imp_res_tac env_rel_length
      >> imp_res_tac evaluate_vars_target
      >> gvs [bvlSemTheory.find_code_def, CaseEq "prod", CaseEq "option"]
      >> drule code_rel_cases
      >> ‘code_rel s.code s'.code’ by gvs [state_rel_def]
      >> disch_then drule
      >> strip_tac
      >> ‘s.clock = s'.clock’ by gvs [state_rel_def]
      >> gvs []
      >> Cases_on ‘s'.clock < ts + 1’
      >- (gvs [optimised_code_def]
          >> conj_tac
          >-
           (qexists ‘f’
            >> gvs [state_rel_def, only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl])
          >> rw []
          >-
           (gvs [cb_to_bvi_worker_aux_def, shift_cb_def, optimise_call_def, evaluate_def, evaluate_APPEND, evaluate_shift_vars]
            >> gvs [alloc_hole_has_val_def, do_app_def, do_app_aux_def]
            >> gvs [bvlSemTheory.find_code_def, EL_APPEND_EQN]
            >> qexists ‘f’
            >> gvs [state_rel_def, only_fresh_refl, holes_unchanged_except_refl, opt_res_rel_def, holes_still_not_finalised_def])
          >> gvs [cb_to_bvi_worker_def, optimise_call_def, evaluate_def, evaluate_APPEND]
          >> imp_res_tac env_rel_length_opt
          >> gvs [bvlSemTheory.find_code_def, EL_APPEND_EQN]
          >> qexists ‘f’
          >> gvs [state_rel_def, only_fresh_refl, holes_unchanged_except_refl, opt_res_rel_def, holes_still_not_finalised_refl])
      >- (gvs [CaseEq "prod"]
          >> qmatch_asmsub_rename_tac ‘evaluate ([exp],_,_) = (res,res_s)’
          >> ‘(res,res_s) = (r,t)’ by gvs [CaseEq "result", CaseEq "error_result", CaseEq "exn_or_ret"]
          >> rw []
          (* Untransformed *)
          >- (gvs [hypothesis_def]
              >> first_x_assum $ qspecl_then [‘[exp]’, ‘dec_clock (ts + 1) s’] mp_tac
              >> impl_tac >- gvs [dec_clock_def]
              >> imp_res_tac wf_vars_env_rel
              >> simp []
              >> rpt $ disch_then drule
              >> ‘state_rel f (dec_clock (ts + 1) s) (dec_clock (ts + 1) s')’ by
                (irule state_rel_dec
                 >> Cases_on ‘s'.clock’
                 >- gvs []
                 >> gvs [])
              >> disch_then drule
              >> gvs [GSYM PULL_FORALL]
              >> disch_then $ qspec_then ‘loc’ mp_tac
              >> strip_tac
              >> rename [‘state_rel _ t _’]
              >> Cases_on ‘exp = body2’
              >- (gvs []
                  >> rename [‘state_rel f' _ t'’]
                  >> rename [‘result_rel _ _ _ r'’]
                  >> qexistsl [‘r'’, ‘t'’, ‘f'’]
                  >> conj_tac
                  >-
                   (gvs []
                    >> Cases_on ‘r’ >> gvs []
                    >> every_case_tac >> gvs [])
                  >> rpt $ first_assum $ irule_at Any)
              >- (gvs []
                  >> first_x_assum drule
                  >> disch_then drule
                  >> strip_tac
                  >> gvs []
                  >> qexistsl [‘r_wrap’, ‘t_wrap’, ‘f_wrap’]
                  >> conj_tac
                  >-
                   (gvs []
                    >> Cases_on ‘r’ >> gvs []
                    >> every_case_tac >> gvs [])
                  >> rpt $ first_assum $ irule_at Any))
          (* Aux *)
          >- (qpat_x_assum ‘_ ≠ _ ⇒ _’ kall_tac
              >> rename [‘optimised_code _ loc_opt _ _’]
              >> gvs [shift_cb_def, cb_to_bvi_worker_def, cb_to_bvi_worker_aux_def, optimise_call_def, evaluate_def, evaluate_APPEND, evaluate_shift_vars]
              >> gvs [alloc_hole_has_val_def, do_app_def, do_app_aux_def]
              >> gvs [bvlSemTheory.find_code_def, EL_APPEND_EQN]
              >> gvs [hypothesis_def]
              >> first_x_assum $ qspecl_then [‘[exp]’, ‘dec_clock (ts + 1) s’] mp_tac
              >> impl_tac >- gvs [dec_clock_def]
              >> disch_then drule
              >> drule_then drule wf_vars_env_rel_opt
              >> disch_then $ qspecl_then [‘hole_ptr’, ‘&LENGTH left’] mp_tac
              >> impl_tac >- gvs []
              >> strip_tac
              >> disch_then drule
              >> disch_then $ qspecl_then [‘dec_clock (ts + 1) (s' with refs := refs)’, ‘loc’] mp_tac
              >> impl_tac
              >- gvs [state_rel_def, dec_clock_def]
              >> gvs [GSYM PULL_FORALL]
              >> strip_tac
              >> rename [‘state_rel f' t t'’, ‘result_rel _ _ _ r'’]
              >> CASE_TAC
              >- gvs [optimised_code_def]
              >> gvs []
              >> first_x_assum drule
              >> strip_tac
              >> gvs [optimised_code_def]
              >> pop_assum $ qspec_then ‘hole_ptr’ mp_tac
              >> impl_tac
              >-
               (gvs [hole_has_val_def, EL_APPEND_EQN, LENGTH_MAP]
                >> imp_res_tac holes_still_not_finalised_def
                >> gvs [hole_not_finalised_def])
              >> strip_tac
              >> gvs []
              >> qexistsl [‘r_work’, ‘t_work’, ‘f_work’]
              >> conj_tac
              >- (Cases_on ‘r’ >> gvs []
                  >> every_case_tac >> gvs [opt_res_rel_def])
              >> conj_tac
              >- (gvs [opt_res_rel_def])
              >- (gvs []
                  >> rw []
                  >> irule_at Any mb_rel_refs_old_subset
                  >> first_assum $ irule_at $ Pos hd
                  >> gvs [hole_has_val_def, EL_APPEND_EQN, LENGTH_MAP, holes_still_not_finalised_def]
                  >> first_x_assum drule
                  >> impl_tac
                  >- gvs [hole_not_finalised_def]
                  >> strip_tac
                  >> gvs [hole_not_finalised_def]))
          (* Work *)
          >- (qpat_x_assum ‘_ ≠ _ ⇒ _’ kall_tac
              >> rename [‘optimised_code _ loc_opt _ _’]
              >> gvs [cb_to_bvi_worker_def, evaluate_def]
              >> gvs [optimise_call_def, evaluate_def, evaluate_APPEND]
              >> imp_res_tac env_rel_length_opt
              >> gvs [bvlSemTheory.find_code_def, EL_APPEND_EQN]
              >> gvs [hypothesis_def]
              >> first_x_assum $ qspecl_then [‘[exp]’, ‘dec_clock (ts + 1) s’] mp_tac
              >> impl_tac >- gvs [dec_clock_def]
              >> disch_then drule
              >> drule_then drule wf_vars_env_rel_opt
              >> imp_res_tac env_rel_strip_extras
              >> imp_res_tac env_rel_length_opt
              >> ‘hole_ptr = hole_ptr'’ by gvs [EL_APPEND_EQN]
              >> disch_then $ qspecl_then [‘hole_ptr’, ‘hole_idx’] mp_tac
              >> impl_tac >- gvs []
              >> strip_tac
              >> disch_then drule
              >> disch_then $ qspecl_then [‘dec_clock (ts + 1) s'’, ‘loc’] mp_tac
              >> impl_tac
              >-
               (gvs []
                >> gvs [state_rel_def, dec_clock_def])
              >> gvs [GSYM PULL_FORALL]
              >> strip_tac
              >> rename [‘state_rel f' t t'’, ‘result_rel _ _ _ r'’]
              >> first_x_assum drule
              >> gvs []
              >> strip_tac
              >> pop_assum $ qspec_then ‘hole_ptr’ mp_tac
              >> impl_tac
              >-
               (gvs [hole_has_val_def, EL_APPEND_EQN, LENGTH_MAP]
                >> imp_res_tac holes_still_not_finalised_def
                >> gvs [hole_not_finalised_def])
              >> strip_tac
              >> gvs []
              >> qexistsl [‘r_work’, ‘f_work’, ‘t_work’]
              >> ‘(env2' ++ [RefPtr F hole_ptr; Number hole_idx])❲LENGTH env❳ = RefPtr F hole_ptr’ by gvs [EL_APPEND_EQN]
              >> ‘(env2' ++ [RefPtr F hole_ptr; Number hole_idx])❲LENGTH env + 1❳ = Number hole_idx’ by gvs [EL_APPEND_EQN]
              >> gvs [optimised_code_def]
              >> conj_tac
              >-
               (Cases_on ‘r’ >> gvs []
                >> every_case_tac >> gvs [opt_res_rel_def])
              >> rw []
              >> gvs []
              >> first_assum $ irule_at Any
              >> gvs [hole_has_val_def, EL_APPEND_EQN, LENGTH_MAP])))
  >- (rpt gen_tac
      >> strip_tac
      >> rename [‘CallBlock tag left child right’]
      >> gvs [wf_cb_def, cb_to_bvi_def, evaluate_def, evaluate_APPEND, CaseEq "prod"]
      >> imp_res_tac evaluate_vars_source
      >> imp_res_tac env_rel_length
      >> imp_res_tac evaluate_vars_target
      >> gvs [CaseEq "prod"]
      >> last_x_assum drule
      >> rpt $ disch_then drule
      >> impl_tac >- gvs [CaseEq "prod", CaseEq "result"]
      >> strip_tac >> gvs []
      >> rename [‘state_rel f' u u'’, ‘result_rel _ _ r r'’]
      >> conj_tac
      >-
       (reverse $ Cases_on ‘r’
        >-
         (gvs [CaseEq "prod"]
          >> rename [‘state_rel f' u u'’]
          >> qexists ‘f'’
          >> gvs [only_fresh_refl])
        >> gvs [CaseEq "prod"]
        >> rename [‘state_rel f' u u'’]
        >> gvs [do_app_def, do_app_aux_def, bvl_to_bvi_id]
        >> first_assum $ irule_at Any
        >> imp_res_tac evaluate_SING_IMP
        >> gvs [REVERSE_APPEND]
        >> simp [Once v_rel_cases]
        >> irule LIST_REL_APPEND_suff
        >> irule_at Any LIST_REL_APPEND_suff
        >> simp [LIST_REL_REVERSE]
        >> imp_res_tac env_rel_submap
        >> imp_res_tac wf_vars_list_rel
        >> gvs [])
      >> rw []
      (* Wrap *)
      >-
       (first_x_assum drule
        >> strip_tac
        >> gvs [cb_to_bvi_wrapper_def, evaluate_def, mut_cons_def, evaluate_APPEND]
        >> gvs [do_app_def, do_app_aux_def, backend_commonTheory.small_enough_int_def]
        >> imp_res_tac env_rel_length
        >> drule_all evaluate_vars_source
        >> disch_then $ qspec_then ‘s2’ assume_tac
        >> drule_all evaluate_vars_target
        >> disch_then $ qspec_then ‘s'’ assume_tac
        >> gvs [LENGTH_MAP, REVERSE_APPEND, TAKE_APPEND, DROP_APPEND, GSYM MAP_REVERSE, GSYM MAP_TAKE, GSYM MAP_DROP, DROP_LENGTH_TOO_LONG]
        >> ‘TAKE (LENGTH right) (REVERSE right) = REVERSE right’ by gvs [LENGTH_REVERSE, TAKE_LENGTH_ID]
        >> simp []
        >> gvs [EL_APPEND_EQN, LENGTH_MAP, LENGTH_REVERSE]
        >> first_x_assum $ qspecl_then [‘s'.refs⟨
                                         (LEAST ptr. ptr ∉ FDOM s'.refs) ↦
                                         MutBlock tag F (MAP (λn. env2❲n❳) (REVERSE right)) (Number 0) (MAP (λn. env2❲n❳) (REVERSE left))⟩’,
                                        ‘[RefPtr F (LEAST ptr. ptr ∉ FDOM s'.refs)]’, ‘0’, ‘LENGTH right’] mp_tac
        >> disch_then $ qspec_then ‘LEAST ptr. ptr ∉ FDOM s'.refs’ mp_tac
        >> impl_tac
        >-
         (conj_tac
          >-
           (irule state_ref_rel_filled
            >> gvs [state_rel_def]
            >> imp_res_tac fresh_not_in_range_f)
          >> conj_tac
          >-
           (gvs [alloc_hole_has_val_def, FLOOKUP_SIMP, backend_commonTheory.small_enough_int_def, state_rel_def]
            >> imp_res_tac fresh_not_in_range_f)
          >> gvs [SUBSET_INSERT_RIGHT])
        >> strip_tac
        >> gvs []
        >> imp_res_tac evaluate_SING_IMP
        >> gvs []
        >> reverse $ Cases_on ‘r’
        >-
         (CASE_TAC >- gvs [opt_res_rel_def]
          >> gvs []
          >> rpt $ first_assum $ irule_at Any
          >> conj_tac
          >- gvs [opt_res_rel_def]
          >> conj_tac
          >-
           (irule only_fresh_del
            >> first_assum $ irule_at $ Pos $ el 2
            >> irule fresh_not_in_range_f
            >> gvs [state_rel_def]
            >> first_assum $ irule_at Any)
          >> conj_tac
          >-
           (irule holes_unchanged_except_del_SING
            >> first_assum $ irule_at $ Pos $ el 2
            >> irule_at Any fresh_ptr_fresh)
          >> imp_res_tac holes_still_not_finalised_del)
        >> reverse CASE_TAC >- gvs [opt_res_rel_def]
        >> gvs []
        >> imp_res_tac evaluate_SING_IMP
        >> gvs []
        >> rename [‘opt_res_rel _ (Rval [v]) (Rval [v'])’]
        >> gvs [bvi_tmcTheory.finalise_cons_def, evaluate_def]
        >> gvs [do_app_def, do_app_aux_def]
        >> gvs [alloc_hole_has_val_def]
        >> drule mb_rel_cons
        >> rpt $ disch_then $ drule_at Any
        >> disch_then $ qspecl_then [‘MAP (λn. env❲n❳) (REVERSE right)’, ‘MAP (λn. env❲n❳) (REVERSE left)’] mp_tac
        >> qpat_x_assum ‘LENGTH _ = LENGTH _’ kall_tac
        >> impl_tac
        >-
         (gvs [holes_unchanged_except_def, FLOOKUP_SIMP]
          >> first_x_assum drule
          >> gvs []
          >> strip_tac
          >> gvs []
          >> drule_all env_rel_submap
          >> strip_tac
          >> imp_res_tac wf_vars_list_rel
          >> gvs [MAP_REVERSE]
          >> irule_at Any non_fresh_not_in_frange
          >> rpt $ first_assum $ irule_at Any
          >> gvs [FDOM_DEF]
          >> qspec_then ‘s'.refs’ assume_tac fresh_ptr_fresh
          >> gvs [])
        >> strip_tac
        >> rename [‘state_rel _ u t_aux’]
        >> ‘state_ref_rel f_aux u.refs t_aux.refs’ by gvs [state_rel_def]
        >> drule evaluate_finalise_cons
        >> disch_then drule
        >> drule_then assume_tac holes_still_not_finalised_del
        >> disch_then drule
        >> strip_tac
        >> gvs []
        >> qexists ‘f_aux’
        >> gvs [bvl_to_bvi_id]
        >> conj_tac
        >-
         (gvs [holes_unchanged_except_def, FLOOKUP_SIMP, REVERSE_APPEND, GSYM MAP_REVERSE, rw_block_args]
          >> first_x_assum drule
          >> gvs []
          >> strip_tac
          >> gvs [])
        >> conj_tac
        >- gvs [state_rel_def]
        >> conj_asm1_tac
        >-
         (irule only_fresh_del
          >> first_assum $ irule_at $ Pos $ el 2
          >> irule fresh_not_in_range_f
          >> gvs [state_rel_def]
          >> first_assum $ irule_at Any)
        >> irule holes_unchanged_except_trans
        >> first_x_assum $ irule_at $ Pos last
        >> gvs []
        >> irule holes_unchanged_except_del_SING
        >> first_assum $ irule_at $ Pos $ el 2
        >> irule_at Any fresh_ptr_fresh)
      (* Aux *)
      >-
       (first_x_assum drule
        >> strip_tac
        >> gvs [cb_to_bvi_worker_aux_def, evaluate_def, shift_cb_def]
        >> gvs [mut_cons_def, evaluate_def, evaluate_APPEND]
        >> gvs [evaluate_shift_vars]
        >> gvs [do_app_def, do_app_aux_def, backend_commonTheory.small_enough_int_def]
        >> imp_res_tac env_rel_length
        >> drule_all evaluate_vars_source
        >> disch_then $ qspec_then ‘s2’ assume_tac
        >> drule_all evaluate_vars_target
        >> disch_then $ qspec_then ‘s' with refs := refs’ assume_tac
        >> gvs [length_shift_vars]
        >> gvs [LENGTH_MAP, REVERSE_APPEND, TAKE_APPEND, DROP_APPEND, GSYM MAP_REVERSE, GSYM MAP_TAKE, GSYM MAP_DROP, DROP_LENGTH_TOO_LONG]
        >> gvs [update_cons_def, evaluate_def]
        >> gvs [do_app_def, do_app_aux_def]
        >> gvs [alloc_hole_has_val_def]
        >> Cases_on ‘ptr + 1’
        >- gvs []
        >> ‘n = ptr’ by gvs []
        >> gvs [FLOOKUP_SIMP, EL_APPEND_EQN]
        >> IF_CASES_TAC
        >-
         (qspec_then ‘refs’ mp_tac fresh_ptr_fresh
          >> strip_tac
          >> gvs [FDOM_DEF, FLOOKUP_DEF])
        >> gvs []
        >> first_x_assum $ qspecl_then [‘refs⟨
                                         hole_ptr ↦ MutBlock tag' F left' (RefPtr F (LEAST ptr. ptr ∉ FDOM refs)) right';
                                         (LEAST ptr. ptr ∉ FDOM refs) ↦ MutBlock tag F
                                                                      (MAP (λn. env2❲n❳) (TAKE (LENGTH right) (REVERSE right)))
                                                                      (Number 0)
                                                                      (MAP (λn. env2❲n❳) (REVERSE left))⟩’,
                                        ‘Unit::RefPtr F (LEAST ptr. ptr ∉ FDOM refs)::extras’, ‘1’, ‘LENGTH right’] mp_tac
        >> disch_then $ qspec_then ‘LEAST ptr. ptr ∉ FDOM refs’ mp_tac
        >> impl_tac
        >-
         (gvs []
          >> conj_tac
          >-
           (gvs [state_ref_rel_def]
            >> rw []
            >> first_x_assum drule
            >> strip_tac
            >> gvs []
            >> first_assum $ irule_at Any
            >> gvs [FLOOKUP_SIMP]
            >> IF_CASES_TAC
            >- gvs [IN_FRANGE_FLOOKUP]
            >> IF_CASES_TAC
            >-
             (gvs [IN_FRANGE_FLOOKUP]
              >> qspec_then ‘refs’ assume_tac fresh_ptr_fresh
              >> gvs [FLOOKUP_DEF])
            >> gvs [])
          >> conj_tac
          >-
           (qexistsl [‘Number 0’, ‘tag’, ‘(MAP (λn. env2❲n❳) (TAKE (LENGTH right) (REVERSE right)))’, ‘(MAP (λn. env2❲n❳) (REVERSE left))’]
            >> gvs [LENGTH_MAP, backend_commonTheory.small_enough_int_def]
            >> conj_tac
            >- imp_res_tac fresh_not_in_range_f
            >> gvs [FLOOKUP_SIMP])
          >> gvs [SUBSET_INSERT_RIGHT])
        >> strip_tac
        >> reverse $ Cases_on ‘r’
        >-
         (gvs [shift_cb_dist, shift_cb_suc]
          >> rpt $ first_assum $ irule_at Any
          >> conj_tac
          >-
           (irule only_fresh_del
            >> irule_at Any only_fresh_del
            >> first_assum $ irule_at $ Pos hd
            >> imp_res_tac fresh_not_in_range_f
            >> gvs [])
          >> conj_tac
          >-
           (irule holes_unchanged_except_changed
            >> first_assum $ irule_at Any
            >> irule_at Any holes_unchanged_except_del_SING
            >> gvs [flookup_com_neq]
            >> first_assum $ irule_at Any
            >> qspec_then ‘refs’ assume_tac fresh_ptr_fresh
            >> gvs [])
          >> rpt $ imp_res_tac holes_still_not_finalised_del)
        >> gvs []
        >> qexistsl [‘r_aux’, ‘t_aux’, ‘f_aux’]
        >> conj_tac
        >-
         (gvs [shift_cb_dist]
          >> ‘SUC (SUC (LENGTH extras)) = LENGTH extras + 2’ by gvs []
          >> gvs [])
        >> conj_tac
        >- gvs [opt_res_rel_def]
        >> conj_tac
        >- gvs [bvl_to_bvi_id]
        >> gvs []
        >> conj_tac
        >-
         (irule only_fresh_del
          >> irule_at Any only_fresh_del
          >> first_assum $ irule_at $ Pos hd
          >> imp_res_tac fresh_not_in_range_f
          >> gvs [])
        >> conj_tac
        >-
         (irule holes_unchanged_except_changed
          >> first_assum $ irule_at Any
          >> irule_at Any holes_unchanged_except_del_SING
          >> gvs [flookup_com_neq]
          >> first_assum $ irule_at Any
          >> qspec_then ‘refs’ assume_tac fresh_ptr_fresh
          >> gvs [])
        >> conj_tac
        >- rpt $ imp_res_tac holes_still_not_finalised_del
        >> imp_res_tac evaluate_SING_IMP
        >> gvs [rw_block_args]
        >> irule_at Any mb_rel_cons
        >> drule mb_rel_del
        >> disch_then $ qspecl_then [‘hole_ptr’, ‘tag'’, ‘left'’, ‘LEAST ptr. ptr ∉ FDOM refs’, ‘right'’] mp_tac
        >> impl_tac
        >-
         (conj_tac
          >-
           (gvs [DOMSUB_FLOOKUP_THM]
            >> gvs [holes_unchanged_except_def]
            >> first_x_assum rev_drule
            >> gvs [FLOOKUP_SIMP]
            >> strip_tac
            >> gvs [FLOOKUP_SIMP]
            >> gvs [holes_still_not_finalised_def, hole_not_finalised_def]
            >> first_x_assum rev_drule
            >> gvs [FLOOKUP_SIMP])
          >> gvs []
          >> conj_tac
          >-
           (spose_not_then assume_tac
            >> imp_res_tac SUBSET_DEF
            >> qspec_then ‘refs’ assume_tac fresh_ptr_fresh
            >> gvs [])
          >> irule non_fresh_not_in_frange
          >> rpt $ first_assum $ irule_at Any
          >> gvs [FLOOKUP_SIMP])
        >> strip_tac
        >> gvs [DOMSUB_COMMUTES]
        >> pop_assum $ irule_at Any
        >> gvs [DOMSUB_FLOOKUP_THM, holes_unchanged_except_def, FLOOKUP_SIMP]
        >> first_assum drule
        >> first_x_assum rev_drule
        >> gvs []
        >> rpt strip_tac
        >> gvs []
        >> drule_all env_rel_submap
        >> strip_tac
        >> gvs []
        >> imp_res_tac wf_vars_list_rel
        >> ‘TAKE (LENGTH left'') (REVERSE right) = REVERSE right’ by gvs [LENGTH_REVERSE, TAKE_LENGTH_ID]
        >> qpat_x_assum ‘LENGTH _ = LENGTH _’ kall_tac
        >> gvs [MAP_REVERSE]
        >> irule_at Any non_fresh_not_in_frange
        >> rpt $ first_assum $ irule_at Any
        >> gvs [holes_still_not_finalised_def, hole_not_finalised_def]
        >> first_x_assum rev_drule
        >> gvs [FLOOKUP_SIMP]
        >> strip_tac
        >> spose_not_then assume_tac
        >> imp_res_tac SUBSET_DEF
        >> qspec_then ‘refs’ assume_tac fresh_ptr_fresh
        >> gvs [])
      (* Work *)
      >> first_x_assum drule
      >> strip_tac
      >> gvs [evaluate_def, cb_to_bvi_worker_def, mut_cons_def, evaluate_APPEND]
      >> gvs [do_app_def, do_app_aux_def, backend_commonTheory.small_enough_int_def]
      >> imp_res_tac env_rel_length
      >> drule_all evaluate_vars_source
      >> disch_then $ qspec_then ‘s2’ assume_tac
      >> drule_all evaluate_vars_target
      >> disch_then $ qspec_then ‘s'’ assume_tac
      >> gvs [LENGTH_MAP, REVERSE_APPEND, TAKE_APPEND, DROP_APPEND, GSYM MAP_REVERSE, GSYM MAP_TAKE, GSYM MAP_DROP, DROP_LENGTH_TOO_LONG]
      >> gvs [evaluate_def, update_cons_def]
      >> imp_res_tac env_rel_length_opt
      >> gvs []
      >> gvs [do_app_def, do_app_aux_def]
      >> imp_res_tac env_rel_strip_extras
      >> ‘LENGTH env + 1 = SUC (LENGTH env)’ by gvs []
      >> simp [EL_def, Once EL_APPEND_EQN]
      >> gvs []
      >> ‘LENGTH env + 2 = SUC (LENGTH env + 1)’ by gvs []
      >> simp [Once EL_def, Once EL_APPEND_EQN]
      >> gvs [FLOOKUP_SIMP]
      >> qspec_then ‘s'.refs’ mp_tac fresh_ptr_fresh
      >> strip_tac
      >> IF_CASES_TAC
      >- gvs [FDOM_DEF, FLOOKUP_DEF, hole_has_val_def, EL_APPEND_EQN]
      >> gvs [hole_has_val_def]
      >> ‘hole_ptr = hole_ptr'’ by gvs [EL_APPEND_EQN]
      >> ‘hole_idx = &LENGTH left'’ by gvs [EL_APPEND_EQN]
      >> ‘TAKE (LENGTH right) (REVERSE right) = REVERSE right’ by gvs [LENGTH_REVERSE, TAKE_LENGTH_ID]
      >> simp []
      >> first_x_assum $ qspecl_then [‘s'.refs⟨
                                       hole_ptr ↦ MutBlock tag' F left' (RefPtr F (LEAST ptr. ptr ∉ FDOM s'.refs)) right';
                                       (LEAST ptr. ptr ∉ FDOM s'.refs) ↦ MutBlock tag F
                                                                       (MAP (λn. (env2' ++ [RefPtr F hole_ptr; Number (&LENGTH left')])❲n❳) (REVERSE right))
                                                                       (MAP (λn. (env2' ++ [RefPtr F hole_ptr; Number (&LENGTH left')])❲n❳) (REVERSE right) ++
                                                                        Number 0::MAP (λn. (env2' ++ [RefPtr F hole_ptr; Number (&LENGTH left')])❲n❳) (REVERSE left))❲LENGTH right❳
                                                                       (MAP (λn. (env2' ++ [RefPtr F hole_ptr; Number (&LENGTH left')])❲n❳) (REVERSE left))⟩’,
                                      ‘[Unit; RefPtr F (LEAST ptr. ptr ∉ FDOM s'.refs)]’, ‘1’, ‘LENGTH right’] mp_tac
      >> disch_then $ qspec_then ‘LEAST ptr. ptr ∉ FDOM s'.refs’ mp_tac
      >> impl_tac
      >-
       (conj_tac
        >-
         (gvs [state_rel_def, state_ref_rel_def]
          >> rw []
          >> first_x_assum drule
          >> strip_tac
          >> gvs []
          >> first_assum $ irule_at Any
          >> gvs [FLOOKUP_SIMP]
          >> IF_CASES_TAC
          >- gvs [IN_FRANGE_FLOOKUP]
          >> IF_CASES_TAC
          >-
           (gvs [IN_FRANGE_FLOOKUP]
            >> qspec_then ‘s'.refs’ assume_tac fresh_ptr_fresh
            >> gvs [FLOOKUP_DEF])
          >> gvs [])
        >> gvs [alloc_hole_has_val_def, backend_commonTheory.small_enough_int_def]
        >> gvs [FLOOKUP_SIMP, LENGTH_MAP]
        >> conj_tac
        >-
         (irule fresh_not_in_range_f
          >> qexists ‘s.refs’
          >> gvs [state_rel_def])
        >> gvs [SUBSET_INSERT_RIGHT])
      >> strip_tac
      >> gvs []
      >> ‘¬finalised’ by gvs [hole_not_finalised_def]
      >> gvs []
      >> reverse $ Cases_on ‘r’
      >-
       (gvs []
        >> rpt $ first_assum $ irule_at Any
        >> conj_tac
        >-
         (irule only_fresh_del
          >> irule_at Any only_fresh_del
          >> first_assum $ irule_at $ Pos hd
          >> gvs [state_rel_def]
          >> imp_res_tac fresh_not_in_range_f)
        >> conj_tac
        >-
         (irule holes_unchanged_except_changed
          >> first_assum $ irule_at Any
          >> irule_at Any holes_unchanged_except_del_SING
          >> gvs [flookup_com_neq]
          >> first_assum $ irule_at Any
          >> qspec_then ‘refs’ assume_tac fresh_ptr_fresh
          >> gvs [])
        >> ntac 2 $ imp_res_tac holes_still_not_finalised_del)
      >> qexists ‘f_aux’
      >> imp_res_tac evaluate_SING_IMP
      >> gvs []
      >> conj_tac
      >- gvs [opt_res_rel_def]
      >> conj_tac
      >- gvs [bvl_to_bvi_id]
      >> conj_tac
      >-
       (irule only_fresh_del
        >> irule_at Any only_fresh_del
        >> first_assum $ irule_at $ Pos hd
        >> gvs [state_rel_def]
        >> imp_res_tac fresh_not_in_range_f)
      >> conj_tac
      >-
       (irule holes_unchanged_except_changed
        >> first_assum $ irule_at Any
        >> irule_at Any holes_unchanged_except_del_SING
        >> gvs [flookup_com_neq]
        >> first_assum $ irule_at Any
        >> qspec_then ‘refs’ assume_tac fresh_ptr_fresh
        >> gvs [])
      >> conj_tac
      >- ntac 2 $ imp_res_tac holes_still_not_finalised_del
      >> imp_res_tac evaluate_SING_IMP
      >> gvs [alloc_hole_has_val_def]
      >> qexists ‘RefPtr F (LEAST ptr. ptr ∉ FDOM s'.refs)’
      >> qpat_x_assum ‘holes_unchanged_except _ _ _ _’ mp_tac
      >> simp [holes_unchanged_except_def]
      >> strip_tac
      >> gvs [FLOOKUP_SIMP, FLOOKUP_DEF]
      >> last_assum drule
      >> last_x_assum rev_drule
      >> gvs [FLOOKUP_SIMP, FLOOKUP_DEF]
      >> strip_tac
      >> strip_tac
      >> qpat_x_assum ‘LENGTH _ = LENGTH _’ kall_tac
      >> gvs []
      >> gvs [rw_block_args]
      >> irule mb_rel_cons
      >> conj_tac
      >-
       (qspec_then ‘s'.refs’ assume_tac fresh_ptr_fresh
        >> gvs [])
      >> conj_tac
      >-
       (irule non_fresh_not_in_frange
        >> first_assum $ irule_at $ Pos last
        >> gvs [FLOOKUP_SIMP, FDOM_DEF])
      >> gvs [FLOOKUP_SIMP, FLOOKUP_DEF, DOMSUB_FLOOKUP_THM]
      >> imp_res_tac env_rel_submap
      >> imp_res_tac wf_vars_list_rel
      >> gvs [MAP_REVERSE]
      >> drule mb_rel_del
      >> disch_then $ qspecl_then [‘hole_ptr’, ‘tag'’, ‘left'’, ‘LEAST ptr. ptr ∉ FDOM s'.refs’, ‘right'’] mp_tac
      >> impl_tac
      >-
       (conj_tac
        >-
         (gvs [DOMSUB_FLOOKUP_THM, FLOOKUP_SIMP, FLOOKUP_DEF]
          >> ntac 2 $ imp_res_tac holes_still_not_finalised_del
          >> gvs [holes_still_not_finalised_def]
          >> pop_assum drule_all
          >> strip_tac
          >> gvs [hole_not_finalised_def, FLOOKUP_DEF])
        >> gvs []
        >> irule non_fresh_not_in_frange
        >> first_assum $ irule_at $ Pos last
        >> gvs [FLOOKUP_SIMP, FLOOKUP_DEF])
      >> strip_tac
      >> gvs [DOMSUB_COMMUTES])
QED

Theorem evaluate_pres_opt_code:
  ∀loc loc_opt s1 s2 xs env1 env2 r1 u1 r2 u2.
    optimised_code loc loc_opt s1.code s2.code ∧
    evaluate(xs,env1,s1) = (r1,u1) ∧
    evaluate(xs,env2,s2) = (r2,u2) ⇒
    optimised_code loc loc_opt u1.code u2.code
Proof
  rw []
  >> imp_res_tac evaluate_code_mono
  >> gvs [optimised_code_def]
  >> gvs [subspt_def]
  >> first_x_assum $ qspec_then ‘loc’ mp_tac
  >> impl_tac
  >- gvs [domain_lookup]
  >> strip_tac
  >> gvs []
  >> first_assum $ qspec_then ‘loc’ mp_tac
  >> impl_tac
  >- gvs [domain_lookup]
  >> strip_tac
  >> gvs []
  >> first_x_assum $ qspec_then ‘loc_opt’ mp_tac
  >> impl_tac
  >- gvs [domain_lookup]
  >> strip_tac
  >> gvs []
QED

Theorem bvi_to_cb_aux_no_mutcons_lemma[local]:
  (∀n loc tag exp cb bs.
     bvi_to_cb_aux_sing n loc tag exp = SOME (bs,cb) ∧
     no_mutcons (Op (BlockOp (Cons tag)) [exp]) ⇒
     EVERY no_mutcons bs) ∧
  (∀n loc tag args cb bs.
     bvi_to_cb_aux n loc tag args = SOME (bs,cb) ∧
     no_mutcons (Op (BlockOp (Cons tag)) args) ⇒
     EVERY no_mutcons bs)
Proof
  ho_match_mp_tac bvi_to_cb_aux_ind
  >> rw []
  (* Call *)
  >- gvs [bvi_to_cb_aux_def, call_to_cb_def, AllCaseEqs ()]
  (* Op *)
  >-
   (Cases_on ‘op’ >> gvs [bvi_to_cb_aux_def, dest_Cons_def, AllCaseEqs ()]
    >> Cases_on ‘b’ >> gvs [bvi_to_cb_aux_def, dest_Cons_def, AllCaseEqs ()])
  (* remaining single expressions, [] and [exp] *)
  >- gvs [bvi_to_cb_aux_def]
  >- gvs [bvi_to_cb_aux_def]
  >- gvs [bvi_to_cb_aux_def]
  >- gvs [bvi_to_cb_aux_def]
  >- gvs [bvi_to_cb_aux_def]
  >- gvs [bvi_to_cb_aux_def]
  >- gvs [bvi_to_cb_aux_def]
  >- gvs [bvi_to_cb_aux_def]
  >- gvs [bvi_to_cb_aux_def]
  >- gvs [bvi_to_cb_aux_def]
  (* cons *)
  >> gvs [bvi_to_cb_aux_def, AllCaseEqs ()]
QED

Theorem bvi_to_cb_aux_no_mutcons = cj 2 bvi_to_cb_aux_no_mutcons_lemma;

Theorem bvi_to_cb_no_mutcons:
  ∀cb bs n loc x.
    bvi_to_cb n loc x = SOME (bs,cb) ∧
    no_mutcons x ⇒
    EVERY no_mutcons bs
Proof
  rw []
  >> reverse $ imp_res_tac bvi_to_cb_cases
  >- gvs [bvi_to_cb_def, call_to_cb_def, CaseEq "prod"]
  >> gvs [bvi_to_cb_def, dest_Cons_def, AllCaseEqs ()]
  >> imp_res_tac bvi_to_cb_aux_no_mutcons
  >> gvs []
QED

Resume evaluate_rewrite_tmc[call_block]:
  (* Phase 1 theorem in s *)
  drule_then drule evaluate_bvi_to_cb
  >> impl_tac >- gvs []
  >> simp [Once evaluate_def]
  >> strip_tac
  >> gvs [CaseEq "prod"]
  >> rename [‘evaluate (bs,env,s) = (as,u)’]
  (* Hypothesis on bs *)
  >> first_assum $ qspecl_then [‘bs’, ‘s’] mp_tac
  >> impl_tac
  >- (imp_res_tac bvi_to_cb_size >> gvs [])
  >> imp_res_tac env_rel_relax_opt
  >> imp_res_tac bvi_to_cb_no_mutcons
  >> rpt $ disch_then drule
  >> impl_tac
  >- (gvs [] >> spose_not_then assume_tac >> gvs [])
  >> gvs [GSYM PULL_FORALL]
  >> disch_then $ qspec_then ‘loc’ mp_tac
  >> strip_tac
  >> pop_assum kall_tac
  >> rename [‘evaluate (bs,env2,s') = (as',u')’]
  >> rename [‘f ⊑ f'’]
  (* Phase 1 theorem in s' *)
  >> Cases_on ‘evaluate ([x],env2,s')’
  >> rename [‘evaluate ([x],env2,s') = (r',t')’]
  >> drule_then drule evaluate_bvi_to_cb
  >> impl_tac >- (imp_res_tac env_rel_length >> gvs [])
  >> simp [Once evaluate_def]
  >> strip_tac
  >> reverse $ gvs [CaseEq "result"]
  >- (* bs fails *)
   (rename [‘exc_rel (eor_rel f') e e'’]
    >> rpt $ first_assum $ irule_at Any
    >> rpt gen_tac
    >> strip_tac
    >> gvs [optimised_code_def]
    >> rw []
    >-
     (reverse $ imp_res_tac bvi_to_cb_cases
      >- gvs [rewrite_wrapper_def, bvi_to_cb_def]
      >> gvs [rewrite_wrapper_def, evaluate_def]
      >> rpt $ first_assum $ irule_at Any)
    >> reverse $ imp_res_tac bvi_to_cb_cases
    >-
     (gvs [rewrite_worker_def, evaluate_def, opt_res_rel_def]
      >> rpt $ first_assum $ irule_at Any
      >> irule holes_unchanged_except_subset
      >> first_assum $ irule_at Any
      >> gvs [])
    >> gvs [rewrite_worker_def, evaluate_def, opt_res_rel_def]
    >> rpt $ first_assum $ irule_at Any
    >> irule holes_unchanged_except_subset
    >> first_assum $ irule_at Any
    >> gvs [])
  (* Phase 2 theorem *)
  >> rename [‘LIST_REL (v_rel f') vs vs'’]
  >> qpat_x_assum ‘env_rel _ _ _ _’ kall_tac
  >> drule evaluate_cb
  >> drule_all env_rel_submap
  >> strip_tac
  >> drule_all env_rel_append
  >> strip_tac
  >> ntac 2 $ disch_then $ drule_at Any
  >> disch_then $ qspec_then ‘s.clock’ mp_tac
  >> impl_tac
  >-
   (irule_at Any wf_cb_expand
    >> imp_res_tac bvi_to_cb_wf
    >> first_assum $ irule_at Any
    >> imp_res_tac evaluate_IMP_LENGTH
    >> imp_res_tac evaluate_clock
    >> gvs [LENGTH_APPEND]
    >> gvs [hypothesis_def, LENGTH_APPEND])
  >> strip_tac
  >> gvs []
  >> rpt $ first_assum $ irule_at Any
  >> conj_tac
  >- imp_res_tac SUBMAP_TRANS
  >> conj_tac
  >-
   (irule only_fresh_trans
    >> rpt $ first_assum $ irule_at Any
    >> imp_res_tac evaluate_refs_SUBSET)
  >> conj_tac
  >- imp_res_tac holes_unchanged_except_trans
  >> conj_tac
  >- imp_res_tac holes_still_not_finalised_trans
  >> gen_tac
  >> strip_tac
  >> drule_all evaluate_pres_opt_code
  >> strip_tac
  >> first_x_assum $ drule
  >> gvs []
  >> rw []
  >-
   (reverse $ imp_res_tac bvi_to_cb_cases
    >- gvs [rewrite_wrapper_def]
    >> rename [‘CallBlock _ left _ right’]
    >> gvs [rewrite_wrapper_def, evaluate_def]
    >> rpt $ first_assum $ irule_at Any
    >> conj_tac
    >- imp_res_tac SUBMAP_TRANS
    >> conj_tac
    >-
     (irule only_fresh_trans
      >> rpt $ first_assum $ irule_at Any
      >> imp_res_tac evaluate_refs_SUBSET)
    >> conj_tac
    >- imp_res_tac holes_unchanged_except_trans
    >> imp_res_tac holes_still_not_finalised_trans)
  >> reverse $ imp_res_tac bvi_to_cb_cases
  >-
   (gvs [rewrite_worker_def, evaluate_def]
    >> imp_res_tac evaluate_IMP_LENGTH
    >> gvs []
    >> first_x_assum $ qspec_then ‘hole_ptr’ mp_tac
    >> impl_tac
    >-
     (conj_tac
      >-
       (irule_at Any hole_has_val_append
        >> imp_res_tac env_rel_strip_extras
        >> gvs []
        >> irule_at Any unchanged_hole_has_val
        >> rpt $ first_assum $ irule_at Any
        >> gvs [])
      >> conj_tac
      >-
       (imp_res_tac holes_still_not_finalised_def
        >> gvs [hole_has_val_def])
      >> gvs [EL_APPEND_EQN])
    >> strip_tac
    >> gvs []
    >> rpt $ first_assum $ irule_at Any
    >> conj_tac
    >- imp_res_tac SUBMAP_TRANS
    >> conj_tac
    >-
     (irule only_fresh_trans
      >> rpt $ first_assum $ irule_at Any
      >> imp_res_tac evaluate_refs_SUBSET)
    >> conj_tac
    >-
     (irule holes_unchanged_except_trans
      >> rpt $ first_assum $ irule_at Any
      >> irule holes_unchanged_except_subset
      >> first_assum $ irule_at Any
      >> gvs [])
    >> conj_tac
    >- imp_res_tac holes_still_not_finalised_trans
    >> rw []
    >> irule_at Any mb_rel_refs_old_subset
    >> first_assum $ irule_at Any
    >> conj_tac
    >- imp_res_tac evaluate_refs_SUBSET
    >> irule hole_has_val_submap
    >> drule_all hole_has_val_unappend
    >> strip_tac
    >> first_assum $ irule_at Any
    >> gvs [])
  >> gvs [rewrite_worker_def, evaluate_def]
  >> imp_res_tac evaluate_IMP_LENGTH
  >> gvs []
  >> first_x_assum $ qspec_then ‘hole_ptr’ mp_tac
  >> impl_tac
  >-
   (conj_tac
    >-
     (irule_at Any hole_has_val_append
      >> imp_res_tac env_rel_strip_extras
      >> gvs []
      >> irule_at Any unchanged_hole_has_val
      >> rpt $ first_assum $ irule_at Any
      >> gvs [])
    >> conj_tac
    >-
     (imp_res_tac holes_still_not_finalised_def
      >> gvs [hole_has_val_def])
    >> gvs [EL_APPEND_EQN])
  >> strip_tac
  >> gvs []
  >> rpt $ first_assum $ irule_at Any
  >> conj_tac
  >- imp_res_tac SUBMAP_TRANS
  >> conj_tac
  >-
   (irule only_fresh_trans
    >> rpt $ first_assum $ irule_at Any
    >> imp_res_tac evaluate_refs_SUBSET)
  >> conj_tac
  >-
   (irule holes_unchanged_except_trans
    >> rpt $ first_assum $ irule_at Any
    >> irule holes_unchanged_except_subset
    >> first_assum $ irule_at Any
    >> gvs [])
  >> conj_tac
  >- imp_res_tac holes_still_not_finalised_trans
  >> rw []
  >> irule_at Any mb_rel_refs_old_subset
  >> first_assum $ irule_at Any
  >> conj_tac
  >- imp_res_tac evaluate_refs_SUBSET
  >> irule hole_has_val_submap
  >> drule_all hole_has_val_unappend
  >> strip_tac
  >> first_assum $ irule_at Any
  >> gvs []
QED

Resume evaluate_rewrite_tmc[list]:
  gvs [evaluate_def]
  (* First inductive hypothesis *)
  >> gvs [CaseEq "prod", PULL_EXISTS]
  >> rename[‘evaluate ([x],env,s) = (rx,u)’]
  >> first_assum $ qspecl_then [‘[x]’, ‘s’, ‘env’] mp_tac
  >> impl_tac
  >- gvs []
  >> asm_simp_tac std_ss [EVERY_DEF]
  >> rpt $ disch_then drule
  >> impl_tac
  >- (spose_not_then assume_tac >> fs [])
  >> disch_then $ qspec_then ‘loc’ mp_tac
  >> gvs [GSYM PULL_FORALL]
  >> strip_tac
  >> gvs []
  >> pop_assum kall_tac
  >> rename [‘evaluate ([x],env2,s') = (rx',u')’]
  >> reverse $ Cases_on ‘rx’ >> gvs []
  >- (first_x_assum $ irule_at Any >> fs [])
  (* Second inductive hypothesis *)
  >> gvs [CaseEq "prod", PULL_EXISTS]
  >> qpat_x_assum ‘_ = _’ mp_tac
  >> rename [‘evaluate (y::xs,env,u) = (ry,w)’]
  >> strip_tac
  >> rename [‘LIST_REL (v_rel f'') vx vx'’]
  >> first_x_assum $ qspecl_then [‘y::xs’, ‘u’] mp_tac
  >> impl_tac
  >- (imp_res_tac evaluate_clock >> gvs [])
  >> imp_res_tac env_rel_submap
  >> asm_simp_tac std_ss [EVERY_DEF]
  >> rpt $ disch_then drule
  >> impl_tac
  >- gvs [CaseEq "result"]
  >> disch_then $ qspec_then ‘loc’ mp_tac
  >> strip_tac >> fs []
  >> rename [‘evaluate (y::xs,env2,u') = (ry',w')’]
  >> Cases_on ‘ry’ >> gvs []
  >-
   (rename [‘state_rel f3 t t'’]
    >> rename [‘LIST_REL (v_rel f3) vy vy'’]
    >> qexists ‘f3’ >> fs []
    >> imp_res_tac evaluate_SING_IMP >> gvs []
    >> rename [‘v_rel f'' vx vx'’]
    >> drule_all v_rel_submap >> rw []
    >- imp_res_tac SUBMAP_TRANS
    >-
     (irule only_fresh_trans
      >> rpt $ goal_assum $ drule_at Any
      >> irule evaluate_refs_SUBSET
      >> goal_assum $ drule_at Any)
    >-
     (irule holes_unchanged_except_trans
      >> rpt $ goal_assum $ drule_at Any)
    >> imp_res_tac holes_still_not_finalised_trans)
  >> rename [‘state_rel f3 t t'’]
  >> qexists ‘f3’ >> fs []
  >> rw []
  >- imp_res_tac SUBMAP_TRANS
  >-
   (irule only_fresh_trans
    >> rpt $ goal_assum $ drule_at Any
    >> irule evaluate_refs_SUBSET
    >> goal_assum $ drule_at Any)
  >-
   (irule holes_unchanged_except_trans
    >> rpt $ goal_assum $ drule_at Any)
  >> imp_res_tac holes_still_not_finalised_trans
QED

Resume evaluate_rewrite_tmc[var]:
  gvs [evaluate_def]
  >> Cases_on ‘n < LENGTH env1’ >> gvs []
  >> ‘n < LENGTH env2’ by (drule_all env_rel_length >> gvs [])
  >> gvs [GSYM PULL_FORALL]
  >> drule_all env_rel_el_v_rel
  >> strip_tac
  >> first_assum $ irule_at Any
  >> gvs []
  >> conj_asm1_tac
  >- irule only_fresh_refl
  >> conj_asm1_tac
  >- irule holes_unchanged_except_refl
  >> conj_asm1_tac
  >- irule holes_still_not_finalised_refl
  >> strip_tac
  >> gvs [rewrite_wrapper_def]
  >> rw []
  >> gvs [rewrite_worker_def]
  >> ho_match_mp_tac evaluate_fill_hole_val
  >> gvs [evaluate_def]
  >> rpt $ first_assum $ irule_at Any
  >> gvs []
QED

Resume evaluate_rewrite_tmc[if]:
  gvs [evaluate_def]
  >> gvs [CaseEq "prod", PULL_EXISTS]
  >> rename [‘evaluate ([x1],env,s) = (r1,u)’]
  (* First inductive hypothesis *)
  >> first_assum $ qspecl_then [‘[x1]’, ‘s’] mp_tac
  >> impl_tac >- gvs []
  >> imp_res_tac env_rel_relax_opt
  >> asm_simp_tac std_ss [EVERY_DEF]
  >> rpt $ disch_then drule
  >> impl_tac >- gvs [CaseEq "result"]
  >> disch_then $ qspec_then ‘loc’ mp_tac
  >> gvs [GSYM PULL_FORALL]
  >> strip_tac
  >> pop_assum kall_tac
  >> gvs []
  >> Cases_on ‘r1’ >> gvs []
  >-
   (imp_res_tac evaluate_SING_IMP
    >> gvs []
    >> rename [‘state_rel f' u u'’]
    >> rename [‘v_rel f' v1 v1'’]
    >> Cases_on ‘v1 = Boolv T’ >> gvs []
    >- (* Then inductive hypothesis *)
     (‘v1' = Boolv T’ by (drule $ iffLR v_rel_cases >> gvs [bvlSemTheory.Boolv_def])
      >> gvs []
      >> first_x_assum $ qspecl_then [‘[x2]’, ‘u’] mp_tac
      >> impl_tac >- (imp_res_tac evaluate_clock >> gvs [])
      >> qpat_x_assum ‘env_rel F _ _ _’ kall_tac
      >> imp_res_tac env_rel_submap
      >> asm_simp_tac std_ss [EVERY_DEF]
      >> rpt $ disch_then drule
      >> disch_then $ qspec_then ‘loc’ mp_tac
      >> impl_tac >- gvs []
      >> strip_tac
      >> qexistsl [‘t''’, ‘f''’, ‘r''’]
      >> gvs [GSYM PULL_FORALL]
      >> conj_tac
      >- imp_res_tac SUBMAP_TRANS
      >> conj_tac
      >-
       (irule only_fresh_trans
        >> goal_assum $ drule_at $ Pos $ el 2
        >> goal_assum $ drule_at Any
        >> irule evaluate_refs_SUBSET
        >> qexistsl [‘env2’, ‘Rval [Boolv T]’, ‘[x1]’]
        >> gvs [])
      >> conj_tac
      >-
       (irule holes_unchanged_except_trans
        >> first_assum $ irule_at Any
        >> gvs [])
      >> conj_tac
      >- imp_res_tac holes_still_not_finalised_trans
      >> gen_tac
      >> strip_tac
      >> gvs []
      >> drule_all evaluate_pres_opt_code
      >> strip_tac
      >> first_x_assum drule
      >> strip_tac
      >> gvs []
      >> rw []
      >-
       (drule wrapper_strip_if_then
        >> strip_tac
        >-
         (gvs [evaluate_def]
          >> rpt $ first_assum $ irule_at Any
          >> conj_tac
          >- imp_res_tac SUBMAP_TRANS
          >> conj_tac
          >-
           (irule only_fresh_trans
            >> rpt $ first_assum $ irule_at Any
            >> imp_res_tac evaluate_refs_SUBSET)
          >> conj_tac
          >- imp_res_tac holes_unchanged_except_trans
          >> imp_res_tac holes_still_not_finalised_trans)
        >> gvs [evaluate_def]
        >> rpt $ first_assum $ irule_at Any
        >> conj_tac
        >- imp_res_tac SUBMAP_TRANS
        >> conj_tac
        >-
         (irule only_fresh_trans
          >> rpt $ first_assum $ irule_at Any
          >> imp_res_tac evaluate_refs_SUBSET)
        >> conj_tac
        >- imp_res_tac holes_unchanged_except_trans
        >> imp_res_tac holes_still_not_finalised_trans)
      >> gvs []
      >> first_x_assum $ qspecl_then [‘c’] mp_tac
      >> impl_tac
      >-
       (drule env_rel_strip_extras
        >> strip_tac
        >> gvs []
        >> conj_tac
        >-
         (irule unchanged_hole_has_val
          >> qexists ‘EMPTY’
          >> gvs []
          >> first_assum $ irule_at $ Pos hd
          >> gvs [])
        >> ntac 2 $ imp_res_tac holes_still_not_finalised_def
        >> gvs [hole_has_val_def])
      >> strip_tac
      >> gvs [rewrite_worker_def, evaluate_def]
      >> imp_res_tac env_rel_length_opt
      >> gvs [EL_APPEND_EQN]
      >> first_assum $ irule_at Any
      >> gvs []
      >> conj_tac
      >- imp_res_tac SUBMAP_TRANS
      >> conj_tac
      >-
       (irule only_fresh_trans
        >> rpt $ first_assum $ irule_at Any
        >> imp_res_tac evaluate_refs_SUBSET)
      >> conj_tac
      >-
       (irule holes_unchanged_except_trans
        >> first_assum $ irule_at Any
        >> gvs []
        >> irule holes_unchanged_except_subset
        >> first_assum $ irule_at Any
        >> gvs [])
      >> conj_tac
      >- imp_res_tac holes_still_not_finalised_trans
      >> rw []
      >> irule_at Any mb_rel_refs_old_subset
      >> first_assum $ irule_at Any
      >> conj_tac
      >- imp_res_tac evaluate_refs_SUBSET
      >> irule hole_has_val_submap
      >> first_assum $ irule_at Any
      >> gvs [])
    (* Else inductive hypothesis *)
    >> Cases_on ‘v1 = Boolv F’ >> gvs []
    >> ‘v1' = Boolv F’ by (drule $ iffLR v_rel_cases >> gvs [bvlSemTheory.Boolv_def])
    >> gvs []
    >> first_x_assum $ qspecl_then [‘[x3]’, ‘u’] mp_tac
    >> impl_tac >- (imp_res_tac evaluate_clock >> gvs [])
    >> qpat_x_assum ‘env_rel F _ _ _’ kall_tac
    >> imp_res_tac env_rel_submap
    >> asm_simp_tac std_ss [EVERY_DEF]
    >> rpt $ disch_then drule
    >> disch_then $ qspec_then ‘loc’ mp_tac
    >> impl_tac >- gvs []
    >> strip_tac
    >> qexistsl [‘t''’, ‘f''’, ‘r''’]
    >> gvs [GSYM PULL_FORALL]
    >> conj_tac
    >- imp_res_tac SUBMAP_TRANS
    >> conj_tac
    >-
     (irule only_fresh_trans
      >> goal_assum $ drule_at $ Pos $ el 2
      >> goal_assum $ drule_at Any
      >> irule evaluate_refs_SUBSET
      >> qexistsl [‘env2’, ‘Rval [Boolv F]’, ‘[x1]’]
      >> gvs [])
    >> conj_tac
    >-
     (irule holes_unchanged_except_trans
      >> first_assum $ irule_at Any
      >> gvs [])
    >> conj_tac
    >- imp_res_tac holes_still_not_finalised_trans
    >> gen_tac
    >> strip_tac
    >> gvs []
    >> drule_all evaluate_pres_opt_code
    >> strip_tac
    >> first_x_assum drule
    >> strip_tac
    >> gvs []
    >> rw []
    >-
     (drule wrapper_strip_if_else
      >> strip_tac
      >-
       (gvs [evaluate_def]
        >> rpt $ first_assum $ irule_at Any
        >> conj_tac
        >- imp_res_tac SUBMAP_TRANS
        >> conj_tac
        >-
         (irule only_fresh_trans
          >> rpt $ first_assum $ irule_at Any
          >> imp_res_tac evaluate_refs_SUBSET)
        >> conj_tac
        >- imp_res_tac holes_unchanged_except_trans
        >> imp_res_tac holes_still_not_finalised_trans)
      >> gvs [evaluate_def]
      >> rpt $ first_assum $ irule_at Any
      >> conj_tac
      >- imp_res_tac SUBMAP_TRANS
      >> conj_tac
      >-
       (irule only_fresh_trans
        >> rpt $ first_assum $ irule_at Any
        >> imp_res_tac evaluate_refs_SUBSET)
      >> conj_tac
      >- imp_res_tac holes_unchanged_except_trans
      >> imp_res_tac holes_still_not_finalised_trans)
    >> gvs []
    >> first_x_assum $ qspecl_then [‘c’] mp_tac
    >> impl_tac
    >-
     (drule env_rel_strip_extras
      >> strip_tac
      >> gvs []
      >> conj_tac
      >-
       (irule unchanged_hole_has_val
        >> qexists ‘EMPTY’
        >> gvs []
        >> first_assum $ irule_at $ Pos hd
        >> gvs [])
      >> ntac 2 $ imp_res_tac holes_still_not_finalised_def
      >> gvs [hole_has_val_def])
    >> strip_tac
    >> gvs [rewrite_worker_def, evaluate_def]
    >> imp_res_tac env_rel_length_opt
    >> gvs [EL_APPEND_EQN]
    >> first_assum $ irule_at Any
    >> gvs []
    >> conj_tac
    >- imp_res_tac SUBMAP_TRANS
    >> conj_tac
    >-
     (irule only_fresh_trans
      >> rpt $ first_assum $ irule_at Any
      >> imp_res_tac evaluate_refs_SUBSET)
    >> conj_tac
    >-
     (irule holes_unchanged_except_trans
      >> first_assum $ irule_at Any
      >> gvs []
      >> irule holes_unchanged_except_subset
      >> first_assum $ irule_at Any
      >> gvs [])
    >> conj_tac
    >- imp_res_tac holes_still_not_finalised_trans
    >> rw []
    >> irule_at Any mb_rel_refs_old_subset
    >> first_assum $ irule_at Any
    >> conj_tac
    >- imp_res_tac evaluate_refs_SUBSET
    >> irule hole_has_val_submap
    >> first_assum $ irule_at Any
    >> gvs [])
  (* Error case *)
  >> gvs []
  >> ‘e' ≠ Rabort Rtype_error’ by (spose_not_then assume_tac >> gvs [])
  >> gvs [GSYM PULL_FORALL]
  >> rpt $ first_assum $ irule_at Any
  >> gvs []
  >> rw []
  >-
   (drule wrapper_strip_if_then
    >> strip_tac
    >-
     (gvs [evaluate_def]
      >> rpt $ first_assum $ irule_at Any)
    >> gvs [evaluate_def]
    >> rpt $ first_assum $ irule_at Any)
  >> gvs [rewrite_worker_def, evaluate_def]
  >> first_assum $ irule_at Any
  >> conj_tac
  >- gvs [opt_res_rel_def]
  >> gvs []
  >> irule holes_unchanged_except_subset
  >> first_assum $ irule_at Any
  >> gvs []
QED

Resume evaluate_rewrite_tmc[lett]:
  reverse $ Cases_on ‘float_call (LENGTH env1) loc (Let xs x2)’
  >- (
    rename1 ‘float_call _ _ _ = SOME e’
    >> ‘LENGTH env1 ≤ LENGTH env2’ by (imp_res_tac env_rel_length >> gvs [])
    >> ‘no_mutcons e’ by (drule float_call_no_mutcons >> gvs [])
    >> drule float_call_size >> strip_tac
    >> drule float_call_rewrite >> strip_tac
    >> qspecl_then [‘LENGTH env1’, ‘loc’, ‘Let xs x2’, ‘e’, ‘env1’, ‘s’] mp_tac evaluate_float_call
    >> qspecl_then [‘LENGTH env1’, ‘loc’, ‘Let xs x2’, ‘e’, ‘env2’, ‘s'’] mp_tac evaluate_float_call
    >> simp [] >> rpt strip_tac
    >> gvs []
    >> first_x_assum (qspecl_then [‘[e]’, ‘s’, ‘env1’, ‘r’, ‘t’, ‘opt’, ‘f’, ‘s'’, ‘env2’, ‘loc’] mp_tac)
    >> impl_tac >- simp []
    >> impl_tac >- gvs []
    >> simp [])
  >> gvs [evaluate_def]
  >> gvs [CaseEq "prod", PULL_EXISTS]
  >> rename [‘evaluate (xs,env,s) = (rs,u)’]
  (* First inductive hypothesis *)
  >> first_assum $ qspecl_then [‘xs’, ‘s’] mp_tac
  >> impl_tac
  >- (imp_res_tac evaluate_clock >> gvs [])
  >> imp_res_tac env_rel_relax_opt
  >> asm_simp_tac std_ss [EVERY_DEF]
  >> rpt $ disch_then drule
  >> disch_then $ qspec_then ‘loc’ mp_tac
  >> impl_tac
  >- gvs [CaseEq "result"]
  >> pop_assum kall_tac
  >> gvs [GSYM PULL_FORALL]
  >> strip_tac
  >> pop_assum kall_tac
  >> reverse $ gvs [CaseEq "result"]
  >-
   (gvs [GSYM PULL_FORALL]
    >> first_assum $ irule_at Any
    >> gvs []
    >> rw []
    >-
     (drule_all wrapper_strip_let
      >> strip_tac
      >> gvs [evaluate_def]
      >> rpt $ first_assum $ irule_at Any)
    >> gvs [rewrite_worker_def, evaluate_def, opt_res_rel_def]
    >> rpt $ first_assum $ irule_at Any
    >> irule holes_unchanged_except_subset
    >> first_assum $ irule_at Any
    >> gvs [])
  >> rename [‘evaluate (_,_,_) = (Rval vs',u')’, ‘LIST_REL (v_rel f') _ _’]
  >> gvs []
  (* Second inductive hypothesis *)
  >> first_x_assum $ qspecl_then [‘[x2]’, ‘u’] mp_tac
  >> impl_tac
  >- (imp_res_tac evaluate_clock >> gvs [])
  >> imp_res_tac env_rel_submap
  >> imp_res_tac env_rel_append
  >> asm_simp_tac std_ss [EVERY_DEF]
  >> rpt $ disch_then drule
  >> disch_then $ qspec_then ‘loc’ mp_tac
  >> impl_tac
  >- gvs [LENGTH_APPEND]
  >> strip_tac
  >> rename [‘evaluate (_,_,_) = (r',t')’]
  >> gvs [GSYM PULL_FORALL]
  >> first_assum $ irule_at Any
  >> gvs []
  >> conj_tac
  >- imp_res_tac SUBMAP_TRANS
  >> conj_tac
  >-
   (irule only_fresh_trans
    >> first_assum $ irule_at Any
    >> imp_res_tac evaluate_refs_SUBSET
    >> gvs [])
  >> conj_tac
  >-
   (irule holes_unchanged_except_trans
    >> first_assum $ irule_at Any
    >> gvs [])
  >> conj_tac
  >- imp_res_tac holes_still_not_finalised_trans
  >> gen_tac
  >> strip_tac
  >> first_x_assum $ qspec_then ‘loc_opt’ mp_tac
  >> impl_tac
  >- imp_res_tac evaluate_pres_opt_code
  >> strip_tac
  >> rw []
  >-
   (imp_res_tac evaluate_IMP_LENGTH
    >> gvs [rewrite_wrapper_def, CaseEq "option"]
    >> gvs [evaluate_def]
    >> first_assum $ irule_at Any
    >> gvs []
    >> conj_tac
    >- imp_res_tac SUBMAP_TRANS
    >> conj_tac
    >-
     (irule only_fresh_trans
      >> first_assum $ irule_at Any
      >> imp_res_tac evaluate_refs_SUBSET
      >> gvs [])
    >> conj_tac
    >- imp_res_tac holes_unchanged_except_trans
    >> imp_res_tac holes_still_not_finalised_trans)
  >> gvs []
  >> first_x_assum $ qspecl_then [‘hole_ptr’, ‘c’] mp_tac
  >> impl_tac
  >-
   (conj_tac
    >-
     (irule hole_has_val_append
      >> gvs []
      >> imp_res_tac env_rel_strip_extras
      >> gvs []
      >> irule unchanged_hole_has_val
      >> rpt $ first_assum $ irule_at Any
      >> gvs [])
    >> conj_tac
    >-
     (gvs [holes_still_not_finalised_def]
      >> first_x_assum $ irule
      >> gvs [hole_has_val_def])
    >> imp_res_tac env_rel_length_opt
    >> gvs [EL_APPEND_EQN])
  >> strip_tac
  >> gvs [rewrite_worker_def, evaluate_def]
  >> rpt $ first_assum $ irule_at Any
  >> imp_res_tac evaluate_IMP_LENGTH
  >> gvs []
  >> conj_tac
  >- imp_res_tac SUBMAP_TRANS
  >> conj_tac
  >-
   (irule only_fresh_trans
    >> rpt $ first_assum $ irule_at Any
    >> imp_res_tac evaluate_refs_SUBSET)
  >> conj_tac
  >-
   (irule holes_unchanged_except_trans
    >> first_assum $ irule_at Any
    >> gvs []
    >> irule holes_unchanged_except_subset
    >> first_assum $ irule_at Any
    >> gvs [])
  >> conj_tac
  >- imp_res_tac holes_still_not_finalised_trans
  >> rw []
  >> irule_at Any mb_rel_refs_old_subset
  >> first_assum $ irule_at Any
  >> conj_tac
  >- imp_res_tac evaluate_refs_SUBSET
  >> irule hole_has_val_submap
  >> imp_res_tac hole_has_val_unappend
  >> first_assum $ irule_at Any
  >> gvs []
QED

Resume evaluate_rewrite_tmc[raise]:
  gvs [evaluate_def]
  >> gvs [CaseEq "prod", PULL_EXISTS]
  >> rename [‘evaluate ([x],env,s) = (v,u)’]
  >> first_x_assum $ qspecl_then [‘[x]’, ‘s’, ‘env’] mp_tac
  >> impl_tac
  >- gvs []
  >> asm_simp_tac std_ss [EVERY_DEF]
  >> rpt $ disch_then drule
  >> disch_then $ qspec_then ‘loc’ mp_tac
  >> gvs []
  >> impl_tac
  >- (spose_not_then assume_tac >> gvs [])
  >> gvs [GSYM PULL_FORALL]
  >> strip_tac
  >> gvs [PULL_EXISTS, GSYM PULL_FORALL]
  >> rpt $ first_assum $ irule_at Any
  >> reverse $ gvs [CaseEq "result"]
  >-
   (rw []
    >- gvs [evaluate_def, rewrite_wrapper_def]
    >> gvs [evaluate_def, rewrite_worker_def, opt_res_rel_def]
    >> first_assum $ irule_at Any
    >> gvs []
    >> irule holes_unchanged_except_subset
    >> first_assum $ irule_at Any
    >> gvs [])
  >> imp_res_tac evaluate_SING_IMP
  >> gvs []
  >> rw []
  >- gvs [evaluate_def, rewrite_wrapper_def]
  >> gvs [evaluate_def, rewrite_worker_def, opt_res_rel_def]
  >> first_assum $ irule_at Any
  >> gvs []
  >> irule holes_unchanged_except_subset
  >> first_assum $ irule_at Any
  >> gvs []
QED

Resume evaluate_rewrite_tmc[tick]:
  gvs [evaluate_def]
  >> ‘s'.clock = s.clock’ by gvs [state_rel_def]
  >> gvs []
  >> Cases_on ‘s.clock’
  >-
   (gvs [GSYM PULL_FORALL]
    >> rpt $ first_assum $ irule_at Any
    >> gvs []
    >> gvs [only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
    >> rw []
    >-
     (gvs [rewrite_wrapper_def, evaluate_def]
      >> rpt $ first_assum $ irule_at Any
      >> gvs [only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl])
    >> first_assum $ irule_at Any
    >> gvs [rewrite_worker_def, evaluate_def, opt_res_rel_def, holes_unchanged_except_refl, only_fresh_refl, holes_still_not_finalised_refl])
  >> gvs [GSYM PULL_FORALL]
  >> first_x_assum $ qspecl_then [‘[x]’, ‘dec_clock 1 s’] mp_tac
  >> impl_tac >- gvs [dec_clock_def]
  >> asm_simp_tac std_ss [EVERY_DEF]
  >> rpt $ disch_then drule
  >> drule state_rel_dec
  >> rpt $ disch_then drule
  >> disch_then $ qspec_then ‘1’ mp_tac
  >> impl_tac >- gvs []
  >> strip_tac
  >> disch_then drule
  >> disch_then $ qspec_then ‘loc’ mp_tac
  >> impl_tac >- gvs []
  >> strip_tac
  >> rename [‘evaluate ([x],env2,dec_clock 1 s') = (r',t')’]
  >> rpt $ first_assum $ irule_at Any
  >> gvs []
  >> gen_tac
  >> strip_tac
  >> first_x_assum drule
  >> strip_tac
  >> rw []
  >-
   (gvs [rewrite_wrapper_def, evaluate_def]
    >> first_assum $ irule_at Any
    >> gvs [])
  >> gvs [rewrite_worker_def, evaluate_def, PULL_EXISTS]
  >> first_x_assum drule
  >> strip_tac
  >> gvs []
  >> first_assum $ irule_at Any
  >> gvs []
QED

Theorem find_code_rel:
  ∀f vs vs' s s' dest args body.
    find_code dest vs s.code = SOME (args,body) ∧
    LIST_REL (v_rel f) vs vs' ∧
    state_rel f s s' ⇒
    no_mutcons body ∧
    ∃args' body' loc.
      find_code dest vs' s'.code = SOME (args',body') ∧
      env_rel F f args args' ∧
      LENGTH args = LENGTH args' ∧
      (body ≠ body' ⇒
       ∃loc_opt.
         optimised_code loc loc_opt s.code s'.code ∧
         rewrite_wrapper loc loc_opt (LENGTH args) body = SOME body')
Proof
  rpt gen_tac
  >> strip_tac
  >> ‘code_rel s.code s'.code’ by gvs [state_rel_def]
  >> imp_res_tac code_rel_cases
  >> imp_res_tac LIST_REL_LENGTH
  >> Cases_on ‘dest’ >> gvs [bvlSemTheory.find_code_def]
  >-
   (gvs [CaseEq "v", CaseEq "option", CaseEq "prod"]
    >> conj_tac
    >- rpt $ first_x_assum $ irule_at Any
    >> Cases_on ‘LAST vs’ >> gvs []
    >> imp_res_tac list_rel_last
    >> Cases_on ‘LAST vs'’ >> gvs [v_rel_cases]
    >> first_x_assum drule
    >> strip_tac
    >> first_assum $ irule_at Any
    >> simp [EXISTS_PROD]
    >> qexists ‘loc’
    >> conj_tac
    >- (Cases_on ‘vs'’ >> gvs [])
    >> imp_res_tac list_rel_front
    >> conj_tac
    >- imp_res_tac list_rel_env_rel
    >> conj_tac
    >- imp_res_tac LIST_REL_LENGTH
    >> strip_tac
    >> gvs []
    >> first_assum $ irule_at Any
    >> Cases_on ‘arity + 1’
    >- gvs []
    >> gvs [LENGTH_FRONT, prim_recTheory.PRE_DEF]
    >> ‘arity = n’ by gvs []
    >> gvs [])
  >> gvs [CaseEq "option", CaseEq "prod"]
  >> rename [‘lookup loc _ = _’]
  >> conj_tac
  >- rpt $ first_x_assum $ irule_at Any
  >> first_x_assum drule
  >> strip_tac
  >> first_assum $ irule_at Any
  >> simp [EXISTS_PROD]
  >> qexists ‘loc’
  >> conj_tac
  >- imp_res_tac list_rel_env_rel
  >> strip_tac
  >> gvs []
  >> first_assum $ irule_at Any
  >> gvs []
QED

Resume evaluate_rewrite_tmc[call_non_opt]:
  gvs [evaluate_def]
  >> IF_CASES_TAC >> gvs []
  >> gvs [CaseEq "prod", PULL_EXISTS]
  >> rename [‘evaluate (xs,env,s) = (v_xs,u)’]
  (* xs inductive hypothesis *)
  >> first_assum $ qspecl_then [‘xs’, ‘s’] mp_tac
  >> impl_tac
  >- gvs []
  >> imp_res_tac env_rel_relax_opt
  >> asm_simp_tac std_ss [EVERY_DEF]
  >> rpt $ disch_then drule
  >> pop_assum kall_tac
  >> impl_tac
  >- (CCONTR_TAC >> gvs [])
  >> disch_then $ qspec_then ‘loc’ mp_tac
  >> gvs [GSYM PULL_FORALL]
  >> strip_tac
  >> pop_assum kall_tac
  >> rename [‘state_rel f' u u'’, ‘result_rel _ _ _ v_xs'’]
  >> reverse $ gvs [CaseEq "result"]
  (* Error case *)
  >-
   (rename [‘evaluate (xs,env2,s') = (Rerr e',t')’, ‘exc_rel (eor_rel f') e _’]
    >> gvs [GSYM PULL_FORALL]
    >> rpt $ first_assum $ irule_at Any
    >> gen_tac
    >> strip_tac
    >> rw []
    >- gvs [evaluate_def, rewrite_wrapper_def]
    >> gvs [evaluate_def, rewrite_worker_def, fill_hole_def]
    >> IF_CASES_TAC
    >- gvs []
    >> gvs []
    >> rpt $ first_assum $ irule_at Any
    >> conj_tac
    >- gvs [opt_res_rel_def]
    >> irule holes_unchanged_except_subset
    >> first_assum $ irule_at Any
    >> gvs [])
  >> gvs [GSYM PULL_FORALL, CaseEq "option", CaseEq "prod"]
  >> drule_all find_code_rel
  >> strip_tac
  >> gvs []
  >> ‘u.clock = u'.clock’ by gvs [state_rel_def]
  >> IF_CASES_TAC
  >-
   (qexistsl [‘u' with clock := 0’, ‘f'’, ‘Rerr (Rabort Rtimeout_error)’]
    >> gvs [state_rel_with_clock]
    >> rw []
    >- gvs [rewrite_wrapper_def]
    >> gvs [rewrite_worker_def]
    >> gvs [evaluate_def, fill_hole_def]
    >> IF_CASES_TAC
    >- gvs []
    >> gvs []
    >> first_assum $ irule_at Any
    >> gvs [opt_res_rel_def, state_rel_with_clock]
    >> irule holes_unchanged_except_subset
    >> first_assum $ irule_at Any
    >> gvs [])
  >> gvs [CaseEq "prod"]
  >> first_assum $ qspecl_then [‘[exp]’, ‘dec_clock (ticks + 1) u’] mp_tac
  >> impl_tac
  >- (imp_res_tac evaluate_clock >> gvs [dec_clock_def])
  >> rpt $ disch_then drule
  >> drule state_rel_dec
  >> Cases_on ‘u.clock’
  >- gvs []
  >> gvs []
  >> disch_then $ qspec_then ‘ticks + 1’ mp_tac
  >> impl_tac
  >- gvs []
  >> strip_tac
  >> disch_then drule
  >> disch_then $ qspec_then ‘loc'’ mp_tac
  >> impl_tac
  >- gvs [CaseEq "result", CaseEq "error_result"]
  >> strip_tac
  >> Cases_on ‘exp = body'’
  >-
   (gvs []
    >> pop_assum kall_tac
    >> qmatch_asmsub_rename_tac ‘result_rel _ _ cres _’
    >> reverse $ Cases_on ‘∃v_raise h. cres = Rerr (Rraise (Exn v_raise)) ∧ handler = SOME h’
    >-
     (gvs []
      >> qexistsl [‘t''’, ‘f''’, ‘r''’]
      >> ‘(cres,s'') = (r,t) ∧ ∀vs. r ≠ Rerr (Rraise (Ret vs))’ by
        (Cases_on ‘cres’ >> gvs []
         >> every_case_tac >> gvs [])
      >> gvs []
      >> conj_tac
      >- (Cases_on ‘r''’ >> gvs [] >> every_case_tac >> gvs [])
      >> conj_tac
      >- imp_res_tac SUBMAP_TRANS
      >> conj_tac
      >-
       (irule only_fresh_trans
        >> rpt $ first_assum $ irule_at Any
        >> imp_res_tac evaluate_refs_SUBSET)
      >> conj_tac
      >-
       (irule holes_unchanged_except_trans
        >> first_assum $ irule_at Any
        >> gvs []
        >> irule holes_unchanged_except_subset
        >> first_assum $ irule_at Any
        >> gvs [])
      >> conj_tac
      >- imp_res_tac holes_still_not_finalised_trans
      >> rw []
      >- gvs [rewrite_wrapper_def]
      >-
       (gvs [rewrite_worker_def]
        >> ho_match_mp_tac evaluate_fill_hole
        >> rpt $ first_assum $ irule_at Any
        >> gvs [evaluate_def]
        >> IF_CASES_TAC
        >- gvs []
        >> gvs []
        >> conj_tac
        >-
         (Cases_on ‘cres’ >> gvs []
          >> every_case_tac >> gvs [])
        >> conj_tac
        >- imp_res_tac SUBMAP_TRANS
        >> conj_tac
        >-
         (irule holes_unchanged_except_trans
          >> first_assum $ irule_at Any
          >> gvs []
          >> irule holes_unchanged_except_subset
          >> first_assum $ irule_at Any
          >> gvs [])
        >> conj_tac
        >- imp_res_tac holes_still_not_finalised_trans
        >> irule only_fresh_trans
        >> rpt $ first_assum $ irule_at Any
        >> imp_res_tac evaluate_refs_SUBSET))
    >-
     (gvs []
      >> qmatch_asmsub_rename_tac ‘eor_rel _ (Exn v_raise) tv’
      >> Cases_on ‘tv’ >> gvs []
      >> rename [‘state_rel _ k k'’, ‘v_rel _ _ v_raise'’, ‘LIST_REL _ vs vs'’]
      >> ‘env_rel opt f'' (v_raise::env) (v_raise'::env2)’ by
        (imp_res_tac env_rel_submap
         >> imp_res_tac env_rel_cons)
      >> Cases_on ‘evaluate ([h],v_raise::env,k)’ >> gvs []
      >> ‘q ≠ Rerr (Rabort Rtype_error) ∧ ∀vs. q ≠ Rerr (Rraise (Ret vs))’ by
        (Cases_on ‘q’ >> gvs [] >> every_case_tac >> gvs [])
      >> first_x_assum $ qspecl_then [‘[h]’, ‘k’] mp_tac
      >> impl_tac
      >- (imp_res_tac evaluate_clock >> gvs [dec_clock_def])
      >> disch_then drule
      >> asm_simp_tac std_ss [EVERY_DEF]
      >> rpt $ disch_then drule
      >> impl_tac
      >- gvs []
      >> disch_then $ qspec_then ‘loc’ mp_tac
      >> strip_tac
      >> gvs []
      >> ‘(q,r') = (r,t)’ by (Cases_on ‘q’ >> gvs [] >> every_case_tac >> gvs [])
      >> gvs []
      >> qexistsl [‘t''’, ‘f'³'’, ‘r''’]
      >> conj_tac
      >- (Cases_on ‘r''’ >> gvs [] >> every_case_tac >> gvs [])
      >> rpt $ first_assum $ irule_at Any
      >> conj_asm1_tac
      >- imp_res_tac SUBMAP_TRANS
      >> conj_asm1_tac
      >-
       (irule only_fresh_trans
        >> rpt $ first_assum $ irule_at $ Pos last
        >> imp_res_tac evaluate_refs_SUBSET
        >> gvs []
        >> conj_tac
        >- imp_res_tac SUBSET_TRANS
        >> irule only_fresh_trans
        >> rpt $ first_assum $ irule_at Any)
      >> conj_tac
      >-
       (irule holes_unchanged_except_trans
        >> first_assum $ irule_at $ Pos last
        >> gvs []
        >> conj_tac
        >- imp_res_tac SUBMAP_TRANS
        >> conj_tac
        >-
         (irule only_fresh_trans
          >> rpt $ first_assum $ irule_at $ Pos last
          >> imp_res_tac evaluate_refs_SUBSET)
        >> irule holes_unchanged_except_trans
        >> rpt $ first_assum $ irule_at $ Pos last)
      >> conj_tac
      >- imp_res_tac holes_still_not_finalised_trans
      >> rw []
      >- gvs [rewrite_wrapper_def]
      >> gvs [rewrite_worker_def]
      >> ho_match_mp_tac evaluate_fill_hole
      >> rpt $ first_assum $ irule_at Any
      >> gvs [evaluate_def]
      >> conj_tac
      >- (Cases_on ‘r''’ >> gvs [] >> every_case_tac >> gvs [])
      >> conj_tac
      >-
       (irule holes_unchanged_except_trans
        >> rpt $ first_assum $ irule_at $ Pos last
        >> conj_tac
        >- imp_res_tac SUBMAP_TRANS
        >> conj_tac
        >-
         (irule only_fresh_trans
          >> rpt $ first_assum $ irule_at $ Pos last
          >> imp_res_tac evaluate_refs_SUBSET)
        >> irule holes_unchanged_except_trans
        >> first_assum $ irule_at $ Pos last
        >> gvs [])
      >> imp_res_tac holes_still_not_finalised_trans))
  >-
   (gvs []
    >> first_x_assum drule
    >> disch_then drule
    >> strip_tac
    >> gvs []
    >> qmatch_asmsub_rename_tac ‘result_rel _ _ cres _’
    >> reverse $ Cases_on ‘∃v_raise h. cres = Rerr (Rraise (Exn v_raise)) ∧ handler = SOME h’
    >-
     (gvs []
      >> qexistsl [‘t_wrap’, ‘f_wrap’, ‘r_wrap’]
      >> ‘(cres,s'') = (r,t) ∧ ∀vs. r ≠ Rerr (Rraise (Ret vs))’ by
        (Cases_on ‘cres’ >> gvs [] >> every_case_tac >> gvs [])
      >> gvs []
      >> conj_tac
      >- (Cases_on ‘r_wrap’ >> gvs [] >> every_case_tac >> gvs [])
      >> conj_tac
      >- imp_res_tac SUBMAP_TRANS
      >> conj_tac
      >-
       (irule only_fresh_trans
        >> rpt $ first_assum $ irule_at $ Pos last
        >> imp_res_tac evaluate_refs_SUBSET)
      >> conj_tac
      >-
       (irule holes_unchanged_except_trans
        >> first_assum $ irule_at $ Pos last
        >> gvs [])
      >> conj_tac
      >- imp_res_tac holes_still_not_finalised_trans
      >> rw []
      >- gvs [rewrite_wrapper_def]
      >> gvs [rewrite_worker_def]
      >> ho_match_mp_tac evaluate_fill_hole
      >> rpt $ first_assum $ irule_at Any
      >> gvs [evaluate_def]
      >> IF_CASES_TAC
      >- gvs []
      >> gvs []
      >> conj_tac
      >- (Cases_on ‘r_wrap’ >> gvs [] >> every_case_tac >> gvs [])
      >> conj_tac
      >- imp_res_tac SUBMAP_TRANS
      >> conj_tac
      >-
       (irule holes_unchanged_except_trans
        >> first_assum $ irule_at Any
        >> gvs []
        >> irule holes_unchanged_except_subset
        >> first_assum $ irule_at Any
        >> gvs [])
      >> conj_tac
      >- imp_res_tac holes_still_not_finalised_trans
      >> irule only_fresh_trans
      >> rpt $ first_assum $ irule_at Any
      >> imp_res_tac evaluate_refs_SUBSET)
    >-
     (gvs []
      >> qmatch_asmsub_rename_tac ‘eor_rel _ (Exn v_raise) tv’
      >> Cases_on ‘tv’ >> gvs []
      >> rename [‘state_rel _ k k'’, ‘v_rel _ _ v_raise'’, ‘LIST_REL _ vs vs'’]
      >> ‘env_rel opt f_wrap (v_raise::env) (v_raise'::env2)’ by
        (imp_res_tac env_rel_submap
         >> imp_res_tac env_rel_cons)
      >> Cases_on ‘evaluate ([h],v_raise::env,k)’ >> gvs []
      >> ‘q ≠ Rerr (Rabort Rtype_error) ∧ ∀vs. q ≠ Rerr (Rraise (Ret vs))’ by
        (Cases_on ‘q’ >> gvs [] >> every_case_tac >> gvs [])
      >> first_x_assum $ qspecl_then [‘[h]’, ‘k’] mp_tac
      >> impl_tac
      >- (imp_res_tac evaluate_clock >> gvs [dec_clock_def])
      >> disch_then drule
      >> asm_simp_tac std_ss [EVERY_DEF]
      >> rpt $ disch_then drule
      >> impl_tac
      >- gvs []
      >> disch_then $ qspec_then ‘loc’ mp_tac
      >> strip_tac
      >> gvs []
      >> ‘(q,r') = (r,t)’ by (Cases_on ‘q’ >> gvs [] >> every_case_tac >> gvs [])
      >> gvs []
      >> qexistsl [‘t'³'’, ‘f'³'’, ‘r''’]
      >> conj_tac
      >- (Cases_on ‘r''’ >> gvs [] >> every_case_tac >> gvs [])
      >> rpt $ first_assum $ irule_at Any
      >> conj_asm1_tac
      >- imp_res_tac SUBMAP_TRANS
      >> conj_asm1_tac
      >-
       (irule only_fresh_trans
        >> rpt $ first_assum $ irule_at $ Pos last
        >> imp_res_tac evaluate_refs_SUBSET
        >> gvs []
        >> conj_tac
        >- imp_res_tac SUBSET_TRANS
        >> irule only_fresh_trans
        >> rpt $ first_assum $ irule_at Any)
      >> conj_tac
      >-
       (irule holes_unchanged_except_trans
        >> first_assum $ irule_at $ Pos last
        >> gvs []
        >> conj_tac
        >- imp_res_tac SUBMAP_TRANS
        >> conj_tac
        >-
         (irule only_fresh_trans
          >> rpt $ first_assum $ irule_at $ Pos last
          >> imp_res_tac evaluate_refs_SUBSET)
        >> irule holes_unchanged_except_trans
        >> rpt $ first_assum $ irule_at $ Pos last)
      >> conj_tac
      >- imp_res_tac holes_still_not_finalised_trans
      >> rw []
      >- gvs [rewrite_wrapper_def]
      >> gvs [rewrite_worker_def]
      >> ho_match_mp_tac evaluate_fill_hole
      >> rpt $ first_assum $ irule_at Any
      >> gvs [evaluate_def]
      >> conj_tac
      >- (Cases_on ‘r''’ >> gvs [] >> every_case_tac >> gvs [])
      >> conj_tac
      >-
       (irule holes_unchanged_except_trans
        >> rpt $ first_assum $ irule_at $ Pos last
        >> conj_tac
        >- imp_res_tac SUBMAP_TRANS
        >> conj_tac
        >-
         (irule only_fresh_trans
          >> rpt $ first_assum $ irule_at $ Pos last
          >> imp_res_tac evaluate_refs_SUBSET)
        >> irule holes_unchanged_except_trans
        >> first_assum $ irule_at $ Pos last
        >> gvs [])
      >> imp_res_tac holes_still_not_finalised_trans))
QED

Definition dest_thunk_ret_rel_def:
  dest_thunk_ret_rel f t1 t2 ⇔
    ((t1 = BadRef ∧ t2 = BadRef) ∨
     (t1 = NotThunk ∧ t2 = NotThunk) ∨
     ∃tm1 tm2 v1 v2.
       t1 = IsThunk tm1 v1 ∧ t2 = IsThunk tm2 v2 ∧
       tm1 = tm2 ∧
       v_rel f v1 v2)
End

Theorem env_rel_el:
  ∀opt f env1 env2 n.
    env_rel opt f env1 env2 ∧
    n < LENGTH env1 ⇒
    v_rel f (EL n env1) (EL n env2)
Proof
  rw []
  >> gvs [env_rel_def]
  >> imp_res_tac LIST_REL_EL_EQN
  >> gvs [EL_APPEND_EQN]
QED

Theorem dest_thunk_rel:
  ∀opt f env1 env2 s1 s2 n.
    env_rel opt f env1 env2 ∧
    state_rel f s1 s2 ∧
    n < LENGTH env1 ⇒
    dest_thunk_ret_rel f (dest_thunk (EL n env1) s1.refs) (dest_thunk (EL n env2) s2.refs)
Proof
  rw []
  >> imp_res_tac env_rel_el
  >> gvs [v_rel_cases, dest_thunk_def, dest_thunk_ret_rel_def, CaseEq "option", state_rel_def, state_ref_rel_def]
  >> Cases_on ‘FLOOKUP s1.refs n'’
  >- gvs [FLOOKUP_DEF]
  >> gvs []
  >> first_x_assum drule
  >> strip_tac
  >> gvs [CaseEq "ref", CaseEq "thunk_mode", ref_rel_cases]
  >> rw []
  >- (Cases_on ‘tm’ >> gvs [])
  >> qexistsl [‘tm’, ‘x'’, ‘y’]
  >> gvs []
  >> conj_tac
  >- (Cases_on ‘tm’ >> gvs [])
  >> conj_tac
  >- (Cases_on ‘tm’ >> gvs [])
  >> Cases_on ‘x'’ >> gvs [v_rel_cases]
QED

Resume evaluate_rewrite_tmc[force]:
  gvs [evaluate_def]
  >> imp_res_tac env_rel_length
  >> Cases_on ‘¬(n < LENGTH env1)’
  >- gvs []
  >> gvs [GSYM PULL_FORALL]
  >> imp_res_tac dest_thunk_rel
  >> gvs [dest_thunk_ret_rel_def, CaseEq "thunk_mode"]
  >- (first_assum $ irule_at Any
      >> gvs [only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
      >> rw []
      >- gvs [rewrite_wrapper_def]
      >> gvs [rewrite_worker_def]
      >> ho_match_mp_tac evaluate_fill_hole_val
      >> rpt $ first_assum $ irule_at Any
      >> gvs [evaluate_def, holes_unchanged_except_refl, only_fresh_refl, holes_still_not_finalised_refl])
  >> gvs [CaseEq "option", CaseEq "prod"]
  >> drule find_code_rel
  >> ‘LIST_REL (v_rel f) [EL n env1; v1] [EL n env2; v2]’ by
    (irule $ iffRL LIST_REL_EL_EQN
     >> gvs []
     >> rw []
     >> Cases_on ‘n'’
     >- (imp_res_tac env_rel_el >> gvs [])
     >> Cases_on ‘n''’
     >- gvs []
     >> gvs [])
  >> asm_simp_tac std_ss [EVERY_DEF]
  >> rpt $ disch_then drule
  >> strip_tac
  >> gvs []
  >> ‘s.clock = s'.clock’ by gvs [state_rel_def]
  >> IF_CASES_TAC
  >- (gvs []
      >> qexists ‘f’
      >> conj_tac
      >- gvs [state_rel_def]
      >> gvs [only_fresh_refl, holes_unchanged_except_refl, holes_still_not_finalised_refl]
      >> rw []
      >- gvs [rewrite_wrapper_def]
      >> gvs [rewrite_worker_def]
      >> gvs [evaluate_def, fill_hole_def]
      >> qexists ‘f’
      >> gvs [opt_res_rel_def, state_rel_def, holes_unchanged_except_refl, only_fresh_refl, holes_still_not_finalised_refl])
  >> gvs []
  >- (‘∃q u. evaluate ([exp],args,dec_clock 1 s) = (q,u)’ by
        (Cases_on ‘evaluate ([exp],args,dec_clock 1 s)’ >> gvs [])
      >> ‘(q,u) = (r,t) ∧ (∀vs. r ≠ Rerr (Rraise (Ret vs))) ∧
       ∀k vs. r ≠ Rerr (Rraise (Jump k vs))’ by
        (Cases_on ‘q’ >> gvs [] >> every_case_tac >> gvs [])
      >> gvs []
      >> first_x_assum $ qspecl_then [‘[exp]’, ‘dec_clock 1 s’] mp_tac
      >> impl_tac >- gvs [dec_clock_def]
      >> asm_simp_tac std_ss [EVERY_DEF]
      >> rpt $ disch_then drule
      >> disch_then $ qspec_then ‘dec_clock 1 s'’ mp_tac
      >> impl_tac >- gvs [dec_clock_def, state_rel_def]
      >> disch_then $ qspec_then ‘loc'’ mp_tac
      >> strip_tac
      >> rename [‘state_rel f' t t'’, ‘result_rel _ _ _ r'’]
      >> Cases_on ‘exp = body'’
      >- (gvs []
          >> ‘(case r' of
                 Rval v6 => (Rval v6,t')
               | Rerr (Rraise (Exn v14)) => (Rerr (Rraise (Exn v14)),t')
               | Rerr (Rraise (Ret v15)) => (Rerr (Rabort Rtype_error),t')
               | Rerr (Rraise (Jump v16 v17)) => (Rerr (Rabort Rtype_error),t')
               | Rerr (Rabort v11) => (Rerr (Rabort v11),t')) = (r',t')’ by
             (Cases_on ‘q’ >> gvs [] >> every_case_tac >> gvs [])
          >> gvs []
          >> qexists ‘f'’
          >> gvs []
          >> rw []
          >- gvs [rewrite_wrapper_def]
          >> gvs [rewrite_worker_def]
          >> ho_match_mp_tac evaluate_fill_hole
          >> rpt $ first_assum $ irule_at Any
          >> gvs [evaluate_def])
      >- (gvs []
          >> first_x_assum drule
          >> disch_then drule
          >> strip_tac
          >> gvs []
          >> rename [‘evaluate ([body'],args',dec_clock 1 s') = (rb,tb)’,
                     ‘result_rel (LIST_REL (v_rel fb)) _ q rb’]
          >> ‘(case rb of
                 Rval v6 => (Rval v6,tb)
               | Rerr (Rraise (Exn v14)) => (Rerr (Rraise (Exn v14)),tb)
               | Rerr (Rraise (Ret v15)) => (Rerr (Rabort Rtype_error),tb)
               | Rerr (Rraise (Jump v16 v17)) => (Rerr (Rabort Rtype_error),tb)
               | Rerr (Rabort v11) => (Rerr (Rabort v11),tb)) = (rb,tb)’ by
              (Cases_on ‘q’ >> gvs [] >> every_case_tac >> gvs [])
          >> gvs []
          >> qexists ‘fb’
          >> gvs []
          >> rw []
          >- gvs [rewrite_wrapper_def]
          >> gvs [rewrite_worker_def]
          >> ho_match_mp_tac evaluate_fill_hole
          >> rpt $ first_assum $ irule_at Any
          >> gvs [evaluate_def]))
QED

Resume evaluate_rewrite_tmc[letcall]:
  gvs [evaluate_def]
  >> gvs [CaseEq "prod", PULL_EXISTS]
  >> rename [‘evaluate (args,env1,s) = (v_args,u)’]
  (* args inductive hypothesis *)
  >> first_assum $ qspecl_then [‘args’, ‘s’] mp_tac
  >> impl_tac
  >- gvs []
  >> imp_res_tac env_rel_relax_opt
  >> asm_simp_tac std_ss [EVERY_DEF]
  >> rpt $ disch_then drule
  >> pop_assum kall_tac
  >> impl_tac
  >- (CCONTR_TAC >> gvs [])
  >> disch_then $ qspec_then ‘loc’ mp_tac
  >> gvs [GSYM PULL_FORALL]
  >> strip_tac
  >> pop_assum kall_tac
  >> rename [‘state_rel f' u u'’, ‘result_rel _ _ _ v_args'’]
  >> reverse $ gvs [CaseEq "result"]
  >- (gvs [GSYM PULL_FORALL]
      >> rpt $ first_assum $ irule_at Any
      >> gen_tac
      >> strip_tac
      >> rw []
      >- gvs [evaluate_def, rewrite_wrapper_def]
      >> gvs [evaluate_def, rewrite_worker_def, fill_hole_def]
      >> qexists ‘f'’
      >> gvs [opt_res_rel_def]
      >> irule holes_unchanged_except_subset
      >> first_assum $ irule_at Any
      >> gvs [])
  >- (gvs [GSYM PULL_FORALL, CaseEq "option", CaseEq "prod"]
      >> drule_all find_code_rel
      >> strip_tac
      >> gvs []
      >> ‘u.clock = u'.clock’ by gvs [state_rel_def]
      >> IF_CASES_TAC
      >- (qexistsl [‘u' with clock := 0’, ‘f'’, ‘Rerr (Rabort Rtimeout_error)’]
          >> gvs [state_rel_with_clock]
          >> rw []
          >- gvs [rewrite_wrapper_def]
          >> gvs [rewrite_worker_def]
          >> gvs [evaluate_def, fill_hole_def]
          >> qexists ‘f'’
          >> gvs [opt_res_rel_def, state_rel_with_clock]
          >> irule holes_unchanged_except_subset
          >> first_assum $ irule_at Any
          >> gvs [])
      >> gvs [CaseEq "prod"]
      (* callee inductive hypothesis (smaller clock) *)
      >> first_assum $ qspecl_then [‘[exp]’, ‘dec_clock (ticks + 1) u’] mp_tac
      >> impl_tac
      >- (imp_res_tac evaluate_clock >> gvs [dec_clock_def])
      >> rpt $ disch_then drule
      >> drule state_rel_dec
      >> Cases_on ‘u.clock’
      >- gvs []
      >> gvs []
      >> disch_then $ qspec_then ‘ticks + 1’ mp_tac
      >> impl_tac
      >- gvs []
      >> strip_tac
      >> disch_then drule
      >> disch_then $ qspec_then ‘loc'’ mp_tac
      >> impl_tac
      >- gvs [CaseEq "result", CaseEq "error_result"]
      >> strip_tac
      >> Cases_on ‘exp = body'’
      >- (gvs []
          >> qmatch_asmsub_rename_tac ‘evaluate ([body'],args',dec_clock (ticks + 1) u) = (cres,cs)’
          >> qmatch_asmsub_rename_tac ‘result_rel _ _ cres tres’
          >> Cases_on ‘cres’ >> gvs []
          >> rename [‘exc_rel _ err terr’]
          >> Cases_on ‘err’ >> gvs []
          >- (Cases_on ‘a’ >> gvs []
              >- (Cases_on ‘v''’ >> gvs []
                  >> qexists ‘f''’
                  >> gvs []
                  >> conj_asm1_tac >- imp_res_tac SUBMAP_TRANS
                  >> conj_asm1_tac
                  >- (irule only_fresh_trans
                      >> rpt $ first_assum $ irule_at Any
                      >> imp_res_tac evaluate_refs_SUBSET)
                  >> conj_asm1_tac >- imp_res_tac holes_unchanged_except_trans
                  >> conj_asm1_tac >- imp_res_tac holes_still_not_finalised_trans
                  >> rw []
                  >- gvs [rewrite_wrapper_def]
                  >> gvs [rewrite_worker_def, evaluate_def, fill_hole_def]
                  >> qexists ‘f''’
                  >> gvs [opt_res_rel_def]
                  >> irule holes_unchanged_except_subset
                  >> first_assum $ irule_at Any
                  >> gvs [])
              >- (Cases_on ‘v''’ >> gvs []
                  >> IF_CASES_TAC >> gvs []
                  >- (imp_res_tac LIST_REL_LENGTH
                      >> gvs []
                      >> ‘env_rel F f'' (l ++ env1) (l' ++ env2)’ by
                         (irule env_rel_append
                          >> gvs []
                          >> metis_tac [env_rel_relax_opt, env_rel_submap, SUBMAP_TRANS])
                      >> first_x_assum $ qspecl_then [‘[x]’, ‘cs’] mp_tac
                      >> impl_tac >- (imp_res_tac evaluate_clock >> gvs [dec_clock_def])
                      >> asm_simp_tac std_ss [EVERY_DEF]
                      >> rpt $ disch_then drule
                      >> impl_tac >- gvs []
                      >> disch_then $ qspec_then ‘loc’ mp_tac
                      >> strip_tac
                      >> rename [‘evaluate ([x],l' ++ env2,t'') = (rc,tc)’,
                                 ‘result_rel (LIST_REL (v_rel fc)) _ r rc’]
                      >> qexistsl [‘tc’, ‘fc’, ‘rc’]
                      >> gvs []
                      >> imp_res_tac evaluate_refs_SUBSET
                      >> conj_asm1_tac >- metis_tac [SUBMAP_TRANS]
                      >> conj_asm1_tac >- (fs [dec_clock_def] >> metis_tac [only_fresh_trans, SUBSET_TRANS])
                      >> conj_asm1_tac
                      >- (fs [dec_clock_def]
                          >> metis_tac [holes_unchanged_except_trans, only_fresh_trans, SUBMAP_TRANS, SUBSET_TRANS])
                      >> conj_asm1_tac >- imp_res_tac holes_still_not_finalised_trans
                      >> rw []
                      >- gvs [rewrite_wrapper_def]
                      >> gvs [rewrite_worker_def]
                      >> ho_match_mp_tac evaluate_fill_hole
                      >> rpt $ first_assum $ irule_at Any
                      >> gvs [evaluate_def])
                  >> imp_res_tac LIST_REL_LENGTH >> gvs []))
          >- (qexists ‘f''’
              >> gvs []
              >> conj_asm1_tac >- imp_res_tac SUBMAP_TRANS
              >> conj_asm1_tac
              >- (irule only_fresh_trans
                  >> rpt $ first_assum $ irule_at Any
                  >> imp_res_tac evaluate_refs_SUBSET)
              >> conj_asm1_tac >- imp_res_tac holes_unchanged_except_trans
              >> conj_asm1_tac >- imp_res_tac holes_still_not_finalised_trans
              >> rw []
              >- gvs [rewrite_wrapper_def]
              >> gvs [rewrite_worker_def, evaluate_def, fill_hole_def]
              >> qexists ‘f''’
              >> gvs [opt_res_rel_def]
              >> irule holes_unchanged_except_subset
              >> first_assum $ irule_at Any
              >> gvs []))
      >- (gvs []
          >> first_x_assum drule
          >> disch_then drule
          >> strip_tac
          >> gvs []
          (* the wrapper-IH gives the target callee result for body'; rename to
             controlled names and discard the spurious direct-IH result for exp *)
          >> qmatch_asmsub_rename_tac
               ‘evaluate ([body'],args'',dec_clock (ticks + 1) u') = (wres,wcs)’
          >> qpat_x_assum ‘evaluate ([exp],args'',_) = _’ kall_tac
          >> qpat_x_assum ‘result_rel _ _ v2 wres’ mp_tac
          >> rpt (qpat_x_assum ‘result_rel _ _ v2 _’ kall_tac)
          >> strip_tac
          >> Cases_on ‘v2’ >> gvs []
          >> Cases_on ‘e’ >> gvs []
          >-
           (Cases_on ‘a’ >> gvs []
            >-
             (Cases_on ‘v''’ >> gvs []
              >> qexists ‘f_wrap’
              >> gvs []
              >> conj_asm1_tac >- metis_tac [SUBMAP_TRANS]
              >> conj_asm1_tac
              >- (irule only_fresh_trans
                  >> rpt $ first_assum $ irule_at Any
                  >> imp_res_tac evaluate_refs_SUBSET)
              >> conj_asm1_tac >- metis_tac [holes_unchanged_except_trans]
              >> conj_asm1_tac >- imp_res_tac holes_still_not_finalised_trans
              >> rw []
              >- gvs [rewrite_wrapper_def]
              >> gvs [rewrite_worker_def, evaluate_def, fill_hole_def]
              >> qexists ‘f_wrap’
              >> gvs [opt_res_rel_def]
              >> irule holes_unchanged_except_subset
              >> first_assum $ irule_at Any
              >> gvs [])
            >> Cases_on ‘v''’ >> gvs []
            >> IF_CASES_TAC >> gvs []
            >-
             (imp_res_tac LIST_REL_LENGTH
              >> gvs []
              >> ‘env_rel F f_wrap (l ++ env1) (l' ++ env2)’ by
                 (irule env_rel_append
                  >> gvs []
                  >> metis_tac [env_rel_relax_opt, env_rel_submap, SUBMAP_TRANS])
              >> first_x_assum $ qspecl_then [‘[x]’, ‘s''’] mp_tac
              >> impl_tac >- (imp_res_tac evaluate_clock >> gvs [dec_clock_def])
              >> asm_simp_tac std_ss [EVERY_DEF]
              >> rpt $ disch_then drule
              >> impl_tac >- gvs []
              >> disch_then $ qspec_then ‘loc’ mp_tac
              >> strip_tac
              >> rename [‘evaluate ([x],l' ++ env2,wcs) = (rc,tc)’,
                         ‘result_rel (LIST_REL (v_rel fc)) _ r rc’]
              >> qexistsl [‘tc’, ‘fc’, ‘rc’]
              >> gvs []
              >> imp_res_tac evaluate_refs_SUBSET
              >> conj_asm1_tac >- metis_tac [SUBMAP_TRANS]
              >> conj_asm1_tac >- (fs [dec_clock_def] >> metis_tac [only_fresh_trans, SUBSET_TRANS])
              >> conj_asm1_tac
              >- (fs [dec_clock_def]
                  >> metis_tac [holes_unchanged_except_trans, only_fresh_trans, SUBMAP_TRANS, SUBSET_TRANS])
              >> conj_asm1_tac
              >- imp_res_tac holes_still_not_finalised_trans
              >> rw []
              >- gvs [rewrite_wrapper_def]
              >> gvs [rewrite_worker_def]
              >> ho_match_mp_tac evaluate_fill_hole
              >> rpt $ first_assum $ irule_at Any
              >> gvs [evaluate_def])
            >> imp_res_tac LIST_REL_LENGTH >> gvs [])
          >> qexists ‘f_wrap’
          >> gvs []
          >> conj_asm1_tac >- metis_tac [SUBMAP_TRANS]
          >> conj_asm1_tac
          >- (irule only_fresh_trans
              >> rpt $ first_assum $ irule_at Any
              >> imp_res_tac evaluate_refs_SUBSET)
          >> conj_asm1_tac >- metis_tac [holes_unchanged_except_trans]
          >> conj_tac >- imp_res_tac holes_still_not_finalised_trans
          >> rw []
          >- gvs [rewrite_wrapper_def]
          >> gvs [rewrite_worker_def, evaluate_def, fill_hole_def]
          >> qexists ‘f_wrap’
          >> gvs [opt_res_rel_def]
          >> conj_tac
          >-
           (irule holes_unchanged_except_subset
            >> first_assum $ irule_at Any
            >> gvs [])
          >> imp_res_tac holes_still_not_finalised_trans))
QED

Resume evaluate_rewrite_tmc[return]:
  gvs [evaluate_def]
  >> gvs [CaseEq "prod", PULL_EXISTS]
  >> rename [‘evaluate (es,env1,s) = (v,u)’]
  >> first_x_assum $ qspecl_then [‘es’, ‘s’, ‘env1’, ‘v’, ‘u’, ‘F’] mp_tac
  >> impl_tac
  >- gvs []
  >> asm_simp_tac std_ss [EVERY_DEF]
  >> rpt $ disch_then drule
  >> ‘env_rel F f env1 env2’ by (irule env_rel_relax_opt >> first_assum $ irule_at Any)
  >> disch_then drule
  >> disch_then drule
  >> impl_tac
  >- (spose_not_then assume_tac >> gvs [])
  >> disch_then $ qspec_then ‘loc’ mp_tac
  >> strip_tac
  >> gvs [PULL_EXISTS, GSYM PULL_FORALL]
  >> rpt $ first_assum $ irule_at Any
  >> reverse $ gvs [CaseEq "result"]
  >-
   (rw []
    >- gvs [evaluate_def, rewrite_wrapper_def]
    >> gvs [evaluate_def, rewrite_worker_def, fill_hole_def, opt_res_rel_def]
    >> first_assum $ irule_at Any
    >> gvs []
    >> irule holes_unchanged_except_subset
    >> first_assum $ irule_at Any
    >> gvs [])
  >> rw []
  >- gvs [evaluate_def, rewrite_wrapper_def]
  >> gvs [evaluate_def, rewrite_worker_def, fill_hole_def, opt_res_rel_def]
  >> first_assum $ irule_at Any
  >> gvs []
  >> irule holes_unchanged_except_subset
  >> first_assum $ irule_at Any
  >> gvs []
QED

Resume evaluate_rewrite_tmc[exit]:
  gvs [evaluate_def]
  >> gvs [CaseEq "prod", PULL_EXISTS]
  >> rename [‘evaluate (es,env1,s) = (v,u)’]
  >> first_x_assum $ qspecl_then [‘es’, ‘s’, ‘env1’, ‘v’, ‘u’, ‘F’] mp_tac
  >> asm_simp_tac std_ss [EVERY_DEF]
  >> impl_tac >- gvs []
  >> rpt $ disch_then drule
  >> ‘env_rel F f env1 env2’ by (irule env_rel_relax_opt >> first_assum $ irule_at Any)
  >> disch_then drule
  >> disch_then drule
  >> impl_tac
  >- (spose_not_then assume_tac >> gvs [])
  >> disch_then $ qspec_then ‘loc’ mp_tac
  >> strip_tac
  >> gvs [PULL_EXISTS, GSYM PULL_FORALL]
  >> rpt $ first_assum $ irule_at Any
  >> gvs [CaseEq "result"]
  >> (rw [] >- gvs [evaluate_def, rewrite_wrapper_def])
  >> gvs [evaluate_def, rewrite_worker_def, fill_hole_def, opt_res_rel_def]
  >> first_assum $ irule_at Any
  >> gvs []
  >> irule holes_unchanged_except_subset
  >> first_assum $ irule_at Any
  >> gvs []
QED

Resume evaluate_rewrite_tmc[join]:
  Cases_on ‘evaluate ([body],env1,s)’
  >> rename1 ‘evaluate ([body],env1,s) = (r1,s1)’
  >> ‘r1 ≠ Rerr (Rabort Rtype_error)’ by (strip_tac >> gvs [evaluate_def])
  >> first_assum $ qspecl_then [‘[body]’, ‘s’, ‘env1’, ‘r1’, ‘s1’, ‘opt’, ‘f’,
                                ‘s'’, ‘env2’, ‘loc’] mp_tac
  >> impl_tac >- simp []
  >> impl_tac >- gvs []
  >> disch_then $ qx_choosel_then [‘t1’,‘f1’,‘r1'’] strip_assume_tac
  >> reverse $ Cases_on ‘∃vs. r1 = Rerr (Rraise (Jump 0 vs))’
  >- (
    ‘∀rhs1 body1 env (s2:('c,'ffi) bviSem$state) r2 t2.
          evaluate ([body1],env,s2) = (r2,t2) ∧
          ((∃vs. r2 = Rerr (Rraise (Jump 0 vs))) ⇔
           ∃vs. r1 = Rerr (Rraise (Jump 0 vs))) ⇒
          evaluate ([Join k rhs1 body1],env,s2) = (leave_join r2,t2)’ by
      (rpt strip_tac >> irule evaluate_Join_leave >> gvs [])
    >> qspecl_then [‘s1’, ‘s’, ‘rhs’, ‘r1’, ‘k’, ‘env1’, ‘body’] mp_tac
         (GEN_ALL evaluate_Join_leave)
    >> impl_tac >- gvs []
    >> strip_tac
    >> gvs [GSYM PULL_FORALL]
    >> qexistsl [‘t1’, ‘f1’, ‘leave_join r1'’]
    >> imp_res_tac result_rel_leave_join
    >> simp []
    >> last_x_assum kall_tac
    >> conj_tac >- (first_x_assum irule >> simp [] >> metis_tac [])
    >> gen_tac >> strip_tac
    >> qpat_x_assum ‘∀loc_opt. optimised_code _ _ _ _ ⇒ _’ drule >> strip_tac
    >> conj_tac
    >- (
      rpt strip_tac
      >> drule wrapper_strip_join >> strip_tac
      >> ‘∃r3 f3 t3.
            evaluate ([w2],env2,s') = (r3,t3) ∧
            result_rel (LIST_REL (v_rel f3)) (eor_rel f3) r1 r3 ∧
            state_rel f3 s1 t3 ∧ f ⊑ f3 ∧ only_fresh f f3 s'.refs ∧
            holes_unchanged_except f s'.refs t3.refs ∅ ∧
            holes_still_not_finalised f s'.refs t3.refs’ by metis_tac []
      >> qexistsl [‘t3’, ‘f3’, ‘leave_join r3’]
      >> drule result_rel_leave_join >> strip_tac
      >> simp []
      >> first_x_assum irule >> rpt strip_tac >> gvs [])
    >> strip_tac >> gvs []
    >> gen_tac >> strip_tac
    >> first_x_assum $ qspec_then ‘hole_ptr’ mp_tac
    >> impl_tac >- (simp [] >> metis_tac [])
    >> strip_tac
    >> drule opt_res_rel_leave_join >> strip_tac
    >> qexistsl [‘leave_join r_work’, ‘f_work’, ‘t_work’]
    >> simp [rewrite_worker_def]
    >> first_x_assum irule >> rpt strip_tac >> gvs [])
  >> gvs []
  >> ‘LENGTH vs = k’ by (spose_not_then assume_tac >> gvs [evaluate_def])
  >> gvs []
  >> ‘evaluate ([rhs],vs ++ env1,s1) = (r,t)’ by gvs [evaluate_def]
  >> ‘∀g1 u1 ws changed.
        LIST_REL (v_rel g1) vs ws ∧ state_rel g1 s1 u1 ∧
        heap_ok f s'.refs g1 u1.refs changed ∧
        FDOM s'.refs SUBSET FDOM u1.refs ⇒
        ∃t2 f2 r2.
          evaluate ([rhs],ws ++ env2,u1) = (r2,t2) ∧
          result_rel (LIST_REL (v_rel f2)) (eor_rel f2) r r2 ∧
          state_rel f2 t t2 ∧ heap_ok f s'.refs f2 t2.refs changed ∧
          ∀loc_opt.
            optimised_code loc loc_opt s1.code u1.code ⇒
            (∀w. rewrite_wrapper loc loc_opt (LENGTH env1 + LENGTH vs) rhs = SOME w ⇒
                 ∃r3 f3 t3.
                   evaluate ([w],ws ++ env2,u1) = (r3,t3) ∧
                   result_rel (LIST_REL (v_rel f3)) (eor_rel f3) r r3 ∧
                   state_rel f3 t t3 ∧ heap_ok f s'.refs f3 t3.refs changed) ∧
            (∀hole_ptr c.
               opt ∧ hole_has_val f env1 env2 s'.refs c ∧
               hole_not_finalised s'.refs hole_ptr ∧
               env2❲LENGTH env1❳ = RefPtr F hole_ptr ∧
               hole_ptr ∈ changed ⇒
               ∃r3 f3 t3. ∀res_v.
                 evaluate ([rewrite_worker loc loc_opt
                              (LENGTH env1 + LENGTH vs)
                              (LENGTH env1 + LENGTH vs + 1)
                              (LENGTH env1 + LENGTH vs) rhs],
                           ws ++ env2,u1) = (r3,t3) ∧
                 opt_res_rel f3 r r3 ∧ state_rel f3 t t3 ∧
                 heap_ok f s'.refs f3 t3.refs changed ∧
                 (r = Rval [res_v] ⇒
                  ∃res_v'.
                    mb_rel f3 s'.refs (t3.refs \\ hole_ptr) res_v res_v' ∧
                    hole_has_val f env1 env2 t3.refs res_v'))’ by (
    rpt gen_tac >> strip_tac
    >> imp_res_tac evaluate_clock
    >> first_x_assum $ qspecl_then [‘[rhs]’, ‘s1’, ‘vs ++ env1’, ‘r’, ‘t’, ‘opt’,
                                    ‘g1’, ‘u1’, ‘ws ++ env2’, ‘loc’] mp_tac
    >> impl_tac >- simp []
    >> ‘f SUBMAP g1’ by gvs [heap_ok_def]
    >> imp_res_tac env_rel_submap
    >> imp_res_tac env_rel_append
    >> simp [GSYM PULL_FORALL]
    >> disch_then $ qx_choosel_then [‘t2’,‘f2’,‘r2’] strip_assume_tac
    >> qexistsl [‘t2’, ‘f2’, ‘r2’]
    >> simp []
    >> conj_tac
    >- (
      irule heap_ok_trans
      >> qexistsl [‘changed’, ‘∅’, ‘g1’, ‘u1.refs’]
      >> simp [] >> gvs [heap_ok_def])
    >> gen_tac >> strip_tac
    >> first_x_assum drule >> strip_tac
    >> conj_tac
    >- (
      rpt strip_tac
      >> first_x_assum drule >> strip_tac
      >> qexistsl [‘r_wrap’, ‘f_wrap’, ‘t_wrap’]
      >> simp []
      >> irule heap_ok_trans
      >> qexistsl [‘changed’, ‘∅’, ‘g1’, ‘u1.refs’]
      >> simp [] >> gvs [heap_ok_def])
    >> rpt gen_tac >> strip_tac
    >> imp_res_tac LIST_REL_LENGTH
    >> ‘∃c1. hole_has_val g1 (vs ++ env1) (ws ++ env2) u1.refs c1’ by
      (drule_all hole_has_some_val >> strip_tac
       >> qexists ‘c1’ >> irule hole_has_val_append >> simp [])
    >> ‘hole_not_finalised u1.refs hole_ptr’ by
      gvs [heap_ok_def, holes_still_not_finalised_def, hole_has_val_def]
    >> qpat_x_assum ‘opt ⇒ _’ mp_tac
    >> simp [PULL_EXISTS]
    >> disch_then drule
    >> simp [EL_APPEND_EQN]
    >> strip_tac
    >> qexistsl [‘r_work’, ‘f_work’, ‘t_work’]
    >> simp []
    >> conj_tac
    >- (
      irule heap_ok_trans
      >> qexistsl [‘changed’, ‘{hole_ptr}’, ‘g1’, ‘u1.refs’]
      >> simp [] >> gvs [heap_ok_def])
    >> rpt strip_tac >> gvs []
    >> irule_at Any mb_rel_refs_old_subset
    >> first_assum $ irule_at Any
    >> simp []
    >> irule hole_has_val_submap
    >> imp_res_tac hole_has_val_unappend
    >> first_assum $ irule_at Any
    >> gvs [])
  >> last_x_assum kall_tac
  >> gvs [GSYM PULL_FORALL, eor_rel_Jump, opt_res_rel_Jump]
  >> rename1 ‘LIST_REL (v_rel f1) vs ws’
  >> first_assum $ qspecl_then [‘f1’, ‘t1’, ‘ws’, ‘∅’] mp_tac
  >> imp_res_tac evaluate_refs_SUBSET
  >> impl_tac >- simp [heap_ok_def]
  >> strip_tac
  >> qexistsl [‘t2’, ‘f2’, ‘r2’]
  >> ‘LENGTH ws = LENGTH vs’ by (imp_res_tac LIST_REL_LENGTH >> simp [])
  >> conj_tac
  >- (
    qpat_x_assum ‘LENGTH ws = _’ (assume_tac o GSYM)
    >> drule evaluate_Join_rhs >> simp [])
  >> simp []
  >> qpat_x_assum ‘heap_ok _ _ _ _ _’
       (strip_assume_tac o SRULE [heap_ok_def])
  >> simp []
  >> gen_tac >> strip_tac
  >> qpat_x_assum ‘∀loc_opt. optimised_code _ _ s.code _ ⇒ _’ drule
  >> strip_tac
  >> conj_tac
  >- (
    rpt strip_tac
    >> drule wrapper_strip_join
    >> disch_then $ qx_choosel_then [‘w1’,‘w2’]
         (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN assume_tac))
    >> ‘∃ws3 f3 t3.
          evaluate ([w2],env2,s') = (Rerr (Rraise (Jump 0 ws3)),t3) ∧
          LIST_REL (v_rel f3) vs ws3 ∧ state_rel f3 s1 t3 ∧
          heap_ok f s'.refs f3 t3.refs ∅’ by
      (Cases_on ‘w2 = body’
       >- (
         qexistsl [‘ws’, ‘f1’, ‘t1’]
         >> rewrite_tac [heap_ok_def]
         >> qpat_x_assum ‘w2 = body’ (once_rewrite_tac o single)
         >> rpt conj_tac >> first_assum ACCEPT_TAC)
       >> ‘rewrite_wrapper loc loc_opt (LENGTH env1) body = SOME w2’ by
         (qpat_x_assum ‘_ ∨ w2 = body’ strip_assume_tac)
       >> qpat_x_assum ‘∀wrap. rewrite_wrapper _ _ _ body = _ ⇒ _’ drule
       >> disch_then $ qx_choosel_then [‘t5’,‘f5’,‘r5’] strip_assume_tac
       >> rename1 ‘LIST_REL (v_rel f5) vs ws4’
       >> qexistsl [‘ws4’, ‘f5’, ‘t5’]
       >> rewrite_tac [heap_ok_def]
       >> gvs [])
    >> ‘optimised_code loc loc_opt s1.code t3.code’ by
      (irule optimised_code_mono
       >> qpat_assum ‘evaluate ([body],env1,s) = _’ $ irule_at Any
       >> qpat_assum ‘evaluate ([w2],env2,_) = _’ $ irule_at Any
       >> first_assum ACCEPT_TAC)
    >> ‘LENGTH ws3 = LENGTH vs’ by
      (qpat_x_assum ‘LIST_REL _ vs ws3’ (ACCEPT_TAC o GSYM o MATCH_MP LIST_REL_LENGTH))
    >> ‘FDOM s'.refs ⊆ FDOM t3.refs’ by
      (qpat_x_assum ‘evaluate ([w2],env2,_) = _’
         (ACCEPT_TAC o MATCH_MP evaluate_refs_SUBSET))
    >> qpat_x_assum ‘∀g1 u1 ws changed. _’ $
         qspecl_then [‘f3’, ‘t3’, ‘ws3’, ‘∅’] mp_tac
    >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)
    >> disch_then $ qx_choosel_then [‘t4’,‘f4’,‘r4’] strip_assume_tac
    >> qpat_x_assum ‘∀loc_opt. optimised_code _ _ _ t3.code ⇒ _’ drule
    >> disch_then (assume_tac o CONJUNCT1)
    >> ‘evaluate ([wrap],env2,s') = evaluate ([w1],ws3 ++ env2,t3)’ by (
      qpat_x_assum ‘wrap = _’ (once_rewrite_tac o single)
      >> qpat_x_assum ‘LENGTH ws3 = _’ (once_rewrite_tac o single o GSYM)
      >> irule evaluate_Join_rhs
      >> first_assum ACCEPT_TAC)
    >> pop_assum (once_rewrite_tac o single)
    >> Cases_on ‘w1 = rhs’
    >- (
      qpat_x_assum ‘heap_ok f s'.refs f4 _ _’
        (strip_assume_tac o SRULE [heap_ok_def])
      >> qpat_x_assum ‘w1 = rhs’ (once_rewrite_tac o single)
      >> qexistsl [‘t4’, ‘f4’, ‘r4’]
      >> rpt conj_tac >> first_assum ACCEPT_TAC)
    >> ‘rewrite_wrapper loc loc_opt (LENGTH env1 + LENGTH vs) rhs = SOME w1’ by
      (qpat_x_assum ‘_ ∨ w1 = rhs’ strip_assume_tac)
    >> qpat_x_assum ‘∀w. rewrite_wrapper _ _ _ rhs = _ ⇒ _’ drule
    >> disch_then $ qx_choosel_then [‘r5’,‘f5’,‘t5’] strip_assume_tac
    >> qpat_x_assum ‘heap_ok f s'.refs f5 _ _’
         (strip_assume_tac o SRULE [heap_ok_def])
    >> qexistsl [‘t5’, ‘f5’, ‘r5’]
    >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >> strip_tac >> gvs []
  >> gen_tac >> strip_tac
  >> first_x_assum $ qspec_then ‘hole_ptr’ mp_tac
  >> impl_tac >- (simp [] >> metis_tac [])
  >> strip_tac
  >> rename1 ‘LIST_REL (v_rel f_work) vs ws3’
  >> ‘optimised_code loc loc_opt s1.code t_work.code’ by
    (irule optimised_code_mono
     >> qpat_assum ‘evaluate ([body],env1,s) = _’ $ irule_at Any
     >> qpat_assum ‘evaluate ([rewrite_worker _ _ _ _ _ body],env2,_) = _’ $
          irule_at Any
     >> first_assum ACCEPT_TAC)
  >> ‘LENGTH ws3 = LENGTH vs’ by
    (qpat_x_assum ‘LIST_REL _ vs ws3’ (ACCEPT_TAC o GSYM o MATCH_MP LIST_REL_LENGTH))
  >> ‘FDOM s'.refs ⊆ FDOM t_work.refs’ by
    (qpat_x_assum ‘evaluate ([rewrite_worker _ _ _ _ _ body],env2,_) = _’
       (assume_tac o MATCH_MP evaluate_refs_SUBSET) >> first_assum ACCEPT_TAC)
  >> first_x_assum $ qspecl_then [‘f_work’, ‘t_work’, ‘ws3’, ‘{hole_ptr}’] mp_tac
  >> impl_tac >- simp [heap_ok_def]
  >> strip_tac
  >> first_x_assum drule >> strip_tac
  >> first_x_assum $ qspecl_then [‘hole_ptr’, ‘c’] mp_tac
  >> impl_tac >- simp []
  >> strip_tac
  >> qexistsl [‘r3’, ‘f3’, ‘t3’]
  >> gvs [heap_ok_def, GSYM PULL_FORALL]
  >> qpat_x_assum ‘evaluate ([rewrite_worker _ _ _ _ _ body],_,_) = _’
       (mp_tac o MATCH_MP (GEN_ALL evaluate_Join_rhs))
  >> qpat_x_assum ‘LENGTH ws3 = _’ (once_rewrite_tac o single)
  >> qpat_x_assum ‘evaluate ([rewrite_worker _ _ _ _ _ rhs],_,_) = _’ mp_tac
  >> simp_tac (srw_ss()) [rewrite_worker_def, LET_THM, AC ADD_COMM ADD_ASSOC]
  >> ntac 2 disch_tac
  >> pop_assum (rewrite_tac o single)
  >> first_assum ACCEPT_TAC
QED

Finalise evaluate_rewrite_tmc;

Theorem evaluate_compile_each:
   input_condition next prog ∧
   (∀n next cfg prog. co n = ((next,cfg),prog) ⇒ input_condition next prog) ∧
   (∀n. MEM n (MAP FST (SND (compile_each next prog))) ∧ in_ns_3 n ⇒ n < FST (FST (co 0))) ∧
   evaluate ([Call 0 (SOME start) [] NONE], [],
             initial_state ffi0 (fromAList prog) co
                 (state_cc compile_each cc) pe aw k) = (r, s) ∧
   r ≠ Rerr (Rabort Rtype_error) ⇒
   ∃f s2 r2.
     evaluate
      ([Call 0 (SOME start) [] NONE], [],
        initial_state ffi0 (fromAList (SND (compile_each next prog)))
            (state_co compile_each co) cc pe aw k)
     = (r2, s2) ∧
     result_rel (LIST_REL (v_rel f)) (eor_rel f) r r2 ∧
     state_rel f s s2
Proof
  rw []
  >> qmatch_asmsub_abbrev_tac `(es,env,st1)`
  >> ‘env_rel F FEMPTY env env’ by gvs [env_rel_def, Abbr ‘env’]
  >> Cases_on `compile_each next prog`
  >> fs []
  >> drule (GEN_ALL compile_each_code_rel)
  >> impl_tac
  >- gvs [input_condition_def]
  >> strip_tac
  >> qmatch_goalsub_abbrev_tac`(es,env,st2)`
  >> ‘state_rel FEMPTY st1 st2’ by (
    gvs [state_rel_def, Abbr ‘st1’, Abbr ‘st2’, input_condition_def]
    >> gvs [domain_fromAList]
    >> conj_tac
    >- gvs [state_ref_rel_def]
    >> conj_tac
    >-
     (irule compile_each_namespace_rel
      >> first_assum $ irule_at Any
      >> gvs [])
    >> rpt strip_tac
    >> pairarg_tac
    >> gvs []
    >> res_tac
    >> gvs [])
  >> drule evaluate_rewrite_tmc
  >> rpt $ disch_then $ drule_at Any
  >> disch_then $ qspecl_then [‘(st1.clock,list_size exp_size es)’, ‘start’] mp_tac
  >> impl_tac >- gvs [Abbr‘es’]
  >> strip_tac
  >> rpt $ first_assum $ irule_at Any
QED

Theorem state_rel_const:
  state_rel f s t ⇒
  (*t.refs = s.refs ∧*)
  t.clock = s.clock ∧
  (*t.global = s.global ∧*)
  t.ffi = s.ffi
Proof
  rw[state_rel_def]
QED

Theorem compile_each_semantics:
  input_condition n prog ∧
  (∀k n cfg prog. co k = ((n,cfg),prog) ⇒ input_condition n prog) ∧
  (∀k. MEM k (MAP FST prog2) ∧ in_ns_3 k ⇒ k < FST(FST (co 0))) ∧
  SND (compile_each n prog) = prog2 ∧
  semantics ffi (fromAList prog) co (state_cc compile_each cc) pe aw start ≠ ffi$Fail ⇒
  semantics ffi (fromAList prog) co (state_cc compile_each cc) pe aw start =
  semantics ffi (fromAList prog2) (state_co compile_each co) cc pe aw start
Proof
  simp [GSYM AND_IMP_INTRO]
  >> ntac 4 strip_tac
  >> fs[AND_IMP_INTRO]
  >> simp [Ntimes semantics_def 2]
  >> IF_CASES_TAC >> fs []
  >> DEEP_INTRO_TAC some_intro >> simp []
  >> conj_tac
  >-
   (rw []
    >> gvs [semantics_def]
    >> IF_CASES_TAC >> gvs []
    >-
     (qpat_x_assum ‘_ = (r,s)’ kall_tac
      >> first_assum $ qspec_then ‘k'’ mp_tac
      >> disch_then $ subterm (fn tm => Cases_on ‘^(assert(has_pair_type)tm)’) o concl
      >> drule evaluate_compile_each
      >> rpt $ disch_then drule
      >> impl_tac
      >-
       (first_x_assum $ qspec_then ‘k'’ strip_assume_tac
        >> CCONTR_TAC
        >> gvs [])
      >> strip_tac
      >> first_x_assum $ qspec_then ‘k'’ strip_assume_tac
      >> gvs [])
    >> DEEP_INTRO_TAC some_intro >> simp []
    >> conj_tac
    >-
     (gen_tac >> strip_tac >> rveq >> fs []
      >> qmatch_assum_abbrev_tac `evaluate (opts,[],sopt) = _`
      >> qmatch_assum_abbrev_tac `evaluate (exps,[],st) = (r,s)`
      >> qspecl_then [`opts`,`[]`,`sopt`] mp_tac evaluate_add_to_clock_io_events_mono
      >> qspecl_then [`exps`,`[]`,`st`] mp_tac (INST_TYPE[alpha|->``:num#'a``]evaluate_add_to_clock_io_events_mono)
      >> simp [inc_clock_def, Abbr`sopt`, Abbr`st`]
      >> ntac 2 strip_tac
      >> qpat_x_assum `evaluate _ = (r',s')` assume_tac
      >> drule bviPropsTheory.evaluate_add_clock
      >> disch_then(qspec_then `k` mp_tac)
      >> impl_tac >- (rpt(PURE_FULL_CASE_TAC >> fs[]))
      >> qpat_x_assum `evaluate _ = (r,s)` assume_tac
      >> drule bviPropsTheory.evaluate_add_clock
      >> disch_then(qspec_then `k'` mp_tac)
      >> impl_tac >- (rpt(PURE_FULL_CASE_TAC >> fs[]))
      >> simp[inc_clock_def] >> ntac 2 strip_tac
      >> drule (GEN_ALL evaluate_compile_each)
      >> rpt(disch_then drule)
      >> unabbrev_all_tac >> disch_then drule
      >> impl_tac >- (rpt(PURE_FULL_CASE_TAC >> fs[]))
      >> strip_tac
      >> PURE_FULL_CASE_TAC >> gvs [state_rel_def]
      >- (Cases_on ‘r’ >> gvs [])
      >> Cases_on ‘e’ >> gvs []
      >> Cases_on ‘a’ >> gvs [])
    >> first_assum (subterm (fn tm => Cases_on`^(assert(has_pair_type)tm)`) o concl)
    >> drule (GEN_ALL evaluate_compile_each)
    >> ntac 3 (disch_then drule) >> simp []
    >> impl_tac
    >-
     (spose_not_then assume_tac
      >> rpt(last_x_assum (qspec_then `k` mp_tac))
      >> fs [])
    >> strip_tac
    >> asm_exists_tac
    >> imp_res_tac state_rel_const >> fs[]
    >> TOP_CASE_TAC >> gvs[]
    >> TOP_CASE_TAC >> gvs[]
    >> TOP_CASE_TAC >> gvs[])
  >> strip_tac
  >> simp [semantics_def]
  >> IF_CASES_TAC >> fs []
  >-
   (qpat_x_assum ‘∀k. _’ mp_tac
    >> first_x_assum (qspec_then `k` assume_tac)
    >> strip_tac >> rfs[]
    >> drule (GEN_ALL evaluate_compile_each)
    >> rveq >> disch_then drule
    >> disch_then drule
    >> first_x_assum (qspec_then `k` assume_tac)
    >> qmatch_asmsub_abbrev_tac`FST(evaluate p)`
    >> Cases_on`evaluate p` >> pop_assum(assume_tac o SIMP_RULE std_ss [markerTheory.Abbrev_def])
    >> unabbrev_all_tac >> disch_then drule
    >> impl_tac >- (fs[] >> every_case_tac >> fs[])
    >> strip_tac
    >> gvs [])
  >> DEEP_INTRO_TAC some_intro >> simp []
  >> conj_tac
  >-
   (spose_not_then assume_tac >> rw []
    >> qpat_x_assum ‘∀k. _’ mp_tac
    >> first_assum (qspec_then `k` mp_tac)
    >> goal_term (subterm (fn tm => Cases_on`^(assert (can dest_prod o type_of) tm)`))
    >> strip_tac
    >> drule (GEN_ALL evaluate_compile_each)
    >> rveq
    >> (disch_then drule)
    >> (disch_then drule)
    >> (disch_then drule)
    >> impl_tac
    >-
     (strip_tac >> fs[]
      >> rpt(first_x_assum(qspec_then`k`mp_tac))
      >> simp[])
    >> strip_tac
    >> gvs []
    >> rveq
    >> qexists ‘k’
    >> PURE_FULL_CASE_TAC >> gvs []
    >> Cases_on ‘e'’ >> gvs [])
  >> strip_tac
  >> qmatch_abbrev_tac `lprefix_lub$build_lprefix_lub l1 = lprefix_lub$build_lprefix_lub l2`
  >> `(lprefix_lub$lprefix_chain l1 ∧
       lprefix_lub$lprefix_chain l2) ∧
     lprefix_lub$equiv_lprefix_chain l1 l2`
    suffices_by metis_tac [build_lprefix_lub_thm,
                           lprefix_lub_new_chain,
                           unique_lprefix_lub]
  >> conj_asm1_tac
  >-
   (unabbrev_all_tac
    >> conj_tac
    >> Ho_Rewrite.ONCE_REWRITE_TAC [GSYM o_DEF]
    >> REWRITE_TAC [IMAGE_COMPOSE]
    >> match_mp_tac prefix_chain_lprefix_chain
    >> simp [prefix_chain_def, PULL_EXISTS]
    >> qx_genl_tac [`k1`,`k2`]
    >> qspecl_then [`k1`,`k2`] mp_tac LESS_EQ_CASES
    >> metis_tac [
        LESS_EQ_EXISTS,
        bviPropsTheory.initial_state_with_simp,
        bvlPropsTheory.initial_state_with_simp,
        bviPropsTheory.evaluate_add_to_clock_io_events_mono
          |> CONV_RULE(RESORT_FORALL_CONV(sort_vars["s"]))
          |> Q.SPEC`s with clock := k`
                                      |> SIMP_RULE (srw_ss())[bviPropsTheory.inc_clock_def],
        bvlPropsTheory.evaluate_add_to_clock_io_events_mono
          |> CONV_RULE(RESORT_FORALL_CONV(sort_vars["s"]))
          |> Q.SPEC`s with clock := k`
                                      |> SIMP_RULE (srw_ss())[bvlPropsTheory.inc_clock_def]])
  >> simp [equiv_lprefix_chain_thm]
  >> unabbrev_all_tac >> simp [PULL_EXISTS]
  >> ntac 2 (pop_assum kall_tac)
  >> simp [LNTH_fromList, PULL_EXISTS, GSYM FORALL_AND_THM]
  >> rpt gen_tac >> rveq
  >> drule (GEN_ALL evaluate_compile_each)
  >> rpt(disch_then drule)
  >> disch_then(mp_tac o CONV_RULE(RESORT_FORALL_CONV(sort_vars["start","k","ffi0","cc","pe","aw"])))
  >> disch_then (qspecl_then [`start`,`k`,`ffi`,`cc`,`pe`,`aw`] mp_tac)
  >> qmatch_goalsub_abbrev_tac`p = (_,_)`
  >> Cases_on`p` >> pop_assum(assume_tac o SYM o SIMP_RULE std_ss [markerTheory.Abbrev_def])
  >> simp []
  >> impl_tac
  >-
   (strip_tac
    >> rpt(last_x_assum (qspec_then `k` mp_tac))
    >> fs [])
  >> strip_tac
  >> imp_res_tac state_rel_const
  >> conj_tac >> rw []
  >> qexists_tac `k` >> fs []
QED


Theorem compile_prog_semantics:
  input_condition n prog ∧
  (∀k n cfg prog. co k = ((n,cfg),prog) ⇒ input_condition n prog) ∧
  (∀k. MEM k (MAP FST prog2) ∧ in_ns_3 k ⇒ k < FST(FST (co 0))) ∧
  SND (compile_prog b n prog) = prog2 ∧
  semantics ffi (fromAList prog) co (state_cc (compile_prog b) cc) pe aw start ≠
    ffi$Fail ⇒
  semantics ffi (fromAList prog) co (state_cc (compile_prog b) cc) pe aw start =
  semantics ffi (fromAList prog2) (state_co (compile_prog b) co) cc pe aw start
Proof
  Cases_on `b`
  >-
   (`bvi_tmc$compile_prog T = compile_each` by
      fs [FUN_EQ_THM, bvi_tmcTheory.compile_prog_def]
    \\ fs [] \\ metis_tac [compile_each_semantics])
  \\ `bvi_tmc$compile_prog F = CURRY I` by
       fs [FUN_EQ_THM, bvi_tmcTheory.compile_prog_def]
  \\ fs [] \\ rw []
  \\ irule semantics_CURRY_I \\ fs []
QED

(* -------------------------------------------------------------------------
   Code labels: the pass only introduces calls to the fresh worker names it
   allocates, so every label of the output is a label of the input or one of
   the names strictly below the final next-name.
   ------------------------------------------------------------------------- *)

Theorem get_code_labels_MAP_Var[local,simp]:
  BIGUNION (set (MAP get_code_labels (MAP (λn. Var n) vs))) = ∅
Proof
  Induct_on ‘vs’ \\ gvs []
QED

Theorem cb_to_bvi_worker_aux_code_labels[local]:
  ∀cb loc_opt ptr idx.
    get_code_labels (cb_to_bvi_worker_aux cb loc_opt ptr idx) = {loc_opt}
Proof
  recInduct bvi_tmcTheory.cb_to_bvi_worker_aux_ind
  \\ simp [bvi_tmcTheory.cb_to_bvi_worker_aux_def, bvi_tmcTheory.optimise_call_def,
           bvi_tmcTheory.mut_cons_def, bvi_tmcTheory.update_cons_def,
           closLangTheory.assign_get_code_label_def]
QED

Theorem cb_to_bvi_worker_code_labels[local]:
  get_code_labels (cb_to_bvi_worker cb loc_opt ptr idx) = {loc_opt}
Proof
  Cases_on ‘cb’
  \\ simp [bvi_tmcTheory.cb_to_bvi_worker_def, bvi_tmcTheory.optimise_call_def,
           bvi_tmcTheory.mut_cons_def, bvi_tmcTheory.update_cons_def,
           closLangTheory.assign_get_code_label_def,
           cb_to_bvi_worker_aux_code_labels]
QED

Theorem cb_to_bvi_wrapper_code_labels[local]:
  get_code_labels (cb_to_bvi_wrapper tag left child right loc_opt) = {loc_opt}
Proof
  simp [bvi_tmcTheory.cb_to_bvi_wrapper_def, bvi_tmcTheory.mut_cons_def,
        bvi_tmcTheory.finalise_cons_def,
        closLangTheory.assign_get_code_label_def,
        cb_to_bvi_worker_aux_code_labels]
QED

Theorem bvi_to_cb_aux_code_labels_lemma[local]:
  (∀n loc tag exp bs r.
     bvi_to_cb_aux_sing n loc tag exp = SOME (bs,r) ⇒
     BIGUNION (set (MAP get_code_labels bs)) ⊆ get_code_labels exp) ∧
  (∀n loc tag args bs r.
     bvi_to_cb_aux n loc tag args = SOME (bs,r) ⇒
     BIGUNION (set (MAP get_code_labels bs)) ⊆
     BIGUNION (set (MAP get_code_labels args)))
Proof
  ho_match_mp_tac bvi_tmcTheory.bvi_to_cb_aux_ind
  \\ rw []
  \\ gvs [bvi_tmcTheory.bvi_to_cb_aux_def, bvi_tmcTheory.call_to_cb_def, CaseEq "call_block",
          CaseEq "prod", CaseEq "option", CaseEq "sum", CaseEq "list"]
  \\ gvs [SUBSET_DEF] \\ rw [] \\ res_tac \\ gvs []
QED

Theorem bvi_to_cb_code_labels[local]:
  ∀n loc exp bs cb.
    bvi_to_cb n loc exp = SOME (bs,cb) ⇒
    BIGUNION (set (MAP get_code_labels bs)) ⊆ get_code_labels exp
Proof
  Cases_on ‘exp’
  \\ gvs [bvi_tmcTheory.bvi_to_cb_def, bvi_tmcTheory.call_to_cb_def, CaseEq "prod", CaseEq "option",
          CaseEq "sum"]
  \\ rw []
  >- gvs [SUBSET_DEF]
  \\ drule (cj 2 bvi_to_cb_aux_code_labels_lemma)
  \\ gvs [SUBSET_DEF]
QED

Theorem subst_code_labels_lemma[local]:
  (∀xs E e us.
     subst xs E = SOME (e,us) ⇒
     get_code_labels e ⊆
     get_code_labels E ∪ BIGUNION (set (MAP get_code_labels xs))) ∧
  (∀xs Es es us.
     substs xs Es = SOME (es,us) ⇒
     BIGUNION (set (MAP get_code_labels es)) ⊆
     BIGUNION (set (MAP get_code_labels Es)) ∪
     BIGUNION (set (MAP get_code_labels xs)))
Proof
  ho_match_mp_tac subst_ind
  >> rw [subst_def, AllCaseEqs ()] >> gvs [get_code_labels_def, LLOOKUP_EQ_EL]
  >~ [‘get_code_labels (EL _ _)’] >- (
    simp [SUBSET_DEF, MEM_MAP, PULL_EXISTS] >> metis_tac [MEM_EL])
  >> rpt (first_x_assum drule) >> rpt strip_tac
  >> gvs [SUBSET_DEF] >> metis_tac []
QED

Theorem inline_code_labels[local]:
  ∀m b E. inline m b = SOME E ⇒ get_code_labels E ⊆ get_code_labels b
Proof
  recInduct inline_ind
  >> rw [inline_def, AllCaseEqs ()] >> gvs [get_code_labels_def]
  >> drule (cj 1 subst_code_labels_lemma)
  >> gvs [SUBSET_DEF] >> metis_tac []
QED

Theorem float_call_code_labels[local]:
  ∀n loc x e.
    float_call n loc x = SOME e ⇒ get_code_labels e ⊆ get_code_labels x
Proof
  rpt strip_tac
  >> drule float_call_SOME >> strip_tac >> gvs []
  >> drule inline_code_labels >> drule (cj 1 subst_code_labels_lemma)
  >> gvs [get_code_labels_def, SUBSET_DEF] >> metis_tac []
QED

Theorem rewrite_wrapper_code_labels[local]:
  ∀loc loc_opt n exp y.
    rewrite_wrapper loc loc_opt n exp = SOME y ⇒
    get_code_labels y ⊆ get_code_labels exp ∪ {loc_opt}
Proof
  recInduct bvi_tmcTheory.rewrite_wrapper_ind
  \\ rw [bvi_tmcTheory.rewrite_wrapper_def]
  \\ gvs [CaseEq "option", CaseEq "prod", CaseEq "call_block",
          cb_to_bvi_wrapper_code_labels]
  \\ imp_res_tac bvi_to_cb_code_labels
  \\ imp_res_tac float_call_code_labels
  \\ gvs [SUBSET_DEF] \\ rw [] \\ res_tac \\ gvs []
QED

Theorem rewrite_worker_code_labels[local]:
  ∀loc loc_opt p i n exp.
    get_code_labels (rewrite_worker loc loc_opt p i n exp) ⊆
    get_code_labels exp ∪ {loc_opt}
Proof
  recInduct bvi_tmcTheory.rewrite_worker_ind
  \\ rw [bvi_tmcTheory.rewrite_worker_def, bvi_tmcTheory.fill_hole_def,
         closLangTheory.assign_get_code_label_def]
  \\ every_case_tac
  \\ gvs [bvi_tmcTheory.fill_hole_def, closLangTheory.assign_get_code_label_def,
          cb_to_bvi_worker_code_labels]
  \\ imp_res_tac bvi_to_cb_code_labels
  \\ imp_res_tac float_call_code_labels
  \\ gvs [SUBSET_DEF] \\ rw [] \\ res_tac \\ gvs []
QED

Theorem compile_exp_code_labels[local]:
  compile_exp loc next arity exp = SOME (exp_w,exp_k) ⇒
  get_code_labels exp_w ⊆ get_code_labels exp ∪ {next} ∧
  get_code_labels exp_k ⊆ get_code_labels exp ∪ {next}
Proof
  rw [bvi_tmcTheory.compile_exp_def, CaseEq "option"]
  \\ imp_res_tac rewrite_wrapper_code_labels
  \\ gvs [rewrite_worker_code_labels]
QED

Theorem compile_each_good_code_labels:
  ∀n c n2 c2.
    compile_each n c = (n2,c2) ∧
    BIGUNION (set (MAP (get_code_labels o FST o SND o SND) c)) ⊆ all ∧
    { n + k * bvl_to_bvi_namespaces | k | n + k * bvl_to_bvi_namespaces < n2 } ⊆ all ⇒
    BIGUNION (set (MAP (get_code_labels o FST o SND o SND) c2)) ⊆ all
Proof
  recInduct bvi_tmcTheory.compile_each_ind
  \\ simp [bvi_tmcTheory.compile_each_def]
  \\ rpt gen_tac \\ strip_tac
  \\ rpt gen_tac \\ strip_tac
  \\ gvs [CaseEq "option", CaseEq "prod"]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ drule compile_each_next_mono \\ strip_tac
  \\ ‘next < n’ by gvs [backend_commonTheory.bvl_to_bvi_namespaces_def]
  \\ ‘next ∈ all’ by
       (fs [SUBSET_DEF, PULL_EXISTS]
        \\ first_x_assum (qspec_then ‘0’ mp_tac) \\ simp [])
  \\ drule compile_exp_code_labels \\ strip_tac
  \\ rpt conj_tac
  >- (gvs [SUBSET_DEF] \\ rw [] \\ res_tac \\ gvs [])
  >- (gvs [SUBSET_DEF] \\ rw [] \\ res_tac \\ gvs [])
  \\ first_x_assum irule
  \\ gvs [SUBSET_DEF, PULL_EXISTS] \\ rw []
  \\ qpat_x_assum ‘∀kk. _ ⇒ next + kk * bvl_to_bvi_namespaces ∈ all’
       (qspec_then ‘k' + 1’ mp_tac)
  \\ simp [RIGHT_ADD_DISTRIB]
QED

Theorem compile_prog_good_code_labels:
  ∀b n c n2 c2.
    compile_prog b n c = (n2,c2) ∧
    BIGUNION (set (MAP (get_code_labels o FST o SND o SND) c)) ⊆ all ∧
    { n + k * bvl_to_bvi_namespaces | k | n + k * bvl_to_bvi_namespaces < n2 } ⊆ all ⇒
    BIGUNION (set (MAP (get_code_labels o FST o SND o SND) c2)) ⊆ all
Proof
  rw [bvi_tmcTheory.compile_prog_def] \\ gvs []
  \\ metis_tac [compile_each_good_code_labels]
QED

Theorem compile_each_keeps_names:
  ∀next xs next' ys.
    compile_each next xs = (next',ys) ∧ MEM x (MAP FST xs) ⇒
    MEM x (MAP FST ys)
Proof
  recInduct bvi_tmcTheory.compile_each_ind
  \\ simp [bvi_tmcTheory.compile_each_def]
  \\ rpt gen_tac \\ strip_tac
  \\ rpt gen_tac
  \\ gvs [CaseEq "option", CaseEq "prod"]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ rw [] \\ gvs []
QED

Theorem compile_prog_keeps_names:
  ∀b next xs next' ys.
    compile_prog b next xs = (next',ys) ∧ MEM x (MAP FST xs) ⇒
    MEM x (MAP FST ys)
Proof
  rw [bvi_tmcTheory.compile_prog_def] \\ gvs []
  \\ metis_tac [compile_each_keeps_names]
QED
