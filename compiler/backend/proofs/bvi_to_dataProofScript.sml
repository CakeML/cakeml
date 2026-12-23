(*
  Correctness proof for bvi_to_data
*)
Theory bvi_to_dataProof
Ancestors
  bvi_to_data bviSem bviProps dataSem dataProps data_simpProof
  data_liveProof data_spaceProof
Libs
  preamble unwindLib

val _ = temp_delsimps ["fromAList_def"]
val _ = hide"tail";

(* value relation *)

Definition code_rel_def:
  code_rel (bvi_code : (num # bvi$exp # metadata) num_map)
           (data_code : (num # dataLang$prog # metadata) num_map) <=>
    wf bvi_code /\ wf data_code /\
    (domain bvi_code = domain data_code) /\
    !n exp arg_count md.
      (lookup n bvi_code = SOME (arg_count,exp,md)) ==>
      (lookup n data_code = SOME (arg_count,compile_exp arg_count exp,md))
End

(* Projection from `dataSem$v` into `bvlSem$v` that basically gets rid of
   timestamp information (note this make the function non-injective)
*)

Definition data_to_bvi_v_def[simp]:
  data_to_bvi_v (Number i)      = bvlSem$Number i
∧ data_to_bvi_v (Word64 w)      = bvlSem$Word64 w
∧ data_to_bvi_v (CodePtr p)     = bvlSem$CodePtr p
∧ data_to_bvi_v (RefPtr b r)    = bvlSem$RefPtr b r
∧ data_to_bvi_v (Block _ tag l) = bvlSem$Block tag (MAP data_to_bvi_v l)
End

(* Projection for Unit constant *)
Theorem data_to_bvi_v_Unit[simp]:
  data_to_bvi_v Unit = Unit
Proof
  rw [data_to_bvi_v_def,Unit_def,bvlSemTheory.Unit_def]
QED

(* Projection for Boolv constant *)
Theorem data_to_bvi_v_Boolv[simp]:
  ∀b. data_to_bvi_v (Boolv b) = (Boolv b)
Proof
  rw [data_to_bvi_v_def,Boolv_def,bvlSemTheory.Boolv_def]
QED

Theorem data_to_bvi_v_b2n[simp]:
  ∀ts b. data_to_bvi_v (Block ts (multiword$b2n b) []) = Boolv b
Proof
  gen_tac \\ Cases \\ EVAL_TAC
QED

(* Projection for references, non-injective for value arrays *)
Definition data_to_bvi_ref_def[simp]:
  data_to_bvi_ref (ValueArray l)   = ValueArray (MAP data_to_bvi_v l)
∧ data_to_bvi_ref (ByteArray b bl) = ByteArray b bl
∧ data_to_bvi_ref (Thunk m v)      = Thunk m (data_to_bvi_v v)
∧ data_to_bvi_ref (MutBlock tg fin ls c rs) =
    MutBlock tg fin (MAP data_to_bvi_v ls) (data_to_bvi_v c) (MAP data_to_bvi_v rs)
End

Theorem do_stack_arch_width[simp,local]:
  (do_stack op args s).arch_width = s.arch_width
Proof
  simp [do_stack_def]
QED

Theorem FUNPOW_dec_clock_arch_width[simp,local]:
  (FUNPOW dataSem$dec_clock n s).arch_width = s.arch_width
Proof
  Induct_on `n` \\ simp [FUNPOW_SUC, dataSemTheory.dec_clock_def]
QED

Theorem push_env_arch_width[simp,local]:
  (push_env env handler s).arch_width = s.arch_width
Proof
  Cases_on `handler` \\ simp [push_env_def]
QED

(* State relation *)
Definition state_rel_def:
  state_rel (s:('c,'ffi) bviSem$state) (t:('c,'ffi) dataSem$state) <=>
    (s.clock = t.clock) /\
    (s.arch_width = t.arch_width) /\
    code_rel s.code t.code /\
    (t.compile_oracle = ((I ## bvi_to_data$compile_prog) o s.compile_oracle)) /\
    (s.compile = (λcfg prog. t.compile cfg (bvi_to_data$compile_prog prog))) /\
    (∀n. FLOOKUP s.refs n  = lookup n (map data_to_bvi_ref t.refs)) /\
    (s.ffi = t.ffi) /\
    (s.global = t.global) /\
    (t.ptr_eq_oracle = s.ptr_eq_oracle)
End

(* semantics lemmas *)

val find_code_def = bvlSemTheory.find_code_def;
val _ = temp_bring_to_front_overload"find_code"{Name="find_code",Thy="bvlSem"};

Theorem find_code_lemma[local]:
  state_rel r t2 ∧
    find_code dest (MAP data_to_bvi_v a) r.code = SOME (args,exp)
    ⇒ ∃args' ss.
       args = MAP data_to_bvi_v args' ∧
       dataSem$find_code dest a t2.code t2.stack_frame_sizes =
         SOME (args',compile_exp (LENGTH args') exp,ss)
Proof
  reverse (Cases_on `dest`) \\ SIMP_TAC std_ss [find_code_def,dataSemTheory.find_code_def]
  \\ FULL_SIMP_TAC (srw_ss()) [state_rel_def,code_rel_def]
  \\ REPEAT STRIP_TAC THEN1
   (Cases_on `lookup x r.code` \\ fs [option_case_eq]
    \\ PairCases_on `x'` \\ fs []
    \\ RES_TAC \\ fs [])
  \\ Cases_on `LAST a` \\  rfs [] \\ fs [data_to_bvi_v_def]
  \\ FULL_SIMP_TAC std_ss []
  \\ Cases_on `lookup n r.code` \\ fs [option_case_eq]
  \\ PairCases_on `x` \\ fs []
  \\ RES_TAC \\ fs []
  \\ `x0 = LENGTH args`
     by (qpat_x_assum `FRONT _ = _` (assume_tac o GSYM) \\ rveq
        \\ Cases_on `a` \\ fs [])
  \\ `?t1 t2. a = SNOC t1 t2` by METIS_TAC [SNOC_CASES]
  \\ FULL_SIMP_TAC std_ss [FRONT_SNOC,LENGTH_SNOC,ADD1,MAP_SNOC]
QED

Theorem optimise_correct:
   !c s. FST (evaluate (c,s)) <> SOME (Rerr(Rabort Rtype_error)) /\
         FST (evaluate (c,s)) <> NONE /\
         (!k vs. FST (evaluate (c,s)) <> SOME (Rerr(Rraise (ExitTo k vs)))) ==>
         ∃safe peak smx ls.
           evaluate (optimise c,s) = (I ## λx. x with <| locals_size := ls;
                                                         safe_for_space := safe;
                                                         peak_heap_length := peak;
                                                         stack_max := smx |>)
                                        (evaluate (c,s))
Proof
  fs[optimise_def] \\ REPEAT STRIP_TAC \\ Cases_on `evaluate (c,s)` \\ fs[]
  \\ qspecl_then [`c`,`s`] ASSUME_TAC data_liveProofTheory.compile_correct   \\ rfs []
  \\ qspecl_then [`FST (compile c [] LN)`,`s`] (ASSUME_TAC o GSYM) simp_correct \\ rfs []
  \\ pop_assum (ASSUME_TAC o GSYM)
  \\ qspecl_then [`simp (FST (compile c [] LN)) Skip`,`s`] ASSUME_TAC data_spaceProofTheory.compile_correct
  \\ rfs [] \\ MAP_EVERY qexists_tac [`safe'`,`peak'`,`smx`,`ls`] \\ rw [state_component_equality]
QED

Theorem compile_RANGE[local]:
  !n env tail live js xs ys vs k.
    compile n env tail live js xs = (ys,vs,k) ==> EVERY (\v. v < k) vs
Proof
  HO_MATCH_MP_TAC compile_ind \\ REPEAT STRIP_TAC
  \\ fs [compile_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ gvs [AllCaseEqs()]
  \\ imp_res_tac compile_SING_IMP \\ gvs []
  \\ imp_res_tac compile_LESS_EQ \\ fs []
  \\ fs [EVERY_MEM] \\ rw [] \\ res_tac \\ fs []
QED

Overload isException = ``λx. ∃v. x = Rerr(Rraise (Exn v))``
Overload isJump = ``λx. ∃k vs. x = Rerr(Rraise (Jump k vs))``
Overload isReturn = ``λx. ∃vs. x = Rerr(Rraise (Ret vs))``
Overload isResult = ``λx. ∃v. x = Rval v``

val stack_case_eq_thm = TypeBase.case_eq_of ``:stack``;

val RW = REWRITE_RULE;

Theorem compile_part_thm[local]:
  compile_part = λ(x,y). (x, (λ(a,b,md). (a, compile_exp a b, md)) y)
Proof
  simp[FUN_EQ_THM,FORALL_PROD,compile_part_def]
QED

(* Projection for results, injective upto `dataSem$v` *)
Definition data_to_bvi_result_def[simp]:
  data_to_bvi_result (Rval vs) = Rval (MAP data_to_bvi_v vs)
∧ data_to_bvi_result (Rerr (Rraise (Exn v))) =
    Rerr (Rraise (Exn (data_to_bvi_v v)))
∧ data_to_bvi_result (Rerr (Rraise (ExitTo k vs))) =
    Rerr (Rraise (Jump k (MAP data_to_bvi_v vs)))
∧ data_to_bvi_result (Rerr (Rabort err)) = Rerr (Rabort err)
End

(* All the `dataSem$v` values project to `bvlSem$Boolv b` satisfy `isBool` *)
Theorem isBool_eq:
  ∀z b. isBool b z ⇔ (Boolv b = data_to_bvi_v z)
Proof
  rw [] \\ EQ_TAC
  \\ Cases_on `z`
  \\ fs [isBool_def,data_to_bvi_v_def,bvlSemTheory.Boolv_def]
  \\ Cases_on `l`
  \\ fs [isBool_def,data_to_bvi_v_def,bvlSemTheory.Boolv_def]
QED

(* Lifting `data_to_bvi_v` projection to work over `bvlSem$v list` *)
Theorem v_to_list_eq[simp]:
  ∀x. v_to_list (data_to_bvi_v x) = OPTION_MAP (MAP data_to_bvi_v) (v_to_list x)
Proof
  ho_match_mp_tac v_to_list_ind
  \\ rw [bvlSemTheory.v_to_list_def, v_to_list_def, data_to_bvi_v_def]
  \\ cases_on `v_to_list x` \\ rw []
QED

Theorem smallnum_witness_length_eq[local]:
  state_rel r t ==>
  bvlSem$smallnum_witness_length r.refs (data_to_bvi_v v) =
  dataSem$smallnum_witness_length t.refs v
Proof
  strip_tac
  \\ Cases_on `v`
  \\ gvs [bvlSemTheory.smallnum_witness_length_def,
          dataSemTheory.smallnum_witness_length_def,
          state_rel_def, lookup_map]
  >~ [`v_to_list (Block ts _ xs)`] >- (
    rw []
    \\ qspec_then `Block ts 0 xs` mp_tac v_to_list_eq
    \\ rewrite_tac [data_to_bvi_v_def] \\ strip_tac \\ simp []
    \\ Cases_on `v_to_list (Block ts 0 xs)` \\ simp [])
  \\ qmatch_goalsub_rename_tac `lookup ptr t.refs`
  \\ Cases_on `lookup ptr t.refs`
  \\ simp []
  \\ rename1 `data_to_bvi_ref cell`
  \\ Cases_on `cell`
  \\ simp []
QED

(* Special bijection for `data_to_bvi_v` with `dataSem$Number` + `MAP` *)
Theorem data_to_bvi_number_eq:
  ∀ns.
    MAP data_to_bvi_v (MAP (Number ∘ $& ∘ w2n) ns) =
    MAP (Number ∘ $& ∘ w2n) ns
Proof
  Induct \\ rw[data_to_bvi_v_def]
QED

(* Special bijection for `data_to_bvi_v` with `dataSem$Word64` + `MAP` *)
Theorem data_to_bvi_word_eq:
  ∀ns.
    MAP data_to_bvi_v (MAP Word64 ns) =
    MAP Word64 ns
Proof
  Induct \\ rw[data_to_bvi_v_def]
QED

(* Bijection of `data_to_bvi_v (Number n)` over multiple maps *)
Theorem MAP_data_to_bvi_Number:
  ∀xs ws. MAP data_to_bvi_v (MAP Number xs) = MAP data_to_bvi_v ws ⇔ (MAP Number xs) = ws
Proof
  Induct  \\ Cases_on `ws` \\ fs []
  \\ rw [data_to_bvi_v_def]
  \\ Cases_on `h`  \\ fs [data_to_bvi_v_def]
  \\ metis_tac []
QED

(* Bijection of `data_to_bvi_v (Word64 n)` over multiple maps *)
Theorem MAP_data_to_bvi_Word64:
  ∀xs ws. MAP data_to_bvi_v (MAP Word64 xs) = MAP data_to_bvi_v ws ⇔ (MAP Word64 xs) = ws
Proof
  Induct  \\ Cases_on `ws` \\ fs []
  \\ rw [data_to_bvi_v_def]
  \\ Cases_on `h`  \\ fs [data_to_bvi_v_def]
  \\ metis_tac []
QED

(* `v_to_mlstring` agrees on refs related by `data_to_bvi_ref` *)
Theorem v_to_mlstring_eq:
  (∀n. FLOOKUP refs n = lookup n (map data_to_bvi_ref t_refs)) ⇒
  ∀x. bvlSem$v_to_mlstring refs (data_to_bvi_v x) = v_to_mlstring t_refs x
Proof
  strip_tac \\ Cases
  \\ simp [bvlSemTheory.v_to_mlstring_def, v_to_mlstring_def, lookup_map]
  \\ Cases_on `lookup n t_refs` \\ simp []
  \\ rename1 `data_to_bvi_ref r`
  \\ Cases_on `r` \\ simp []
QED

(* `data_to_bvi_v_def` is idempotent over `v_to_words` *)
Theorem v_to_words_eq[simp]:
  ∀x. v_to_words (data_to_bvi_v x) = v_to_words x
Proof
  rw [ v_to_list_eq, bvlSemTheory.v_to_words_def
     , v_to_words_def
     , GSYM data_to_bvi_word_eq
     , MAP_data_to_bvi_Word64,MAP_o]
QED

(* isBool simplifications *)
Theorem isBool_simps:
  (∀b z. isBool T (z:v) ⇒ ¬isBool F z) ∧
  (∀b z. isBool F (z:v) ⇒ ¬isBool T z)
Proof
  rw []
  \\ Cases_on `z`
  \\ fs [isBool_def,data_to_bvi_v_def,bvlSemTheory.Boolv_def]
  \\ Cases_on `l`
  \\ fs [isBool_def,data_to_bvi_v_def
        , bvlSemTheory.Boolv_def
        , backend_commonTheory.bool_to_tag_def
        , backend_commonTheory.true_tag_def
        , backend_commonTheory.false_tag_def
        ]
QED

val [isBool_T_F, isBool_F_T] = zip ["isBool_T_F", "isBool_F_T"]
                                   (CONJUNCTS isBool_simps) |> map save_thm;

(* A variable correspondece (`var_corr`) over projecte values in `t2`
   implies all values in `a` are projections of values in `t2`
 *)
Theorem get_vars_lift_thm:
  ∀vs a t2.
    var_corr a vs (map data_to_bvi_v t2)
    ⇒ ∃z. get_vars vs t2 = SOME z ∧ a = (MAP data_to_bvi_v z)
Proof
  Induct
  \\ Cases_on `a`
  \\ fs [var_corr_def,get_vars_def,lookup_map,get_var_def]
  \\ rw []
  \\ RES_TAC
  \\ rw [var_corr_def,get_vars_def,lookup_map,get_var_def]
QED

Theorem var_corr_inter:
  ∀t p vs z. var_corr z vs (inter p t) ⇒ var_corr z vs p
Proof
  fs [var_corr_def]
  \\ ntac 2 strip_tac
  \\ ho_match_mp_tac LIST_REL_ind
  \\ rw []
  \\ fs [get_var_def]
  \\ fs [lookup_inter_alt]
QED

Theorem get_vars_mk_wf[simp]:
  ∀vs t z. get_vars vs (mk_wf t) = SOME z <=> get_vars vs t = SOME z
Proof
  Induct
  \\ rw [get_vars_def,get_var_def]
  \\ Cases_on `lookup h t` \\ fs []
  \\ Cases_on `get_vars vs (mk_wf t)` \\ fs []
  \\ Cases_on `get_vars vs t` \\ fs[]
  \\ RES_TAC \\ fs[]
QED

Theorem get_vars_inter:
  ∀vs p t z. get_vars vs  (inter p t) = SOME z ⇒ get_vars vs  p = SOME z
Proof
  Induct
  \\ rw [get_vars_def]
  \\ fs [get_var_def,lookup_inter_alt]
  \\ Cases_on `h ∈ domain t` \\ fs []
  \\ Cases_on `lookup h p`   \\ fs []
  \\ Cases_on `get_vars vs (inter p t)` \\ fs []
  \\ RES_TAC
  \\ qpat_x_assum `_::_ = _` (ASSUME_TAC o GSYM)
  \\ fs []
QED

(* `data_to_bvi_v` preserves `var_corr` *)
Theorem var_corr_map:
  ∀p f vs z. var_corr z vs p ⇒ var_corr (MAP f z) vs (map f p)
Proof
  fs [var_corr_def,LIST_REL_MAP2,get_var_def]
  \\ ntac 2 strip_tac
  \\ ho_match_mp_tac LIST_REL_ind
  \\ fs [lookup_map]
QED

(* Construction of the pre-image of `data_to_bvi_v`,
   wich in all cases except `Block` is bijective
 *)
Theorem data_to_bvi_v_eq[simp]:
   (∀v n i.   data_to_bvi_v v = Number i <=> v = Number i)  ∧
   (∀v n w.   data_to_bvi_v v = Word64 w <=> v = Word64 w)  ∧
   (∀v n p.   data_to_bvi_v v = CodePtr p <=> v = CodePtr p) ∧
   (∀v n r b. data_to_bvi_v v = RefPtr b r <=> v = RefPtr b r)  ∧
   (∀v n l.   data_to_bvi_v v = Block n l
     <=> ∃ts l'. v = Block ts n l' ∧ l = MAP data_to_bvi_v l')
Proof
  rw [] \\ Cases_on `v` \\ fs [data_to_bvi_v_def] \\ METIS_TAC []
QED
(*flip LHS equalities*)
Theorem data_to_bvi_v_eq'[simp] =
(CONV_RULE (DEPTH_FORALL_CONV (EVERY_CONJ_CONV
(DEPTH_FORALL_CONV (LHS_CONV (SYM_CONV))))) data_to_bvi_v_eq)

val [ data_to_bvi_eq_Number,  data_to_bvi_eq_Word64
    , data_to_bvi_eq_CodePtr, data_to_bvi_eq_RefPtr
    , data_to_bvi_eq_Block] =
      zip [ "data_to_bvi_eq_Number",  "data_to_bvi_eq_Word64"
          , "data_to_bvi_eq_CodePtr", "data_to_bvi_eq_RefPtr"
          , "data_to_bvi_eq_Block"]
          (CONJUNCTS data_to_bvi_v_eq)  |> map save_thm;

Theorem data_to_bvi_ref_eq[simp]:
  (∀v fl ds. data_to_bvi_ref v = ByteArray fl ds <=> v = ByteArray fl ds) ∧
  (∀v l.     data_to_bvi_ref v = ValueArray l
    <=> ∃l'. v = ValueArray l' ∧ l = MAP data_to_bvi_v l') ∧
  (∀v m w.   data_to_bvi_ref v = Thunk m w
    <=> ∃w'. v = Thunk m w' ∧ w = data_to_bvi_v w') ∧
  (∀v tg fin ls c rs. data_to_bvi_ref v = MutBlock tg fin ls c rs
    <=> ∃ls' c' rs'. v = MutBlock tg fin ls' c' rs' ∧
                     ls = MAP data_to_bvi_v ls' ∧ c = data_to_bvi_v c' ∧
                     rs = MAP data_to_bvi_v rs')
Proof
  rw [] \\ Cases_on `v` \\ fs [data_to_bvi_ref_def] \\ METIS_TAC []
QED

Theorem data_to_bvi_ref_eq'[simp] =
(CONV_RULE (DEPTH_FORALL_CONV (EVERY_CONJ_CONV
(DEPTH_FORALL_CONV (LHS_CONV (SYM_CONV))))) data_to_bvi_ref_eq)

val [data_to_bvi_eq_ByteArray, data_to_bvi_eq_ValueArray,
     data_to_bvi_eq_Thunk, data_to_bvi_eq_MutBlock] =
  zip ["data_to_bvi_eq_ByteArray", "data_to_bvi_eq_ValueArray",
       "data_to_bvi_eq_Thunk", "data_to_bvi_eq_MutBlock"]
      (CONJUNCTS data_to_bvi_ref_eq)  |> map save_thm;

(* Construction of the pre-image of `data_to_bvi_result` *)
Theorem data_to_bvi_result_eq[simp]:
   ∀x v. data_to_bvi_result x = Rerr (Rraise v)
    <=> (∃z. x = Rerr (Rraise (Exn z)) ∧ Exn (data_to_bvi_v z) = v) ∨
        (∃k vs. x = Rerr (Rraise (ExitTo k vs)) ∧
                Jump k (MAP data_to_bvi_v vs) = v)
Proof
  Cases_on `x` \\ fs [data_to_bvi_result_def]
  \\ Cases_on `e` \\ fs [data_to_bvi_result_def]
  \\ rename1 `Rraise e` \\ Cases_on `e` \\ fs [data_to_bvi_result_def]
  \\ rw[EQ_IMP_THM]
QED

Theorem data_to_bvi_result_Rerr_eq[local,simp]:
  data_to_bvi_result (Rerr e) <> Rval v /\
  (data_to_bvi_result (Rerr e) = Rerr (Rabort a) <=> e = Rabort a)
Proof
  Cases_on `e` \\ fs [data_to_bvi_result_def]
  \\ rename1 `Rraise r` \\ Cases_on `r` \\ fs [data_to_bvi_result_def]
QED

Theorem data_to_bvi_v_list_to_v_Nil:
  ∀z ts.
  data_to_bvi_v (list_to_v ts Block_nil z) =
  list_to_v (MAP data_to_bvi_v z)
Proof
  Induct \\ rw [list_to_v_def,bvlSemTheory.list_to_v_def,data_to_bvi_v_def]
QED

(* `data_to_bvi_v` preserves `do_cmp` *)
Theorem data_to_bvi_do_cmp:
   (∀t v1 v2 r.
     (∀n. FLOOKUP r n = lookup n (map data_to_bvi_ref t))
     ⇒ do_cmp r (data_to_bvi_v v1) (data_to_bvi_v v2) =
       do_cmp t v1 v2) ∧
   (∀t l1 l2 r.
     (∀n. FLOOKUP r n = lookup n (map data_to_bvi_ref t))
     ⇒ do_cmp_list r (MAP data_to_bvi_v l1) (MAP data_to_bvi_v l2) =
       do_cmp_list t l1 l2)
Proof
  ho_match_mp_tac dataSemTheory.do_cmp_ind \\ rpt strip_tac
  \\ gvs [data_to_bvi_v_def, Excl "do_cmp_def"]
  >~ [‘dataSem$do_cmp _ (RefPtr _ _) (RefPtr _ _)’] >- (
    simp [Once do_cmp_def, Once bvlSemTheory.do_cmp_def, lookup_map]
    \\ rpt (TOP_CASE_TAC \\ gvs [data_to_bvi_ref_def]))
  >~ [‘dataSem$do_cmp _ (Block _ _ _) (Block _ _ _)’] >- (
    pure_rewrite_tac [do_cmp_def, bvlSemTheory.do_cmp_def]
    \\ full_simp_tac bool_ss
         [isClos_def, bvlSemTheory.isClos_def, LENGTH_MAP, GSYM NULL_EQ, NULL_LENGTH]
    \\ rpt (IF_CASES_TAC \\ full_simp_tac bool_ss [])
    \\ first_x_assum irule \\ gvs [Excl "do_cmp_def"])
  >~ [‘dataSem$do_cmp_list _ (_::_) (_::_)’] >- (
    qmatch_goalsub_rename_tac
      ‘dataSem$do_cmp_list t (left_head::left_tail) (right_head::right_tail)’
    \\ qpat_x_assum ‘∀refs. _ ⇒ bvlSem$do_cmp _ _ _ = _’ drule_all
    \\ strip_tac
    \\ pure_rewrite_tac
         [do_cmp_def |> CONJUNCT2, bvlSemTheory.do_cmp_def |> CONJUNCT2]
    \\ namedCases_on ‘dataSem$do_cmp t left_head right_head’ ["head_cmp", ""]
    \\ gvs [Excl "do_cmp_def"]
    \\ IF_CASES_TAC \\ gvs [Excl "do_cmp_def"])
  \\ simp [dataSemTheory.do_cmp_def]
QED

Theorem data_to_bvi_v_list_to_v_APPEND:
  ∀l vl v ts.
   v_to_list v = SOME vl
   ⇒  data_to_bvi_v (list_to_v ts v l) =
  data_to_bvi_v (list_to_v ts Block_nil (l++vl))
Proof
  Induct
  >- (Induct
     \\ rw [v_to_list_SOME_NIL_IFF,list_to_v_def]
     \\ rw [data_to_bvi_v_def]
     \\ drule v_to_list_SOME_CONS_IMP \\ strip_tac
     \\ fs [] \\ rveq \\ fs [data_to_bvi_v_def,v_to_list_def]
     \\ first_x_assum drule \\ rw [list_to_v_def])
  \\ rw [list_to_v_def,data_to_bvi_v_def]
QED

(*
Theorem data_to_bvi_v_list_to_v_EQ_TS:
  ∀vl v ts1 ts2.
   data_to_bvi_v (list_to_v ts1 v vl) = data_to_bvi_v (list_to_v ts2 v vl)
Proof
  Induct \\ rw [list_to_v_def,data_to_bvi_v_def]
QED
*)

Theorem refs_rel_LEAST_eq[local]:
   ∀s1 s2.
    (∀n. FLOOKUP s1 n = lookup n (map data_to_bvi_ref s2))
    ⇒ (LEAST ptr. ptr ∉ FDOM s1) = LEAST ptr. ptr ∉ domain s2
Proof
  rw []
  \\ `∀x. (x ∈ FDOM s1) = (x ∈ domain s2)`
     by (rw [] \\ EQ_TAC \\ rw [FDOM_FLOOKUP,domain_lookup,lookup_map])
  \\ rw []
QED

Theorem do_build_thm:
  ∀parts m1 m2 k ts r t q rs.
    do_build m1 k parts r = (q,rs) ∧
    (∀n. FLOOKUP r n = OPTION_MAP data_to_bvi_ref (lookup n t)) ∧
    (∀n. m1 n = data_to_bvi_v (m2 n)) ⇒
    ∃pres s1 ts1.
      do_build m2 k parts t ts = (pres,s1,ts1) ∧
      q = data_to_bvi_v pres ∧
      ∀n. FLOOKUP rs n = OPTION_MAP data_to_bvi_ref (lookup n s1)
Proof
  Induct
  \\ fs [dataSemTheory.do_build_def,bvlSemTheory.do_build_def]
  \\ rw [] \\ rpt (pairarg_tac \\ gvs [])
  \\ last_x_assum irule
  \\ last_x_assum $ irule_at (Pos last)
  \\ Cases_on ‘h’
  \\ gvs [dataSemTheory.do_part_def,bvlSemTheory.do_part_def]
  \\ gvs [AllCaseEqs()]
  \\ rw [APPLY_UPDATE_THM,data_to_bvi_v_def]
  \\ rw [APPLY_UPDATE_THM,data_to_bvi_v_def]
  \\ fs [MAP_MAP_o,MAP_EQ_f]
  \\ rw [FLOOKUP_UPDATE,data_to_bvi_ref_def,lookup_insert]
  \\ ‘FDOM r = sptree$domain t’ by
   (rw [EXTENSION]
    \\ last_x_assum (qspec_then ‘x’ mp_tac)
    \\ fs [domain_lookup,FLOOKUP_DEF]
    \\ Cases_on ‘lookup x t’ \\ fs [])
  \\ fs [MAP_MAP_o,MAP_EQ_f]
  \\ rw [FLOOKUP_UPDATE,data_to_bvi_ref_def,lookup_insert]
QED

Theorem data_to_bvi_v_Boolv_IMP[local]:
  data_to_bvi_v x0 = Boolv b ⇒  dest_Boolv x0 = SOME b
Proof
  rw [bvlSemTheory.Boolv_def,dataSemTheory.dest_Boolv_def]
  \\ Cases_on ‘b’ \\ simp [] \\ EVAL_TAC
QED

(* bviSem$finalise_cons is simulated by dataSem$finalise_cons: the extra
   time stamps taken by the dataLang version are invisible to the projection *)
Theorem data_to_bvi_finalise_cons:
  ∀v refs ts brefs bv brefs'.
    (∀n. FLOOKUP brefs n = OPTION_MAP data_to_bvi_ref (lookup n refs)) ∧
    bviSem$finalise_cons (data_to_bvi_v v) brefs = SOME (bv,brefs')
    ⇒ ∃pv refs' ts'.
        dataSem$finalise_cons v refs ts = SOME (pv,refs',ts') ∧
        bv = data_to_bvi_v pv ∧
        ∀n. FLOOKUP brefs' n = OPTION_MAP data_to_bvi_ref (lookup n refs')
Proof
  ho_match_mp_tac dataSemTheory.finalise_cons_ind \\ rpt strip_tac
  \\ gvs [Once dataSemTheory.finalise_cons_def,
          Once bviSemTheory.finalise_cons_def, ETA_AX]
  \\ Cases_on `lookup ptr refs` \\ gvs []
  \\ Cases_on `x` \\ gvs []
  \\ gvs [AllCaseEqs()]
  \\ last_x_assum (qspec_then `brefs \\ ptr` mp_tac)
  \\ simp [DOMSUB_FLOOKUP_THM, lookup_delete]
  \\ impl_tac >- rw []
  \\ strip_tac \\ gvs []
  \\ rw [FLOOKUP_UPDATE, lookup_insert]
QED

fun cases_on_op q = Cases_on q
  >>> TRY_LT (SELECT_LT_THEN (Q.RENAME_TAC [‘BlockOp b_’]) (Cases_on `b_`))
  >>> TRY_LT (SELECT_LT_THEN (Q.RENAME_TAC [‘GlobOp g_’]) (Cases_on `g_`))
  >>> TRY_LT (SELECT_LT_THEN (Q.RENAME_TAC [‘MemOp m_’]) (Cases_on `m_`));

Theorem data_to_bvi_do_app:
  ∀op t r z res s1.
    op ≠ Install ∧
    op ≠ IntOp Greater ∧
    op ≠ IntOp GreaterEq ∧
    op ≠ WordOp (WordTest W8 (Compare Gt)) ∧
    op ≠ WordOp (WordTest W8 (Compare Geq)) ∧
    op ≠ MemOp (CopyByte F) ∧
    op ≠ ThunkOp ForceThunk ∧
    state_rel r t ∧
    do_app op (MAP data_to_bvi_v z) r = Rval (res,s1)
    ⇒ ∃s2 pres.
       do_app_aux op z t = Rval (pres,s2) ∧
       res = data_to_bvi_v pres ∧
       state_rel s1 s2
Proof
  strip_tac
  \\ Cases_on `op = MemOp (CopyByte T)`
  >- (
    rpt gen_tac \\ strip_tac
    \\ gvs [bviSemTheory.do_app_def,bviSemTheory.do_app_aux_def,
            bvlSemTheory.do_app_def,AllCaseEqs (),MAP_EQ_CONS,SWAP_REVERSE_SYM]
    \\ rename1 `copy_array (source_bytes,source_offset) copy_len NONE = SOME copied_bytes`
    \\ qmatch_asmsub_rename_tac
         `FLOOKUP r.refs source_ptr = SOME (ByteArray source_flag source_bytes)`
    \\ fs [state_rel_def]
    \\ drule_then assume_tac refs_rel_LEAST_eq
    \\ `lookup source_ptr t.refs = SOME (ByteArray source_flag source_bytes)` by (
      qpat_x_assum `∀n. FLOOKUP r.refs n = _` (qspec_then `source_ptr` mp_tac)
      \\ simp [lookup_map,AllCaseEqs ()])
    \\ simp [do_app_aux_def,bvl_to_bvi_def,bvi_to_bvl_def,
             FLOOKUP_UPDATE,lookup_map,map_insert,lookup_insert]
    \\ rw [])
  \\ `(∀b. op ≠ MemOp (CopyByte b)) ⇔ op ≠ MemOp (CopyByte F)` by (
    eq_tac
    >- (disch_then (qspec_then `F` ACCEPT_TAC))
    \\ strip_tac
    \\ Cases
    \\ simp [])
  \\ pop_assum (once_rewrite_tac o single o GSYM)
  \\ qpat_x_assum `op ≠ MemOp (CopyByte T)` kall_tac
  \\ ‘∃this_is_case. this_is_case op’ by (qexists_tac ‘K T’ \\ fs [])
  \\ cases_on_op `op`
  >~ [`do_app (MemOp (CopyWord _))`] >- (
    rename1 `CopyWord copy_new`
    \\ Cases_on `copy_new`
    \\ fs [oneline bviSemTheory.do_app_def,
            oneline bviSemTheory.do_app_aux_def, bvlSemTheory.do_app_def]
    \\ rw [AllCaseEqs()]
    \\ gvs [NULL_EQ_NIL, MAP_EQ_CONS, data_to_bvi_v_eq]
    \\ rfs [state_rel_def, bvi_to_bvl_def, bvl_to_bvi_def]
    \\ gvs [lookup_map, AllCaseEqs()]
    \\ gvs [do_app_aux_def, semanticPrimitivesTheory.copy_array_def,
            MAP_TAKE, MAP_DROP, AllCaseEqs()]
    \\ rw [FLOOKUP_UPDATE, lookup_insert, MAP_TAKE, MAP_DROP]
    \\ Cases_on `t.tstamps`
    \\ fsrw_tac [DNF_ss] [with_fresh_ts_def, MAP_TAKE, MAP_DROP]
    \\ tautLib.TAUT_TAC)
  >~ [`do_app (BlockOp (BoolTest test))`]
  >- (fs[oneline bviSemTheory.do_app_def,
      oneline bviSemTheory.do_app_aux_def,
      bvlSemTheory.do_app_def,
      oneline bvlSemTheory.do_word_app_def] >>
      rw[AllCaseEqs()] >>
      gvs[NULL_EQ_NIL,MAP_EQ_CONS]>>
      simp[do_app_aux_def,do_word_app_def,bvl_to_bvi_id] >>
      imp_res_tac data_to_bvi_v_Boolv_IMP >> fs [])
  >~ [`do_app (BlockOp BoolNot)`]
  >- (fs[oneline bviSemTheory.do_app_def,
      oneline bviSemTheory.do_app_aux_def,
      bvlSemTheory.do_app_def,
      oneline bvlSemTheory.do_word_app_def] >>
      rw[AllCaseEqs()] >>
      gvs[NULL_EQ_NIL,MAP_EQ_CONS]>>
      simp[do_app_aux_def,do_word_app_def,bvl_to_bvi_id] >>
      imp_res_tac data_to_bvi_v_Boolv_IMP >> fs [])
  >~ [`do_app (IntOp _)`] >- (
    rename1 `IntOp intop`
    \\ Cases_on `intop`
    \\ fs [oneline bviSemTheory.do_app_def,
           oneline bviSemTheory.do_app_aux_def,
           bvlSemTheory.do_app_def,
           oneline bvlSemTheory.do_int_app_def]
    \\ rw [AllCaseEqs()]
    \\ `r.arch_width = t.arch_width` by fs [state_rel_def]
    \\ gvs [NULL_EQ_NIL, MAP_EQ_CONS]
    \\ simp [do_app_aux_def, do_int_app_def, bvl_to_bvi_id]
    \\ drule smallnum_witness_length_eq
    \\ strip_tac
    \\ gvs [])
  >~ [`do_app (WordOp _)`] >- (
    fs [oneline bviSemTheory.do_app_def,
        oneline bviSemTheory.do_app_aux_def,
        bvlSemTheory.do_app_def,
        oneline bvlSemTheory.do_word_app_def]
    \\ rw [AllCaseEqs()]
    \\ gvs [NULL_EQ_NIL,MAP_EQ_CONS]
    \\ simp [do_app_aux_def,do_word_app_def,bvl_to_bvi_id]
    \\ rename1 `Compare comparison`
    \\ Cases_on `comparison` \\ gvs [])
  >~ [`do_app (MemOp XorByte)`]
  >- (fs[oneline bviSemTheory.do_app_def,
      oneline bviSemTheory.do_app_aux_def,
      bvlSemTheory.do_app_def,
      oneline bvlSemTheory.do_word_app_def] >>
      rw[AllCaseEqs()] >>
      gvs[NULL_EQ_NIL,MAP_EQ_CONS]>>
      simp[do_app_aux_def,do_word_app_def,bvl_to_bvi_id] >>
      rw[AllCaseEqs(),PULL_EXISTS] >>
      pop_assum $ irule_at Any >>
      gvs [state_rel_def] >>
      fs[bvi_to_bvl_def,bvl_to_bvi_def,lookup_map,lookup_insert,FLOOKUP_SIMP] >>
      rw [])
  >~ [`do_app (MemOp (MutCons _ _))`]
  >- (rw [bviSemTheory.do_app_def, bviSemTheory.do_app_aux_def, do_app_aux_def]
      \\ gvs [AllCaseEqs()]
      \\ gvs [state_rel_def, check_lim_def]
      \\ imp_res_tac refs_rel_LEAST_eq \\ gvs []
      \\ rw [FLOOKUP_UPDATE, lookup_map, lookup_insert, MAP_TAKE, MAP_DROP]
      \\ gvs [EL_MAP])
  >~ [`do_app (MemOp UpdateCons)`]
  >- (rw [bviSemTheory.do_app_def, bviSemTheory.do_app_aux_def, do_app_aux_def]
      \\ gvs [AllCaseEqs(), MAP_EQ_CONS, bvlSemTheory.do_app_def]
      \\ gvs [state_rel_def, lookup_map, AllCaseEqs()]
      \\ rw [FLOOKUP_UPDATE, lookup_insert, lookup_map])
  >~ [`do_app (MemOp FinaliseCons)`]
  >- (rw [bviSemTheory.do_app_def, bviSemTheory.do_app_aux_def, do_app_aux_def]
      \\ gvs [AllCaseEqs(), MAP_EQ_CONS, bvlSemTheory.do_app_def]
      \\ gvs [state_rel_def, lookup_map]
      \\ drule_all data_to_bvi_finalise_cons
      \\ disch_then (qspec_then `t.tstamps` strip_assume_tac)
      \\ gvs [])
  \\ ntac 2 (fs [ do_app_aux_def
                , bvlSemTheory.do_app_def
                , bviSemTheory.do_app_def
                , bviSemTheory.do_app_aux_def
                , ffiTheory.call_FFI_def
                , with_fresh_ts_def
                , do_install_def
                , check_lim_def
                , dataLangTheory.op_space_reset_def
                , consume_space_def])
  \\ rpt gen_tac \\ rpt (disch_then strip_assume_tac)
  \\ gvs[AllCaseEqs(),MAP_EQ_CONS,bvl_to_bvi_id]
  \\ fs[bvi_to_bvl_def,bvl_to_bvi_def]
  (*Needs to be rfs (not gvs or rgs or fs) or
  stuff get fliped badly*)
  \\ rfs[state_rel_def]
  \\ drule_then assume_tac refs_rel_LEAST_eq
  \\ gvs[FLOOKUP_UPDATE,lookup_map,lookup_insert]
  >~ [‘this_is_case (BlockOp Equal)’] >- (
    fsrw_tac [DNF_ss] []
    \\ drule_then assume_tac
         (data_to_bvi_do_cmp |> SIMP_RULE std_ss [lookup_map] |> CONJUNCT1)
    \\ fs [])
  >~ [‘this_is_case (BlockOp PolyCompare)’] >- (
    drule_then assume_tac
      (data_to_bvi_do_cmp |> SIMP_RULE std_ss [lookup_map] |> CONJUNCT1)
    \\ fs [])
  >~ [‘this_is_case (BlockOp PtrEqual)’] >- (
    fsrw_tac [DNF_ss] []
    \\ drule_then assume_tac
         (data_to_bvi_do_cmp |> SIMP_RULE std_ss [lookup_map] |> CONJUNCT1)
    \\ fs [])
  >-(rename1 `MemOp Ref` >> rw[])
  >-(rename1 `MemOp Update` >> rw[] >> fs[LUPDATE_MAP])
  >-(rename1 `MemOp El` >> rw[] >> fs[EL_MAP])
  >-(rename1 `MemOp El` >> rw[] >> DEP_REWRITE_TAC[EL_MAP]
     >> fs[] >>intLib.ARITH_TAC)
  >-(rename1 `MemOp (RefByte _)` >> rw[])
  >-(rename1 `MemOp (RefArray)` >> rw[])
  >-(rename1 `MemOp (UpdateByte)` >> rw[])
  >-(rename1 `MemOp UpdateBit` >>
     imp_res_tac data_to_bvi_v_Boolv_IMP >> gvs [] >> rw [lookup_insert])
  >-(rename1 `MemOp UpdateBit` >>
     imp_res_tac data_to_bvi_v_Boolv_IMP >> gvs [] >> rw [lookup_insert])
  >-(rename1 `GlobOp (Global _)` >> rw[] >> fs[EL_MAP])
  >-(rename1 `GlobOp (SetGlobal _)` >> rw[] >> fs[LUPDATE_MAP])
  >-(rename1 `BlockOp (Cons _)` >> fsrw_tac[DNF_ss][] >>
     Cases_on `z = []` >> fs[] >>
     Cases_on `t.tstamps` >> fs[])
  >-(rename1 `BlockOp (ElemAt _)` >> fs[EL_MAP])
  >-(rename1 `BlockOp (ElemAt _)` >> fs[EL_MAP])
  >-(rename1 `BlockOp (ConsExtend _)` >> fsrw_tac[DNF_ss][] >>
     fs[MAP_TAKE,MAP_DROP] >>
     Cases_on `t.tstamps` >> fs[])
  >-(rename1 `BlockOp (FromList _)` >> fsrw_tac[DNF_ss,CONJ_ss][] >>
     Cases_on `z` >> fs[] >>
     Cases_on `t.tstamps` >> fs[])
  >-(rename1 `BlockOp (ListAppend)` >> fsrw_tac[DNF_ss][] >>
     drule_then (assume_tac) data_to_bvi_v_list_to_v_APPEND >>
     simp[data_to_bvi_v_list_to_v_Nil] >>
     Cases_on `t.tstamps` >> fs[])
  >- (rename1 ‘Build parts’
     \\ ‘domain t.code = domain r.code’ by fs [code_rel_def]
     \\ pairarg_tac \\ gvs [PULL_EXISTS]
     \\ fs [dataSemTheory.do_build_const_def,bvlSemTheory.do_build_const_def]
     \\ irule do_build_thm
     \\ pop_assum $ irule_at Any \\ fs [data_to_bvi_v_def])
  >- (rename1 `Label` \\ rfs [code_rel_def])
  >- (rename1 `FFI` \\ rw[])
  >- (rename1 `FFI «»` \\ rw[])
  >~ [`ThunkOp (AllocThunk t)`]
  >- (rw [data_to_bvi_ref_def]
      \\ gvs [bvlSemTheory.bad_thunk_update_def, bad_thunk_update_def] \\ rw []
      \\ gvs [oneline bvlSemTheory.dest_thunk_def, oneline dest_thunk_def,
              AllCaseEqs()])
  >~ [`ThunkOp (UpdateThunk t)`]
  >- (rw [data_to_bvi_ref_def]
      \\ gvs [bvlSemTheory.bad_thunk_update_def, bad_thunk_update_def] \\ rw []
      \\ gvs [oneline bvlSemTheory.dest_thunk_def, oneline dest_thunk_def,
              AllCaseEqs()])
QED

Theorem state_rel_peak_safe:
  ∀s s' safe peak ls smx.
    state_rel s s' =
      state_rel s (s' with <| locals_size := ls;
                              safe_for_space := safe;
                              peak_heap_length := peak;
                              stack_max := smx |>)
Proof
  rw [state_rel_def]
QED

Theorem jump_exc_peak_safe:
  ∀s t safe peak ls smx. jump_exc s = SOME t
    ⇒ jump_exc (s with <| safe_for_space := safe;
                          peak_heap_length := peak;
                          locals_size := ls;
                          stack_max := smx |>) =
        SOME (t with <| safe_for_space := safe;
                        peak_heap_length := peak;
                        stack_max := smx |>)
Proof
  rw [jump_exc_def] \\ every_case_tac \\ fs []
  \\ rveq \\ fs [state_component_equality]
QED

Theorem jump_exc_sfs_lss_peak_safe:
  ∀s t safe peak ls sfs smx. jump_exc s = SOME t
    ⇒ jump_exc (s with <| safe_for_space := safe;
                          peak_heap_length := peak;
                          locals_size := ls;
                          stack_frame_sizes := sfs;
                          stack_max := smx |>) =
        SOME (t with <| safe_for_space := safe;
                        peak_heap_length := peak;
                        stack_frame_sizes := sfs;
                        stack_max := smx |>)
Proof
  rw [jump_exc_def] \\ every_case_tac \\ fs []
  \\ rveq \\ fs [state_component_equality]
QED

Theorem jump_exc_lss:
  ∀s t ls. jump_exc s = SOME t
    ⇒ jump_exc (s with locals_size := ls) =  SOME t
Proof
  rw [jump_exc_def] \\ every_case_tac \\ fs []
  \\ rveq \\ fs [state_component_equality]
QED

Theorem state_rel_dest_thunk:
  state_rel s t ∧
  dest_thunk (data_to_bvi_v z) s.refs = IsThunk ev v ⇒
    ∃v'. dest_thunk z t.refs = IsThunk ev v' ∧
         data_to_bvi_v v' = v
Proof
  rw []
  \\ gvs [oneline bviSemTheory.dest_thunk_def, oneline dest_thunk_def,
          state_rel_def, lookup_map, AllCaseEqs()]
QED

Theorem domain_list_insert2[local]:
   domain (list_insert xs t) = set xs UNION domain t
Proof
ASM_SET_TAC[domain_list_insert]
QED

Theorem domain_list_to_num_set2[local]:
   domain (list_to_num_set xs) = set xs
Proof
ASM_SET_TAC[domain_list_to_num_set]
QED

Theorem list_insert_list_to_num_set[simp,local]:
  list_insert xs (list_to_num_set (xs ++ ys ++ zs)) =
  list_to_num_set (xs ++ ys ++ zs)
Proof
  DEP_REWRITE_TAC [spt_eq_thm] >>
  CONJ_TAC >- (simp[] >>
   `!xs A. wf A ==> wf (list_insert xs A)` by
     (Induct_on `xs` >> rw[list_insert_def] >>
      metis_tac[wf_insert ]) >> fs[]) >>
  rw[] >>
  qmatch_goalsub_abbrev_tac `lookup n A = lookup n B` >>
  Cases_on `lookup n A` >>
  Cases_on `lookup n B` >>
  fs[] >> UNABBREV_ALL_TAC >>
  MAP_EVERY imp_res_tac [lookup_NONE_domain ,domain_lookup] >>
  fs[domain_list_insert2,domain_list_to_num_set2] >> metis_tac[]
QED

Theorem state_rel_do_app_FFI_err[local]:
  ∀i z r t x.
    state_rel r t ∧
    do_app (FFI i) (MAP data_to_bvi_v z) r = Rerr (Rabort (Rffi_error x)) ⇒
    do_app (FFI i) z t = Rerr (Rabort (Rffi_error x))
Proof
  rpt strip_tac
  \\ qpat_x_assum `do_app (FFI i) _ r = _` mp_tac
  \\ simp[bviSemTheory.do_app_def,bviSemTheory.do_app_aux_def,
          bvlSemTheory.do_app_def,bvi_to_bvl_def,AllCaseEqs(),PULL_EXISTS]
  \\ rw[]
  \\ rename1 `MAP data_to_bvi_v z = [RefPtr b1 p1; RefPtr b2 p2]`
  \\ `z = [RefPtr b1 p1; RefPtr b2 p2]` by
       (Cases_on `z` \\ gvs[] \\ Cases_on `t'` \\ gvs[] \\ Cases_on `t''` \\ gvs[]
        \\ Cases_on `h` \\ gvs[] \\ Cases_on `h'` \\ gvs[])
  \\ `lookup p1 t.refs = SOME (ByteArray T cws) ∧
      lookup p2 t.refs = SOME (ByteArray F ws) ∧ t.ffi = r.ffi` by
       (fs[state_rel_def]
        \\ first_assum (qspec_then `p1` mp_tac)
        \\ first_x_assum (qspec_then `p2` mp_tac)
        \\ simp[lookup_map]
        \\ Cases_on `lookup p1 t.refs` \\ Cases_on `lookup p2 t.refs` \\ gvs[]
        \\ rpt (rename1 `data_to_bvi_ref rr = _` \\ Cases_on `rr` \\ gvs[]))
  \\ gvs[dataSemTheory.do_app_def,dataSemTheory.do_app_aux_def,do_space_def,
         dataLangTheory.op_space_reset_def,data_spaceTheory.op_space_req_def,
         dataSemTheory.do_stack_def]
QED

Theorem evaluate_Return_GENLIST_Var[local]:
  ∀rets ret_vs env s'.
    LENGTH ret_vs = rets ⇒
    bviSem$evaluate ([Return (GENLIST Var rets)], ret_vs ++ env, s') =
    (Rerr (Rraise (Ret ret_vs)), s')
Proof
  rw[bviSemTheory.evaluate_def]
  \\ qspecl_then [`0`,`ret_vs++env`,`LENGTH ret_vs`,`s'`] mp_tac
       bviPropsTheory.evaluate_genlist_vars
  \\ simp[ETA_AX,TAKE_LENGTH_APPEND]
QED

Definition js_ok_def:
  js_ok n js corr live <=>
    EVERY (\ts. ALL_DISTINCT ts /\
      EVERY (\v. v < n:num /\ ~MEM v corr /\ ~MEM v live) ts) js
End

Theorem js_ok_nil[local,simp]:
  js_ok n [] corr live
Proof
  simp [js_ok_def]
QED

Theorem js_ok_mono[local]:
  js_ok n js corr live /\ n <= m /\
  (!v. MEM v corr1 \/ MEM v live1 ==> n <= v \/ MEM v corr \/ MEM v live) ==>
  js_ok m js corr1 live1
Proof
  rw [js_ok_def,EVERY_MEM] \\ res_tac \\ fs []
  \\ strip_tac \\ res_tac \\ fs []
QED

Theorem js_ok_LESS_EQ[local]:
  js_ok n js corr live /\ n <= m ==> js_ok m js corr live
Proof
  metis_tac [js_ok_mono]
QED

(* what holds after an exit to one of the enclosing joins, whose variables
   are listed in js *)
Definition jump_rel_def:
  jump_rel js live corr (t1:('c,'ffi) dataSem$state) (t2:('c,'ffi) dataSem$state)
      (res:(bvlSem$v list, exn_or_ret) result)
      (r:(dataSem$v list, dataSem$v raised) result) <=>
    !k ws. res = Rerr (Rraise (Jump k ws)) ==>
      r = Rerr (Rraise (ExitTo k [])) /\
      t1.stack = t2.stack /\ t1.handler = t2.handler /\
      (!i x. lookup i t1.locals = SOME x /\ (~MEM i live ==> MEM i corr) ==>
             lookup i t2.locals = SOME x) /\
      (k < LENGTH js /\ LENGTH (EL k js) = LENGTH ws ==>
       var_corr ws (EL k js) (map data_to_bvi_v t2.locals))
End

Theorem jump_rel_simp[local,simp]:
  (!k ws. res <> Rerr (Rraise (Jump k ws))) ==>
  jump_rel js live corr t1 t2 res r
Proof
  simp [jump_rel_def]
QED

Theorem jump_rel_clock[local,simp]:
  jump_rel js live corr (t1 with clock := k) t2 res r =
  jump_rel js live corr t1 t2 res r
Proof
  simp [jump_rel_def]
QED

Theorem jump_rel_trans[local]:
  jump_rel js live1 corr1 t2 t3 res r /\
  t1.stack = t2.stack /\ t1.handler = t2.handler /\
  (!i x. lookup i t1.locals = SOME x /\ (~MEM i live ==> MEM i corr) ==>
         lookup i t2.locals = SOME x) /\
  (!i. MEM i live \/ MEM i corr ==> MEM i live1 \/ MEM i corr1) ==>
  jump_rel js live corr t1 t3 res r
Proof
  rw [jump_rel_def] \\ fs [] \\ metis_tac []
QED

Theorem evaluate_moves[local]:
  !ts vs vals (t:('c,'ffi) dataSem$state).
    ALL_DISTINCT ts /\ EVERY (\v. ~MEM v ts) vs /\
    var_corr vals vs (map data_to_bvi_v t.locals) ==>
    ?l.
      evaluate (moves ts vs, t) = (NONE, t with locals := l) /\
      (!i. ~MEM i ts ==> lookup i l = lookup i t.locals) /\
      (LENGTH ts = LENGTH vs ==> var_corr vals ts (map data_to_bvi_v l))
Proof
  Induct
  >- (rpt strip_tac \\ simp [moves_def,evaluate_def]
      \\ qexists_tac `t.locals`
      \\ fs [state_component_equality] \\ rw [] \\ fs [])
  \\ rpt strip_tac \\ rename1 `t1::ts` \\ namedCases_on `vs` ["","v1 vs1"]
  >- (simp [moves_def,evaluate_def]
      \\ qexists_tac `t.locals` \\ simp [state_component_equality])
  \\ namedCases_on `vals` ["","y1 ys1"]
  \\ fs [var_corr_def,moves_def,evaluate_def,get_var_def,lookup_map]
  \\ first_x_assum (qspecl_then [`vs1`,`ys1`,`set_var t1 z t`] mp_tac)
  \\ impl_tac
  >- (fs [set_var_def,LIST_REL_EL_EQN,EVERY_EL,lookup_insert]
      \\ rw [] \\ metis_tac [])
  \\ strip_tac \\ fs [set_var_def]
  \\ qexists_tac `l` \\ rw []
  \\ simp [lookup_insert]
QED

Theorem compile_vars[local]:
  !n corr tail live js xs env s r s1 c vs n1.
    bviSem$evaluate (xs,env,s) = (Rval r,s1) /\ LENGTH corr = LENGTH env /\
    compile n corr tail live js xs = (c,vs,n1) ==>
    EVERY (\v. n <= v \/ MEM v corr) vs
Proof
  recInduct compile_ind \\ rpt strip_tac
  \\ fs [compile_def,bviSemTheory.evaluate_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ gvs [AllCaseEqs()]
  \\ imp_res_tac compile_LESS_EQ \\ fs []
  \\ imp_res_tac bviPropsTheory.evaluate_IMP_LENGTH
  \\ imp_res_tac compile_LENGTH
  \\ imp_res_tac compile_SING_IMP \\ gvs []
  \\ rpt (first_x_assum drule) \\ simp [] \\ rpt strip_tac
  \\ fs [any_el_ALT,EL_MEM]
  \\ fs [EVERY_MEM] \\ rpt strip_tac
  \\ res_tac \\ fs [] \\ res_tac \\ fs [MEM_GENLIST]
QED

Theorem case_not_ExitTo[local]:
  (!k vs. x <> Rerr (Rraise (ExitTo k vs))) ==>
  (case x of
   | Rval v => (SOME (Rval v),t)
   | Rerr (Rraise (Exn e)) => (SOME (Rerr (Rraise (Exn e))),t)
   | Rerr (Rraise (ExitTo k vs)) => (SOME (Rerr (Rabort Rtype_error)),t)
   | Rerr (Rabort a) => (SOME (Rerr (Rabort a)),t)) = (SOME x,t)
Proof
  every_case_tac \\ fs []
QED

Theorem cut_env_list[local]:
  !xs l.
    EVERY (\x. lookup x l <> NONE) xs ==>
    ?l1. cut_env (list_to_num_set xs) l = SOME l1 /\
         !k. lookup k l1 = if MEM k xs then lookup k l else NONE
Proof
  rw [dataSemTheory.cut_env_def,lookup_inter_alt,domain_list_to_num_set]
  \\ fs [SUBSET_DEF,EVERY_MEM,domain_list_to_num_set] \\ rpt strip_tac
  \\ res_tac \\ Cases_on `lookup x l` \\ fs [domain_lookup]
QED

Theorem var_corr_cong[local]:
  var_corr a vs (map f l) /\ (!v. MEM v vs ==> lookup v l1 = lookup v l) ==>
  var_corr a vs (map f l1)
Proof
  rw [var_corr_def,get_var_def,lookup_map,LIST_REL_EL_EQN]
  \\ res_tac \\ metis_tac [MEM_EL]
QED

Theorem var_corr_MEM[local]:
  var_corr a vs (map f l) /\ MEM v vs ==> lookup v l <> NONE
Proof
  rw [var_corr_def,get_var_def,lookup_map,LIST_REL_EL_EQN,MEM_EL]
  \\ res_tac \\ fs []
QED

(* the end of a non-tail branch of a Join *)
Theorem evaluate_join_end[local]:
  !c s0 t w v live corr n1 t1 s2 env.
    evaluate (c,s0) = (NONE,t) /\ var_corr [w] [v] (map data_to_bvi_v t.locals) /\
    var_corr env corr (map data_to_bvi_v t.locals) /\ state_rel s2 t /\
    (!k x. lookup k t1.locals = SOME x /\ (~MEM k live ==> MEM k corr) ==>
           lookup k t.locals = SOME x) /\
    (!k. MEM k live \/ MEM k corr ==> lookup k t1.locals <> NONE) /\
    (!k. MEM k live \/ MEM k corr ==> k < n1) /\
    t1.stack = t.stack /\ t1.handler = t.handler ==>
    ?z l.
      evaluate (Seq c (Move n1 v),s0) = (NONE,set_var n1 z t) /\
      cut_env (list_to_num_set (n1::live ++ corr)) (set_var n1 z t).locals = SOME l /\
      state_rel s2 (set_var n1 z t with locals := l) /\
      (!k. n1 + 1 <= k ==> lookup k l = NONE) /\
      var_corr env corr (map data_to_bvi_v l) /\
      (!k x. lookup k l = SOME x ==> k < n1 + 1) /\
      (!k x. lookup k t1.locals = SOME x /\ (~MEM k live ==> MEM k corr) ==>
             lookup k l = SOME x) /\
      (set_var n1 z t).stack = t.stack /\ (set_var n1 z t).handler = t.handler /\
      (jump_exc t1 <> NONE ==>
       jump_exc (set_var n1 z t with locals := l) <> NONE) /\
      var_corr [w] [n1] (map data_to_bvi_v l)
Proof
  rpt strip_tac
  \\ `?z. lookup v t.locals = SOME z /\ w = data_to_bvi_v z` by
    fs [var_corr_def,get_var_def,lookup_map]
  \\ `!k. MEM k live \/ MEM k corr ==> lookup k t.locals <> NONE` by
    metis_tac [NOT_SOME_NONE,option_CASES]
  \\ simp [evaluate_def,get_var_def]
  \\ qspecl_then [`n1::live ++ corr`,`(set_var n1 z t).locals`] mp_tac cut_env_list
  \\ impl_tac
  >- (fs [set_var_def,lookup_insert,EVERY_MEM] \\ rw [] \\ fs [])
  \\ strip_tac \\ fs [set_var_def,lookup_insert]
  \\ `!k. MEM k live \/ MEM k corr ==> k <> n1` by
    (rpt strip_tac \\ res_tac \\ fs [])
  \\ qexistsl_tac [`z`,`l1`] \\ simp [] \\ rpt conj_tac
  >- fs [state_rel_def]
  >- (rw [] \\ res_tac \\ fs [])
  >- (irule var_corr_cong \\ qexists_tac `t.locals` \\ rw [] \\ metis_tac [])
  >- (rw [] \\ res_tac \\ fs [])
  >- (rw [] \\ metis_tac [])
  >- (fs [jump_exc_def] \\ rw [] \\ every_case_tac \\ gvs [])
  \\ simp [var_corr_def,get_var_def,lookup_map]
QED

fun note_tac s g = (print ("compile_correct: " ^ s ^ "\n"); ALL_TAC g);

Theorem compile_correct:
  ∀xs env s1 res s2 t1 n corr tail live js.
     evaluate (xs,env,s1) = (res,s2) ∧
     res ≠ Rerr(Rabort Rtype_error) ∧
     var_corr env corr (map data_to_bvi_v t1.locals) ∧
     (LENGTH xs ≠ 1 ⇒ ¬tail) ∧
     (∀k. n ≤ k ⇒ (lookup k t1.locals = NONE)) ∧
     state_rel s1 t1 ∧
     EVERY (\n. lookup n t1.locals ≠ NONE) live ∧
     (isException res ⇒ jump_exc t1 ≠ NONE) ∧
     js_ok n js corr live
     ⇒ ∃t2 prog pres vs next_var ls.
         compile n corr tail live js xs = (prog,vs,next_var) ∧
         evaluate (prog,t1) = (pres,t2) ∧
         state_rel s2 t2 ∧
         (case pres of
          | SOME r =>
             ((¬isReturn res ∧ ¬isJump res ⇒ data_to_bvi_result r = res) ∧
              (isReturn res ⇒
                 ∃vs'. r = Rval vs' ∧
                       res = Rerr (Rraise (Ret (MAP data_to_bvi_v vs')))) ∧
              ((isResult res ∨ isReturn res) ⇒
                 (t1.stack = t2.stack) ∧
                 (t1.handler = t2.handler)) ∧
              (isResult res ⇒ tail) ∧
              (isException res ⇒
                 (jump_exc (t2 with <| stack := t1.stack;
                                       handler := t1.handler |>) =
                    SOME (t2 with locals_size :=  ls))) ∧
              jump_rel js live corr t1 t2 res r)
          | NONE => ~tail ∧  n <= next_var ∧
                    EVERY (\v. v < next_var) vs ∧
                    (∀k. next_var <= k ⇒ (lookup k t2.locals = NONE)) ∧
                    var_corr env corr (map data_to_bvi_v t2.locals) ∧
                    (∀k x. (lookup k t2.locals = SOME x) ⇒ k < next_var) ∧
                    (∀k x. (lookup k t1.locals = SOME x) ∧
                           (¬MEM k live ⇒ MEM k corr) ⇒
                           (lookup k t2.locals = SOME x)) ∧
                    (t1.stack = t2.stack) ∧  (t1.handler = t2.handler) ∧
                    (jump_exc t1 ≠ NONE ⇒ jump_exc t2 ≠ NONE) ∧
                    case res of
                    | Rval xs => var_corr xs vs (map data_to_bvi_v t2.locals)
                    | _ => F)
Proof
  SIMP_TAC std_ss [Once EQ_SYM_EQ]
  \\ recInduct bviSemTheory.evaluate_ind \\ REPEAT STRIP_TAC
  \\ FULL_SIMP_TAC std_ss [compile_def,dataSemTheory.evaluate_def,bviSemTheory.evaluate_def]
  >- suspend "NIL"
  >- suspend "CONS"
  >- suspend "Var"
  >- suspend "If"
  >- suspend "Let"
  >- suspend "Raise"
  >- suspend "Return"
  >- suspend "Op"
  >- suspend "Tick"
  >- suspend "Force"
  >- suspend "Call"
  >- suspend "LetCall"
  >- suspend "Join"
  >- suspend "Exit"
QED

Resume compile_correct[NIL]:
   (note_tac "NIL"
    \\ SRW_TAC [] [var_corr_def,data_to_bvi_v_def]
    \\ CCONTR_TAC \\ FULL_SIMP_TAC std_ss [NOT_LESS]
    \\ RES_TAC \\ FULL_SIMP_TAC std_ss [])
QED

Resume compile_correct[CONS]:
   (note_tac "CONS"
    \\ `?c1 v1 n1. compile n corr F live js [x] = (c1,v1,n1)` by METIS_TAC [PAIR]
    \\ `?c2 vs n2. compile n1 corr F (HD v1::live) js (y::xs) = (c2,vs,n2)` by
      METIS_TAC [PAIR]
    \\ FULL_SIMP_TAC std_ss [LET_DEF,evaluate_def]
    \\ Cases_on `evaluate ([x],env,s)`
    \\ Cases_on `q` \\ FULL_SIMP_TAC (srw_ss()) []
    \\ rpt var_eq_tac >> full_simp_tac(srw_ss())[]
    \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`t1`,`n`,`corr`,`F`,`live`,`js`])
    \\ FULL_SIMP_TAC std_ss [] \\ REPEAT STRIP_TAC
    \\ Cases_on `pres` \\ FULL_SIMP_TAC std_ss []
    \\ TRY (qexists_tac `ls` \\ rw [] \\ NO_TAC)
    \\ Cases_on `evaluate (y::xs,env,r)`
    \\ Cases_on `q` \\ FULL_SIMP_TAC (srw_ss()) []
    \\ rpt var_eq_tac >> full_simp_tac(srw_ss())[]
    \\ `js_ok n1 js corr (HD v1::live)` by
      (irule js_ok_mono
       \\ qpat_x_assum `js_ok _ _ _ _` $ irule_at Any
       \\ `LENGTH corr = LENGTH env` by
         (fs [var_corr_def] \\ imp_res_tac LIST_REL_LENGTH)
       \\ qspecl_then [`n`,`corr`,`F`,`live`,`js`,`[x]`,`env`,`s`]
            mp_tac compile_vars
       \\ simp [] \\ strip_tac
       \\ IMP_RES_TAC compile_SING_IMP \\ gvs []
       \\ IMP_RES_TAC compile_LESS_EQ \\ metis_tac [])
    \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`t2`,`n1`,`corr`,`F`,`HD v1::live`,`js`])
    \\ simp[]
    \\ `EVERY (\n. lookup n t2.locals <> NONE) (HD v1::live)` by
      (IMP_RES_TAC evaluate_SING_IMP \\ FULL_SIMP_TAC (srw_ss()) []
       \\ IMP_RES_TAC compile_SING_IMP
       \\ full_simp_tac(srw_ss())[var_corr_def,get_var_def,lookup_map]
       \\ full_simp_tac(srw_ss())[EVERY_MEM] \\ REPEAT STRIP_TAC \\ RES_TAC
       \\ Cases_on `lookup n' t1.locals` \\ full_simp_tac(srw_ss())[] \\ METIS_TAC [])
    \\ full_simp_tac(srw_ss())[] \\ strip_tac
    \\ Cases_on `pres` \\ FULL_SIMP_TAC (srw_ss()) [var_corr_def]
    \\ IMP_RES_TAC evaluate_SING_IMP \\ FULL_SIMP_TAC (srw_ss()) []
    \\ IMP_RES_TAC compile_SING_IMP \\ FULL_SIMP_TAC (srw_ss()) []
    >- (REPEAT STRIP_TAC THEN1 DECIDE_TAC THEN1 DECIDE_TAC
        \\ FULL_SIMP_TAC std_ss [EVERY_MEM]
        \\ FULL_SIMP_TAC std_ss [get_var_def,lookup_map]
        \\ metis_tac [])
    \\ qexists_tac `ls` \\ simp []
    \\ irule jump_rel_trans
    \\ qpat_x_assum `jump_rel _ _ _ _ _ _ _` $ irule_at Any
    \\ fs [] \\ metis_tac [])
QED

Resume compile_correct[Var]:
   (note_tac "Var"
    \\ Cases_on `tail` \\ FULL_SIMP_TAC std_ss []
    \\ Cases_on `n < LENGTH env`
    \\ fs[any_el_ALT]
    \\ FULL_SIMP_TAC (srw_ss()) [evaluate_def]
    \\ FULL_SIMP_TAC std_ss [var_corr_def]
    \\ FULL_SIMP_TAC std_ss [var_corr_def,LIST_REL_def]
    \\ FULL_SIMP_TAC std_ss [listTheory.LIST_REL_EL_EQN]
    \\ FULL_SIMP_TAC (srw_ss()) [dataSemTheory.get_vars_def,get_var_def,set_var_def,lookup_insert,lookup_map]
    \\ rfs []
    \\ RES_TAC
    \\ Q.MATCH_ASSUM_RENAME_TAC `k < LENGTH env`
    \\ FULL_SIMP_TAC (srw_ss()) [dataSemTheory.get_vars_def,state_rel_def,call_env_def,data_to_bvi_result_def,flush_state_def]
    \\ REPEAT STRIP_TAC
    \\ DISJ1_TAC \\ CCONTR_TAC
    \\ `n' ≤ k'` by fs[]
    \\ RES_TAC \\ fs[])
QED

Resume compile_correct[If]:
   (note_tac "If"
    \\ `?c1 v1 n1. compile n corr F live js [x1] = (c1,v1,n1)` by METIS_TAC [PAIR]
    \\ `?c2 v2 n2. compile n1 corr tail live js [x2] = (c2,v2,n2)` by METIS_TAC [PAIR]
    \\ `?c3 v3 n3. compile n2 corr tail live js [x3] = (c3,v3,n3)` by METIS_TAC [PAIR]
    \\ FULL_SIMP_TAC std_ss [LET_DEF,evaluate_def]
    \\ Cases_on `tail` \\ FULL_SIMP_TAC std_ss []
    \\ SIMP_TAC std_ss [evaluate_def]
    \\ Cases_on `evaluate ([x1],env,s)` \\ FULL_SIMP_TAC (srw_ss()) []
    \\ Cases_on `q` \\ FULL_SIMP_TAC (srw_ss()) []
    \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`t1`,`n`,`corr`,`F`,`live`,`js`])
    \\ rpt var_eq_tac >> full_simp_tac(srw_ss())[] >> strip_tac
    \\ Cases_on `pres`
    \\ FULL_SIMP_TAC (srw_ss()) []
    \\ IMP_RES_TAC evaluate_SING_IMP \\ FULL_SIMP_TAC (srw_ss()) []
    \\ IMP_RES_TAC compile_SING_IMP \\ FULL_SIMP_TAC (srw_ss()) []
    \\ SRW_TAC [] []
    \\ TRY (qexists_tac `ls` \\ rw [] \\ NO_TAC)
    \\ Q.MATCH_ASSUM_RENAME_TAC `var_corr [w] [n5] (map data_to_bvi_v t2.locals)`
    \\ `∃z. get_var n5 t2.locals = SOME z ∧ w = data_to_bvi_v z` by
          FULL_SIMP_TAC (srw_ss()) [var_corr_def,lookup_map,get_var_def]
    \\ FULL_SIMP_TAC std_ss []
    \\ FULL_SIMP_TAC std_ss [LET_DEF]
    \\ CONV_TAC (DEPTH_CONV (DEPTH_CONV PairRules.PBETA_CONV))
    \\ IMP_RES_TAC compile_LESS_EQ
    \\ `js_ok n1 js corr live /\ js_ok n2 js corr live` by
          metis_tac [js_ok_LESS_EQ,LESS_EQ_TRANS]
    \\ `!t3 res r. jump_rel js live corr t2 t3 res r ==>
                  jump_rel js live corr t1 t3 res r` by
          (rpt strip_tac \\ irule jump_rel_trans
           \\ first_assum $ irule_at Any \\ fs [])
    THEN1
     (`EVERY (\n. lookup n t2.locals <> NONE) live` by
        (full_simp_tac(srw_ss())[EVERY_MEM] \\ REPEAT STRIP_TAC \\ RES_TAC
         \\ Cases_on `lookup n' t1.locals` \\ full_simp_tac(srw_ss())[] \\ METIS_TAC [])
      \\ Cases_on `isBool T z ∨ isBool F z`
      \\ FULL_SIMP_TAC (srw_ss()) []
      \\ FULL_SIMP_TAC (srw_ss()) [GSYM isBool_eq, isBool_simps]
      THEN1
       (Q.PAT_X_ASSUM `(res,s2) = bb` (ASSUME_TAC o GSYM)
        \\ FULL_SIMP_TAC std_ss []
        \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`t2`,`n1`,`corr`,`T`,`live`,`js`])
        \\ FULL_SIMP_TAC std_ss []
        \\ STRIP_TAC
        \\ FULL_SIMP_TAC std_ss []
        \\ Cases_on `pres` \\ FULL_SIMP_TAC (srw_ss()) []
        \\ qexists_tac `ls` \\ rw [])
      \\ Q.PAT_X_ASSUM `(res,s2) = bb` (ASSUME_TAC o GSYM)
      \\ FULL_SIMP_TAC std_ss []
      \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`t2`,`n2`,`corr`,`T`,`live`,`js`])
      \\ FULL_SIMP_TAC std_ss []
      \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC
      THEN1
       (REPEAT STRIP_TAC \\ FIRST_X_ASSUM MATCH_MP_TAC \\ DECIDE_TAC)
      \\ STRIP_TAC
      \\ FULL_SIMP_TAC std_ss []
      \\ Cases_on `pres` \\ FULL_SIMP_TAC (srw_ss()) []
      \\ qexists_tac `ls` \\ rw [])
    \\ `EVERY (\n. lookup n t2.locals <> NONE) live` by
           (full_simp_tac(srw_ss())[EVERY_MEM] \\ REPEAT STRIP_TAC \\ RES_TAC
            \\ Cases_on `lookup n' t1.locals` \\ full_simp_tac(srw_ss())[] \\ METIS_TAC [])
    \\ Cases_on `isBool T z ∨ isBool F z`
    \\ FULL_SIMP_TAC (srw_ss()) []
    \\ FULL_SIMP_TAC (srw_ss()) [GSYM isBool_eq, isBool_simps]
    THEN1
     (Q.PAT_X_ASSUM `(res,s2) = bb` (ASSUME_TAC o GSYM)
      \\ FULL_SIMP_TAC std_ss []
      \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`t2`,`n1`,`corr`,`F`,`live`,`js`])
      \\ FULL_SIMP_TAC std_ss [] \\ STRIP_TAC
      \\ FULL_SIMP_TAC std_ss []
      \\ Cases_on `pres` \\ FULL_SIMP_TAC (srw_ss()) []
      \\ Cases_on `res` \\ FULL_SIMP_TAC (srw_ss()) []
      \\ IMP_RES_TAC evaluate_SING_IMP \\ FULL_SIMP_TAC (srw_ss()) []
      \\ SRW_TAC [] []
      \\ Q.MATCH_ASSUM_RENAME_TAC `var_corr [w7] [n7] (_ _ (_ t7))`
      \\ `∃z7. get_var n7 t7.locals = SOME z7 ∧ w7 = data_to_bvi_v z7`
               by FULL_SIMP_TAC (srw_ss()) [var_corr_def,lookup_map,get_var_def]
      \\ FULL_SIMP_TAC (srw_ss()) [set_var_def,state_rel_def,
                                   var_corr_def,get_var_def,lookup_insert,lookup_map]
      \\ REPEAT STRIP_TAC
      THEN1 DECIDE_TAC
      THEN1 (SRW_TAC [] [] THEN1 DECIDE_TAC
             \\ FIRST_X_ASSUM MATCH_MP_TAC \\ DECIDE_TAC)
      THEN1
       (Cases_on ‘lookup k t7.locals’ \\ gvs [] \\ res_tac \\ gvs [])
      THEN1
       (`∀k. n2 ≤ k ⇒ lookup k (map data_to_bvi_v t7.locals) = NONE`
           by rw [lookup_map]
        \\ FULL_SIMP_TAC std_ss [listTheory.LIST_REL_EL_EQN]
        \\ REPEAT STRIP_TAC
        \\ Q.MATCH_ASSUM_RENAME_TAC `l < LENGTH env`
        \\ sg `EL l corr <> n3` \\ FULL_SIMP_TAC std_ss []
        \\ `n2 <= n3 /\ l < LENGTH corr` by DECIDE_TAC
        \\ `lookup n3 (map data_to_bvi_v t7.locals) = NONE` by METIS_TAC []
        \\ RES_TAC \\ CCONTR_TAC \\ FULL_SIMP_TAC std_ss [])
      THEN1 (Cases_on `k = n3` \\ FULL_SIMP_TAC (srw_ss()) []
             \\ RES_TAC \\ DECIDE_TAC)
      THEN1 (Cases_on `k = n3` \\ FULL_SIMP_TAC (srw_ss()) []
             \\ SRW_TAC [] [] \\ `n1 <= k` by DECIDE_TAC
             \\ RES_TAC \\ FULL_SIMP_TAC std_ss [])
      \\ FULL_SIMP_TAC std_ss [jump_exc_NONE,lookup_map]
      \\ qexists_tac `ls` \\ simp [])
    THEN1
     (Q.PAT_X_ASSUM `(res,s3) = bb` (ASSUME_TAC o GSYM)
      \\ FULL_SIMP_TAC std_ss []
      \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`t2`,`n2`,`corr`,`F`,`live`,`js`])
      \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
       (FULL_SIMP_TAC std_ss [] \\ REPEAT STRIP_TAC
        \\ FIRST_X_ASSUM MATCH_MP_TAC \\ DECIDE_TAC)
      \\ STRIP_TAC \\ FULL_SIMP_TAC std_ss []
      \\ Cases_on `pres` \\ FULL_SIMP_TAC (srw_ss()) []
      \\ Cases_on `res` \\ FULL_SIMP_TAC (srw_ss()) []
      \\ IMP_RES_TAC evaluate_SING_IMP \\ FULL_SIMP_TAC (srw_ss()) []
      \\ SRW_TAC [] []
      \\ Q.MATCH_ASSUM_RENAME_TAC `var_corr [w7] [n7] (_ _ (_ t7))`
      \\ `∃z7. get_var n7 t7.locals = SOME z7 ∧ w7 = data_to_bvi_v z7`
            by FULL_SIMP_TAC (srw_ss()) [var_corr_def,lookup_map,get_var_def]
      \\ FULL_SIMP_TAC (srw_ss()) [set_var_def,state_rel_def,
                                   var_corr_def,get_var_def,lookup_insert,lookup_map]
      \\ REPEAT STRIP_TAC
      THEN1 DECIDE_TAC
      THEN1 (SRW_TAC [] [] THEN1 DECIDE_TAC
             \\ FIRST_X_ASSUM MATCH_MP_TAC \\ DECIDE_TAC)
      THEN1
       (Cases_on ‘lookup k t7.locals’ \\ gvs [] \\ res_tac \\ gvs [])
      THEN1
       (FULL_SIMP_TAC std_ss [listTheory.LIST_REL_EL_EQN]
        \\ REPEAT STRIP_TAC
        \\ Q.MATCH_ASSUM_RENAME_TAC `l < LENGTH env`
        \\ sg `EL l corr <> n3` \\ FULL_SIMP_TAC std_ss []
        \\ `n3 <= n3 /\ l < LENGTH corr` by DECIDE_TAC
        \\ `lookup n3 t7.locals = NONE` by METIS_TAC []
        \\ RES_TAC \\ CCONTR_TAC \\ FULL_SIMP_TAC std_ss [])
      THEN1 (Cases_on `k = n3` \\ FULL_SIMP_TAC (srw_ss()) []
             \\ RES_TAC \\ DECIDE_TAC)
      THEN1 (Cases_on `k = n3` \\ FULL_SIMP_TAC (srw_ss()) []
             \\ SRW_TAC [] [] \\ `n1 <= k` by DECIDE_TAC
             \\ RES_TAC \\ FULL_SIMP_TAC std_ss [])
      \\ FULL_SIMP_TAC std_ss [jump_exc_NONE]
      \\ qexists_tac `ls` \\ simp []))
QED

Resume compile_correct[Let]:
   (note_tac "Let"
    \\ `?c1 vs n1. compile n corr F live js xs = (c1,vs,n1)` by METIS_TAC [PAIR]
    \\ `?c2 v2 n2. compile n1 (vs ++ corr) tail live js [x2] =
       (c2,v2,n2)` by METIS_TAC [PAIR]
    \\ FULL_SIMP_TAC std_ss [LET_DEF,evaluate_def]
    \\ Cases_on `evaluate (xs,env,s)`
    \\ reverse (Cases_on `q`) \\ FULL_SIMP_TAC (srw_ss()) []
    \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`t1`,`n`,`corr`,`F`,`live`,`js`])
    \\ rpt var_eq_tac >> full_simp_tac(srw_ss())[] >> strip_tac
    \\ Cases_on `pres`
    \\ FULL_SIMP_TAC (srw_ss()) []
    \\ TRY (qexists_tac `ls` \\ rw [] \\ NO_TAC)
    \\ Q.PAT_X_ASSUM `(res,s2) = bb` (ASSUME_TAC o GSYM)
    \\ FULL_SIMP_TAC std_ss []
    \\ `var_corr (a ++ env) (vs ++ corr) (map data_to_bvi_v t2.locals)` by
      (FULL_SIMP_TAC (srw_ss()) [var_corr_def]
       \\ MATCH_MP_TAC (GEN_ALL EVERY2_APPEND_suff)
       \\ FULL_SIMP_TAC std_ss [LIST_REL_REVERSE_EQ])
    \\ `js_ok n1 js (vs ++ corr) live` by
      (irule js_ok_mono
       \\ qpat_x_assum `js_ok _ _ _ _` $ irule_at Any
       \\ `LENGTH corr = LENGTH env` by
         (fs [var_corr_def] \\ imp_res_tac LIST_REL_LENGTH)
       \\ qspecl_then [`n`,`corr`,`F`,`live`,`js`,`xs`,`env`,`s`]
            mp_tac compile_vars
       \\ simp []
       \\ IMP_RES_TAC compile_LESS_EQ \\ fs [EVERY_MEM] \\ metis_tac [])
    \\ `!t3 res r. jump_rel js live (vs ++ corr) t2 t3 res r ==>
                  jump_rel js live corr t1 t3 res r` by
          (rpt strip_tac \\ irule jump_rel_trans
           \\ first_assum $ irule_at Any \\ fs [] \\ metis_tac [])
    \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`t2`,`n1`,`vs ++ corr`,`tail`,`live`,`js`])
    \\ `EVERY (\n. lookup n t2.locals <> NONE) live` by
      (full_simp_tac(srw_ss())[EVERY_MEM] \\ REPEAT STRIP_TAC \\ RES_TAC
       \\ Cases_on `lookup n' t1.locals` \\ full_simp_tac(srw_ss())[] \\ METIS_TAC [])
    \\ FULL_SIMP_TAC std_ss []
    \\ STRIP_TAC \\ FULL_SIMP_TAC std_ss []
    \\ Cases_on `pres` \\ FULL_SIMP_TAC (srw_ss()) []
    \\ REPEAT STRIP_TAC THEN1 DECIDE_TAC
    \\ FULL_SIMP_TAC std_ss [EVERY_MEM]
    \\ FULL_SIMP_TAC std_ss [var_corr_def]
    \\ IMP_RES_TAC LIST_REL_APPEND_IMP
    \\ IMP_RES_TAC LIST_REL_LENGTH
    \\ FULL_SIMP_TAC (srw_ss()) []
    \\ qexists_tac `ls` \\ rw [] \\ fs [])
QED

Resume compile_correct[Raise]:
   (note_tac "Raise"
    \\ `?c1 v1 n1. compile n corr F live js [x1] = (c1,v1,n1)` by METIS_TAC [PAIR]
    \\ FULL_SIMP_TAC std_ss [LET_DEF,evaluate_def,call_env_def,flush_state_def]
    \\ Cases_on `evaluate ([x1],env,s)` \\ FULL_SIMP_TAC (srw_ss()) []
    \\ Cases_on `q` \\ FULL_SIMP_TAC (srw_ss()) []
    \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`t1`,`n`,`corr`,`F`,`live`,`js`])
    \\ rpt var_eq_tac >> full_simp_tac(srw_ss())[] >> strip_tac
    \\ Cases_on `pres`
    \\ FULL_SIMP_TAC (srw_ss()) []
    \\ IMP_RES_TAC evaluate_SING_IMP \\ FULL_SIMP_TAC (srw_ss()) []
    \\ IMP_RES_TAC compile_SING_IMP \\ FULL_SIMP_TAC (srw_ss()) []
    \\ SRW_TAC [] []
    \\ TRY (qexists_tac `ls` \\ rw [] \\ NO_TAC)
    \\ `∃z. get_var t t2.locals = SOME z ∧ w = data_to_bvi_v z`
          by full_simp_tac(srw_ss())[var_corr_def,get_var_def,lookup_map]
         \\ full_simp_tac(srw_ss())[] \\ Cases_on `jump_exc t2` \\ full_simp_tac(srw_ss())[]
         \\ FULL_SIMP_TAC std_ss [state_rel_def]
         \\ IMP_RES_TAC jump_exc_IMP \\ full_simp_tac(srw_ss())[]
         \\ full_simp_tac(srw_ss())[jump_exc_def,data_to_bvi_result_def]
         \\ qexists_tac `ls` \\ simp [])
QED

Resume compile_correct[Return]:
   (note_tac "Return"
    \\ `?c1 v1 n1. compile n corr F live js xs = (c1,v1,n1)` by METIS_TAC [PAIR]
    \\ FULL_SIMP_TAC std_ss [LET_DEF,evaluate_def]
    \\ Cases_on `evaluate (xs,env,s)` \\ FULL_SIMP_TAC (srw_ss()) []
    \\ Cases_on `q` \\ FULL_SIMP_TAC (srw_ss()) []
    \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`t1`,`n`,`corr`,`F`,`live`,`js`])
    \\ rpt var_eq_tac >> full_simp_tac(srw_ss())[] >> strip_tac
    \\ Cases_on `pres` \\ FULL_SIMP_TAC (srw_ss()) []
    >- (imp_res_tac get_vars_lift_thm
        \\ gvs[flush_state_def,state_rel_def])
    \\ qexists_tac `ls` \\ rw[])
QED

Resume compile_correct[Op]:
   (note_tac "Op"
    \\ `?c1 vs n1. compile n corr F live js xs = (c1,vs,n1)` by METIS_TAC [PAIR]
    \\ FULL_SIMP_TAC std_ss [LET_DEF,evaluate_def]
    \\ namedCases_on `evaluate (xs,env,s)` ["arg_result r"]
    \\ reverse (namedCases_on `arg_result` ["a", "arg_error"])
    \\ FULL_SIMP_TAC (srw_ss()) []
    \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`t1`,`n`,`corr`,`F`,`live`,`js`])
    \\ rpt var_eq_tac \\ full_simp_tac(srw_ss())[]
    \\ disch_then (qx_choosel_then [`t2`,`pres`] strip_assume_tac)
    \\ Cases_on `pres`
    \\ FULL_SIMP_TAC (srw_ss()) []
    THEN1 (
      qmatch_asmsub_rename_tac `SOME (_ with locals_size := saved_locals)`
      \\ SRW_TAC [] [evaluate_def] \\ qexists_tac `saved_locals` \\ simp [])
    \\ `domain (list_to_num_set (REVERSE vs ++ live ++ corr)) SUBSET
        domain (map data_to_bvi_v t2.locals)` by
      (fs [SUBSET_DEF,domain_lookup,lookup_list_to_num_set,EVERY_MEM]
       \\ rpt strip_tac \\ res_tac
       \\ fs [var_corr_def,get_var_def,lookup_map]
       \\ imp_res_tac LIST_REL_MEM_IMP \\ fs []
       \\ qmatch_goalsub_rename_tac `lookup live_index t2.locals`
       \\ Cases_on `lookup live_index t1.locals` \\ fs []
       \\ res_tac \\ fs [])
    \\ full_simp_tac(srw_ss())[]
    \\ Q.ABBREV_TAC `env1 = mk_wf (inter t2.locals (list_to_num_set (REVERSE vs++live++corr)))`
    \\ Q.ABBREV_TAC `env2 = mk_wf (inter t2.locals (list_insert vs (list_to_num_set (REVERSE vs++live++corr))))`
    \\ `var_corr (REVERSE a) (REVERSE vs) (map data_to_bvi_v env1)` by
      (UNABBREV_ALL_TAC
       \\ full_simp_tac(srw_ss())[var_corr_def,get_var_def,state_rel_def,
                                  lookup_inter_EQ,lookup_list_to_num_set,lookup_map]
       \\ Q.PAT_X_ASSUM `LIST_REL rrr xs1 xs2` MP_TAC
       \\ ONCE_REWRITE_TAC [LIST_REL_MEM]
       \\ full_simp_tac(srw_ss())[EVERY2_REVERSE] \\ NO_TAC)
    \\ `env2 = env1`
      by (UNABBREV_ALL_TAC \\
      simp[spt_eq_thm,lookup_inter_alt,domain_list_insert2,
       domain_list_to_num_set2,SF DISJ_ss])
    \\ POP_ASSUM $ ASSUME_NAMED_TAC "ENV2=ENV1"
    \\ IMP_RES_TAC get_vars_thm
    \\ IMP_RES_TAC get_vars_lift_thm
    \\ qmatch_asmsub_rename_tac `get_vars (REVERSE vs) env1 = SOME reversed_args`
    \\ qmatch_asmsub_rename_tac `get_vars vs t2.locals = SOME arg_values`
    \\ qmatch_asmsub_rename_tac `get_vars corr t2.locals = SOME env_values`
    \\ `state_rel r (t2 with <|locals := env1; space := 0|>)` by
      (full_simp_tac(srw_ss())[state_rel_def] \\ NO_TAC)
    \\ `reversed_args = REVERSE arg_values` by
      (rveq \\ UNABBREV_ALL_TAC
       \\ fs [get_vars_mk_wf]
       \\ IMP_RES_TAC get_vars_inter
       \\ IMP_RES_TAC get_vars_reverse
       \\ rveq \\ fs [])
    \\ gvs []
    \\ reverse (namedCases_on
      `do_app op (MAP data_to_bvi_v (REVERSE arg_values)) r`
      ["op_pair", "op_error"])
    \\ full_simp_tac(srw_ss())[]
    >-
   (imp_res_tac bviPropsTheory.do_app_err >> gvs[]
    \\ qmatch_asmsub_rename_tac
      `do_app (FFI ffi_name) _ _ = Rerr (Rabort (Rffi_error ffi_error))`
    \\ `get_vars (REVERSE vs) t2.locals = SOME (REVERSE arg_values)` by
       (unabbrev_all_tac \\ imp_res_tac get_vars_inter \\ fs[])
    \\ `cut_env (list_to_num_set (REVERSE vs ++ live ++ corr)) t2.locals = SOME env1` by
       (unabbrev_all_tac \\ fs[cut_env_def])
    \\ `do_app (FFI ffi_name) (REVERSE arg_values) (t2 with locals := env1) =
          Rerr (Rabort (Rffi_error ffi_error))` by
       (`state_rel r (t2 with locals := env1)` by fs[state_rel_def]
        \\ drule_all state_rel_do_app_FFI_err \\ fs[])
    \\ Cases_on `tail`
    \\ fs[evaluate_def,iAssign_def,dataLangTheory.op_requires_names_def,
          cut_state_opt_def,cut_state_def]
    \\ gvs[data_to_bvi_result_def,flush_state_def,state_rel_def])
    >-
   (namedCases_on `op_pair` ["op_value op_state"] \\ full_simp_tac(srw_ss())[] \\ REV_FULL_SIMP_TAC std_ss []
    \\ rpt var_eq_tac >> full_simp_tac(srw_ss())[]
    \\ full_simp_tac(srw_ss())[LET_DEF,evaluate_def,iAssign_def]
    \\ (fn (hs,goal) => (reverse (sg `let tail = F in ^goal`))
                        (hs,goal)) THEN1
     (full_simp_tac(srw_ss())[LET_DEF]
  \\ reverse (Cases_on `tail`) THEN1 METIS_TAC []
  \\ full_simp_tac(srw_ss())[evaluate_def,dataSemTheory.get_vars_def,LET_DEF] \\ REV_FULL_SIMP_TAC std_ss []
  \\ qmatch_asmsub_rename_tac `state_rel op_state return_state`
  \\ qmatch_goalsub_rename_tac `if return_result = NONE then _ else _`
  \\ Cases_on `return_result` \\ full_simp_tac(srw_ss())[]
  \\ `∃z2. get_var n1 return_state.locals = SOME z2 ∧ op_value = data_to_bvi_v z2`
        by FULL_SIMP_TAC (srw_ss()) [var_corr_def,lookup_map,get_var_def]
       \\ full_simp_tac(srw_ss())[var_corr_def,call_env_def,flush_state_def,state_rel_def,data_to_bvi_result_def,dataSemTheory.get_vars_def,get_var_def])
    \\ simp[]
    \\ Cases_on `op = Install` >-
  (fs[dataLangTheory.op_requires_names_def,domain_map]
   \\ simp[dataSemTheory.evaluate_def,cut_state_opt_def,cut_state_def,cut_env_def]
   \\ fs[ EVAL ``op_requires_names Install``]
   \\ fs[bviSemTheory.do_app_def,dataSemTheory.do_app_def]
   \\ fs[bviSemTheory.do_install_def,dataSemTheory.do_install_def]
   \\ fs[case_eq_thms,GSYM MAP_REVERSE,bvlSemTheory.case_eq_thms]
   \\ ntac 4 (rfs [MAP_EQ_CONS])
   \\ `∀x. bvlSem$v_to_mlstring r.refs (data_to_bvi_v x) = v_to_mlstring t2.refs x` by
        (irule v_to_mlstring_eq \\ fs [state_rel_def])
   \\ fs [v_to_words_eq,data_to_bvi_v_eq]
   \\ rveq
   \\ fs[bvlPropsTheory.case_eq_thms,case_eq_thms]
   \\ rpt(pairarg_tac \\ fs[])
   \\ fs[Once SWAP_REVERSE_SYM]
   \\ rveq \\ fs[]
   \\ fs[bvlPropsTheory.case_eq_thms,case_eq_thms] \\ rveq
   \\ qmatch_asmsub_rename_tac `t2.compile_oracle 0 = (_, install_programs)`
   \\ qmatch_asmsub_rename_tac `v_to_words data_value = SOME installed_data`
   \\ qmatch_asmsub_rename_tac `v_to_mlstring t2.refs code_value = SOME _`
   \\ namedCases_on `install_programs` ["", "first_program remaining_programs"]
   \\ fs []
   >- (
     rfs[state_rel_def]
     \\ gvs[compile_prog_def] )
   \\ `r.compile = λcfg prog. t2.compile cfg (compile_prog prog)` by fs[state_rel_def]
   \\ `t2.compile_oracle = (I ## compile_prog) o r.compile_oracle` by fs[state_rel_def]
   \\ fs[] \\ rveq \\ fs[shift_seq_def,dataLangTheory.op_requires_names_def]
   \\ Cases_on `first_program`
   \\ fs[set_var_def,lookup_insert,var_corr_def,state_rel_def,
         o_DEF,get_var_def,lookup_insert,lookup_map]
   \\ simp [SF DNF_ss]
   \\ fs[set_var_def,lookup_insert,var_corr_def,state_rel_def,
         o_DEF,get_var_def,lookup_insert,lookup_map]
   (* single-cut: do_app reads args from full t2.locals (pre-cut); recover
      get_vars over t2.locals from the get_vars over the cut env1 *)
   \\ `get_vars (REVERSE vs) t2.locals =
         SOME [code_value; data_value; Number (&LENGTH installed_data)]` by
        (qpat_x_assum `get_vars (REVERSE vs) env1 = _` mp_tac
         \\ simp[Abbr`env1`] \\ strip_tac \\ imp_res_tac get_vars_inter \\ fs[])
   \\ fs[]
   \\ qpat_x_assum `REVERSE vs = [_;_;_]` (assume_tac o GSYM) \\ fs[]
   \\ qmatch_goalsub_abbrev_tac`fromAList progs1`
   \\ qmatch_goalsub_abbrev_tac`union t2.code (fromAList progs2)`
   \\ qexists_tac `code_value` \\ qexists_tac `data_value` \\ fs[]
   \\ conj_tac
   >- (qpat_x_assum `vs = [_;_;_]` (fn th => fs[th] \\ assume_tac th) \\ fs[])
   \\ conj_tac
   >- (
     rveq \\
     fs[code_rel_def,wf_union,wf_fromAList,domain_union,compile_prog_def,domain_fromAList,
        compile_part_thm,MAP_MAP_o,o_DEF,UNCURRY,ETA_AX] \\
     fs[lookup_union,lookup_fromAList, ALOOKUP_MAP]
     \\ rpt gen_tac
     \\ TOP_CASE_TAC \\ fs[]
     >- (
       TOP_CASE_TAC \\ fs[]
       \\ fs[EXTENSION,domain_lookup]
       \\ metis_tac[NOT_SOME_NONE] )
     \\ rw[] \\ res_tac \\ fs[] )
   \\ rveq \\ fs[] \\ rveq
   \\ conj_tac
   >- ( simp[Abbr`env1`] \\ fs[lookup_inter_alt] )
   \\ conj_tac >- (
     fs[LIST_REL_EL_EQN]
     \\ rw[Abbr`env1`,lookup_inter_EQ,lookup_list_to_num_set]
     >- ( res_tac \\ fs[] )
     \\ METIS_TAC[MEM_EL] )
   \\ conj_tac >- (
     rw[Abbr`env1`,lookup_inter_alt] \\ res_tac \\ fs[] )
   \\ conj_tac >- (
     rw[Abbr`env1`,lookup_inter_alt]
     \\ fs [domain_list_to_num_set])
   \\ reverse conj_tac >- (
     fs[compile_prog_def,compile_part_thm,Abbr`progs1`,data_to_bvi_v_def]
     \\ fs[markerTheory.Abbrev_def] )
   \\ rw[] \\ res_tac
   \\ fs[jump_exc_def]
   \\ TOP_CASE_TAC \\ fs[]
   \\ TOP_CASE_TAC \\ fs[])
    \\ Cases_on `op = IntOp Greater` >-
  (fs [dataLangTheory.op_requires_names_def, dataLangTheory.op_space_reset_def]
    \\ fs [dataSemTheory.evaluate_def,cut_state_opt_def]
    \\ fs [cut_state_def,cut_env_def,domain_map]
    \\ fs[domain_list_insert2,domain_list_to_num_set2]
    \\ fs [dataLangTheory.op_requires_names_def]
    \\ imp_res_tac get_vars_reverse \\ fs []
    \\ qpat_x_assum `bviSem$do_app _ _ _ = _` mp_tac
    \\ simp [bviSemTheory.do_app_def,bviSemTheory.do_app_aux_def,
             bvlSemTheory.do_app_def,oneline bvlSemTheory.do_int_app_def]
    \\ disch_then (mp_tac o SRULE[AllCaseEqs(),PULL_EXISTS])
    \\ fs [SWAP_REVERSE_SYM,MAP_EQ_CONS]
    \\ strip_tac \\ rveq
    \\ simp[dataSemTheory.do_app_def, dataSemTheory.do_space_def,
            dataSemTheory.do_app_aux_def, dataSemTheory.do_stack_def,
            EVAL ``op_space_reset (IntOp Less)``, EVAL ``op_space_reset (IntOp LessEq)``]
    \\ simp[EVAL ``do_int_app Less [Number i'; Number i]``,
            EVAL ``do_int_app LessEq [Number i'; Number i]``]
    \\ simp[EVAL ``op_space_reset (IntOp Less)``, EVAL ``op_space_reset (IntOp LessEq)``]
    \\ fs [set_var_def,lookup_insert,integerTheory.int_gt,integerTheory.int_ge]
    \\ fs [state_rel_def]
    \\ fs [EVAL ``(bvl_to_bvi (bvi_to_bvl r) r).refs``]
    \\ fs [EVAL ``(bvl_to_bvi (bvi_to_bvl r) r).ffi``]
    \\ fs [EVAL ``(bvl_to_bvi (bvi_to_bvl r) r).global``]
    \\ fs [EVAL ``(bvl_to_bvi (bvi_to_bvl r) r).ptr_eq_oracle``]
    \\ fs [var_corr_def,get_var_def,lookup_insert,bvlSemTheory.Boolv_def,
           backend_commonTheory.bool_to_tag_def,
           backend_commonTheory.true_tag_def,
           backend_commonTheory.false_tag_def]
    \\ rveq \\ fs [] \\ rveq \\ fs []
    \\ unabbrev_all_tac
    \\ fs [lookup_inter_alt,map_insert,lookup_map, lookup_insert,data_to_bvi_v_def]
    \\ conj_tac >- ( fs[bvl_to_bvi_def] )
    \\ rpt strip_tac
    THEN1 (full_simp_tac(srw_ss())[LIST_REL_EL_EQN,var_corr_def, get_var_def,lookup_insert]
           \\ REPEAT STRIP_TAC
           \\ Q.MATCH_ASSUM_RENAME_TAC `l < LENGTH env`
           \\ IF_CASES_TAC \\ fs []
           \\ res_tac THEN1 (qpat_assum `EL l corr = n1` assume_tac \\ fs [])
           \\ fs [domain_lookup,lookup_list_to_num_set]
           \\ METIS_TAC [MEM_EL])
    THEN1 (
      qmatch_goalsub_rename_tac `local_index < n1 + 1`
      \\ Cases_on `local_index = n1` \\ full_simp_tac(srw_ss())[]
      \\ UNABBREV_ALL_TAC
      \\ full_simp_tac(srw_ss())[lookup_insert,lookup_inter_EQ, lookup_list_to_num_set]
      \\ RES_TAC \\ DECIDE_TAC)
    THEN1 (
      qmatch_asmsub_rename_tac `lookup local_index t1.locals = SOME _`
      \\ `local_index <> n1` by
        (REPEAT STRIP_TAC \\ RES_TAC \\ full_simp_tac(srw_ss())[] \\ NO_TAC)
      \\ full_simp_tac(srw_ss())[] \\ UNABBREV_ALL_TAC
      \\ full_simp_tac(srw_ss())[lookup_insert,lookup_inter_EQ, lookup_list_to_num_set]
      \\ CCONTR_TAC \\ full_simp_tac(srw_ss())[]
      \\ fs [lookup_list_to_num_set,domain_lookup])
    THEN1 (POP_ASSUM MP_TAC \\ Cases_on `jump_exc t1` \\ full_simp_tac(srw_ss())[]
           \\ IMP_RES_TAC jump_exc_IMP
           \\ POP_ASSUM MP_TAC \\ POP_ASSUM MP_TAC
           \\ full_simp_tac(srw_ss())[jump_exc_def]))
    \\ Cases_on `op = IntOp GreaterEq` >-
  (fs [dataLangTheory.op_requires_names_def, dataLangTheory.op_space_reset_def]
    \\ fs [dataSemTheory.evaluate_def,cut_state_opt_def]
    \\ fs [cut_state_def,cut_env_def,domain_map]
    \\ fs[domain_list_insert2,domain_list_to_num_set2]
    \\ fs [dataLangTheory.op_requires_names_def]
    \\ imp_res_tac get_vars_reverse \\ fs []
    \\ qpat_x_assum `bviSem$do_app _ _ _ = _` mp_tac
    \\ simp [bviSemTheory.do_app_def,bviSemTheory.do_app_aux_def,
             bvlSemTheory.do_app_def,oneline bvlSemTheory.do_int_app_def]
    \\ disch_then (mp_tac o SRULE[AllCaseEqs(),PULL_EXISTS])
    \\ fs [SWAP_REVERSE_SYM,MAP_EQ_CONS]
    \\ strip_tac \\ rveq
    \\ simp[dataSemTheory.do_app_def, dataSemTheory.do_space_def,
            dataSemTheory.do_app_aux_def, dataSemTheory.do_stack_def,
            EVAL ``op_space_reset (IntOp Less)``, EVAL ``op_space_reset (IntOp LessEq)``]
    \\ simp[EVAL ``do_int_app Less [Number i'; Number i]``,
            EVAL ``do_int_app LessEq [Number i'; Number i]``]
    \\ simp[EVAL ``op_space_reset (IntOp Less)``, EVAL ``op_space_reset (IntOp LessEq)``]
    \\ fs [set_var_def,lookup_insert,integerTheory.int_gt,integerTheory.int_ge]
    \\ fs [state_rel_def]
    \\ fs [EVAL ``(bvl_to_bvi (bvi_to_bvl r) r).refs``]
    \\ fs [EVAL ``(bvl_to_bvi (bvi_to_bvl r) r).ffi``]
    \\ fs [EVAL ``(bvl_to_bvi (bvi_to_bvl r) r).global``]
    \\ fs [EVAL ``(bvl_to_bvi (bvi_to_bvl r) r).ptr_eq_oracle``]
    \\ fs [var_corr_def,get_var_def,lookup_insert,bvlSemTheory.Boolv_def,
           backend_commonTheory.bool_to_tag_def,
           backend_commonTheory.true_tag_def,
           backend_commonTheory.false_tag_def]
    \\ rveq \\ fs [] \\ rveq \\ fs []
    \\ unabbrev_all_tac
    \\ fs [lookup_inter_alt,map_insert,lookup_map, lookup_insert,data_to_bvi_v_def]
    \\ conj_tac >- ( fs[bvl_to_bvi_def] )
    \\ rpt strip_tac
    THEN1 (full_simp_tac(srw_ss())[LIST_REL_EL_EQN,var_corr_def, get_var_def,lookup_insert]
           \\ REPEAT STRIP_TAC
           \\ Q.MATCH_ASSUM_RENAME_TAC `l < LENGTH env`
           \\ IF_CASES_TAC \\ fs []
           \\ res_tac THEN1 (qpat_assum `EL l corr = n1` assume_tac \\ fs [])
           \\ fs [domain_lookup,lookup_list_to_num_set]
           \\ METIS_TAC [MEM_EL])
    THEN1 (
      qmatch_goalsub_rename_tac `local_index < n1 + 1`
      \\ Cases_on `local_index = n1` \\ full_simp_tac(srw_ss())[]
      \\ UNABBREV_ALL_TAC
      \\ full_simp_tac(srw_ss())[lookup_insert,lookup_inter_EQ, lookup_list_to_num_set]
      \\ RES_TAC \\ DECIDE_TAC)
    THEN1 (
      qmatch_asmsub_rename_tac `lookup local_index t1.locals = SOME _`
      \\ `local_index <> n1` by
        (REPEAT STRIP_TAC \\ RES_TAC \\ full_simp_tac(srw_ss())[] \\ NO_TAC)
      \\ full_simp_tac(srw_ss())[] \\ UNABBREV_ALL_TAC
      \\ full_simp_tac(srw_ss())[lookup_insert,lookup_inter_EQ, lookup_list_to_num_set]
      \\ CCONTR_TAC \\ full_simp_tac(srw_ss())[]
      \\ fs [lookup_list_to_num_set,domain_lookup])
    THEN1 (POP_ASSUM MP_TAC \\ Cases_on `jump_exc t1` \\ full_simp_tac(srw_ss())[]
           \\ IMP_RES_TAC jump_exc_IMP
           \\ POP_ASSUM MP_TAC \\ POP_ASSUM MP_TAC
           \\ full_simp_tac(srw_ss())[jump_exc_def]))
    \\ Cases_on `op = WordOp (WordTest W8 (Compare Gt))` >-
  (fs []
    \\ fs [dataLangTheory.op_requires_names_def, dataLangTheory.op_space_reset_def,
           data_spaceTheory.op_space_req_def]
    \\ fs [dataSemTheory.evaluate_def,cut_state_opt_def,
           dataLangTheory.op_requires_names_def, dataLangTheory.op_space_reset_def]
    \\ fs [cut_state_def,cut_env_def,domain_map, dataLangTheory.op_requires_names_def]
    \\ imp_res_tac get_vars_reverse \\ fs []
    \\ qpat_x_assum `bviSem$do_app _ _ _ = _` mp_tac
    \\ simp [bviSemTheory.do_app_def,bviSemTheory.do_app_aux_def,
             oneline bvlSemTheory.do_word_app_def,AllCaseEqs(),PULL_EXISTS,
             bvlSemTheory.do_app_def,oneline bvlSemTheory.do_int_app_def]
    \\ fs [SWAP_REVERSE_SYM,MAP_EQ_CONS]
    \\ rpt strip_tac \\ rveq
    \\ simp[dataSemTheory.do_app_def, dataSemTheory.do_space_def,
            dataSemTheory.do_app_aux_def, dataSemTheory.do_stack_def,
            EVAL ``op_space_reset (WordOp (WordTest W8 (Compare Lt)))``,
            EVAL ``op_space_reset (WordOp (WordTest W8 (Compare Leq)))``,
            EVAL ``op_space_req (WordOp (WordTest W8 (Compare Lt))) 2``,
            EVAL ``op_space_req (WordOp (WordTest W8 (Compare Leq))) 2``]
    \\ simp[EVAL ``do_word_app (WordTest W8 (Compare Lt)) [Number i'; Number i]``,
            EVAL ``do_word_app (WordTest W8 (Compare Leq)) [Number i'; Number i]``]
    \\ fs [set_var_def,lookup_insert,integerTheory.int_gt,integerTheory.int_ge]
    \\ fs [state_rel_def]
    \\ fs [EVAL ``(bvl_to_bvi (bvi_to_bvl r) r).refs``]
    \\ fs [EVAL ``(bvl_to_bvi (bvi_to_bvl r) r).ffi``]
    \\ fs [EVAL ``(bvl_to_bvi (bvi_to_bvl r) r).global``]
    \\ fs [EVAL ``(bvl_to_bvi (bvi_to_bvl r) r).ptr_eq_oracle``]
    \\ fs [var_corr_def,get_var_def,lookup_insert,bvlSemTheory.Boolv_def,
           backend_commonTheory.bool_to_tag_def,
           backend_commonTheory.true_tag_def,
           backend_commonTheory.false_tag_def]
    \\ rveq \\ fs [] \\ rveq \\ fs []
    \\ unabbrev_all_tac
    \\ fs [ lookup_inter_alt,map_insert,lookup_map, lookup_insert,data_to_bvi_v_def]
    \\ conj_tac >- ( fs[bvl_to_bvi_def] )
    \\ rpt strip_tac
    THEN1 (full_simp_tac(srw_ss())[LIST_REL_EL_EQN,var_corr_def, get_var_def,lookup_insert]
           \\ REPEAT STRIP_TAC
           \\ Q.MATCH_ASSUM_RENAME_TAC `l < LENGTH env`
           \\ IF_CASES_TAC \\ fs []
           \\ res_tac THEN1 (qpat_assum `EL l corr = n1` assume_tac \\ fs [])
           \\ fs [domain_lookup,lookup_list_to_num_set]
           \\ METIS_TAC [MEM_EL])
    THEN1 (
      qmatch_goalsub_rename_tac `local_index < n1 + 1`
      \\ Cases_on `local_index = n1` \\ full_simp_tac(srw_ss())[]
      \\ UNABBREV_ALL_TAC
      \\ full_simp_tac(srw_ss())[lookup_insert,lookup_inter_EQ, lookup_list_to_num_set]
      \\ RES_TAC \\ DECIDE_TAC)
    THEN1 (
      qmatch_asmsub_rename_tac `lookup local_index t1.locals = SOME _`
      \\ `local_index <> n1` by
        (REPEAT STRIP_TAC \\ RES_TAC \\ full_simp_tac(srw_ss())[] \\ NO_TAC)
      \\ full_simp_tac(srw_ss())[] \\ UNABBREV_ALL_TAC
      \\ full_simp_tac(srw_ss())[lookup_insert,lookup_inter_EQ, lookup_list_to_num_set]
      \\ CCONTR_TAC \\ full_simp_tac(srw_ss())[]
      \\ fs [lookup_list_to_num_set,domain_lookup])
    THEN1 (POP_ASSUM MP_TAC \\ Cases_on `jump_exc t1` \\ full_simp_tac(srw_ss())[]
           \\ IMP_RES_TAC jump_exc_IMP
           \\ POP_ASSUM MP_TAC \\ POP_ASSUM MP_TAC
           \\ full_simp_tac(srw_ss())[jump_exc_def]))
    \\ Cases_on `op = WordOp (WordTest W8 (Compare Geq))` >-
  (fs []
    \\ fs [dataLangTheory.op_requires_names_def, dataLangTheory.op_space_reset_def,
           data_spaceTheory.op_space_req_def]
    \\ fs [dataSemTheory.evaluate_def,cut_state_opt_def,
           dataLangTheory.op_requires_names_def, dataLangTheory.op_space_reset_def]
    \\ fs [cut_state_def,cut_env_def,domain_map, dataLangTheory.op_requires_names_def]
    \\ imp_res_tac get_vars_reverse \\ fs []
    \\ qpat_x_assum `bviSem$do_app _ _ _ = _` mp_tac
    \\ simp [bviSemTheory.do_app_def,bviSemTheory.do_app_aux_def,
             oneline bvlSemTheory.do_word_app_def,AllCaseEqs(),PULL_EXISTS,
             bvlSemTheory.do_app_def,oneline bvlSemTheory.do_int_app_def]
    \\ fs [SWAP_REVERSE_SYM,MAP_EQ_CONS]
    \\ rpt strip_tac \\ rveq
    \\ simp[dataSemTheory.do_app_def, dataSemTheory.do_space_def,
            dataSemTheory.do_app_aux_def, dataSemTheory.do_stack_def,
            EVAL ``op_space_reset (WordOp (WordTest W8 (Compare Lt)))``,
            EVAL ``op_space_reset (WordOp (WordTest W8 (Compare Leq)))``,
            EVAL ``op_space_req (WordOp (WordTest W8 (Compare Lt))) 2``,
            EVAL ``op_space_req (WordOp (WordTest W8 (Compare Leq))) 2``]
    \\ simp[EVAL ``do_word_app (WordTest W8 (Compare Lt)) [Number i'; Number i]``,
            EVAL ``do_word_app (WordTest W8 (Compare Leq)) [Number i'; Number i]``]
    \\ fs [set_var_def,lookup_insert,integerTheory.int_gt,integerTheory.int_ge]
    \\ fs [state_rel_def]
    \\ fs [EVAL ``(bvl_to_bvi (bvi_to_bvl r) r).refs``]
    \\ fs [EVAL ``(bvl_to_bvi (bvi_to_bvl r) r).ffi``]
    \\ fs [EVAL ``(bvl_to_bvi (bvi_to_bvl r) r).global``]
    \\ fs [EVAL ``(bvl_to_bvi (bvi_to_bvl r) r).ptr_eq_oracle``]
    \\ fs [var_corr_def,get_var_def,lookup_insert,bvlSemTheory.Boolv_def,
           backend_commonTheory.bool_to_tag_def,
           backend_commonTheory.true_tag_def,
           backend_commonTheory.false_tag_def]
    \\ rveq \\ fs [] \\ rveq \\ fs []
    \\ unabbrev_all_tac
    \\ fs [ lookup_inter_alt,map_insert,lookup_map, lookup_insert,data_to_bvi_v_def]
    \\ conj_tac >- ( fs[bvl_to_bvi_def] )
    \\ rpt strip_tac
    THEN1 (full_simp_tac(srw_ss())[LIST_REL_EL_EQN,var_corr_def, get_var_def,lookup_insert]
           \\ REPEAT STRIP_TAC
           \\ Q.MATCH_ASSUM_RENAME_TAC `l < LENGTH env`
           \\ IF_CASES_TAC \\ fs []
           \\ res_tac THEN1 (qpat_assum `EL l corr = n1` assume_tac \\ fs [])
           \\ fs [domain_lookup,lookup_list_to_num_set]
           \\ METIS_TAC [MEM_EL])
    THEN1 (
      qmatch_goalsub_rename_tac `local_index < n1 + 1`
      \\ Cases_on `local_index = n1` \\ full_simp_tac(srw_ss())[]
      \\ UNABBREV_ALL_TAC
      \\ full_simp_tac(srw_ss())[lookup_insert,lookup_inter_EQ, lookup_list_to_num_set]
      \\ RES_TAC \\ DECIDE_TAC)
    THEN1 (
      qmatch_asmsub_rename_tac `lookup local_index t1.locals = SOME _`
      \\ `local_index <> n1` by
        (REPEAT STRIP_TAC \\ RES_TAC \\ full_simp_tac(srw_ss())[] \\ NO_TAC)
      \\ full_simp_tac(srw_ss())[] \\ UNABBREV_ALL_TAC
      \\ full_simp_tac(srw_ss())[lookup_insert,lookup_inter_EQ, lookup_list_to_num_set]
      \\ CCONTR_TAC \\ full_simp_tac(srw_ss())[]
      \\ fs [lookup_list_to_num_set,domain_lookup])
    THEN1 (POP_ASSUM MP_TAC \\ Cases_on `jump_exc t1` \\ full_simp_tac(srw_ss())[]
           \\ IMP_RES_TAC jump_exc_IMP
           \\ POP_ASSUM MP_TAC \\ POP_ASSUM MP_TAC
           \\ full_simp_tac(srw_ss())[jump_exc_def]))
    \\ Cases_on`op = MemOp XorByte` >-
  (fs[dataLangTheory.op_requires_names_def]
      \\ qhdtm_x_assum`bviSem$do_app`mp_tac
      \\ simp[bviSemTheory.do_app_def,bviSemTheory.do_app_aux_def,closSemTheory.case_eq_thms]
      \\ strip_tac \\ rveq \\ fs[pair_case_eq,domain_map] \\ rw[]
      \\ simp[dataSemTheory.evaluate_def,cut_state_opt_def,cut_state_def,cut_env_def]
      \\ fs[dataSemTheory.do_app_def,do_space_def,dataLangTheory.op_space_reset_def,
            data_spaceTheory.op_space_req_def,dataSemTheory.do_app_aux_def]
      \\ fs[dataLangTheory.op_requires_names_def]
      \\ fs[state_rel_def,code_rel_def]
      \\ fs [ bvlSemTheory.do_app_def
              , bvlSemTheory.case_eq_thms
              , case_eq_thms
              , pair_case_eq,SWAP_REVERSE_SYM,lookup_map]
      \\ ntac 5 (rfs [MAP_EQ_CONS])
      \\ fs [v_to_words_eq,data_to_bvi_v_eq]
      \\ `get_vars (REVERSE vs) t2.locals = SOME (REVERSE arg_values)` by
           (qpat_x_assum `get_vars (REVERSE vs) env1 = _` mp_tac
            \\ simp[Abbr`env1`] \\ strip_tac \\ imp_res_tac get_vars_inter \\ fs[])
      \\ fs[]
      \\ fs [v_to_words_eq,data_to_bvi_v_eq]
      \\ IMP_RES_TAC data_to_bvi_v_eq \\ rveq
      \\ fs [lookup_map,case_eq_thms]
      \\ IMP_RES_TAC data_to_bvi_eq_ByteArray \\ rveq
      \\ fs [ set_var_def,bvl_to_bvi_id,lookup_insert
              , lookup_map,map_insert]
      \\ fs[bvi_to_bvl_def,bvl_to_bvi_def
            ,bviSemTheory.state_component_equality
            , data_to_bvi_ref_def]
      \\ conj_tac >- rw [FLOOKUP_UPDATE, data_to_bvi_ref_def]
      \\ conj_tac >- ( rw[Abbr`env1`,lookup_inter_EQ] )
      \\ fs [ var_corr_def,data_to_bvi_v_Unit,get_var_def,lookup_insert
              , lookup_map,bvlPropsTheory.case_eq_thms
              , LENGTH_MAP,LIST_REL_LENGTH,lookup_map]
      \\ fs[] \\ rveq
      \\ fs[] \\ rveq
      \\ conj_tac >- (
        fs[LIST_REL_EL_EQN]
        \\ rw[Abbr`env1`,lookup_inter_EQ,lookup_list_to_num_set]
        \\ METIS_TAC[MEM_EL,prim_recTheory.LESS_REFL] )
      \\ conj_tac >- (
        rw[Abbr`env1`,lookup_inter_EQ,lookup_list_to_num_set]
        \\ res_tac \\ fs[] )
      \\ conj_tac >- (
        fs[Abbr`env1`,lookup_inter_EQ,lookup_list_to_num_set]
        \\ METIS_TAC[prim_recTheory.LESS_REFL] )
      \\ rw[] \\ res_tac
      \\ fs[jump_exc_def,dataSemTheory.do_stack_def]
      \\ TOP_CASE_TAC \\ fs[]
      \\ TOP_CASE_TAC \\ fs[])
    \\ Cases_on`∃test. op = MemOp (StringCmp test)` >-
  (fs[dataLangTheory.op_requires_names_def]
      \\ qhdtm_x_assum`bviSem$do_app`mp_tac
      \\ simp[bviSemTheory.do_app_def,bviSemTheory.do_app_aux_def,closSemTheory.case_eq_thms]
      \\ strip_tac \\ rveq \\ fs[pair_case_eq,domain_map] \\ rw[]
      \\ simp[dataSemTheory.evaluate_def,cut_state_opt_def,cut_state_def,cut_env_def]
      \\ fs[dataSemTheory.do_app_def,do_space_def,dataLangTheory.op_space_reset_def,
            data_spaceTheory.op_space_req_def,dataSemTheory.do_app_aux_def]
      \\ fs[dataLangTheory.op_requires_names_def]
      \\ fs[state_rel_def,code_rel_def]
      \\ fs [ bvlSemTheory.do_app_def
              , bvlSemTheory.case_eq_thms
              , case_eq_thms
              , pair_case_eq,SWAP_REVERSE_SYM,lookup_map]
      \\ ntac 5 (rfs [MAP_EQ_CONS])
      \\ fs [v_to_words_eq,data_to_bvi_v_eq]
      \\ `get_vars (REVERSE vs) t2.locals = SOME (REVERSE arg_values)` by
           (qpat_x_assum `get_vars (REVERSE vs) env1 = _` mp_tac
            \\ simp[Abbr`env1`] \\ strip_tac \\ imp_res_tac get_vars_inter \\ fs[])
      \\ fs[]
      \\ fs [v_to_words_eq,data_to_bvi_v_eq]
      \\ IMP_RES_TAC data_to_bvi_v_eq \\ rveq
      \\ fs [lookup_map,case_eq_thms]
      \\ IMP_RES_TAC data_to_bvi_eq_ByteArray \\ rveq
      \\ IF_CASES_TAC >- gvs []
      \\ fs [ set_var_def,bvl_to_bvi_id,lookup_insert
              , lookup_map,map_insert]
      \\ fs[bvi_to_bvl_def,bvl_to_bvi_def
            ,bviSemTheory.state_component_equality
            , data_to_bvi_ref_def]
      \\ conj_tac >- ( rw[Abbr`env1`,lookup_inter_EQ] )
      \\ fs [ var_corr_def,get_var_def,lookup_insert, lookup_map,data_to_bvi_v_def,
              bvlSemTheory.Boolv_def,bvlPropsTheory.case_eq_thms,
              LENGTH_MAP,LIST_REL_LENGTH]
      \\ fs[] \\ rveq
      \\ fs[] \\ rveq
      \\ conj_tac >- (
        fs[LIST_REL_EL_EQN]
        \\ rw[Abbr`env1`,lookup_inter_EQ,lookup_list_to_num_set]
        \\ METIS_TAC[MEM_EL,prim_recTheory.LESS_REFL] )
      \\ conj_tac >- (
        rw[Abbr`env1`,lookup_inter_EQ,lookup_list_to_num_set]
        \\ res_tac \\ fs[] )
      \\ conj_tac >- (
        fs[Abbr`env1`,lookup_inter_EQ,lookup_list_to_num_set]
        \\ METIS_TAC[prim_recTheory.LESS_REFL] )
      \\ rw[] \\ res_tac
      \\ fs[jump_exc_def,dataSemTheory.do_stack_def]
      \\ TOP_CASE_TAC \\ fs[]
      \\ TOP_CASE_TAC \\ fs[])
    \\ Cases_on `op = MemOp (CopyByte F)` >-
  (fs[dataLangTheory.op_requires_names_def]
      \\ qhdtm_x_assum`bviSem$do_app`mp_tac
      \\ simp[bviSemTheory.do_app_def,bviSemTheory.do_app_aux_def,closSemTheory.case_eq_thms]
      \\ strip_tac \\ rveq \\ fs[pair_case_eq,domain_map] \\ rw[]
      \\ simp[dataSemTheory.evaluate_def,cut_state_opt_def,cut_state_def,cut_env_def]
      \\ fs[dataSemTheory.do_app_def,do_space_def,dataLangTheory.op_space_reset_def,
            data_spaceTheory.op_space_req_def,dataSemTheory.do_app_aux_def]
      \\ fs[dataLangTheory.op_requires_names_def]
      \\ fs[state_rel_def,code_rel_def]
      \\ fs [ bvlSemTheory.do_app_def
              , bvlSemTheory.case_eq_thms
              , case_eq_thms
              , pair_case_eq,SWAP_REVERSE_SYM,lookup_map]
      \\ ntac 5 (rfs [MAP_EQ_CONS])
      \\ fs [v_to_words_eq,data_to_bvi_v_eq]
      \\ `get_vars (REVERSE vs) t2.locals = SOME (REVERSE arg_values)` by
           (qpat_x_assum `get_vars (REVERSE vs) env1 = _` mp_tac
            \\ simp[Abbr`env1`] \\ strip_tac \\ imp_res_tac get_vars_inter \\ fs[])
      \\ fs[]
      \\ fs [v_to_words_eq,data_to_bvi_v_eq]
      \\ IMP_RES_TAC data_to_bvi_v_eq \\ rveq
      \\ fs [lookup_map,case_eq_thms]
      \\ IMP_RES_TAC data_to_bvi_eq_ByteArray \\ rveq
      \\ fs [ set_var_def,bvl_to_bvi_id,lookup_insert
              , lookup_map,map_insert]
      \\ fs[bvi_to_bvl_def,bvl_to_bvi_def
            ,bviSemTheory.state_component_equality
            , data_to_bvi_ref_def]
      \\ conj_tac >- rw [FLOOKUP_UPDATE, data_to_bvi_ref_def]
      \\ conj_tac >- ( rw[Abbr`env1`,lookup_inter_EQ] )
      \\ fs [ var_corr_def,data_to_bvi_v_Unit,get_var_def,lookup_insert
              , lookup_map,bvlPropsTheory.case_eq_thms
              , LENGTH_MAP,LIST_REL_LENGTH,lookup_map]
      \\ fs[] \\ rveq
      \\ fs[] \\ rveq
      \\ conj_tac >- (
        fs[LIST_REL_EL_EQN]
        \\ rw[Abbr`env1`,lookup_inter_EQ,lookup_list_to_num_set]
        \\ METIS_TAC[MEM_EL,prim_recTheory.LESS_REFL] )
      \\ conj_tac >- (
        rw[Abbr`env1`,lookup_inter_EQ,lookup_list_to_num_set]
        \\ res_tac \\ fs[] )
      \\ conj_tac >- (
        fs[Abbr`env1`,lookup_inter_EQ,lookup_list_to_num_set]
        \\ METIS_TAC[prim_recTheory.LESS_REFL] )
      \\ rw[] \\ res_tac
      \\ fs[jump_exc_def,dataSemTheory.do_stack_def]
      \\ TOP_CASE_TAC \\ fs[]
      \\ TOP_CASE_TAC \\ fs[])
    \\ Cases_on `op = ThunkOp ForceThunk` \\ gvs [] >-
  (gvs [bviSemTheory.do_app_def, bvlSemTheory.do_app_def,
           bviSemTheory.do_app_aux_def, AllCaseEqs()])
    \\ fs []
    \\ fs[bviSemTheory.state_component_equality] \\ rveq
    \\ Cases_on `op_requires_names op`
    \\ full_simp_tac(srw_ss())[evaluate_def,cut_state_opt_def,
                               cut_state_def,cut_env_def,domain_map]
    \\ full_simp_tac(srw_ss())[dataSemTheory.do_app_def,do_space_def,LET_THM]
    \\ simp[]
    \\ full_simp_tac(srw_ss())[get_var_def,set_var_def]
    \\ full_simp_tac(srw_ss())[call_env_def,flush_state_def]
    \\ full_simp_tac(srw_ss())[state_rel_def]
    \\ IMP_RES_TAC do_app_code \\ full_simp_tac(srw_ss())[]
    \\ IMP_RES_TAC do_app_oracle \\ full_simp_tac(srw_ss())[]
    \\ IMP_RES_TAC compile_LESS_EQ \\ full_simp_tac(srw_ss())[lookup_insert]
    THEN1 (
      `get_vars (REVERSE vs) t2.locals = SOME (REVERSE arg_values)` by
         (qpat_x_assum `get_vars (REVERSE vs) env1 = _` mp_tac
          \\ simp[Abbr`env1`] \\ strip_tac \\ imp_res_tac get_vars_inter \\ fs[])
      \\ `~op_space_reset op ==> !arity. op_space_req op arity = 0` by (
        rfs [dataLangTheory.op_space_reset_def,
             dataLangTheory.op_requires_names_def]
        \\ gvs [data_spaceTheory.op_space_req_def])
      \\ Cases_on `op_space_reset op`
      \\ (
        fs [do_stack_def,state_fupdcanon]
        \\ qmatch_goalsub_abbrev_tac `do_app_aux op (REVERSE arg_values) st0`
        \\ `state_rel r st0` by (unabbrev_all_tac \\ fs[state_rel_def])
        \\ first_assum (mp_then Any mp_tac data_to_bvi_do_app)
        \\ rpt (disch_then (first_assum o mp_then Any mp_tac))
        \\ rw []
        \\ rfs [dataLangTheory.op_space_reset_def
                ,code_rel_def, do_stack_def
                ,state_rel_def]
        \\ IMP_RES_TAC do_app_aux_const \\ fs [lookup_insert]
        \\ fs[Abbr`st0`]
        \\ REPEAT STRIP_TAC
        THEN1 (
          qmatch_goalsub_rename_tac `lookup local_index env1 = NONE`
          \\ UNABBREV_ALL_TAC \\ full_simp_tac(srw_ss())[lookup_inter_EQ,lookup_insert]
          \\ `n1 <= local_index` by DECIDE_TAC \\ `local_index <> n1` by DECIDE_TAC \\
          full_simp_tac(srw_ss())[])
        THEN1 (
          full_simp_tac(srw_ss())[LIST_REL_EL_EQN,var_corr_def,
                                       get_var_def,lookup_insert]
          \\ REPEAT STRIP_TAC
          \\ Q.MATCH_ASSUM_RENAME_TAC `l < LENGTH env_values`
          \\ `n1 <= n1 /\ l < LENGTH corr` by DECIDE_TAC
          \\ `lookup n1 t2.locals = NONE` by METIS_TAC []
          \\ `EL l corr <> n1`
                 by (RES_TAC \\ CCONTR_TAC \\ fs [lookup_map] \\ fs [])
          \\ RES_TAC \\ CCONTR_TAC \\ full_simp_tac(srw_ss())[]
          \\ UNABBREV_ALL_TAC \\ fs [lookup_map,lookup_insert]
          \\ qmatch_asmsub_rename_tac
            `lookup (EL l corr) t2.locals = SOME retained_value`
          \\ qpat_x_assum `!v. _ = SOME v ==> _ <> data_to_bvi_v v`
            (qspec_then `retained_value` assume_tac)
          \\ rfs[lookup_inter_EQ,lookup_list_to_num_set]
          \\ full_simp_tac(srw_ss())[] \\ METIS_TAC [MEM_EL])
        THEN1 (
          qmatch_goalsub_rename_tac `local_index < n1 + 1`
          \\ pop_assum mp_tac \\
          Cases_on `local_index = n1` \\ full_simp_tac(srw_ss())[] \\ UNABBREV_ALL_TAC
          \\ rfs[lookup_insert,lookup_inter_EQ,
                      lookup_list_to_num_set]
          \\ simp[SF CONJ_ss]
          \\ DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC)
          \\ RES_TAC \\ DECIDE_TAC)
        THEN1 (
          qmatch_asmsub_rename_tac `lookup local_index t1.locals = SOME _`
          \\ `local_index <> n1` by (
            REPEAT STRIP_TAC \\ RES_TAC
            \\ full_simp_tac(srw_ss())[] \\ NO_TAC)
          \\ full_simp_tac(srw_ss())[] \\ UNABBREV_ALL_TAC
          \\ full_simp_tac(srw_ss())[lookup_insert,lookup_inter_EQ,
                                     lookup_list_to_num_set]
          \\ CCONTR_TAC \\ full_simp_tac(srw_ss())[])
        THEN1 (
          POP_ASSUM MP_TAC \\ Cases_on `jump_exc t1` \\ full_simp_tac(srw_ss())[]
          \\ IMP_RES_TAC jump_exc_IMP
          \\ POP_ASSUM MP_TAC \\ POP_ASSUM MP_TAC
          \\ full_simp_tac(srw_ss())[jump_exc_def])
        \\ full_simp_tac(srw_ss())[var_corr_def,get_var_def,lookup_map]))
    \\ rveq
    \\ imp_res_tac get_vars_reverse
    \\ imp_res_tac get_vars_IMP_LENGTH \\ full_simp_tac (srw_ss()) []
    \\ Cases_on `op_space_req op (LENGTH vs) = 0`
    \\ full_simp_tac(srw_ss())[evaluate_def,dataLangTheory.op_requires_names_def]
    \\ full_simp_tac(srw_ss())[evaluate_def,cut_state_opt_def,
                               cut_state_def,cut_env_def]
    \\ full_simp_tac(srw_ss())[dataSemTheory.do_app_def,do_space_def,LET_DEF]
    \\ full_simp_tac(srw_ss())[get_var_def,set_var_def]
    \\ full_simp_tac(srw_ss())[call_env_def,flush_state_def]
    \\ full_simp_tac(srw_ss())[state_rel_def] \\ IMP_RES_TAC do_app_code
    \\ full_simp_tac(srw_ss())[]
    \\ IMP_RES_TAC compile_LESS_EQ \\ full_simp_tac(srw_ss())[lookup_insert]
    >- (
      `state_rel r t2` by fs[state_rel_def]
      \\ first_assum (mp_then Any mp_tac data_to_bvi_do_app)
      \\ rpt (disch_then (first_assum o mp_then Any mp_tac))
      \\ rw []
      \\ rfs [dataLangTheory.op_space_reset_def
              ,code_rel_def, do_stack_def
              ,state_rel_def]
      \\ qmatch_goalsub_abbrev_tac `state_stack_max_fupd (K SMX0)
                                   (state_safe_for_space_fupd (K SAFE0) _)`
      \\ drule_then (qspecl_then [`SMX0`,`SAFE0`,`t2.peak_heap_length`] assume_tac)
                    do_app_aux_sm_safe_peak_swap
      \\ IMP_RES_TAC do_app_aux_const \\ fs [lookup_insert]
      \\ REPEAT STRIP_TAC
      THEN1 (
        full_simp_tac(srw_ss())[LIST_REL_EL_EQN,
                                     var_corr_def,get_var_def,lookup_insert]
        \\ REPEAT STRIP_TAC
        \\ rename1 `l1 < LENGTH corr`
        \\ FULL_SIMP_TAC std_ss []
        \\ `n1 <= n1 /\ l1 < LENGTH corr` by DECIDE_TAC
        \\ `lookup n1 t2.locals = NONE` by METIS_TAC []
        \\ `EL l1 corr <> n1`
               by (RES_TAC \\ CCONTR_TAC \\ fs [lookup_map] \\ fs [])
        \\ RES_TAC \\ CCONTR_TAC \\ full_simp_tac(srw_ss())[]
        \\ UNABBREV_ALL_TAC \\ fs [lookup_map,lookup_insert]
        \\ qmatch_asmsub_rename_tac
          `lookup (EL l1 corr) t2.locals = SOME retained_value`
        \\ qpat_x_assum `!v. _ = SOME v ==> _ <> data_to_bvi_v v`
          (qspec_then `retained_value` assume_tac)
        \\ rfs[lookup_inter_EQ,lookup_list_to_num_set]
        \\ full_simp_tac(srw_ss())[] \\ METIS_TAC [MEM_EL])
      THEN1 (
        qmatch_goalsub_rename_tac `local_index < n1 + 1`
        \\ Cases_on `local_index = n1` \\ full_simp_tac(srw_ss())[] \\ UNABBREV_ALL_TAC
        \\ full_simp_tac(srw_ss())[lookup_insert,lookup_inter_EQ,
                                        lookup_list_to_num_set]
        \\ RES_TAC \\ DECIDE_TAC)
      THEN1 (
        qmatch_asmsub_rename_tac `lookup local_index t1.locals = SOME _`
        \\ `local_index <> n1` by (
          REPEAT STRIP_TAC \\ RES_TAC
          \\ full_simp_tac(srw_ss())[] \\ NO_TAC)
        \\ full_simp_tac(srw_ss())[] \\ UNABBREV_ALL_TAC
        \\ full_simp_tac(srw_ss())[lookup_insert,
                                   lookup_inter_EQ,lookup_list_to_num_set]
        \\ CCONTR_TAC \\ full_simp_tac(srw_ss())[])
      THEN1 (
        POP_ASSUM MP_TAC \\ Cases_on `jump_exc t1` \\ full_simp_tac(srw_ss())[]
        \\ IMP_RES_TAC jump_exc_IMP
        \\ POP_ASSUM MP_TAC \\ POP_ASSUM MP_TAC
        \\ full_simp_tac(srw_ss())[jump_exc_def])
      \\ full_simp_tac(srw_ss())[var_corr_def,get_var_def,lookup_map])
    \\ `(add_space (t2 with locals := env1)
         (op_space_req op (LENGTH vs))).locals = env1` by (EVAL_TAC \\ fs [])
    \\ fs [] \\ pop_assum kall_tac
    \\ qspecl_then [`t2`,`op_space_req op (LENGTH vs)`,`env1`]
                   (qx_choosel_then [`space_safe`,`allocated_peak`]
                     (fn t => fs [t,lookup_map]))
                   (GEN_ALL consume_space_add_space)
    \\ `state_rel r (t2 with <|locals := env1; space := 0;
                               safe_for_space := space_safe;
                               peak_heap_length := allocated_peak |>)`
      by fs[state_rel_def,lookup_map]
    \\ first_assum (mp_then Any mp_tac data_to_bvi_do_app)
    \\ rpt (disch_then (first_assum o mp_then Any mp_tac))
    \\ rw []
    \\ rfs [dataLangTheory.op_space_reset_def
            ,code_rel_def, do_stack_def
            ,state_rel_def]
    \\ qmatch_goalsub_abbrev_tac `state_stack_max_fupd (K SMX0)
                                 (_ (state_safe_for_space_fupd (K SAFE0) _))`
    \\ drule_then (qspecl_then [`SMX0`,`SAFE0`,`allocated_peak`] assume_tac)
                  do_app_aux_sm_safe_peak_swap
    \\ fs [state_fupdcanon]
    \\ IMP_RES_TAC do_app_aux_const \\ fs [lookup_insert,lookup_map]
    \\ REPEAT STRIP_TAC
    THEN1 (
      qmatch_goalsub_rename_tac `lookup local_index env1 = NONE`
      \\ UNABBREV_ALL_TAC \\ full_simp_tac(srw_ss())[lookup_inter_EQ]
      \\ `n1 <= local_index` by DECIDE_TAC \\ full_simp_tac(srw_ss())[])
    THEN1 (
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN,
                                   var_corr_def,get_var_def,lookup_insert]
      \\ REPEAT STRIP_TAC
      \\ rename1 `l1 < LENGTH corr`
      \\ FULL_SIMP_TAC std_ss []
      \\ `n1 <= n1 /\ l1 < LENGTH corr` by DECIDE_TAC
      \\ `lookup n1 t2.locals = NONE` by METIS_TAC []
      \\ `EL l1 corr <> n1`
             by (RES_TAC \\ CCONTR_TAC \\ fs [lookup_map] \\ fs [])
      \\ RES_TAC \\ CCONTR_TAC \\ full_simp_tac(srw_ss())[]
      \\ UNABBREV_ALL_TAC \\ fs [lookup_map,lookup_insert]
      \\ qmatch_asmsub_rename_tac
        `lookup (EL l1 corr) t2.locals = SOME retained_value`
      \\ qpat_x_assum `!v. _ = SOME v ==> _ <> data_to_bvi_v v`
        (qspec_then `retained_value` assume_tac)
      \\ rfs[lookup_inter_EQ,lookup_list_to_num_set]
      \\ full_simp_tac(srw_ss())[] \\ METIS_TAC [MEM_EL])
    THEN1 (
      qmatch_goalsub_rename_tac `local_index < n1 + 1`
      \\ Cases_on `local_index = n1` \\ full_simp_tac(srw_ss())[] \\ UNABBREV_ALL_TAC
      \\ full_simp_tac(srw_ss())[lookup_insert,lookup_inter_EQ,lookup_list_to_num_set]
      \\ RES_TAC \\ DECIDE_TAC)
    THEN1 (
      qmatch_asmsub_rename_tac `lookup local_index t1.locals = SOME _`
      \\ `local_index <> n1` by (REPEAT STRIP_TAC \\ RES_TAC \\ full_simp_tac(srw_ss())[] \\ NO_TAC)
      \\ full_simp_tac(srw_ss())[] \\ UNABBREV_ALL_TAC
      \\ full_simp_tac(srw_ss())[lookup_insert,lookup_inter_EQ,lookup_list_to_num_set]
      \\ CCONTR_TAC \\ full_simp_tac(srw_ss())[])
    THEN1 (
      POP_ASSUM MP_TAC \\ Cases_on `jump_exc t1` \\ full_simp_tac(srw_ss())[]
      \\ IMP_RES_TAC jump_exc_IMP
      \\ POP_ASSUM MP_TAC \\ POP_ASSUM MP_TAC
      \\ full_simp_tac(srw_ss())[jump_exc_def])
    \\ full_simp_tac(srw_ss())[var_corr_def,get_var_def,lookup_map]))
QED

Resume compile_correct[Tick]:
   (note_tac "Tick"
    \\ `?c1 v1 n1. compile n corr tail live js [x] = (c1,v1,n1)` by METIS_TAC [PAIR]
    \\ FULL_SIMP_TAC std_ss [LET_DEF,evaluate_def]
    \\ Cases_on `t1.clock = 0` \\ FULL_SIMP_TAC std_ss []
    THEN1 (full_simp_tac(srw_ss())[state_rel_def,call_env_def,flush_state_def,data_to_bvi_result_def])
    \\ `s.clock <> 0` by (FULL_SIMP_TAC std_ss [state_rel_def])
    \\ FULL_SIMP_TAC std_ss []
    \\ Q.PAT_X_ASSUM `(res,s2) = bb` (ASSUME_TAC o GSYM)
    \\ FULL_SIMP_TAC std_ss [LENGTH]
    \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`dec_clock t1`,`n`,`corr`,`tail`,`live`,`js`])
    \\ FULL_SIMP_TAC std_ss []
    \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC
    \\ FULL_SIMP_TAC (srw_ss()) [var_corr_def,dataSemTheory.dec_clock_def,
                                 get_var_def,state_rel_def,bviSemTheory.dec_clock_def,
                                 jump_exc_NONE])
QED

Resume compile_correct[Force]:
    gvs [evaluate_def, AllCaseEqs(), PULL_EXISTS]
    >- (
      gvs [any_el_ALT, var_corr_def, LIST_REL_EL_EQN]
      \\ last_assum $ drule_then assume_tac \\ fs []
      \\ fs [get_var_def, lookup_map] \\ gvs []
      \\ drule_all_then assume_tac state_rel_dest_thunk \\ gvs []
      \\ Cases_on `tail` \\ gvs []
      >- gvs [state_rel_def, flush_state_def]
      \\ gvs [cut_env_def]
      \\ `domain (list_to_num_set (live ++ corr)) ⊆ domain t1.locals` by (
        gvs [SUBSET_DEF, domain_lookup, lookup_list_to_num_set]
        \\ rw []
        >- (
          gvs [EVERY_EL, MEM_EL]
          \\ first_x_assum drule \\ rw []
          \\ Cases_on `lookup (EL n'' live) t1.locals` \\ gvs [])
        >- (
          gvs [MEM_EL]
          \\ first_x_assum drule \\ rw []
          \\ simp [SF SFY_ss]))
      \\ gvs [set_var_def, state_rel_def, lookup_insert, lookup_inter_alt,
              domain_list_to_num_set, lookup_map] \\ rw []
      >- (last_x_assum drule \\ rw [])
      >- gvs [MEM_EL]
      >- (
        gvs [SUBSET_DEF, domain_list_to_num_set]
        \\ rpt (first_x_assum $ qspec_then `k` assume_tac \\ gvs []))
      >- (
        gvs [SUBSET_DEF, domain_list_to_num_set]
        \\ rpt (first_x_assum $ qspec_then `k` assume_tac \\ gvs []))
      >- gvs [MEM_EL]
      >- gvs [MEM_EL]
      >- gvs [jump_exc_def])
    >- (
      gvs [any_el_ALT, var_corr_def, LIST_REL_EL_EQN]
      \\ last_assum $ drule_then assume_tac \\ fs []
      \\ fs [get_var_def, lookup_map] \\ gvs []
      \\ drule_all_then assume_tac state_rel_dest_thunk \\ gvs []
      \\ `t1.clock = s.clock` by gvs [state_rel_def] \\ gvs []
      \\ gvs [find_code_def, dataSemTheory.find_code_def, AllCaseEqs()]
      \\ `lookup force_loc t1.code = SOME (2,compile_exp 2 exp,md)`
        by gvs [state_rel_def, code_rel_def] \\ gvs []
      \\ Cases_on `tail` \\ gvs []
      >- gvs [state_rel_def]
      \\ gvs [cut_env_def]
      \\ `domain (list_to_num_set (live ++ corr)) ⊆ domain t1.locals` by (
        gvs [SUBSET_DEF, domain_lookup, lookup_list_to_num_set]
        \\ rw []
        >- (
          gvs [EVERY_EL, MEM_EL]
          \\ first_x_assum drule \\ rw []
          \\ Cases_on `lookup (EL n'' live) t1.locals` \\ gvs [])
        >- (
          gvs [MEM_EL, state_rel_def]
          \\ first_x_assum drule \\ rw []
          \\ simp [SF SFY_ss]))
      \\ gvs [state_rel_def, call_env_def, push_env_def, dec_clock_def])
    \\ gvs [any_el_ALT, var_corr_def, LIST_REL_EL_EQN]
    \\ first_assum $ drule_then assume_tac \\ fs []
    \\ fs [get_var_def, lookup_map] \\ gvs []
    \\ drule_all_then assume_tac state_rel_dest_thunk \\ gvs []
    \\ `find_code (SOME force_loc) (MAP data_to_bvi_v [z;v']) s.code =
          SOME (args,exp)` by gvs []
    \\ drule_all find_code_lemma \\ rw [] \\ gvs []
    \\ `t1.clock = s.clock` by gvs [state_rel_def] \\ gvs []
    \\ Cases_on `tail` \\ gvs [PULL_EXISTS]
    >- (gvs [compile_exp_def]
    \\ last_x_assum
      $ qspecl_then [`call_env args' ss (dec_clock t1)`, `LENGTH args'`,
                     `COUNT_LIST (LENGTH args')`, `T`, `[]`,`[]`] mp_tac
    \\ gvs [] \\ impl_tac
    >- (rw []
        \\ gvs [COUNT_LIST_GENLIST, EL_MAP, dec_clock_def, call_env_def,
                lookup_fromList, bviSemTheory.dec_clock_def, state_rel_def])
    \\ rw [] \\ gvs []
    \\ Cases_on `pres` \\ gvs []
    \\ Cases_on `x` \\ gvs [dec_clock_def, data_to_bvi_result_def]
    >- (qspecl_then [`prog`,`call_env args' ss (t1 with clock := s.clock - 1)`]
                    assume_tac optimise_correct \\ gvs []
        \\ gvs [state_rel_def, call_env_def])
    \\ Cases_on `e` \\ gvs [data_to_bvi_result_def])
    >- (last_x_assum $ qspecl_then [
      `call_env args' ss (push_env (inter t1.locals
          (list_to_num_set (live ++ corr))) F (dec_clock t1))`,
      `LENGTH args'`, `COUNT_LIST (LENGTH args')`, `T`, `[]`,`[]`] mp_tac
    \\ gvs [COUNT_LIST_GENLIST, dec_clock_def, bviSemTheory.dec_clock_def]
    \\ impl_tac
    >- (rw []
        \\ gvs [call_env_def, push_env_def, lookup_fromList, EL_MAP,
                state_rel_def, jump_exc_def, AllCaseEqs(), LASTN_TL])
    \\ rw [] \\ gvs []
    \\ Cases_on `pres` \\ gvs [PULL_EXISTS]
    \\ `domain (list_to_num_set (live ++ corr)) ⊆ domain t1.locals` by (
      gvs [SUBSET_DEF, domain_lookup, lookup_list_to_num_set]
      \\ rw []
      >- (
        gvs [EVERY_EL, MEM_EL]
        \\ first_x_assum drule \\ rw []
        \\ Cases_on `lookup (EL n'' live) t1.locals` \\ gvs [])
      >- (
        gvs [MEM_EL]
        \\ first_x_assum drule \\ rw []
        \\ simp [SF SFY_ss]))
    \\ gvs [cut_env_def, PULL_EXISTS, compile_exp_def, COUNT_LIST_GENLIST]
    \\ qspecl_then [`prog`,
      `call_env args' ss (push_env (inter t1.locals (list_to_num_set (live ++ corr)))
                   F (t1 with clock := s.clock − 1))`]
                    assume_tac optimise_correct \\ gvs []
    \\ Cases_on `x` \\ gvs []
    \\ imp_res_tac bviPropsTheory.evaluate_SING_IMP
    \\ Cases_on `a` \\ gvs []
    \\ `pop_env (t2 with <| locals_size := ls;
                            stack_max := smx;
                            safe_for_space := safe;
                            peak_heap_length := peak |>) =
       SOME (t2 with <| stack := t1.stack;
                        locals := inter t1.locals (list_to_num_set (live ++ corr));
                        locals_size := t1.locals_size;
                        stack_max := smx;
                        safe_for_space := safe;
                        peak_heap_length := peak|>)`
      by (Q.PAT_X_ASSUM `xx = t2.stack` (ASSUME_TAC o GSYM)
          \\ FULL_SIMP_TAC (srw_ss()) [call_env_def,push_env_def,flush_state_def,
                                       pop_env_def,dataSemTheory.dec_clock_def,bviSemTheory.dec_clock_def,
                                       FUNPOW_dec_clock_code,LET_DEF])
    \\ gvs [set_var_def, state_rel_def, lookup_insert, lookup_inter_alt,
            lookup_map]
    \\ rw []
    >- (last_x_assum drule \\ rw [])
    >- gvs [domain_list_to_num_set, MEM_EL]
    >- (
      gvs [domain_list_to_num_set]
      \\ rpt (first_x_assum $ qspec_then `k` assume_tac \\ gvs []))
    >- gvs [domain_list_to_num_set]
    >- gvs [domain_list_to_num_set]
    >- gvs [call_env_def, push_env_def]
    >- gvs [jump_exc_def, call_env_def, push_env_def, AllCaseEqs()])
    >- (gvs [compile_exp_def]
    \\ last_x_assum
      $ qspecl_then [`call_env args' ss (dec_clock t1)`, `LENGTH args'`,
                     `COUNT_LIST (LENGTH args')`, `T`, `[]`,`[]`] mp_tac
    \\ gvs [] \\ impl_tac
    >- (rw []
        \\ gvs [COUNT_LIST_GENLIST, EL_MAP, dec_clock_def, call_env_def,
                lookup_fromList, bviSemTheory.dec_clock_def, state_rel_def,
                jump_exc_def, AllCaseEqs()])
    \\ rw [] \\ gvs []
    \\ Cases_on `pres` \\ gvs []
    \\ gvs [dec_clock_def]
    \\ qspecl_then [`prog`,`call_env args' ss (t1 with clock := s.clock - 1)`]
                   assume_tac optimise_correct \\ gvs []
    \\ gvs [state_rel_def, jump_exc_def, call_env_def, AllCaseEqs()]
    \\ qexists `ls` \\ gvs [state_component_equality])
    >- (last_x_assum $ qspecl_then [
      `call_env args' ss (push_env (inter t1.locals
          (list_to_num_set (live ++ corr))) F (dec_clock t1))`,
      `LENGTH args'`, `COUNT_LIST (LENGTH args')`, `T`, `[]`,`[]`] mp_tac
    \\ gvs [COUNT_LIST_GENLIST, dec_clock_def, bviSemTheory.dec_clock_def]
    \\ impl_tac
    >- (rw []
        \\ gvs [call_env_def, push_env_def, lookup_fromList, EL_MAP,
                state_rel_def, jump_exc_def, AllCaseEqs(), LASTN_TL])
    \\ rw [] \\ gvs []
    \\ Cases_on `pres` \\ gvs [PULL_EXISTS]
    \\ `domain (list_to_num_set (live ++ corr)) ⊆ domain t1.locals` by (
      gvs [SUBSET_DEF, domain_lookup, lookup_list_to_num_set]
      \\ rw []
      >- (
        gvs [EVERY_EL, MEM_EL]
        \\ first_x_assum drule \\ rw []
        \\ Cases_on `lookup (EL n'' live) t1.locals` \\ gvs [])
      >- (
        gvs [MEM_EL]
        \\ first_x_assum drule \\ rw []
        \\ simp [SF SFY_ss]))
    \\ gvs [cut_env_def, PULL_EXISTS, compile_exp_def, COUNT_LIST_GENLIST]
    \\ qspecl_then [`prog`,
      `call_env args' ss (push_env (inter t1.locals (list_to_num_set (live ++ corr)))
                   F (t1 with clock := s.clock − 1))`]
                    assume_tac optimise_correct \\ gvs []
    \\ gvs [state_rel_def, jump_exc_def, call_env_def, push_env_def,
            LASTN_TL, AllCaseEqs()]
    \\ qexists `ls` \\ gvs [state_component_equality])
    >- (gvs [compile_exp_def]
    \\ last_x_assum
      $ qspecl_then [`call_env args' ss (dec_clock t1)`, `LENGTH args'`,
                     `COUNT_LIST (LENGTH args')`, `T`, `[]`,`[]`] mp_tac
    \\ gvs [] \\ impl_tac
    >- (rw []
        \\ gvs [COUNT_LIST_GENLIST, EL_MAP, dec_clock_def, call_env_def,
                lookup_fromList, bviSemTheory.dec_clock_def, state_rel_def])
    \\ rw [] \\ gvs []
    \\ Cases_on `pres` \\ gvs []
    \\ Cases_on `x` \\ gvs [dec_clock_def, data_to_bvi_result_def]
    \\ qspecl_then [`prog`,`call_env args' ss (t1 with clock := s.clock - 1)`]
                   assume_tac optimise_correct \\ gvs []
    \\ gvs [state_rel_def, call_env_def, data_to_bvi_result_def])
    >- (last_x_assum $ qspecl_then [
      `call_env args' ss (push_env (inter t1.locals
          (list_to_num_set (live ++ corr))) F (dec_clock t1))`,
      `LENGTH args'`, `COUNT_LIST (LENGTH args')`, `T`, `[]`,`[]`] mp_tac
    \\ gvs [COUNT_LIST_GENLIST, dec_clock_def, bviSemTheory.dec_clock_def]
    \\ impl_tac
    >- (rw []
        \\ gvs [call_env_def, push_env_def, lookup_fromList, EL_MAP,
                state_rel_def, jump_exc_def, AllCaseEqs(), LASTN_TL])
    \\ rw [] \\ gvs []
    \\ Cases_on `pres` \\ gvs [PULL_EXISTS]
    \\ `domain (list_to_num_set (live ++ corr)) ⊆ domain t1.locals` by (
      gvs [SUBSET_DEF, domain_lookup, lookup_list_to_num_set]
      \\ rw []
      >- (
        gvs [EVERY_EL, MEM_EL]
        \\ first_x_assum drule \\ rw []
        \\ Cases_on `lookup (EL n'' live) t1.locals` \\ gvs [])
      >- (
        gvs [MEM_EL]
        \\ first_x_assum drule \\ rw []
        \\ simp [SF SFY_ss]))
    \\ gvs [cut_env_def, PULL_EXISTS, compile_exp_def, COUNT_LIST_GENLIST]
    \\ qspecl_then [`prog`,
      `call_env args' ss (push_env (inter t1.locals (list_to_num_set (live ++ corr)))
                   F (t1 with clock := s.clock − 1))`]
                    assume_tac optimise_correct \\ gvs []
    \\ Cases_on `x` \\ gvs [data_to_bvi_result_def]
    \\ gvs [state_rel_def, call_env_def, push_env_def, data_to_bvi_result_def])
QED

Resume compile_correct[Call]:
   (note_tac "Call"
    \\ Cases_on `handler`
    >- (note_tac "Call without handler"
    \\ `?c1 vs n1. compile n corr F live js xs = (c1,vs,n1)` by METIS_TAC [PAIR]
    \\ FULL_SIMP_TAC std_ss [LET_DEF,evaluate_def,call_env_def,flush_state_def,compile_def,
                             evaluate_mk_ticks,flush_state_def]
    \\ Cases_on `evaluate (xs,env,s1)`
    \\ reverse (Cases_on `q`) \\ FULL_SIMP_TAC (srw_ss()) []
    \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`t1`,`n`,`corr`,`F`,`live`,`js`])
    \\ rpt var_eq_tac >> full_simp_tac(srw_ss())[]>> strip_tac
    \\ Cases_on `pres`
    \\ FULL_SIMP_TAC (srw_ss()) []
    \\ TRY (qexists_tac `ls` \\ rw [] \\ NO_TAC)
    \\ Cases_on `find_code dest a r.code` \\ FULL_SIMP_TAC std_ss []
    \\ Cases_on `x` \\ FULL_SIMP_TAC std_ss []
    \\ Q.MATCH_ASSUM_RENAME_TAC `find_code dest a r.code = SOME (args,exp)`
    \\ FULL_SIMP_TAC (srw_ss()) []
    \\ `t2.clock = r.clock` by FULL_SIMP_TAC std_ss [state_rel_def]
    \\ first_assum (mp_then Any assume_tac get_vars_thm)
    \\ first_assum (mp_then Any assume_tac get_vars_lift_thm)
    \\ fs [] \\ rveq
    \\ first_assum (mp_then Any assume_tac find_code_lemma)
    \\ first_x_assum (first_assum o (mp_then Any assume_tac))
    \\ fs [] \\ rveq
    \\ FULL_SIMP_TAC (srw_ss()) [] \\ POP_ASSUM (K ALL_TAC)
    \\ `domain (list_to_num_set (live ++ corr)) SUBSET domain t2.locals` by
      (full_simp_tac(srw_ss())[SUBSET_DEF,domain_lookup,lookup_list_to_num_set,EVERY_MEM]
       \\ REPEAT STRIP_TAC \\ RES_TAC THEN1
        (`lookup x t1.locals <> NONE` by METIS_TAC []
         \\ Cases_on `lookup x t1.locals` \\ full_simp_tac(srw_ss())[] \\ METIS_TAC [])
       \\ full_simp_tac(srw_ss())[var_corr_def,get_var_def,lookup_map]
       \\ IMP_RES_TAC LIST_REL_MEM_IMP \\ full_simp_tac(srw_ss())[])
    \\ full_simp_tac(srw_ss())[] \\ Cases_on `r.clock < ticks + 1`
    \\ full_simp_tac(srw_ss())[] THEN1
     (`r.clock < ticks \/ r.clock = ticks` by decide_tac \\ full_simp_tac(srw_ss())[]
  \\ full_simp_tac(srw_ss())[state_rel_def, funpow_dec_clock_clock,data_to_bvi_result_def]
  \\ Cases_on `tail` \\ full_simp_tac(srw_ss())[state_rel_def, funpow_dec_clock_clock]
  \\ full_simp_tac(srw_ss())[cut_env_def,data_to_bvi_result_def,dec_clock_def])
    \\ `~(r.clock < ticks)` by decide_tac \\ full_simp_tac(srw_ss())[]
    \\ `(FUNPOW dec_clock ticks t2).clock ≠ 0` by simp [funpow_dec_clock_clock]
    \\ full_simp_tac(srw_ss())[]
    \\ FULL_SIMP_TAC std_ss [compile_exp_def]
    \\ Q.PAT_X_ASSUM `(res,s2) = bb` (ASSUME_TAC o GSYM)
    \\ FULL_SIMP_TAC std_ss []
    \\ Cases_on `tail`
    >- (`evaluate ([exp],MAP data_to_bvi_v args',dec_clock (ticks + 1) r) = (res,s2) ∧
        (∀k ws. res ≠ Rerr (Rraise (Jump k ws)))` by
        (Cases_on `evaluate ([exp],MAP data_to_bvi_v args',dec_clock (ticks+1) r)`
         \\ gvs [AllCaseEqs()]) \\ full_simp_tac(srw_ss())[]
      \\ fs [NOT_LESS]
      \\ FIRST_X_ASSUM (qspecl_then
                        [`call_env args' ss (FUNPOW dec_clock (ticks+1) t2)`,
                         `LENGTH args'`,
                         `GENLIST I (LENGTH args')`,`T`,`[]`,`[]`]mp_tac)
      \\ FULL_SIMP_TAC std_ss []
      \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
       (FULL_SIMP_TAC (srw_ss()) [state_rel_def,dataSemTheory.dec_clock_def,
                                  bviSemTheory.dec_clock_def,var_corr_def,get_var_def,LIST_REL_REVERSE_EQ,
                                  LIST_REL_lookup_fromList_MAP,lookup_fromList_outside,jump_exc_NONE,call_env_def,
                                  funpow_dec_clock_clock,lookup_map,flush_state_def,LET_DEF])
      \\ STRIP_TAC \\ full_simp_tac(srw_ss())[LET_DEF]
      \\ MP_TAC (Q.SPECL [`prog`,
                          `call_env args' ss (FUNPOW dec_clock (ticks+1) t2)`] optimise_correct)
      \\ full_simp_tac(srw_ss())[] \\ SIMP_TAC std_ss [call_env_def,flush_state_def]
      \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
       (BasicProvers.FULL_CASE_TAC \\ full_simp_tac(srw_ss())[funpow_dec_clock_clock]
        \\ REPEAT STRIP_TAC \\ gvs [data_to_bvi_result_def])
      \\ REPEAT STRIP_TAC \\ full_simp_tac(srw_ss())[COUNT_LIST_GENLIST,LET_DEF]
      \\ full_simp_tac(srw_ss())[FUNPOW_dec_clock_code,LET_DEF]
      \\ full_simp_tac(srw_ss())[GSYM ADD1,FUNPOW_SUC]
      \\ Cases_on `pres` \\ full_simp_tac(srw_ss())[] \\ FULL_SIMP_TAC std_ss []
      \\ REPEAT STRIP_TAC \\ FULL_SIMP_TAC std_ss []
      \\ FULL_SIMP_TAC (srw_ss()) [call_env_def,flush_state_def,
                                   bviSemTheory.dec_clock_def,dataSemTheory.dec_clock_def,LET_DEF]
      \\ REV_FULL_SIMP_TAC (srw_ss()) [FUNPOW_dec_clock_code,GSYM state_rel_peak_safe]
      \\ `!k ws. x <> Rerr (Rraise (ExitTo k ws))` by
        (rpt strip_tac \\ Cases_on `isReturn res` \\ gvs [])
      \\ full_simp_tac(srw_ss())[case_not_ExitTo]
      \\ qexists_tac `ls`
      \\ conj_tac >- fs [state_rel_def]
      \\ conj_tac >- fs []
      \\ strip_tac \\ fs []
      \\ drule_then (qspecl_then [`safe`,`peak`,`ls'`,`smx`] ASSUME_TAC) jump_exc_peak_safe
      \\ fs [state_fupdcanon])
    >- (full_simp_tac(srw_ss())[cut_env_def]
    \\ `evaluate ([exp],MAP data_to_bvi_v args',dec_clock (ticks + 1) r) = (res,s2) ∧
        (∀k ws. res ≠ Rerr (Rraise (Jump k ws)))` by
        (Cases_on `evaluate ([exp],MAP data_to_bvi_v args',dec_clock (ticks+1) r)`
         \\ gvs [AllCaseEqs()]) \\ full_simp_tac(srw_ss())[]
    \\ Q.ABBREV_TAC `env2 = (inter t2.locals (list_to_num_set (live ++ corr)))`
    \\ FIRST_X_ASSUM (qspecl_then
                      [`call_env args' ss (push_env env2 F (FUNPOW dec_clock (ticks + 1) t2))`,
                       `LENGTH args'`,
                       `GENLIST I (LENGTH args')`,`T`,`[]`,`[]`]mp_tac)
    \\ FULL_SIMP_TAC std_ss []
    \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
     (FULL_SIMP_TAC (srw_ss()) [state_rel_def,dataSemTheory.dec_clock_def,
                                bviSemTheory.dec_clock_def,var_corr_def,get_var_def,LIST_REL_REVERSE_EQ,
                                LIST_REL_lookup_fromList_MAP,lookup_fromList_outside,push_env_def,
                                call_env_def,FUNPOW_dec_clock_code,lookup_map,flush_state_def,LET_DEF]
      \\ STRIP_TAC \\ FULL_SIMP_TAC std_ss []
      \\ `jump_exc t2 <> NONE` by full_simp_tac(srw_ss())[]
      \\ Cases_on `jump_exc t2` \\ full_simp_tac(srw_ss())[]
      \\ IMP_RES_TAC jump_exc_IMP
      \\ SIMP_TAC (srw_ss()) [jump_exc_def,FUNPOW_dec_clock_code]
      \\ IMP_RES_TAC LASTN_TL \\ full_simp_tac(srw_ss())[]
      \\ DECIDE_TAC)
    \\ STRIP_TAC \\ full_simp_tac(srw_ss())[LET_DEF]
    \\ MP_TAC (Q.SPECL [`prog`,`call_env args' ss
                        (push_env env2 F (FUNPOW dec_clock (ticks + 1) t2))`]
               optimise_correct) \\ full_simp_tac(srw_ss())[]
    \\ SIMP_TAC std_ss [call_env_def,flush_state_def]
    \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
     (BasicProvers.FULL_CASE_TAC \\ full_simp_tac(srw_ss())[]
      \\ REPEAT STRIP_TAC \\ gvs [data_to_bvi_result_def])
    \\ REPEAT STRIP_TAC \\ full_simp_tac(srw_ss())[]
    \\ full_simp_tac(srw_ss())[FUNPOW_dec_clock_code,COUNT_LIST_GENLIST]
    \\ full_simp_tac(srw_ss())[GSYM ADD1,FUNPOW_SUC]
    \\ Cases_on `pres` \\ full_simp_tac(srw_ss())[call_env_def,flush_state_def,LET_DEF]
    \\ `~(r.clock ≤ ticks)` by DECIDE_TAC \\ full_simp_tac(srw_ss())[]
    \\ reverse (Cases_on `x`) \\ FULL_SIMP_TAC (srw_ss()) []
    \\ rpt var_eq_tac >> full_simp_tac(srw_ss())[data_to_bvi_result_def]
    >- (reverse (Cases_on `e`) >> full_simp_tac(srw_ss())[data_to_bvi_result_def]
    >- (IMP_RES_TAC jump_exc_IMP \\ fs [state_rel_def])
    \\ rename1 `SOME (Rerr (Rraise r1))`
    \\ reverse (Cases_on `r1`) \\ full_simp_tac(srw_ss())[data_to_bvi_result_def]
    \\ IMP_RES_TAC jump_exc_IMP
    \\ FULL_SIMP_TAC (srw_ss()) [call_env_def,flush_state_def,push_env_def,
                                 dataSemTheory.dec_clock_def,bviSemTheory.dec_clock_def,LET_DEF]
    \\ SIMP_TAC (srw_ss()) [jump_exc_def]
    \\ full_simp_tac(srw_ss())[FUNPOW_dec_clock_code,GSYM state_rel_peak_safe]
    \\ Cases_on `t2.handler = LENGTH t2.stack` THEN1
     (FULL_SIMP_TAC std_ss [Q.SPEC `x::xs` LASTN_LENGTH_ID
                              |> SIMP_RULE std_ss [LENGTH,ADD1]] \\ full_simp_tac(srw_ss())[])
    \\ `t2.handler < LENGTH t2.stack` by DECIDE_TAC
    \\ FULL_SIMP_TAC std_ss []
    \\ IMP_RES_TAC LASTN_TL
    \\ FULL_SIMP_TAC (srw_ss()) []
    \\ ONCE_ASM_REWRITE_TAC []
    \\ fs [state_component_equality,state_rel_def])
    >- (`¬isReturn res` by (strip_tac \\ gvs [])
     \\ gvs []
     \\ imp_res_tac bviPropsTheory.evaluate_SING_IMP \\ gvs []
     \\ `pop_env (t2' with <| locals_size := ls';
                             stack_max := smx;
                             safe_for_space := safe;
                             peak_heap_length := peak |>) =
       SOME (t2' with <| stack := t2.stack;
                         locals := env2;
                         locals_size := t2.locals_size;
                         stack_max := smx;
                         safe_for_space := safe;
                         peak_heap_length := peak|>)`
      by (Q.PAT_X_ASSUM `xx = t2'.stack` (ASSUME_TAC o GSYM)
          \\ FULL_SIMP_TAC (srw_ss()) [call_env_def,push_env_def,flush_state_def,
                                       pop_env_def,dataSemTheory.dec_clock_def,bviSemTheory.dec_clock_def,
                                       FUNPOW_dec_clock_code,LET_DEF])
    \\ full_simp_tac(srw_ss())[dataSemTheory.set_vars_def,fromAList_def,
                               sptreeTheory.union_insert_LN,set_var_def,state_rel_def]
    \\ IMP_RES_TAC compile_LESS_EQ
    >- (REPEAT STRIP_TAC
    THEN1
     (UNABBREV_ALL_TAC
      \\ full_simp_tac(srw_ss())[lookup_insert,lookup_inter]
      \\ SRW_TAC [] [] THEN1 DECIDE_TAC
      \\ sg `lookup k t2.locals = NONE` \\ full_simp_tac(srw_ss())[]
      \\ FIRST_X_ASSUM MATCH_MP_TAC
      \\ DECIDE_TAC)
    THEN1
     (FULL_SIMP_TAC (srw_ss()) [var_corr_def,get_var_def,lookup_insert,lookup_map]
      \\ FULL_SIMP_TAC std_ss [listTheory.LIST_REL_EL_EQN]
      \\ REPEAT STRIP_TAC
      \\ Q.MATCH_ASSUM_RENAME_TAC `l < LENGTH env`
      \\ sg `EL l corr <> n1` \\ FULL_SIMP_TAC std_ss []
      \\ `n1 <= n1 /\ l < LENGTH corr` by DECIDE_TAC
      \\ `lookup n1 t1.locals = NONE` by METIS_TAC []
      \\ RES_TAC \\ CCONTR_TAC \\ FULL_SIMP_TAC std_ss []
      \\ UNABBREV_ALL_TAC \\ full_simp_tac(srw_ss())[lookup_inter]
      \\ POP_ASSUM MP_TAC \\ full_simp_tac(srw_ss())[]
      \\ `MEM (EL l corr) corr` by METIS_TAC [MEM_EL]
      \\ full_simp_tac(srw_ss())[lookup_list_to_num_set])
    THEN1
     (FULL_SIMP_TAC (srw_ss()) [var_corr_def,get_var_def,lookup_insert]
      \\ Cases_on `k = n1` \\ FULL_SIMP_TAC std_ss []
      \\ CCONTR_TAC \\ `n1 <= k` by DECIDE_TAC
      \\ RES_TAC \\ FULL_SIMP_TAC std_ss []
      \\ UNABBREV_ALL_TAC \\ full_simp_tac(srw_ss())[lookup_inter])
    THEN1
     (`lookup k t2.locals = SOME x` by
        (FIRST_X_ASSUM MATCH_MP_TAC \\ full_simp_tac(srw_ss())[])
      \\ UNABBREV_ALL_TAC \\ full_simp_tac(srw_ss())[lookup_inter,lookup_insert]
      \\ `lookup k (list_to_num_set (live ++ corr)) = SOME ()` by
        (full_simp_tac(srw_ss())[lookup_list_to_num_set]
         \\ CCONTR_TAC \\ full_simp_tac(srw_ss())[])
      \\ sg `k <> n1` \\ full_simp_tac(srw_ss())[] \\ CCONTR_TAC \\ full_simp_tac(srw_ss())[]
      \\ RES_TAC \\ FULL_SIMP_TAC std_ss [])
    \\ FULL_SIMP_TAC (srw_ss())
                 [var_corr_def,get_var_def,lookup_insert,lookup_map,
                  call_env_def,push_env_def,dataSemTheory.dec_clock_def,
                  flush_state_def,LET_DEF,bviSemTheory.dec_clock_def]
               \\ FULL_SIMP_TAC (srw_ss()) [jump_exc_def]
               \\ FULL_SIMP_TAC (srw_ss()) [AllCaseEqs()]
               \\ rveq \\ FULL_SIMP_TAC (srw_ss()) []))))
    >- (note_tac "call with handle"
  \\ `?c1 vs n1. compile n corr F live js xs = (c1,vs,n1)` by METIS_TAC [PAIR]
  \\ `?c2 v n2. compile (n1+1) (n1::corr) F live js [x] = (c2,v,n2)` by
    METIS_TAC [PAIR]
  \\ full_simp_tac(srw_ss())[LET_DEF,evaluate_def,evaluate_mk_ticks,
                             call_env_def,compile_def,flush_state_def]
  \\ Cases_on `evaluate (xs,env,s1)`
  \\ Cases_on `dest = NONE` \\ full_simp_tac(srw_ss())[]
  \\ reverse (Cases_on `q`)
  >- (FULL_SIMP_TAC (srw_ss()) []
      \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`t1`,`n`,`corr`,`F`,`live`,`js`])
      \\ rpt var_eq_tac >> full_simp_tac(srw_ss())[]>> strip_tac
      \\ Cases_on `pres` \\ FULL_SIMP_TAC (srw_ss()) []
      \\ qexists_tac `ls` \\ rw [])
  \\ FULL_SIMP_TAC (srw_ss()) []
  \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`t1`,`n`,`corr`,`F`,`live`,`js`])
  \\ rpt var_eq_tac >> full_simp_tac(srw_ss())[]>> strip_tac
  \\ Cases_on `pres`
  \\ FULL_SIMP_TAC (srw_ss()) []
  >- (Cases_on `find_code dest a r.code` \\ FULL_SIMP_TAC std_ss []
  \\ Cases_on `x'` \\ FULL_SIMP_TAC std_ss []
  \\ Q.MATCH_ASSUM_RENAME_TAC `find_code dest a r.code = SOME (args,exp)`
  \\ FULL_SIMP_TAC (srw_ss()) []
  \\ `t2.clock = r.clock` by FULL_SIMP_TAC std_ss [state_rel_def]
  \\ `domain (list_to_num_set (live ++ corr)) SUBSET domain t2.locals` by
    (full_simp_tac(srw_ss())[SUBSET_DEF,domain_lookup,lookup_list_to_num_set,EVERY_MEM]
     \\ REPEAT STRIP_TAC \\ RES_TAC THEN1
      (Cases_on `lookup x' t1.locals` \\ full_simp_tac(srw_ss())[] \\ METIS_TAC [])
     \\ full_simp_tac(srw_ss())[var_corr_def,get_var_def]
     \\ IMP_RES_TAC LIST_REL_MEM_IMP \\ full_simp_tac(srw_ss())[lookup_map] \\ NO_TAC)
  \\ first_assum (mp_then Any assume_tac get_vars_thm)
  \\ first_assum (mp_then Any assume_tac get_vars_lift_thm)
  \\ fs [] \\ rveq
  \\ first_assum (mp_then Any assume_tac find_code_lemma)
  \\ first_x_assum (first_assum o (mp_then Any assume_tac))
  \\ fs [] \\ rveq
  \\ full_simp_tac(srw_ss())[] \\ Cases_on `r.clock < ticks + 1` \\ full_simp_tac(srw_ss())[] THEN1
   (`r.clock < ticks \/ r.clock = ticks` by decide_tac \\ full_simp_tac(srw_ss())[]
    \\ full_simp_tac(srw_ss())[state_rel_def, funpow_dec_clock_clock,data_to_bvi_result_def]
    \\ Cases_on `tail` \\ full_simp_tac(srw_ss())[state_rel_def, funpow_dec_clock_clock]
    \\ full_simp_tac(srw_ss())[cut_env_def,data_to_bvi_result_def,LET_DEF,dec_clock_def])
  \\ `~(r.clock < ticks)` by decide_tac \\ full_simp_tac(srw_ss())[]
  \\ FULL_SIMP_TAC std_ss []
  \\ FULL_SIMP_TAC std_ss [compile_exp_def]
  \\ `~(r.clock < ticks) /\ ~(r.clock ≤ ticks)` by DECIDE_TAC \\ full_simp_tac(srw_ss())[]
  \\ Q.PAT_X_ASSUM `(res,s2) = bb` (ASSUME_TAC o GSYM)
  \\ FULL_SIMP_TAC std_ss []
  \\ full_simp_tac(srw_ss())[cut_env_def]
  \\ Cases_on `evaluate ([exp],MAP data_to_bvi_v args',dec_clock (ticks + 1) r)`
  \\ Q.MATCH_ASSUM_RENAME_TAC
      `evaluate ([exp],MAP data_to_bvi_v args',dec_clock (ticks + 1) r) = (res4,r4)`
  \\ Cases_on `isException res4`
  >- (Cases_on `res4` \\ full_simp_tac(srw_ss())[LET_DEF] \\ full_simp_tac(srw_ss())[]
    \\ Q.ABBREV_TAC `env2 = (inter t2.locals (list_to_num_set (live ++ corr)))`
    \\ FIRST_X_ASSUM (qspecl_then
                      [`call_env args' ss (push_env env2 T (FUNPOW dec_clock (ticks+1) t2))`,
                       `LENGTH args'`,
                       `GENLIST I (LENGTH args')`,`T`,`[]`,`[]`] mp_tac)
    \\ FULL_SIMP_TAC std_ss []
    \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
     (FULL_SIMP_TAC (srw_ss()) [state_rel_def,dataSemTheory.dec_clock_def,
                                bviSemTheory.dec_clock_def,var_corr_def,get_var_def,LIST_REL_REVERSE_EQ,lookup_map,
                                LIST_REL_lookup_fromList_MAP,lookup_fromList_outside,push_env_def,call_env_def,LET_DEF]
      \\ full_simp_tac(srw_ss())[jump_exc_def,LASTN_LENGTH_ID |> Q.SPEC `x::xs` |> RW [LENGTH,ADD1]])
    \\ REPEAT STRIP_TAC
    >- (Cases_on `pres` \\ full_simp_tac(srw_ss())[]
    \\ rpt var_eq_tac \\ full_simp_tac(srw_ss())[]
    \\ MP_TAC (Q.SPECL [`prog`,`call_env args' ss
                        (push_env env2 T (FUNPOW dec_clock (ticks+1) t2))`]
               optimise_correct) \\ full_simp_tac(srw_ss())[]
    \\ full_simp_tac(srw_ss())[COUNT_LIST_GENLIST]
    \\ SIMP_TAC std_ss [call_env_def,flush_state_def] \\ REPEAT STRIP_TAC \\ full_simp_tac(srw_ss())[]
    \\ fs [] \\ rveq
    \\ Cases_on `evaluate (c2,set_var n1 z' t2')` \\ full_simp_tac(srw_ss())[]
    \\ `js_ok (n1+1) js (n1::corr) live` by
      (irule js_ok_mono \\ qexistsl_tac [`corr`,`live`,`n`]
       \\ rw [] \\ simp [])
    \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL
                      [`FST (evaluate ([x],data_to_bvi_v z'::env,r4))`,
                       `SND (evaluate ([x],data_to_bvi_v z'::env,r4))`,
                       `set_var n1 z' t2'`,`n1+1`,`n1::corr`,`F`,`live`,`js`]) \\ full_simp_tac(srw_ss())[]
    >- (MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
     (full_simp_tac(srw_ss())[var_corr_def,state_rel_def,set_var_def,lookup_insert,get_var_def,lookup_map]
      \\ full_simp_tac(srw_ss())[jump_exc_def,call_env_def,flush_state_def
                                 ,push_env_def,dataSemTheory.dec_clock_def
                                 ,LET_DEF]
      \\ full_simp_tac(srw_ss())[jump_exc_def,LASTN_LENGTH_ID |> Q.SPEC `x::xs` |> RW [LENGTH,ADD1]]
      \\ full_simp_tac(srw_ss())[dataSemTheory.state_component_equality]
      \\ Q.PAT_X_ASSUM `env2 = t2'.locals` (ASSUME_TAC o GSYM) \\ full_simp_tac(srw_ss())[]
      \\ Q.UNABBREV_TAC `env2` \\ full_simp_tac(srw_ss())[lookup_inter_alt]
      \\ full_simp_tac(srw_ss())[domain_lookup,lookup_list_to_num_set]
      \\ REPEAT STRIP_TAC
      THEN1 (Cases_on `evaluate ([x],data_to_bvi_v z'::env,r4)` \\ gvs[])
      THEN1
       (full_simp_tac(srw_ss())[LIST_REL_EL_EQN] \\ REPEAT STRIP_TAC
        \\ Q.MATCH_ASSUM_RENAME_TAC `n3 < LENGTH env`
        \\ `MEM (EL n3 corr) corr` by METIS_TAC [MEM_EL] \\ full_simp_tac(srw_ss())[]
        \\ SRW_TAC [] []
        \\ `EL n3 corr <= EL n3 corr` by full_simp_tac(srw_ss())[] \\ RES_TAC \\ full_simp_tac(srw_ss())[])
      THEN1 (`k <> n1 /\ n1 <= k` by DECIDE_TAC \\ full_simp_tac(srw_ss())[])
      THEN1 (simp[AllCaseEqs(),SF DISJ_ss])
      THEN1
       (full_simp_tac(srw_ss())[EVERY_MEM] \\ REPEAT STRIP_TAC
        \\ Cases_on `n' = n1` \\ RES_TAC \\ full_simp_tac(srw_ss())[]
        \\ Cases_on `lookup n' t1.locals` \\ full_simp_tac(srw_ss())[]
        \\ RES_TAC \\ full_simp_tac(srw_ss())[] \\ Cases_on `lookup n' t2.locals` \\ full_simp_tac(srw_ss())[])
      \\ Cases_on `evaluate ([x],data_to_bvi_v z'::env,r4)` \\ gvs[]
      \\ Cases_on `LASTN (t2'.handler + 1) t2'.stack` \\ gvs[]
      \\ Cases_on `h` \\ gvs[])
    >- (REPEAT STRIP_TAC \\ full_simp_tac(srw_ss())[GSYM ADD1, FUNPOW_SUC]
    \\ reverse (Cases_on `q`) \\ full_simp_tac(srw_ss())[]
    >- (drule_then (qspecl_then [`smx`,`safe`,`peak`] ASSUME_TAC) evaluate_smx_safe_peak_swap
      \\ `set_var n1 z' (t2' with <| locals_size := ls'; stack_max := smx;
                                     safe_for_space := safe; peak_heap_length := peak |>) =
         set_var n1 z' t2' with <| locals_size := ls'; stack_max := smx;
                                   safe_for_space := safe; peak_heap_length := peak |>`
        by rw [set_var_def]
      \\ fs []
      \\ qmatch_asmsub_abbrev_tac `evaluate (c2,z0)`
      \\ qmatch_goalsub_abbrev_tac `evaluate (c2,z1)`
      \\ Cases_on `isJump res`
      >- (`evaluate ([x],data_to_bvi_v z'::env,r4) = (res,s2)` by
      (Cases_on `evaluate ([x],data_to_bvi_v z'::env,r4)` \\ gvs [AllCaseEqs()])
    \\ `z0 with <|stack := z0.stack; locals_size := ls'|> = z1` by
      (UNABBREV_ALL_TAC \\ simp [state_component_equality,set_var_def])
    \\ gvs [jump_rel_def]
    \\ qspecl_then [`c2`,`z0`] mp_tac evaluate_stack_and_locals_swap
    \\ simp [] \\ strip_tac
    \\ first_x_assum (qspecl_then [`z0.stack`,`ls'`] mp_tac)
    \\ simp [] \\ strip_tac \\ simp []
    \\ `t2'.stack = t2.stack /\ t2'.handler = t2.handler /\
       t2'.locals = env2` by
      fs [jump_exc_def,state_component_equality,set_var_def,
          call_env_def,push_env_def,dataSemTheory.dec_clock_def,
          flush_state_def,LET_DEF,
          LASTN_LENGTH_ID |> Q.SPEC `x::xs` |> RW [LENGTH,ADD1]]
    \\ conj_tac >- fs [state_rel_def]
    \\ `t2.stack = z0.stack /\ t2.handler = z0.handler` by
      fs [Abbr`z0`,set_var_def]
    \\ asm_rewrite_tac [] \\ rpt strip_tac
    \\ `lookup i t2.locals = SOME x'` by (first_x_assum irule \\ fs [])
    \\ `i < n1` by res_tac
    \\ first_x_assum irule \\ simp [set_var_def,lookup_insert]
    \\ simp [Abbr`env2`,lookup_inter_alt,domain_list_to_num_set]
    \\ metis_tac [])
      \\ reverse (Cases_on `isException res`)
      >- (drule_then (qspecl_then [`ls'`] ASSUME_TAC) evaluate_swap_local_sizes
        \\ fs []
        \\ qmatch_asmsub_abbrev_tac `evaluate (c2,z2)`
        \\ `z1 = z2` by (UNABBREV_ALL_TAC \\ fs [state_component_equality])
        \\ fs []
        \\ reverse (Cases_on `isReturn res`)
        >- (Cases_on `evaluate ([x],data_to_bvi_v z'::env,r4)` \\ gvs[AllCaseEqs()]
    \\ fs [state_rel_def])
        >- (Cases_on `evaluate ([x],data_to_bvi_v z'::env,r4)` \\ gvs[AllCaseEqs()]))
      >- (fs []
      \\ `FST (evaluate ([x],data_to_bvi_v z'::env,r4)) = res` by
        (Cases_on `evaluate ([x],data_to_bvi_v z'::env,r4)` \\ gvs [AllCaseEqs()])
      \\ Cases_on `x'` \\ fs [data_to_bvi_result_def,
                              semanticPrimitivesPropsTheory.map_result_def]
      \\ qspecl_then [`c2`,`z0`] (assume_tac o RW []) evaluate_stack_and_locals_swap
      \\ rfs []
      \\ drule_then (qspec_then `ls'` assume_tac) jump_exc_lss
      \\ rfs [] \\ first_x_assum (qspecl_then [`z0.stack`,`s2'`,`ls'`] assume_tac)
      \\ `stack_fupd (K z0.stack) z0 = z0` by fs [state_component_equality]
      \\ fs [] \\ pop_assum kall_tac \\ rfs []
      \\ `isException (FST (evaluate ([x],data_to_bvi_v z'::env,r4)))`
            by metis_tac []
      \\ fs []
      \\ qexists_tac `ls''`
      \\ rpt conj_tac
      >- (Cases_on `evaluate ([x],data_to_bvi_v z'::env,r4)` \\ gvs []
    \\ fs [state_rel_def])
      >- (pop_assum kall_tac \\ unabbrev_all_tac \\ fs [] \\ rveq
      \\ `t2'.stack = t2.stack ∧ t2'.handler = t2.handler`
        by fs [jump_exc_def,state_component_equality,set_var_def,
              call_env_def,push_env_def,dataSemTheory.dec_clock_def,
              flush_state_def,LET_DEF,
              LASTN_LENGTH_ID |> Q.SPEC `x::xs` |> RW [LENGTH,ADD1]]
      \\ rfs [set_var_def] \\ rveq \\ fs []
      \\ qpat_x_assum `jump_exc (_ r') = SOME (_ r')` assume_tac
      \\ drule_then (qspecl_then [`sfs`,`phl`,`lss`,`smx''`] ASSUME_TAC)
                    jump_exc_peak_safe
      \\ fs [state_fupdcanon]
      \\ qmatch_asmsub_abbrev_tac `jump_exc z0`
      \\ qmatch_goalsub_abbrev_tac `jump_exc z1`
      \\ `z1 = z0` by (UNABBREV_ALL_TAC \\ fs [state_component_equality])
      \\ fs [] \\ UNABBREV_ALL_TAC \\ fs [state_component_equality])))
    >- (Cases_on `res` \\ full_simp_tac(srw_ss())[] \\ full_simp_tac(srw_ss())[]
    >- (imp_res_tac compile_SING_IMP
    \\ fs[var_corr_def,set_var_def]
    \\ `(t2'.stack = t2.stack) /\ (t2'.handler = t2.handler)` by
      (REPEAT STRIP_TAC \\ full_simp_tac(srw_ss())[set_var_def,jump_exc_def,call_env_def,
                                                   push_env_def,dataSemTheory.dec_clock_def,flush_state_def,LET_DEF]
       \\ full_simp_tac(srw_ss())[jump_exc_def,LASTN_LENGTH_ID |> Q.SPEC `x::xs` |> RW [LENGTH,ADD1]]
       \\ full_simp_tac(srw_ss())[dataSemTheory.state_component_equality])
    \\ qpat_x_assum `evaluate (c2, _) = (_,r')`
                    (mp_then Any (qspecl_then [`smx`,`safe`,`peak`] ASSUME_TAC) evaluate_smx_safe_peak_swap)
    \\ fs [state_fupdcanon,get_var_def]
    \\ Cases_on `tail` \\ full_simp_tac(srw_ss())[evaluate_def,dataSemTheory.get_vars_def]
    >- (IMP_RES_TAC compile_LENGTH
    \\ full_simp_tac(srw_ss())[var_corr_def,set_var_def,call_env_def,get_var_def,
                               dataSemTheory.get_vars_def,flush_state_def,LET_DEF]
    \\ qmatch_asmsub_abbrev_tac `evaluate (c2,z0)`
    \\ qspecl_then [`c2`,`z0`] assume_tac evaluate_stack_and_locals_swap
    \\ rfs []
    \\ first_x_assum (qspecl_then [`z0.stack`,`ls'`] assume_tac)
    \\ `stack_fupd (K z0.stack) z0 = z0` by fs [state_component_equality]
    \\ fs [] \\ pop_assum kall_tac \\ rfs []
    \\ Q.UNABBREV_TAC `z0`
    \\ qmatch_asmsub_abbrev_tac `evaluate (c2,z0)`
    \\ qmatch_goalsub_abbrev_tac `evaluate (c2,z1)`
    \\ `z0 = z1` by (UNABBREV_ALL_TAC \\ fs [state_component_equality])
    \\ namedCases_on `evaluate ([x],data_to_bvi_v z'::env,r4)` ["exres exst"]
    \\ Cases_on `exres`
    \\ full_simp_tac(srw_ss())[data_to_bvi_result_def,lookup_map]
    \\ rveq \\ fs [state_rel_def,lookup_map])
    >- (qmatch_asmsub_abbrev_tac `evaluate (c2,z0)`
    \\ qspecl_then [`c2`,`z0`] assume_tac evaluate_stack_and_locals_swap
    \\ rfs []
    \\ first_x_assum (qspecl_then [`z0.stack`,`ls'`] assume_tac)
    \\ `stack_fupd (K z0.stack) z0 = z0` by fs [state_component_equality]
    \\ fs [] \\ pop_assum kall_tac \\ rfs []
    \\ Q.UNABBREV_TAC `z0`
    \\ qmatch_asmsub_abbrev_tac `evaluate (c2,z0)`
    \\ qmatch_goalsub_abbrev_tac `evaluate (c2,z1)`
    \\ `z0 = z1` by (UNABBREV_ALL_TAC \\ fs [state_component_equality])
    \\ namedCases_on `evaluate ([x],data_to_bvi_v z'::env,r4)` ["exres exst"]
    \\ Cases_on `exres`
    \\ fs [get_var_def,lookup_insert,lookup_map]
    \\ UNABBREV_ALL_TAC \\ rveq \\ fs []
    \\ rpt conj_tac
    >- (fs [state_rel_def])
    >- (qpat_x_assum `LIST_REL (λv x. ∃z. lookup v r'.locals = SOME z ∧ x = data_to_bvi_v z) corr env` mp_tac
    \\ match_mp_tac LIST_REL_mono
    \\ qx_genl_tac [`cv`,`ev`] \\ strip_tac \\ gvs []
    \\ `cv < n2` by res_tac
    \\ fs [])
    >- (rpt strip_tac \\ Cases_on `k = n2` \\ fs []
    \\ res_tac \\ fs [])
    >- (rpt strip_tac
    \\ `k ≠ n2` by (CCONTR_TAC \\ fs [] \\ `n ≤ n2` by fs [] \\ res_tac \\ fs [])
    \\ `k ≠ n1` by (CCONTR_TAC \\ fs [] \\ `n ≤ n1` by fs [] \\ res_tac \\ fs [])
    \\ simp []
    \\ first_x_assum match_mp_tac
    \\ reverse conj_tac >- metis_tac []
    \\ simp []
    \\ `lookup k t2.locals = SOME x'` by metis_tac []
    \\ qpat_x_assum `jump_exc (t2' with <|stack := _; handler := _|>) = SOME _` mp_tac
    \\ simp [jump_exc_def,call_env_def,push_env_def,dataSemTheory.dec_clock_def,
             flush_state_def,LET_DEF,
             LASTN_LENGTH_ID |> Q.SPEC `x::xs` |> RW [LENGTH,ADD1]]
    \\ strip_tac
    \\ fs [dataSemTheory.state_component_equality]
    \\ qpat_x_assum `_ = t2'.locals` (assume_tac o GSYM)
    \\ fs [lookup_inter_alt,domain_lookup,lookup_list_to_num_set]
    \\ metis_tac [])
    >- (fs [jump_exc_def]
    \\ Cases_on `LASTN (t2'.handler + 1) t2'.stack` \\ fs []
    \\ Cases_on `h` \\ fs [])))
    >- (Cases_on `evaluate ([x],data_to_bvi_v z'::env,r4)` \\ gvs [AllCaseEqs()]))))))
  >- (`(res4,r4) = (res,s2) ∧ (∀k ws. res ≠ Rerr (Rraise (Jump k ws)))`
      by (Cases_on `res4` \\ gvs [AllCaseEqs()])
    \\ Q.ABBREV_TAC `env2 = (inter t2.locals (list_to_num_set (live ++ corr)))`
    \\ FIRST_X_ASSUM (qspecl_then
                      [`res4`,`r4`,
                       `call_env args' ss (push_env env2 T (FUNPOW dec_clock (ticks+1) t2))`,
                       `LENGTH args'`,
                       `GENLIST I (LENGTH args')`,`T`,`[]`,`[]`] mp_tac)
    \\ FULL_SIMP_TAC std_ss []
    \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
     (FULL_SIMP_TAC (srw_ss()) [state_rel_def,dataSemTheory.dec_clock_def,
                                bviSemTheory.dec_clock_def,var_corr_def,get_var_def,LIST_REL_REVERSE_EQ,lookup_map,
                                LIST_REL_lookup_fromList_MAP,lookup_fromList_outside,push_env_def,call_env_def,LET_DEF]
      \\ full_simp_tac(srw_ss())[jump_exc_def,LASTN_LENGTH_ID |> Q.SPEC `x::xs` |> RW [LENGTH,ADD1]])
    \\ REPEAT STRIP_TAC
    \\ MP_TAC (Q.SPECL [`prog`,`call_env args' ss
                        (push_env env2 T (FUNPOW dec_clock (ticks+1) t2))`]
               optimise_correct) \\ full_simp_tac(srw_ss())[]
    \\ SIMP_TAC std_ss [call_env_def,flush_state_def]
    \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
     (BasicProvers.FULL_CASE_TAC \\ full_simp_tac(srw_ss())[]
      \\ REPEAT STRIP_TAC \\ gvs [data_to_bvi_result_def])
    \\ REPEAT STRIP_TAC \\ full_simp_tac(srw_ss())[]
    \\ full_simp_tac(srw_ss())[FUNPOW_dec_clock_code,COUNT_LIST_GENLIST]
    \\ full_simp_tac(srw_ss())[GSYM ADD1,FUNPOW_SUC]
    \\ Cases_on `pres` \\ full_simp_tac(srw_ss())[call_env_def,flush_state_def,LET_DEF]
    \\ Cases_on `x'` \\ full_simp_tac(srw_ss())[] \\ rpt var_eq_tac
    \\ full_simp_tac(srw_ss())[data_to_bvi_result_def]
    >- (`¬isReturn res` by (strip_tac \\ gvs [])
    \\ gvs []
    \\ imp_res_tac bviPropsTheory.evaluate_SING_IMP \\ gvs []
    \\ `pop_env (t2' with <|locals_size := ls; stack_max := smx;
                            safe_for_space := safe; peak_heap_length := peak|>) =
        SOME (t2' with <|stack := t2.stack; locals := env2; handler := t2.handler;
                         locals_size := t2.locals_size; stack_max := smx;
                         safe_for_space := safe; peak_heap_length := peak|>)`
      by (Q.PAT_X_ASSUM `xx = t2'.stack` (ASSUME_TAC o GSYM)
          \\ FULL_SIMP_TAC (srw_ss()) [call_env_def,push_env_def,flush_state_def,
                                       pop_env_def,dataSemTheory.dec_clock_def,
                                       bviSemTheory.dec_clock_def,FUNPOW_dec_clock_code,LET_DEF])
    \\ Cases_on `tail`
    \\ full_simp_tac(srw_ss())[evaluate_def,dataSemTheory.get_vars_def,
                               dataSemTheory.set_vars_def,fromAList_def,
                               sptreeTheory.union_insert_LN]
    >- (full_simp_tac(srw_ss())[get_var_def,lookup_insert,data_to_bvi_result_def,
                            flush_state_def,state_rel_def])
    >- (IMP_RES_TAC compile_LESS_EQ
    \\ IMP_RES_TAC compile_SING_IMP
    \\ full_simp_tac(srw_ss())[] \\ IMP_RES_TAC compile_RANGE \\ full_simp_tac(srw_ss())[EVERY_DEF]
    \\ IMP_RES_TAC compile_LESS_EQ
    \\ conj_tac >- full_simp_tac(srw_ss())[state_rel_def]
    \\ REPEAT STRIP_TAC
    THEN1 DECIDE_TAC
    THEN1
     (UNABBREV_ALL_TAC
      \\ full_simp_tac(srw_ss())[lookup_insert,lookup_inter_alt]
      \\ `k ≠ n2` by DECIDE_TAC
      \\ full_simp_tac(srw_ss())[]
      \\ simp[AllCaseEqs()])
    >- (FULL_SIMP_TAC (srw_ss()) [var_corr_def,get_var_def,lookup_insert,lookup_map]
      \\ FULL_SIMP_TAC std_ss [listTheory.LIST_REL_EL_EQN]
      \\ REPEAT STRIP_TAC
      \\ Q.MATCH_ASSUM_RENAME_TAC `l < LENGTH env`
      \\ RES_TAC
      \\ UNABBREV_ALL_TAC \\ full_simp_tac(srw_ss())[lookup_inter_alt]
      \\ full_simp_tac(srw_ss())[domain_lookup,lookup_list_to_num_set]
      \\ `EL l corr ≠ n2` by
        (CCONTR_TAC>>fs[LIST_REL_EL_EQN]>>
         last_x_assum(qspec_then `l` assume_tac)>>
         last_x_assum(qspec_then `n2` assume_tac)>>rfs[])
      \\ `MEM (EL l corr) corr` by METIS_TAC [MEM_EL] \\ full_simp_tac(srw_ss())[]
      \\ SRW_TAC [] []
      \\ METIS_TAC [])
    >- (FULL_SIMP_TAC (srw_ss()) [var_corr_def,get_var_def,lookup_insert]
      \\ Cases_on`k=n2`>>fs[]
      \\ CCONTR_TAC \\ `n2 <= k` by DECIDE_TAC
      \\ RES_TAC \\ FULL_SIMP_TAC std_ss []
      \\ `n1 <= k` by DECIDE_TAC \\ RES_TAC
      \\ UNABBREV_ALL_TAC \\ full_simp_tac(srw_ss())[lookup_inter_alt]
      \\ fs[])
    >- (FULL_SIMP_TAC (srw_ss()) [var_corr_def,get_var_def,lookup_insert]
      \\ UNABBREV_ALL_TAC \\ full_simp_tac(srw_ss())[lookup_inter_alt]
      \\ full_simp_tac(srw_ss())[domain_lookup,lookup_list_to_num_set]
      \\ `k ≠ n2` by
        (`n ≤ n2` by fs[]>>CCONTR_TAC>>fs[]>>res_tac>>fs[])
      \\ METIS_TAC [])
    >- (full_simp_tac(srw_ss())[] \\ full_simp_tac(srw_ss())[jump_exc_def] \\ rev_full_simp_tac(srw_ss())[]
      \\ Cases_on `LASTN (t2.handler + 1) t2.stack` \\ full_simp_tac(srw_ss())[]
      \\ rename1 `LASTN _ _ = sf::rest` \\ Cases_on `sf` \\ full_simp_tac(srw_ss())[])
    >- (fs[var_corr_def,get_var_def,lookup_insert,lookup_map])))
    >- (Cases_on `e` \\ full_simp_tac(srw_ss())[data_to_bvi_result_def,state_rel_def]
        \\ rename1 `Rerr (Rraise r1)` \\ Cases_on `r1`
        \\ gvs [data_to_bvi_result_def])))))
QED

Resume compile_correct[LetCall]:
   (note_tac "LetCall"
    \\ `?c1 vs1 n1. compile n corr F live js xs = (c1,vs1,n1)` by METIS_TAC [PAIR]
    \\ full_simp_tac(srw_ss())[LET_DEF]
    \\ Cases_on `y = Return (GENLIST Var rets)` \\ full_simp_tac(srw_ss())[]
    >- (FULL_SIMP_TAC std_ss [LET_DEF,evaluate_def,call_env_def,flush_state_def,
                          evaluate_mk_ticks,flush_state_def]
    \\ Cases_on `evaluate (xs,env,s1)`
    \\ reverse (Cases_on `q`) \\ FULL_SIMP_TAC (srw_ss()) []
    \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`t1`,`n`,`corr`,`F`,`live`,`js`])
    \\ rpt var_eq_tac >> full_simp_tac(srw_ss())[] >> strip_tac
    \\ Cases_on `pres`
    \\ FULL_SIMP_TAC (srw_ss()) []
    >- (qexists_tac `ls` \\ rw [])
    \\ Cases_on `find_code (SOME dest) a r.code` \\ FULL_SIMP_TAC std_ss []
    \\ Cases_on `x` \\ FULL_SIMP_TAC std_ss []
    \\ Q.MATCH_ASSUM_RENAME_TAC `find_code (SOME dest) a r.code = SOME (args,exp)`
    \\ FULL_SIMP_TAC (srw_ss()) []
    \\ `t2.clock = r.clock` by FULL_SIMP_TAC std_ss [state_rel_def]
    \\ first_assum (mp_then Any assume_tac get_vars_thm)
    \\ first_assum (mp_then Any assume_tac get_vars_lift_thm)
    \\ fs [] \\ rveq
    \\ first_assum (mp_then Any assume_tac find_code_lemma)
    \\ first_x_assum (first_assum o (mp_then Any assume_tac))
    \\ fs [] \\ rveq
    \\ FULL_SIMP_TAC (srw_ss()) [] \\ POP_ASSUM (K ALL_TAC)
    \\ `domain (list_to_num_set (live ++ corr)) SUBSET domain t2.locals` by
      (full_simp_tac(srw_ss())[SUBSET_DEF,domain_lookup,lookup_list_to_num_set,EVERY_MEM]
       \\ REPEAT STRIP_TAC \\ RES_TAC THEN1
        (`lookup x t1.locals <> NONE` by METIS_TAC []
         \\ Cases_on `lookup x t1.locals` \\ full_simp_tac(srw_ss())[] \\ METIS_TAC [])
       \\ full_simp_tac(srw_ss())[var_corr_def,get_var_def,lookup_map]
       \\ IMP_RES_TAC LIST_REL_MEM_IMP \\ full_simp_tac(srw_ss())[])
    \\ full_simp_tac(srw_ss())[] \\ Cases_on `r.clock < ticks + 1`
    \\ full_simp_tac(srw_ss())[] THEN1
     (`r.clock < ticks \/ r.clock = ticks` by decide_tac \\ full_simp_tac(srw_ss())[]
      \\ full_simp_tac(srw_ss())[state_rel_def, funpow_dec_clock_clock,data_to_bvi_result_def]
      \\ Cases_on `tail` \\ full_simp_tac(srw_ss())[state_rel_def, funpow_dec_clock_clock]
      \\ full_simp_tac(srw_ss())[cut_env_def,data_to_bvi_result_def,dec_clock_def])
    \\ `~(r.clock < ticks)` by decide_tac \\ full_simp_tac(srw_ss())[]
    \\ `(FUNPOW dec_clock ticks t2).clock ≠ 0` by simp [funpow_dec_clock_clock]
    \\ full_simp_tac(srw_ss())[]
    \\ FULL_SIMP_TAC std_ss [compile_exp_def]
    \\ Q.PAT_X_ASSUM `(res,s2) = bb` (ASSUME_TAC o GSYM)
    \\ FULL_SIMP_TAC std_ss []
    \\ `evaluate ([exp],MAP data_to_bvi_v args',dec_clock (ticks + 1) r) = (res,s2) ∧
        (∀k ws. res ≠ Rerr (Rraise (Jump k ws)))` by
        (Cases_on `evaluate ([exp],MAP data_to_bvi_v args',dec_clock (ticks+1) r)`
         \\ gvs [AllCaseEqs(),evaluate_Return_GENLIST_Var]) \\ full_simp_tac(srw_ss())[]
    \\ fs [NOT_LESS]
    \\ FIRST_X_ASSUM (qspecl_then
                      [`call_env args' ss (FUNPOW dec_clock (ticks+1) t2)`,
                       `LENGTH args'`,
                       `GENLIST I (LENGTH args')`,`T`,`[]`,`[]`]mp_tac)
    \\ FULL_SIMP_TAC std_ss []
    \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
     (FULL_SIMP_TAC (srw_ss()) [state_rel_def,dataSemTheory.dec_clock_def,
                                bviSemTheory.dec_clock_def,var_corr_def,get_var_def,LIST_REL_REVERSE_EQ,
                                LIST_REL_lookup_fromList_MAP,lookup_fromList_outside,jump_exc_NONE,call_env_def,
                                funpow_dec_clock_clock,lookup_map,flush_state_def,LET_DEF])
    \\ STRIP_TAC \\ full_simp_tac(srw_ss())[LET_DEF]
    \\ MP_TAC (Q.SPECL [`prog`,
                        `call_env args' ss (FUNPOW dec_clock (ticks+1) t2)`] optimise_correct)
    \\ full_simp_tac(srw_ss())[] \\ SIMP_TAC std_ss [call_env_def,flush_state_def]
    \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
     (BasicProvers.FULL_CASE_TAC \\ full_simp_tac(srw_ss())[funpow_dec_clock_clock]
      \\ REPEAT STRIP_TAC \\ gvs [data_to_bvi_result_def])
    \\ REPEAT STRIP_TAC \\ full_simp_tac(srw_ss())[COUNT_LIST_GENLIST,LET_DEF]
    \\ full_simp_tac(srw_ss())[FUNPOW_dec_clock_code,LET_DEF]
    \\ full_simp_tac(srw_ss())[GSYM ADD1,FUNPOW_SUC]
    \\ Cases_on `pres` \\ full_simp_tac(srw_ss())[] \\ FULL_SIMP_TAC std_ss []
    \\ REPEAT STRIP_TAC \\ FULL_SIMP_TAC std_ss []
    \\ FULL_SIMP_TAC (srw_ss()) [call_env_def,flush_state_def,
                                 bviSemTheory.dec_clock_def,dataSemTheory.dec_clock_def,LET_DEF]
    \\ REV_FULL_SIMP_TAC (srw_ss()) [FUNPOW_dec_clock_code,GSYM state_rel_peak_safe]
    >- (`!k ws. x <> Rerr (Rraise (ExitTo k ws))` by
        (rpt strip_tac \\ Cases_on `isReturn res` \\ gvs [])
    \\ full_simp_tac(srw_ss())[case_not_ExitTo]
    \\ qexists_tac `ls`
    \\ conj_tac >- fs [state_rel_def]
    \\ conj_tac >- fs []
    \\ conj_tac >- (strip_tac \\ gvs [])
    \\ strip_tac \\ fs []
    \\ drule_then (qspecl_then [`safe`,`peak`,`ls'`,`smx`] ASSUME_TAC) jump_exc_peak_safe
    \\ fs [state_fupdcanon]))
    >- (`?c2 vy n2. compile (n1 + rets) (GENLIST (λi. n1 + i) rets ++ corr) tail live js [y] =
        (c2,vy,n2)` by METIS_TAC [PAIR]
    \\ full_simp_tac(srw_ss())[LET_DEF]
    \\ FULL_SIMP_TAC std_ss [LET_DEF,evaluate_def,call_env_def,flush_state_def,
                             evaluate_mk_ticks,flush_state_def]
    \\ Cases_on `evaluate (xs,env,s1)`
    \\ reverse (Cases_on `q`) \\ FULL_SIMP_TAC (srw_ss()) []
    \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`t1`,`n`,`corr`,`F`,`live`,`js`])
    \\ rpt var_eq_tac >> full_simp_tac(srw_ss())[] >> strip_tac
    \\ Cases_on `pres`
    \\ FULL_SIMP_TAC (srw_ss()) []
    >- (qexists_tac `ls` \\ rw [])
    >- (Cases_on `find_code (SOME dest) a r.code` \\ FULL_SIMP_TAC std_ss []
    \\ Cases_on `x` \\ FULL_SIMP_TAC std_ss []
    \\ Q.MATCH_ASSUM_RENAME_TAC `find_code (SOME dest) a r.code = SOME (args,exp)`
    \\ FULL_SIMP_TAC (srw_ss()) []
    \\ `t2.clock = r.clock` by FULL_SIMP_TAC std_ss [state_rel_def]
    \\ first_assum (mp_then Any assume_tac get_vars_thm)
    \\ first_assum (mp_then Any assume_tac get_vars_lift_thm)
    \\ fs [] \\ rveq
    \\ first_assum (mp_then Any assume_tac find_code_lemma)
    \\ first_x_assum (first_assum o (mp_then Any assume_tac))
    \\ fs [] \\ rveq
    \\ FULL_SIMP_TAC (srw_ss()) [] \\ POP_ASSUM (K ALL_TAC)
    \\ `domain (list_to_num_set (live ++ corr)) SUBSET domain t2.locals` by
      (full_simp_tac(srw_ss())[SUBSET_DEF,domain_lookup,lookup_list_to_num_set,EVERY_MEM]
       \\ REPEAT STRIP_TAC \\ RES_TAC THEN1
        (`lookup x t1.locals <> NONE` by METIS_TAC []
         \\ Cases_on `lookup x t1.locals` \\ full_simp_tac(srw_ss())[] \\ METIS_TAC [])
       \\ full_simp_tac(srw_ss())[var_corr_def,get_var_def,lookup_map]
       \\ IMP_RES_TAC LIST_REL_MEM_IMP \\ full_simp_tac(srw_ss())[])
    \\ full_simp_tac(srw_ss())[] \\ Cases_on `r.clock < ticks + 1`
    \\ full_simp_tac(srw_ss())[] THEN1
     (`r.clock < ticks \/ r.clock = ticks` by decide_tac \\ full_simp_tac(srw_ss())[]
      \\ full_simp_tac(srw_ss())[state_rel_def, funpow_dec_clock_clock,data_to_bvi_result_def,
           ALL_DISTINCT_GENLIST, cut_env_def]
      \\ full_simp_tac(srw_ss())[funpow_dec_clock_clock,dec_clock_def,LET_DEF])
    \\ `~(r.clock < ticks)` by decide_tac
    \\ `~(r.clock ≤ ticks)` by decide_tac
    \\ full_simp_tac(srw_ss())[ALL_DISTINCT_GENLIST, cut_env_def]
    \\ FULL_SIMP_TAC std_ss [compile_exp_def]
    \\ Cases_on `evaluate ([exp],MAP data_to_bvi_v args',dec_clock (ticks + 1) r)`
    \\ Q.MATCH_ASSUM_RENAME_TAC
         `evaluate ([exp],MAP data_to_bvi_v args',dec_clock (ticks + 1) r) = (res4,r4)`
    \\ `res4 ≠ Rerr (Rabort Rtype_error) ∧
        (∀k ws. res4 ≠ Rerr (Rraise (Jump k ws)))` by (Cases_on `res4` \\ gvs[AllCaseEqs()])
    \\ Q.ABBREV_TAC `env2 = (inter t2.locals (list_to_num_set (live ++ corr)))`
    \\ qpat_x_assum `∀res' s2' t1' n' corr' tail' live' js'. _`
         (qspecl_then [`res4`,`r4`,
            `call_env args' ss (push_env env2 F (FUNPOW dec_clock (ticks+1) t2))`,
            `LENGTH args'`,`GENLIST I (LENGTH args')`,`T`,`[]`,`[]`] mp_tac)
    \\ FULL_SIMP_TAC std_ss []
    \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
     (FULL_SIMP_TAC (srw_ss()) [state_rel_def,dataSemTheory.dec_clock_def,
                                bviSemTheory.dec_clock_def,var_corr_def,get_var_def,LIST_REL_REVERSE_EQ,
                                LIST_REL_lookup_fromList_MAP,lookup_fromList_outside,push_env_def,
                                call_env_def,FUNPOW_dec_clock_code,lookup_map,flush_state_def,LET_DEF]
      \\ STRIP_TAC \\ FULL_SIMP_TAC std_ss []
      \\ `jump_exc t2 ≠ NONE` by
           (`isException res` by (Cases_on `res4` \\ gvs[AllCaseEqs()]) \\ res_tac \\ fs[])
      \\ Cases_on `jump_exc t2` \\ full_simp_tac(srw_ss())[]
      \\ IMP_RES_TAC jump_exc_IMP
      \\ SIMP_TAC (srw_ss()) [jump_exc_def,FUNPOW_dec_clock_code]
      \\ IMP_RES_TAC LASTN_TL \\ full_simp_tac(srw_ss())[]
      \\ DECIDE_TAC)
    >- (REPEAT STRIP_TAC
    \\ MP_TAC (Q.SPECL [`prog`,`call_env args' ss
                        (push_env env2 F (FUNPOW dec_clock (ticks+1) t2))`]
               optimise_correct) \\ full_simp_tac(srw_ss())[]
    \\ SIMP_TAC std_ss [call_env_def,flush_state_def]
    \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
     (BasicProvers.FULL_CASE_TAC \\ full_simp_tac(srw_ss())[]
      \\ REPEAT STRIP_TAC \\ gvs [data_to_bvi_result_def])
    \\ REPEAT STRIP_TAC \\ full_simp_tac(srw_ss())[]
    \\ full_simp_tac(srw_ss())[FUNPOW_dec_clock_code,COUNT_LIST_GENLIST]
    \\ full_simp_tac(srw_ss())[GSYM ADD1,FUNPOW_SUC]
    \\ Cases_on `pres` \\ full_simp_tac(srw_ss())[call_env_def,flush_state_def,LET_DEF]
    \\ Cases_on `x` \\ full_simp_tac(srw_ss())[] \\ rpt var_eq_tac
    \\ full_simp_tac(srw_ss())[data_to_bvi_result_def]
    >- (`isReturn res4` by (Cases_on `res4` \\ gvs[AllCaseEqs()])
    \\ full_simp_tac(srw_ss())[] \\ rveq \\ full_simp_tac(srw_ss())[]
    \\ Cases_on `LENGTH a = rets` \\ full_simp_tac(srw_ss())[]
    \\ `pop_env (t2' with <|locals_size := ls'; stack_max := smx;
                            safe_for_space := safe; peak_heap_length := peak|>) =
          SOME (t2' with <|stack := t2.stack; locals := env2; handler := t2.handler;
                           locals_size := t2.locals_size; stack_max := smx;
                           safe_for_space := safe; peak_heap_length := peak|>)`
       by (Q.PAT_X_ASSUM `xx = t2'.stack` (ASSUME_TAC o GSYM)
           \\ FULL_SIMP_TAC (srw_ss()) [call_env_def,push_env_def,flush_state_def,
                                        pop_env_def,dataSemTheory.dec_clock_def,
                                        bviSemTheory.dec_clock_def,FUNPOW_dec_clock_code,LET_DEF])
    \\ full_simp_tac(srw_ss())[]
    \\ qmatch_goalsub_abbrev_tac `evaluate (c2, t1d)`
    \\ `js_ok (n1 + rets) js (GENLIST (λi. i+n1) rets ++ corr) live` by
      (irule js_ok_mono \\ qexistsl_tac [`corr`,`live`,`n`]
       \\ rw [MEM_GENLIST] \\ simp [])
    \\ first_x_assum (qspecl_then
         [`res`,`s2`,`t1d`,`n1+rets`,`GENLIST (λi. i+n1) rets ++ corr`,`tail`,`live`,`js`] mp_tac)
    \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC
    >- (rpt conj_tac
    >- full_simp_tac(srw_ss())[]
    >- full_simp_tac(srw_ss())[]
    >- (Q.UNABBREV_TAC `t1d`
    \\ simp[var_corr_def, set_vars_def, lookup_map]
    \\ irule EVERY2_APPEND_suff
    \\ conj_tac
    >- (simp[LIST_REL_EL_EQN, EL_MAP, EL_GENLIST, lookup_map, get_var_def] \\ rw[]
        \\ DEP_REWRITE_TAC [lookup_union] \\ simp[lookup_fromAList]
        \\ qexists_tac `EL n' a`
        \\ `ALOOKUP (ZIP (GENLIST (λi. i + n1) (LENGTH a),a)) (n' + n1) = SOME (EL n' a)` by
             (irule ALOOKUP_ALL_DISTINCT_MEM \\ simp[MAP_ZIP, ALL_DISTINCT_GENLIST, MEM_ZIP]
              \\ qexists_tac `n'` \\ simp[EL_GENLIST])
        \\ simp[])
    >- (`!k. MEM k corr ⇒ k < n1` by
      (rpt strip_tac \\ fs[MEM_EL] \\ rveq
       \\ qpat_x_assum `var_corr env corr _` mp_tac
       \\ simp[var_corr_def, LIST_REL_EL_EQN, get_var_def, lookup_map]
       \\ rw[] \\ first_x_assum drule \\ rw[]
       \\ Cases_on `lookup (EL n' corr) t2.locals` \\ fs[] \\ res_tac)
    \\ `!k. k < n1 ⇒ ~MEM k (GENLIST (λi. i + n1) rets)` by rw[MEM_GENLIST]
    \\ `!k. MEM k corr ⇒
         lookup k (union (fromAList (ZIP (GENLIST (λi. i + n1) rets,a))) env2) =
         lookup k t2.locals` by
       (rpt strip_tac \\ `k < n1` by res_tac \\ `~MEM k (GENLIST (λi. i + n1) rets)` by res_tac
        \\ simp[lookup_union]
        \\ `ALOOKUP (ZIP (GENLIST (λi. i + n1) rets,a)) k = NONE` by
             simp[ALOOKUP_NONE, MAP_ZIP, LENGTH_GENLIST]
        \\ simp[] \\ Q.UNABBREV_TAC `env2` \\ simp[lookup_inter_alt]
        \\ simp[lookup_fromAList]
        \\ `k ∈ domain (list_to_num_set (live ++ corr))` by simp[domain_list_to_num_set]
        \\ simp[])
    \\ fs[var_corr_def, LIST_REL_EL_EQN] \\ rw[]
    \\ `MEM (EL n' corr) corr` by (simp[MEM_EL] \\ metis_tac[])
    \\ first_x_assum drule \\ rw[get_var_def, lookup_map]
    \\ res_tac \\ fs[]
    \\ qpat_x_assum `∀n. n < LENGTH corr ⇒ get_var _ (map data_to_bvi_v t2.locals) = _`
         (qspec_then `n'` mp_tac)
    \\ simp[get_var_def, lookup_map]))
    >- (Q.UNABBREV_TAC `t1d` \\ rpt strip_tac \\ simp[set_vars_def, lookup_union]
    \\ `ALOOKUP (ZIP (GENLIST (λi. i + n1) rets,a)) k = NONE` by
         simp[ALOOKUP_NONE, MAP_ZIP, LENGTH_GENLIST, MEM_GENLIST]
    \\ simp[lookup_fromAList] \\ Q.UNABBREV_TAC `env2` \\ simp[lookup_inter_alt]
    \\ rw[] \\ first_x_assum irule \\ simp[])
    >- (Q.UNABBREV_TAC `t1d` \\ fs[set_vars_def] \\ fs[state_rel_def])
    >- (Q.UNABBREV_TAC `t1d` \\ simp[set_vars_def, EVERY_MEM] \\ Q.X_GEN_TAC `m` \\ strip_tac
    \\ `m ∈ domain (list_to_num_set (live ++ corr))` by simp[domain_list_to_num_set, MEM_APPEND]
    \\ simp[lookup_union, lookup_fromAList]
    \\ Cases_on `ALOOKUP (ZIP (GENLIST (λi. i + n1) rets,a)) m` \\ simp[]
    \\ Q.UNABBREV_TAC `env2` \\ simp[lookup_inter_alt]
    \\ fs[SUBSET_DEF, domain_lookup] \\ res_tac \\ fs[])
    >- (strip_tac
    \\ `jump_exc t2 ≠ NONE` by metis_tac[]
    \\ `t1d.stack = t2.stack ∧ t1d.handler = t2.handler` by
         (Q.UNABBREV_TAC `t1d` \\ simp[set_vars_def])
    \\ fs[jump_exc_def]
    \\ Cases_on `LASTN (t2.handler + 1) t2.stack` \\ fs[]
    \\ Cases_on `h` \\ fs[])
    >- simp [])
    >- (strip_tac
    \\ `t1d.stack = t2.stack ∧ t1d.handler = t2.handler` by
         (Q.UNABBREV_TAC `t1d` \\ simp[set_vars_def])
    \\ gvs[]
    \\ `∀k x. lookup k t1.locals = SOME x ∧ (¬MEM k live ⇒ MEM k corr) ⇒
             lookup k t1d.locals = SOME x` by
       (rpt strip_tac
        \\ `lookup k t2.locals = SOME x` by metis_tac[]
        \\ `k < n1` by res_tac
        \\ Q.UNABBREV_TAC `t1d` \\ simp[set_vars_def, lookup_union, lookup_fromAList]
        \\ `~MEM k (GENLIST (λi. i + n1) (LENGTH a))` by rw[MEM_GENLIST]
        \\ `ALOOKUP (ZIP (GENLIST (λi. i + n1) (LENGTH a),a)) k = NONE` by
             simp[ALOOKUP_NONE, MAP_ZIP, LENGTH_GENLIST]
        \\ simp[] \\ Q.UNABBREV_TAC `env2` \\ simp[lookup_inter_alt]
        \\ `k ∈ domain (list_to_num_set (live ++ corr))` by
             (simp[domain_list_to_num_set, MEM_APPEND] \\ metis_tac[])
        \\ simp[])
    \\ Cases_on `pres` \\ gvs[]
    >- (rpt conj_tac
    >- (qpat_x_assum `var_corr (MAP data_to_bvi_v a ++ env) _ _` mp_tac
        \\ simp[var_corr_def, LENGTH_GENLIST, listTheory.LIST_REL_APPEND_EQ])
    >- (strip_tac \\ fs[jump_exc_def]
        \\ Cases_on `LASTN (t2''.handler + 1) t2''.stack` \\ fs[] \\ Cases_on `h` \\ fs[]))
    >- (qexists_tac `ls`
    \\ `t1d.stack = t2.stack ∧ t1d.handler = t2.handler` by
         (Q.UNABBREV_TAC `t1d` \\ simp[set_vars_def])
    \\ conj_tac >- (strip_tac \\ gvs[]) \\ simp[]
    \\ irule jump_rel_trans
    \\ qpat_x_assum `jump_rel _ _ _ _ _ _ _` $ irule_at Any
    \\ simp [] \\ metis_tac [])))
    >- (reverse (Cases_on `e`) >> full_simp_tac(srw_ss())[data_to_bvi_result_def]
    >- (IMP_RES_TAC jump_exc_IMP \\ fs [state_rel_def])
    \\ rename1 `SOME (Rerr (Rraise r1))`
    \\ reverse (Cases_on `r1`) \\ full_simp_tac(srw_ss())[data_to_bvi_result_def]
    \\ IMP_RES_TAC jump_exc_IMP
    \\ FULL_SIMP_TAC (srw_ss()) [call_env_def,flush_state_def,push_env_def,
                                 dataSemTheory.dec_clock_def,bviSemTheory.dec_clock_def,LET_DEF]
    \\ SIMP_TAC (srw_ss()) [jump_exc_def]
    \\ full_simp_tac(srw_ss())[FUNPOW_dec_clock_code,GSYM state_rel_peak_safe]
    \\ Cases_on `t2.handler = LENGTH t2.stack` THEN1
     (FULL_SIMP_TAC std_ss [Q.SPEC `x::xs` LASTN_LENGTH_ID |> SIMP_RULE std_ss [LENGTH,ADD1]]
      \\ full_simp_tac(srw_ss())[])
    \\ `t2.handler < LENGTH t2.stack` by DECIDE_TAC
    \\ FULL_SIMP_TAC std_ss []
    \\ IMP_RES_TAC LASTN_TL
    \\ FULL_SIMP_TAC (srw_ss()) []
    \\ ONCE_ASM_REWRITE_TAC []
    \\ fs [state_component_equality,state_rel_def])))))
QED

Resume compile_correct[Join]:
   (note_tac "Join"
    \\ once_rewrite_tac [GSYM (List.nth (CONJUNCTS compile_def,13))]
    \\ qabbrev_tac `ts = GENLIST (\i. n' + i) n`
    \\ `?c2 v2 n2. compile (n' + n) corr tail live (ts::js) [body] = (c2,v2,n2)`
         by METIS_TAC [PAIR]
    \\ `?c1 v1 n1. compile n2 (ts ++ corr) tail live js [rhs] = (c1,v1,n1)`
         by METIS_TAC [PAIR]
    \\ qabbrev_tac `d2 = if tail then c2 else Seq c2 (Move n1 (HD v2))`
    \\ qabbrev_tac `d1 = if tail then c1 else Seq c1 (Move n1 (HD v1))`
    \\ qabbrev_tac `m2 = if tail then LN else list_to_num_set (n1::live ++ corr)`
    \\ `compile n' corr tail live js [Join n rhs body] =
          (Join (list_to_num_set (live ++ corr)) d2
             (list_to_num_set (ts ++ live ++ corr)) d1 m2,[n1],n1+1)` by
      (simp_tac std_ss [compile_def,LET_THM] \\ asm_simp_tac std_ss []
       \\ rw [Abbr`d1`,Abbr`d2`,Abbr`m2`])
    \\ asm_rewrite_tac [] \\ simp [evaluate_def]
    \\ `!k. MEM k live \/ MEM k corr ==> lookup k t1.locals <> NONE` by
      (rpt strip_tac >- (fs [EVERY_MEM] \\ res_tac)
       \\ imp_res_tac var_corr_MEM)
    \\ `!k. MEM k live \/ MEM k corr ==> k < n'` by metis_tac [NOT_LESS]
    \\ `?l0. cut_env (list_to_num_set (live ++ corr)) t1.locals = SOME l0 /\
              !k. lookup k l0 =
                  if MEM k (live ++ corr) then lookup k t1.locals else NONE` by
      (irule cut_env_list \\ fs [EVERY_MEM])
    \\ `?res1 r1. evaluate ([body],env,s1) = (res1,r1)` by METIS_TAC [PAIR]
    \\ `res1 <> Rerr (Rabort Rtype_error)` by (strip_tac \\ gvs [])
    \\ first_x_assum (qspecl_then
         [`res1`,`r1`,`t1 with locals := l0`,`n'+n`,`corr`,`tail`,`live`,`ts::js`]
         mp_tac)
    \\ impl_tac >- (
        `js_ok (n' + n) (ts::js) corr live` by
          (`js_ok (n' + n) js corr live` by
             (irule js_ok_LESS_EQ \\ qexists_tac `n'` \\ simp [])
           \\ `!i. MEM (n' + i) corr \/ MEM (n' + i) live ==> F` by
             (rpt strip_tac \\ res_tac \\ fs [])
           \\ fs [js_ok_def,Abbr`ts`,ALL_DISTINCT_GENLIST,EVERY_GENLIST])
        \\ simp [] \\ rpt conj_tac
        >- (irule var_corr_cong \\ qexists_tac `t1.locals` \\ simp [])
        >- fs [state_rel_def]
        >- fs [EVERY_MEM]
        \\ strip_tac \\ gvs [jump_exc_NONE])
    \\ strip_tac
    \\ Cases_on `?ws. res1 = Rerr (Rraise (Jump 0 ws))`
    >- (
        gvs [] \\ Cases_on `pres` \\ gvs [jump_rel_def]
        \\ `LENGTH ws = n` by (CCONTR_TAC \\ gvs [])
        \\ `LENGTH ts = n` by simp [Abbr`ts`]
        \\ `evaluate (d2,t1 with locals := l0) =
              (SOME (Rerr (Rraise (ExitTo 0 []))),t2)` by rw [Abbr`d2`,evaluate_def]
        \\ gvs []
        \\ `!k x. lookup k t1.locals = SOME x /\ (~MEM k live ==> MEM k corr) ==>
                   lookup k t2.locals = SOME x` by
          (rpt strip_tac \\ first_x_assum irule \\ simp [] \\ metis_tac [])
        \\ `!k. MEM k live \/ MEM k corr ==> lookup k t2.locals <> NONE` by
          (rpt strip_tac \\ Cases_on `lookup k t1.locals` \\ res_tac \\ fs []
           \\ metis_tac [NOT_SOME_NONE])
        \\ qspecl_then [`ts ++ live ++ corr`,`t2.locals`] mp_tac cut_env_list
        \\ impl_tac
        >- (fs [EVERY_MEM] \\ rpt strip_tac \\ imp_res_tac var_corr_MEM)
        \\ strip_tac \\ simp []
        \\ imp_res_tac compile_LESS_EQ
        \\ `!k. MEM k ts ==> n' <= k /\ k < n2` by
          (rw [Abbr`ts`,MEM_GENLIST] \\ fs [])
        \\ first_x_assum (qspecl_then
             [`res`,`s2`,`t2 with locals := l1`,`n2`,`ts ++ corr`,`tail`,`live`,`js`]
             mp_tac)
        \\ impl_tac
        >- (simp [] \\ rpt conj_tac
            >- (fs [var_corr_def] \\ irule EVERY2_APPEND_suff
                \\ fs [GSYM var_corr_def] \\ rw []
                \\ irule var_corr_cong
                >- (qexists_tac `t2.locals` \\ simp [])
                \\ qexists_tac `t1.locals` \\ rw []
                \\ Cases_on `lookup v t1.locals` \\ metis_tac [NOT_SOME_NONE])
            >- (rw [] \\ res_tac \\ fs [])
            >- fs [state_rel_def]
            >- fs [EVERY_MEM]
            >- (strip_tac \\ fs [jump_exc_def] \\ every_case_tac \\ gvs [])
            \\ irule js_ok_mono \\ qexistsl_tac [`corr`,`live`,`n'`]
            \\ simp [] \\ metis_tac [])
        \\ strip_tac \\ gvs []
        \\ rename1 `evaluate (c1,t2 with locals := l1) = (pres,t3)`
        \\ `!k x. lookup k t1.locals = SOME x /\ (~MEM k live ==> MEM k corr) ==>
                   lookup k l1 = SOME x` by (rw [] \\ metis_tac [])
        \\ reverse (Cases_on `pres`)
        >- (rename1 `evaluate (c1,_) = (SOME r3,t3)`
            \\ `evaluate (d1,t2 with locals := l1) = (SOME r3,t3)` by
               rw [Abbr`d1`,evaluate_def]
            \\ fs [] \\ qexists_tac `ls` \\ simp []
            \\ conj_tac >- (strip_tac \\ fs [])
            \\ rpt strip_tac \\ gvs []
            \\ first_x_assum irule \\ Cases_on `MEM i live` \\ fs [])
        \\ Cases_on `res` \\ fs []
        \\ imp_res_tac compile_SING_IMP \\ gvs []
        \\ `?w. a = [w]` by gvs [var_corr_def,LIST_REL_CONS2]
        \\ gvs []
        \\ rename1 `compile n2 _ _ _ _ _ = (c1,[v1],n1)`
        \\ qspecl_then [`c1`,`t2 with locals := l1`,`t3`,`w`,`v1`,`live`,`corr`,`n1`,
             `t1`,`s2`,`env`] mp_tac evaluate_join_end
        \\ impl_tac
        >- (simp [] \\ rpt conj_tac
            >- gvs [var_corr_def,LIST_REL_APPEND_EQ]
            >- (rpt strip_tac \\ first_x_assum irule
                \\ Cases_on `MEM k live` \\ fs [])
            \\ rpt strip_tac \\ res_tac \\ fs [])
        \\ strip_tac \\ fs [Abbr`d1`,Abbr`m2`])
    \\ fs [] \\ rveq
    \\ `!k x. lookup k t1.locals = SOME x /\ (~MEM k live ==> MEM k corr) ==>
           lookup k l0 = SOME x` by (rw [] \\ metis_tac [])
    \\ reverse (Cases_on `pres`)
    >- (rename1 `evaluate (c2,_) = (SOME r2,t2)`
        \\ `evaluate (d2,t1 with locals := l0) = (SOME r2,t2)` by
           rw [Abbr`d2`,evaluate_def]
        \\ fs []
        \\ Cases_on `isJump res1`
        >- (gvs [jump_rel_def] \\ Cases_on `k` \\ gvs [] \\ metis_tac [])
        \\ `res = res1 /\ s2 = r1` by (every_case_tac \\ gvs [])
        \\ gvs []
        \\ `!k ws. r2 <> Rerr (Rraise (ExitTo k ws))` by
          (rpt strip_tac \\ Cases_on `isReturn res` \\ gvs [])
        \\ MAP_EVERY qexists_tac [`t2`,`SOME r2`,`ls`]
        \\ conj_tac >- (every_case_tac \\ gvs [])
        \\ fs [] \\ strip_tac \\ fs [])
    \\ Cases_on `res1` \\ gvs []
    \\ imp_res_tac compile_LESS_EQ
    \\ imp_res_tac compile_SING_IMP \\ gvs []
    \\ `?w. a = [w]` by gvs [var_corr_def,LIST_REL_CONS2]
    \\ gvs []
    \\ rename1 `compile _ _ _ _ _ [body] = (c2,[v2],n2)`
    \\ qspecl_then [`c2`,`t1 with locals := l0`,`t2`,`w`,`v2`,`live`,`corr`,`n1`,
         `t1`,`r1`,`env`] mp_tac evaluate_join_end
    \\ impl_tac
    >- (simp [] \\ rpt strip_tac \\ res_tac \\ fs [])
    \\ strip_tac \\ fs [Abbr`d2`,Abbr`m2`])
QED

Resume compile_correct[Exit]:
   (note_tac "Exit"
    \\ `?c1 vs n1. compile n' corr F live js xs = (c1,vs,n1)` by METIS_TAC [PAIR]
    \\ `?res1 r. evaluate (xs,env,s) = (res1,r)` by METIS_TAC [PAIR]
    \\ first_x_assum (qspecl_then
         [`res1`,`r`,`t1`,`n'`,`corr`,`F`,`live`,`js`] mp_tac)
    \\ impl_tac >- (Cases_on `res1` \\ gvs [])
    \\ strip_tac \\ gvs [evaluate_def]
    \\ reverse (Cases_on `res1`) \\ Cases_on `pres` \\ gvs []
    >- (qexists_tac `ls` \\ simp [])
    \\ `LENGTH corr = LENGTH env` by
      (fs [var_corr_def] \\ imp_res_tac LIST_REL_LENGTH)
    \\ drule_all compile_vars \\ strip_tac
    \\ `ALL_DISTINCT (any_el n js []) /\
        EVERY (\v. v < n' /\ ~MEM v corr /\ ~MEM v live) (any_el n js [])` by
      (rw [any_el_ALT] \\ fs [js_ok_def,EVERY_EL])
    \\ qspecl_then [`any_el n js []`,`vs`,`a`,`t2`] mp_tac evaluate_moves
    \\ impl_tac
    >- (fs [EVERY_MEM] \\ rpt strip_tac \\ res_tac \\ fs [])
    \\ strip_tac \\ simp []
    \\ conj_tac >- fs [state_rel_def]
    \\ simp [jump_rel_def] \\ rw []
    >- (fs [EVERY_MEM] \\ metis_tac [])
    \\ fs [any_el_ALT,var_corr_def] \\ imp_res_tac LIST_REL_LENGTH
    \\ fs [])
QED

Finalise compile_correct;

val compile_exp_lemma = compile_correct
  |> Q.SPECL [`[exp]`,`env`,`s1`,`res`,`s2`,`t1`,`n`,`GENLIST I n`,`T`,`[]`,`[]`]
  |> SIMP_RULE std_ss [LENGTH,GSYM compile_exp_def,option_case_NONE_F,
       PULL_EXISTS,EVERY_DEF];

Theorem compile_exp_correct:
   ^(compile_exp_lemma |> concl |> dest_imp |> fst) ∧
   (∀vs. res ≠ Rerr (Rraise (Ret vs))) ∧
   (∀k vs. res ≠ Rerr (Rraise (Jump k vs))) ==>
    ∃t2 prog vs next_var r.
      evaluate (compile_exp n exp,t1) = (SOME r,t2) /\
      state_rel s2 t2 /\ data_to_bvi_result r = res
Proof
  REPEAT STRIP_TAC \\ MP_TAC compile_exp_lemma \\ full_simp_tac(srw_ss())[]
  \\ REPEAT STRIP_TAC \\ full_simp_tac(srw_ss())[compile_exp_def,LET_DEF]
  \\ MP_TAC (Q.SPECL [`prog`,`t1`] optimise_correct) \\ full_simp_tac(srw_ss())[]
  \\ impl_tac >- (rpt strip_tac \\ gvs [data_to_bvi_result_def])
  \\ srw_tac[][COUNT_LIST_GENLIST]
  \\ Q.EXISTS_TAC `t2 with <| locals_size := ls';
                              stack_max := smx;
                              safe_for_space := safe;
                              peak_heap_length := peak |> `
  \\ Q.EXISTS_TAC `r`
  \\ rw [GSYM state_rel_peak_safe]
  \\ gvs [state_rel_def]
QED

Theorem state_rel_dec_clock[local]:
  state_rel s1 t1 ⇒ state_rel (dec_clock 1 s1) (dec_clock t1)
Proof
  srw_tac[][state_rel_def,bviSemTheory.dec_clock_def,dataSemTheory.dec_clock_def]
QED

Theorem compile_part_evaluate:
   evaluate ([Call 0 (SOME start) [] NONE],[],s1) = (res,s2) ∧
   res ≠ Rerr (Rabort Rtype_error) ∧ state_rel s1 t1 ∧
   isEmpty t1.locals ∧ (∀x. res = Rerr (Rraise x) ⇒ jump_exc t1 ≠ NONE)
   ⇒ ∃r t2.
      evaluate ((Call NONE (SOME start) [] NONE),t1) = (SOME r,t2) ∧
      state_rel s2 t2 ∧ data_to_bvi_result r = res
Proof
  srw_tac[][bviSemTheory.evaluate_def,dataSemTheory.evaluate_def
           ,get_vars_def,find_code_def,dataSemTheory.find_code_def]
  \\ Cases_on`lookup start s1.code`
  \\ full_simp_tac(srw_ss())[]
  \\ qmatch_assum_rename_tac`lookup start s1.code = SOME p`
  \\ PairCases_on`p`
  \\ `lookup start t1.code = SOME (p0,compile_exp p0 p1,p2)`
     by (full_simp_tac(srw_ss())[state_rel_def,code_rel_def])
  \\ full_simp_tac(srw_ss())[]
  \\ IF_CASES_TAC >> full_simp_tac(srw_ss())[] >> var_eq_tac
  \\ `s1.clock = t1.clock`
     by full_simp_tac(srw_ss())[state_rel_def]
  \\ IF_CASES_TAC >> full_simp_tac(srw_ss())[]
  >- (full_simp_tac(srw_ss())[call_env_def,state_rel_def,flush_state_def]
     \\ rpt var_eq_tac >> simp[data_to_bvi_result_def])
  \\ simp[] >> full_simp_tac(srw_ss())[]
  \\ first_assum(subterm split_pair_case0_tac o concl)
  \\ full_simp_tac(srw_ss())[]
  \\ drule (GEN_ALL compile_exp_correct)
  \\ simp[var_corr_def,SIMP_RULE std_ss [NULL_EQ]NULL_GENLIST]
  \\ imp_res_tac state_rel_dec_clock
  \\ disch_then(drule o (CONV_RULE(STRIP_QUANT_CONV(LAND_CONV(move_conj_left(same_const``state_rel`` o fst o strip_comb))))))
  \\ simp[]
  \\ impl_tac
  >- (simp[lookup_def,dataSemTheory.dec_clock_def]
     \\ full_simp_tac(srw_ss())[jump_exc_def]
     \\ every_case_tac >> full_simp_tac(srw_ss())[]
     \\ rpt var_eq_tac >> full_simp_tac(srw_ss())[])
  \\ strip_tac
  \\ simp[call_env_def,fromList_def]
  \\ qmatch_goalsub_abbrev_tac `state_locals_fupd (K LN) s0`
  \\ `s0 with locals := LN = s0`
     by (UNABBREV_ALL_TAC \\ EVAL_TAC >> simp[state_component_equality])
  \\ Q.UNABBREV_TAC `s0`
  \\ pop_assum SUBST1_TAC >> simp[]
  \\ qmatch_goalsub_abbrev_tac `state_locals_size_fupd (K ls)`
  \\ qmatch_goalsub_abbrev_tac `state_stack_max_fupd (K smx)`
  \\ qmatch_goalsub_abbrev_tac `state_safe_for_space_fupd (K sfs)`
  \\ drule_then (qspecl_then [`smx`,`sfs`,`t1.peak_heap_length`] ASSUME_TAC)
                evaluate_smx_safe_peak_swap
  \\ fs []
  \\ drule_then (qspecl_then [`ls`] ASSUME_TAC) evaluate_swap_local_sizes
  \\ fs []
  \\ qmatch_goalsub_abbrev_tac `evaluate (_,z1)`
  \\ qmatch_asmsub_abbrev_tac `evaluate (_,z0)`
  \\ `z0 = z1` by (UNABBREV_ALL_TAC \\ EVAL_TAC \\ fs [state_component_equality])
  \\ `s2 = s'` by (every_case_tac \\ fs [])
  \\ fs [state_rel_def] \\ every_case_tac \\ fs []
QED

Theorem MAP_FST_compile_prog[simp]:
   ∀prog. MAP FST (compile_prog prog) = MAP FST prog
Proof
  simp[compile_prog_def,MAP_MAP_o,MAP_EQ_f,FORALL_PROD,compile_part_def]
QED

Theorem compile_prog_evaluate:
   evaluate ([Call 0 (SOME start) [] NONE],[],
     initial_state ffi0 (fromAList prog) co (λcfg prog. cc cfg (compile_prog prog)) pe
       aw k) = (r,s) ∧
   r ≠ Rerr (Rabort Rtype_error) ∧ (∀x. r ≠ Rerr (Rraise x))
   ⇒  ∃r2 s2.
       evaluate (Call NONE (SOME start) [] NONE,
         initial_state ffi0 (fromAList (compile_prog prog)) ((I ## compile_prog) o co) cc pe aw T lims ss k) = (SOME r2,s2) ∧
         state_rel s s2 ∧ data_to_bvi_result r2 = r
Proof
  srw_tac[][]
  \\ match_mp_tac (GEN_ALL compile_part_evaluate)
  \\ asm_exists_tac >> simp[]
  \\ simp[initial_state_def,state_rel_def]
  \\ simp[code_rel_def,wf_fromAList,domain_fromAList,lookup_fromAList]
  \\ simp[compile_prog_def,ALOOKUP_MAP,compile_part_thm,lookup_map,lookup_def]
QED

Theorem FST_compile_part[simp]:
   FST (compile_part a) = (FST a)
Proof
  PairCases_on`a` \\ EVAL_TAC
QED

(* observational semantics *)

Theorem compile_prog_semantics:
  semantics (ffi0:'ffi ffi_state)
            (fromAList prog) co
            (λcfg prog. cc cfg (compile_prog prog)) pe
              aw start ≠ Fail
  ⇒ semantics ffi0
              (fromAList (compile_prog prog))
              ((I ## compile_prog) o co) cc pe aw lim ss start =
    semantics ffi0
              (fromAList prog) co
              (λcfg prog. cc cfg (compile_prog prog)) pe
              aw start
Proof
  simp[bviSemTheory.semantics_def]
  \\ IF_CASES_TAC >> full_simp_tac(srw_ss())[]
  \\ DEEP_INTRO_TAC some_intro >> simp[]
  \\ conj_tac
  >- (qx_gen_tac`res`>>srw_tac[][]
     \\ simp[dataSemTheory.semantics_def]
     \\ IF_CASES_TAC >> full_simp_tac(srw_ss())[]
     >- (qhdtm_x_assum`bviSem$evaluate`kall_tac
        \\ last_x_assum(qspec_then`k'`mp_tac)>>simp[]
        \\ goal_term (subterm (fn tm => Cases_on`^(assert(has_pair_type)tm)`))
        \\ spose_not_then strip_assume_tac
        \\ drule_then (qspecl_then [`ss`,`lim`] mp_tac) compile_prog_evaluate
        \\ impl_tac >- ( srw_tac[][] >> strip_tac >> full_simp_tac(srw_ss())[])
        \\ strip_tac >> full_simp_tac(srw_ss())[] >> rveq
        \\ every_case_tac >> full_simp_tac(srw_ss())[]
        \\ Cases_on `e` >> fs [data_to_bvi_result_def]
        \\ rename1 `Rraise rr` \\ Cases_on `rr` \\ fs [data_to_bvi_result_def])
     \\ DEEP_INTRO_TAC some_intro >> simp[]
     \\ conj_tac
     >- (gen_tac >> strip_tac >> rveq >> simp[]
        \\ qmatch_assum_abbrev_tac`bviSem$evaluate (exps,[],ss0) = _`
        \\ qmatch_assum_abbrev_tac`dataSem$evaluate (bxps,bs) = _`
        \\ qspecl_then[`exps`,`[]`,`ss0`]mp_tac
             (INST_TYPE [beta|->``:'ffi``]
                        bviPropsTheory.evaluate_add_to_clock_io_events_mono)
        \\ Q.ISPECL_THEN[`bxps`,`bs`]mp_tac
              dataPropsTheory.evaluate_add_clock_io_events_mono
        \\ simp[bviPropsTheory.inc_clock_def,Abbr`ss0`,Abbr`bs`]
        \\ disch_then(qspec_then`k`strip_assume_tac)
        \\ disch_then(qspec_then`k'`strip_assume_tac)
        \\ qpat_x_assum `evaluate _ = (r,s)` assume_tac
        \\ drule bviPropsTheory.evaluate_add_clock
        \\ disch_then(qspec_then `k'` mp_tac)
        \\ impl_tac >- rpt(PURE_FULL_CASE_TAC >> fs[])
        \\ qpat_x_assum `evaluate _ = (SOME r',s')` assume_tac
        \\ drule dataPropsTheory.evaluate_add_clock
        \\ disch_then(qspec_then `k` mp_tac)
        \\ impl_tac >- rpt(PURE_FULL_CASE_TAC >> fs[])
        \\ simp[inc_clock_def]
        \\ ntac 2 strip_tac >> unabbrev_all_tac
        \\ drule_then (qspecl_then [`ss`,`lim`] mp_tac)compile_prog_evaluate
        \\ impl_tac >- ( every_case_tac >> full_simp_tac(srw_ss())[] )
        \\ strip_tac >> rveq >> fs[state_rel_def]
        \\ rpt(PURE_FULL_CASE_TAC >> fs[data_to_bvi_result_def]))
     \\ drule_then (qspecl_then [`ss`,`lim`] mp_tac) compile_prog_evaluate
     \\ impl_tac
     >- (last_x_assum(qspec_then`k`mp_tac)
        \\ full_simp_tac(srw_ss())[]
        \\ rpt strip_tac
        \\ full_simp_tac(srw_ss())[])
     \\ strip_tac
     \\ asm_exists_tac >> simp[]
     \\ full_simp_tac(srw_ss())[state_rel_def]
     \\ every_case_tac >> full_simp_tac(srw_ss())[data_to_bvi_result_def])
  \\ strip_tac
  \\ simp[dataSemTheory.semantics_def]
  \\ IF_CASES_TAC >> full_simp_tac(srw_ss())[]
  >- (last_x_assum(qspec_then`k`mp_tac)
     \\ goal_term (subterm (fn tm => Cases_on`^(assert (can dest_prod o type_of) tm)`))
     \\ strip_tac
     \\ drule_then (qspecl_then [`ss`,`lim`] mp_tac) compile_prog_evaluate
     \\ impl_tac
        >- (conj_tac >> spose_not_then strip_assume_tac >> full_simp_tac(srw_ss())[])
     \\ strip_tac
     \\ full_simp_tac(srw_ss())[] >> srw_tac[][]
     \\ every_case_tac >> full_simp_tac(srw_ss())[]
     \\ Cases_on `e` >> fs [data_to_bvi_result_def]
     \\ rename1 `Rraise rr` \\ Cases_on `rr` \\ fs [data_to_bvi_result_def])
  \\ DEEP_INTRO_TAC some_intro >> simp[]
  \\ conj_tac
  >- (spose_not_then strip_assume_tac
     \\ last_x_assum(qspec_then`k`mp_tac)
     \\ goal_term (subterm (fn tm => Cases_on`^(assert (can dest_prod o type_of) tm)`))
     \\ strip_tac
     \\ drule_then (qspecl_then [`ss`,`lim`] mp_tac) compile_prog_evaluate
     \\ impl_tac
     >- (conj_tac >> spose_not_then strip_assume_tac >> full_simp_tac(srw_ss())[])
     \\ strip_tac
     \\ full_simp_tac(srw_ss())[] >> srw_tac[][]
     \\ every_case_tac >> full_simp_tac(srw_ss())[]
     \\ last_x_assum(qspec_then`k`mp_tac)
     \\ simp[]
     \\ every_case_tac >> simp[]
     \\ rev_full_simp_tac(srw_ss())[state_rel_def,data_to_bvi_result_def])
  \\ strip_tac
  \\ rpt(AP_TERM_TAC ORELSE AP_THM_TAC)
  \\ simp[FUN_EQ_THM] >> gen_tac
  \\ rpt (AP_TERM_TAC ORELSE AP_THM_TAC)
  \\ goal_term (subterm (fn tm => Cases_on`^(assert (can dest_prod o type_of) tm)`) o rhs)
  \\ drule_then (qspecl_then [`ss`,`lim`] mp_tac) compile_prog_evaluate
  \\ impl_tac
  >- (conj_tac >> spose_not_then strip_assume_tac >> full_simp_tac(srw_ss())[]
     \\ last_x_assum(qspec_then`k`mp_tac)>>simp[])
  \\ strip_tac >> simp[]
  \\ full_simp_tac(srw_ss())[state_rel_def]
QED

Theorem get_code_labels_iAssign[simp]:
   ∀a b c d e. get_code_labels (iAssign a b c d e) = closLang$assign_get_code_label b
Proof
  rw[bvi_to_dataTheory.iAssign_def]
  \\ EVAL_TAC
QED

Theorem get_code_labels_moves[local,simp]:
  !ts vs. get_code_labels (moves ts vs) = {}
Proof
  Induct \\ Cases_on `vs` \\ simp [bvi_to_dataTheory.moves_def]
QED

Theorem get_code_labels_compile:
   ∀a b c d js e. get_code_labels (FST (compile a b c d js e)) ⊆
    BIGUNION (set (MAP get_code_labels e))
Proof
  recInduct bvi_to_dataTheory.compile_ind
  \\ rw[bvi_to_dataTheory.compile_def]
  \\ rpt(pairarg_tac \\ fs[])
  \\ fs[SUBSET_DEF]
  \\ rw[] \\ fs[]
  \\ qmatch_asmsub_abbrev_tac`mk_ticks a b`
  \\ qspecl_then[`a`,`b`]mp_tac dataPropsTheory.get_code_labels_mk_ticks
  \\ simp[SUBSET_DEF]
  \\ disch_then drule \\ rw[Abbr`b`,Abbr`a`]
  \\ qmatch_asmsub_abbrev_tac`mk_ticks a b`
  \\ qspecl_then[`a`,`b`]mp_tac dataPropsTheory.get_code_labels_mk_ticks
  \\ simp[SUBSET_DEF]
  \\ disch_then drule \\ rw[Abbr`b`,Abbr`a`]
QED

Theorem compile_prog_good_code_labels:
   ∀p. good_code_labels p elabs ⇒ good_code_labels (bvi_to_data$compile_prog p) elabs
Proof
  simp[bvi_to_dataTheory.compile_prog_def]
  \\ simp[dataPropsTheory.good_code_labels_def, MAP_MAP_o, o_DEF, LAMBDA_PROD]
  \\ simp[bvi_to_dataTheory.compile_part_def]
  \\ simp[FST_triple]
  \\ simp[bviPropsTheory.good_code_labels_def]
  \\ simp[SUBSET_DEF, PULL_EXISTS, MEM_MAP, FORALL_PROD, EXISTS_PROD]
  \\ rw[]
  \\ first_x_assum irule
  \\ goal_assum(first_assum o mp_then Any mp_tac)
  \\ fs[bvi_to_dataTheory.compile_exp_def]
  \\ fs[bvi_to_dataTheory.optimise_def]
  \\ qmatch_asmsub_abbrev_tac`get_code_labels (simp a b)`
  \\ qspecl_then[`a`,`b`]mp_tac data_simpProofTheory.get_code_labels_simp
  \\ simp_tac std_ss [SUBSET_DEF]
  \\ disch_then drule
  \\ rw[Abbr`a`,Abbr`b`]
  \\ qmatch_asmsub_abbrev_tac`FST (compile a b c)`
  \\ qspecl_then[`a`,`b`,`c`]mp_tac data_liveProofTheory.get_code_labels_compile
  \\ simp[SUBSET_DEF]
  \\ disch_then drule
  \\ rw[Abbr`a`, Abbr`b`, Abbr`c`]
  \\ qmatch_asmsub_abbrev_tac`FST (compile a b c d js e)`
  \\ qspecl_then[`a`,`b`,`c`,`d`,`js`,`e`]mp_tac get_code_labels_compile
  \\ simp[SUBSET_DEF,Abbr`c`]
  \\ disch_then drule
  \\ simp[Abbr`e`]
QED
