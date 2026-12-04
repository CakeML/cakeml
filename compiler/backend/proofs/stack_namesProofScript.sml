(*
  Correctness proof for stack_names
*)
Theory stack_namesProof
Libs
  preamble dep_rewrite[qualified]
Ancestors
  wordSem
  stack_names stackSem stackProps

val _ = bring_to_front_overload"prog_comp"{Name="prog_comp",Thy="stack_names"};
val _ = bring_to_front_overload"comp"{Name="comp",Thy="stack_names"};

val _ = temp_delsimps ["fromAList_def"]

Definition rename_state_def:
  rename_state compile_rest f s =
   s with
   <| regs := MAP_KEYS (find_name f) s.regs
    ; code := fromAList (compile f (toAList s.code))
    ; compile := compile_rest
    ; compile_oracle := (I ## compile f ## I) o s.compile_oracle
    ; ffi_save_regs := IMAGE (find_name f) s.ffi_save_regs
    |>
End

Theorem rename_state_with_clock:
   rename_state c f (s with clock := k) = rename_state c f s with clock := k
Proof
  EVAL_TAC
QED

Theorem rename_state_const[simp]:
   (rename_state c f s).memory = s.memory ∧
   (rename_state c f s).be = s.be ∧
   (rename_state c f s).mdomain = s.mdomain ∧
   (rename_state c f s).malloc_arena = s.malloc_arena ∧
   (rename_state c f s).malloc_oracle = s.malloc_oracle ∧
   (rename_state c f s).malloc_state = s.malloc_state ∧
   (rename_state c f s).sh_mdomain = s.sh_mdomain ∧
   (rename_state c f s).code_buffer = s.code_buffer ∧
   (rename_state c f s).clock = s.clock ∧
   (rename_state c f s).compile = c ∧
   (rename_state c f s).use_stack = s.use_stack ∧
   (rename_state c f s).fp_regs = s.fp_regs
Proof
  EVAL_TAC
QED

Theorem rename_state_with_memory:
   rename_state c f (s with memory := k) = rename_state c f s with memory := k
Proof
  EVAL_TAC
QED

Theorem dec_clock_rename_state:
   dec_clock (rename_state c x y) = rename_state c x (dec_clock y)
Proof
  EVAL_TAC >> simp[state_component_equality]
QED

Theorem mem_load_rename_state[simp]:
   mem_load x (rename_state c f s) = mem_load x s
Proof
  EVAL_TAC
QED

Theorem mem_store_rename_state[simp]:
   mem_store x y (rename_state c f s) = OPTION_MAP (rename_state c f) (mem_store x y s)
Proof
  EVAL_TAC >> rw[] >> EVAL_TAC >> rw[]
QED

Theorem get_var_find_name[simp]:
   BIJ (find_name f) UNIV UNIV ==>
    get_var (find_name f v) (rename_state c f s) = get_var v s
Proof
  fs [get_var_def,rename_state_def,FLOOKUP_DEF,MAP_KEYS_def]
  \\ rpt strip_tac \\ imp_res_tac BIJ_IMP_11 \\ fs []
  \\ rw [] \\ fs [] \\ once_rewrite_tac [EQ_SYM_EQ]
  \\ match_mp_tac (MAP_KEYS_def |> SPEC_ALL |> CONJUNCT2 |> MP_CANON)
  \\ fs [INJ_DEF]
QED

Theorem get_var_imm_find_name[simp]:
   BIJ (find_name f) UNIV UNIV ⇒
   get_var_imm (ri_find_name f ri) (rename_state c f s) =
   get_var_imm ri s
Proof
  Cases_on`ri`>>EVAL_TAC>>strip_tac>>
  dep_rewrite.DEP_REWRITE_TAC[FLOOKUP_MAP_KEYS] >>
  conj_tac >- metis_tac[INJ_DEF,BIJ_IMP_11,IN_UNIV] >>
  DEEP_INTRO_TAC some_intro >> simp[] >>
  fs[GSYM tlookup_def] >>
  metis_tac[BIJ_DEF,INJ_DEF,IN_UNIV,FLOOKUP_DEF]
QED

Theorem FLOOKUP_rename_state_find_name[simp]:
   BIJ (find_name f) UNIV UNIV ⇒
   FLOOKUP (rename_state c f s).regs (find_name f k) = FLOOKUP s.regs k
Proof
  rw[BIJ_DEF] >>
  rw[rename_state_def] >>
  simp[FLOOKUP_MAP_KEYS_MAPPED]
QED

Theorem sh_mem_load_rename_state[simp]:
  BIJ (find_name f) UNIV UNIV ⇒
  sh_mem_load (find_name f x) y (rename_state c f s) =
  (FST (sh_mem_load x y s), (rename_state c f) (SND (sh_mem_load x y s)))
Proof
  rw[sh_mem_load_def,ffiTheory.call_FFI_def]>>every_case_tac>>
  gs[rename_state_def,BIJ_DEF]>>
  dep_rewrite.DEP_REWRITE_TAC[MAP_KEYS_FUPDATE]>>
  metis_tac[BIJ_IMP_11,INJ_DEF,IN_UNIV]
QED

Theorem sh_mem_store_rename_state[simp]:
  BIJ (find_name f) UNIV UNIV ⇒
  sh_mem_store (find_name f x) y (rename_state c f s) =
  (FST (sh_mem_store x y s):'a stackSem$result option, (rename_state c f) (SND (sh_mem_store x y s)))
Proof
  strip_tac>>
  simp[sh_mem_store_def,ffiTheory.call_FFI_def,get_var_def]>>every_case_tac>>
  gs[rename_state_def]
QED

Theorem sh_mem_load_byte_rename_state[simp]:
  BIJ (find_name f) UNIV UNIV ⇒
  sh_mem_load_byte (find_name f x) y (rename_state c f s) =
  (FST (sh_mem_load_byte x y s), (rename_state c f) (SND (sh_mem_load_byte x y s)))
Proof
  rw[sh_mem_load_byte_def,ffiTheory.call_FFI_def]>>every_case_tac>>
  gs[rename_state_def,BIJ_DEF]>>
  dep_rewrite.DEP_REWRITE_TAC[MAP_KEYS_FUPDATE]>>
  metis_tac[BIJ_IMP_11,INJ_DEF,IN_UNIV]
QED

Theorem sh_mem_store_byte_rename_state[simp]:
  BIJ (find_name f) UNIV UNIV ⇒
  sh_mem_store_byte (find_name f x) y (rename_state c f s) =
  (FST (sh_mem_store_byte x y s), (rename_state c f) (SND (sh_mem_store_byte x y s)))
Proof
  simp[sh_mem_store_byte_def,ffiTheory.call_FFI_def]>>every_case_tac>>
  gs[rename_state_def]
QED

Theorem sh_mem_load16_rename_state[simp]:
  BIJ (find_name f) UNIV UNIV ⇒
  sh_mem_load16 (find_name f x) y (rename_state c f s) =
  (FST (sh_mem_load16 x y s), (rename_state c f) (SND (sh_mem_load16 x y s)))
Proof
  rw[sh_mem_load16_def,ffiTheory.call_FFI_def]>>every_case_tac>>
  gs[rename_state_def,BIJ_DEF]>>
  dep_rewrite.DEP_REWRITE_TAC[MAP_KEYS_FUPDATE]>>
  metis_tac[BIJ_IMP_11,INJ_DEF,IN_UNIV]
QED

Theorem sh_mem_store16_rename_state[simp]:
  BIJ (find_name f) UNIV UNIV ⇒
  sh_mem_store16 (find_name f x) y (rename_state c f s) =
  (FST (sh_mem_store16 x y s), (rename_state c f) (SND (sh_mem_store16 x y s)))
Proof
  simp[sh_mem_store16_def,ffiTheory.call_FFI_def]>>every_case_tac>>
  gs[rename_state_def]
QED

Theorem sh_mem_load32_rename_state[simp]:
  BIJ (find_name f) UNIV UNIV ⇒
  sh_mem_load32 (find_name f x) y (rename_state c f s) =
  (FST (sh_mem_load32 x y s), (rename_state c f) (SND (sh_mem_load32 x y s)))
Proof
  rw[sh_mem_load32_def,ffiTheory.call_FFI_def]>>every_case_tac>>
  gs[rename_state_def,BIJ_DEF]>>
  dep_rewrite.DEP_REWRITE_TAC[MAP_KEYS_FUPDATE]>>
  metis_tac[BIJ_IMP_11,INJ_DEF,IN_UNIV]
QED

Theorem sh_mem_store32_rename_state[simp]:
  BIJ (find_name f) UNIV UNIV ⇒
  sh_mem_store32 (find_name f x) y (rename_state c f s) =
  (FST (sh_mem_store32 x y s), (rename_state c f) (SND (sh_mem_store32 x y s)))
Proof
  simp[sh_mem_store32_def,ffiTheory.call_FFI_def]>>every_case_tac>>
  gs[rename_state_def]
QED

Theorem sh_mem_op_rename_store[simp]:
  BIJ (find_name f) UNIV UNIV ⇒
  sh_mem_op op (find_name f r) a (rename_state c f s) =
  (FST (sh_mem_op op r a s), (rename_state c f) (SND (sh_mem_op op r a s)))
Proof
  Cases_on ‘op’>>rw[sh_mem_op_def]
QED

Theorem prog_comp_eta[local]:
  prog_comp f = λ(x,y). (x,(comp f ## I) y)
Proof
  rw[prog_comp_def,FUN_EQ_THM,FORALL_PROD]
QED

Theorem find_code_rename_state[simp]:
   BIJ (find_name f) UNIV UNIV ⇒
   find_code (dest_find_name f dest) (rename_state c f s).regs (rename_state c f s).code =
   OPTION_MAP (comp f) (find_code dest s.regs s.code)
Proof
  strip_tac >>
  Cases_on`dest`>>rw[find_code_def,rename_state_def,dest_find_name_def] >- (
    simp[lookup_fromAList,compile_def,prog_comp_eta,ALOOKUP_MAP,ALOOKUP_toAList] >>
    Cases_on `lookup x s.code` >> simp[] >> Cases_on `x'` >> simp[] ) >>
  dep_rewrite.DEP_REWRITE_TAC[FLOOKUP_MAP_KEYS] >>
  conj_tac >- metis_tac[BIJ_IMP_11,INJ_DEF,IN_UNIV] >>
  DEEP_INTRO_TAC some_intro >> simp[] >>
  reverse conj_tac >- (
    rw[] >> simp[FLOOKUP_DEF] >> rw[] >> metis_tac[] ) >>
  rw[] >>
  `x = y` by metis_tac[BIJ_IMP_11] >>
  rw[FLOOKUP_DEF] >>
  simp[lookup_fromAList,compile_def,prog_comp_eta,ALOOKUP_MAP,ALOOKUP_toAList] >>
  CASE_TAC >> simp[] >>
  CASE_TAC >> simp[] >>
  Cases_on `lookup n s.code` >> simp[] >> Cases_on `x` >> simp[]
QED

Theorem set_var_find_name:
   BIJ (find_name f) UNIV UNIV ⇒
   rename_state c f (set_var x y z) =
   set_var (find_name f x) y (rename_state c f z)
Proof
  rw[set_var_def,rename_state_def,state_component_equality] >>
  match_mp_tac MAP_KEYS_FUPDATE >>
  metis_tac[BIJ_IMP_11,INJ_DEF,IN_UNIV]
QED

Theorem set_fp_var_find_name:
    rename_state c f (set_fp_var x y z) =
   set_fp_var x y (rename_state c f z)
Proof
  rw[set_fp_var_def,rename_state_def,state_component_equality]
QED

Theorem inst_rename:
   BIJ (find_name f) UNIV UNIV ⇒
   inst (inst_find_name f i) (rename_state c f s) =
   OPTION_MAP (rename_state c f) (inst i s)
Proof
  rw[inst_def] >>
  rw[inst_find_name_def] >>
  CASE_TAC >> fs[] >- (
    EVAL_TAC >>
    simp[state_component_equality] >>
    dep_rewrite.DEP_REWRITE_TAC[MAP_KEYS_FUPDATE] >>
    conj_tac >- (
      fs[BIJ_IFF_INV,INJ_DEF] >>
      metis_tac[] ) >>
    simp[fmap_eq_flookup,FLOOKUP_UPDATE] >>
    gen_tac >>
    `INJ (find_name f) (FDOM s.regs) UNIV` by
      metis_tac[BIJ_IMP_11,INJ_DEF,IN_UNIV] >>
    simp[FLOOKUP_MAP_KEYS] >>
    DEEP_INTRO_TAC some_intro >> simp[] >>
    simp[tlookup_def] ) >>
  CASE_TAC >> fs[assign_def,word_exp_def] >>
  CASE_TAC >> rfs[get_vars_def,get_fp_var_def] >>
  every_case_tac >> fs[LET_THM,word_exp_def,ri_find_name_def] >>
  rw[] >> fs[] >> rfs[] >> rw[set_var_find_name,set_fp_var_find_name]
  \\ every_case_tac \\ fs [wordSemTheory.word_op_def]
  \\ rw [] \\ fs [] \\ fs [BIJ_DEF,INJ_DEF] \\ res_tac
  \\ fs [rename_state_with_memory]
QED

Theorem MAP_FST_compile[simp]:
   MAP FST (stack_names$compile f c) = MAP FST c
Proof
  rw[compile_def,MAP_MAP_o,MAP_EQ_f,prog_comp_def,FORALL_PROD]
QED

Theorem domain_rename_state_code[simp]:
   domain (rename_state c f s).code = domain s.code
Proof
  rw[rename_state_def,domain_fromAList,toAList_domain,EXTENSION]
QED

Theorem comp_STOP_Loop[local]:
  comp f (STOP (Loop c1)) =
    STOP (Loop (comp f c1))
Proof
  simp [Once comp_def] \\ fs [STOP_def]
QED

Theorem get_labels_comp[local]:
  !f p. get_labels (comp f p) = get_labels p
Proof
  HO_MATCH_MP_TAC stack_namesTheory.comp_ind \\ rw []
  \\ Cases_on `p` \\ once_rewrite_tac [comp_def] \\ fs []
  \\ every_case_tac \\ fs [get_labels_def]
QED

Theorem loc_check_rename_state[local]:
  loc_check (rename_state c f s).code (l1,l2) =
    loc_check s.code (l1,l2)
Proof
  fs [loc_check_def,rename_state_def,lookup_fromAList,compile_def,prog_comp_def]
  \\ simp[lookup_fromAList,compile_def,prog_comp_eta,ALOOKUP_MAP,ALOOKUP_toAList]
  \\ fs [PULL_EXISTS,get_labels_comp]
QED

Theorem lookup_rename_state_code:
  lookup n (rename_state c f s).code = OPTION_MAP (comp f ## I) (lookup n s.code)
Proof
  simp[rename_state_def,lookup_fromAList,compile_def,prog_comp_eta,
       ALOOKUP_MAP,ALOOKUP_toAList]
  \\ CONV_TAC (DEPTH_CONV ETA_CONV) \\ simp[]
QED

Theorem domain_live_find_name:
  domain (live_find_name f live) = IMAGE (find_name f) (domain live)
Proof
  simp[live_find_name_def,domain_fromAList,MAP_MAP_o,o_DEF,LAMBDA_PROD,
       EXTENSION,MEM_MAP,EXISTS_PROD,MEM_toAList]
  \\ simp[domain_lookup]
QED

Theorem rename_state_cut_regs:
  BIJ (find_name f) UNIV UNIV ⇒
  rename_state c f s with regs :=
    DRESTRICT (rename_state c f s).regs (domain (live_find_name f live)) =
  rename_state c f (s with regs := DRESTRICT s.regs (domain live))
Proof
  rw[rename_state_def,domain_live_find_name,state_component_equality]
  \\ irule DRESTRICT_MAP_KEYS_IMAGE \\ fs[BIJ_DEF]
QED

Overload names_leaf[local] =
  “λq. case q of
       | Seq _ _ => F | If _ _ _ _ _ => F | Loop _ => F | Call _ _ _ _ => F
       | JumpLower _ _ _ _ => F | RawCall _ _ => F | Tick => F | _ => T”

(* the constructs that run in lock-step: no Tick and no subprogram *)
Theorem comp_leaf[local]:
  ∀q s r t.
     evaluate (q,s) = (r,t) /\ names_leaf q /\ BIJ (find_name f) UNIV UNIV /\
     ~s.use_alloc /\ ~s.use_store /\ ~s.use_stack /\
     s.compile = (λcfg. c cfg o (stack_names$compile f))
     ==>
     evaluate (comp f q, rename_state c f s) = (r, rename_state c f t)
Proof
  Cases \\ rpt strip_tac \\ fs[]
  >~ [‘Skip’] >- (gvs [evaluate_def,Once comp_def,rename_state_def])
  >~ [‘Break’] >- (gvs [evaluate_def,Once comp_def,rename_state_def])
  >~ [‘Continue’] >- (gvs [evaluate_def,Once comp_def,rename_state_def])
  >~ [‘Alloc’] >- (gvs [evaluate_def,Once comp_def,rename_state_def])
  >~ [‘Set’] >- (gvs [evaluate_def,Once comp_def,rename_state_def])
  >~ [‘Get’] >- (gvs [evaluate_def,Once comp_def,rename_state_def])
  >~ [‘StoreConsts’] >- (gvs [evaluate_def,Once comp_def,rename_state_def])
  >~ [‘OpCurrHeap’] >- (gvs [evaluate_def,Once comp_def,rename_state_def])
  >~ [‘Halt’] >- (
    fs [evaluate_def,Once comp_def] \\ rpt var_eq_tac \\ CASE_TAC \\ fs []
                    \\ rw [] \\ fs [rename_state_def,empty_env_def])
  >~ [‘Inst’] >- (
    fs [evaluate_def,Once comp_def] >>
      every_case_tac >> fs[] >> rveq >> fs[] >>
      imp_res_tac inst_rename >> fs[])
  >~ [‘Return’] >- (fs [evaluate_def,Once comp_def] \\ rpt var_eq_tac \\ every_case_tac
                    \\ fs [rename_state_cut_regs])
  >~ [‘Raise’] >- (fs [evaluate_def,Once comp_def] \\ rpt var_eq_tac \\ every_case_tac
                   \\ fs [rename_state_cut_regs])
  >~ [‘Install’] >- (
    simp[Once comp_def] >>
      fs[evaluate_def] >>
      rpt (TOP_CASE_TAC \\ fs[]) \\
      pairarg_tac>>fs[]>>
      pairarg_tac>>fs[]>>
      qpat_x_assum`(rename_state c f s).compile_oracle _ = _`mp_tac>>
      simp[Once rename_state_def]>> strip_tac>>fs[]>>
      TOP_CASE_TAC>>gvs[compile_def]>>
      qpat_x_assum`_ = (r,t)` mp_tac>>
      TOP_CASE_TAC \\
      rveq>>gvs[compile_def]>>
      ntac 2 (TOP_CASE_TAC>>fs[])>>
      TOP_CASE_TAC>>simp[prog_comp_eta]>>
      fs[rename_state_def,shift_seq_def]>>
      TOP_CASE_TAC>>fs[]>>strip_tac>>
      fs[state_component_equality]>>
      CONJ_TAC>-(
        qpat_x_assum`_=t.regs` sym_sub_tac>>
        dep_rewrite.DEP_REWRITE_TAC[DRESTRICT_MAP_KEYS_IMAGE] >>
        conj_tac >- metis_tac[BIJ_DEF] \\
        dep_rewrite.DEP_REWRITE_TAC[MAP_KEYS_FUPDATE] \\
        fs[INJ_DEF,BIJ_DEF])>>
      CONJ_TAC>-(
        qpat_x_assum`_ = t.compile_oracle` sym_sub_tac>>
        simp[FUN_EQ_THM])>>
      qpat_x_assum`_ = t.code` sym_sub_tac>>
      simp[compile_def,GSYM prog_comp_eta] \\
      dep_rewrite.DEP_REWRITE_TAC[spt_eq_thm] \\
      simp[wf_union,wf_fromAList] \\
      simp[lookup_union,lookup_fromAList,ALOOKUP_MAP,prog_comp_eta,ALOOKUP_toAList] \\
      gen_tac \\
      TOP_CASE_TAC \\ fs[] \\
      TOP_CASE_TAC \\ fs[])
  >~ [‘ShMemOp’] >- (
    rename1 `ShMemOp _ _ ad` \\ Cases_on `ad` \\
    simp[Once comp_def] >>
      fs[evaluate_def] >>
      fs[word_exp_def,IS_SOME_EXISTS,empty_env_def]>>
      simp[sh_mem_op_rename_store]>>
      rpt (CASE_TAC>>gs[])>>
      gs[wordSemTheory.word_op_def,dec_clock_rename_state]>>
      rveq>>gs[rename_state_def])
  >~ [‘DataBufferWrite’] >- (
    simp[Once comp_def] \\
      fs[evaluate_def])
  >~ [‘FFI’] >- (
    simp[Once comp_def] >>
      fs[evaluate_def] >>
      rpt(BasicProvers.TOP_CASE_TAC >> fs[]) >>
      simp[Once rename_state_def] >>
      simp[Once rename_state_def] >>
      simp[Once rename_state_def] >>
      fs[LET_THM] >>
      simp[EVAL``(rename_state c f s).ffi``] >>
      fs[] >> rveq >> fs[rename_state_def,state_component_equality] >>
      dep_rewrite.DEP_REWRITE_TAC[DRESTRICT_MAP_KEYS_IMAGE] >>
      metis_tac[BIJ_DEF])
  >~ [‘Malloc’] >- (
    simp[Once comp_def] >>
      fs[evaluate_def] >>
      rpt(BasicProvers.TOP_CASE_TAC >> fs[]) >>
      Cases_on `s.malloc_oracle 0` >> fs[] >>
      IF_CASES_TAC >> gvs[] >>
      simp[rename_state_def,state_component_equality] >>
      dep_rewrite.DEP_REWRITE_TAC[DRESTRICT_MAP_KEYS_IMAGE] >>
      conj_tac >- metis_tac[BIJ_DEF] >>
      dep_rewrite.DEP_REWRITE_TAC[MAP_KEYS_FUPDATE] >>
      fs[INJ_DEF,BIJ_DEF])
  >~ [‘Free’] >- (
    simp[Once comp_def] >>
      fs[evaluate_def] >>
      rpt(BasicProvers.TOP_CASE_TAC >> fs[]) >>
      simp[Once rename_state_def] >>
      simp[Once rename_state_def] >>
      simp[Once rename_state_def] >>
      rw[] >> fs[] >> rveq >> fs[rename_state_def,state_component_equality] >>
      dep_rewrite.DEP_REWRITE_TAC[DRESTRICT_MAP_KEYS_IMAGE] >>
      metis_tac[BIJ_DEF])
  >~ [‘LocValue’] >- (
    simp[Once comp_def] >> fs[evaluate_def,loc_check_rename_state] >>
      rw[] >> fs[] >> rveq >> fs[set_var_find_name])
  \\ simp[Once comp_def] \\ fs[evaluate_def]
  \\ simp[Once rename_state_def] \\ rveq \\ simp[]
QED

Theorem fix_clock_evaluate[local]:
  evaluate (p,s) = (r,t) ⇒ fix_clock s (r,t) = (r,t)
Proof
  strip_tac \\ imp_res_tac evaluate_clock
  \\ simp[fix_clock_def, state_component_equality, MIN_DEF]
QED

Theorem find_code_INL_rename_state[local,simp]:
  find_code (INL d) (rename_state c f s).regs (rename_state c f s).code =
  OPTION_MAP (comp f) (find_code (INL d) s.regs s.code)
Proof
  simp[find_code_def, rename_state_def, lookup_fromAList, compile_def,
       prog_comp_eta, ALOOKUP_MAP, ALOOKUP_toAList]
  \\ Cases_on `lookup d s.code` \\ simp[] \\ Cases_on `x` \\ simp[]
QED

Theorem dest_Seq_comp[local,simp]:
  dest_Seq (comp f p) = OPTION_MAP (comp f ## comp f) (dest_Seq p)
Proof
  Cases_on `p` \\ simp[Once comp_def, dest_Seq_def]
  \\ every_case_tac \\ simp[dest_Seq_def]
QED

Theorem find_code_rename_state_domsub[local]:
  BIJ (find_name f) UNIV UNIV ⇒
  find_code (dest_find_name f dest)
    ((rename_state c f s).regs \\ find_name f lr) (rename_state c f s).code =
  OPTION_MAP (comp f) (find_code dest (s.regs \\ lr) s.code)
Proof
  strip_tac
  \\ `(rename_state c f s).regs \\ find_name f lr =
        (rename_state c f (s with regs := s.regs \\ lr)).regs ∧
      (rename_state c f s).code = (rename_state c f (s with regs := s.regs \\ lr)).code`
       by simp[rename_state_def, DOMSUB_MAP_KEYS]
  \\ simp[]
QED

Theorem empty_env_rename_state[local]:
  empty_env (rename_state c f s) = rename_state c f (empty_env s)
Proof
  simp[empty_env_def, rename_state_def]
QED

(* Simulation by induction on the run of the compiled program: the
   compiled program has no Tick, so every clock check that it makes is
   also made by the source, which needs extra clock ck for its Ticks. *)
Theorem comp_correct[local]:
  ∀p t r t'.
    evaluate (p,t) = (r,t') ⇒
    ∀q s0. comp f q = p ∧ t = rename_state c f s0 ∧ BIJ (find_name f) UNIV UNIV ∧
           ¬s0.use_alloc ∧ ¬s0.use_store ∧ ¬s0.use_stack ∧
           s0.compile = (λcfg. c cfg o (stack_names$compile f)) ⇒
           ∃ck s1. evaluate (q, s0 with clock := s0.clock + ck) = (r,s1) ∧
                   t' = rename_state c f s1
Proof
  recInduct evaluate_ind \\ rpt conj_tac \\ rpt gen_tac \\ rpt strip_tac \\ rveq
  \\ (DISJ_CASES_TAC (ISPEC “names_leaf q” EXCLUDED_MIDDLE)
      >- (
        qspecl_then [`q`,`s0`] mp_tac comp_leaf
        \\ Cases_on `evaluate (q,s0)` \\ simp[] \\ strip_tac
        \\ qexists_tac `0` \\ gvs[]))
  \\ Cases_on `q` \\ fs[]
  \\ qpat_x_assum `comp f _ = _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [Once comp_def])
  \\ rveq
  >~ [`evaluate (Tick,_)`]
  >- (
    gvs[evaluate_def] \\ qexists_tac `1` \\ qexists_tac `s0`
    \\ simp[dec_clock_def, state_component_equality])
  >~ [`evaluate (Seq _ _,_)`]
  >- (
    qpat_x_assum `evaluate (Seq _ _,_) = _` mp_tac
    \\ simp[Once evaluate_def]
    \\ Cases_on `evaluate (comp f p, rename_state c f s0)` \\ rename1 `_ = (res1,t1)`
    \\ first_x_assum (qspecl_then [`res1`,`t1`] mp_tac) \\ simp[]
    \\ disch_then (qspecl_then [`p`,`s0`] mp_tac) \\ simp[]
    \\ strip_tac \\ rveq \\ rename1 `evaluate (p,_) = (res1,u1)`
    \\ imp_res_tac evaluate_consts \\ fs[]
    \\ reverse (Cases_on `res1`) \\ simp[]
    >- (strip_tac \\ rveq \\ qexists_tac `ck` \\ qexists_tac `u1` \\ simp[Once evaluate_def])
    \\ strip_tac
    \\ qpat_x_assum `NONE = NONE ⇒ _` mp_tac \\ simp[]
    \\ disch_then (qspecl_then [`p0`,`u1`] mp_tac) \\ simp[]
    \\ strip_tac \\ rveq
    \\ qexists_tac `ck + ck'` \\ qexists_tac `s1'`
    \\ simp[Once evaluate_def]
    \\ qpat_x_assum `evaluate (p,_) = _` assume_tac
    \\ drule evaluate_add_clock \\ simp[]
    \\ disch_then (qspec_then `ck'` mp_tac) \\ simp[])
  >~ [`evaluate (If _ _ _ _ _,_)`]
  >- (
    qpat_x_assum `stackSem$evaluate _ = _` mp_tac
    \\ simp[Once evaluate_def]
    \\ Cases_on `get_var n s0` \\ simp[]
    >- (strip_tac \\ rveq \\ qexists_tac `0` \\ qexists_tac `s0` \\ simp[Once evaluate_def])
    \\ Cases_on `get_var_imm r' s0` \\ simp[]
    >- (strip_tac \\ rveq \\ qexists_tac `0` \\ qexists_tac `s0` \\ simp[Once evaluate_def])
    \\ rename1 `word_cmp c' x y`
    \\ Cases_on `word_cmp c' x y` \\ simp[]
    >- (strip_tac \\ rveq \\ qexists_tac `0` \\ qexists_tac `s0` \\ simp[Once evaluate_def])
    \\ rename1 `word_cmp c' x y = SOME b` \\ strip_tac \\ fs[]
    \\ Cases_on `b` \\ fs[]
    >- (
      first_x_assum (qspecl_then [`p`,`s0`] mp_tac) \\ simp[]
      \\ strip_tac \\ qexists_tac `ck` \\ qexists_tac `s1` \\ simp[Once evaluate_def])
    \\ first_x_assum (qspecl_then [`p0`,`s0`] mp_tac) \\ simp[]
    \\ strip_tac \\ qexists_tac `ck` \\ qexists_tac `s1` \\ simp[Once evaluate_def])
  >~ [`evaluate (Loop _,_)`]
  >- (
    qpat_x_assum `stackSem$evaluate _ = _` mp_tac
    \\ simp[Once evaluate_def]
    \\ `∃res1 t1. evaluate (comp f p, rename_state c f s0) = (res1,t1)` by metis_tac[PAIR]
    \\ first_x_assum (drule_then (qspecl_then [`p`,`s0`] mp_tac)) \\ simp[]
    \\ strip_tac \\ rveq \\ rename1 `evaluate (p,_) = (res1,u1)`
    \\ imp_res_tac evaluate_consts \\ fs[]
    \\ reverse (Cases_on `cont_loop res1`) \\ simp[]
    >- (strip_tac \\ rveq \\ qexists_tac `ck` \\ qexists_tac `u1` \\ simp[Once evaluate_def])
    \\ Cases_on `u1.clock = 0` \\ simp[]
    >- (
      strip_tac \\ rveq \\ qexists_tac `ck` \\ qexists_tac `empty_env u1`
      \\ simp[Once evaluate_def, empty_env_rename_state])
    \\ strip_tac
    \\ qpat_x_assum `cont_loop res1 ∧ _ ⇒ _` mp_tac \\ simp[]
    \\ disch_then (qspecl_then [`Loop p`,`dec_clock u1`] mp_tac)
    \\ simp[STOP_def, Once comp_def, dec_clock_rename_state]
    \\ strip_tac \\ rveq
    \\ qexists_tac `ck + ck'` \\ qexists_tac `s1'`
    \\ simp[Once evaluate_def]
    \\ `res1 ≠ SOME TimeOut` by (Cases_on `res1` \\ fs[] \\ rename1 `cont_loop (SOME z)` \\ Cases_on `z` \\ fs[])
    \\ qpat_x_assum `evaluate (p,_) = _` assume_tac
    \\ drule evaluate_add_clock \\ simp[]
    \\ disch_then (qspec_then `ck'` mp_tac) \\ simp[]
    \\ strip_tac \\ fs[STOP_def, dec_clock_def]
    \\ qpat_x_assum `evaluate (Loop p,_) = _` mp_tac
    \\ `ck' + (u1.clock - 1) = ck' + u1.clock - 1` by decide_tac
    \\ simp[])
  >~ [`evaluate (JumpLower _ _ _ _,_)`]
  >- (
    rename1 `JumpLower _ _ _ live`
    \\ qpat_x_assum `stackSem$evaluate _ = _` mp_tac
    \\ simp[Once evaluate_def]
    \\ Cases_on `get_var n s0` \\ simp[]
    >- (
      strip_tac \\ rveq \\ qexists_tac `0` \\ qexists_tac `s0` \\ simp[Once evaluate_def])
    \\ rename1 `get_var n s0 = SOME v1` \\ Cases_on `v1` \\ simp[]
    >~ [`get_var n s0 = SOME (Loc _ _)`]
    >- (
      strip_tac \\ rveq \\ qexists_tac `0` \\ qexists_tac `s0` \\ simp[Once evaluate_def])
    \\ Cases_on `get_var n0 s0` \\ simp[]
    >- (
      strip_tac \\ rveq \\ qexists_tac `0` \\ qexists_tac `s0` \\ simp[Once evaluate_def])
    \\ rename1 `get_var n0 s0 = SOME v2` \\ Cases_on `v2` \\ simp[]
    >~ [`get_var n0 s0 = SOME (Loc _ _)`]
    >- (
      strip_tac \\ rveq \\ qexists_tac `0` \\ qexists_tac `s0` \\ simp[Once evaluate_def])
    \\ rename1 `get_var n s0 = SOME (Word w1)` \\ rename1 `get_var n0 s0 = SOME (Word w2)`
    \\ reverse IF_CASES_TAC \\ simp[]
    >- (
      strip_tac \\ rveq \\ qexists_tac `0` \\ qexists_tac `s0` \\ simp[Once evaluate_def])
    \\ Cases_on `find_code (INL dest) s0.regs s0.code` \\ simp[]
    >- (
      strip_tac \\ rveq \\ qexists_tac `0` \\ qexists_tac `s0` \\ simp[Once evaluate_def])
    \\ rename1 `find_code _ _ _ = SOME q1`
    \\ Cases_on `s0.clock = 0` \\ simp[]
    >- (
      strip_tac \\ rveq \\ qexists_tac `0` \\ qexists_tac `empty_env s0`
      \\ simp[Once evaluate_def, empty_env_rename_state]
      \\ simp[empty_env_def, state_component_equality])
    \\ `rename_state c f s0 with regs :=
          DRESTRICT (rename_state c f s0).regs (domain (live_find_name f live)) =
        rename_state c f (s0 with regs := DRESTRICT s0.regs (domain live))`
      by (irule rename_state_cut_regs \\ fs[])
    \\ pop_assum (fn th => rewrite_tac [th] \\ RULE_ASSUM_TAC (REWRITE_RULE [th]))
    \\ `∃res2 t2. evaluate (comp f q1,
            dec_clock (rename_state c f (s0 with regs := DRESTRICT s0.regs (domain live)))) =
          (res2,t2)`
      by metis_tac[PAIR]
    \\ first_x_assum (qspecl_then [`w1`,`w2`,`comp f q1`] mp_tac) \\ simp[]
    \\ disch_then (qspecl_then [`q1`,
         `dec_clock (s0 with regs := DRESTRICT s0.regs (domain live))`] mp_tac)
    \\ simp[dec_clock_rename_state, dec_clock_def]
    \\ strip_tac \\ rveq \\ strip_tac
    \\ qexists_tac `ck` \\ qexists_tac `s1`
    \\ simp[Once evaluate_def, dec_clock_def]
    \\ Cases_on `bad_fun_return res2` \\ gvs[])
  >~ [`evaluate (RawCall _ _,_)`]
  >- (
    rename1 `RawCall _ live`
    \\ qpat_x_assum `stackSem$evaluate _ = _` mp_tac
    \\ simp[Once evaluate_def, lookup_rename_state_code, dest_Seq_comp]
    \\ Cases_on `lookup dest s0.code` \\ simp[]
    >- (
      strip_tac \\ rveq \\ qexists_tac `0` \\ qexists_tac `s0` \\ simp[Once evaluate_def])
    \\ rename1 `lookup dest s0.code = SOME pm` \\ PairCases_on `pm` \\ simp[]
    \\ Cases_on `dest_Seq pm0` \\ simp[]
    >- (
      strip_tac \\ rveq \\ qexists_tac `0` \\ qexists_tac `s0` \\ simp[Once evaluate_def])
    \\ rename1 `dest_Seq pm0 = SOME pq` \\ PairCases_on `pq` \\ simp[]
    \\ Cases_on `s0.clock = 0` \\ simp[]
    >- (
      strip_tac \\ rveq \\ qexists_tac `0` \\ qexists_tac `empty_env s0`
      \\ simp[Once evaluate_def, empty_env_rename_state]
      \\ simp[empty_env_def, state_component_equality])
    \\ `rename_state c f s0 with regs :=
          DRESTRICT (rename_state c f s0).regs (domain (live_find_name f live)) =
        rename_state c f (s0 with regs := DRESTRICT s0.regs (domain live))`
      by (irule rename_state_cut_regs \\ fs[])
    \\ pop_assum (fn th => rewrite_tac [th] \\ RULE_ASSUM_TAC (REWRITE_RULE [th]))
    \\ `∃res2 t2. evaluate (comp f pq1,
            dec_clock (rename_state c f (s0 with regs := DRESTRICT s0.regs (domain live)))) =
          (res2,t2)`
      by metis_tac[PAIR]
    \\ first_x_assum (qspecl_then [`comp f pm0`,`pm1`,`comp f pq0`,`comp f pq1`] mp_tac)
    \\ simp[lookup_rename_state_code, dest_Seq_comp]
    \\ disch_then (qspecl_then [`pq1`,
         `dec_clock (s0 with regs := DRESTRICT s0.regs (domain live))`] mp_tac)
    \\ simp[dec_clock_rename_state, dec_clock_def]
    \\ strip_tac \\ rveq \\ strip_tac
    \\ qexists_tac `ck` \\ qexists_tac `s1`
    \\ simp[Once evaluate_def, dec_clock_def]
    \\ Cases_on `bad_fun_return res2` \\ gvs[])
  \\ rename1 `Call _ dest _ live`
  \\ Cases_on `o'` \\ fs[]
  >- (
    qpat_x_assum `stackSem$evaluate _ = _` mp_tac
    \\ simp[Once evaluate_def]
    \\ Cases_on `find_code dest s0.regs s0.code` \\ simp[]
    >- (
      strip_tac \\ rveq \\ qexists_tac `0` \\ qexists_tac `s0` \\ simp[Once evaluate_def])
    \\ rename1 `find_code dest s0.regs s0.code = SOME q1`
    \\ reverse (Cases_on `o0`) \\ simp[]
    >- (
      PairCases_on `x` \\ simp[] \\ strip_tac \\ rveq \\ qexists_tac `0` \\ qexists_tac `s0` \\ simp[Once evaluate_def])
    \\ Cases_on `s0.clock = 0` \\ simp[]
    >- (
      strip_tac \\ rveq \\ qexists_tac `0` \\ qexists_tac `empty_env s0`
      \\ simp[Once evaluate_def, empty_env_rename_state]
      \\ simp[empty_env_def, state_component_equality])
    \\ `rename_state c f s0 with regs :=
          DRESTRICT (rename_state c f s0).regs (domain (live_find_name f live)) =
        rename_state c f (s0 with regs := DRESTRICT s0.regs (domain live))`
      by (irule rename_state_cut_regs \\ fs[])
    \\ pop_assum (fn th => rewrite_tac [th] \\ RULE_ASSUM_TAC (REWRITE_RULE [th]))
    \\ `∃res2 t2. evaluate (comp f q1,
            dec_clock (rename_state c f (s0 with regs := DRESTRICT s0.regs (domain live)))) = (res2,t2)`
      by metis_tac[PAIR]
    \\ drule fix_clock_evaluate \\ strip_tac
    \\ first_x_assum (qspec_then `comp f q1` mp_tac) \\ simp[]
    \\ disch_then (qspecl_then [`q1`,`dec_clock (s0 with regs := DRESTRICT s0.regs (domain live))`] mp_tac)
    \\ simp[dec_clock_rename_state, dec_clock_def]
    \\ strip_tac \\ rveq \\ strip_tac
    \\ qexists_tac `ck` \\ qexists_tac `s1`
    \\ drule fix_clock_evaluate \\ strip_tac
    \\ simp[Once evaluate_def, dec_clock_def]
    \\ Cases_on `bad_fun_return res2` \\ gvs[])
  \\ rename1 `SOME rr` \\ PairCases_on `rr` \\ fs[]
  \\ qpat_x_assum `stackSem$evaluate _ = _` mp_tac
  \\ simp[Once evaluate_def, find_code_rename_state_domsub]
  \\ Cases_on `find_code dest (s0.regs \\ rr1) s0.code` \\ simp[]
  >- (
    strip_tac \\ rveq \\ qexists_tac `0` \\ qexists_tac `s0` \\ simp[Once evaluate_def])
  \\ rename1 `find_code dest (s0.regs \\ rr1) s0.code = SOME q1`
  \\ Cases_on `s0.clock = 0` \\ simp[]
  >- (
    strip_tac \\ rveq \\ qexists_tac `0` \\ qexists_tac `empty_env s0`
    \\ simp[Once evaluate_def, empty_env_rename_state]
    \\ simp[empty_env_def, state_component_equality])
  \\ `rename_state c f s0 with regs :=
        DRESTRICT (rename_state c f s0).regs (domain (live_find_name f live)) =
      rename_state c f (s0 with regs := DRESTRICT s0.regs (domain live))`
    by (irule rename_state_cut_regs \\ fs[])
  \\ pop_assum (fn th => rewrite_tac [th] \\ RULE_ASSUM_TAC (REWRITE_RULE [th]))
  \\ `dec_clock (set_var (find_name f rr1) (Loc rr2 rr3) (rename_state c f (s0 with regs := DRESTRICT s0.regs (domain live)))) =
   rename_state c f (dec_clock (set_var rr1 (Loc rr2 rr3) (s0 with regs := DRESTRICT s0.regs (domain live))))`
    by metis_tac[set_var_find_name, dec_clock_rename_state]
  \\ pop_assum (fn th => fs[th])
  \\ `∃res2 t2. evaluate (comp f q1,
        rename_state c f (dec_clock (set_var rr1 (Loc rr2 rr3) (s0 with regs := DRESTRICT s0.regs (domain live))))) = (res2,t2)`
    by metis_tac[PAIR]
  \\ first_x_assum (qspec_then `comp f q1` mp_tac)
  \\ simp[find_code_rename_state_domsub]
  \\ disch_then (qspecl_then [`q1`,`dec_clock (set_var rr1 (Loc rr2 rr3) (s0 with regs := DRESTRICT s0.regs (domain live)))`] mp_tac)
  \\ simp[dec_clock_def, set_var_def]
  \\ strip_tac \\ rveq
  \\ drule fix_clock_evaluate \\ strip_tac
  \\ Cases_on `res2` \\ simp[]
  >- (
    strip_tac \\ rveq \\ qexists_tac `ck` \\ qexists_tac `s1`
    \\ simp[Once evaluate_def, dec_clock_def, set_var_def])
  \\ rename1 `stackSem$evaluate (q1,_) = (SOME rv,_)` \\ Cases_on `rv` \\ simp[]
  >~ [`stackSem$evaluate (q1,_) = (SOME (Result _),_)`]
  >- (
    reverse (Cases_on `w = Loc rr2 rr3`) \\ simp[]
    >- (
      strip_tac \\ rveq \\ qexists_tac `ck` \\ qexists_tac `s1`
      \\ simp[Once evaluate_def, dec_clock_def, set_var_def])
    \\ rveq \\ strip_tac
    \\ qpat_assum `stackSem$evaluate (q1,_) = _` (strip_assume_tac o MATCH_MP evaluate_consts)
    \\ first_x_assum (qspecl_then [`comp f q1`,`rename_state c f s1`] mp_tac)
    \\ impl_tac >- fs[find_code_rename_state_domsub]
    \\ disch_then drule
    \\ disch_then (qspecl_then [`rr0`,`s1`] mp_tac)
    \\ impl_tac >- fs[]
    \\ strip_tac \\ rveq
    \\ qpat_x_assum `stackSem$evaluate (q1,_) = _` assume_tac
    \\ drule evaluate_add_clock \\ simp[]
    \\ disch_then (qspec_then `ck'` assume_tac)
    \\ drule fix_clock_evaluate \\ strip_tac
    \\ qexists_tac `ck + ck'` \\ qexists_tac `s1'`
    \\ simp[Once evaluate_def, dec_clock_def, set_var_def])
  >~ [`stackSem$evaluate (q1,_) = (SOME (Exception _),_)`]
  >- (
    Cases_on `o0` \\ simp[]
    >- (
      strip_tac \\ rveq \\ qexists_tac `ck` \\ qexists_tac `s1`
      \\ simp[Once evaluate_def, dec_clock_def, set_var_def])
    \\ rename1 `stackLang$Call _ _ (SOME hh)` \\ PairCases_on `hh` \\ simp[]
    \\ reverse (Cases_on `w = Loc hh1 hh2`) \\ simp[]
    >- (
      strip_tac \\ rveq \\ qexists_tac `ck` \\ qexists_tac `s1`
      \\ simp[Once evaluate_def, dec_clock_def, set_var_def])
    \\ rveq \\ strip_tac
    \\ qpat_assum `stackSem$evaluate (q1,_) = _` (strip_assume_tac o MATCH_MP evaluate_consts)
    \\ first_x_assum (qspecl_then [`comp f q1`,`rename_state c f s1`,`comp f hh0`,`hh1`,`hh2`] mp_tac)
    \\ impl_tac >- fs[find_code_rename_state_domsub]
    \\ disch_then drule
    \\ disch_then (qspecl_then [`hh0`,`s1`] mp_tac)
    \\ impl_tac >- fs[]
    \\ strip_tac \\ rveq
    \\ qpat_x_assum `stackSem$evaluate (q1,_) = _` assume_tac
    \\ drule evaluate_add_clock \\ simp[]
    \\ disch_then (qspec_then `ck'` assume_tac)
    \\ drule fix_clock_evaluate \\ strip_tac
    \\ qexists_tac `ck + ck'` \\ qexists_tac `s1'`
    \\ simp[Once evaluate_def, dec_clock_def, set_var_def])
  \\ strip_tac \\ rveq \\ qexists_tac `ck` \\ qexists_tac `s1`
  \\ simp[Once evaluate_def, dec_clock_def, set_var_def]
QED

Theorem lprefix_chain_io_events[local]:
  lprefix_chain
    (IMAGE (λk. fromList (SND (stackSem$evaluate (prog, s with clock := k))).ffi.io_events) UNIV)
Proof
  simp[Once (GSYM o_DEF), IMAGE_COMPOSE]
  \\ match_mp_tac prefix_chain_lprefix_chain
  \\ simp[prefix_chain_def, PULL_EXISTS]
  \\ qx_genl_tac [`k1`,`k2`]
  \\ qspecl_then [`k1`,`k2`] mp_tac LESS_EQ_CASES
  \\ simp[LESS_EQ_EXISTS] \\ strip_tac \\ rveq
  >- (
    qspecl_then [`prog`, `s with clock := k1`] mp_tac
      (Q.INST [`extra` |-> `p`] evaluate_add_clock_io_events_mono)
    \\ simp[])
  \\ qspecl_then [`prog`, `s with clock := k2`] mp_tac
       (Q.INST [`extra` |-> `p`] evaluate_add_clock_io_events_mono)
  \\ simp[]
QED

Theorem compile_semantics:
   BIJ (find_name f) UNIV UNIV /\
    ~s.use_alloc /\ ~s.use_store /\ ~s.use_stack /\
    s.compile = (λcfg. c cfg o (compile f)) ==>
    semantics (live_find_name f live) start (rename_state c f s) =
    semantics live start s
Proof
  strip_tac
  \\ qabbrev_tac `P = Call NONE (INL start) NONE live`
  \\ qabbrev_tac `Q = Call NONE (INL start) NONE (live_find_name f live)`
  \\ sg `∀k. ∃ck s1.
        evaluate (P, s with clock := k + ck) =
          (FST (evaluate (Q, rename_state c f s with clock := k)), s1) ∧
        SND (evaluate (Q, rename_state c f s with clock := k)) = rename_state c f s1`
  >- (
    gen_tac
    \\ Cases_on `evaluate (Q, rename_state c f s with clock := k)`
    \\ drule comp_correct
    \\ disch_then (qspecl_then [`f`, `c`, `P`, `s with clock := k`] mp_tac)
    \\ simp[Abbr`P`, Abbr`Q`, comp_def, dest_find_name_def, rename_state_with_clock])
  \\ pop_assum (ASSUME_NAMED_TAC "H1")
  \\ sg `∀k. FST (evaluate (P, s with clock := k)) ≠ SOME TimeOut ⇒
        FST (evaluate (Q, rename_state c f s with clock := k)) =
          FST (evaluate (P, s with clock := k)) ∧
        (SND (evaluate (Q, rename_state c f s with clock := k))).ffi =
          (SND (evaluate (P, s with clock := k))).ffi`
  >- (
    rpt gen_tac \\ strip_tac
    \\ LABEL_ASSUM "H1" (qspec_then `k` strip_assume_tac)
    \\ Cases_on `evaluate (P, s with clock := k)` \\ fs[]
    \\ drule evaluate_add_clock \\ simp[]
    \\ disch_then (qspec_then `ck` mp_tac) \\ simp[rename_state_def])
  \\ pop_assum (ASSUME_NAMED_TAC "H2")
  \\ simp[semantics_def]
  \\ qmatch_goalsub_abbrev_tac
       `(if C1 then Fail else case $some P1 of NONE => Diverge D1 | SOME res => res) =
        (if C2 then Fail else case $some P2 of NONE => Diverge D2 | SOME res => res)`
  \\ sg `C1 ⇔ C2`
  >- (
    simp[Abbr`C1`, Abbr`C2`] \\ eq_tac \\ strip_tac
    >- (
      LABEL_ASSUM "H1" (qspec_then `k` strip_assume_tac)
      \\ qexists_tac `k + ck` \\ fs[])
    \\ LABEL_ASSUM "H2" (qspec_then `k` mp_tac) \\ simp[] \\ strip_tac
    \\ qexists_tac `k` \\ fs[])
  \\ sg `P1 = P2`
  >- (
    simp[Abbr`P1`, Abbr`P2`, FUN_EQ_THM] \\ gen_tac \\ eq_tac \\ strip_tac
    >- (
      LABEL_ASSUM "H1" (qspec_then `k` strip_assume_tac) \\ gvs[]
      \\ qexists_tac `ck + k` \\ qexists_tac `s1` \\ qexists_tac `r`
      \\ simp[rename_state_def] \\ fs[])
    \\ LABEL_ASSUM "H2" (qspec_then `k` mp_tac)
    \\ impl_tac >- (Cases_on `r` \\ gvs[])
    \\ Cases_on `evaluate (Q, rename_state c f s with clock := k)` \\ gvs[] \\ strip_tac
    \\ qexists_tac `k` \\ simp[] \\ qexists_tac `outcome` \\ simp[])
  \\ sg `D1 = D2`
  >- (
    simp[Abbr`D1`, Abbr`D2`]
    \\ irule IMP_build_lprefix_lub_EQ
    \\ simp[lprefix_chain_io_events, lprefix_rel_def, PULL_EXISTS]
    \\ conj_tac
    >- (
      gen_tac
      \\ LABEL_ASSUM "H1" (qspec_then `k` strip_assume_tac)
      \\ qexists_tac `k + ck` \\ fs[] \\ simp[rename_state_def])
    \\ gen_tac \\ qexists_tac `k`
    \\ LABEL_ASSUM "H1" (qspec_then `k` strip_assume_tac)
    \\ qspecl_then [`P`, `s with clock := k`] mp_tac
         (Q.INST [`extra` |-> `ck`] evaluate_add_clock_io_events_mono)
    \\ fs[] \\ simp[rename_state_def, LPREFIX_fromList, from_toList])
  \\ simp[]
QED

Theorem compile_semantics_alt[local]:
  !s t.
      BIJ (find_name f) UNIV UNIV /\ (rename_state t.compile f s = t) /\
      s.compile = (λc. t.compile c o (compile f)) /\
      ~s.use_alloc /\ ~s.use_store /\ ~s.use_stack ==>
      semantics (live_find_name f live) start t = semantics live start s
Proof
  metis_tac [compile_semantics]
QED

Definition make_init_def:
  make_init f code oracle (s:('a,'c,'ffi) stackSem$state) =
    s with
     <| code := code;
        regs := MAP_KEYS (LINV (find_name f) UNIV) s.regs;
        compile := (λcfg. s.compile cfg o (compile f));
        compile_oracle := oracle;
(*
        code_buffer := <| position := 0w; buffer := []; space_left := 0 |>;
        data_buffer := <| position := 0w; buffer := []; space_left := 0 |>;
*)
        ffi_save_regs := IMAGE (LINV (find_name f) UNIV) s.ffi_save_regs|>
End

Theorem make_init_semantics:
   ~s.use_alloc /\ ~s.use_store /\ ~s.use_stack /\
   BIJ (find_name f) UNIV UNIV /\ ALL_DISTINCT (MAP FST code) /\
   s.code = fromAList (compile f code) /\
   s.compile_oracle = (I ## compile f ## I) o oracle
   ==>
   semantics (live_find_name f live) start s =
   semantics live start (make_init f (fromAList code) oracle s)
Proof
  fs [make_init_def] \\ rw []
  \\ match_mp_tac compile_semantics_alt \\ fs []
  \\ fs [rename_state_def,state_component_equality]
  \\ `find_name f o LINV (find_name f) UNIV = I` by
   (imp_res_tac BIJ_LINV_INV \\ fs [FUN_EQ_THM])
  \\ fs [GSYM IMAGE_COMPOSE] \\ fs [MAP_KEYS_BIJ_LINV]
  \\ fs [spt_eq_thm,wf_fromAList,lookup_fromAList,compile_def]
  \\ rw[prog_comp_eta,ALOOKUP_MAP_2,ALOOKUP_toAList,lookup_fromAList]
QED

Theorem stack_names_lab_pres:
    ∀f p.
  extract_labels p = extract_labels (comp f p)
Proof
  HO_MATCH_MP_TAC comp_ind>>Cases_on`p`>>rw[]>>
  once_rewrite_tac [comp_def]>>fs[]>>
  BasicProvers.EVERY_CASE_TAC>>fs[extract_labels_def]
QED

Theorem names_ok_imp[local]:
  names_ok f c.reg_count c.avoid_regs ⇒
  ∀n. reg_name n c ⇒
  reg_ok (find_name f n) c
Proof
  fs[names_ok_def,EVERY_GENLIST,reg_name_def,asmTheory.reg_ok_def]
QED

Theorem names_ok_imp2[local]:
  names_ok f c.reg_count c.avoid_regs ∧
  n ≠ n' ∧
  reg_name n c ∧ reg_name n' c ⇒
  find_name f n ≠ find_name f n'
Proof
  rw[names_ok_def]>>fs[ALL_DISTINCT_GENLIST,reg_name_def]>>
  metis_tac[]
QED

Theorem stack_names_comp_stack_asm_ok[local]:
  ∀f p.
  stack_asm_name c p ∧ names_ok f c.reg_count c.avoid_regs ∧
  fixed_names f c ⇒
  stack_asm_ok c (stack_names$comp f p)
Proof
  ho_match_mp_tac comp_ind>>
  Cases_on`p`>>rw[]>>
  simp[Once comp_def]>>fs[stack_asm_ok_def,stack_asm_name_def]
  >-
    (simp[Once inst_find_name_def]>>every_case_tac>>
    fs[asmTheory.inst_ok_def,inst_name_def,arith_name_def,asmTheory.arith_ok_def,addr_name_def,asmTheory.fp_ok_def,fp_name_def,asmTheory.fp_reg_ok_def,asmTheory.fp_reg_ok_def]>>
    (* Some of these are extremely annoying to prove with the separation of
       stack_names and configs... *)
    TRY(metis_tac[names_ok_imp,names_ok_imp2])
    >-
      (rw[]>>
      TRY(metis_tac[names_ok_imp])
      >-
        (Cases_on`r`>>fs[ri_find_name_def])
      >>
        Cases_on`r`>>
        fs[reg_imm_name_def,asmTheory.reg_imm_ok_def,ri_find_name_def]>>
        metis_tac[names_ok_imp])
    >-
     (Cases_on`r`>>fs[fixed_names_def,arith_name_def,ri_find_name_def]>>
      metis_tac[names_ok_imp,names_ok_imp2])
    >>
      rw[]>>
      fs[fixed_names_def]>>
      metis_tac[names_ok_imp,names_ok_imp2])
  >-
    (every_case_tac>>fs[dest_find_name_def]>>
    metis_tac[names_ok_imp,asmTheory.reg_ok_def])
  >- metis_tac[names_ok_imp,asmTheory.reg_ok_def]
  >- metis_tac[names_ok_imp,asmTheory.reg_ok_def]
  >- (CASE_TAC>>gs[stack_asm_ok_def]>>
      metis_tac[names_ok_imp,asmTheory.reg_ok_def,addr_ok_def,addr_name_def])
QED

Theorem stack_names_stack_asm_ok:
    EVERY (λ(n,p,md). stack_asm_name c p) prog ∧
  names_ok f c.reg_count c.avoid_regs ∧
  fixed_names f c ⇒
  EVERY (λ(n,p,md). stack_asm_ok c p) (compile f prog)
Proof
  fs[EVERY_MAP,EVERY_MEM,FORALL_PROD,prog_comp_def,compile_def,MEM_MAP,EXISTS_PROD]>>
  rw[]>>
  metis_tac[stack_names_comp_stack_asm_ok]
QED

Theorem stack_names_call_args:
    compile f p = p' ∧
  EVERY (λp. call_args p 1 2 3 4 0) (MAP (FST o SND) p) ==>
  EVERY (λp. call_args p (find_name f 1)
                           (find_name f 2)
                           (find_name f 3)
                           (find_name f 4)
                           (find_name f 0)) (MAP (FST o SND) p')
Proof
  rw[]>>fs[compile_def]>>
  fs[EVERY_MAP,EVERY_MEM,FORALL_PROD,prog_comp_def]>>
  rw[]>>res_tac>> pop_assum mp_tac>> rpt (pop_assum kall_tac)>>
  map_every qid_spec_tac[`p_1'`,`f`]>>
  ho_match_mp_tac comp_ind>>
  Cases_on`p_1'`>>rw[]>>
  ONCE_REWRITE_TAC [comp_def]>>
  fs[]>>fs[call_args_def]>>
  BasicProvers.EVERY_CASE_TAC>>fs[call_args_def]
QED

Theorem stack_names_no_ticks:
  ∀f p. no_ticks (comp f p)
Proof
  ho_match_mp_tac comp_ind \\ rw[]
  \\ Cases_on `p` \\ once_rewrite_tac [comp_def] \\ fs[no_ticks_def]
  \\ every_case_tac \\ fs[no_ticks_def]
QED

Theorem stack_names_compile_no_ticks:
  EVERY (λ(n,p,md). no_ticks p) (compile f prog)
Proof
  rw[compile_def, EVERY_MAP]
  \\ simp[EVERY_MEM, FORALL_PROD, prog_comp_def, stack_names_no_ticks]
QED
