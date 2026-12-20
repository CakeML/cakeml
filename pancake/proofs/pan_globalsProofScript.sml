(*
  Correctness proof for pan_globals
*)
Theory pan_globalsProof
Ancestors
  wordSem
  panSem pan_globals panProps panLang stack_removeProof
Libs
  preamble

val s = ``s:('a,'ffi) panSem$state``

Definition disjoint_globals_def:
  disjoint_globals top_addr cglobals globals ⇔
  ∀v v' sh addr sh' addr'. v ≠ v' ∧ IS_SOME(FLOOKUP globals v) ∧ IS_SOME(FLOOKUP globals v') ∧
         FLOOKUP cglobals v =  SOME(sh, addr) ∧
         FLOOKUP cglobals v' = SOME(sh', addr') ⇒
         DISJOINT (addresses (top_addr - i2w addr) (size_of_shape sh)) (addresses (top_addr - i2w addr') (size_of_shape sh'))
End

Definition state_rel_def:
  state_rel ls ctxt ^s t ⇔
  s.top_addr = t.top_addr - i2w ctxt.max_globals_size ∧
  (ls ⇒ s.locals = t.locals) ∧
  s.base_addr = t.base_addr ∧
  s.be = t.be ∧
  s.eshapes = t.eshapes ∧
  s.clock = t.clock ∧
  s.structs = [] ∧ t.structs = [] ∧
  (∀v val.
     FLOOKUP s.globals v = SOME val ⇒
     ∃addr. FLOOKUP ctxt.globals v = SOME(shape_of val, addr) ∧
            is_wf_shape_nil (shape_of val) ∧
            mem_load (shape_of val) (t.top_addr - i2w addr) t.memaddrs t.memory [] = SOME val ∧
            DISJOINT s.memaddrs (addresses (t.top_addr - i2w addr) $ size_of_shape $ shape_of val) ∧
            byte_aligned (i2w addr:'a word)
  ) ∧
  FEVERY (\(nm, (sh, addr)). is_wf_shape_nil sh) ctxt.globals ∧
  s.memaddrs ⊆ t.memaddrs ∧
  s.sh_memaddrs = t.sh_memaddrs ∧
  (∀addr. addr ∈ s.memaddrs ⇒ s.memory addr = t.memory addr) ∧
  s.ffi = t.ffi ∧
  (∀fname vshapes prog rshape. FLOOKUP s.code fname = SOME (vshapes,prog,rshape) ⇒
           FLOOKUP t.code fname = SOME (vshapes, compile ctxt prog, rshape)) ∧
  disjoint_globals t.top_addr ctxt.globals s.globals ∧
  t.top_addr ∉ t.memaddrs ∧
  byte_aligned t.top_addr ∧
  good_dimindex(:'a) ∧
  arch_width_bits ctxt.arch_width = dimindex(:'a)
End

Theorem state_rel_structs[local]:
  state_rel ls ctxt s t ==>
  s.structs = [] ∧ t.structs = []
Proof
  simp [state_rel_def]
QED

Theorem state_rel_globals_wf[local]:
  FLOOKUP ctxt.globals nm = SOME x /\ state_rel ls ctxt s t ==>
  is_wf_shape_nil (FST x)
Proof
  rw [state_rel_def]
  \\ imp_res_tac FEVERY_FLOOKUP
  \\ rpt (pairarg_tac \\ fs [])
QED


Theorem state_rel_mem_load:
  state_rel ls ctxt ^s t ∧
  mem_load shape w s.memaddrs s.memory [] = SOME v ⇒
  mem_load shape w t.memaddrs t.memory [] = SOME v
Proof
  ‘(∀shape w sa sm sctxt ls ctxt ^s t v.
      state_rel ls ctxt s t ∧
      sa = s.memaddrs ∧
      sm = s.memory ∧
      sctxt = [] ∧
      mem_load shape w sa sm sctxt = SOME v ⇒
      mem_load shape w t.memaddrs t.memory [] = SOME v) ∧
   (∀shapes w sa sm sctxt ls ctxt ^s t v.
      state_rel ls ctxt s t ∧
      sa = s.memaddrs ∧
      sm = s.memory ∧
      sctxt = [] ∧
      mem_loads shapes w sa sm sctxt = SOME v ⇒
      mem_loads shapes w t.memaddrs t.memory sctxt = SOME v) ∧
   (∀flds w sa sm sctxt ls ctxt ^s t vs.
      state_rel ls ctxt s t ∧
      sa = s.memaddrs ∧
      sm = s.memory ∧
      mem_load_flds flds w sa sm sctxt = SOME vs ⇒ T)
  ’ suffices_by metis_tac[] >>
  ho_match_mp_tac mem_load_ind >>
  rw[] >>
  gvs[mem_load_def,AllCaseEqs()]
  >- (gvs[state_rel_def,SUBSET_DEF] >>
      qpat_x_assum ‘∀addr. addr ∈ s.memaddrs ⇒ _’
        (drule_then (assume_tac o GSYM)) >>
      gvs[])
  >- metis_tac[]
  >- metis_tac[] >>
  metis_tac[]
QED

Theorem compile_exp_correct:
  ∀s e v ctxt t.
  state_rel T ctxt s t ∧
  eval s e = SOME v
  ⇒
  eval t (compile_exp ctxt e) = SOME v
Proof
  recInduct eval_ind >> rpt strip_tac
  >~ [‘Var Global’]
  >- (gvs[eval_def,compile_exp_def,AllCaseEqs(),state_rel_def] >>
      first_x_assum drule >>
      rw[] >> rw[eval_def,wordSemTheory.word_op_def])
  >~ [‘RStruct’]
  >- (gvs[eval_def,compile_exp_def,AllCaseEqs()] >>
      simp[OPT_MMAP_MAP_o] >>
      irule EQ_TRANS >>
      first_assum $ irule_at $ Pos last >>
      irule OPT_MMAP_CONG >>
      rw[] >>
      first_x_assum $ drule_then drule >>
      drule_all pan_commonPropsTheory.opt_mmap_mem_func >>
      strip_tac >> gvs[])
  >~ [‘Load’]
  >- (gvs[eval_def,compile_exp_def,AllCaseEqs()] >>
      imp_res_tac state_rel_structs >>
      metis_tac[state_rel_mem_load])
  >~ [‘LoadByte’]
  >- gvs[eval_def,compile_exp_def,AllCaseEqs(),mem_load_byte_def,
         state_rel_def,SUBSET_DEF]
  >~ [‘Load32’]
  >- (gvs[eval_def,compile_exp_def,AllCaseEqs(),mem_load_32_alt,
          state_rel_def,SUBSET_DEF])
  >~ [‘Op’]
  >- (gvs[eval_def,compile_exp_def,AllCaseEqs()] >>
      first_assum $ irule_at $ Pos last >>
      simp[OPT_MMAP_MAP_o] >>
      irule EQ_TRANS >>
      first_assum $ irule_at $ Pos last >>
      irule OPT_MMAP_CONG >>
      rw[] >>
      first_x_assum $ drule_then drule >>
      drule_all pan_commonPropsTheory.opt_mmap_mem_func >>
      strip_tac >> gvs[])
  >~ [‘Panop’]
  >- (gvs[eval_def,compile_exp_def,AllCaseEqs()] >>
      first_assum $ irule_at $ Pos last >>
      simp[OPT_MMAP_MAP_o] >>
      irule EQ_TRANS >>
      first_assum $ irule_at $ Pos last >>
      irule OPT_MMAP_CONG >>
      rw[] >>
      first_x_assum $ drule_then drule >>
      drule_all pan_commonPropsTheory.opt_mmap_mem_func >>
      strip_tac >> gvs[])
  >~ [‘NField’]
  >- (gvs[eval_def,compile_exp_def,AllCaseEqs()] >>
      imp_res_tac state_rel_structs >>
      fs []) >>
  gvs[wordSemTheory.word_op_def,state_rel_def,eval_def,compile_exp_def,AllCaseEqs()]
QED

Definition good_res_def:
  good_res(SOME TimeOut) = F ∧
  good_res(SOME(Return v)) = F ∧
  good_res(SOME(Exception l v)) = F ∧
  good_res(SOME(FinalFFI ev)) = F ∧
  good_res _ = T
End

val gen_goal =
  “λcomp (p,s). ∀res ctxt t s'.
  state_rel T ctxt s t ∧
  evaluate(p,s) = (res,s') ∧
  res ≠ SOME Error
  ⇒
  ∃t'.
    evaluate(comp ctxt p,t) = (res,t') ∧
    state_rel (good_res res) ctxt s' t'”

val goal = beta_conv ``^gen_goal pan_globals$compile``
val ind_thm = panSemTheory.evaluate_ind
  |> ISPEC goal
  |> CONV_RULE (DEPTH_CONV PairRules.PBETA_CONV) |> REWRITE_RULE [];
Theorem compile_correct:
  ^(ind_thm |> concl |> rand)
Proof
  match_mp_tac ind_thm
  \\ rpt conj_tac
  >~ [`panLang$Skip`] >- suspend "Skip"
  >~ [`panLang$Break`] >- suspend "Break"
  >~ [`panLang$Continue`] >- suspend "Continue"
  >~ [`panLang$Annot`] >- suspend "Annot"
  >~ [`panLang$Tick`] >- suspend "Tick"
  >~ [`panLang$Assign`] >- suspend "Assign"
  >~ [`panLang$Primitive`] >- suspend "Primitive"
  >~ [`panLang$Dec`] >- suspend "Dec"
  >~ [`panLang$Store`] >- suspend "Store"
  >~ [`panLang$Store32`] >- suspend "Store32"
  >~ [`panLang$StoreByte`] >- suspend "StoreByte"
  >~ [`panLang$ShMemLoad`] >- suspend "ShMemLoad"
  >~ [`panLang$ShMemStore`] >- suspend "ShMemStore"
  >~ [`panLang$Return`] >- suspend "Return"
  >~ [`panLang$Raise`] >- suspend "Raise"
  >~ [`panLang$Seq`] >- suspend "Seq"
  >~ [`panLang$If`] >- suspend "If"
  >~ [`panLang$While`] >- suspend "While"
  >~ [`panLang$Call`] >- suspend "Call"
  >~ [`panLang$DecCall`] >- suspend "DecCall"
  >~ [`panLang$ExtCall`] >- suspend "ExtCall"
QED

Resume compile_correct[Skip]:
  rpt strip_tac >>
  gvs[evaluate_def,compile_def,AllCaseEqs(),dec_clock_def,
      state_rel_def,empty_locals_def]
QED

Resume compile_correct[Break]:
  rpt strip_tac >>
  gvs[evaluate_def,compile_def,AllCaseEqs(),dec_clock_def,
      state_rel_def,empty_locals_def]
QED

Resume compile_correct[Continue]:
  rpt strip_tac >>
  gvs[evaluate_def,compile_def,AllCaseEqs(),dec_clock_def,
      state_rel_def,empty_locals_def]
QED

Resume compile_correct[Annot]:
  rpt strip_tac >>
  gvs[evaluate_def,compile_def,AllCaseEqs(),dec_clock_def,
      state_rel_def,empty_locals_def]
QED

Resume compile_correct[Tick]:
  rpt strip_tac >>
  gvs[evaluate_def,compile_def,AllCaseEqs(),dec_clock_def,
      state_rel_def,empty_locals_def]
QED

(* TODO: move? *)
Theorem mem_stores_append:
  ∀addr vs addrs memory vs'.
    mem_stores addr (vs ++ vs') addrs memory =
    case mem_stores addr vs addrs memory of
    NONE => NONE
    | SOME memory' => mem_stores (addr + bytes_in_word * n2w(LENGTH vs)) vs' addrs memory'
Proof
  Induct_on ‘vs’ >>
  rw[mem_stores_def] >>
  rpt (TOP_CASE_TAC >> gvs[n2w_SUC,WORD_LEFT_ADD_DISTRIB])
QED

Theorem mem_stores_memory_swap:
  ∀addr vs addrs memory memory' m.
    mem_stores addr vs addrs memory = SOME m ⇒
    ∃m'. mem_stores addr vs addrs memory' = SOME m'
Proof
  Induct_on ‘vs’ >> rw[mem_stores_def,AllCaseEqs(), mem_store_def] >>
  metis_tac[]
QED

Theorem mem_load_mem_store:
  (∀s (addr:'a word) addrs memory sctxt v w.
     mem_load s addr addrs memory sctxt = SOME v ∧
     sctxt = [] ∧ is_wf_shape sctxt s ∧
     shape_of w = s ⇒
     ∃m. mem_stores addr (flatten w) addrs memory = SOME m) ∧
  (∀ss (addr:'a word) addrs memory sctxt vs ws.
     mem_loads ss addr addrs memory sctxt = SOME vs ∧
     sctxt = [] ∧ EVERY (is_wf_shape sctxt) ss ∧
     ss = MAP shape_of ws ⇒
     ∃m. mem_stores addr (FLAT (MAP flatten ws)) addrs memory = SOME m) ∧
  (∀fs (addr:'a word) addrs memory sctxt vfs.
     mem_load_flds fs addr addrs memory sctxt = SOME vfs ∧
     sctxt = [] ∧ T ⇒ T)
Proof
  ho_match_mp_tac mem_load_ind >>
  rw[mem_load_def,AllCaseEqs(), is_wf_shape_def] >> fs []
  >- (gvs[Once $ oneline shape_of_def] >>
      gvs[AllCaseEqs(),mem_stores_def,flatten_def,mem_store_def])
  >- (first_x_assum $ drule_then drule >>
      strip_tac >>
      gvs[Once $ oneline shape_of_def,AllCaseEqs(),ETA_THM,flatten_def,is_wf_shape_def,shape_of_def,SF ETA_ss])
  >- simp[mem_stores_def]
  >- (gvs[MAP_EQ_CONS |> CONV_RULE $ LHS_CONV SYM_CONV] >>
      first_x_assum drule >> simp[] >>
      strip_tac >>
      simp[mem_stores_append] >>
      gvs[Once $ oneline shape_of_def, AllCaseEqs(), flatten_def, size_of_shape_def, ETA_THM] >>
      gvs[mem_stores_def,mem_store_def,size_of_sh_with_ctxt_def, AllCaseEqs()] >>
      metis_tac[mem_stores_memory_swap])
  >- (gvs[MAP_EQ_CONS |> CONV_RULE $ LHS_CONV SYM_CONV] >>
      first_x_assum $ resolve_then Any mp_tac EQ_REFL >>
      strip_tac >>
      simp[mem_stores_append] >>
      qpat_x_assum ‘_ = shape_of _’ $ assume_tac o GSYM >>
      gs [] >>
      first_x_assum (drule_at (Pat `shape_of _ = _`)) >>
      fs [is_wf_shape_def] >>
      rw [] >> simp [] >>
      gs [size_of_sh_with_ctxt_eq, is_wf_shape_def, length_flatten_eq_size_of_shape] >>
      metis_tac[mem_stores_memory_swap])
QED

(* TODO: move *)
Theorem mem_stores_lookup:
  ∀addr vs addrs memory m addr'.
    mem_stores addr vs addrs memory = SOME m ∧
    addr' ∉ addresses addr (LENGTH vs) ⇒
    m addr' = memory addr'
Proof
  Induct_on ‘vs’ >>
  rw[mem_stores_def,AllCaseEqs(),addresses_def] >>
  res_tac >>
  simp[] >>
  gvs[mem_store_def,APPLY_UPDATE_THM]
QED

Theorem mem_stores_load_disjoint:
  (∀sh addr' addrs m stcs (addr:'a word) vs memory.
    mem_stores addr vs addrs memory = SOME m ∧
    stcs = [] ∧ is_wf_shape stcs sh ∧
    DISJOINT (addresses addr' (size_of_shape sh)) (addresses addr (LENGTH vs)) ⇒
    mem_load sh addr' addrs m stcs = mem_load sh addr' addrs memory []) ∧
  (∀shs addr' addrs m stcs (addr:'a word) vs memory.
    mem_stores addr vs addrs memory = SOME m ∧
    stcs = [] ∧ EVERY (is_wf_shape stcs) shs ∧
    DISJOINT (addresses addr' (SUM(MAP size_of_shape shs))) (addresses addr (LENGTH vs)) ⇒
    mem_loads shs addr' addrs m stcs = mem_loads shs addr' addrs memory []) ∧
  (∀fs (addr':'a word) addrs m stcs vfs.
    mem_load_flds fs addr' addrs m stcs = SOME vfs ∧ stcs = [] ∧ T ⇒ T)
Proof
  ho_match_mp_tac mem_load_ind >>
  rw[]
  >- (Cases_on ‘sh’ >>
      gvs[mem_load_def,addresses_def,size_of_shape_def,is_wf_shape_def,
          CONV_RULE numLib.SUC_TO_NUMERAL_DEFN_CONV addresses_def,ETA_THM] >> (* HOL#2098 *)
      metis_tac[mem_stores_lookup])
  >- simp[mem_load_def] >>
  simp[cj 3 mem_load_def] >>
  ‘mem_load sh addr' addrs m [] = mem_load sh addr' addrs memory' []’
    by (first_x_assum irule >>
        simp[] >>
        qexistsl [‘addr’,‘vs’] >>
        gvs[addresses_thm,DISJOINT_ALT,PULL_EXISTS] >>
        rpt strip_tac >>
        first_x_assum $ qspec_then ‘i’ mp_tac >>
        simp[] >>
        metis_tac[]) >>
  qmatch_goalsub_abbrev_tac ‘mem_loads _ a1’ >>
  ‘mem_loads shs a1 addrs m [] = mem_loads shs a1 addrs memory' []’
    by (first_x_assum irule >>
        simp[] >>
        qexistsl [‘addr’,‘vs’] >>
        gvs[addresses_thm,DISJOINT_ALT,PULL_EXISTS,Abbr ‘a1’] >>
        rpt strip_tac >>
        first_x_assum $ qspec_then ‘i + size_of_shape sh’ mp_tac >>
        gs[size_of_sh_with_ctxt_eq] >>
        simp[GSYM word_add_n2w,WORD_LEFT_ADD_DISTRIB] >>
        metis_tac[]) >>
  simp[]
QED

Theorem mem_stores_mem_load_back:
  (∀val (addr:'a word) addrs memory m sctxt.
    mem_stores addr (flatten val) addrs memory = SOME m ∧
    LENGTH(flatten val)*w2n(bytes_in_word:'a word) < dimword(:'a) ∧
    is_wf_shape sctxt (shape_of val) ∧ sctxt = [] ∧
    good_dimindex(:'a)
    ⇒
    mem_load (shape_of val) addr addrs m sctxt =
    SOME val) ∧
  (∀vals (addr:'a word) addrs memory m sctxt.
    mem_stores addr (FLAT (MAP flatten vals)) addrs memory = SOME m ∧
    LENGTH(FLAT (MAP flatten vals))*w2n(bytes_in_word:'a word) < dimword(:'a) ∧
    EVERY (is_wf_shape sctxt) (MAP shape_of vals) ∧ sctxt = [] ∧
    good_dimindex(:'a) ⇒
    mem_loads (MAP shape_of vals) addr addrs m sctxt =
    SOME vals)
Proof
  conj_asm1_tac
  >- (
    Induct >>
    rw[flatten_def,shape_of_def,mem_stores_def,AllCaseEqs(),
       mem_store_def,mem_load_def,is_wf_shape_def]
    >- rw[UPDATE_APPLY] >>
    rpt (pop_assum mp_tac) >>
    map_every qid_spec_tac [‘m’,‘memory'’,‘addr’] >>
    Induct_on ‘l’
    >- simp[mem_load_def] >>
    rw[cj 3 mem_load_def,mem_stores_append,AllCaseEqs()]
    >- (
      ‘mem_load (shape_of h) addr addrs memory'' [] = SOME h’
        by (first_x_assum irule >>
            simp[] >>
            qexists ‘memory'’ >>
            simp[]) >>
      pop_assum (SUBST1_TAC o GSYM) >>
      irule (cj 1 mem_stores_load_disjoint) >>
      simp[] >>
      goal_assum drule >>
      gvs[GSYM length_flatten_eq_size_of_shape,DISJOINT_ALT,addresses_thm,PULL_EXISTS] >>
      rw[] >>
      FULL_SIMP_TAC std_ss [GSYM WORD_ADD_ASSOC, addressTheory.WORD_EQ_ADD_CANCEL] >>
      spose_not_then strip_assume_tac >>
      gvs[bytes_in_word_def,word_mul_n2w,word_add_n2w,good_dimindex_def,dimword_def,
          LEFT_ADD_DISTRIB]) >>
    ‘size_of_sh_with_ctxt [] (shape_of h) = LENGTH (flatten h)’
      by gs[size_of_sh_with_ctxt_eq,length_flatten_eq_size_of_shape] >>
    simp[] >>
    qpat_x_assum ‘∀addr memory' m. _’ irule >>
    simp[] >>
    metis_tac[]) >>
  rpt strip_tac >>
  gvs[ETA_THM] >> (* HOL#2098 *)
  first_x_assum $ qspec_then ‘RStruct vals’ mp_tac >>
  simp[flatten_def,shape_of_def,is_wf_shape_def,mem_load_def,ETA_THM] >> (* HOL#2098 *)
  disch_then drule >>
  gvs[AllCaseEqs(),SF ETA_ss] (* HOL#2098 *)
QED

Theorem LESS_MULT_MONO'[local]:
  0:num < a ⇒ (a * m < a * n ⇔ m < n)
Proof
  rw[]
QED

Theorem byte_aligned_mul_bytes_in_word:
  good_dimindex(:'a) ∧
  byte_aligned(a:'a word) ⇒
  ∃b. a = b*bytes_in_word ∧ w2n b * w2n(bytes_in_word:'a word) < dimword(:'a)
Proof
  rpt strip_tac >>
  gvs[byte_aligned_def,aligned_def,align_w2n] >>
  qexists_tac ‘n2w(w2n a DIV w2n(bytes_in_word:'a word))’ >>
  irule_at Any EQ_TRANS >>
  first_x_assum $ irule_at Any o GSYM >>
  gvs[good_dimindex_def,bytes_in_word_def,word_mul_n2w,word_add_n2w,dimword_def] >>
  Cases_on ‘a’ >>
  simp[DIV_MOD_MOD_DIV] >>
  gvs[dimword_def] >>
  intLib.COOPER_TAC
QED

Theorem w2n_add_alt:
  ∀a b.
    w2n(a:'a word) + w2n(b:'a word) < dimword(:'a) ⇒
    w2n a + w2n b = w2n(a+b)
Proof
  Cases >> Cases >>
  gvs[word_add_n2w, word_ls_n2w, w2n_n2w, word_L_def, dimword_def,
       INT_MIN_def, WORD_MSB_INT_MIN_LS, DIMINDEX_GT_0]
QED

Theorem good_dimindex_w2n_add:
  good_dimindex(:'a) ∧
  byte_aligned(a:'a word) ∧
  a ≠ -1w * bytes_in_word
  ⇒
  w2n a + w2n(bytes_in_word:'a word) = w2n(a+bytes_in_word)
Proof
  rpt strip_tac >>
  irule w2n_add_alt >>
  drule_all byte_aligned_mul_bytes_in_word >>
  strip_tac >>
  gvs[] >>
  Cases_on ‘b’ >>
  gvs[word_add_n2w, word_ls_n2w, w2n_n2w, word_L_def, dimword_def, word_mul_n2w,
       INT_MIN_def, WORD_MSB_INT_MIN_LS, DIMINDEX_GT_0,good_dimindex_def,bytes_in_word_def] >>
  simp[GSYM SUB_LEFT_LESS]
  >- (gvs[LT_EXISTS] >>
      ntac 4 (rename [‘SUC dd’] >>
              Cases_on ‘dd’ >> gvs[ADD_EQ_SUB] >>
              gvs[Once ADD1])
      >- (ntac 2 $ pop_assum mp_tac >>
          EVAL_TAC >> simp[dimword_def]) >>
      intLib.COOPER_TAC)
  >- (gvs[LT_EXISTS] >>
      ntac 8 (rename [‘SUC dd’] >>
              Cases_on ‘dd’ >> gvs[ADD_EQ_SUB] >>
              gvs[Once ADD1])
      >- (ntac 2 $ pop_assum mp_tac >>
          EVAL_TAC >> simp[dimword_def]) >>
      intLib.COOPER_TAC)
QED

Theorem mem_stores_bounded_length:
  ∀addr ws addrs memory m addr'.
    mem_stores addr ws addrs memory = SOME m ∧
    addr' ∉ addrs ∧
    byte_aligned addr ∧
    byte_aligned(addr':'a word) ∧
    good_dimindex(:'a)
    ⇒
    w2n(bytes_in_word:'a word)*LENGTH ws ≤ w2n(addr' - addr)
Proof
  Induct_on ‘ws’ >>
  rw[mem_stores_def,mem_store_def,AllCaseEqs()] >>
  first_x_assum drule >>
  simp[] >>
  disch_then $ qspec_then ‘addr'’ mp_tac >>
  simp[] >>
  impl_keep_tac
  >- (irule byte_aligned_add >>
      simp[] >>
      gvs[good_dimindex_def,bytes_in_word_def,byte_aligned_def,aligned_def,align_def] >>
      EVAL_TAC >> simp[dimword_def] >> EVAL_TAC >> simp[dimword_def] >> EVAL_TAC) >>
  Cases_on ‘addr = addr'’ >> gvs[] >>
  simp[ADD1,LEFT_ADD_DISTRIB,WORD_LEFT_ADD_DISTRIB] >>
  strip_tac >>
  Cases_on ‘-1w * addr + addr' + -1w * bytes_in_word = -1w * bytes_in_word’
  >- gvs[WORD_SUM_ZERO] >>
  dxrule $ iffRL ADD_MONO_LESS_EQ >>
  disch_then $ qspec_then ‘w2n(bytes_in_word:'a word)’ mp_tac >>
  strip_tac >>
  irule LESS_EQ_TRANS >>
  first_x_assum $ irule_at $ Pos hd >>
  PURE_ONCE_REWRITE_TAC[ADD_COMM] >>
  dep_rewrite.DEP_ONCE_REWRITE_TAC[good_dimindex_w2n_add] >>
  simp[] >>
  irule byte_aligned_add >>
  reverse conj_tac
  >- (EVAL_TAC >> gvs[good_dimindex_def,dimword_def] >> EVAL_TAC >> simp[dimword_def] >> EVAL_TAC) >>
  irule byte_aligned_add >>
  simp[] >>
  rw[byte_aligned_def] >>
  irule $ SIMP_RULE (srw_ss()) [] $ Q.SPECL [‘p’,‘0w’] aligned_add_sub_cor >>
  simp[aligned_0] >>
  gvs[byte_aligned_def]
QED

Resume compile_correct[Assign]:
  rpt strip_tac>>
  gvs[evaluate_def,compile_def,AllCaseEqs(),kvar_defs] >>
  drule_all_then strip_assume_tac compile_exp_correct >>
  simp[] >>
  gvs[state_rel_def,good_res_def] >>
  res_tac >>
  fs[evaluate_def,eval_def,wordSemTheory.word_op_def] >>
  drule $ cj 1 mem_load_mem_store >>
  simp [] >>
  disch_then drule >>
  strip_tac >>
  simp[] >>
  (conj_tac
  >- (rw[FLOOKUP_UPDATE]
      >- (res_tac >> fs[] >>
          qpat_x_assum ‘shape_of _ = shape_of _’ $ assume_tac o GSYM >>
          simp[] >>
          irule $ cj 1 mem_stores_mem_load_back >>
          fs [] >>
          first_assum $ irule_at $ Pos last >>
          gvs[] >>
          drule mem_stores_bounded_length >>
          disch_then drule >>
          impl_tac
          >- (gvs[state_rel_def] >>
              irule byte_aligned_add >>
              simp[] >>
              rw[byte_aligned_def] >>
              irule $ SIMP_RULE (srw_ss()) [] $ Q.SPECL [‘p’,‘0w’] aligned_add_sub_cor >>
              simp[aligned_0] >>
              gvs[byte_aligned_def]) >>
          simp[] >>
          strip_tac >>
          irule LESS_EQ_LESS_TRANS >>
          first_x_assum $ irule_at (Pos last) >>
          simp[w2n_lt]) >>
      res_tac >> fs[] >>
      drule $ cj 1 mem_stores_load_disjoint >>
      simp[length_flatten_eq_size_of_shape] >>
      strip_tac >>
      irule EQ_TRANS >>
      first_x_assum $ irule_at $ Pos last >>
      first_x_assum irule >>
      gvs[disjoint_globals_def,IS_SOME_EXISTS,PULL_EXISTS] >>
      res_tac >> fs[])) >>
  conj_tac
  >- (rw[] >>
      gvs[DISJOINT_ALT] >>
      drule mem_stores_lookup >>
      simp[length_flatten_eq_size_of_shape]) >>
  gvs[disjoint_globals_def,FLOOKUP_UPDATE,IS_SOME_EXISTS,PULL_EXISTS] >>
  rw[] >>
  res_tac >>
  fs[]
QED

Resume compile_correct[Primitive]:
  rpt strip_tac >>
  gvs[evaluate_def,compile_def,AllCaseEqs(),kvar_defs] >>
  rename1 ‘OPT_MMAP _ _ = SOME arg_vals’ >>
  rename1 ‘pan_primop _ _ = SOME result_val’ >>
  rename1 ‘FLOOKUP _ _ = SOME orig_val’ >>
  simp[PULL_EXISTS] >>
  qexistsl [`arg_vals`, `result_val`, `orig_val`] >>
  `s.locals = t.locals` by gvs[state_rel_def] >>
  conj_asm1_tac
  >- (simp[OPT_MMAP_MAP_o] >>
      irule EQ_TRANS >>
      qpat_assum `OPT_MMAP _ _ = _` $ irule_at $ Pos last >>
      irule OPT_MMAP_CONG >>
      rw[] >>
      drule_all pan_commonPropsTheory.opt_mmap_mem_func >>
      strip_tac >>
      drule compile_exp_correct >>
      simp[state_rel_def]) >>
  simp[] >> gvs[state_rel_def,good_res_def] >> rw[] >> res_tac >> fs[]
QED

Theorem state_rel_res_var[local]:
  state_rel l ctxt s t ∧ state_rel T ctxt s' t' ⇒
  state_rel l ctxt
            (s with locals := res_var s.locals (v,FLOOKUP s'.locals v'))
            (t with locals := res_var t.locals (v,FLOOKUP t'.locals v'))
Proof
  rw[state_rel_def]
  \\ gs []
QED

Resume compile_correct[Dec]:
  rpt strip_tac >>
  gvs[evaluate_def,compile_def,AllCaseEqs(),UNCURRY_eq_pair] >>
  drule_all_then strip_assume_tac compile_exp_correct >>
  simp[PULL_EXISTS] >>
  irule_at Any state_rel_res_var >>
  simp[] >>
  simp[Once CONJ_SYM] >>
  first_x_assum irule >>
  gvs[state_rel_def]
QED

Theorem mem_load_disjoint:
  (∀val addr'' memory stcs v addr' addrs.
     mem_load (shape_of val) addr' addrs memory stcs = SOME val ∧
     (addr'':'a word) ∉ addresses addr' (size_of_shape(shape_of val)) ∧
     is_wf_shape_nil (shape_of val) ⇒
     mem_load (shape_of val) addr' addrs memory⦇addr'' ↦ v⦈ stcs = SOME val) ∧
  (∀vals addr'' memory stcs v addr' addrs.
     mem_loads (MAP shape_of vals) addr' addrs memory stcs = SOME vals ∧
     (addr'':'a word) ∉ addresses addr' (SUM(MAP (size_of_shape o shape_of) vals)) ∧
     EVERY is_wf_shape_nil (MAP shape_of vals) ⇒
     mem_loads (MAP shape_of vals) addr' addrs memory⦇addr'' ↦ v⦈ stcs = SOME vals)
Proof
  conj_asm1_tac
  >- (
    Induct
    >- (Cases >>
        rw[mem_load_def,AllCaseEqs(),shape_of_def,size_of_shape_def,
           CONV_RULE numLib.SUC_TO_NUMERAL_DEFN_CONV addresses_def,
           APPLY_UPDATE_THM
          ])
    >- (rw[mem_load_def,AllCaseEqs(),shape_of_def,size_of_shape_def,is_wf_shape_def,
           MAP_MAP_o,o_DEF] >>
        rpt (pop_assum mp_tac) >>
        map_every qid_spec_tac [‘memory'’,‘addr'’] >>
        Induct_on ‘l’
        >- simp[mem_load_def] >>
        rw[cj 3 mem_load_def,AllCaseEqs()]
        >- (qpat_x_assum ‘∀v. v = h ∨ _ ⇒ _’ irule >>
            gvs[addresses_thm] >>
            rw[] >>
            first_x_assum $ resolve_then Any mp_tac EQ_REFL >>
            simp[]) >>
        qpat_x_assum ‘∀addr' memory'. _’ irule >>
        simp[] >>
        gvs[addresses_thm] >>
        rw[] >>
        first_x_assum $ qspec_then ‘i + size_of_shape (shape_of h)’ mp_tac >>
        simp[GSYM word_add_n2w,WORD_LEFT_ADD_DISTRIB,size_of_sh_with_ctxt_eq])
    >> simp [is_wf_shape_def, shape_of_def]) >>
  rpt strip_tac >>
  gvs[o_DEF] >>
  first_x_assum $ qspec_then ‘RStruct vals’ mp_tac >>
  simp[shape_of_def,mem_load_def,size_of_shape_def,is_wf_shape_def,MAP_MAP_o,o_DEF,
       AllCaseEqs(),SF ETA_ss] >> (* HOL#2098 *)
  disch_then irule >>
  simp[]
QED

Theorem state_rel_memory_eq[local]:
  state_rel b ctxt s t ∧ a ∈ s.memaddrs ⇒
  t.memory a = s.memory a ∧ t.be = s.be ∧ a ∈ t.memaddrs
Proof
  strip_tac >>
  fs[state_rel_def,SUBSET_DEF]
QED

Theorem state_rel_memory_update:
  state_rel T ctxt s t ∧ addr' ∈ s.memaddrs ⇒
  state_rel T ctxt (s with memory := s.memory⦇addr' ↦ h⦈) (t with memory := t.memory⦇addr' ↦ h⦈)
Proof
  rw[] >>
  gvs[state_rel_def] >>
  reverse conj_tac >- rw[APPLY_UPDATE_THM] >>
  rw[] >>
  res_tac >>
  first_assum $ irule_at $ Pos hd >>
  simp[] >>
  irule $ cj 1 mem_load_disjoint >>
  simp[] >>
  gvs[DISJOINT_ALT]
QED

Resume compile_correct[Store]:
  rw[evaluate_def,compile_def,AllCaseEqs(),UNCURRY_eq_pair,SF DNF_ss] >>
  imp_res_tac compile_exp_correct >>
  simp[] >>
  gvs[good_res_def] >>
  rpt $ qpat_x_assum ‘eval _ _ = _’ kall_tac >>
  rename1 ‘mem_stores _ v’ >>
  rpt $ pop_assum mp_tac >>
  MAP_EVERY qid_spec_tac [‘v’,‘s’,‘t’,‘addr’,‘m’] >>
  Induct_on ‘v’
  >- (rw[mem_stores_def] >>
      ‘s with memory := s.memory = s’ by simp[state_component_equality] >>
      ‘t with memory := t.memory = t’ by simp[state_component_equality] >>
      simp[]) >>
  rw[mem_stores_def,AllCaseEqs(),mem_store_def] >>
  ‘addr ∈ t.memaddrs’ by(gvs[state_rel_def,SUBSET_DEF]) >>
  simp[] >>
  drule_all state_rel_memory_update >>
  strip_tac >>
  first_x_assum (fn thm => first_x_assum $ resolve_then Any mp_tac thm) >>
  simp[]
QED

Resume compile_correct[Store32]:
  rw[evaluate_def,compile_def,AllCaseEqs(),UNCURRY_eq_pair,SF DNF_ss] >>
  imp_res_tac compile_exp_correct >>
  simp[] >>
  qpat_x_assum ‘mem_store_32 _ _ _ _ _ = _’ (assume_tac o REWRITE_RULE [mem_store_32_alt]) >>
  gvs[AllCaseEqs(),good_res_def] >>
  drule_all state_rel_memory_eq >> strip_tac >>
  drule_all state_rel_memory_update >>
  disch_then $ irule_at $ Pos last >>
  gvs[mem_store_32_alt]
QED

Resume compile_correct[StoreByte]:
  rw[evaluate_def,compile_def,AllCaseEqs(),UNCURRY_eq_pair,SF DNF_ss, mem_store_byte_def,
     good_res_def] >>
  imp_res_tac compile_exp_correct >>
  drule_all state_rel_memory_eq >> strip_tac >>
  simp[] >>
  irule_at (Pos last) state_rel_memory_update >>
  simp[]
QED

Theorem v_neq_v'[local]:
  v ≠ v ^ «'»
Proof
  Cases_on ‘v’ >>
  rw[mlstringTheory.strcat_def,mlstringTheory.concat_def]
QED

Theorem FLOOKUP_globals_val_state_rel:
  FLOOKUP s.globals nm = SOME (Val v) ∧
  state_rel b ctxt ^s t ==>
  ∃addr_diff. FLOOKUP ctxt.globals nm = SOME (shape_of (Val v), addr_diff) ∧
  mem_load (shape_of (Val v)) (t.top_addr - i2w addr_diff) t.memaddrs t.memory [] = SOME (Val v) ∧
  DISJOINT s.memaddrs (addresses (t.top_addr - i2w addr_diff) (size_of_shape (shape_of (Val v)))) ∧
  byte_aligned (i2w addr_diff:'a word)
Proof
  rw [state_rel_def] >>
  res_tac >>
  simp []
QED

Resume compile_correct[ShMemLoad]:
  strip_tac >> Cases
  >~ [‘Local’]
  >- (rw[evaluate_def,AllCaseEqs(),compile_def,PULL_EXISTS,lookup_kvar_def] >>
      drule_all_then strip_assume_tac compile_exp_correct >>
      gvs[state_rel_def,sh_mem_load_def,AllCaseEqs(),PULL_EXISTS,kvar_defs,
          SUBSET_DEF,empty_locals_def])
  >>
  rw [compile_def] >>
  fs [evaluate_def,AllCaseEqs(),compile_def,PULL_EXISTS,lookup_kvar_def] >>
  drule_all_then strip_assume_tac compile_exp_correct >>
  rename1 ‘FLOOKUP _ _ = SOME(Val vv)’ >>
  drule_then drule FLOOKUP_globals_val_state_rel >>
  rw [] >>
  simp [shape_of_val, evaluate_def, eval_def] >>
  simp [evaluate_def,eval_def,FLOOKUP_UPDATE,v_neq_v', wordSemTheory.word_op_def] >>
  rpt (pairarg_tac >> fs []) >>
  gvs [shape_of_val] >>
  ‘s.locals = t.locals’ by gvs[state_rel_def] >>
  ‘s.sh_memaddrs = t.sh_memaddrs’ by gvs[state_rel_def] >>
  ‘s.ffi = t.ffi’ by gvs[state_rel_def] >>
  gvs[] >>
  simp[shape_of_val] >>
  gvs[evaluate_def,eval_def,FLOOKUP_UPDATE,v_neq_v',
          sh_mem_load_def,AllCaseEqs(),
          wordSemTheory.word_op_def,kvar_defs,
          mem_stores_def,mem_store_def,mem_load_def,flatten_def]
  >- (gvs[state_rel_def,good_res_def] >>
          conj_tac
          >- (rw[fmap_eq_flookup,FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE] >> rw[]) >>
          conj_tac
          >- (rw[FLOOKUP_UPDATE]
              >- (res_tac >> fs[shape_of_def,mem_load_def,is_wf_shape_def]) >>
              res_tac >>
              simp[] >>
              irule $ cj 1 mem_load_disjoint >>
              simp[] >>
              gvs[disjoint_globals_def] >>
              res_tac >>
              fs[DISJOINT_ALT,size_of_shape_def,IS_SOME_EXISTS,PULL_EXISTS] >>
              gvs[size_of_shape_def,
                  CONV_RULE numLib.SUC_TO_NUMERAL_DEFN_CONV addresses_def]) >>
          conj_tac
          >- (rw[] >>
              gvs[SUBSET_DEF] >>
              res_tac >>
              gvs[size_of_shape_def,shape_of_def] >>
              qhdtm_x_assum ‘DISJOINT’ mp_tac >>
              rw[Once $ oneline addresses_def, addresses_def] >>
              rw[APPLY_UPDATE_THM] >>
              gvs[])
          >- (gvs[disjoint_globals_def,FLOOKUP_UPDATE,IS_SOME_EXISTS, SF DNF_ss] >>
              rw[] >>
              res_tac >>
              fs[])
         )
  >- (gvs[state_rel_def,empty_locals_def,good_res_def] >>
          rw[fmap_eq_flookup,FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE])
  >- (gvs[state_rel_def,good_res_def] >>
          conj_tac
          >- (rw[fmap_eq_flookup,FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE] >> rw[]) >>
          conj_tac
          >- (rw[FLOOKUP_UPDATE]
              >- (res_tac >> fs[shape_of_def,mem_load_def,is_wf_shape_def]) >>
              res_tac >>
              simp[] >>
              irule $ cj 1 mem_load_disjoint >>
              simp[] >>
              gvs[disjoint_globals_def] >>
              res_tac >>
              fs[DISJOINT_ALT,size_of_shape_def,IS_SOME_EXISTS,PULL_EXISTS] >>
              gvs[size_of_shape_def,
                  CONV_RULE numLib.SUC_TO_NUMERAL_DEFN_CONV addresses_def]) >>
          conj_tac
          >- (rw[] >>
              gvs[SUBSET_DEF] >>
              res_tac >>
              gvs[size_of_shape_def,shape_of_def] >>
              qhdtm_x_assum ‘DISJOINT’ mp_tac >>
              rw[Once $ oneline addresses_def, addresses_def] >>
              rw[APPLY_UPDATE_THM] >>
              gvs[])
          >- (gvs[disjoint_globals_def,FLOOKUP_UPDATE,IS_SOME_EXISTS, SF DNF_ss] >>
              rw[] >>
              res_tac >>
              fs[]))
  >- (gvs[state_rel_def,empty_locals_def,good_res_def] >>
          rw[fmap_eq_flookup,FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE])
QED

Resume compile_correct[ShMemStore]:
  Cases >> rw[] >>
  gvs[AllCaseEqs(),panSemTheory.evaluate_def,compile_def,
      oneline nb_op_def,
      panSemTheory.nb_op_def,panSemTheory.sh_mem_load_def,
      panSemTheory.sh_mem_store_def,panLangTheory.size_of_shape_def,
      asmTheory.is_load_def,panLangTheory.store_op_def,
      SF DNF_ss, good_res_def
      ] >>
  imp_res_tac compile_exp_correct >>
  gvs[state_rel_def]
QED

Resume compile_correct[Return]:
  rw[evaluate_def,compile_def,AllCaseEqs()] >>
  imp_res_tac compile_exp_correct >>
  gvs[state_rel_def,empty_locals_def]
QED

Resume compile_correct[Raise]:
  rw[evaluate_def,compile_def,AllCaseEqs()] >>
  imp_res_tac compile_exp_correct >>
  gvs[state_rel_def,empty_locals_def]
QED

Resume compile_correct[Seq]:
  rw[evaluate_def,compile_def] >>
  gvs[UNCURRY_eq_pair,AllCaseEqs()] >>
  first_x_assum drule >>
  strip_tac >>
  gvs[good_res_def]
QED

Resume compile_correct[If]:
  rw[evaluate_def,compile_def] >>
  gvs[UNCURRY_eq_pair,AllCaseEqs()] >>
  imp_res_tac compile_exp_correct >>
  first_x_assum drule >>
  strip_tac >>
  gvs[good_res_def] >>
  rw[] >>
  fs[]
QED

Theorem state_rel_dec_clock[local]:
  state_rel ls ctxt s t ⇒ state_rel ls ctxt (dec_clock s) (dec_clock t)
Proof
  rw[state_rel_def,dec_clock_def]
  \\ gs []
QED

Resume compile_correct[While]:
  rpt strip_tac >>
  qpat_x_assum ‘evaluate (While e c,s) = (res,s1)’ mp_tac >>
  rw [Once evaluate_def] >>
  gvs[AllCaseEqs(),compile_def] >>
  imp_res_tac compile_exp_correct >>
  simp[] >>
  gvs[good_res_def]
  >- gvs[state_rel_def,empty_locals_def, Once evaluate_def]
  >- gvs[state_rel_def,empty_locals_def, Once evaluate_def] >>
  ‘s.clock = t.clock’ by gvs[state_rel_def] >>
  PURE_ONCE_REWRITE_TAC[evaluate_def] >>
  simp[] >>
  imp_res_tac state_rel_dec_clock >>
  gvs[UNCURRY_eq_pair] >>
  first_x_assum $ drule_at $ Pat ‘state_rel _ _ (dec_clock _) _’ >>
  impl_tac >- spose_not_then $ gvs o single >>
  strip_tac >> gvs[] >>
  gvs[AllCaseEqs(),good_res_def]
QED

Theorem OPT_MMAP_eval_correct:
  state_rel T ctxt s t ∧
  OPT_MMAP (eval s) argexps = SOME args ⇒
  OPT_MMAP (eval t) (MAP (compile_exp ctxt) argexps) = SOME args
Proof
  rw[OPT_MMAP_MAP_o] >>
  irule EQ_TRANS >>
  first_assum $ irule_at $ Pos last >>
  irule OPT_MMAP_CONG >>
  rw[] >>
  imp_res_tac pan_commonPropsTheory.opt_mmap_mem_func >>
  imp_res_tac compile_exp_correct >>
  gvs[]
QED

Theorem state_rel_lookup_code:
  state_rel ls ctxt s t ∧
  lookup_code s.code fname args = SOME (prog,newlocals) ⇒
  lookup_code t.code fname args = SOME (compile ctxt prog,newlocals)
Proof
  rw[] >>
  gvs[state_rel_def,lookup_code_def,AllCaseEqs()] >>
  res_tac >> fs[]
QED

(* Simplifier doesn't trigger if flag is left symbolic *)
Theorem state_rel_empty_locals:
  (state_rel T ctxt s t ⇒ state_rel ls' ctxt (empty_locals s) (empty_locals t)) ∧
  (state_rel F ctxt s t ⇒ state_rel ls' ctxt (empty_locals s) (empty_locals t))
Proof
  rw[] >>
  gvs[state_rel_def,empty_locals_def]
QED

Theorem state_rel_change_locals:
  (state_rel T ctxt s t ⇒ state_rel ls' ctxt (s with locals := x) (t with locals := x)) ∧
  (state_rel F ctxt s t ⇒ state_rel ls' ctxt (s with locals := x) (t with locals := x))
Proof
  rw[] >>
  gvs[state_rel_def,empty_locals_def]
QED

Theorem state_rel_set_var:
  (state_rel T ctxt s t ⇒ state_rel ls' ctxt (set_var rt retv s) (set_var rt retv t))
Proof
  rw[] >>
  gvs[state_rel_def,empty_locals_def,set_var_def]
QED

Theorem eval_shape_val_NONE[simp]:
  (∀sh.
    eval t (shape_val sh) = NONE ⇔ F) ∧
  (∀shs.
     OPT_MMAP (eval t) (shape_vals shs) = NONE ⇔ F)
Proof
  ho_match_mp_tac shape_val_ind >>
  rw[shape_val_def,eval_def] >>
  CONV_TAC $ DEPTH_CONV ETA_CONV >>
  PURE_TOP_CASE_TAC >> gvs[]
QED

Theorem eval_shape_val_thm:
  (∀sh v.
    eval t (shape_val sh) = SOME v ∧
    is_wf_shape_nil sh ⇒ sh = shape_of v) ∧
  (∀shs vs.
    OPT_MMAP (eval t) (shape_vals shs) = SOME vs ∧
    EVERY is_wf_shape_nil shs ⇒ shs = MAP shape_of vs)
Proof
  ho_match_mp_tac shape_val_ind >>
  rw[shape_val_def,eval_def,shape_of_def,is_wf_shape_def] >>
  gvs [AllCaseEqs(), shape_of_def, SF ETA_ss]
QED

Theorem fresh_name_correct:
  ∀name names.
    MEM (fresh_name name names) names ⇒ F
Proof
  recInduct fresh_name_ind >>
  rw[] >>
  simp[Once fresh_name_def] >>
  rw[]
QED

Theorem fresh_name_correct':
  ∀name names names'.
    MEM (fresh_name name names) names' ⇒ set names' ⊆ set names ⇒ F
Proof
  metis_tac[SUBSET_DEF,IN_DEF,fresh_name_correct]
QED

(* TODO: move *)
Theorem res_var_FEMPTY[simp]:
  res_var FEMPTY (n,NONE) = FEMPTY
Proof
  rw[fmap_eq_flookup,FLOOKUP_pan_res_var_thm] >>
  rw[]
QED

(* TODO: move *)
Theorem OPT_MMAP_eval_fresh_var:
  ∀s es n w.
    ~MEM n (FLAT(MAP var_exp es)) ⇒
    OPT_MMAP (eval (s with locals := s.locals |+ (n,w))) es = OPT_MMAP (eval s) es
Proof
  rpt strip_tac >>
  irule OPT_MMAP_CONG >>
  rw[] >>
  irule eval_fresh_var >>
  gvs[MEM_FLAT,MEM_MAP] >> metis_tac[]
QED

Theorem OPT_MMAP_eval_two_fresh_vars:
  ∀s es n1 w1 n2 w2.
    ~MEM n1 (FLAT(MAP var_exp es)) ∧
    ~MEM n2 (FLAT(MAP var_exp es)) ⇒
    OPT_MMAP (eval (s with locals := s.locals |+ (n1,w1) |+ (n2,w2))) es = OPT_MMAP (eval s) es
Proof
  rpt strip_tac >>
  drule OPT_MMAP_eval_fresh_var >>
  disch_then $ qspecl_then [‘s with locals := s.locals |+ (n1,w1)’,‘w2’] assume_tac >>
  fs[] >>
  irule OPT_MMAP_eval_fresh_var >>
  simp[]
QED

Theorem evaluate_fresh_local:
  ∀z v p s res s'.
  ~MEM z (free_var_ids p) ∧
  evaluate (p,s) = (res,s') ⇒
  ∃locals.
    evaluate(p,s with locals := s.locals |+ (z,v)) = (res,s' with locals := locals) ∧
    (good_res res ∧ res ≠ SOME Error ⇒ locals = s'.locals |+ (z,v))
Proof
  ntac 2 strip_tac >>
  recInduct evaluate_ind >> rpt conj_tac
  >~ [‘While’]
  >- (rw[] >>
      rw[Once evaluate_def] >>
      qpat_x_assum ‘evaluate _ = _’ mp_tac >>
      rw[Once evaluate_def] >>
      gvs[AllCaseEqs(),free_var_ids_def,eval_fresh_var,empty_locals_def,good_res_def,
          UNCURRY_EQ,dec_clock_def] >>
      rw[state_component_equality])
  >~ [‘Call’]
  >- (
      rw[evaluate_def] >>
      qpat_x_assum ‘¬MEM _ (free_var_ids _)’ $ mp_tac o PURE_ONCE_REWRITE_RULE[oneline free_var_ids_def] >>
      rpt(IF_CASES_TAC ORELSE PURE_TOP_CASE_TAC >>
          fs[]) >> rw[MEM_FLAT, MEM_MAP] >> fs[] >>
      gvs[AllCaseEqs(),OPT_MMAP_eval_fresh_var,MEM_FLAT,MEM_MAP,empty_locals_def,
          good_res_def,dec_clock_def,MEM_FILTER,kvar_defs,FUPDATE_COMMUTES] >>
      gvs[is_valid_value_def,FLOOKUP_UPDATE,lookup_kvar_def] >>
      rw[state_component_equality]>>
      rpt (FULL_CASE_TAC>>gvs[])
  ) >>
  rw[evaluate_def,free_var_ids_def,good_res_def,AllCaseEqs(),MEM_FILTER,UNCURRY_EQ,
     sh_mem_load_def,sh_mem_store_def,kvar_defs,
     empty_locals_def,free_var_ids_def,OPT_MMAP_eval_fresh_var,MEM_FLAT,MEM_MAP,
     eval_fresh_var,PULL_EXISTS,lookup_kvar_def] >> rw[PULL_EXISTS] >>
  fs[is_valid_value_def,FLOOKUP_UPDATE,FUPDATE_COMMUTES,dec_clock_def,lookup_kvar_def] >>
  rw[] >> gvs[FUPDATE_COMMUTES,good_res_def] >>
  rw[state_component_equality] >>
  rw[fmap_eq_flookup,FLOOKUP_UPDATE,FLOOKUP_pan_res_var_thm] >> rw[]>>
  rpt (FULL_CASE_TAC>>gvs[]) >>
  qrefine `s'.locals` >> disj2_tac >> fs[]
QED

Theorem evaluate_two_fresh_locals[local]:
  ∀z1 v1 z2 v2 p s res s'.
  ~MEM z1 (free_var_ids p) ∧
  ~MEM z2 (free_var_ids p) ∧
  evaluate (p,s) = (res,s') ⇒
  ∃locals.
    evaluate(p,s with locals := s.locals |+ (z1,v1) |+ (z2,v2)) = (res,s' with locals := locals) ∧
    (good_res res ∧ res ≠ SOME Error ⇒ locals = s'.locals |+ (z1,v1) |+ (z2,v2))
Proof
  rpt strip_tac >>
  rev_dxrule_then drule evaluate_fresh_local >>
  disch_then $ qspec_then ‘v1’ strip_assume_tac >>
  dxrule_all evaluate_fresh_local >>
  disch_then $ qspec_then ‘v2’ strip_assume_tac >>
  gvs[state_component_equality]
QED

(* TODO: move? *)
Theorem evaluate_unchanged_local:
  ∀z v p s res s'.
  ~MEM z (free_var_ids p) ∧
  evaluate (p,s) = (res,s') ∧ good_res res ∧ res ≠ SOME Error ⇒
  FLOOKUP s'.locals z = FLOOKUP s.locals z
Proof
  ntac 2 strip_tac >>
  recInduct evaluate_ind >> rpt conj_tac
  >~ [‘While’]
  >- (rw[] >>
      rw[Once evaluate_def] >>
      qpat_x_assum ‘evaluate _ = _’ mp_tac >>
      rw[Once evaluate_def] >>
      gvs[AllCaseEqs(),free_var_ids_def,eval_fresh_var,empty_locals_def,good_res_def,
          UNCURRY_EQ,dec_clock_def])
  >~ [‘Call’]
  >- (rw[evaluate_def] >>
      qpat_x_assum ‘¬MEM _ (free_var_ids _)’ $ mp_tac o PURE_ONCE_REWRITE_RULE[oneline free_var_ids_def] >>
      rpt(IF_CASES_TAC ORELSE PURE_TOP_CASE_TAC >>
          fs[]) >> rw[MEM_FLAT, MEM_MAP] >> fs[] >>
      gvs[AllCaseEqs(),OPT_MMAP_eval_fresh_var,MEM_FLAT,MEM_MAP,empty_locals_def,
          good_res_def,dec_clock_def,MEM_FILTER,kvar_defs,FUPDATE_COMMUTES] >>
      gvs[FLOOKUP_UPDATE]) >>
  rw[evaluate_def,free_var_ids_def,good_res_def,AllCaseEqs(),MEM_FILTER,UNCURRY_EQ,
     sh_mem_load_def,sh_mem_store_def,kvar_defs,
     empty_locals_def,free_var_ids_def,OPT_MMAP_eval_fresh_var,MEM_FLAT,MEM_MAP,
     eval_fresh_var,PULL_EXISTS,lookup_kvar_def] >> rw[PULL_EXISTS] >>
  fs[FLOOKUP_UPDATE,FUPDATE_COMMUTES,dec_clock_def] >>
  rw[] >> gvs[FUPDATE_COMMUTES,good_res_def] >>
  rw[fmap_eq_flookup,FLOOKUP_UPDATE,FLOOKUP_pan_res_var_thm] >> rw[] >>
  PURE_FULL_CASE_TAC >> gvs[]
QED

Resume compile_correct[Call]:
  rpt strip_tac >>
  subgoal `?P. P caltyp` >- (qexists_tac `\x. T` >> simp []) >>
  ‘s.clock = t.clock ∧ s.locals = t.locals’ by gvs[state_rel_def] >>
  gvs[evaluate_def,compile_def,SF DNF_ss, good_res_def] >>
  qpat_x_assum ‘_ = (_,_)’ mp_tac >>
  PURE_TOP_CASE_TAC >> gvs[] >>
  PURE_TOP_CASE_TAC >> gvs[] >>
  imp_res_tac OPT_MMAP_eval_correct >>
  PURE_TOP_CASE_TAC >> gvs[] >>
  PURE_TOP_CASE_TAC >> gvs[] >>
  drule_all_then strip_assume_tac state_rel_lookup_code >>
  gvs[] >>
  IF_CASES_TAC
  >- ((* out of time case *)
      rw[] >>
      rpt(PURE_TOP_CASE_TAC >> gvs[state_rel_def,good_res_def,empty_locals_def]) >>
      gvs[Once evaluate_def,empty_locals_def] >>
      PURE_TOP_CASE_TAC >>
      gvs[] >>
      imp_res_tac FEVERY_FLOOKUP >>
      gvs[] >>
      imp_res_tac eval_shape_val_thm >>
      simp[evaluate_def,eval_def,shape_of_def] >>
      qmatch_goalsub_abbrev_tac ‘_ with locals := _.locals |+ (an,aw) |+ (bn,bw)’ >>
      drule_at (Pos last) OPT_MMAP_update_locals_not_vars_eval_eq >>
      disch_then $ qspecl_then [‘an’,‘aw’] mp_tac >>
      impl_tac
      >- (CCONTR_TAC >>
          gvs[MEM_FLAT,MEM_MAP,Abbr ‘an’] >>
          drule_then irule fresh_name_correct' >>
          simp[SUBSET_DEF,MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
          metis_tac[]) >>
      strip_tac >>
      drule_at (Pos last) OPT_MMAP_update_locals_not_vars_eval_eq >>
      disch_then $ qspecl_then [‘bn’,‘bw’] mp_tac >>
      impl_tac
      >- (CCONTR_TAC >>
          gvs[MEM_FLAT,MEM_MAP,Abbr ‘bn’] >>
          drule_then irule fresh_name_correct' >>
          simp[SUBSET_DEF,MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
          metis_tac[]) >>
      strip_tac >>
      fs[] >>
      simp[empty_locals_def]) >>
  gvs[] >>
  PURE_TOP_CASE_TAC >> gvs[] >>
  rename1 ‘option_CASE opt’ >>
  Cases_on ‘opt = SOME Error’ >- rw[] >>
  first_x_assum $ drule_at $ Pos last >>
  disch_then $ qspecl_then [‘ctxt’,‘dec_clock t with locals := q'’] mp_tac >>
  impl_keep_tac
  >- gvs[state_rel_def,dec_clock_def] >>
  strip_tac >>
  rw[] >>
  gvs[AllCaseEqs(),good_res_def,state_rel_empty_locals,PULL_EXISTS,
      state_rel_change_locals,state_rel_set_var,set_kvar_def,
      evaluate_def]
  >- (rpt(PURE_FULL_CASE_TAC >> gvs[]) >>
      gvs[Once evaluate_def,state_rel_empty_locals] >>
      PURE_TOP_CASE_TAC >>
      gvs[eval_shape_val_NONE] >>
      drule_then (drule_then assume_tac) state_rel_globals_wf >> fs [] >>
      imp_res_tac eval_shape_val_thm >>
      simp[evaluate_def,eval_def,shape_of_def] >>
      qmatch_goalsub_abbrev_tac ‘_ with locals := _.locals |+ (an,aw) |+ (bn,bw)’ >>
      drule_at (Pos last) OPT_MMAP_update_locals_not_vars_eval_eq >>
      disch_then $ qspecl_then [‘an’,‘aw’] mp_tac >>
      impl_tac
      >- (CCONTR_TAC >>
          gvs[MEM_FLAT,MEM_MAP,Abbr ‘an’] >>
          drule_then irule fresh_name_correct' >>
          simp[SUBSET_DEF,MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
          metis_tac[]) >>
      strip_tac >>
      drule_at (Pos last) OPT_MMAP_update_locals_not_vars_eval_eq >>
      disch_then $ qspecl_then [‘bn’,‘bw’] mp_tac >>
      impl_tac
      >- (CCONTR_TAC >>
          gvs[MEM_FLAT,MEM_MAP,Abbr ‘bn’] >>
          drule_then irule fresh_name_correct' >>
          simp[SUBSET_DEF,MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
          metis_tac[]) >>
      strip_tac >>
      fs[] >>
      simp[empty_locals_def] >>
      gvs[dec_clock_def,state_rel_def])
  >- gvs[is_valid_value_def]
  >- (
      PURE_TOP_CASE_TAC
      >- (spose_not_then kall_tac >>
          gvs[is_valid_value_def] >>
          PURE_FULL_CASE_TAC >>
          gvs[state_rel_def] >>
          res_tac >>
          gvs[]) >>
      gvs[evaluate_def,set_kvar_def,state_rel_change_locals] >>
      PURE_TOP_CASE_TAC >>
      gvs[] >>
      PURE_TOP_CASE_TAC >>
      gvs[evaluate_def,set_kvar_def,state_rel_change_locals]
      >- (
          reverse IF_CASES_TAC
          >- (gvs[is_valid_value_def] >>
              PURE_FULL_CASE_TAC
              >- (gvs[state_rel_def,dec_clock_def]) >>
              PURE_FULL_CASE_TAC >> gvs[state_rel_def] >>
              res_tac >>
              gvs[]) >>
          fs[] >>
          gvs[eval_def,integer_wordTheory.i2w_0,integer_wordTheory.i2w_pos,wordSemTheory.word_op_def,set_var_def,FLOOKUP_UPDATE] >>
          gvs[is_valid_value_def] >>
          Cases_on ‘FLOOKUP s.globals rt’ >>
          gvs[] >>
          rev_drule evaluate_global_shape_invariant >>
          simp[dec_clock_def] >>
          disch_then drule >>
          strip_tac >>
          qpat_x_assum ‘state_rel F _ _ _’ $ strip_assume_tac o SIMP_RULE (srw_ss()) [state_rel_def,dec_clock_def] >>
          res_tac >>
          drule $ cj 1 mem_load_mem_store >>
          disch_then $ qspec_then ‘retv’ mp_tac >>
          impl_tac >- simp[] >>
          strip_tac >>
          simp[] >>
          gvs[] >>
          simp[state_rel_def,kvar_defs] >>
          conj_tac
          >- (rw[fmap_eq_flookup,FLOOKUP_UPDATE,FLOOKUP_pan_res_var_thm] >> rw[]) >>
          conj_tac
          >- (rw[FLOOKUP_UPDATE] >> gvs[]
              >- (qpat_x_assum ‘shape_of retv = _’ $ assume_tac o GSYM >>
                  gvs[] >>
                  irule $ cj 1 mem_stores_mem_load_back >>
                  simp[] >>
                  drule mem_stores_bounded_length >>
                  disch_then drule >>
                  impl_tac
                  >- (gvs[state_rel_def] >>
                      irule byte_aligned_add >>
                      simp[] >>
                      rw[byte_aligned_def] >>
                      irule $ SIMP_RULE (srw_ss()) [] $ Q.SPECL [‘p’,‘0w’] aligned_add_sub_cor >>
                      simp[aligned_0] >>
                      gvs[byte_aligned_def]) >>
                  strip_tac >>
                  reverse conj_tac >- metis_tac[] >>
                  gvs[] >>
                  irule LESS_EQ_LESS_TRANS >>
                  first_x_assum $ irule_at (Pos last) >>
                  simp[w2n_lt]) >>
              res_tac >> simp[] >>
              drule $ cj 1 mem_stores_load_disjoint >>
              simp[length_flatten_eq_size_of_shape] >>
              strip_tac >>
              irule EQ_TRANS >>
              first_x_assum $ irule_at $ Pos last >>
              first_x_assum irule >>
              gvs[disjoint_globals_def,IS_SOME_EXISTS,PULL_EXISTS] >>
              res_tac >> fs[]) >>
          conj_tac
          >- (rw[] >>
              gvs[DISJOINT_ALT] >>
              drule mem_stores_lookup >>
              simp[length_flatten_eq_size_of_shape]) >>
          gvs[disjoint_globals_def,FLOOKUP_UPDATE,IS_SOME_EXISTS,PULL_EXISTS] >>
          rw[] >>
          res_tac >>
          fs[]) >>
      rpt(PURE_TOP_CASE_TAC >> gvs[]) >>
      gvs[evaluate_def] >>
      PURE_TOP_CASE_TAC >> gvs[] >>
      drule_then (drule_then assume_tac) state_rel_globals_wf >> fs [] >>
      imp_res_tac eval_shape_val_thm >>
      simp[eval_def,integer_wordTheory.i2w_0,integer_wordTheory.i2w_pos, shape_of_def] >>
      dep_rewrite.DEP_ONCE_REWRITE_TAC[OPT_MMAP_eval_two_fresh_vars] >>
      conj_tac
      >- (rpt strip_tac >>
          drule_then irule fresh_name_correct' >>
          rw[SUBSET_DEF]) >>
      simp[] >>
      gvs[dec_clock_def] >>
      qmatch_goalsub_abbrev_tac ‘_ |+ (av1,_) |+ (av2,_)’ >>
      ‘¬MEM av2 [av1]’
        by(unabbrev_all_tac >>
           strip_tac >>
           drule_then irule fresh_name_correct' >>
           simp[]) >>
      fs[] >>
      MAP_EVERY qunabbrev_tac [‘av1’,‘av2’] >>
      simp[is_valid_value_def,FLOOKUP_UPDATE] >>
      reverse IF_CASES_TAC
      >- (spose_not_then kall_tac >>
          gvs[state_rel_def,is_valid_value_def] >>
          PURE_FULL_CASE_TAC >> gvs[] >>
          res_tac >> gvs[]) >>
      simp[kvar_defs,eval_def,integer_wordTheory.i2w_0,integer_wordTheory.i2w_pos,wordSemTheory.word_op_def,
           FLOOKUP_UPDATE,evaluate_def] >>
      gvs[is_valid_value_def] >>
      Cases_on ‘FLOOKUP s.globals rt’ >>
      gvs[] >>
      rev_drule evaluate_global_shape_invariant >>
      simp[dec_clock_def] >>
      disch_then drule >>
      strip_tac >>
      qpat_x_assum ‘state_rel F _ _ _’ $ strip_assume_tac o SIMP_RULE (srw_ss()) [state_rel_def,dec_clock_def] >>
      res_tac >>
      drule $ cj 1 mem_load_mem_store >>
      disch_then $ qspec_then ‘retv’ mp_tac >>
      impl_tac >- simp[] >>
      strip_tac >>
      simp[] >>
      gvs[] >>
      simp[state_rel_def,kvar_defs] >>
      conj_tac
      >- (rw[fmap_eq_flookup,FLOOKUP_UPDATE,FLOOKUP_pan_res_var_thm] >> rw[]) >>
      conj_tac
      >- (rw[FLOOKUP_UPDATE] >> gvs[]
          >- (qpat_x_assum ‘shape_of retv = _’ $ assume_tac o GSYM >>
              gvs[] >>
              irule $ cj 1 mem_stores_mem_load_back >>
              simp[] >>
              drule mem_stores_bounded_length >>
              disch_then drule >>
              impl_tac
              >- (gvs[state_rel_def] >>
                  irule byte_aligned_add >>
                  simp[] >>
                  rw[byte_aligned_def] >>
                  irule $ SIMP_RULE (srw_ss()) [] $ Q.SPECL [‘p’,‘0w’] aligned_add_sub_cor >>
                  simp[aligned_0] >>
                  gvs[byte_aligned_def]) >>
              strip_tac >>
              reverse conj_tac >- metis_tac[] >>
              gvs[] >>
              irule LESS_EQ_LESS_TRANS >>
              first_x_assum $ irule_at (Pos last) >>
              simp[w2n_lt]) >>
          res_tac >> simp[] >>
          drule $ cj 1 mem_stores_load_disjoint >>
          simp[length_flatten_eq_size_of_shape] >>
          strip_tac >>
          irule EQ_TRANS >>
          first_x_assum $ irule_at $ Pos last >>
          first_x_assum irule >>
          gvs[disjoint_globals_def,IS_SOME_EXISTS,PULL_EXISTS] >>
          res_tac >> fs[]) >>
      conj_tac
      >- (rw[] >>
          gvs[DISJOINT_ALT] >>
          drule mem_stores_lookup >>
          simp[length_flatten_eq_size_of_shape]) >>
      gvs[disjoint_globals_def,FLOOKUP_UPDATE,IS_SOME_EXISTS,PULL_EXISTS] >>
      rw[] >>
      res_tac >>
      fs[])
  >- (rpt(PURE_FULL_CASE_TAC >> gvs[]) >>
      gvs[Once evaluate_def,state_rel_empty_locals])
  >- (first_x_assum $ qspecl_then [‘ctxt’,‘set_var evar exn (t' with locals := t.locals)’] mp_tac >>
      impl_keep_tac
      >- gvs[state_rel_change_locals,state_rel_set_var] >>
      ‘is_valid_value t Local evar exn = is_valid_value s Local evar exn’
        by (fs[is_valid_value_simps]>>gvs[])>>
      strip_tac >>
      simp[] >>
      rpt(PURE_FULL_CASE_TAC >> gvs[]) >>
      gvs[Once evaluate_def,state_rel_empty_locals] >>
      ‘t.eshapes = s.eshapes’ by fs[state_rel_def] >>
      simp[] >>
      PURE_TOP_CASE_TAC >>
      gvs[eval_shape_val_NONE] >>
      drule_then (drule_then assume_tac) state_rel_globals_wf >> fs [] >>
      imp_res_tac eval_shape_val_thm >>
      simp[evaluate_def,eval_def,integer_wordTheory.i2w_0,integer_wordTheory.i2w_pos,shape_of_def] >>
      dep_rewrite.DEP_ONCE_REWRITE_TAC[OPT_MMAP_eval_two_fresh_vars] >>
      conj_tac
      >- (rpt strip_tac >>
          drule_then irule fresh_name_correct' >>
          rw[SUBSET_DEF]) >>
      simp[] >>
      gvs[dec_clock_def] >>
      simp[is_valid_value_def,FLOOKUP_UPDATE] >>
      qmatch_goalsub_abbrev_tac ‘_ |+ (fresh_name aname anames,_) |+ (fresh_name bname bnames,_)’ >>
      qspecl_then [‘aname’,‘anames’] strip_assume_tac fresh_name_correct >>
      qspecl_then [‘bname’,‘bnames’] strip_assume_tac fresh_name_correct >>
      gvs[Abbr ‘aname’, Abbr ‘anames’, Abbr ‘bname’, Abbr ‘bnames’] >>
      gvs[is_valid_value_def] >>
      gvs[set_var_def] >>
      simp[eval_def,integer_wordTheory.i2w_0,integer_wordTheory.i2w_pos] >>
      qmatch_goalsub_abbrev_tac ‘_ |+ (av1, vv1) |+ (av2, vv2) |+ (_,_)’ >>
      drule_at (Pos last) evaluate_two_fresh_locals >>
      disch_then $ qspecl_then [‘av1’,‘vv1’,‘av2’,‘vv2’] mp_tac >>
      impl_tac >- simp[] >>
      strip_tac >>
      gvs[FUPDATE_COMMUTES,set_var_def] >>
      reverse IF_CASES_TAC
      >- (simp[] >>
          gvs[state_rel_def] >>
          rw[] >> gvs[] >>
          rw[fmap_eq_flookup,FLOOKUP_pan_res_var_thm] >>
          rw[FLOOKUP_UPDATE] >>
          imp_res_tac evaluate_unchanged_local >>
          gvs[good_res_def,FLOOKUP_UPDATE]) >>
      gvs[good_res_def] >>
      simp[kvar_defs,eval_def,integer_wordTheory.i2w_0,integer_wordTheory.i2w_pos,wordSemTheory.word_op_def,
           FLOOKUP_UPDATE] >>
      gvs[is_valid_value_def,Abbr ‘vv2’,panSemTheory.shape_of_def,FLOOKUP_UPDATE,
          evaluate_def] >>
      gvs[state_rel_def] >>
      rw[fmap_eq_flookup,FLOOKUP_pan_res_var_thm,FLOOKUP_UPDATE] >>
      imp_res_tac evaluate_unchanged_local >>
      gvs[good_res_def,FLOOKUP_UPDATE] >>
      rw[])
  >- (rpt(PURE_FULL_CASE_TAC >> gvs[]) >>
      gvs[evaluate_def,state_rel_empty_locals] >>
      PURE_TOP_CASE_TAC >>
      gvs[] >>
      drule_then (drule_then assume_tac) state_rel_globals_wf >> fs [] >>
      imp_res_tac eval_shape_val_thm >>
      simp[evaluate_def,eval_def,shape_of_def] >>
      qmatch_goalsub_abbrev_tac ‘_ with locals := _.locals |+ (an,aw) |+ (bn,bw)’ >>
      drule_at (Pos last) OPT_MMAP_update_locals_not_vars_eval_eq >>
      disch_then $ qspecl_then [‘an’,‘aw’] mp_tac >>
      impl_tac
      >- (CCONTR_TAC >>
          gvs[MEM_FLAT,MEM_MAP,Abbr ‘an’] >>
          drule_then irule fresh_name_correct' >>
          simp[SUBSET_DEF,MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
          metis_tac[]) >>
      strip_tac >>
      drule_at (Pos last) OPT_MMAP_update_locals_not_vars_eval_eq >>
      disch_then $ qspecl_then [‘bn’,‘bw’] mp_tac >>
      impl_tac
      >- (CCONTR_TAC >>
          gvs[MEM_FLAT,MEM_MAP,Abbr ‘bn’] >>
          drule_then irule fresh_name_correct' >>
          simp[SUBSET_DEF,MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
          metis_tac[]) >>
      strip_tac >>
      fs[] >>
      simp[empty_locals_def] >>
      gvs[dec_clock_def,state_rel_def]) >>
  rpt(PURE_FULL_CASE_TAC >> gvs[]) >>
  gvs[Once evaluate_def,state_rel_empty_locals] >>
  PURE_TOP_CASE_TAC >>
  gvs[] >>
  drule_then (drule_then assume_tac) state_rel_globals_wf >> fs [] >>
  imp_res_tac eval_shape_val_thm >>
  simp[evaluate_def,eval_def,shape_of_def] >>
  qmatch_goalsub_abbrev_tac ‘_ with locals := _.locals |+ (an,aw) |+ (bn,bw)’ >>
  drule_at (Pos last) OPT_MMAP_update_locals_not_vars_eval_eq >>
  disch_then $ qspecl_then [‘an’,‘aw’] mp_tac >>
  impl_tac
  >- (CCONTR_TAC >>
      gvs[MEM_FLAT,MEM_MAP,Abbr ‘an’] >>
      drule_then irule fresh_name_correct' >>
      simp[SUBSET_DEF,MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
      metis_tac[]) >>
  strip_tac >>
  drule_at (Pos last) OPT_MMAP_update_locals_not_vars_eval_eq >>
  disch_then $ qspecl_then [‘bn’,‘bw’] mp_tac >>
  impl_tac
  >- (CCONTR_TAC >>
      gvs[MEM_FLAT,MEM_MAP,Abbr ‘bn’] >>
      drule_then irule fresh_name_correct' >>
      simp[SUBSET_DEF,MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
      metis_tac[]) >>
  strip_tac >>
  fs[] >>
  simp[empty_locals_def] >>
  gvs[dec_clock_def,state_rel_def]
QED

Resume compile_correct[DecCall]:
  rw[evaluate_def,compile_def] >>
  gvs[CaseEq "option"] >>
  gvs[CaseEq "prod"] >>
  drule_all OPT_MMAP_eval_correct >>
  drule_all state_rel_lookup_code >>
  rpt strip_tac >> gvs[] >>
  ‘s.clock = t.clock’ by fs[state_rel_def] >>
  gvs[CaseEq "bool", good_res_def,state_rel_empty_locals] >>
  drule state_rel_dec_clock >>
  strip_tac >>
  dxrule $ cj 1 state_rel_change_locals >>
  disch_then $ qspecl_then [‘newlocals’,‘T’] strip_assume_tac >>
  first_x_assum $ drule_at $ Pos hd >>
  strip_tac >>
  gvs[AllCaseEqs(), SF DNF_ss,UNCURRY_eq_pair,good_res_def,state_rel_empty_locals] >>
  irule_at Any state_rel_res_var >>
  simp[Once CONJ_SYM] >>
  first_x_assum irule >>
  irule state_rel_set_var >>
  gvs[state_rel_def]
QED

Theorem state_rel_read_bytearray:
  ∀ls ctxt s t bytes sz ad.
    state_rel ls ctxt s t ∧
    read_bytearray sz ad (mem_load_byte s.memory s.memaddrs s.be) = SOME bytes ⇒
    read_bytearray sz ad (mem_load_byte t.memory t.memaddrs t.be) = SOME bytes
Proof
  Induct_on ‘ad’ >>
  rw[read_bytearray_def,AllCaseEqs(),mem_load_byte_def,PULL_EXISTS] >>
  first_x_assum $ irule_at $ Any >>
  first_assum $ irule_at $ Pos hd >>
  first_assum $ irule_at $ Any >>
  gvs[state_rel_def,SUBSET_DEF]
QED

Theorem state_rel_mem_store_byte:
  state_rel ls ctxt s t ∧
  mem_store_byte s.memory s.memaddrs s.be addr' b = SOME m' ⇒
  ∃m''. mem_store_byte t.memory t.memaddrs t.be addr' b = SOME m'' ∧
       state_rel ls ctxt (s with memory := m') (t with memory := m'')
Proof
  rw[mem_store_byte_def,AllCaseEqs(),PULL_EXISTS,state_rel_def,SUBSET_DEF] >>
  res_tac >>
  gvs[] >>
  rw[APPLY_UPDATE_THM] >>
  res_tac >>
  fs[] >>
  drule_at_then Any irule $ cj 1 mem_load_disjoint >>
  gvs[DISJOINT_ALT]
QED

Theorem state_rel_change_ffi:
  (state_rel ls' ctxt s t ⇒ state_rel ls' ctxt (s with ffi := x) (t with ffi := x))
Proof
  rw[] >>
  gvs[state_rel_def]
QED

Theorem state_rel_write_bytearray:
  ∀a ls ctxt s t sz nbw bs.
    state_rel ls ctxt s t ∧
    read_bytearray sz (LENGTH nbw) (mem_load_byte s.memory s.memaddrs s.be) = SOME bs
    ⇒
    state_rel ls ctxt (s with memory := write_bytearray sz nbw s.memory s.memaddrs s.be)
              (t with memory := write_bytearray sz nbw t.memory t.memaddrs t.be)
Proof
  Induct_on ‘nbw’ >>
  rw[write_bytearray_def,read_bytearray_def,mem_load_byte_def,AllCaseEqs()] >>
  TOP_CASE_TAC
  >- (qpat_x_assum ‘s.memory (byte_align sz) = SOME _’
        (mp_then Any (qspecl_then [‘nbw’,‘sz + 1w’,‘s.memaddrs’,‘s.be’]
                        strip_assume_tac) write_bytearray_some) >>
      gvs[mem_store_byte_def,AllCaseEqs()]) >>
  first_x_assum drule >>
  disch_then $ qspec_then ‘sz + 1w’ mp_tac >>
  disch_then drule >>
  strip_tac >>
  drule state_rel_mem_store_byte >>
  simp[] >>
  disch_then drule >>
  strip_tac >>
  simp[]
QED

Resume compile_correct[ExtCall]:
  rw[compile_def,evaluate_def,AllCaseEqs(), PULL_EXISTS] >>
  imp_res_tac compile_exp_correct >>
  simp[] >>
  imp_res_tac state_rel_read_bytearray >>
  simp[] >>
  ‘s.ffi = t.ffi’ by fs[state_rel_def] >>
  gvs[state_rel_empty_locals] >>
  imp_res_tac read_bytearray_LENGTH >>
  imp_res_tac call_FFI_LENGTH >>
  ntac 3 $ pop_assum $ mp_tac o GSYM >>
  ntac 3 strip_tac >>
  gvs[] >>
  drule_then (qspec_then ‘new_ffi’ strip_assume_tac) state_rel_change_ffi >>
  drule state_rel_write_bytearray >>
  simp[] >>
  disch_then drule >>
  simp[good_res_def]
QED

Finalise compile_correct;

Definition fperm_code_def:
  fperm_code f g code =
  FUN_FMAP ((I ## (fperm f g ## I)) o THE o FLOOKUP code o fperm_name f g) (PREIMAGE (fperm_name f g) (FDOM code))
End

Theorem fperm_name_cancel[simp]:
  fperm_name f g (fperm_name f g name) = name
Proof
  rw[fperm_name_def] >>
  rpt(pop_assum mp_tac) >> rw[]
QED

Theorem fperm_name_cong[simp]:
  fperm_name f g x = fperm_name f g y ⇔ x = y
Proof
  rw[fperm_name_def] >> rw[]
QED

Theorem FLOOKUP_fperm_code:
  FLOOKUP (fperm_code f g code) (fperm_name f g name) =
  OPTION_MAP (I ## (fperm f g ## I)) $ FLOOKUP code name
Proof
  rw[fperm_code_def] >>
  simp[FLOOKUP_FUN_FMAP,FINITE_PREIMAGE,IMAGE_FINITE,FDOM_FINITE] >>
  rw[] >>
  gvs[GSYM flookup_thm] >>
  gvs[FDOM_FLOOKUP]
QED

Theorem FLOOKUP_fperm_code':
  FLOOKUP (fperm_code f g code) name =
  OPTION_MAP (I ## (fperm f g ## I)) $ FLOOKUP code (fperm_name f g name)
Proof
  rw[fperm_code_def] >>
  simp[FLOOKUP_FUN_FMAP,FINITE_PREIMAGE,IMAGE_FINITE,FDOM_FINITE] >>
  rw[] >>
  gvs[GSYM flookup_thm] >>
  gvs[FDOM_FLOOKUP]
QED

Theorem fperm_code_FEMPTY:
  fperm_code f g FEMPTY = FEMPTY
Proof
  rw[fmap_eq_flookup,FLOOKUP_fperm_code']
QED

Theorem fperm_decs_append:
  ∀f g xs ys.
    fperm_decs f g (xs ++ ys) =
    fperm_decs f g xs ++ fperm_decs f g ys
Proof
  recInduct fperm_decs_ind >>
  rw[fperm_decs_def]
QED

Theorem fperm_code_FUPDATE_LIST_functions:
  ∀code.
    fperm_code f g (fm |++ functions code) = fperm_code f g fm |++ functions (fperm_decs f g code)
Proof
  simp[fmap_eq_flookup] >>
  CONV_TAC SWAP_FORALL_CONV >> strip_tac >>
  Induct using SNOC_INDUCT
  >- simp[functions_def,fperm_decs_def,FLOOKUP_FUPDATE_LIST,FLOOKUP_fperm_code'] >>
  Cases >>
  rw[functions_def,SNOC_APPEND,functions_append,fperm_decs_append,fperm_decs_def] >>
  rw[FLOOKUP_fperm_code',FLOOKUP_FUPDATE_LIST,REVERSE_APPEND,fperm_name_cancel] >>
  gvs[fperm_name_cancel] >>
  gvs[FLOOKUP_FUPDATE_LIST,FLOOKUP_fperm_code']
QED

Theorem lookup_code_fperm_code:
  lookup_code (fperm_code f g code) (fperm_name f g name) args =
  OPTION_MAP (fperm f g ## I) (lookup_code code name args)
Proof
  rw[lookup_code_def,FLOOKUP_fperm_code] >>
  Cases_on ‘FLOOKUP code name’ >> gvs[AllCaseEqs(),PULL_EXISTS] >>
  metis_tac[FST,SND,PAIR]
QED

(* TODO: move *)
Theorem eval_upd_code_eta =
  CONV_RULE (QUANT_CONV SWAP_FORALL_CONV) eval_upd_code_eq
    |> REWRITE_RULE[GSYM FUN_EQ_THM,ETA_THM]

Theorem functions_fperm_decs:
  ∀x y code.
  functions (fperm_decs x y code) =
  MAP (λ(a,b,c,d). (fperm_name x y a, b, fperm x y c, d)) (functions code)
Proof
  ntac 2 strip_tac >>
  recInduct functions_ind >>
  rw[functions_def,fperm_decs_def]
QED

Theorem ALL_DISTINCT_fperm_decs:
  ∀x y code.
    ALL_DISTINCT(MAP FST (functions code)) ⇒
    ALL_DISTINCT(MAP FST (functions (fperm_decs x y code)))
Proof
  rw[functions_fperm_decs,MAP_MAP_o,o_DEF,ELIM_UNCURRY] >>
  Induct_on ‘code’ using functions_ind >>
  rw[functions_def,MEM_MAP]
QED

Theorem evaluate_fperm:
  ∀f g p s res s'.
    evaluate(p,s) = (res,s') ⇒
    evaluate(fperm f g p,s with code := fperm_code f g s.code) =
    (res,s' with code := fperm_code f g s'.code)
Proof
  ntac 2 strip_tac >>
  recInduct evaluate_ind >>
  rpt conj_tac
  >~ [‘While’]
  >- (rpt gen_tac >> strip_tac >>
      simp[fperm_def] >>
      PURE_ONCE_REWRITE_TAC[evaluate_def] >>
      simp[eval_upd_code_eq] >>
      ntac 2 (PURE_TOP_CASE_TAC >> simp[]) >>
      IF_CASES_TAC >> simp[] >>
      IF_CASES_TAC >> simp[empty_locals_def] >>
      gvs[] >>
      pairarg_tac >>
      simp[] >>
      first_x_assum drule >>
      rpt strip_tac >>
      gvs[dec_clock_def] >>
      gvs[AllCaseEqs(),fperm_def])
  >~ [‘Call’]
  >- (rpt gen_tac >> strip_tac >>
      simp[fperm_def] >>
      PURE_ONCE_REWRITE_TAC[evaluate_def] >>
      simp[eval_upd_code_eq,eval_upd_code_eta] >>
      rpt gen_tac >>
      PURE_TOP_CASE_TAC >> simp[] >>
      simp[lookup_code_fperm_code] >>
      PURE_TOP_CASE_TAC >> simp[] >>
      PURE_TOP_CASE_TAC >> simp[] >>
      PURE_TOP_CASE_TAC >> simp[] >>
      PURE_TOP_CASE_TAC
      >- (rw[] >> gvs[empty_locals_def]) >>
      simp[] >>
      gvs[] >>
      PURE_TOP_CASE_TAC >>
      gvs[dec_clock_def] >>
      PURE_TOP_CASE_TAC >> simp[] >>
      PURE_TOP_CASE_TAC >>
      rw[] >> gvs[empty_locals_def] >>
      PURE_CASE_TAC >> gvs[] >>
      PURE_CASE_TAC >> gvs[] >>
      PURE_CASE_TAC >> gvs[] >>
      PURE_CASE_TAC >> gvs[] >>
      rw[] >>
      gvs[kvar_defs] >>
      PURE_CASE_TAC >> gvs[] >>
      PURE_TOP_CASE_TAC >> gvs[] >>
      PURE_TOP_CASE_TAC >> gvs[] >>
      PURE_TOP_CASE_TAC >> gvs[set_var_def] >>
      IF_CASES_TAC >> gvs[set_var_def])
  >~ [‘DecCall’]
  >- (rpt gen_tac >> strip_tac >>
      simp[fperm_def] >>
      PURE_ONCE_REWRITE_TAC[evaluate_def] >>
      simp[eval_upd_code_eq,eval_upd_code_eta] >>
      rpt gen_tac >>
      PURE_TOP_CASE_TAC >> simp[] >>
      simp[lookup_code_fperm_code] >>
      PURE_TOP_CASE_TAC >> simp[] >>
      PURE_TOP_CASE_TAC >> simp[] >>
      PURE_TOP_CASE_TAC >> simp[] >>
      PURE_TOP_CASE_TAC
      >- (rw[] >> gvs[empty_locals_def]) >>
      simp[] >>
      gvs[] >>
      PURE_TOP_CASE_TAC >>
      gvs[dec_clock_def] >>
      PURE_TOP_CASE_TAC >> simp[] >>
      PURE_TOP_CASE_TAC >>
      rw[] >> gvs[empty_locals_def,UNCURRY_eq_pair] >>
      gvs[set_var_def])
  >~ [‘Primitive’]
  >- (rw[evaluate_def,fperm_def,AllCaseEqs(),UNCURRY_eq_pair,
         eval_upd_code_eq] >>
      gvs[eval_upd_code_eta] >>
      simp[set_var_def]) >>
  rw[evaluate_def,fperm_def,AllCaseEqs(),UNCURRY_eq_pair,
     eval_upd_code_eq] >>
  res_tac >>
  rw[] >>
  gvs[lookup_kvar_def,AllCaseEqs(),sh_mem_load_def,kvar_defs,
      empty_locals_def,sh_mem_store_def,dec_clock_def]>>
  CASE_TAC>>gvs[]
QED

Theorem evaluate_fperm':
  evaluate(fperm f g p,s with <|code := fperm_code f g s.code; clock := k|>) =
  (λ(x,s'). (x, s' with code := fperm_code f g s'.code)) $ evaluate(p,s with clock := k)
Proof
  pairarg_tac >>
  drule evaluate_fperm >>
  simp[]
QED

Theorem evaluate_decls_fperm:
  ∀s decs s' f g. evaluate_decls s decs = SOME s' ⇒
             evaluate_decls (s with code := fperm_code f g s.code) (fperm_decs f g decs) =
             SOME(s' with code := fperm_code f g s'.code)
Proof
  recInduct evaluate_decls_ind >>
  rw[evaluate_decls_def,fperm_decs_def,AllCaseEqs()]
  >- (PURE_ONCE_REWRITE_TAC[GSYM state_fupdcanon] >>
      PURE_ONCE_REWRITE_TAC[eval_upd_code_eta] >>
      simp[]) >>
  irule EQ_TRANS >>
  first_x_assum $ irule_at $ Pos last >>
  simp[] >>
  rpt (AP_THM_TAC ORELSE AP_TERM_TAC) >>
  rw[fmap_eq_flookup,FLOOKUP_fperm_code',FLOOKUP_UPDATE] >>
  rw[] >>
  gvs[fperm_name_cancel]
QED

Theorem semantics_fperm:
  semantics (s with code := fperm_code f g s.code) (fperm_name f g start) =
  semantics s start
Proof
  SYM_TAC >>
  ‘TailCall (fperm_name f g start) [] = fperm f g $ TailCall start []’
    by(gvs[fperm_def]) >>
  simp[semantics_def,evaluate_fperm'] >>
  simp[ELIM_UNCURRY] >>
  IF_CASES_TAC >> gvs[] >>
  irule option_case_cong >>
  simp[] >>
  AP_TERM_TAC >> rw[FUN_EQ_THM] >> metis_tac[FST,SND,PAIR]
QED

Theorem evaluate_decls_one_fun_last[local]:
  !s. is_function y /\ EVERY (\d. case d of Decl _ _ _ => T | ExnDecl _ _ => T | _ => F) xs ==>
  evaluate_decls s (xs ++ [y]) = evaluate_decls s (y :: xs)
Proof
  Induct_on `xs` >> rw [] >> fs [] >>
  every_case_tac >> fs [] >>
  Cases_on `y` >> fs [is_function_def] >>
  ONCE_REWRITE_TAC [evaluate_decls_append
        |> Q.SPECL [`s`, `[d1; d2]`] |> SIMP_RULE list_ss []] >>
  simp [evaluate_decl_commute] >>
  ONCE_REWRITE_TAC [evaluate_decls_append
        |> Q.SPECL [`s`, `[d1]`] |> SIMP_RULE list_ss []] >>
  simp [] >>
  simp [evaluate_decls_def] >>
  rpt (TOP_CASE_TAC >> fs []) >>
  gvs[AllCaseEqs()] >>
  FULL_SIMP_TAC std_ss [EXISTS_NOT_EVERY] >>
  metis_tac[]
QED

Theorem resort_decls_evaluate:
  ∀s decs. EVERY (\d. is_function d \/ is_decl d ∨ is_exn_decl d) decs ⇒
  evaluate_decls s (resort_decls decs) = evaluate_decls s decs
Proof
  Induct_on `decs` using SNOC_INDUCT >> simp [resort_decls_def] >>
  Cases >> rw[] >>
  fs [is_name_def,is_exn_decl_def,is_decl_def,is_function_def,
      SNOC_APPEND,FILTER_APPEND]
  >- (
    PURE_ONCE_REWRITE_TAC[evaluate_decls_append] >>
    simp[GSYM resort_decls_def])
  >- (
    rename1 ‘Decl s m e’ >>
    ‘∀st. evaluate_decls st ([Decl s m e] ++ FILTER is_function decs) =
          evaluate_decls st (FILTER is_function decs ++ [Decl s m e])
    ’ by(rpt $ pop_assum kall_tac >> strip_tac >>
         Induct_on ‘decs’ using SNOC_INDUCT >>
         gvs[SNOC_APPEND,FILTER_APPEND] >>
         Cases >> gvs[is_function_def] >>
         PURE_ONCE_REWRITE_TAC[GSYM APPEND] >>
         PURE_ONCE_REWRITE_TAC[evaluate_decls_append] >>
         simp[cj 1 evaluate_decls_def] >>
         simp[evaluate_decls_append] >>
         PURE_FULL_CASE_TAC >> simp[] >>
         simp[GSYM evaluate_decls_append] >>
         simp[evaluate_decl_commute]) >>
    PURE_REWRITE_TAC[GSYM APPEND_ASSOC] >>
    ntac 2 $ SIMP_TAC std_ss [Once APPEND_ASSOC] >>
    simp[Once evaluate_decls_append] >>
    simp[GSYM evaluate_decls_append] >>
    PURE_ONCE_REWRITE_TAC[evaluate_decls_append] >>
    gvs[resort_decls_def])
  >- (
    rename1 ‘ExnDecl m s’ >>
    ‘∀st. evaluate_decls st ([ExnDecl m s] ++ (FILTER is_decl decs ++ FILTER is_function decs)) =
          evaluate_decls st (FILTER is_decl decs ++ FILTER is_function decs ++ [ExnDecl m s])
    ’ by(PURE_REWRITE_TAC[APPEND_ASSOC] >>
         rpt $ pop_assum kall_tac >> strip_tac >>
         SIMP_TAC std_ss [Once $ GSYM APPEND_ASSOC] >>
         qmatch_goalsub_abbrev_tac ‘_ ++ a1’ >>
         ‘EVERY (λd. is_decl d ∨ is_function d) a1’
           by(rw[Abbr ‘a1’,EVERY_FILTER]) >>
         last_x_assum kall_tac >>
         Induct_on ‘a1’ using SNOC_INDUCT >>
         gvs[SNOC_APPEND,FILTER_APPEND] >>
         Cases >> gvs[is_function_def,is_decl_def] >>
         PURE_ONCE_REWRITE_TAC[GSYM APPEND] >>
         PURE_ONCE_REWRITE_TAC[evaluate_decls_append] >>
         simp[cj 1 evaluate_decls_def] >>
         simp[evaluate_decls_append] >>
         PURE_FULL_CASE_TAC >> simp[] >>
         simp[GSYM evaluate_decls_append] >>
         strip_tac >>
         gvs[] >>
         simp[evaluate_decls_def] >> every_case_tac >>
         gvs[eval_upd_eshapes_eq
             |> Q.SPEC ‘t with locals := l’
             |> SIMP_RULE (srw_ss()) []
            ] >>
         gvs[]) >>
    PURE_REWRITE_TAC[GSYM APPEND_ASSOC] >>
    SIMP_TAC std_ss [Once APPEND_ASSOC] >>
    PURE_ONCE_REWRITE_TAC[evaluate_decls_append] >>
    FULL_SIMP_TAC std_ss [] >>
    simp[GSYM evaluate_decls_append] >>
    PURE_ONCE_REWRITE_TAC[evaluate_decls_append] >>
    gvs[resort_decls_def])
QED

Theorem resort_decls_evaluate_IMP[local]:
  evaluate_decls s decs = SOME s' ∧
  EVERY (\d. is_function d \/ is_decl d ∨ is_exn_decl d) decs ⇒
  evaluate_decls s (resort_decls decs) = SOME s'
Proof
  simp [resort_decls_evaluate]
QED

Theorem compile_decs_functions_thm:
  ∀ctxt fdecs decls funs exns ctxt'.
    compile_decs ctxt fdecs = (decls,funs,exns,ctxt') ∧
    EVERY (is_function) fdecs ⇒
    (decls = [] ∧ exns = [] ∧ ctxt' = ctxt ∧
     funs =
     MAP (λx. case x of Function fi =>
                          Function $ fi with body := compile ctxt fi.body | _ => ARB)
         fdecs)
Proof
  simp[SF DNF_ss] >> rpt conj_tac >>
  ho_match_mp_tac compile_decs_ind >>
  rw[compile_decs_def] >>
  gvs[UNCURRY_eq_pair,is_function_def]
QED

Theorem compile_decs_decls_thm:
  ∀ctxt fdecs decls funs exns ctxt'.
    compile_decs ctxt fdecs = (decls,funs,exns,ctxt') ∧
    EVERY (λd. ¬is_function d) fdecs ⇒
    funs = []
Proof
  ho_match_mp_tac compile_decs_ind >> rpt conj_tac >>
  rw[compile_decs_def,is_function_def,is_exn_decl_def,UNCURRY_eq_pair] >> gvs[]
QED

Theorem compile_decs_EVERY_is_function:
  ∀ctxt decs decls funs exns ctxt'.
    compile_decs ctxt decs = (decls,funs,exns,ctxt') ⇒
    EVERY is_function funs
Proof
  ho_match_mp_tac compile_decs_ind >> rpt conj_tac >>
  rw[compile_decs_def,is_function_def,is_exn_decl_def,UNCURRY_eq_pair] >> gvs[is_function_def]
QED

Theorem compile_decs_EVERY:
  ∀ctxt decs decls funs exns ctxt'.
  compile_decs ctxt decs = (decls,funs,exns,ctxt') ∧
  EVERY (\d. !fi ctxt. d = Function fi ⇒ P (Function (fi with body := compile ctxt fi.body))) decs
  ⇒
  EVERY P funs
Proof
  ho_match_mp_tac compile_decs_ind >> rpt conj_tac >>
  rw[compile_decs_def,is_function_def,UNCURRY_eq_pair] >> gvs[is_function_def]
QED

Theorem compile_decls_append:
  ∀decs' ctxt decs .
    compile_decs ctxt (decs ++ decs') =
    let (decls,funs,exns,ctxt') = compile_decs ctxt decs;
        (decls',funs',exns',ctxt'') = compile_decs ctxt' decs'
    in
      (decls++decls',funs++funs',exns++exns',ctxt'')
Proof
  strip_tac >>
  recInduct compile_decs_ind >>
  rw[UNCURRY_eq_pair,compile_decs_def,PULL_EXISTS] >>
  fs [is_function_def, is_decl_def] >>
  simp [PAIR_FST_SND_EQ]
QED

Theorem compile_decls_append_IMP[local]:
  compile_decs ctxt (decs ++ decs') = X ⇒
  let (decls,funs,exns,ctxt') = compile_decs ctxt decs;
    (decls',funs',exns',ctxt'') = compile_decs ctxt' decs'
  in (decls++decls',funs++funs',exns++exns',ctxt'') = X
Proof
  rw [] >>
  simp [compile_decls_append] >>
  rpt (pairarg_tac \\ fs [])
QED

Theorem fperm_decs_decls:
  ∀f g xs ys.
    EVERY ($¬ o is_function) xs ⇒
    fperm_decs f g xs = xs
Proof
  recInduct fperm_decs_ind >>
  rw[fperm_decs_def,is_function_def]
QED

Theorem fperm_decs_FILTER_is_function:
  ∀f g decs.
    fperm_decs f g (FILTER is_function decs) =
    FILTER is_function (fperm_decs f g decs)
Proof
  recInduct fperm_decs_ind >>
  rw[fperm_decs_def,is_function_def]
QED

(* TODO: move *)
Theorem functions_FILTER_exn_decl:
  ∀prog. functions (FILTER is_exn_decl prog) = []
Proof
  Induct using functions_ind >> rw[functions_def, is_exn_decl_def]
QED

(* TODO: move *)
Theorem functions_FILTER_is_name:
  ∀prog. functions (FILTER is_name prog) = []
Proof
  Induct using functions_ind >> rw[functions_def, is_name_def]
QED

Theorem resort_decls_preserve_functions:
  ∀code. functions (resort_decls code) = functions code
Proof
  rw[resort_decls_def, functions_append, functions_FILTER', functions_FILTER,
     functions_FILTER_exn_decl, functions_FILTER_is_name]
QED

Theorem compile_decs_preserve_functions:
  ∀code ctxt decs funs exns ctxt'.
    compile_decs ctxt code = (decs, funs, exns, ctxt') ⇒
    MAP FST (functions funs) = MAP FST (functions code)
Proof
  Induct using functions_ind >> fs[compile_decs_def, functions_def]
  >> rpt strip_tac
  >> TRY (pairarg_tac >> gvs[functions_def] >> res_tac >> NO_TAC)
  >> res_tac
QED

Theorem new_main_name_correct:
  MEM (new_main_name code) (MAP FST (functions code)) ⇒ F
Proof
  rw[new_main_name_def,fresh_name_correct]
QED

Theorem mem_stores_addrs_IS_SOME:
  ∀addr' ws memaddrs memory.
    addresses addr' (LENGTH ws) ⊆ memaddrs ⇒
    ∃m. mem_stores addr' ws memaddrs memory = SOME m
Proof
  Induct_on ‘ws’ >>
  rw[addresses_def,mem_stores_def,mem_store_def]
QED

Theorem byte_aligned_bytes_in_word_mul:
  good_dimindex(:'a) ⇒ byte_aligned (bytes_in_word:'a word * x)
Proof
  Cases_on ‘x’ >>
  rw[byte_aligned_def,good_dimindex_def,bytes_in_word_def,word_mul_n2w] >>
  gvs[] >>
  irule MOD_0_aligned >>
  simp[]
QED

Theorem DISJOINT_addresses_lemma:
  (addr1:'a word)+bytes_in_word*n2w offs = addr2 ∧ good_dimindex(:'a) ∧
  w2n(bytes_in_word:'a word)*(offs + offs') < dimword(:'a) ⇒
  DISJOINT (addresses addr1 offs) (addresses addr2 offs')
Proof
  rw[addresses_thm,DISJOINT_ALT] >>
  FULL_SIMP_TAC std_ss [GSYM WORD_ADD_ASSOC, addressTheory.WORD_EQ_ADD_CANCEL] >>
  spose_not_then strip_assume_tac >>
  gvs[good_dimindex_def,bytes_in_word_def,word_add_n2w,word_mul_n2w,LEFT_ADD_DISTRIB] >>
  gvs[dimword_def]
QED

Theorem eval_state_rel_is_wf_shape[local]:
  eval s exp = SOME v /\ state_rel b ctxt s t /\
  FEVERY (\(nm, v). is_wf_shape_v s.structs v) s.locals
  ==>
  is_wf_shape_nil (shape_of v)
Proof
  rw []
  \\ irule is_wf_shape_of_v
  \\ dxrule eval_is_wf_shape_v
  \\ fs [state_rel_def]
  \\ disch_then irule
  \\ rw [FEVERY_ALL_FLOOKUP, PULL_EXISTS]
  \\ simp [GSYM is_wf_shape_v_nil]
  \\ metis_tac []
QED

Theorem evaluate_decls_init_globals_lemma:
  ∀s decls s' decls' funs exns ctxt' ctxt t free_addrs.
    evaluate_decls ^s decls = SOME s' ∧
    EVERY is_decl decls ∧
    compile_decs ctxt decls = (decls',funs,exns,ctxt') ∧
    state_rel F ctxt s t ∧
    free_addrs = addresses (t.top_addr - bytes_in_word*n2w(SUM(MAP size_of_shape(dec_shapes decls))) - (i2w ctxt.globals_size:'a word)) (SUM(MAP size_of_shape(dec_shapes decls))) ∧
    DISJOINT s.memaddrs free_addrs ∧
    free_addrs ⊆ t.memaddrs ∧
    byte_aligned (i2w ctxt.globals_size:'a word) ∧
    s.code = FEMPTY ∧
    (∀v sh addr'. IS_SOME(FLOOKUP s.globals v) ∧ FLOOKUP ctxt.globals v = SOME(sh, addr') ⇒ DISJOINT (addresses (t.top_addr-i2w addr') (size_of_shape sh)) free_addrs) ∧
    w2n(bytes_in_word:'a word) * (SUM (MAP size_of_shape (dec_shapes decls))) < dimword (:α)
    ⇒
    ∃t'. panSem$evaluate (nested_seq decls',t) = (NONE,t') ∧
         state_rel F ctxt' s' t' ∧
         t'.clock = t.clock ∧
         t'.ffi = t.ffi ∧
         t'.locals = t.locals ∧
         byte_aligned (i2w ctxt'.globals_size:'a word)
Proof
  ho_match_mp_tac evaluate_decls_ind >>
  rw[evaluate_decls_def,compile_decs_def,AllCaseEqs(),UNCURRY_eq_pair,
     nested_seq_def,evaluate_def] >>
  gvs[nested_seq_def,evaluate_def,UNCURRY_eq_pair,
      eval_def,wordSemTheory.word_op_def,is_decl_def,dec_shapes_def] >>
  ‘arch_width_bits ctxt.arch_width = dimindex(:'a)’ by fs[state_rel_def] >>
  gvs[GSYM integer_wordTheory.word_i2w_add,integer_wordTheory.i2w_pos,
      GSYM word_mul_n2w,GSYM bytes_in_word_def] >>
  drule $ cj 2 state_rel_empty_locals >>
  disch_then $ qspec_then ‘T’ mp_tac >>
  strip_tac >>
  gvs[empty_locals_def] >>
  gvs[] >>
  drule_all compile_exp_correct >>
  strip_tac >>
  simp[PULL_EXISTS] >>
  drule eval_empty_locals_IMP >>
  strip_tac >>
  simp[] >>
  qmatch_goalsub_abbrev_tac ‘mem_stores a1 a2 a3 a4’ >>
  qspecl_then [‘a1’,‘a2’,‘a3’,‘a4’] mp_tac mem_stores_addrs_IS_SOME >>
  unabbrev_all_tac >>
  impl_tac >-
   (irule SUBSET_TRANS >>
    first_x_assum $ irule_at Any >>
    qpat_x_assum ‘state_rel _ _ _ _’ mp_tac >>
    qpat_x_assum ‘eval (s with locals := _) _ = SOME _’ mp_tac >>
    rpt $ pop_assum kall_tac (* premature?*) >>
    rpt strip_tac >>
    dxrule_then drule eval_state_rel_is_wf_shape >>
    rw[addresses_thm,length_flatten_eq_size_of_shape,SUBSET_DEF,FEVERY_FEMPTY] >>
    qexists_tac ‘SUM(MAP size_of_shape (dec_shapes decls)) + i’ >>
    simp[] >>
    SIMP_TAC std_ss [GSYM WORD_ADD_ASSOC, addressTheory.WORD_EQ_ADD_CANCEL] >>
    gvs[GSYM integer_wordTheory.word_i2w_add,integer_wordTheory.i2w_pos,
        bytes_in_word_def,word_mul_n2w,word_add_n2w,good_dimindex_def,dimword_def,state_rel_def,LEFT_ADD_DISTRIB,WORD_LEFT_ADD_DISTRIB] >>
    gvs[GSYM word_add_n2w,WORD_LEFT_ADD_DISTRIB]) >>
  strip_tac >>
  simp[] >>
  Q.SUBGOAL_THEN ‘t.clock = (t with memory := m).clock’ (PURE_REWRITE_TAC o single)
  >- simp[] >>
  Q.SUBGOAL_THEN ‘t.ffi = (t with memory := m).ffi’ (PURE_REWRITE_TAC o single)
  >- simp[] >>
  Q.SUBGOAL_THEN ‘t.locals = (t with memory := m).locals’ (PURE_REWRITE_TAC o single)
  >- simp[] >>
  first_x_assum irule >>
  first_assum $ irule_at $ Pat ‘compile_decs _ _ = _’ >>
  simp[] >>
  conj_tac
  >- (gvs[state_rel_def,IS_SOME_EXISTS,FLOOKUP_UPDATE] >>
      rw[]
      >- (irule $ iffLR DISJOINT_SYM >>
          irule DISJOINT_addresses_lemma >>
          simp[]) >>
      gvs[PULL_EXISTS] >>
      res_tac >>
      irule DISJOINT_SUBSET >>
      first_assum $ irule_at $ Pos hd >>
      simp[SUBSET_DEF,addresses_thm,SF DNF_ss] >>
      rpt strip_tac >>
      qexists_tac ‘i’ >>
      simp[] >>
      SIMP_TAC std_ss [GSYM WORD_ADD_ASSOC, addressTheory.WORD_EQ_ADD_CANCEL] >>
      gvs[GSYM integer_wordTheory.word_i2w_add,integer_wordTheory.i2w_pos,
          bytes_in_word_def,word_mul_n2w,word_add_n2w,good_dimindex_def,dimword_def,state_rel_def,LEFT_ADD_DISTRIB,WORD_LEFT_ADD_DISTRIB] >>
      gvs[GSYM word_add_n2w,WORD_LEFT_ADD_DISTRIB]) >>
  conj_asm1_tac
  >- (
    simp[GSYM integer_wordTheory.word_i2w_add,integer_wordTheory.i2w_pos,
         GSYM word_mul_n2w,GSYM bytes_in_word_def] >>
    irule byte_aligned_add >> simp[] >>
    irule byte_aligned_bytes_in_word_mul >> gvs[state_rel_def]) >>
  conj_tac
  >- (drule_then irule DISJOINT_SUBSET >>
      qpat_x_assum ‘state_rel _ _ _ _’ mp_tac >>
      rpt $ pop_assum kall_tac >>
      strip_tac >>
      rw[addresses_thm,length_flatten_eq_size_of_shape,SUBSET_DEF] >>
      qexists_tac ‘i’ >>
      simp[] >>
      SIMP_TAC std_ss [GSYM WORD_ADD_ASSOC, addressTheory.WORD_EQ_ADD_CANCEL] >>
      gvs[GSYM integer_wordTheory.word_i2w_add,integer_wordTheory.i2w_pos,
          bytes_in_word_def,word_mul_n2w,word_add_n2w,good_dimindex_def,dimword_def,state_rel_def,LEFT_ADD_DISTRIB,WORD_LEFT_ADD_DISTRIB] >>
      gvs[GSYM word_add_n2w,WORD_LEFT_ADD_DISTRIB]) >>
  conj_tac
  >- (irule SUBSET_TRANS >>
      first_x_assum $ irule_at Any >>
      qpat_x_assum ‘state_rel _ _ _ _’ mp_tac >>
      rpt $ pop_assum kall_tac >>
      strip_tac >>
      rw[addresses_thm,length_flatten_eq_size_of_shape,SUBSET_DEF] >>
      qexists_tac ‘i’ >>
      simp[] >>
      SIMP_TAC std_ss [GSYM WORD_ADD_ASSOC, addressTheory.WORD_EQ_ADD_CANCEL] >>
      gvs[GSYM integer_wordTheory.word_i2w_add,integer_wordTheory.i2w_pos,
          bytes_in_word_def,word_mul_n2w,word_add_n2w,good_dimindex_def,dimword_def,state_rel_def,LEFT_ADD_DISTRIB,WORD_LEFT_ADD_DISTRIB] >>
      gvs[GSYM word_add_n2w,WORD_LEFT_ADD_DISTRIB]) >>
  drule_then drule eval_state_rel_is_wf_shape >>
  rw [FEVERY_FEMPTY] >>
  gvs[state_rel_def] >>
  conj_tac
  >- (rw[FLOOKUP_UPDATE] >> res_tac >> fs[]
      >- (drule $ cj 1 mem_stores_mem_load_back >>
          simp[] >>
          reverse impl_tac
          >- simp[GSYM integer_wordTheory.word_i2w_add,integer_wordTheory.i2w_pos,
                  GSYM word_mul_n2w,GSYM bytes_in_word_def] >>
          drule mem_stores_bounded_length >>
          disch_then drule >>
          impl_tac
          >- (simp[] >>
              irule byte_aligned_add >>
              simp[] >>
              rw[byte_aligned_def] >>
              irule $ SIMP_RULE (srw_ss()) [] $ Q.SPECL [‘p’,‘0w’] aligned_add_sub_cor >>
              simp[aligned_0] >>
              gvs[byte_aligned_def,GSYM integer_wordTheory.word_i2w_add,
                  integer_wordTheory.i2w_pos,GSYM word_mul_n2w,GSYM bytes_in_word_def]) >>
          simp[Once MULT_SYM] >>
          strip_tac >> drule LESS_EQ_LESS_TRANS >>
          disch_then irule >>
          simp[w2n_lt])
      >- (drule_then irule DISJOINT_SUBSET >>
          rw[addresses_thm,length_flatten_eq_size_of_shape,SUBSET_DEF] >>
          qexists_tac ‘i + SUM (MAP size_of_shape (dec_shapes decls))’ >>
          simp[] >>
          SIMP_TAC std_ss [GSYM WORD_ADD_ASSOC, addressTheory.WORD_EQ_ADD_CANCEL] >>
          gvs[GSYM integer_wordTheory.word_i2w_add,integer_wordTheory.i2w_pos,
              bytes_in_word_def,word_mul_n2w,word_add_n2w,good_dimindex_def,dimword_def,state_rel_def,LEFT_ADD_DISTRIB,WORD_LEFT_ADD_DISTRIB] >>
          gvs[GSYM word_add_n2w,WORD_LEFT_ADD_DISTRIB])
      >- (irule EQ_TRANS >>
          irule_at (Pos hd) $ cj 1 mem_stores_load_disjoint >>
          first_assum $ irule_at $ Pos hd >>
          simp[] >>
          gvs[IS_SOME_EXISTS] >> res_tac >>
          drule_then irule DISJOINT_SUBSET >>
          simp[addresses_thm,SUBSET_DEF,SF DNF_ss] >>
          rpt strip_tac >>
          qexists_tac ‘i+SUM (MAP size_of_shape (dec_shapes decls))’ >>
          simp[] >>
          SIMP_TAC std_ss [GSYM WORD_ADD_ASSOC, addressTheory.WORD_EQ_ADD_CANCEL] >>
          gvs[GSYM integer_wordTheory.word_i2w_add,integer_wordTheory.i2w_pos,
              bytes_in_word_def,word_mul_n2w,word_add_n2w,good_dimindex_def,dimword_def,state_rel_def,LEFT_ADD_DISTRIB,WORD_LEFT_ADD_DISTRIB,length_flatten_eq_size_of_shape] >>
          gvs[GSYM word_add_n2w,WORD_LEFT_ADD_DISTRIB])) >>
  conj_tac
  >- (
      simp [FEVERY_FUPDATE, fevery_to_drestrict]
  ) >>
  conj_tac
  >- (rpt strip_tac >>
      irule EQ_SYM >>
      irule mem_stores_lookup >>
      first_assum $ irule_at $ Pos last >>
      rw[addresses_thm] >>
      spose_not_then strip_assume_tac >>
      qpat_x_assum ‘DISJOINT s.memaddrs _’ mp_tac >>
      simp[DISJOINT_ALT] >>
      first_x_assum $ irule_at $ Pos hd >>
      simp[addresses_thm] >>
      gvs[length_flatten_eq_size_of_shape] >>
      qexists_tac ‘i + SUM(MAP size_of_shape(dec_shapes decls))’ >>
      simp[] >>
      SIMP_TAC std_ss [GSYM WORD_ADD_ASSOC, addressTheory.WORD_EQ_ADD_CANCEL] >>
      gvs[GSYM integer_wordTheory.word_i2w_add,integer_wordTheory.i2w_pos,
          bytes_in_word_def,word_mul_n2w,word_add_n2w,good_dimindex_def,dimword_def,state_rel_def,LEFT_ADD_DISTRIB,WORD_LEFT_ADD_DISTRIB] >>
      gvs[GSYM word_add_n2w,WORD_LEFT_ADD_DISTRIB]) >>
  gvs[disjoint_globals_def] >>
  rw[IS_SOME_EXISTS,FLOOKUP_UPDATE]
  >- (gvs[IS_SOME_EXISTS] >>
      res_tac >>
      gvs[] >>
      irule $ iffLR DISJOINT_SYM >>
      drule_then irule DISJOINT_SUBSET >>
      simp[addresses_thm,SUBSET_DEF,SF DNF_ss] >>
      rpt strip_tac >>
      qexists_tac ‘i+SUM (MAP size_of_shape (dec_shapes decls))’ >>
      simp[] >>
      SIMP_TAC std_ss [GSYM WORD_ADD_ASSOC, addressTheory.WORD_EQ_ADD_CANCEL] >>
      gvs[GSYM integer_wordTheory.word_i2w_add,integer_wordTheory.i2w_pos,
          bytes_in_word_def,word_mul_n2w,word_add_n2w,good_dimindex_def,dimword_def,state_rel_def,LEFT_ADD_DISTRIB,WORD_LEFT_ADD_DISTRIB,length_flatten_eq_size_of_shape] >>
      gvs[GSYM word_add_n2w,WORD_LEFT_ADD_DISTRIB])
  >- (gvs[IS_SOME_EXISTS] >>
      res_tac >>
      gvs[] >>
      drule_then irule DISJOINT_SUBSET >>
      simp[addresses_thm,SUBSET_DEF,SF DNF_ss] >>
      rpt strip_tac >>
      qexists_tac ‘i+SUM (MAP size_of_shape (dec_shapes decls))’ >>
      simp[] >>
      SIMP_TAC std_ss [GSYM WORD_ADD_ASSOC, addressTheory.WORD_EQ_ADD_CANCEL] >>
      gvs[GSYM integer_wordTheory.word_i2w_add,integer_wordTheory.i2w_pos,
          bytes_in_word_def,word_mul_n2w,word_add_n2w,good_dimindex_def,dimword_def,state_rel_def,LEFT_ADD_DISTRIB,WORD_LEFT_ADD_DISTRIB,length_flatten_eq_size_of_shape] >>
      gvs[GSYM word_add_n2w,WORD_LEFT_ADD_DISTRIB]) >>
  gvs[IS_SOME_EXISTS] >>
  res_tac
QED

Theorem dec_shapes_append:
  dec_shapes(xs ++ ys) = dec_shapes xs ++ dec_shapes ys
Proof
  Induct_on ‘xs’ using dec_shapes_ind >>
  rw[dec_shapes_def]
QED

Theorem dec_shapes_functions:
  EVERY is_function xs ⇒
  dec_shapes xs = []
Proof
  Induct_on ‘xs’ using dec_shapes_ind >>
  rw[dec_shapes_def,is_function_def]
QED

Theorem dec_shapes_FILTER:
  dec_shapes(FILTER ($¬ o is_function) xs) = dec_shapes xs ∧
  dec_shapes(FILTER (is_name) xs) = [] ∧
  dec_shapes(FILTER (is_decl) xs) = dec_shapes xs ∧
  dec_shapes(FILTER (is_exn_decl) xs) = []
Proof
  rpt conj_tac >>
  Induct_on ‘xs’ using dec_shapes_ind >>
  rw[dec_shapes_def,is_function_def,is_decl_def,is_name_def,is_exn_decl_def]
QED

Theorem dec_shapes_fperm_decs:
  dec_shapes(fperm_decs f g xs) = dec_shapes xs
Proof
  Induct_on ‘xs’ using dec_shapes_ind >>
  rw[dec_shapes_def,fperm_decs_def]
QED

Theorem dec_shapes_resort_decls_def:
  dec_shapes(resort_decls xs) = dec_shapes xs
Proof
  rw[resort_decls_def,dec_shapes_append,dec_shapes_FILTER,dec_shapes_functions,EVERY_FILTER]
QED

Theorem evaluate_decls_functions_wf[local]:
  !s decs. evaluate_decls s decs = SOME s' ∧
  MEM (Function fi) decs ∧
  EVERY (λd. is_function d ∨ is_decl d ∨ is_exn_decl d) decs ==>
  EVERY (is_wf_shape s.structs ∘ SND) fi.params ∧
  is_wf_shape s.structs fi.return
Proof
  recInduct evaluate_decls_ind
  \\ simp [evaluate_decls_def]
  \\ rpt conj_tac \\ rpt (gen_tac ORELSE disch_tac)
  \\ fs [option_case_eq]
QED

Theorem MEM_functions[local]:
  !decs. MEM t (functions decs) ==>
  ?fi. MEM (Function fi) decs /\ t = (fi.name, fi.params, fi.body, fi.return)
Proof
  recInduct functions_ind
  \\ simp [functions_def]
  \\ rw []
  \\ metis_tac []
QED

Theorem evaluate_decls_only_functions_SOME[local]:
  ∀s pan_code.
  EVERY is_function pan_code ∧
  EVERY (\d. !fi. d = Function fi ⇒
    EVERY (is_wf_shape s.structs ∘ SND) fi.params ∧
    is_wf_shape s.structs fi.return) pan_code
  ⇒
  evaluate_decls s pan_code = SOME (s with code := s.code |++ functions pan_code)
Proof
  recInduct evaluate_decls_ind
  \\ simp [evaluate_decls_def, is_function_def, functions_def, FUPDATE_LIST_THM]
  \\ simp[state_component_equality]
QED

Theorem evaluate_decls_only_functions_and_exns_SOME[local]:
  ∀s pan_code.
  EVERY (λd. is_function d ∨ is_exn_decl d) pan_code ∧
  EVERY (\d. !fi. d = Function fi ⇒
    EVERY (is_wf_shape s.structs ∘ SND) fi.params ∧
    is_wf_shape s.structs fi.return) pan_code ∧
  ALL_DISTINCT (MAP FST (exceptions pan_code)) ∧
  EVERY (λ(eid,sh). FLOOKUP s.eshapes eid = NONE) (exceptions pan_code) ∧
  EVERY (is_wf_shape s.structs o SND) (exceptions pan_code)
  ⇒
  evaluate_decls s pan_code = SOME (s with <| code := s.code |++ functions pan_code;
                                              eshapes := s.eshapes |++ exceptions pan_code
                                             |>)
Proof
  recInduct evaluate_decls_ind
  \\ simp [evaluate_decls_def, is_function_def, functions_def, exceptions_def,
           is_exn_decl_def, FUPDATE_LIST_THM]
  \\ simp[state_component_equality]
  \\ rw[]
  \\ first_x_assum $ match_mp_tac o MP_CANON
  \\ rw[]
  \\ qpat_x_assum ‘EVERY (λ(eid,sh). _) _’ mp_tac
  \\ qmatch_goalsub_abbrev_tac ‘a1 ⇒ a2’
  \\ ‘a1 = a2’ suffices_by simp[]
  \\ unabbrev_all_tac
  \\ irule EVERY_CONG
  \\ rw[FLOOKUP_UPDATE,EQ_IMP_THM]
  \\ pairarg_tac
  \\ gvs[MEM_MAP,FORALL_PROD]
  \\ metis_tac[]
QED

Theorem EVERY_fperm_decs[local]:
  !f g decs.
  EVERY (\d. ¬ is_function d ⇒ P d) decs ∧
  EVERY (\d. !fi. d = Function fi ⇒ P (Function (fi with
    <| name := fperm_name f g fi.name; body := fperm f g fi.body |>))) decs
  ⇒
  EVERY P (fperm_decs f g decs)
Proof
  recInduct fperm_decs_ind >>
  simp [fperm_decs_def, is_function_def]
QED

Theorem compile_decs_exns_are_exns:
  ∀ctxt code decls funs exns ctxt'.
  compile_decs ctxt code = (decls,funs,exns,ctxt') ⇒
  exns = FILTER is_exn_decl code
Proof
  recInduct compile_decs_ind >>
  rw[compile_decs_def,is_exn_decl_def,UNCURRY_EQ] >>
  gvs[]
QED

Theorem compile_top_shape_wf[local]:
  evaluate_decls s code = SOME s' ∧
  EVERY (\d. is_function d ∨ is_decl d ∨ is_exn_decl d) code ⇒
  EVERY (\d. !fi. d = Function fi ⇒
        EVERY (is_wf_shape s.structs ∘ SND) fi.params ∧
        is_wf_shape s.structs fi.return)
    (compile_top aw code start)
Proof
  rw [compile_top_def] >>
  every_case_tac >> simp [] >>
  rpt (pairarg_tac >> fs []) >>
  simp [is_wf_shape_def, is_function_def] >>
  conj_tac >- (
    drule compile_decs_exns_are_exns >>
    gvs[] >>
    strip_tac >>
    rpt $ pop_assum kall_tac >>
    rw[EVERY_FILTER,oneline is_exn_decl_def,EVERY_MEM] >>
    PURE_FULL_CASE_TAC >> gvs[]
  ) >>
  conj_tac >- (
    dxrule ALOOKUP_MEM >>
    rw [] >>
    dxrule MEM_functions >>
    rw [] >>
    drule_then drule evaluate_decls_functions_wf >>
    simp []
  )
  >>
  drule_then irule compile_decs_EVERY >>
  irule EVERY_fperm_decs >>
  simp [resort_decls_def, EVERY_FILTER] >>
  ONCE_REWRITE_TAC [EVERY_MEM] >>
  rw [] >> fs [is_function_def] >>
  imp_res_tac evaluate_decls_functions_wf
QED

Theorem compile_top_shape_wf_nil[local]:
  evaluate_decls s code = SOME s' ∧
  s.structs = [] ∧
  EVERY (\d. is_function d ∨ is_decl d ∨ is_exn_decl d) code ⇒
  EVERY (\d. !fi. d = Function fi ⇒
        EVERY (is_wf_shape_nil ∘ SND) fi.params ∧
        is_wf_shape_nil fi.return)
    (compile_top aw code start)
Proof
  metis_tac [compile_top_shape_wf]
QED

Theorem exceptions_append:
  ∀ds ds'.
    exceptions(ds ++ ds') = exceptions ds ++ exceptions ds'
Proof
  recInduct exceptions_ind >>
  rw[exceptions_def]
QED

Theorem exceptions_FILTER_is_function:
  exceptions(FILTER is_function decs) = [] ∧
  exceptions(FILTER ($¬ o is_function) decs) = exceptions decs ∧
  exceptions(FILTER (is_exn_decl) decs) = exceptions decs ∧
  exceptions(FILTER (is_name) decs) = [] ∧
  exceptions(FILTER (is_decl) decs) = []
Proof
  conj_tac >>
  Induct_on ‘decs’ using exceptions_ind >>
  rw[exceptions_def,is_function_def,is_exn_decl_def,is_name_def,is_decl_def]
QED

Theorem not_is_function:
  (is_name x ⇒ ¬is_function x) ∧
  (is_decl x ⇒ ¬is_function x) ∧
  (is_exn_decl x ⇒ ¬is_function x)
Proof
  Cases_on ‘x’ >> EVAL_TAC
QED

Theorem decl_distinct:
  (is_decl x ∧ is_name x ⇔ F) ∧
  (is_decl x ∧ is_function x ⇔ F) ∧
  (is_decl x ∧ is_exn_decl x ⇔ F)
Proof
  Cases_on ‘x’ >> EVAL_TAC
QED

Theorem evaluate_decls_compile_top:
  evaluate_decls s decs = SOME s' ∧
  ALOOKUP (functions decs) start = SOME (args,body,rshape) ∧
  EVERY (\d. is_function d ∨ is_decl d ∨ is_exn_decl d) decs ∧
  compile_decs <| globals := FEMPTY; globals_size := 0; arch_width := aw;
              max_globals_size := &(arch_bytes aw) * &(SUM(MAP size_of_shape(dec_shapes decs))) |> (fperm_decs start (new_main_name decs) (resort_decls decs)) = (ndecls,nfuns,nexns,nctxt)
  ⇒
  evaluate_decls s (compile_top aw decs start) =
  SOME
  (s with
     <| code :=
   s.code |+
    (start,args,
     Seq (nested_seq ndecls)
         (TailCall (new_main_name decs) (MAP (Var Local ∘ FST) args)),rshape) |++
    MAP (λ(x,y,z,t). (x,y,compile nctxt z,t))
    (functions (fperm_decs start (new_main_name decs) decs));
        eshapes := s.eshapes |++ exceptions nexns
      |>)
Proof
  rw [] >>
  drule_all compile_top_shape_wf >>
  disch_then (qspecl_then [`start`, `aw`] mp_tac) >>
  rw[compile_top_def, UNCURRY_eq_pair] >>
  imp_res_tac resort_decls_evaluate_IMP >>
  pairarg_tac >>
  simp[] >>
  gvs[resort_decls_def, is_wf_shape_def] >>
  gvs[dec_shapes_functions,dec_shapes_append,fperm_decs_append,fperm_decs_FILTER_is_function,EVERY_FILTER,fperm_decs_decls, dec_shapes_FILTER,not_is_function] >>
  qpat_x_assum ‘compile_decs <|globals := _; globals_size := _; max_globals_size := _; arch_width := _|> _ = _’ assume_tac >>
  imp_res_tac compile_decs_EVERY_is_function >>
  gvs[] >>
  simp[evaluate_decls_append] >>
  ‘EVERY is_exn_decl exns’
    by (drule compile_decs_exns_are_exns >> rw[] >>
        rw[EVERY_FILTER]) >>
  DEP_ONCE_REWRITE_TAC[exns_wf_evaluate_decls] >>
  conj_tac
  >- (simp[] >>
      drule evaluate_decls_exns_wf >>
      drule compile_decs_exns_are_exns >>
      rpt strip_tac >>
      gvs[exceptions_append,exceptions_FILTER_is_function]) >>
  simp[evaluate_decls_def,is_wf_shape_def] >>
  simp [evaluate_decls_only_functions_SOME] >>
  simp[state_component_equality] >>
  gvs[evaluate_decls_append,AllCaseEqs()] >>
  dxrule compile_decls_append_IMP >>
  simp [EVERY_FILTER_IMP] >>
  rpt (pairarg_tac >> fs []) >>
  rw [] >>
  dxrule compile_decs_functions_thm >> simp [EVERY_FILTER] >>
  rw [] >>
  gvs[fperm_decs_FILTER_is_function] >>
  drule compile_decs_decls_thm >>
  simp[EVERY_FILTER,not_is_function] >>
  disch_then $ gvs o single >>
  qmatch_goalsub_abbrev_tac ‘functions (MAP f1 (FILTER is_function a1))’ >>
  ‘functions (MAP f1 (FILTER is_function a1)) =
   MAP (λ(x,y,z,t). (x,y,compile ctxt z,t)) (functions a1)’
    by(qunabbrev_tac ‘f1’ >>
       rpt $ pop_assum kall_tac >>
       Induct_on ‘a1’ using functions_ind >> gvs[functions_def,is_function_def]) >>
  pop_assum SUBST_ALL_TAC >>
  unabbrev_all_tac >>
  simp[]
QED

Theorem compile_top_only_functions_or_exns:
  EVERY (λd. is_function d ∨ is_exn_decl d) (compile_top aw code start)
Proof
  rw[compile_top_def] >>
  PURE_TOP_CASE_TAC >> gvs[] >>
  PURE_TOP_CASE_TAC >> gvs[] >>
  PURE_TOP_CASE_TAC >> gvs[] >>
  pairarg_tac >>
  rw[is_function_def,is_exn_decl_def] >>
  imp_res_tac compile_decs_EVERY_is_function
  >- (imp_res_tac compile_decs_exns_are_exns >>
      gvs[] >>
      rpt $ pop_assum kall_tac >>
      rw[EVERY_FILTER,oneline is_exn_decl_def,EVERY_MEM] >>
      PURE_FULL_CASE_TAC >> gvs[]) >>
  irule EVERY_MONOTONIC >>
  first_x_assum $ irule_at $ Pos last >>
  rw[]
QED

Theorem evaluate_two[local]:
  panSem$evaluate(p,t with clock := k) = (res,st) ∧
  evaluate(p,t with clock := k') = (res',st') ∧ res ≠ SOME TimeOut ∧ res' ≠ SOME TimeOut
  ⇒
  res = res' ∧ st.ffi = st'.ffi
Proof
  strip_tac >>
  Cases_on ‘k ≤ k'’
  >- (imp_res_tac LESS_EQ_ADD_EXISTS >>
      gvs[] >>
      rename1 ‘_ + kk’ >>
      qpat_x_assum ‘evaluate _ = _’ mp_tac >>
      drule evaluate_add_clock_eq >>
      simp[] >>
      disch_then $ qspec_then ‘kk’ mp_tac >>
      rw[] >> rw[]) >>
  gvs[NOT_LESS_EQUAL] >>
  imp_res_tac LESS_ADD >>
  gvs[] >>
  rename1 ‘_ + kk’ >>
  drule evaluate_add_clock_eq >>
  simp[] >>
  disch_then $ qspec_then ‘kk’ mp_tac >>
  rw[] >> rw[]
QED

Theorem num_cases_lemma[local]:
  $!P ⇒ P 0 ∧ ∀x. P(SUC x)
Proof
  rw[FORALL_DEF]
QED

Theorem LUB_IMAGE_SUC[local]:
  (∀x. LPREFIX (f x) (f(SUC x))) ⇒
  LUB(IMAGE f (𝕌(:num))) = LUB(IMAGE (f o SUC) (𝕌(:num)))
Proof
  strip_tac >> irule IMP_build_lprefix_lub_EQ >>
  conj_tac
  >- (rw[lprefix_chain_def] >>
      Cases_on ‘x ≤ x'’
      >- (disj1_tac >>
          dxrule LESS_EQ_ADD_EXISTS >>
          strip_tac >> gvs[] >>
          rename1 ‘pp + _’ >>
          Induct_on ‘pp’ >>
          gvs[GSYM ADD_SUC] >>
          metis_tac[LPREFIX_TRANS]) >>
      disj2_tac >>
      gvs[NOT_LESS_EQUAL] >>
      dxrule LESS_ADD >>
      strip_tac >> gvs[] >>
      rename1 ‘pp + _’ >>
      Induct_on ‘pp’ >>
      gvs[GSYM ADD_SUC] >>
      metis_tac[LPREFIX_TRANS]) >>
  conj_tac
  >- (rw[lprefix_chain_def] >>
      Cases_on ‘x ≤ x'’
      >- (disj1_tac >>
          dxrule LESS_EQ_ADD_EXISTS >>
          strip_tac >> gvs[] >>
          rename1 ‘pp + _’ >>
          Induct_on ‘pp’ >>
          gvs[GSYM ADD_SUC] >>
          metis_tac[LPREFIX_TRANS]) >>
      disj2_tac >>
      gvs[NOT_LESS_EQUAL] >>
      dxrule LESS_ADD >>
      strip_tac >> gvs[] >>
      rename1 ‘pp + _’ >>
      Induct_on ‘pp’ >>
      gvs[GSYM ADD_SUC] >>
      metis_tac[LPREFIX_TRANS]
     ) >>
  rw[lprefix_rel_def,PULL_EXISTS]
  >- metis_tac[] >>
  first_x_assum $ qspec_then ‘SUC x’ mp_tac >>
  metis_tac[]
QED

(* TODO: move? *)
Theorem semantics_init_call:
  FLOOKUP s.code start = SOME ([],Seq body (TailCall start' []),rshape) ∧
  FLOOKUP s.code start' = SOME (args', body', rshape) ∧
  (∀k. evaluate (body,s with <| locals := FEMPTY; clock := k|>) =
       (NONE,s' with clock := k)) ∧
  s'.ffi.io_events = s.ffi.io_events
  ⇒
  semantics s start = semantics s' start'
Proof
  rw[semantics_def] >>
  ‘s'.code = s.code’
    by (first_x_assum $ qspec_then ‘ARB’ assume_tac >>
        drule evaluate_invariants >> simp[]) >>
  qabbrev_tac ‘a1 = TailCall start' []’ >>
  gvs[evaluate_def,lookup_code_def]
  >- (Cases_on ‘k’ >> gvs[FUPDATE_LIST_THM,dec_clock_def] >>
      last_assum $ qspec_then ‘n’ strip_assume_tac >>
      every_case_tac >> gvs[some_def]
      >- (res_tac >> fs[])
      >> gvs[Abbr `a1`, evaluate_def, AllCaseEqs(), lookup_code_def])
  >- (
      gvs[Abbr ‘a1’,lookup_code_def,evaluate_def,some_def,AllCaseEqs(),PULL_EXISTS] >>
      Q.REFINE_EXISTS_TAC ‘SUC _’ >>
      gvs[UNCURRY_eq_pair,PULL_EXISTS,FUPDATE_LIST_THM,dec_clock_def] >>
(*
      Cases_on ‘FLOOKUP s.code start'’ >> gvs[]
      >- (last_x_assum $ qspec_then ‘1’ mp_tac >> gvs[]) >>
      PURE_CASE_TAC >> gvs[] >>
      reverse $ rw[] >> gvs[]
      >- (last_x_assum $ qspec_then ‘1’ mp_tac >> gvs[]) >>
*)
      Cases_on ‘k’ >> gvs[] >>
      Q.REFINE_EXISTS_TAC ‘SUC _’ >>
      gvs[] >>
      qexists_tac ‘n’ >>
      rpt(PURE_FULL_CASE_TAC >> gvs[]) >>
      last_x_assum $ qspec_then `n+2` mp_tac >> gvs[]
  ) >>
  gvs[dec_clock_def,FUPDATE_LIST_THM] >>
  DEEP_INTRO_TAC some_intro >>
  conj_tac
  >- (rw[CaseEq "bool"] >> gvs[] >>
      DEEP_INTRO_TAC some_intro >> rw[AllCaseEqs()] >>
      gvs[AllCaseEqs()]
      >- (dxrule_then dxrule evaluate_two >>
          impl_tac >- (spose_not_then strip_assume_tac >> gvs[]) >>
          rw[empty_locals_def] >>
          gvs[])
      >- (dxrule_then dxrule evaluate_two >>
          impl_tac >- (spose_not_then strip_assume_tac >> gvs[]) >>
          rw[empty_locals_def] >>
          gvs[]) >>
      first_assum $ irule_at $ Pos hd >>
      simp[]) >>
  rw[] >>
  dxrule num_cases_lemma >>
  rw[] >>
  dep_rewrite.DEP_ONCE_REWRITE_TAC [LUB_IMAGE_SUC] >>
  conj_tac
  >- (rw[empty_locals_def]
      >- (TOP_CASE_TAC >>
          drule evaluate_io_events_mono >>
          simp[] >>
          strip_tac >>
          simp[LPREFIX_def,from_toList] >>
          rpt(PURE_TOP_CASE_TAC >> gvs[])) >>
      TOP_CASE_TAC >>
      qspecl_then [‘a1’,‘s' with clock := k-1’,‘1’] mp_tac evaluate_add_clock_io_events_mono >>
      simp[LPREFIX_def,from_toList] >>
      rpt(PURE_TOP_CASE_TAC >> gvs[])) >>
  simp[o_DEF] >>
  DEEP_INTRO_TAC some_intro >>
  conj_tac
  >- (rw[PULL_EXISTS] >>
      first_x_assum $ qspec_then ‘k’ mp_tac >>
      rw[] >>
      rpt(PURE_TOP_CASE_TAC >> gvs[]) >>
      `shape_of v = rshape` by (
        gvs[Abbr `a1`, evaluate_def, AllCaseEqs(), lookup_code_def]
      ) >> fs[]) >>
  rpt strip_tac >>
  simp[] >>
  AP_TERM_TAC >>
  AP_THM_TAC >>
  AP_TERM_TAC >>
  rw[FUN_EQ_THM] >>
  rpt(PURE_TOP_CASE_TAC >> gvs[empty_locals_def])
QED

Theorem semantics_init_call':
  FLOOKUP s.code start = SOME ([],Seq body (TailCall start' []), rshape) ∧
  FLOOKUP s.code start' = SOME (args', body', rshape) ∧
  evaluate (body,s with locals := FEMPTY) = (NONE,s') ∧
  s'.clock = s.clock ∧
  s'.ffi.io_events = s.ffi.io_events
  ⇒
  semantics s start = semantics s' start'
Proof
  rpt strip_tac >>
  irule semantics_init_call >>
  simp[] >>
  strip_tac >>
  qspecl_then [‘body’,‘s with locals := FEMPTY’,‘NONE’,‘s' with clock := 0’,‘s.clock’] mp_tac evaluate_clock_sub >>
  simp[] >>
  impl_tac >- simp[state_component_equality] >>
  strip_tac >>
  drule evaluate_add_clock_eq >>
  simp[]
QED

Theorem compile_decs_FILTER_decs:
  ∀ctxt code decls funs exns ctxt'.
    compile_decs ctxt code = (decls,funs,exns,ctxt') ⇒
    compile_decs ctxt (FILTER (is_decl) code) = (decls,[],[],ctxt')
Proof
  recInduct compile_decs_ind >>
  rw[compile_decs_def,UNCURRY_eq_pair,is_function_def,is_decl_def] >>
  rw[ELIM_UNCURRY]
QED

Theorem FILTER_decs_fperm_decs:
  ∀f g code.
    FILTER ($¬ ∘ is_function) (fperm_decs f g code) =
    FILTER ($¬ ∘ is_function) code
Proof
  recInduct fperm_decs_ind >>
  rw[fperm_decs_def,is_function_def]
QED

Theorem ALOOKUP_MAP3[local]:
  ALOOKUP (MAP (λ(x,y,z). (x,y,f z)) al) = OPTION_MAP (I ## f) ∘ ALOOKUP al
Proof
  rw[FUN_EQ_THM] >>
  Induct_on ‘al’
  >- rw[ALOOKUP_def] >>
  Cases >> rw[ALOOKUP_def] >>
  pairarg_tac >> gvs[]
QED

Theorem ALOOKUP_MAP4[local]:
  ALOOKUP (MAP (λ(x,y,z,t). (x,y,f z,t)) al) = OPTION_MAP (I ## (f ## I)) ∘ ALOOKUP al
Proof
  rw[FUN_EQ_THM] >>
  Induct_on ‘al’
  >- rw[ALOOKUP_def] >>
  Cases >> rw[ALOOKUP_def] >>
  pairarg_tac >> gvs[]
QED

(* TODO: move? *)
Theorem semantics_empty_locals:
  semantics t start = semantics (t with locals := FEMPTY) start
Proof
  simp[semantics_def] >>
  irule $ TypeBase.case_cong_of ``:bool`` >>
  conj_tac
  >- (AP_TERM_TAC >>
      rw[FUN_EQ_THM,EQ_IMP_THM] >>
      gvs[AllCaseEqs(),evaluate_def] >>
      rpt(PURE_FULL_CASE_TAC >> gvs[dec_clock_def])) >>
  simp[] >>
  strip_tac >>
  irule option_case_cong >> simp[] >>
  conj_tac
  >- (rpt(AP_TERM_TAC >> rw[FUN_EQ_THM]) >>
      AP_THM_TAC >>
      AP_TERM_TAC >>
      AP_THM_TAC >>
      AP_TERM_TAC >>
      gvs[evaluate_def] >>
      rpt(PURE_FULL_CASE_TAC >> gvs[dec_clock_def,empty_locals_def])) >>
  rpt strip_tac >>
  AP_TERM_TAC >> AP_THM_TAC >> AP_TERM_TAC >>
  rw[FUN_EQ_THM] >>
  AP_TERM_TAC >> AP_TERM_TAC >> AP_TERM_TAC >>
  gvs[evaluate_def] >>
  rpt(PURE_FULL_CASE_TAC >> gvs[dec_clock_def,empty_locals_def])
QED

Theorem state_rel_imp_semantics:
    state_rel T ctxt s t ∧ semantics s start <> Fail ==>
    semantics t start = semantics s start
Proof
  rpt strip_tac >>
  gvs[semantics_def] >>
  IF_CASES_TAC
  >- (gvs[AllCaseEqs()] >>
      last_x_assum $ qspec_then ‘k’ mp_tac >> gvs[] >>
      TOP_CASE_TAC >>
      gvs[FST_EQ_EQUIV] >>
      drule_at (Pat ‘evaluate _ = _’) compile_correct >>
      simp[] >>
      disch_then $ qspecl_then [‘ctxt’,‘t with clock := k’] mp_tac >>
      gvs[state_rel_def] >>
      strip_tac >>
      PURE_TOP_CASE_TAC >> gvs[compile_def]) >>
  gvs[] >>
  irule EQ_SYM >>
  DEEP_INTRO_TAC some_intro >>
  conj_tac
  >- (rw[] >>
      gvs[CaseEq "bool"] >>
      rename1 ‘evaluate _ = (res,st)’ >>
      Cases_on ‘res = SOME Error’ >> gvs[] >>
      drule_at (Pat ‘evaluate _ = _’) compile_correct >>
      simp[] >>
      disch_then $ qspecl_then [‘ctxt’,‘t with clock := k’] mp_tac >>
      gvs[state_rel_def] >>
      strip_tac >>
      DEEP_INTRO_TAC some_intro >>
      conj_tac
      >- (rw[] >>
          gvs[compile_def] >>
          dxrule_then dxrule evaluate_two >>
          rpt(PURE_FULL_CASE_TAC >> gvs[])) >>
      rw[] >>
      gvs[compile_def] >>
      first_x_assum $ irule_at $ Pos hd >>
      rpt(PURE_FULL_CASE_TAC >> gvs[])) >>
  rw[] >> gvs[CaseEq "bool"] >>
  DEEP_INTRO_TAC some_intro >>
  conj_tac
  >- (rw[] >>
      Cases_on ‘evaluate (TailCall start [],s with clock := k)’ >>
      rename1 ‘_ = (res,st)’ >>
      ‘res = SOME TimeOut’
        by(first_x_assum drule >> strip_tac >>
           first_x_assum $ qspec_then ‘k’ strip_assume_tac >>
           rpt(PURE_FULL_CASE_TAC >> gvs[])) >>
      gvs[] >>
      drule_at (Pat ‘evaluate _ = _’) compile_correct >>
      disch_then $ qspecl_then [‘ctxt’,‘t with clock := k’] mp_tac >>
      impl_tac >- gvs[state_rel_def] >>
      strip_tac >>
      gvs[compile_def]) >>
  rw[] >>
  AP_TERM_TAC >>
  AP_THM_TAC >>
  AP_TERM_TAC >>
  rw[FUN_EQ_THM] >>
  Cases_on ‘evaluate (TailCall start [],s with clock := k)’ >>
  rename1 ‘_ = (res,st)’ >>
  ‘res = SOME TimeOut’
    by(first_x_assum drule >> strip_tac >>
       rpt $ (first_x_assum $ qspec_then ‘k’ mp_tac) >>
       rpt(PURE_FULL_CASE_TAC >> gvs[])) >>
  gvs[] >>
  drule_at (Pat ‘evaluate _ = _’) compile_correct >>
  disch_then $ qspecl_then [‘ctxt’,‘t with clock := k’] mp_tac >>
  impl_tac >- gvs[state_rel_def] >>
  strip_tac >>
  gvs[compile_def] >>
  gvs[state_rel_def]
QED

Theorem functions_filter_nil[local]:
  !decls. functions (FILTER ($¬ ∘ is_function) decls) = []
Proof
  ONCE_REWRITE_TAC [GSYM functions_FILTER]
  \\ simp [FILTER_FILTER, functions_def]
QED

Theorem exceptions_compile_top:
  ALOOKUP (functions code) start = SOME x ⇒
  exceptions(compile_top aw code start) = exceptions code
Proof
  rw[compile_top_def] >>
  PURE_TOP_CASE_TAC >> simp[] >>
  PURE_TOP_CASE_TAC >> simp[] >>
  pairarg_tac >>
  drule compile_decs_EVERY_is_function >>
  drule compile_decs_exns_are_exns >>
  rw[] >>
  rw[exceptions_FILTER_is_function,resort_decls_def,fperm_decs_append,
     fperm_decs_FILTER_is_function,exceptions_append,exceptions_def] >>
  simp[fperm_decs_decls,EVERY_FILTER,not_is_function] >>
  simp[exceptions_FILTER_is_function] >>
  pop_assum mp_tac >>
  rpt $ pop_assum kall_tac >>
  Induct_on ‘funs’ using exceptions_ind >>
  rw[is_function_def,exceptions_def]
QED

Theorem map_pick_up_first[local]:
  MAP FST (MAP (\(x,y,z,t). (f1 x, f2 y, f3 z, f4 t)) l) = MAP f1 (MAP FST l)
Proof
  Induct_on `l` >> fs[]
  >> rpt strip_tac
  >> PairCases_on `h` >> fs[]
QED

Theorem tuple_4_o[local]:
  (\(x,y,z,t). (f1 x, f2 y, f3 z, f4 t)) o (\(x,y,z,t). (g1 x, g2 y, g3 z, g4 t)) = (\(x,y,z,t). f1 (g1 x), f2 (g2 y), f3 (g3 z), f4 (g4 t))
Proof
  rw[FUN_EQ_THM]
  >> PairCases_on `x` >> fs[]
QED

Theorem compile_top_semantics_decls:
  arch_width_bits aw = dimindex(:'a) ∧
  ALL_DISTINCT (MAP FST (functions code)) ∧
  t = s with <| top_addr := s.top_addr + mgs:'a word;
                memaddrs := (s.memaddrs ∪ free_addrs);
                memory   := tmem;
                locals   := tlocals
             |> ∧
  s.code = FEMPTY ∧
  s.globals = FEMPTY ∧
  byte_aligned s.top_addr ∧
  good_dimindex(:'a) ∧
  mgs = bytes_in_word*n2w(SUM(MAP size_of_shape(dec_shapes code))) ∧
  free_addrs = addresses (s.top_addr) (SUM(MAP size_of_shape(dec_shapes code))) ∧
  DISJOINT s.memaddrs free_addrs ∧
  (∀addr'. addr' ∈ s.memaddrs ⇒ s.memory addr' = tmem addr') ∧
  s.top_addr + mgs ∉ s.memaddrs ∧
  w2n(bytes_in_word:'a word)*SUM(MAP size_of_shape(dec_shapes code)) < dimword(:'a) ∧
  EVERY (\d. is_function d ∨ is_decl d ∨ is_exn_decl d) code ∧
  semantics_decls s start code <> Fail ==>
  semantics_decls s start code =
  semantics_decls t start (compile_top aw code start)
Proof
  rpt strip_tac >>
  drule semantics_decls_has_main' >> strip_tac >>
  gvs[FLOOKUP_FUPDATE_LIST,CaseEq"option",
      alookup_distinct_reverse] >>
  gvs[semantics_decls_def, decs_stcnames_only_functions, compile_top_only_functions_or_exns] >>
  DEP_REWRITE_TAC[decs_stcnames_only_functions] >>
  conj_tac
  >- (irule EVERY_MONOTONIC >>
      irule_at Any compile_top_only_functions_or_exns >>
      rw[] >> rw[]) >>
  PURE_TOP_CASE_TAC >> gvs[] >>
  drule compile_top_shape_wf >>
  rw [] >>
  drule evaluate_decls_compile_top >>
  disch_then drule >>
  disch_then (qspec_then ‘aw’ mp_tac o CONV_RULE (RESORT_FORALL_CONV rev)) >>
  qmatch_goalsub_abbrev_tac ‘a1 = (_,_,_,_)’ >>
  PairCases_on ‘a1’ >>
  gvs[markerTheory.Abbrev_def] >>
  pop_assum $ assume_tac o GSYM >>
  gvs[] >>
  strip_tac >>
  DEP_PURE_REWRITE_TAC[evaluate_decls_only_functions_and_exns_SOME] >>
  conj_tac
  >- (gvs[compile_top_only_functions_or_exns, compile_top_shape_wf,
          decs_stcnames_only_functions2, compile_top_shape_wf_nil, SF SFY_ss] >>
      gvs[exceptions_compile_top] >>
      imp_res_tac evaluate_decls_exns_wf >>
      gvs[]) >>
  (* this needs to rewrite the goal to a semantics equality *)
  simp[] >>
  pop_assum mp_tac >>
  rw[state_component_equality] >>
  qpat_x_assum ‘evaluate_decls _ _ = _’ mp_tac >>
  simp[Once $ GSYM resort_decls_evaluate] >>
  rw[resort_decls_def,evaluate_decls_append,AllCaseEqs()] >>
  dxrule_at Any evaluate_decls_only_funs_and_exn_decls >>
  simp[compile_top_only_functions_or_exns] >>
  simp [EVERY_FILTER, functions_FILTER,state_component_equality] >>
  disch_then $ assume_tac o GSYM >>
  gvs[] >>
  ‘ALOOKUP (REVERSE
            (MAP (λ(x,y,z,t). (x,y,compile a13 z,t))
                 (functions
                  (fperm_decs start (new_main_name code)
                              code)))) start = NONE’
    by(
       rw[ALOOKUP_NONE,MEM_MAP,functions_fperm_decs,MEM_FILTER,UNCURRY_eq_pair,SF DNF_ss] >>
       gvs[fperm_name_def,AllCaseEqs()] >>
       metis_tac[MEM_MAP, new_main_name_correct, mem_exists_set, MONO_NOT_EQ]
    ) >>
  irule EQ_TRANS >>
  irule_at (Pos last) EQ_SYM >>
  irule_at (Pos hd) semantics_init_call' >>
  simp[FLOOKUP_UPDATE,FLOOKUP_FUPDATE_LIST] >>
  qmatch_goalsub_abbrev_tac ‘(nested_seq _, aa)’ >>
  gvs[GSYM resort_decls_evaluate] >>
  qpat_x_assum ‘evaluate_decls _ _ = _’ assume_tac >>
  gvs[resort_decls_def,evaluate_decls_append,AllCaseEqs(),
      evaluate_decls_names,EVERY_FILTER,
      fperm_decs_append,
      fperm_decs_decls,
      cj 1 not_is_function,
      cj 3 not_is_function,
      fperm_decs_FILTER_is_function
     ] >>
  dxrule_at (Pos last) evaluate_decls_only_functions >>
  rw[EVERY_FILTER] >>
  gvs[functions_FILTER] >>
  ntac 1 $ pop_assum mp_tac >>
  dxrule_at (Pos last) evaluate_decls_only_exn_decls >>
  rw[EVERY_FILTER] >>
  gvs[exceptions_FILTER_is_function] >>
  drule evaluate_decls_init_globals_lemma >>
  simp[EVERY_FILTER] >>
  disch_then $ mp_tac o CONV_RULE(RESORT_FORALL_CONV rev) >>
  disch_then $ qspec_then ‘aa’ mp_tac >>
  qunabbrev_tac ‘aa’ >>
  simp[dec_shapes_FILTER] >>
  drule compile_decs_FILTER_decs >>
  simp[FILTER_APPEND,FILTER_IDEM,fperm_decs_decls,not_is_function,EVERY_FILTER] >>
  simp[FILTER_FILTER,decl_distinct] >>
  strip_tac >>
  disch_then drule >>
  simp[dec_shapes_fperm_decs,dec_shapes_resort_decls_def] >>
  impl_tac
  >- (
    simp[integer_wordTheory.i2w_0,byte_aligned_def,aligned_0] >>
    simp[state_rel_def,disjoint_globals_def,FEVERY_FEMPTY,
         integer_wordTheory.i2w_pos,GSYM word_mul_n2w,GSYM bytes_in_word_def] >>
    conj_tac
    >- (
      imp_res_tac compile_decs_exns_are_exns >>
      gvs[exceptions_FILTER_is_function,exceptions_append,
          fperm_decs_decls,not_is_function,EVERY_FILTER]) >>
    reverse conj_tac
    >- (
      irule byte_aligned_add >> simp[] >>
      irule byte_aligned_bytes_in_word_mul >> simp[]) >>
    simp[addresses_thm] >>
    gvs[good_dimindex_def,bytes_in_word_def,word_mul_n2w,dimword_def] >>
    intLib.COOPER_TAC) >>
  strip_tac >>
  simp[]
  >> simp[GSYM PULL_EXISTS]
  >> conj_tac
  >- (
    qpat_x_assum `ALOOKUP (REVERSE _) _ = _` mp_tac
    >> DEP_REWRITE_TAC [alookup_distinct_reverse]
    >> conj_tac
    >- fs[map_pick_up_first, ALL_DISTINCT_fperm_decs]
    >> simp[ALOOKUP_NONE, MEM_MAP, MEM_FILTER, UNCURRY_eq_pair, SF DNF_ss, fperm_name_def, AllCaseEqs()]
    >> disch_tac
    >> disj2_tac
    >> irule_at Any ALOOKUP_ALL_DISTINCT_MEM
    >> simp [GSYM PULL_EXISTS]
    >> conj_tac
    >- fs[map_pick_up_first, ALL_DISTINCT_fperm_decs]
    >> fs[UNCURRY_eq_pair, MEM_MAP, MEM_FILTER, SF DNF_ss, functions_fperm_decs, fperm_name_def, AllCaseEqs()]
    >> imp_res_tac ALOOKUP_MEM
    >> metis_tac[]
  ) >>
  drule evaluate_invariants >>
  simp[] >>
  strip_tac >>
  irule EQ_TRANS >>
  irule_at (Pos hd) $ GSYM semantics_fperm >>
  qexistsl [‘new_main_name code’,‘start’] >>
  imp_res_tac evaluate_decls_functions >>
  fs [functions_filter_nil, FUPDATE_LIST_THM] >>
  fs[fperm_code_FUPDATE_LIST_functions,fperm_code_FEMPTY] >>
  simp[fperm_name_def] >>
  qmatch_goalsub_abbrev_tac ‘code_fupd(K cc)’ >>
  qmatch_asmsub_abbrev_tac ‘state_rel m1 m2 m3 m4’ >>
  drule ALL_DISTINCT_fperm_decs >>
  disch_then $ qspecl_then [‘start’,‘new_main_name code’] assume_tac >>
  ‘state_rel m1 m2 (m3 with code := cc) m4’
    by(unabbrev_all_tac >>
       gvs[state_rel_def] >>
       simp[FLOOKUP_FUPDATE_LIST,alookup_distinct_reverse,FLOOKUP_UPDATE,
            GSYM MAP_REVERSE,ALOOKUP_MAP3
           ] >>
       rw[AllCaseEqs()] >>
       gvs[fperm_decs_decls,EVERY_FILTER,not_is_function,functions_FILTER'] >>
       simp[MAP_REVERSE] >>
       DEP_REWRITE_TAC [alookup_distinct_reverse] >>
       conj_tac
       >- fs[map_pick_up_first] >>
       simp[ALOOKUP_MAP4]) >>
  unabbrev_all_tac >>
  PURE_ONCE_REWRITE_TAC[semantics_empty_locals] >>
  irule EQ_SYM >>
  irule state_rel_imp_semantics >>
  conj_tac
  >- (spose_not_then strip_assume_tac >>
      qpat_x_assum ‘_ ≠ Fail’ mp_tac >>
      simp[] >>
      irule EQ_TRANS >>
      irule_at (Pos hd) $ GSYM semantics_fperm >>
      qexistsl [‘new_main_name code’,‘start’] >>
      fs[fperm_code_FUPDATE_LIST_functions,fperm_code_FEMPTY,fperm_name_def] >>
      PURE_ONCE_REWRITE_TAC[semantics_empty_locals] >>
      simp[]) >>
  qexists ‘a13’ >>
  gvs[state_rel_def]
QED

Theorem compile_exp_localised:
  ∀ctxt e.
    localised_exp (compile_exp ctxt e)
Proof
  recInduct (name_ind_cases [] pan_globalsTheory.compile_exp_ind) >>
  rw[localised_exp_simps,pan_globalsTheory.compile_exp_def,
     EVERY_MEM,MEM_MAP] >>
  gvs[] >>
  rpt(PURE_TOP_CASE_TAC >> gvs[localised_exp_simps])
QED

Theorem localised_exp_shape_val:
  (∀sh. localised_exp ((shape_val sh):panLang$exp)) ∧
  (∀shs. EVERY localised_exp ((shape_vals shs):panLang$exp list))
Proof
  ho_match_mp_tac shape_val_ind >> rw[shape_val_def,localised_exp_simps] >> gvs[ETA_THM]
QED

Theorem compile_localised:
  ∀ctxt body.
    localised_prog (compile ctxt body)
Proof
  recInduct (name_ind_cases [] pan_globalsTheory.compile_ind) >>
  rw[localised_prog_def,pan_globalsTheory.compile_def,
     compile_exp_localised,EVERY_MEM,MEM_MAP] >>
  rpt(PURE_TOP_CASE_TAC >> gvs[compile_exp_localised,localised_prog_def,localised_exp_simps]) >>
  gvs[AllCaseEqs(),compile_exp_localised,EVERY_MEM,MEM_MAP,PULL_EXISTS,
      localised_exp_shape_val]
QED

Theorem compile_decs_localised:
  ∀ctxt code.
    EVERY (localised_prog ∘ FST o SND ∘ SND)
          (functions (FST (SND (compile_decs ctxt code))))
Proof
  recInduct pan_globalsTheory.compile_decs_ind >>
  rw[panLangTheory.functions_def,pan_globalsTheory.compile_decs_def,
     ELIM_UNCURRY, compile_localised]
QED

Theorem compile_decs_localised':
  ∀ctxt code.
    EVERY (localised_prog ∘ FST o SND ∘ SND)
          (functions (FST (SND (SND (compile_decs ctxt code)))))
Proof
  recInduct pan_globalsTheory.compile_decs_ind >>
  rw[panLangTheory.functions_def,pan_globalsTheory.compile_decs_def,
     ELIM_UNCURRY, compile_localised]
QED

Theorem compile_decs_localised_main:
  ∀ctxt code.
    EVERY localised_prog (FST (compile_decs ctxt code))
Proof
  recInduct pan_globalsTheory.compile_decs_ind >>
  rw[panLangTheory.functions_def,pan_globalsTheory.compile_decs_def,
     ELIM_UNCURRY, compile_localised, localised_prog_def,
     localised_exp_simps,compile_exp_localised]
QED

Theorem nested_seqs_localised:
  ∀ps. localised_prog(nested_seq ps) = EVERY localised_prog ps
Proof
  Induct >>
  rw[nested_seq_def,localised_prog_def]
QED

Theorem compile_top_localised:
  ∀pan_code main.
    EVERY (localised_prog ∘ FST o SND ∘ SND) (functions (compile_top aw pan_code main))
Proof
  rw[pan_globalsTheory.compile_top_def] >>
  PURE_TOP_CASE_TAC >> simp[panLangTheory.functions_def] >>
  PairCases_on `x` >>
  simp[panLangTheory.functions_def,ELIM_UNCURRY, panPropsTheory.localised_prog_def,
       EVERY_MAP, localised_exp_simps,
       compile_decs_localised,nested_seqs_localised,
       compile_decs_localised_main,compile_decs_localised',
       functions_append
      ]
QED

Theorem ALL_DISTINCT_compile_top:
  ∀start code.
    ALL_DISTINCT (MAP FST (functions code)) ⇒
    ALL_DISTINCT (MAP FST (functions (compile_top aw code start)))
Proof
  rpt strip_tac >> fs[compile_top_def]
  >> every_case_tac >> fs[functions_def]
  >> pairarg_tac >> fs[functions_append]
  >> imp_res_tac compile_decs_exns_are_exns
  >> imp_res_tac compile_decs_preserve_functions
  >> fs[functions_def, functions_FILTER_exn_decl]
  >> conj_tac
  >- (
    fs[functions_fperm_decs, map_pick_up_first, resort_decls_preserve_functions]
    >> metis_tac[MEM_MAP, fperm_name_def, new_main_name_correct,]
  )
  >> metis_tac[ALL_DISTINCT_fperm_decs, resort_decls_preserve_functions]
QED

