(*
  Correctness proof for lab_to_target: the initial state and the
  observable semantics
*)
Theory lab_to_targetProof
Ancestors
  ffi wordSem labSem labProps lab_to_target lab_filterProof asm
  asmSem asmProps targetSem targetProps backendProps mallocSem
  lab_to_target_stateProof lab_to_target_remove_labelsProof
  lab_to_target_compileProof
Libs
  preamble BasicProvers

val _ = temp_delsimps ["NORMEQ_CONV"]
val _ = diminish_srw_ss ["ABBREV"]
val _ = temp_remove_rules_for_term"step";

val s1 = ``s1:('a,lab_to_target$config,'ffi) labSem$state``;

(* relating observable semantics *)

Definition init_ok_def:
  init_ok (mc_conf, p) s ms <=>
    ?code2 labs t1.
      state_rel (mc_conf,code2,labs,p) s t1 ms ∧
      oracle_tie mc_conf ms s
End

Theorem machine_sem_EQ_sem:
   !mc_conf p (ms:'state) ^s1.
     encoder_correct mc_conf.target /\
     init_ok (mc_conf,p) s1 ms /\ semantics s1 <> Fail ==>
     machine_sem mc_conf s1.ffi ms = { semantics s1 }
Proof
  simp[GSYM AND_IMP_INTRO] >>
  rpt gen_tac >> ntac 2 strip_tac >>
  full_simp_tac(srw_ss())[init_ok_def] >>
  simp[semantics_def] >>
  IF_CASES_TAC >> full_simp_tac(srw_ss())[] >>
  DEEP_INTRO_TAC some_intro >>
  conj_tac
  >- (
    (
      qx_gen_tac`ffi`>>strip_tac>> full_simp_tac(srw_ss())[]
      \\ imp_res_tac oracle_tie_clock
      \\ pop_assum (qspec_then `k` assume_tac)
      \\ drule compile_correct \\ full_simp_tac(srw_ss())[]
      \\ imp_res_tac state_rel_clock
      \\ pop_assum (qspec_then `k` assume_tac)
      \\ disch_then drule \\ srw_tac[][] \\ full_simp_tac(srw_ss())[]
      \\ full_simp_tac(srw_ss())[machine_sem_def,EXTENSION] \\ full_simp_tac(srw_ss())[IN_DEF]
      \\ Cases \\ full_simp_tac(srw_ss())[machine_sem_def]
      THEN1 (disj1_tac \\ qexists_tac `k+k'` \\ full_simp_tac(srw_ss())[] \\ every_case_tac \\ full_simp_tac(srw_ss())[])
      THEN1
       (eq_tac THEN1
         (srw_tac[][] \\ every_case_tac \\ full_simp_tac(srw_ss())[] \\ srw_tac[][]
          \\ drule (GEN_ALL evaluate_ignore_clocks) \\ full_simp_tac(srw_ss())[]
          \\ pop_assum (K all_tac)
          \\ disch_then drule \\ full_simp_tac(srw_ss())[])
        \\ srw_tac[][] \\ every_case_tac \\ full_simp_tac(srw_ss())[] \\ asm_exists_tac \\ full_simp_tac(srw_ss())[])
      \\ CCONTR_TAC \\ full_simp_tac(srw_ss())[FST_EQ_EQUIV]
      \\ PairCases_on `y`
      \\ drule (GEN_ALL evaluate_ignore_clocks) \\ full_simp_tac(srw_ss())[]
      \\ every_case_tac \\ full_simp_tac(srw_ss())[]
      \\ pop_assum (K all_tac)
      \\ asm_exists_tac \\ full_simp_tac(srw_ss())[])
  )
  \\ full_simp_tac(srw_ss())[machine_sem_def,EXTENSION] \\ full_simp_tac(srw_ss())[IN_DEF]
  \\ strip_tac
  \\ Cases \\ full_simp_tac(srw_ss())[machine_sem_def]
  \\ imp_res_tac state_rel_clock
  >- (
    (
      qmatch_abbrev_tac`a ∧ b ⇔ c` >>
      sg `a`
      >- (
        (
          unabbrev_all_tac >> gen_tac >>
          `oracle_tie mc_conf ms (s1 with clock := k)` by
            (irule oracle_tie_clock \\ first_assum ACCEPT_TAC) >>
          qspec_then `s1 with clock := k` mp_tac compile_correct >>
          Cases_on`evaluate (s1 with clock := k)`>>simp[]>>
          last_assum(qspec_then`k`mp_tac)>>
          pop_assum mp_tac >> simp_tac(srw_ss())[] >>
          ntac 2 strip_tac >>
          disch_then drule >>
          disch_then drule >>
          first_x_assum(qspec_then`k`strip_assume_tac) >>
          disch_then drule >> strip_tac >>
          first_x_assum(qspec_then`k`mp_tac)>>simp[]>>
          strip_tac >>
          spose_not_then strip_assume_tac >>
          Cases_on`q`>>full_simp_tac(srw_ss())[]>>
          `∃x y z. evaluate mc_conf s1.ffi k ms = (x,y,z)` by metis_tac[PAIR] >>
          `x = TimeOut` by (
            spose_not_then strip_assume_tac >>
            drule (GEN_ALL evaluate_add_clock) >>
            simp[] >> qexists_tac`k'`>>simp[] ) >>
          full_simp_tac(srw_ss())[] >>
          metis_tac[evaluate_add_clock_io_events_mono,SND,option_CASES,
                    IS_SOME_EXISTS,LESS_EQ_EXISTS])
      )
      >- (
        simp[] >> full_simp_tac(srw_ss())[Abbr`a`] >>
        unabbrev_all_tac >> simp[] >>
        qmatch_abbrev_tac`lprefix_lub l1 l ⇔ l = build_lprefix_lub l2` >>
        `lprefix_chain l1 ∧ lprefix_chain l2` by (
          unabbrev_all_tac >>
          conj_tac >>
          Ho_Rewrite.ONCE_REWRITE_TAC[GSYM o_DEF] >>
          REWRITE_TAC[IMAGE_COMPOSE] >>
          match_mp_tac prefix_chain_lprefix_chain >>
          simp[prefix_chain_def,PULL_EXISTS] >>
          qx_genl_tac[`k1`,`k2`] >>
          qspecl_then[`k1`,`k2`]mp_tac LESS_EQ_CASES >>
          metis_tac[
            targetPropsTheory.evaluate_add_clock_io_events_mono,
            labPropsTheory.evaluate_add_clock_io_events_mono
            |> Q.SPEC`s with clock := k` |> SIMP_RULE (srw_ss())[],
            LESS_EQ_EXISTS]) >>
        `equiv_lprefix_chain l1 l2` by (
          simp[equiv_lprefix_chain_thm] >>
          unabbrev_all_tac >> simp[PULL_EXISTS] >>
          ntac 2 (pop_assum kall_tac) >>
          simp[LNTH_fromList,PULL_EXISTS] >>
          simp[GSYM FORALL_AND_THM] >>
          rpt gen_tac >>
          `oracle_tie mc_conf ms (s1 with clock := k)` by
            (irule oracle_tie_clock \\ first_assum ACCEPT_TAC) >>
          qspec_then `s1 with clock := k` mp_tac compile_correct >>
          Cases_on`evaluate (s1 with clock := k)`>>full_simp_tac(srw_ss())[] >>
          last_assum(qspec_then`k`mp_tac)>>
          pop_assum mp_tac >> simp_tac(srw_ss())[] >>
          ntac 2 strip_tac >>
          disch_then drule >>
          disch_then drule >>
          first_x_assum(qspec_then`k`(fn th => assume_tac th >> disch_then drule)) >>
          strip_tac >>
          reverse conj_tac >> strip_tac >- (
            qexists_tac`k+k'`>>simp[] ) >>
          qmatch_assum_abbrev_tac`n < (LENGTH (_ ffi))` >>
          qexists_tac`k`>>simp[] >>
          `ffi.io_events ≼ r.ffi.io_events` by (
            qunabbrev_tac`ffi` >>
            metis_tac[
              targetPropsTheory.evaluate_add_clock_io_events_mono,
              SND,LESS_EQ_EXISTS] ) >>
          full_simp_tac(srw_ss())[IS_PREFIX_APPEND] >>
          simp[EL_APPEND1]) >>
        metis_tac[build_lprefix_lub_thm,unique_lprefix_lub,lprefix_lub_new_chain]
      ))
  )
  >- (
    (
      spose_not_then strip_assume_tac >> var_eq_tac >>
      `oracle_tie mc_conf ms (s1 with clock := k)` by
        (irule oracle_tie_clock \\ first_assum ACCEPT_TAC) >>
      qspec_then `s1 with clock := k` mp_tac compile_correct >>
      Cases_on`evaluate (s1 with clock := k)`>>simp[]>>
      last_assum(qspec_then`k`mp_tac)>>
      pop_assum mp_tac >> simp_tac(srw_ss())[] >> rpt strip_tac >>
      asm_exists_tac >> simp[] >>
      first_x_assum(qspec_then`k`strip_assume_tac) >>
      asm_exists_tac >> simp[] >>
      rpt gen_tac >>
      drule (GEN_ALL evaluate_add_clock) >> simp[] >>
      disch_then kall_tac >>
      first_x_assum(qspec_then`k`mp_tac) >> simp[] >>
      metis_tac[])
  )
  >- (
    CCONTR_TAC \\ full_simp_tac(srw_ss())[FST_EQ_EQUIV]
    \\ last_x_assum (qspec_then `k` mp_tac) \\ full_simp_tac(srw_ss())[]
    \\ Cases_on `evaluate (s1 with clock := k)` \\ full_simp_tac(srw_ss())[]
    \\ CCONTR_TAC
    \\ `oracle_tie mc_conf ms (s1 with clock := k)` by
         (irule oracle_tie_clock \\ first_assum ACCEPT_TAC)
    \\ drule_then (qspec_then `p` mp_tac) compile_correct
    \\ full_simp_tac(srw_ss())[]
    \\ qexists_tac `code2` \\ qexists_tac `labs` \\ qexists_tac `t1`
    \\ conj_tac
    >- (
      qpat_x_assum `!k'. state_rel _ _ _ _` (qspec_then `k` assume_tac)
      \\ first_assum ACCEPT_TAC
    )
    \\ rpt gen_tac
    \\ PairCases_on `y`
    \\ drule (GEN_ALL evaluate_add_clock) \\ full_simp_tac(srw_ss())[]
    \\ every_case_tac \\ full_simp_tac(srw_ss())[]
  )
QED

(*
val () = PolyML.SaveState.saveState "lab_to_target_syntactic";
val () = PolyML.SaveState.loadState "lab_to_target_syntactic";
*)

(* introducing make_init *)

Definition set_bytes_def:
  (set_bytes a be [] = 0w) /\
  (set_bytes a be (b::bs) = set_byte a b (set_bytes (a+1w) be bs) be)
End

Definition make_word_def:
  make_word be m (a:'a word) =
    if dimindex (:'a) = 32 then
      Word (set_bytes a be [m a; m (a+1w); m (a+2w); m (a+3w)])
    else
      Word (set_bytes a be [m a; m (a+1w); m (a+2w); m (a+3w);
                            m (a+4w); m (a+5w); m (a+6w); m (a+7w)])
End

Definition make_init_def:
  make_init mc_conf (ffi:'ffi ffi_state) t m dm sdm (ms:'state) code
    comp cbpos cbspace coracle =
    <| regs           := \k. Word ((t.regs k):'a word)
     ; fp_regs    := t.fp_regs
     ; mem            := m
     ; mem_domain     := dm
     ; shared_mem_domain := sdm
     ; pc             := 0
     ; be             := mc_conf.target.config.big_endian
     ; ffi            := ffi
     ; io_regs        := target_io_regs mc_conf ffi ms
     ; io_fp_regs     := target_io_fp_regs mc_conf ffi ms
     ; cc_regs        := target_cc_regs mc_conf ffi ms
     ; cc_fp_regs     := target_cc_fp_regs mc_conf ffi ms
     ; mf_regs        := target_mf_regs mc_conf ffi ms
     ; mf_fp_regs     := target_mf_fp_regs mc_conf ffi ms
     ; malloc_oracle  := mc_conf.malloc_oracle
     ; malloc_state   := mc_conf.malloc_state
     ; malloc_arena   := mc_conf.malloc_arena
     ; code           := code
     ; clock          := 0
     ; failed         := F
     ; ptr_reg        := mc_conf.ptr_reg
     ; len_reg        := mc_conf.len_reg
     ; ptr2_reg       := mc_conf.ptr2_reg
     ; len2_reg       := mc_conf.len2_reg
     ; link_reg       := case mc_conf.target.config.link_reg of SOME n => n | _ => 0
     ; compile        := comp
     (* Initialize with code buffer empty *)
     ; code_buffer    := <|position:=cbpos; buffer:=[] ; space_left:=cbspace|>
     ; compile_oracle := coracle
     |>
End

Theorem make_init_compile_oracle:
  make_init mc_conf ffi t m dm sdm ms code cmp cbpos cbspace coracle =
  make_init mc_conf ffi t m dm sdm ms code cmp cbpos cbspace coracle' with
    compile_oracle := coracle
Proof
  simp [make_init_def]
QED

Theorem oracle_tie_make_init:
  oracle_tie mc_conf ms
    (make_init mc_conf ffi t m dm sdm ms code cmp cbpos cbspace coracle)
Proof
  simp[oracle_tie_def, make_init_def]
QED

val IMP_LEMMA = METIS_PROVE [] ``(a ==> b) ==> (b ==> c) ==> (a ==> c)``

Definition compiler_oracle_ok_def:
  compiler_oracle_ok coracle init_labs init_pos c ffis ⇔
    (* Assumptions about initial compile oracle *)
    (∀k:num. let (cfg,code) = coracle k in good_code c cfg.labels code /\
      no_share_mem_inst code) ∧
    (let (cfg,code) = coracle 0 in
        cfg.labels = init_labs ∧
        cfg.pos = init_pos ∧
        cfg.ffi_names = SOME ffis)
End

(* mc_conf_ok: conditions on the machine configuration
   which will be discharged for the particular configuration of each target
*)
Definition mc_conf_ok_def:
  mc_conf_ok (mc_conf:('a,'b,'c) machine_config) ⇔
    good_dimindex(:'a) ∧
    encoder_correct mc_conf.target ∧
    reg_ok mc_conf.ptr_reg mc_conf.target.config /\
    reg_ok mc_conf.len_reg mc_conf.target.config /\
    reg_ok mc_conf.ptr2_reg mc_conf.target.config /\
    reg_ok mc_conf.len2_reg mc_conf.target.config /\
    reg_ok (case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n)
      mc_conf.target.config ∧
    enc_ok mc_conf.target.config
End

Theorem get_shmem_info_APPEND:
!secs pos ffi_names shmem_info ffis1 ffis2 info1 info2 new_ffi_names new_shmem_info.
  get_shmem_info secs pos ffi_names (shmem_info: shmem_info_num list) =
    (new_ffi_names,new_shmem_info) /\
  ffi_names = ffis1 ++ ffis2 /\
  shmem_info = info1 ++ info2 ==>
  new_ffi_names = ffis1 ++ (FST $ get_shmem_info secs pos ffis2 info2) /\
  new_shmem_info = info1 ++ (SND $ get_shmem_info secs pos ffis2 info2)
Proof
  ho_match_mp_tac get_shmem_info_ind >>
  rpt strip_tac >>
  gvs[get_shmem_info_def] >>
  Cases_on `m` >>
  fs[get_memop_info_def,get_shmem_info_def]
QED

Theorem get_shmem_info_PREPEND:
  get_shmem_info secs pos ffi_names (shmem_info: shmem_info_num list) =
    (new_ffi_names,new_shmem_info) ==>
  new_ffi_names = ffi_names ++ (FST $ get_shmem_info secs pos [] []) /\
  new_shmem_info = shmem_info ++ (SND $ get_shmem_info secs pos [] [])
Proof
  strip_tac >>
  irule get_shmem_info_APPEND >>
  fs[]
QED

Definition line_to_info_def:
  line_to_info (secs: sec list) p x = case SND x of
    SOME (Asm (ShareMem m r ad) bytes l) =>
      let (name,nb) = get_memop_info m in
      [(SharedMem name,
       <|entry_pc := (pos_val (FST x) p secs)
        ;nbytes:=nb
        ; addr_reg := (case ad of Addr r off => r)
        ; addr_off := (case ad of Addr r off => off)
        ;reg:=r
        ;exit_pc:= (pos_val (FST x) p secs + LENGTH bytes)|>
        )]
    | _ => []
End

Theorem line_to_info_next:
  line_to_info (Section k1 (LabAsm a b bytes1 len1::xs1) md1::rest1) p1 (i1+1,l1)
    = line_to_info ((Section k1 xs1 md1)::rest1) (p1 + LENGTH bytes1) (i1,l1) /\
  line_to_info (Section k2 (Asm c2 bytes2 len2::xs2) md2::rest2) p2 (i2+1,l2)
    = line_to_info ((Section k2 xs2 md2)::rest2) (p2 + LENGTH bytes2) (i2,l2)
Proof
  rw[line_to_info_def] >>
  TOP_CASE_TAC >>
  TOP_CASE_TAC >>
  TOP_CASE_TAC >>
  Cases_on `m` >>
  gvs[get_memop_info_def,pos_val_def,line_length_def]
QED

Theorem line_to_info_hd_empty:
  line_to_info (Section k [] md::rest) p t =
    line_to_info rest p t
Proof
  gvs[line_to_info_def] >>
  TOP_CASE_TAC >>
  TOP_CASE_TAC >>
  gvs[pos_val_def]
QED

Theorem line_to_info_hd_Label:
  line_to_info (Section k ((Label a b 0)::xs) md::rest)
    p t
    = line_to_info (Section k xs md::rest) p t
Proof
  gvs[line_to_info_def] >>
  TOP_CASE_TAC >>
  TOP_CASE_TAC >>
  TOP_CASE_TAC >>
  Cases_on `m` >>
  gvs[pos_val_def,line_length_def,get_memop_info_def]
QED

Theorem get_shmem_info_thm:
  !secs p ffi_names shmem_info p'.
  all_enc_ok c labs ffis p' secs ==>
  get_shmem_info secs p ffi_names shmem_info =
    let (new_ffis, new_info) =
      UNZIP $ FLAT $
      MAP (line_to_info secs p) $
      GENLIST (\i. (i, asm_fetch_aux i secs)) $
      num_pcs secs
    in (ffi_names ++ new_ffis, shmem_info ++ new_info)
Proof
  ho_match_mp_tac get_shmem_info_ind >>
  rpt strip_tac
  >- (
    gvs[get_shmem_info_def,pos_val_def,
      asm_fetch_aux_def] >>
    gvs[GENLIST,line_to_info_def,num_pcs_def]
  )
  >- (
    gvs[get_shmem_info_def,pos_val_def,
      asm_fetch_aux_def,num_pcs_def,all_enc_ok_def] >>
    metis_tac[line_to_info_hd_empty]
  )
  >- (
    gvs[get_shmem_info_def,pos_val_def,
      asm_fetch_aux_def,num_pcs_def,all_enc_ok_def,line_length_def,line_ok_def] >>
    metis_tac[line_to_info_hd_Label]
  )
  >- (
    `~is_Label (Asm(ShareMem m r ad) bytes shmem_info)`
      by simp[is_Label_def] >>
    gvs[num_pcs_def,combinTheory.o_DEF,
      GENLIST_asm_fetch_aux_next] >>
    gvs[MAP_GENLIST,combinTheory.o_DEF] >>
    gvs[asm_fetch_aux_def,line_to_info_def] >>
    gvs[pos_val_def,line_length_def] >>
    gvs[all_enc_ok_def,line_ok_def,line_length_def] >>
    gvs[get_shmem_info_def] >>
    pairarg_tac >>
    gvs[UNZIP_MAP] >>
    last_x_assum $ qspec_then `p' + LENGTH bytes` mp_tac >>
    gvs[]
  ) >>
  gvs[all_enc_ok_def,line_ok_def,line_length_def] >>
  gvs[get_shmem_info_def,num_pcs_def] >>
  gvs[GENLIST_asm_fetch_aux_next] >>
  gvs[MAP_GENLIST,line_to_info_next,combinTheory.o_DEF,line_to_info_def] >>
  last_x_assum $ qspec_then `p' + LENGTH bytes` mp_tac >>
  gvs[]
QED

Theorem FILTER_NOT_MEM_Mapped[local]:
  ~MEM "MappedRead" (FILTER (\x. x <> "MappedRead" /\ x <> "MappedWrite") l) /\
  ~MEM "MappedWrite" (FILTER (\x. x <> "MappedRead" /\ x <> "MappedWrite") l)
Proof
  gvs[MEM_FILTER]
QED

Theorem mmio_pcs_min_index_APPEND_thm:
  EVERY (λx. ∀s. x ≠ ExtCall s) l ∧
  EVERY (λx. ∃s. x = ExtCall s) ffis ⇒
  mmio_pcs_min_index (ffis ++ l) = SOME $ LENGTH ffis
Proof
  rpt strip_tac >>
  fs[mmio_pcs_min_index_def] >>
  gvs[some_def,Sh_not_Ext] >>
  SELECT_ELIM_TAC >>
  rw[]
  >~ [ `x = LENGTH _`]
  >- (
    spose_not_then assume_tac >>
    Cases_on `x < LENGTH ffis` >>
    gvs[EL_APPEND_EQN,EVERY_EL]
    >- (
    first_x_assum $ qspec_then `x`assume_tac >>gvs[]>>res_tac>>metis_tac[]
    ) >>
    imp_res_tac LESS_CASES_IMP>>
    qpat_x_assum ‘∀j. j < x => _’ $ qspec_then `LENGTH ffis` assume_tac >>
    gvs[]>>
    last_x_assum $ qspec_then `0` assume_tac >>
    gvs[EL]
  ) >>
    qexists_tac `LENGTH ffis` >>
    gvs[EL_APPEND_EQN,EVERY_EL,MEM_EL,EL_MEM]
QED

Theorem MEM_get_shmem_info:
  all_enc_ok c labs ffis p' (code2: sec list) /\
  asm_fetch_aux pc code2 = SOME (Asm (ShareMem op re a) inst' len) /\
  get_memop_info op = (q,r:word8) ==>
  MEM
    (SharedMem q,
    <|entry_pc:=(pos_val pc p code2)
      ;nbytes:=r
      ; addr_reg := (case a of Addr r off => r)
      ; addr_off := (case a of Addr r off => off)
      ;reg:=re
      ;exit_pc:=(pos_val pc (p+LENGTH inst') code2)|>)
    (ZIP (get_shmem_info code2 p [] []))
Proof
  rw[] >>
  drule $ get_shmem_info_thm >>
  disch_then $ qspecl_then [`p`,`[]`,`[]`] assume_tac >>
  gvs[UNZIP_MAP,MAP_GENLIST,combinTheory.o_DEF,ZIP_MAP_FST_SND_EQ] >>
  rw[MEM_FLAT,MEM_GENLIST,line_to_info_def] >>
  irule_at (Pos last) $ METIS_PROVE[MEM] ``MEM x [x]`` >>
  gvs[] >>
  drule_then assume_tac asm_fetch_SOME_IMP_LESS_num_pcs >>
  first_x_assum $ irule_at (Pos hd) >>
  gvs[AllCaseEqs()] >>
  Cases_on`a`>>fs[]>>
  `(LENGTH inst' + pos_val pc p code2) = pos_val pc (p + LENGTH inst') code2`
    suffices_by gvs[] >>
  irule pos_val_acc_sum >>
  metis_tac[ADD_COMM]
QED

Theorem get_shmem_info_ALL_DISTINCT:
  LENGTH (prog_to_bytes code2) < dimword (:'a) /\
  enc_ok c /\
  all_enc_ok c labs ffis p' (code2: sec list) ==>
  ALL_DISTINCT (MAP (\rec. rec.entry_pc) $ SND $ get_shmem_info code2 p [] [])
Proof
  rw[] >>
  drule get_shmem_info_thm >>
  disch_then $ qspecl_then [`p`,`[]`,`[]`] assume_tac >>
  gvs[UNZIP_MAP,MAP_GENLIST,combinTheory.o_DEF,MAP_MAP_o,MAP_FLAT,
    ALL_DISTINCT_FLAT,MEM_GENLIST] >>
  rw[] >>
  gvs[line_to_info_def] >>
  rpt (TOP_CASE_TAC >> gvs[]) >>
  pairarg_tac >>
  gvs[PULL_EXISTS,ELIM_UNCURRY,MEM_MAP] >>
  qmatch_asmsub_abbrev_tac `MEM x a1` >>
  pop_assum $ assume_tac o GSYM o PURE_REWRITE_RULE[markerTheory.Abbrev_def] >>
  gvs[AllCaseEqs()] >>
  `pos_val i 0 code2 < pos_val j 0 code2` by (
    irule pos_val_mono >>
    gvs[] >>
    metis_tac[]
  ) >>
  gvs[] >>
  `pos_val j 0 code2 < pos_val (num_pcs code2) 0 code2` by (
    irule pos_val_mono >>
    gvs[] >>
    metis_tac[]
  ) >>
  drule_then assume_tac pos_val_num_pcs >>
  PURE_ONCE_REWRITE_TAC[GSYM pos_val_acc_0] >>
  assume_tac ZERO_LT_dimword >>
  `(pos_val i 0 code2) MOD dimword (:'a) < (pos_val j 0 code2) MOD dimword (:'a)` by
    gvs[LESS_TRANS,LESS_MOD] >>
  spose_not_then assume_tac >>
  `(pos_val i 0 code2) MOD dimword (:'a) = (pos_val j 0 code2) MOD dimword (:'a)` by
    metis_tac[ADD_MOD,ADD_COMM] >>
  gvs[]
QED

Theorem get_shmem_info_EMPTY_LENGTH_EQ:
  all_enc_ok c labs ffis p' (code2: sec list) ==>
  LENGTH (FST (get_shmem_info code2 p [] [])) =
    LENGTH (SND (get_shmem_info code2 p [] []))
Proof
  mp_tac get_shmem_info_thm >>
  disch_then $ qspecl_then [`code2`, `p`,`[]`,`[]`,`p'`] assume_tac >>
  gvs[] >>
  rpt strip_tac >>
  gvs[UNZIP_MAP]
QED

Theorem line_to_info_offset_FST_eq:
  MAP FST (line_to_info code p accum) = MAP FST (line_to_info code 0 accum)
Proof
  gvs[line_to_info_def] >>
  Cases_on `accum` >>
  gvs[AllCaseEqs()] >>
  ntac 3 TOP_CASE_TAC >>
  gvs[ELIM_UNCURRY]
QED

Theorem line_to_info_offset_SND_eq:
  MAP SND (line_to_info code p accum) = MAP (\x. SND x with
    <|entry_pc := p + (SND x).entry_pc
     ;exit_pc := p + (SND x).exit_pc |>)
    (line_to_info code 0 accum)
Proof
  gvs[line_to_info_def] >>
  CASE_TAC >>
  gvs[AllCaseEqs()] >>
  rpt (TOP_CASE_TAC >> gvs[ELIM_UNCURRY]) >>
  gvs[word_add_n2w] >>
  once_rewrite_tac[GSYM pos_val_acc_0] >>
  gvs[]
QED

Theorem get_shmem_info_init_pc_offset:
  all_enc_ok c labs ffis p' code ==>
  FST (get_shmem_info code 0 [] []) = FST (get_shmem_info code p [] []) /\
  MAP (\rec. rec with
    <|entry_pc:= p + rec.entry_pc
     ;exit_pc:= p + rec.exit_pc|>) (SND $ get_shmem_info code 0 [] []) =
  SND (get_shmem_info code p [] [])
Proof
  strip_tac >>
  drule_then assume_tac get_shmem_info_thm >>
  gvs[UNZIP_MAP,MAP_FLAT,MAP_GENLIST,combinTheory.o_DEF,MAP_MAP_o] >>
  gvs[IN_DISJOINT,MEM_FLAT,MEM_GENLIST,MEM_MAP] >>
  gvs[line_to_info_offset_FST_eq,line_to_info_offset_SND_eq]
QED

Theorem mmio_pcs_min_index_get_shmem_info_ok:
  all_enc_ok c labs ffis' p' (code2: sec list) /\
  enc_ok c /\ EVERY (λx. ∃s. x = ExtCall s) ffis ∧
  get_shmem_info code2 p ffis [] = (new_ffi_names, new_shmem_info) ==>
  mmio_pcs_min_index new_ffi_names = SOME $ LENGTH ffis
Proof
  rpt strip_tac >>
  drule get_shmem_info_PREPEND >>
  drule_then assume_tac get_shmem_info_MappedRead_or_MappedWrite >>
  gvs[Sh_not_Ext] >>
  rpt strip_tac >>
  drule_then assume_tac mmio_pcs_min_index_APPEND_thm >>
  gvs[]
QED

Theorem get_shmem_info_ok_lemma:
  all_enc_ok c labs ffis' p' (code2: sec list) /\
  enc_ok c /\
  LENGTH (prog_to_bytes code2) < dimword (:'a) /\
  EVERY (λx. ∃s. x = ExtCall s) ffis ∧
  get_shmem_info code2 p ffis [] = (new_ffi_names, new_shmem_info)
  ==>
  (!pc op re a inst len i.
    (asm_fetch_aux pc code2 = SOME (Asm (ShareMem op re a) inst len) /\
    mmio_pcs_min_index new_ffi_names = SOME i) ==>
    (?index.
      find_index (p + (pos_val pc 0 code2)) (MAP (\rec. rec.entry_pc) new_shmem_info) 0 =
        SOME index /\
      (let (name, nb) = get_memop_info op in
        EL (index+i) new_ffi_names = SharedMem name /\
        EL index new_shmem_info =
          <|entry_pc := (EL index new_shmem_info).entry_pc
           ;nbytes := nb
           ; addr_reg := (case a of Addr r off => r)
           ; addr_off := (case a of Addr r off => off)
           ;reg := re
           ;exit_pc := p + (pos_val pc 0 code2 + len)|>))) /\
  (!pc line.
      asm_fetch_aux pc code2 = SOME line /\
      (!op re a inst len. line <> Asm (ShareMem op re a) inst len) ==>
      DISJOINT (set (MAP (\rec. rec.entry_pc) new_shmem_info))
        {p + a + (pos_val pc 0 code2) |
          a < LENGTH (line_bytes line)})
Proof
  rw[] >>
  drule_all mmio_pcs_min_index_get_shmem_info_ok >>
  drule get_shmem_info_PREPEND >>
  drule_then assume_tac get_shmem_info_MappedRead_or_MappedWrite >>
  gvs[] >>
  rpt strip_tac >>
  gvs[EL_APPEND_EQN,word_add_n2w]
  >- (
    pairarg_tac >>
    drule_all MEM_get_shmem_info >>
    strip_tac >>
    first_x_assum $ qspec_then `p` assume_tac >>
    gvs[] >>
    drule $ GEN_ALL get_shmem_info_ALL_DISTINCT >>
    gvs[] >>
    disch_then imp_res_tac >>
    gvs[find_index_ALL_DISTINCT_EL_eq,MEM_EL] >>
    `LENGTH (SND (get_shmem_info code2 p [] [])) =
      LENGTH (ZIP (get_shmem_info code2 p [] []))` by (
      drule_then (qspec_then `p` mp_tac) get_shmem_info_EMPTY_LENGTH_EQ >>
      Cases_on `get_shmem_info code2 p [] []` >>
      gvs[LENGTH_ZIP,AllCaseEqs()]
    ) >>
    simp[] >>
    first_assum $ irule_at (Pos hd) >>
    gvs[EL_ZIP,get_shmem_info_EMPTY_LENGTH_EQ] >>
    gvs[EL_MAP] >>
    simp[pos_val_acc_0] >>
    drule_then (qspec_then `p` assume_tac) get_shmem_info_EMPTY_LENGTH_EQ >>
    Cases_on `get_shmem_info code2 p [] []` >>
    gvs[EL_ZIP] >>
    qpat_x_assum `_ = EL n r'` $ assume_tac o PURE_REWRITE_RULE[Once EQ_SYM_EQ] >>
    gvs[shmem_info_num_accessors] >>
    drule_all all_enc_ok_asm_fetch_aux_IMP_line_ok >>
    disch_then assume_tac >>
    gvs[line_ok_def] >>
    `pos_val pc (p + LENGTH inst') code2 = (LENGTH inst' + pos_val pc p code2)`
      suffices_by gvs[] >>
    gvs[pos_val_acc_sum]
  ) >>
  gvs[pos_val_acc_0] >>
  drule get_shmem_info_thm >>
  disch_then $ qspecl_then [`p`,`[]`,`[]`] assume_tac >>
  gvs[UNZIP_MAP,MAP_FLAT,MAP_GENLIST,combinTheory.o_DEF,MAP_MAP_o] >>
  gvs[IN_DISJOINT,MEM_FLAT,MEM_GENLIST,MEM_MAP] >>
  rpt strip_tac >>
  spose_not_then assume_tac >>
  gvs[] >>
  qpat_x_assum `!op re a inst len. line <> _` mp_tac >>
  gvs[line_to_info_def,MEM_MAP,PULL_EXISTS] >>
  qmatch_asmsub_abbrev_tac `MEM x a1` >>
  qpat_x_assum `Abbrev(a1 = _)` $ assume_tac o GSYM o PURE_REWRITE_RULE[markerTheory.Abbrev_def] >>
  gvs[AllCaseEqs()] >>
  pairarg_tac >>
  imp_res_tac asm_fetch_SOME_IMP_LESS_num_pcs >>
  `pc = x'` suffices_by (rpt strip_tac >> gvs[]) >>
  spose_not_then assume_tac >>
  drule $ GEN_ALL pos_val_asm_fetch_aux_distinct >>
  disch_then imp_res_tac >>
  gvs[]
QED

Theorem asm_fetch_NOT_ffi_entry_pcs:
  LENGTH (prog_to_bytes code2) < dimword (:'a) /\
  mmio_pcs_min_index mc_conf.ffi_names = SOME i /\
  LENGTH mc_conf.ffi_names = LENGTH mc_conf.ffi_entry_pcs /\
  all_enc_ok mc_conf.target.config labs ffi_names 0 (code2:sec list) /\
  enc_ok mc_conf.target.config /\
  (∀index.
    index < i ⇒
    -n2w (ffi_offset * (index + 5)) + mc_conf.target.get_pc (ms: 'state) ∉
    mc_conf.prog_addresses ∧
    -n2w (ffi_offset * (index + 5)) + mc_conf.target.get_pc ms ∉
    mc_conf.shared_addresses ∧
    -n2w (ffi_offset * (index + 5)) + mc_conf.target.get_pc ms ≠
    mc_conf.halt_pc ∧
    -n2w (ffi_offset * (index + 5)) + mc_conf.target.get_pc ms ≠
    mc_conf.install_pc ∧
    -n2w (ffi_offset * (index + 5)) + mc_conf.target.get_pc ms ≠
    mc_conf.malloc_pc ∧
    -n2w (ffi_offset * (index + 5)) + mc_conf.target.get_pc ms ≠
    mc_conf.free_pc ∧
    find_index
      (-n2w (ffi_offset * (index + 5)) + mc_conf.target.get_pc ms)
      mc_conf.ffi_entry_pcs 0 = SOME index) /\
  bytes_in_mem (mc_conf.target.get_pc ms) (prog_to_bytes code2) t.mem
     (mc_conf:('a,'state,'b) machine_config).prog_addresses dm /\
  asm_fetch_aux pos code2 = SOME line /\
  a < LENGTH (line_bytes line) ==>
  ~MEM (mc_conf.target.get_pc ms + n2w a + (n2w $ pos_val pos 0 code2))
    (TAKE i mc_conf.ffi_entry_pcs)
Proof
  rw[] >>
  drule_then assume_tac bytes_in_mem_IMP >>
  drule_then assume_tac bytes_in_memory_in_domain >>
  drule_then assume_tac mmio_pcs_min_index_is_SOME >>
  gvs[MEM_EL,LENGTH_TAKE] >>
  rpt strip_tac >>
  gvs[EL_TAKE] >>
  drule_then (qspec_then `0` assume_tac) pos_val_num_pcs >>
  gvs[] >>
  last_x_assum drule >>
  gvs[] >>
  strip_tac >>
  drule find_index_is_MEM >>
  rpt strip_tac >>
  drule find_index_MEM >>
  disch_then $ qspec_then `0` assume_tac >>
  gvs[] >>
  imp_res_tac asm_fetch_aux_pos_val_SUC >>
  pop_assum $ qspec_then `0` assume_tac >>
  drule pos_val_bound >>
  disch_then $ qspecl_then [`pos+1`,`0`] assume_tac >>
  gvs[] >>
  qpat_x_assum `!k. _ < LENGTH (prog_to_bytes code2) ==> _` $
    qspec_then `a+pos_val pos 0 code2` mp_tac >>
  impl_tac >- gvs[] >>
  gvs[addressTheory.word_arith_lemma1]
QED

Theorem list_subset_refl:
!xs.
  list_subset xs xs
Proof
  Induct_on `xs` >>
  gvs[list_subset_def] >>
  rw[] >>
  drule_at_then Any irule MONO_EVERY >>
  simp[]
QED

Theorem list_subset_TAKE:
!i xs.
  list_subset (TAKE i xs) xs
Proof
  Induct_on `xs` >>
  gvs[list_subset_def] >>
  Induct_on `i` >>
  gvs[] >>
  rw[] >>
  irule MONO_EVERY >>
  first_x_assum $ irule_at (Pos last) >>
  gvs[]
QED

Theorem list_subset_trans:
  list_subset a b /\ list_subset b c ==>
  list_subset a c
Proof
  gvs[list_subset_def] >>
  Induct_on `a` >>
  gvs[] >>
  rw[] >>
  gvs[EVERY_MEM]
QED

Theorem genlist_line_to_info_entry_pc_max:
  all_enc_ok c labs ffis p' code2 /\ enc_ok c ==>
  EVERY (\x. (SND x).entry_pc < pos_val (num_pcs code2) 0 code2)
    (FLAT (GENLIST
      (λi. line_to_info code2 0 (i,asm_fetch_aux i code2))
      (num_pcs code2)))
Proof
  gvs[EVERY_FLAT,EVERY_GENLIST,line_to_info_def] >>
  rpt strip_tac >>
  qpat_abbrev_tac `y = asm_fetch_aux _ _` >>
  TOP_CASE_TAC >>
  simp[] >>
  TOP_CASE_TAC >>
  simp[] >>
  TOP_CASE_TAC >>
  simp[ELIM_UNCURRY] >>
  `pos_val i 0 code2 < pos_val (num_pcs code2) 0 code2` suffices_by (
    strip_tac >>
    drule_at_then (Pos $ el 2) irule LESS_EQ_LESS_TRANS >>
    irule MOD_LESS_EQ >>
    simp[] ) >>
  irule $ GEN_ALL pos_val_mono >>
  gvs[] >>
  metis_tac[]
QED

Theorem find_index_MAP_w2n[local]:
  !l (x:'a word) n. find_index (w2n x) (MAP w2n l) n = find_index x l n
Proof
  Induct >> simp[find_index_def] >> rw[] >> fs[w2n_11]
QED

(* This is set up for the very first compile call *)
Theorem byte_aligned_add_1w[local]:
  good_dimindex (:'a) ∧ byte_aligned (x:'a word) ⇒
  byte_align (x + 1w) = x ∧ ¬byte_aligned (x + 1w)
Proof
  strip_tac
  \\ `byte_align (x + 1w) = x` by
       (fs[good_dimindex_def, byte_aligned_def]
        \\ rfs[] \\ fs[]
        >- (drule aligned_2_imp \\ simp[])
        \\ drule aligned_3_imp \\ simp[])
  \\ simp[]
  \\ strip_tac
  \\ fs[byte_aligned_def, byte_align_def, aligned_def]
QED

Theorem malloc_interfer_ok_spec[local]:
  malloc_interfer_ok pc mc_conf ∧
  lr = (case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n) ⇒
  ∀ms2 t1 k mst1.
    mc_conf.prog_addresses ∪ malloc_bytes mst1 = t1.mem_domain ∧
    target_state_rel mc_conf.target
      (t1 with pc := pc - n2w (3 * ffi_offset)) ms2 ∧
    aligned mc_conf.target.config.code_alignment (t1.regs lr) ⇒
    (let a = FST (mc_conf.malloc_oracle k) in
     let c = SND (mc_conf.malloc_oracle k) in
     let sz = w2n (t1.regs mc_conf.ptr_reg) in
     let ok = malloc_ok mc_conf.malloc_arena (malloc_domain mst1) a sz in
     let res = if ok then a else 0w in
     let ms' = mc_conf.malloc_interfer k (res,ms2) in
       target_state_rel mc_conf.target
         (t1 with
           <|regs := (\r. if MEM r mc_conf.callee_saved_regs ∨
                             r = mc_conf.ptr_reg ∨
                             ¬(r < mc_conf.target.config.reg_count) ∨
                             MEM r mc_conf.target.config.avoid_regs
                          then (if r = mc_conf.ptr_reg then res else t1.regs r)
                          else mc_conf.target.get_reg ms' r);
             fp_regs := (\n. mc_conf.target.get_fp_reg ms' n);
             mem := (\b. if ok ∧ byte_align b ∈ malloc_span a sz
                         then get_byte b (c (byte_align b))
                                mc_conf.target.config.big_endian
                         else t1.mem b);
             mem_domain := (if ok then t1.mem_domain ∪ malloc_bytes {(a,sz)}
                            else t1.mem_domain);
             pc := t1.regs lr|>)
         ms')
Proof
  rw[malloc_interfer_ok_def]
  \\ first_x_assum (drule_all_then (qspec_then `k` mp_tac))
  \\ Cases_on `mc_conf.malloc_oracle k` \\ simp[]
  \\ strip_tac
  \\ fs[target_state_rel_def]
  \\ rw[] \\ gvs[malloc_bytes_def, malloc_domain_def]
QED

Theorem free_interfer_ok_spec[local]:
  free_interfer_ok pc mc_conf ∧
  lr = (case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n) ⇒
  ∀ms2 t1 k a n mst1.
    mc_conf.prog_addresses ∪ malloc_bytes mst1 = t1.mem_domain ∧
    (a,n) ∈ mst1 ∧ t1.regs mc_conf.ptr_reg = a ∧
    target_state_rel mc_conf.target
      (t1 with pc := pc - n2w (4 * ffi_offset)) ms2 ∧
    aligned mc_conf.target.config.code_alignment (t1.regs lr) ⇒
    (let ms' = mc_conf.free_interfer k ms2 in
       target_state_rel mc_conf.target
         (t1 with
           <|regs := (\r. if MEM r mc_conf.callee_saved_regs ∨
                             ¬(r < mc_conf.target.config.reg_count) ∨
                             MEM r mc_conf.target.config.avoid_regs
                          then t1.regs r
                          else mc_conf.target.get_reg ms' r);
             fp_regs := (\n. mc_conf.target.get_fp_reg ms' n);
             mem_domain := mc_conf.prog_addresses ∪
                           malloc_bytes (mst1 DELETE (a,n));
             pc := t1.regs lr|>)
         ms')
Proof
  rw[free_interfer_ok_def]
  \\ first_x_assum (drule_all_then (qspec_then `k` mp_tac))
  \\ strip_tac
  \\ fs[target_state_rel_def]
  \\ rw[] \\ gvs[]
QED

Theorem IMP_state_rel_make_init[local]:
  good_code mc_conf.target.config LN (code: sec list) ∧
   mc_conf_ok mc_conf ∧
   (no_share_mem_inst code ==>
     compiler_oracle_ok coracle labs (LENGTH (prog_to_bytes code2)) mc_conf.target.config mc_conf.ffi_names) ∧
   list_subset (FILTER (\x. ∃s. x= ExtCall s) $
      find_ffi_names code) $ TAKE i mc_conf.ffi_names ∧
   remove_labels clock mc_conf.target.config 0 LN (TAKE i mc_conf.ffi_names) code =
      SOME (code2,labs) /\
   good_init_state mc_conf ms (prog_to_bytes code2)
      cbspace t m dm sdm /\
   dm <> {} /\
   get_shmem_info code2 0 [] [] = (new_ffi_names, shmem_info) /\
   new_shmem_info = MAP (\rec. rec with
    <|entry_pc:= w2n (mc_conf.target.get_pc ms) + rec.entry_pc
     ;exit_pc:= w2n (mc_conf.target.get_pc ms) + rec.exit_pc|>) shmem_info /\
   DROP i mc_conf.ffi_names = new_ffi_names /\
   mmio_pcs_min_index mc_conf.ffi_names = SOME i /\
   MAP (\rec. rec.entry_pc) new_shmem_info = DROP i (MAP w2n mc_conf.ffi_entry_pcs) /\
   (mc_conf.mmio_info = ZIP (GENLIST (λindex. index + i) (LENGTH new_shmem_info),
                              (MAP (\rec. (rec.nbytes,
                                Addr rec.addr_reg rec.addr_off,
                                rec.reg, n2w rec.exit_pc)) new_shmem_info))) /\
   no_install_or_no_share_mem code mc_conf.ffi_names /\
   (!bn. bn < cbspace ==>
      ~MEM (n2w bn + n2w (LENGTH (prog_to_bytes code2)) +
             mc_conf.target.get_pc ms) (TAKE i mc_conf.ffi_entry_pcs))
   ==>
   state_rel ((mc_conf: ('a,'state,'b) machine_config),code2,labs,
       mc_conf.target.get_pc ms)
     (make_init mc_conf (ffi:'ffi ffi_state) t m dm sdm ms code
      (compile_lab mc_conf.target.config)
      (mc_conf.target.get_pc ms+n2w(LENGTH(prog_to_bytes code2))) cbspace coracle) t ms
Proof
  rw[] \\ drule $ GEN_ALL remove_labels_thm
  \\ impl_tac >- (
    fs[good_code_def,mc_conf_ok_def]
    \\ rw[lab_lookup_def]>>
    TOP_CASE_TAC>>fs[lookup_def])
  \\ qabbrev_tac `new_shmem_info=MAP (\rec. rec with
      <|entry_pc:=w2n (mc_conf.target.get_pc ms) + rec.entry_pc
       ;exit_pc:=w2n (mc_conf.target.get_pc ms) + rec.exit_pc|>) shmem_info`
  \\ rw[]
  \\ fs[state_rel_def,
        word_loc_val_def,
        make_init_def,
        good_init_state_def,
        mc_conf_ok_def,
        compiler_oracle_ok_def,
        target_configured_def,
        good_code_def,
        start_pc_ok_def,
        mem_addresses_def,
        malloc_bytes_def]
  \\ rfs[]
  \\ conj_tac >- suspend "ISR1"
  \\ conj_tac >- suspend "ISR2"
  \\ conj_tac >- suspend "ISR3"
  \\ conj_tac >- suspend "ISR4"
  \\ conj_tac >- suspend "ISR5"
  \\ conj_tac >- suspend "ISR6"
  \\ conj_tac >- suspend "ISR7"
  \\ conj_tac >- suspend "ISR8"
  \\ conj_tac >- suspend "ISR9"
  \\ conj_tac >- suspend "ISR10"
  \\ conj_tac >- suspend "ISR11"
  \\ conj_tac >- suspend "ISR12"
  \\ conj_tac >- suspend "ISR13"
  \\ conj_tac >- suspend "ISR14"
  \\ conj_tac >- suspend "ISR15"
  \\ conj_tac >- suspend "ISR16"
  \\ conj_tac >- suspend "ISR17" >- suspend "ISR18"
QED

Resume IMP_state_rel_make_init[ISR1]:
  fs[Abbr ‘new_shmem_info’]>>
  fs[MAP_MAP_o,o_DEF]>>
  qmatch_goalsub_abbrev_tac ‘ZIP (l1,MAP ff _)’>>
  ‘LENGTH l1 = LENGTH (MAP ff shmem_info)’ by fs[Abbr ‘l1’,LENGTH_GENLIST]>>
  fs[ALOOKUP_ZIP_MAP_SND]>>
  `LENGTH shmem_info = LENGTH (DROP i (MAP w2n mc_conf.ffi_entry_pcs))`
    by (qpat_assum `MAP _ shmem_info = DROP _ _` (fn h => assume_tac (Q.AP_TERM `LENGTH` h))>>
        gvs[LENGTH_MAP,LENGTH_DROP])>>
  rw[Abbr ‘l1’]
  >- (‘shmem_info ≠ []’ by (strip_tac>>fs[])>>
      irule_at Any ALOOKUP_ALL_DISTINCT_MEM>>
      simp[MEM_ZIP,MAP_ZIP,ALL_DISTINCT_GENLIST,EL_GENLIST]>>
      qexists_tac ‘index - i’>>
      reverse conj_asm1_tac>- fs[EL_GENLIST]>>fs[LENGTH_MAP,LENGTH_DROP])>>
  rewrite_tac[ALOOKUP_FAILS]>>
  rpt strip_tac>>
  gvs[NOT_LESS,NOT_LESS_EQUAL,MEM_ZIP]
QED

Resume IMP_state_rel_make_init[ISR2]:
  rpt strip_tac
  \\ irule (REWRITE_RULE [post_ffi_asm_def] ffi_interfer_ok_post_ffi_asm)
  \\ rpt conj_tac \\ fs[]
  >- (drule mmio_pcs_min_index_is_SOME \\ gvs[])
  >- (qexistsl [‘bytes’,‘bytes2’,‘mst’] \\ fs[malloc_bytes_def]
      \\ conj_tac
      >- (imp_res_tac evaluatePropsTheory.call_FFI_LENGTH \\ simp[])
      \\ strip_tac \\ gvs[call_FFI_def, AllCaseEqs()])
  \\ qexists_tac `mc_conf.target.get_pc ms` \\ fs[] \\ fs[Once WORD_ADD_COMM]
  \\ qexists_tac `mc_conf.target.get_pc ms`
  \\ simp[]
QED

Resume IMP_state_rel_make_init[ISR3]:
  rpt strip_tac
  \\ irule (SIMP_RULE (srw_ss()) [post_install_asm_def,post_ffi_asm_def,
                                  LET_THM,UPDATE_COND_PUSH]
              install_interfer_ok_post_install_asm)
  \\ simp[]
  \\ conj_tac >- (qexists_tac `mst` \\ fs[malloc_bytes_def])
  \\ qexistsl_tac [`cbspace`,`mc_conf.target.get_pc ms`]
  \\ simp[]
QED

Resume IMP_state_rel_make_init[ISR4]:
  ntac 2 strip_tac >>
  pairarg_tac >> fs[]>>
  drule_then assume_tac code_similar_sym >>
  drule_all_then assume_tac code_similar_IMP_both_no_share_mem >>
  fs[] >>
  qpat_x_assum`!k. _ (coracle k)`(qspec_then`k` assume_tac)>>rfs[]>>
  strip_tac>>fs[]
QED

Resume IMP_state_rel_make_init[ISR5]:
  metis_tac[EVEN,all_enc_ok_prog_to_bytes_EVEN]
QED

Resume IMP_state_rel_make_init[ISR6]:
  metis_tac[list_subset_TAKE,list_subset_trans]
QED

Resume IMP_state_rel_make_init[ISR7]:
  metis_tac[EVEN,all_enc_ok_prog_to_bytes_EVEN]
QED

Resume IMP_state_rel_make_init[ISR8]:
  imp_res_tac mmio_pcs_min_index_is_SOME>>
  rpt strip_tac>>fs[]>>
  fs[get_ffi_index_def,backendPropsTheory.the_eqn]>>
  imp_res_tac find_index_MEM>>
  first_x_assum $ qspecl_then [‘0’] assume_tac>>gvs[]
QED

Resume IMP_state_rel_make_init[ISR9]:
  simp[word_loc_val_byte_def,case_eq_thms]
  \\ metis_tac[SUBSET_DEF,word_loc_val_def]
QED

Resume IMP_state_rel_make_init[ISR10]:
  metis_tac[word_add_n2w]
QED

Resume IMP_state_rel_make_init[ISR11]:
  simp[bytes_in_mem_def]
QED

Resume IMP_state_rel_make_init[ISR12]:
  rpt strip_tac >>
  `MAP (\rec. n2w rec.entry_pc) new_shmem_info = DROP i (mc_conf.ffi_entry_pcs : 'a word list)` by (
    qpat_x_assum `MAP _ new_shmem_info = DROP i (MAP w2n _)` (fn h =>
      mp_tac (AP_TERM ``MAP (n2w:num -> 'a word)`` h)) >>
    simp[MAP_MAP_o, o_DEF, n2w_w2n, MAP_DROP]) >>
  qpat_x_assum `!bn. bn < cbspace ==> _` $ imp_res_tac >>
  gvs[MEM_EL] >>
  drule_then assume_tac $ cj 1 mmio_pcs_min_index_is_SOME>>
  gvs[LENGTH_TAKE] >>
  first_x_assum $ qspec_then`n` assume_tac >>
  Cases_on `n < i`
  >- gvs[EL_TAKE] >>
  `i <= n` by decide_tac >>
  gvs[] >>
  drule get_shmem_info_thm >>
  disch_then $ qspecl_then [`0`,`[]`,`[]`] assume_tac >>
  gvs[UNZIP_MAP,MAP_GENLIST,combinTheory.o_DEF,ZIP_MAP_FST_SND_EQ,MAP_MAP_o,
    Abbr`new_shmem_info`,EL_MAP] >>
  qspecl_then [`n - i`, `i`,`mc_conf.ffi_entry_pcs`]
    assume_tac $ GSYM EL_DROP >>
  gvs[] >>
  pop_assum kall_tac >>
  qpat_x_assum `_ = DROP i mc_conf.ffi_entry_pcs` $ assume_tac o GSYM >>
  fs[GSYM word_add_n2w]>>
  qmatch_assum_abbrev_tac `DROP i mc_conf.ffi_entry_pcs = MAP offset_func flatten_genlist` >>
  gvs[] >>
  `n - i < LENGTH (MAP offset_func flatten_genlist)` by (
    qpat_x_assum `DROP i mc_conf.ffi_entry_pcs = _` $ assume_tac o GSYM >>
    asm_rewrite_tac[LENGTH_DROP] >>
    simp[]
  ) >>
  gvs[EL_MAP,Abbr`offset_func`] >>
  drule_all genlist_line_to_info_entry_pc_max >>
  strip_tac >>
  drule_then (qspec_then `n-i` assume_tac) $ iffLR EVERY_EL >>
  gvs[Abbr`flatten_genlist`] >>
  qmatch_asmsub_abbrev_tac `entry_pc' < pos_val _ _ _` >>
  drule_then (fn t =>
    gvs[t,addressTheory.word_arith_lemma1]) $
    GEN_ALL pos_val_num_pcs
QED

Resume IMP_state_rel_make_init[ISR13]:
  drule pos_val_0 \\ simp[]
QED

Resume IMP_state_rel_make_init[ISR14]:
  metis_tac[code_similar_sec_labels_ok]
QED

Resume IMP_state_rel_make_init[ISR15]:
  fs[ffi_interfer_ok_def]
  \\ gvs[share_mem_state_rel_def]
  \\ rpt strip_tac
  \\ gvs[IMP_CONJ_THM, AND_IMP_INTRO]
  \\ first_x_assum $ qspecl_then [`ms2`, `k`, `index`, `new_bytes`, `t1`, `B`, `C`, `mst`] mp_tac
  \\ gvs[] >> strip_tac>>fs[]>>
  drule mmio_pcs_min_index_is_SOME>>
  strip_tac>>fs[]>>
  first_x_assum $ qspec_then ‘index’ assume_tac>>gvs[]>>
  TOP_CASE_TAC>>fs[]
QED

Resume IMP_state_rel_make_init[ISR16]:
  simp[share_mem_domain_code_rel_def]
  \\ fs[MAP_MAP_o,o_DEF,ELIM_UNCURRY]
  \\ drule $ GEN_ALL get_shmem_info_ok_lemma
  \\ disch_then $ qspecl_then [
      `w2n (mc_conf.target.get_pc ms)`,`new_shmem_info`,`mc_conf.ffi_names`,
      `TAKE i mc_conf.ffi_names`] mp_tac
  \\ gvs[]
  \\ impl_tac
  >- (
    drule mmio_pcs_min_index_is_SOME >>
    strip_tac >>
    reverse $ rw[EVERY_EL]
   >- (
      qpat_abbrev_tac `info = get_shmem_info _ _ _ _` >>
      first_x_assum $ assume_tac o GSYM o ONCE_REWRITE_RULE[markerTheory.Abbrev_def] >>
      Cases_on `info` >>
      drule $ GEN_ALL get_shmem_info_PREPEND >>
      gvs[] >>
      strip_tac >>
      drule $ GEN_ALL get_shmem_info_init_pc_offset >>
      disch_then $ qspec_then `w2n (mc_conf.target.get_pc ms)` mp_tac >>
      strip_tac >>
      gvs[markerTheory.Abbrev_def] >>
      metis_tac[TAKE_DROP] ) >>
    first_x_assum $ mp_tac o GSYM >>
    spose_not_then assume_tac >>fs[]>>
    qpat_x_assum`∀s. EL _ (TAKE i mc_conf.ffi_names) ≠ _` $ mp_tac >>
    fs[EL_TAKE]
  )
  \\ rw[]
  >- (
    qpat_x_assum `!pc op re a inst len. asm_fetch_aux _ _ = _ ==> ?i._` $ imp_res_tac
    \\ qexists `index + i`
    \\ drule find_index_LESS_LENGTH
    \\ fs[GSYM word_add_n2w]
    \\ `LENGTH (MAP (\rec. (n2w rec.entry_pc):'a word) new_shmem_info) =
        LENGTH mc_conf.ffi_entry_pcs - i`
          by (qpat_x_assum `MAP _ new_shmem_info = DROP _ _` (fn h =>
                assume_tac (Q.AP_TERM `LENGTH` h)) >>
              gvs[LENGTH_MAP,LENGTH_DROP])
    \\ fs[LENGTH_MAP,LESS_SUB_ADD_LESS,EL_MAP,LENGTH_TAKE]
    \\ strip_tac
    \\ `find_index (n2w (pos_val pc 0 code2) + mc_conf.target.get_pc ms)
          (DROP i mc_conf.ffi_entry_pcs) 0 = SOME index` by (
      ONCE_REWRITE_TAC[GSYM find_index_MAP_w2n] >>
      simp[MAP_DROP] >>
      `w2n (mc_conf.target.get_pc ms) + pos_val pc 0 code2 < dimword(:'a)` by (
        drule find_index_is_MEM >> strip_tac >>
        imp_res_tac MEM_DROP_IMP >>
        fs[MEM_MAP] >> metis_tac[w2n_lt]) >>
      ONCE_REWRITE_TAC[GSYM n2w_w2n |> Q.ISPEC `mc_conf.target.get_pc ms`] >>
      rewrite_tac[word_add_n2w, w2n_n2w] >>
      `pos_val pc 0 code2 < dimword(:'a)` by fs[] >>
      simp[] >>
      ONCE_REWRITE_TAC[ADD_COMM] >>
      first_x_assum ACCEPT_TAC)
    \\ drule find_index_shift >> fs[]
    \\ disch_then $ qspec_then `i` assume_tac
    \\ `~MEM (n2w (pos_val pc 0 code2) + mc_conf.target.get_pc ms)
          (TAKE i mc_conf.ffi_entry_pcs)` by (
      `LENGTH (prog_to_bytes code2) < dimword(:'a)` by gvs[] >>
      drule $ GEN_ALL asm_fetch_NOT_ffi_entry_pcs >>
      rpt $ disch_then $ drule_at Any >>
      disch_then $ qspec_then `0` mp_tac >>
      simp[line_bytes_def, line_length_def] >>
      impl_tac >- (
        drule $ GEN_ALL enc_ok_LENGTH_GT_0 >>
        drule_all $ GEN_ALL all_enc_ok_asm_fetch_aux_IMP_line_ok >>
        gvs[line_ok_def,line_length_def,enc_with_nop_thm] >>
        rpt strip_tac >> gvs[] >>
        first_x_assum $ qspec_then `Inst (Mem op re a)` assume_tac >> gvs[]) >>
      metis_tac[WORD_ADD_COMM, WORD_ADD_ASSOC])
    \\ `find_index (n2w (pos_val pc 0 code2) + mc_conf.target.get_pc ms)
          (TAKE i mc_conf.ffi_entry_pcs) 0 = NONE` by
      fs[GSYM find_index_NOT_MEM]
    \\ qspecl_then [
        `TAKE i (mc_conf: ('a,'state,'b) machine_config).ffi_entry_pcs`,
        `DROP i (mc_conf: ('a,'state,'b) machine_config).ffi_entry_pcs`,
        `n2w (pos_val pc 0 code2) + (mc_conf.target.get_pc ms: 'a word)`,
        `0`] assume_tac find_index_APPEND
    \\ gvs[AllCaseEqs()]
    \\ gvs[ELIM_UNCURRY,shmem_info_num_component_equality]>>
    irule ALOOKUP_ALL_DISTINCT_MEM>>
    qmatch_goalsub_abbrev_tac `ZIP (l1, l2)`>>
    `LENGTH l1 = LENGTH l2` by (unabbrev_all_tac>>fs[LENGTH_GENLIST,LENGTH_MAP])>>
    fs[MAP_ZIP,MEM_ZIP]>>unabbrev_all_tac>>fs[]>>
    fs[ALL_DISTINCT_GENLIST]>>fs[MAP_MAP_o,o_DEF]>>gvs[]>>simp[EL_MAP]>>
    qexists_tac `index`>>fs[EL_MAP]>>
    fs[EL_GENLIST]>>
    Cases_on `a` >> simp[n2w_w2n] >>
    rewrite_tac[GSYM word_add_n2w] >> simp[n2w_w2n])
  >- (
    qpat_x_assum `!pc line. asm_fetch_aux _ _ = _ /\ _ ==> _` imp_res_tac
    \\ simp[IN_DISJOINT] >> rpt strip_tac >> spose_not_then assume_tac >> gvs[]
    \\ `LENGTH (prog_to_bytes code2) < dimword(:'a)` by gvs[]
    (* TAKE case: asm_fetch_NOT_ffi_entry_pcs *)
    \\ `~MEM (mc_conf.target.get_pc ms + n2w a + n2w (pos_val pc 0 code2))
         (TAKE i mc_conf.ffi_entry_pcs)` by (
      irule asm_fetch_NOT_ffi_entry_pcs >> gvs[] >> metis_tac[])
    (* Get MEM in DROP via TAKE_DROP *)
    \\ `MEM (mc_conf.target.get_pc ms + n2w a + n2w (pos_val pc 0 code2))
         (DROP i mc_conf.ffi_entry_pcs)` by (
      ONCE_REWRITE_TAC[WORD_ADD_COMM] >>
      qpat_x_assum `MEM _ _` mp_tac >>
      `mc_conf.ffi_entry_pcs = TAKE i mc_conf.ffi_entry_pcs ++ DROP i mc_conf.ffi_entry_pcs`
        by simp[TAKE_DROP] >>
      pop_assum (fn h => ONCE_REWRITE_TAC[h]) >>
      rewrite_tac[MEM_APPEND] >> strip_tac >> gvs[])
    (* Get w2n version in DROP *)
    \\ `MEM (w2n (mc_conf.target.get_pc ms + n2w a + n2w (pos_val pc 0 code2)))
         (DROP i (MAP w2n mc_conf.ffi_entry_pcs))` by (
      rewrite_tac[GSYM MAP_DROP] >>
      irule MEM_MAP_f >> first_x_assum ACCEPT_TAC)
    (* w2n x >= w2n(get_pc ms) from new_shmem_info structure *)
    \\ `w2n (mc_conf.target.get_pc ms) <=
       w2n (mc_conf.target.get_pc ms + n2w a + n2w (pos_val pc 0 code2))` by (
      qpat_x_assum `MEM _ (DROP i (MAP w2n _))` mp_tac >>
      qpat_x_assum `MAP _ new_shmem_info = DROP i _` (SUBST1_TAC o GSYM) >>
      qpat_x_assum `Abbrev (new_shmem_info = _)` mp_tac >>
      simp[markerTheory.Abbrev_def] >> strip_tac >>
      ASM_REWRITE_TAC[] >>
      simp[MAP_MAP_o, o_DEF, MEM_MAP] >>
      strip_tac >> simp[])
    (* a + pos_val < LENGTH prog *)
    \\ `a + pos_val pc 0 code2 < LENGTH (prog_to_bytes code2)` by (
      imp_res_tac asm_fetch_aux_pos_val_SUC >>
      pop_assum $ qspec_then `0` assume_tac >>
      drule pos_val_bound >>
      disch_then $ qspecl_then [`pc+1`,`0`] assume_tac >>
      gvs[])
    (* Apply DISJOINT to get contradiction *)
    \\ qpat_x_assum `DISJOINT _ _` (mp_tac o REWRITE_RULE[DISJOINT_ALT])
    \\ disch_then $ qspec_then `w2n (mc_conf.target.get_pc ms + n2w a + n2w (pos_val pc 0 code2))` mp_tac
    \\ impl_tac >- (
      rewrite_tac[GSYM MAP_DROP] >>
      irule MEM_MAP_f >> first_x_assum ACCEPT_TAC)
    \\ strip_tac >> pop_assum mp_tac >> simp[]
    \\ qexists_tac `a` >> simp[]
    (* Prove w2n equality: w2n(n2w a + n2w(pos_val) + get_pc ms) = a + (w2n(pc) + pos_val) *)
    \\ ONCE_REWRITE_TAC[WORD_ADD_COMM] >> rewrite_tac[word_add_n2w]
    \\ `a + pos_val pc 0 code2 < dimword(:'a)` by fs[]
    \\ DEP_REWRITE_TAC[w2n_add_2] >> simp[w2n_n2w]
    (* Show no overflow: a + pos_val + w2n(pc) < dimword *)
    \\ spose_not_then assume_tac >> gvs[NOT_LESS]
    \\ qpat_x_assum `w2n _ <= _` mp_tac >> simp[NOT_LESS_EQUAL]
    \\ ONCE_REWRITE_TAC[WORD_ADD_COMM] >> rewrite_tac[word_add_n2w]
    \\ simp[word_add_def, w2n_n2w]
    \\ `w2n (mc_conf.target.get_pc ms) < dimword(:'a)` by simp[w2n_lt]
    \\ `a + (w2n (mc_conf.target.get_pc ms) + pos_val pc 0 code2) < 2 * dimword(:'a)` by fs[]
    \\ `(a + (w2n (mc_conf.target.get_pc ms) + pos_val pc 0 code2)) MOD dimword(:'a) =
       a + (w2n (mc_conf.target.get_pc ms) + pos_val pc 0 code2) - dimword(:'a)` by (
      `0 < dimword(:'a)` by simp[] >>
      drule_all SUB_MOD >> strip_tac >>
      `a + (w2n (mc_conf.target.get_pc ms) + pos_val pc 0 code2) - dimword(:'a) < dimword(:'a)` by fs[] >>
      imp_res_tac LESS_MOD >> fs[])
    \\ simp[] >> fs[])
QED

Resume IMP_state_rel_make_init[ISR17]:
  drule_then (drule_then irule) $ GEN_ALL code_similar_IMP_both_no_install_or_no_share_mem
QED

Resume IMP_state_rel_make_init[ISR18]:
  rewrite_tac[malloc_rel_def]
  \\ fs[]
  \\ rpt conj_tac
  >- (rw[IN_DISJOINT] \\ CCONTR_TAC \\ fs[]
      \\ `byte_aligned x` by metis_tac[IN_DEF]
      \\ `byte_align x = x` by fs[byte_aligned_def, byte_align_def, aligned_def]
      \\ qpat_x_assum `∀b. byte_align b ∈ mc_conf.malloc_arena ⇒ _`
           (qspec_then `x` mp_tac)
      \\ fs[SUBSET_DEF])
  >- (`∃x. x ∈ dm` by fs[MEMBER_NOT_EMPTY]
      \\ Cases_on `byte_aligned x`
      >- (drule_all byte_aligned_add_1w \\ strip_tac
          \\ qexists_tac `x + 1w` \\ simp[]
          \\ `byte_align x = x` by fs[byte_aligned_def, byte_align_def, aligned_def]
          \\ strip_tac
          \\ qpat_x_assum `∀b. byte_align b ∈ mc_conf.malloc_arena ⇒ _`
               (qspec_then `x` mp_tac)
          \\ fs[SUBSET_DEF])
      \\ qexists_tac `x` \\ simp[]
      \\ strip_tac
      \\ qpat_x_assum `∀b. byte_align b ∈ mc_conf.malloc_arena ⇒ _` drule
      \\ fs[SUBSET_DEF])
  >- (`mc_conf.target.get_pc ms + -n2w (3 * ffi_offset) = mc_conf.malloc_pc` by
        metis_tac[WORD_ADD_COMM]
      \\ drule_then (qspec_then `case mc_conf.target.config.link_reg of
                                   NONE => 0 | SOME n => n` mp_tac)
           malloc_interfer_ok_spec
      \\ simp[])
  \\ `mc_conf.target.get_pc ms + -n2w (4 * ffi_offset) = mc_conf.free_pc` by
       metis_tac[WORD_ADD_COMM]
  \\ drule_then (qspec_then `case mc_conf.target.config.link_reg of
                               NONE => 0 | SOME n => n` mp_tac)
       free_interfer_ok_spec
  \\ simp[]
QED

Finalise IMP_state_rel_make_init;

Theorem make_init_simp[simp]:
  (make_init a b f g h i j k l m n p).ffi = b ∧
  (make_init a b f g h i j k l m n p).pc = 0 ∧
  (make_init a b f g h i j k l m n p).code = k
Proof
  EVAL_TAC
QED

Theorem semantics_make_init =
  machine_sem_EQ_sem |> SPEC_ALL |> REWRITE_RULE [GSYM AND_IMP_INTRO]
  |> UNDISCH |> REWRITE_RULE []
  |> SIMP_RULE std_ss [init_ok_def,PULL_EXISTS,GSYM CONJ_ASSOC,GSYM AND_IMP_INTRO]
  |> SPEC_ALL |> Q.GEN `s1` |> Q.GEN `p`
  |> Q.GEN `t1` |> Q.SPEC `t`
  |> Q.SPEC `(mc_conf: ('a,'state,'b) machine_config).target.get_pc ms`
  |> Q.SPEC `make_init (mc_conf: ('a,'state,'b) machine_config)
       ffi t m dm sdm (ms:'state) code
       (compile_lab mc_conf.target.config) (mc_conf.target.get_pc ms + (n2w (LENGTH (prog_to_bytes (code2:labLang$prog)))))
       cbspace coracle`
  |> SIMP_RULE std_ss [make_init_simp]
  |> MATCH_MP (MATCH_MP IMP_LEMMA IMP_state_rel_make_init)
  |> DISCH_ALL |> REWRITE_RULE [AND_IMP_INTRO,GSYM CONJ_ASSOC]
  |> REWRITE_RULE [oracle_tie_make_init]

Theorem make_init_filter_skip:
   semantics
    (make_init mc_conf ffi t m dm sdm ms (filter_skip code)
       (compile_lab mc_conf.target.config) cbpos cbspace((λ(a,b). (a,filter_skip b)) o coracle)) =
   semantics
    (make_init mc_conf ffi t m dm sdm ms code
      (λc p. (compile_lab mc_conf.target.config) c (filter_skip p)) cbpos cbspace coracle)
Proof
  match_mp_tac (filter_skip_semantics)>>
  rw[]>>
  simp[make_init_def]>>
  qexists_tac`compile_lab`>>fs[]
QED

(* TODO: move *)
Theorem find_ffi_names_filter_skip:
   !code. find_ffi_names (filter_skip code) = find_ffi_names code
Proof
  recInduct find_ffi_names_ind
  \\ fs [lab_filterTheory.filter_skip_def,find_ffi_names_def]
  \\ rpt strip_tac \\ every_case_tac
  \\ fs [lab_filterTheory.not_skip_def,find_ffi_names_def]
QED

Theorem all_enc_ok_pre_filter_skip[local]:
  ∀code c.
  all_enc_ok_pre c code ⇒
  all_enc_ok_pre c (filter_skip code)
Proof
  Induct>>TRY(Cases)>>fs[lab_filterTheory.filter_skip_def]>>rw[]>>
  Induct_on`l`>>fs[]>>rw[]
QED

Theorem MAP_Section_num_filter_skip[simp]:
   ∀code. MAP Section_num (filter_skip code) = MAP Section_num code
Proof
  Induct \\ simp[lab_filterTheory.filter_skip_def]
  \\ Cases \\ fs[lab_filterTheory.filter_skip_def]
QED

Theorem filter_skip_extract_labels[simp]:
   ∀code. MAP (extract_labels o Section_lines) (filter_skip code) =
   MAP (extract_labels o Section_lines) code
Proof
  Induct \\ simp[lab_filterTheory.filter_skip_def]
  \\ Cases \\ fs[lab_filterTheory.filter_skip_def] \\
  Induct_on`l` \\ fs[] \\
  Cases \\ fs[lab_filterTheory.not_skip_def] \\
  every_case_tac \\ fs[]
QED

Theorem get_code_labels_filter_skip[simp]:
   ∀code. get_code_labels (filter_skip code) = get_code_labels code
Proof
  recInduct lab_filterTheory.filter_skip_ind
  \\ rw[lab_filterTheory.filter_skip_def, get_code_labels_cons]
  \\ rw[sec_get_code_labels_def, LIST_TO_SET_FILTER]
  \\ AP_THM_TAC \\ AP_TERM_TAC
  \\ AP_TERM_TAC \\ AP_TERM_TAC
  \\ rw[Once EXTENSION, EQ_IMP_THM, PULL_EXISTS]
  >- metis_tac[]
  \\ asm_exists_tac \\ rw[]
  \\ fs[lab_filterTheory.not_skip_def]
  \\ CASE_TAC \\ fs[]
QED

Theorem get_labels_filter_skip[simp]:
   ∀code. get_labels (filter_skip code) = get_labels code
Proof
  recInduct lab_filterTheory.filter_skip_ind
  \\ rw[lab_filterTheory.filter_skip_def, get_labels_def]
  \\ rw[sec_get_labels_def, LIST_TO_SET_FILTER]
  \\ AP_THM_TAC \\ AP_TERM_TAC
  \\ rw[Once EXTENSION, EQ_IMP_THM, PULL_EXISTS]
  >- metis_tac[]
  \\ asm_exists_tac \\ rw[]
  \\ fs[lab_filterTheory.not_skip_def]
  \\ CASE_TAC \\ fs[line_get_labels_def]
QED

Theorem implements_intro_gen:
   (b /\ x <> Fail ==> y = {x}) ==> b ==> implements' T y {x}
Proof
  fs[semanticsPropsTheory.implements'_def,
     semanticsPropsTheory.extend_with_resource_limit'_def]
QED

Theorem find_ffi_names_ALL_DISTINCT:
    ∀code. ALL_DISTINCT (find_ffi_names code)
Proof
  ho_match_mp_tac find_ffi_names_ind>>rw[find_ffi_names_def]>>
  TOP_CASE_TAC>>fs[find_ffi_names_def]>>
  TOP_CASE_TAC>>fs[find_ffi_names_def]>>
  fs[list_add_if_fresh_thm]>>
  IF_CASES_TAC>>fs[ALL_DISTINCT_APPEND]
QED

Theorem not_not_skip_IMP_Skip[local]:
  ~not_skip inst' ==> ?l n. inst' = Asm (Asmi (Inst Skip)) l n
Proof
  gvs[DefnBase.one_line_ify NONE lab_filterTheory.not_skip_def] >>
  rpt TOP_CASE_TAC
QED

Theorem asm_fetch_aux_filter_skip:
!code p.
  asm_fetch_aux p (filter_skip code) = SOME inst' /\
  not_skip inst' ==>
  ?p'. asm_fetch_aux p' code = SOME inst'
Proof
  ho_match_mp_tac num_pcs_ind >>
  gvs[asm_fetch_aux_def,lab_filterTheory.filter_skip_def] >>
  rw[DefnBase.one_line_ify NONE is_Label_def] >>
  CASE_TAC
  >- (gvs[lab_filterTheory.not_skip_def,asm_fetch_aux_def] >> metis_tac[])
  >- (
    gvs[asm_fetch_aux_def] >>
    rpt $ last_x_assum mp_tac >>
    IF_CASES_TAC
    >- (gvs[] >- metis_tac[]) >>
    gvs[] >>
    rpt strip_tac >>
    res_tac >>
    qexists `p'+1` >>
    gvs[]
  )
  >- (
    gvs[asm_fetch_aux_def] >>
    rpt $ last_x_assum mp_tac >>
    IF_CASES_TAC
    >- metis_tac[] >>
    gvs[asm_fetch_aux_def] >>
    rpt strip_tac >>
    res_tac >>
    qexists `p'+1` >>
    gvs[]
  )
  >- gvs[lab_filterTheory.not_skip_def,asm_fetch_aux_def]
  >- (
    drule_then assume_tac not_not_skip_IMP_Skip >>
    gvs[] >>
    res_tac >>
    qexists `p'+1` >>
    gvs[]
  )
  >- gvs[lab_filterTheory.not_skip_def,asm_fetch_aux_def]
QED

Theorem IMP_asm_fetch_aux_filter_skip:
  !p code i.
    asm_fetch_aux p code = SOME i /\ not_skip i ==>
    ?p'. asm_fetch_aux p' (filter_skip code) = SOME i
Proof
  ho_match_mp_tac asm_fetch_aux_ind >>
  rw[asm_fetch_aux_def,lab_filterTheory.filter_skip_def]
  >- (
    simp[AllCaseEqs()] >>
    metis_tac[]) >>
  first_x_assum $ drule_all >>
  rw[] >>
  irule_at (Pos hd) EQ_TRANS >>
  first_x_assum $ irule_at (Pos last) >>
  qexists `p'+1` >>
  simp[]
QED

Theorem no_share_mem_filter_skip:
  no_share_mem_inst (filter_skip code) <=> no_share_mem_inst code
Proof
  eq_tac >- (
    gvs[no_share_mem_inst_def] >>
    spose_not_then assume_tac >>
    rw[] >>
    last_x_assum mp_tac >>
    simp[] >>
    drule IMP_asm_fetch_aux_filter_skip >>
    simp[lab_filterTheory.not_skip_def] >>
    metis_tac[]) >>
  gvs[no_share_mem_inst_def] >>
  rw[] >>
  spose_not_then assume_tac >>
  last_x_assum mp_tac >>
  fs[] >>
  drule asm_fetch_aux_filter_skip >>
  gvs[lab_filterTheory.not_skip_def] >>
  metis_tac[]
QED


Theorem all_pc_adjust_pc:
!code p.
  p < num_pcs (filter_skip code) ==>
  ?k. adjust_pc k code = p
Proof
  ho_match_mp_tac num_pcs_ind >>
  gvs[num_pcs_def,lab_filterTheory.filter_skip_MAP] >>
  rw[]
  >- (
    first_x_assum $ drule_then assume_tac >>
    gvs[] >>
    qexists `k` >>
    Cases_on `k` >>
    rpt $ simp[Once adjust_pc_def]
  )
  >- (
    Cases_on `p`
    >- (
      qexists`0` >>
      rpt $ simp[Once adjust_pc_def]
    ) >>
    Cases_on `is_Label x` >>
    gvs[num_pcs_def]
    >- (
      first_x_assum $ drule_then assume_tac >>
      gvs[] >>
      Cases_on `k'`
      >- (
        spose_not_then kall_tac >>
        pop_assum mp_tac >>
        simp[Once adjust_pc_def]
      ) >>
      qexists`SUC n'`>>
      simp[Once adjust_pc_def]
    ) >>
    first_x_assum $ qspec_then `n` assume_tac >>
    gvs[] >>
    Cases_on `k'`
    >- (
      DEP_ONCE_REWRITE_TAC[adjust_pc_def] >>
      simp[] >>
      qexists `1` >>
      gvs[] >>
      simp[Once adjust_pc_def]
    ) >>
    qexists `SUC(SUC n)` >>
    simp[Once adjust_pc_def]
  ) >>
  Cases_on `is_Label x` >>
  gvs[] >>
  first_x_assum $ drule_then assume_tac >>
  gvs[]
  >- (
    Cases_on `k'`
    >- (
      qexists `0` >>
      rpt $ simp[Once adjust_pc_def]
    ) >>
    simp[Once adjust_pc_def] >>
    qexists `SUC n` >> gvs[]
  )
  >- (
    Cases_on `k'`
    >- (
      qexists `0` >>
      rpt $ simp[Once adjust_pc_def]
    ) >>
    simp[Once adjust_pc_def] >>
    qexists `SUC(SUC n)` >> gvs[]
  )
QED

Theorem no_install_or_no_share_mem_filter_skip:
  no_install_or_no_share_mem code ffi_names ==>
  no_install_or_no_share_mem (filter_skip code) ffi_names
Proof
  gvs[no_install_or_no_share_mem_def,no_install_def,no_share_mem_inst_def] >>
  rw[] >>
  gvs[]
  >- (
    disj1_tac >>
    rw[] >>
    spose_not_then assume_tac >>
    last_x_assum mp_tac >> simp[] >>
    drule_then assume_tac asm_fetch_SOME_IMP_LESS_num_pcs >>
    drule_then assume_tac all_pc_adjust_pc >>
    gvs[] >>
    metis_tac[asm_fetch_aux_eq]
  ) >>
  disj2_tac >>
  rw[] >>
  spose_not_then assume_tac >>
  last_x_assum mp_tac >> simp[] >>
  drule_then assume_tac asm_fetch_SOME_IMP_LESS_num_pcs >>
  drule_then assume_tac all_pc_adjust_pc >>
  gvs[] >>
  metis_tac[asm_fetch_aux_eq]
QED
(*
Theorem no_share_mem_inst_APPEND_IMP:
  no_share_mem_inst (l ++ sec_list) ==>
  no_share_mem_inst l /\ no_share_mem_inst sec_list
Proof
  simp[no_share_mem_inst_def] >>
  rw[] >>
  spose_not_then assume_tac >>
  last_x_assum mp_tac >>
  simp[] >>
  irule_at (Pos hd) EQ_TRANS >>
  first_assum $ irule_at (Pos last) >>
  irule_at (Pos hd) EQ_TRANS
  >- (
    irule_at (Pos last) asm_fetch_aux_APPEND1 >>
    drule asm_fetch_SOME_IMP_LESS_num_pcs >>
    metis_tac[]
  ) >>
  irule_at (Pos last) asm_fetch_aux_APPEND2 >>
  metis_tac[]
QED
*)
Theorem asm_fetch_aux_MEM:
  MEM x l /\ ~(is_Label x) ==>
  ?p. asm_fetch_aux p [Section n l md] = SOME x
Proof
  Induct_on `l` >>
  simp[asm_fetch_aux_def] >>
  rw[]
  >- (
    qexists `0` >>
    simp[]
  ) >>
  fs[] >>
  TOP_CASE_TAC
  >- metis_tac[] >>
  qexists `p+1` >>
  simp[]
QED
(*
Theorem no_share_mem_inst_EVERY:
  no_share_mem_inst sec_list =
  EVERY (
    (EVERY (\x. !op re a inst len.
       x <> (Asm (ShareMem op re a)) inst len)) o
    Section_lines) sec_list
Proof
  Induct_on `sec_list`
  >- (
    fs[no_share_mem_inst_def] >>
    simp[DefnBase.one_line_ify NONE asm_fetch_aux_def]) >>
  rw[] >>
  eq_tac
  >- (
    strip_tac >>
    pop_assum $ assume_tac o
      PURE_REWRITE_RULE[Once $
        Q.prove (`(x::y) = [x] ++ y`,simp[])] >>
    reverse conj_tac
    >- (
      drule no_share_mem_inst_APPEND_IMP >>
      simp[]) >>
    dxrule $ cj 1 no_share_mem_inst_APPEND_IMP >>
    pop_assum kall_tac >>
    simp[no_share_mem_inst_def] >>
    simp[DefnBase.one_line_ify NONE labLangTheory.Section_lines_def] >>
    TOP_CASE_TAC >>
    strip_tac >>
    spose_not_then assume_tac >>
    last_x_assum mp_tac >>
    fs[NOT_EVERY,o_DEF,EXISTS_MEM] >>
    simp[Once $ DefnBase.one_line_ify NONE asm_fetch_aux_def] >>
    TOP_CASE_TAC >>
    gvs[is_Label_def]
    >- (qexists `0` >>simp[]) >>
    TOP_CASE_TAC >>
    drule asm_fetch_aux_MEM >>
    simp[is_Label_def] >>
    strip_tac >>
    irule_at (Pos hd) EQ_TRANS >>
    first_assum $ irule_at (Pos last)
    >- metis_tac[] >>
    qexists `p + 1` >> simp[]
  ) >>
  rw[] >>
  PURE_REWRITE_TAC[Once $ Q.prove(`(x::y) = [x] ++ y`,simp[])] >>
  irule no_share_mem_APPEND >>
  reverse conj_tac >- metis_tac[] >>
  pop_assum kall_tac >>
  last_x_assum kall_tac >>
  first_x_assum mp_tac >>
  fs[DefnBase.one_line_ify NONE labLangTheory.Section_lines_def] >>
  TOP_CASE_TAC >>
  rw[no_share_mem_inst_def] >>
  spose_not_then assume_tac >>
  last_x_assum mp_tac >>
  simp[o_DEF,EXISTS_MEM] >>
  pop_assum mp_tac >>
  qid_spec_tac `p` >>
  Induct_on `l`
  >- simp[asm_fetch_aux_def] >>
  rw[] >>
  pop_assum mp_tac >>
  simp[asm_fetch_aux_def] >>
  TOP_CASE_TAC
  >- (
    strip_tac >>
    gvs[] >>
    metis_tac[]
  ) >>
  TOP_CASE_TAC >>
  metis_tac[]
QED

*)
Theorem find_ffi_names_EVERY:
  ∀code ls. find_ffi_names code = ls ⇒ EVERY (λx. ∃s. x = ExtCall s) ls
Proof
  recInduct find_ffi_names_ind>>
  rw[list_add_if_fresh_thm,find_ffi_names_def]>>fs[]>>
  CASE_TAC>>fs[]>>
  CASE_TAC>>fs[EVERY_MEM]>>
  IF_CASES_TAC>>fs[]>>
  rpt strip_tac>>fs[]
QED

(*
Theorem compile_lab_ffi_names_SOME:
  compile_lab c sec_list = SOME (bytes,c') /\
  c.ffi_names = SOME ffis /\
  EVERY (\x. x <> "MappedRead" /\ x <> "MappedWrite") ffis ==>
  ?ffi_names. c'.ffi_names = SOME ffi_names /\
  mmio_pcs_min_index ffi_names = SOME $ LENGTH ffis
Proof
  simp[compile_lab_def] >>
  pairarg_tac >>
  fs[] >>
  pop_assum $ mp_tac o SRULE[AllCaseEqs()] >>
  rpt TOP_CASE_TAC >>
  pairarg_tac >>
  rw[] >>
  gvs[] >>
  pop_assum mp_tac >>
  simp[GSYM FILTER_EQ_ID] >>
  disch_then assume_tac >>
  first_assum (fn thm => CONV_TAC (LHS_CONV $ REWRITE_CONV[Once $ GSYM thm])) >>
  first_assum (fn thm => CONV_TAC (RHS_CONV $ REWRITE_CONV[Once $ GSYM thm])) >>
  irule FILTER_mmio_pcs_min_index >>
  drule get_shmem_info_MappedRead_or_MappedWrite >>
  simp[]
QED

Theorem compile_lab_no_share_mem_ffi_names_SOME:
  compile_lab c sec_list = SOME (bytes,c') /\
  no_share_mem_inst sec_list /\
  c.ffi_names = SOME ffi_names /\
  (EVERY $ \x. x <> "MappedRead" /\ x <> "MappedWrite") ffi_names ==>
  c'.ffi_names = SOME ffi_names /\
  mmio_pcs_min_index ffi_names = SOME $ LENGTH ffi_names
Proof
  strip_tac >>
  drule_all_then assume_tac compile_lab_ffi_names_SOME >>
  fs[] >>
  conj_asm1_tac >- (
    rpt (pop_assum mp_tac) >>
    simp[compile_lab_def] >>
    pairarg_tac >>
    fs[] >>
    pop_assum $ mp_tac o SRULE[AllCaseEqs()] >>
    rpt TOP_CASE_TAC >>
    pairarg_tac >>
    rw[] >>
    gvs[remove_labels_def] >>
    drule_then assume_tac remove_labels_loop_no_share_mem_inst >>
    pop_assum mp_tac >>
    impl_tac
    >- drule_then irule enc_sec_list_no_share_mem_inst >>
    strip_tac >>
    drule_all no_share_mem_IMP_get_shmem_info >>
    strip_tac >>
    gvs[]) >>
  metis_tac[]
QED
*)

Theorem semantics_compile_lemma'[local]:
  mc_conf_ok (mc_conf:('a,'state,'b) machine_config) ∧
  (no_share_mem_inst code ==>
    compiler_oracle_ok coracle c'.labels (LENGTH bytes) (asm_conf:asm_config) mc_conf.ffi_names) ∧
  (* Assumptions on input code *)
  good_code mc_conf.target.config LN code ∧
  (* Config state *)
  asm_conf = mc_conf.target.config /\
  c.labels = LN ∧ c.pos = 0 ∧
  lab_to_target$compile asm_conf (c:lab_to_target$config) code = SOME (bytes,c') /\
  (* FFI is either given or computed *)
  c'.ffi_names = SOME mc_conf.ffi_names /\
  good_init_state mc_conf ms bytes cbspace t m dm sdm /\
  dm <> {} /\
  (* set up mmio_info and ffi_entry_pcs for mmio *)
  MAP (\rec. w2n (mc_conf.target.get_pc ms) + rec.entry_pc) c'.shmem_extra =
    DROP i (MAP w2n mc_conf.ffi_entry_pcs) /\
  mc_conf.mmio_info = ZIP (GENLIST (λindex. index + i) (LENGTH c'.shmem_extra),
                            (MAP (\rec. (rec.nbytes, Addr rec.addr_reg rec.addr_off,
                              rec.reg, n2w rec.exit_pc + mc_conf.target.get_pc ms))
                                 c'.shmem_extra)) /\
  no_install_or_no_share_mem code mc_conf.ffi_names /\
  (mmio_pcs_min_index mc_conf.ffi_names = SOME i) /\
  (* to avoid the ffi_entry_pc wraps around and overlaps with the program or code buffer *)
  cbspace + LENGTH bytes + ffi_offset * (i + 5) < dimword (:'a) /\
  (* the original ffi names provided does not contain MappedRead or MappedWrite *)
  (!ffis. c.ffi_names = SOME ffis ==> EVERY (λx. ∃s. x = ExtCall s) ffis) /\
  semantics (make_init mc_conf ffi t m dm sdm ms code
    (lab_to_target$compile asm_conf) (mc_conf.target.get_pc ms+n2w(LENGTH bytes)) cbspace
    coracle
  ) <> Fail ==>
  machine_sem mc_conf ffi ms =
  {semantics (make_init mc_conf ffi t m dm sdm ms code
    (lab_to_target$compile asm_conf) (mc_conf.target.get_pc ms+n2w(LENGTH bytes)) cbspace
    coracle
  )}
Proof
  fs[compile_def,compile_lab_def]>>
  pairarg_tac \\ fs[] \\
  CASE_TAC>>fs[]>>
  CASE_TAC>>fs[]>>
  rw[]>>
  `compile mc_conf.target.config =
    (λc p. compile_lab mc_conf.target.config c (filter_skip p)) ` by
    fs[FUN_EQ_THM,compile_def]>>
  pop_assum SUBST_ALL_TAC>>
  gvs[] >>
  fs[GSYM make_init_filter_skip]>>
  SIMP_TAC (bool_ss) [Once WORD_ADD_COMM]>>
  qabbrev_tac `info=get_shmem_info q 0 [] []` >>
  first_x_assum $ mp_tac o GSYM o ONCE_REWRITE_RULE[markerTheory.Abbrev_def] >>
  pairarg_tac >>
  strip_tac >>
  gvs[ELIM_UNCURRY] >>
  match_mp_tac (GEN_ALL $ SRULE[] semantics_make_init)>>
  fs[sec_ends_with_label_filter_skip,all_enc_ok_pre_filter_skip]>>
  fs[find_ffi_names_filter_skip,GSYM PULL_EXISTS,MAP_MAP_o,o_DEF]>>
  qpat_x_assum `_ ++ _ = mc_conf.ffi_names` $ assume_tac o GSYM >>
  conj_tac >- fs[mc_conf_ok_def] >>
  conj_tac >- (
    fs[good_code_def] >>
    fs[sec_ends_with_label_filter_skip,all_enc_ok_pre_filter_skip]>>
    fs[GSYM ALL_EL_MAP])>>
  rename1`_ = SOME (q,r)` >>
  qexists `r` >>
  fs[good_init_state_def] >>
  conj_tac >- (
    rpt strip_tac >>
    fs[compiler_oracle_ok_def,no_share_mem_filter_skip] >>
    rw[] >>
    rename1 `coracle k` >>
    last_x_assum(qspec_then`k` assume_tac)>>rfs[]>>
    pairarg_tac \\ fs[] \\
    pairarg_tac \\ fs[] \\ rw[] \\
    fs[good_code_def]>>
    fs[sec_ends_with_label_filter_skip,all_enc_ok_pre_filter_skip]>>
    fs[GSYM ALL_EL_MAP]
  )>>
  qmatch_asmsub_rename_tac `mmio_pcs_min_index (ffis ++ rest) = SOME i` >>
  `mmio_pcs_min_index (ffis ++ rest) = SOME (LENGTH ffis)` by (
    Cases_on`c.ffi_names`
    >- (
      gvs[] >>
      drule get_shmem_info_MappedRead_or_MappedWrite >>
      simp[Sh_not_Ext] >>
      strip_tac >>
      drule $ GEN_ALL mmio_pcs_min_index_APPEND_thm >>
      qmatch_assum_abbrev_tac`mmio_pcs_min_index (ffi' ++ _) = SOME _` >>
      disch_then $ qspec_then ‘ffi'’ mp_tac>>impl_tac >-
       (irule find_ffi_names_EVERY>>
        gvs[Abbr`ffi'`]>>metis_tac[])>>
      strip_tac>>fs[]
    ) >>
      gvs[] >>
      drule get_shmem_info_MappedRead_or_MappedWrite >>
      simp[Sh_not_Ext] >>
      strip_tac >>
      drule $ GEN_ALL mmio_pcs_min_index_APPEND_thm >>
      disch_then $ qspec_then ‘ffis’ mp_tac>>fs[]
  ) >>
  gvs[] >>
  conj_tac >- (
    gvs[TAKE_LENGTH_APPEND] >>
    Cases_on `c.ffi_names` >- (
      mp_tac find_ffi_names_EVERY>>
      disch_then $ qspec_then ‘code’ mp_tac>>
      simp[GSYM FILTER_EQ_ID]>>strip_tac>>fs[list_subset_refl])>>
    gvs[list_subset_TAKE,list_subset_refl]>>
    irule list_subset_trans>>
    last_assum $ irule_at Any>>
    mp_tac find_ffi_names_EVERY>>
    simp[GSYM FILTER_EQ_ID]>>
    strip_tac>>fs[list_subset_refl]
  ) >>
  conj_tac >- (
    qexists `c.init_clock` >>
    gvs[TAKE_LENGTH_APPEND]
  ) >>
  simp[DROP_LENGTH_APPEND,TAKE_LENGTH_APPEND] >>
  simp[GSYM word_add_n2w, n2w_w2n]>>
  simp[no_install_or_no_share_mem_filter_skip] >>
  gvs[start_pc_ok_def,MEM_EL]>>
  rw[] >>
  spose_not_then assume_tac >>
  gvs[] >>
  last_x_assum $ drule_then assume_tac >>
  rw[]>>
  gvs[find_index_LEAST_EL] >>
  qpat_x_assum `(LEAST n'. _) = n` mp_tac >>
  DEEP_INTRO_TAC WhileTheory.LEAST_ELIM >>
  conj_tac
  >- (fs[MEM_EL] >> metis_tac[]) >>
  simp[] >>
  strip_tac >>
  spose_not_then kall_tac >>
  first_x_assum $ assume_tac o GSYM >>
  gvs[addressTheory.word_arith_lemma1,EL_TAKE] >>
  qpat_x_assum `n2w _ = -n2w _ ` $ assume_tac >>
  drule $ iffLR o GSYM $ cj 1 addressTheory.WORD_EQ_ADD_CANCEL >>
  disch_then $ qspec_then `n2w (ffi_offset * (n + 5))` mp_tac >>
  first_x_assum kall_tac >>
  PURE_REWRITE_TAC[cj 1 addressTheory.word_arith_lemma1,WORD_LITERAL_ADD,WORD_ADD_COMM] >>
  simp[] >>
  `cbspace + (LENGTH (prog_to_bytes q) + ffi_offset * (n + 5)) < dimword (:'a)`
    by (
      drule_at_then Any irule LESS_TRANS >>
      simp[ADD_COMM,ffi_offset_def]
  ) >>
  `bn  + (LENGTH (prog_to_bytes q) + ffi_offset * (n + 5)) < dimword (:'a)`
    by (
      drule_at_then (Pos $ el 2) irule LESS_TRANS >>
      simp[LESS_MONO_ADD]
  ) >>
  gvs[ffi_offset_def]
QED

Theorem semantics_compile_lemma[local] =
  semantics_compile_lemma'
  |> REWRITE_RULE [CONJ_ASSOC]
  |> MATCH_MP implements_intro_gen
  |> REWRITE_RULE [GSYM CONJ_ASSOC];

(* try to show the condition of semantics_compile is not vacuous *)
(* prove that mmio_min_min_index actually exists,
  and LENGTH ffi_names = LENGTH ffi_entry_pcs,
  which are stated in start_pc_ok
Theorem get_shmem_info_FST_eq:
!q p names info p' info'.
  FST (get_shmem_info q p names info) = FST (get_shmem_info q p' names info')
Proof
  ho_match_mp_tac get_shmem_info_ind >>
  rpt strip_tac >>
  gvs[get_shmem_info_def] >>
  pairarg_tac >>
  gvs[get_shmem_info_def]
QED

Theorem get_shmem_info_FST_SND_LENGTH_eq:
!q p names info.
  LENGTH (FST (get_shmem_info q p names info)) + LENGTH info =
  LENGTH (SND (get_shmem_info q p names info)) + LENGTH names
Proof
  ho_match_mp_tac get_shmem_info_ind >>
  rpt strip_tac >>
  gvs[get_shmem_info_def] >>
  pairarg_tac >>
  gvs[get_shmem_info_def]
QED
*)
(*
Theorem start_pc_ok_not_vacuous_lemma:
  LENGTH  <= LENGTH mc_conf.ffi_entry_pcs /\
  compile c (code: sec list) = SOME (bytes,c') ∧
  c'.ffi_names = SOME mc_conf.ffi_names /\
  MAP (\rec. rec.entry_pc + mc_conf.target.get_pc ms) c'.shmem_extra =
    DROP (LENGTH old_ffi_names) mc_conf.ffi_entry_pcs /\
  (!ffis. c.ffi_names = SOME ffis ==>
    ~MEM "MappedRead" ffis /\ ~MEM "MappedWrite" ffis )
  ==>
  ?i. mmio_pcs_min_index mc_conf.ffi_names = SOME i /\
  LENGTH mc_conf.ffi_names = LENGTH mc_conf.ffi_entry_pcs
Proof
  fs[compile_def,compile_lab_def]>>
  pairarg_tac \\ fs[] >>
  CASE_TAC>>fs[]>>
  CASE_TAC>>fs[]>>
  rw[]>>
  `compile =  (λc p. compile_lab c (filter_skip p)) ` by
    fs[FUN_EQ_THM,compile_def]>>
  pop_assum SUBST_ALL_TAC>>
  fs[find_ffi_names_filter_skip,GSYM PULL_EXISTS,MAP_MAP_o,o_DEF]>>
  SIMP_TAC (bool_ss) [Once WORD_ADD_COMM]>>
  qabbrev_tac `info=get_shmem_info q 0 [] []` >>
  first_x_assum $ assume_tac o GSYM o ONCE_REWRITE_RULE[markerTheory.Abbrev_def] >>
  Cases_on `info` >>
  gvs[] >>
  `FST(get_shmem_info q c.pos [] []) = FST(get_shmem_info q 0 [] [])`
    by metis_tac[get_shmem_info_FST_eq] >>
  simp[] >>
  conj_tac >- (
    qexists_tac `LENGTH ffis` >>
    irule mmio_pcs_min_index_APPEND_thm >>
    gvs[] >>
    drule_then assume_tac get_shmem_info_MappedRead_or_MappedWrite >>
    gvs[] >>
    Cases_on `c.ffi_names` >>
    gvs[FILTER_NOT_MEM_Mapped]
  ) >>
  qspecl_then [`q`,`c.pos`,`[]`,`[]`] assume_tac get_shmem_info_FST_SND_LENGTH_eq >>
  gvs[] >>
  qpat_x_assum `MAP _ _ = DROP _ _` $
    assume_tac o Q.AP_TERM `LENGTH` >>
  gvs[LENGTH_MAP,LENGTH_DROP]
QED
*)

Theorem semantics_compile:
  mc_conf_ok (mc_conf:('a,'state,'b) machine_config) ∧
  (no_share_mem_inst code ==>
    compiler_oracle_ok coracle c'.labels (LENGTH bytes) asm_conf mc_conf.ffi_names) ∧
  good_code asm_conf c.labels code ∧
  asm_conf = mc_conf.target.config ∧
  c.labels = LN ∧ c.pos = 0 ∧
  compile asm_conf c (code: sec list) = SOME (bytes,c') ∧
  c'.ffi_names = SOME mc_conf.ffi_names /\
  good_init_state mc_conf ms bytes cbspace t m dm sdm /\
  dm <> {} /\
  mmio_pcs_min_index mc_conf.ffi_names = SOME i /\
  MAP (\rec. w2n (mc_conf.target.get_pc ms) + rec.entry_pc) c'.shmem_extra =
   DROP i (MAP w2n mc_conf.ffi_entry_pcs) /\
  mc_conf.mmio_info = ZIP (GENLIST (λindex. index + i) (LENGTH c'.shmem_extra),
                              (MAP (\rec. (rec.nbytes, Addr rec.addr_reg rec.addr_off,
                                rec.reg, n2w rec.exit_pc + mc_conf.target.get_pc ms))
                                   c'.shmem_extra)) /\
  no_install_or_no_share_mem code mc_conf.ffi_names /\
  (* to avoid the ffi_entry_pc wraps around and overlaps with the program or code buffer *)
  cbspace + LENGTH bytes + ffi_offset * (i + 5) < dimword (:'a) /\
  (* the original ffi names provided does not contain MappedRead or MappedWrite *)
  (!ffis. c.ffi_names = SOME ffis ==> EVERY (λx. ∃s. x = ExtCall s) ffis ) ⇒
   implements' T (machine_sem mc_conf ffi ms)
     {semantics
        (make_init mc_conf ffi t m (dm ∩ byte_aligned) (sdm ∩ byte_aligned) ms code
           (compile asm_conf) (mc_conf.target.get_pc ms + n2w (LENGTH bytes))
           cbspace coracle)}
Proof
  rw[]>>
  match_mp_tac semanticsPropsTheory.implements'_trans>>
  qho_match_abbrev_tac`∃y. implements' T y {semantics (ss (dm ∩ byte_aligned))} ∧ P y` >>
  qexists_tac`{semantics (ss dm)}` >>
  `ss (dm ∩ byte_aligned) = align_dm (ss dm)` by (
    simp[align_dm_def,Abbr`ss`,make_init_def] ) \\

  pop_assum SUBST_ALL_TAC \\
  conj_tac >- (
    match_mp_tac implements_align_dm \\
    fs[mc_conf_ok_def] ) \\
  simp[Abbr`P`,Abbr`ss`] \\

        irule semanticsPropsTheory.implements'_trans>>
  qho_match_abbrev_tac`∃y. P y ∧ implements' T y {semantics (ss (sdm ∩ byte_aligned))}` >>
  qexists_tac`{semantics (ss sdm)}` >>
  `ss (sdm ∩ byte_aligned) = align_sdm (ss sdm)` by (
    simp[Abbr`ss`,make_init_def,align_sdm_def] ) \\

  pop_assum SUBST_ALL_TAC \\
  reverse conj_tac >- (
    match_mp_tac implements_align_sdm \\
    fs[mc_conf_ok_def] ) \\
  simp[Abbr`P`,Abbr`ss`] \\

  PURE_REWRITE_TAC[Once WORD_ADD_COMM] \\
  match_mp_tac semantics_compile_lemma \\
  fs[good_code_def]
QED
