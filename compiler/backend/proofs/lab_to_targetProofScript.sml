(*
  Correctness proof for lab_to_target: the initial state and the
  observable semantics
*)
Theory lab_to_targetProof
Ancestors
  ffi wordSem labSem labProps lab_to_target asm asmSem asmProps
  targetSem targetProps backendProps mallocSem semanticsProps
  lab_to_target_layoutProof lab_mapProps
Libs
  preamble BasicProvers dep_rewrite

val _ = temp_delsimps ["NORMEQ_CONV"]
val _ = diminish_srw_ss ["ABBREV"]

(* -- the initial labLang state -- *)

Definition make_init_def:
  make_init mc_conf (ffi:'ffi ffi_state) t m dm sdm (ms:'state) code
    comp cbpos cbspace coracle =
    <| ds := <| regs := FUN_FMAP (λk. Word ((t.regs k):'a word))
                          (count mc_conf.target.config.reg_count DIFF
                           set mc_conf.target.config.avoid_regs)
              ; fp_regs := FUN_FMAP t.fp_regs
                             (count mc_conf.target.config.fp_reg_count)
              ; flags := FEMPTY
              ; mem := m
              ; mem_domain := dm
              ; be := mc_conf.target.config.big_endian |>
     ; pc             := start_pc code
     ; code           := code
     ; clock          := 0
     ; ffi            := ffi
     ; shared_mem_domain := sdm
     ; ffi_save_regs  := set mc_conf.callee_saved_regs
     ; ptr_reg        := mc_conf.ptr_reg
     ; len_reg        := mc_conf.len_reg
     ; ptr2_reg       := mc_conf.ptr2_reg
     ; len2_reg       := mc_conf.len2_reg
     ; link_reg       := case mc_conf.target.config.link_reg of SOME n => n | _ => 0
     ; malloc_oracle  := mc_conf.malloc_oracle
     ; malloc_state   := mc_conf.malloc_state
     ; malloc_arena   := mc_conf.malloc_arena
     (* Initialize with code buffer empty *)
     ; code_buffer    := <|position:=cbpos; buffer:=[] ; space_left:=cbspace|>
     ; compile        := comp
     ; compile_oracle := coracle
     |>
End

Theorem make_init_simps[simp]:
  (make_init mc ffi t m dm sdm ms code comp cbpos cbspace coracle).ds.flags = FEMPTY ∧
  (make_init mc ffi t m dm sdm ms code comp cbpos cbspace coracle).pc = start_pc code ∧
  (make_init mc ffi t m dm sdm ms code comp cbpos cbspace coracle).ffi = ffi ∧
  (make_init mc ffi t m dm sdm ms code comp cbpos cbspace coracle).code = code
Proof
  simp[make_init_def]
QED

Theorem make_init_compile_oracle:
  make_init mc_conf ffi t m dm sdm ms code cmp cbpos cbspace coracle =
  make_init mc_conf ffi t m dm sdm ms code cmp cbpos cbspace coracle' with
    compile_oracle := coracle
Proof
  simp [make_init_def]
QED

(* the initial state of a transformed program (lab_mapProps) *)
Theorem tr_state_make_init:
  tr_state f cmp FEMPTY
    (make_init mc_conf ffi t m dm sdm ms code comp cbpos cbspace coracle) =
  make_init mc_conf ffi t m dm sdm ms (map_blocks f code) cmp cbpos cbspace
    ((I ## map_blocks f) o coracle)
Proof
  simp[tr_state_def, make_init_def]
  \\ Cases_on `code` \\ simp[map_blocks_def, start_pc_def]
  \\ rename1 `map_sec f sec` \\ Cases_on `sec` \\ simp[map_sec_def, start_pc_def]
QED

(* -- conditions on the code and the configuration -- *)

Definition labs_domain_def:
  labs_domain labs = { (n1, n2) | lab_lookup n1 n2 labs ≠ NONE }
End

Theorem labs_domain_LN[simp]:
  labs_domain LN = {}
Proof
  rw[labs_domain_def, lab_lookup_def, EXTENSION]
QED

(* the assembler does not check the asm instructions, so good_code
   requires them to be ok *)
Definition good_code_def:
  good_code (c:asm_config) labs (code:labLang$prog) ⇔
   EVERY sec_labels_ok code /\
   ALL_DISTINCT (MAP Section_num code) /\
   EVERY (ALL_DISTINCT o extract_labels o Section_blocks) code /\
   asm_insts_ok c code /\
   DISJOINT (domain labs) (set (MAP Section_num code)) ∧
   restrict_nonzero (get_labels code) ⊆ get_code_labels code ∪ labs_domain labs
End

Definition no_install_or_no_share_mem_def:
  no_install_or_no_share_mem code ffi_names <=>
   (no_share_mem_inst code /\
    EVERY (\x. ∃s. x = ExtCall s) ffi_names) \/
    no_install code
End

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
    (case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n) ≠ mc_conf.ptr_reg ∧
    (case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n) ≠ mc_conf.len_reg ∧
    (case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n) ≠ mc_conf.ptr2_reg ∧
    (case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n) ≠ mc_conf.len2_reg ∧
    enc_ok mc_conf.target.config
End

(* -- facts about the assembler -- *)

Theorem Sh_not_Ext:
  (∃s. x = SharedMem s) ⇔ (∀s. x ≠ ExtCall s)
Proof
  Cases_on ‘x’>>gvs[]
QED

Theorem mmio_pcs_min_index_is_SOME:
!ffi_names.
  mmio_pcs_min_index ffi_names = SOME i ==>
  i <= LENGTH ffi_names /\
  (∀j. j < i ⇒
    (∃s. EL j ffi_names = ExtCall s)) ∧
   (∀j. i ≤ j ∧ j < LENGTH ffi_names ⇒
     (∃op. EL j ffi_names = SharedMem op))
Proof
  ntac 2 strip_tac >>
  gvs[mmio_pcs_min_index_def,some_def] >>
  SELECT_ELIM_TAC >>
  gvs[] >>
  qexists `x` >>
  gvs[]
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

Theorem list_add_if_fresh_EVERY[local]:
  ∀ls. P e ∧ EVERY P ls ⇒ EVERY P (list_add_if_fresh e ls)
Proof
  Induct \\ rw[list_add_if_fresh_def]
QED

Theorem instrs_ffi_names_EVERY[local]:
  ∀xs acc.
    EVERY (λx. ∃s. x = ExtCall s) acc ⇒
    EVERY (λx. ∃s. x = ExtCall s) (instrs_ffi_names xs acc)
Proof
  ho_match_mp_tac instrs_ffi_names_ind \\ rw[instrs_ffi_names_def]
  \\ first_x_assum irule
  \\ irule list_add_if_fresh_EVERY \\ simp[]
QED

Theorem blocks_ffi_names_EVERY[local]:
  ∀bs acc.
    EVERY (λx. ∃s. x = ExtCall s) acc ⇒
    EVERY (λx. ∃s. x = ExtCall s) (blocks_ffi_names bs acc)
Proof
  ho_match_mp_tac blocks_ffi_names_ind \\ rw[blocks_ffi_names_def]
  \\ first_x_assum irule \\ simp[instrs_ffi_names_EVERY]
QED

Theorem find_ffi_names_EVERY:
  ∀code acc ls.
    EVERY (λx. ∃s. x = ExtCall s) acc ∧ find_ffi_names code acc = ls ⇒
    EVERY (λx. ∃s. x = ExtCall s) ls
Proof
  ho_match_mp_tac find_ffi_names_ind \\ rw[find_ffi_names_def]
  \\ first_x_assum irule \\ simp[blocks_ffi_names_EVERY]
QED

Theorem instrs_shmem_info_names[local]:
  ∀xs pos acc pos1 acc1.
    instrs_shmem_info xs pos acc = (pos1,acc1) ⇒
    ∃l. FST acc1 = l ++ FST acc ∧ EVERY (λx. ∃op. x = SharedMem op) l
Proof
  ho_match_mp_tac instrs_shmem_info_ind \\ rw[instrs_shmem_info_def]
  \\ rpt (pairarg_tac \\ gvs[])
QED

Theorem blocks_shmem_info_names[local]:
  ∀bs pos acc pos1 acc1.
    blocks_shmem_info bs pos acc = (pos1,acc1) ⇒
    ∃l. FST acc1 = l ++ FST acc ∧ EVERY (λx. ∃op. x = SharedMem op) l
Proof
  ho_match_mp_tac blocks_shmem_info_ind \\ rw[blocks_shmem_info_def]
  \\ rpt (pairarg_tac \\ gvs[])
  \\ drule instrs_shmem_info_names \\ strip_tac
  \\ qmatch_asmsub_rename_tac `FST acc1' = l2 ++ FST acc'`
  \\ qexists_tac `l ++ l2` \\ simp[]
QED

Theorem secs_shmem_info_names[local]:
  ∀aprog pos acc.
    ∃l. FST (secs_shmem_info aprog pos acc) = l ++ FST acc ∧
        EVERY (λx. ∃op. x = SharedMem op) l
Proof
  ho_match_mp_tac secs_shmem_info_ind \\ rw[secs_shmem_info_def]
  \\ pairarg_tac \\ gvs[]
  \\ drule blocks_shmem_info_names \\ strip_tac
  \\ qmatch_asmsub_rename_tac `FST acc1 = l2 ++ FST acc`
  \\ qexists_tac `l ++ l2` \\ simp[]
QED

Theorem get_shmem_info_MappedRead_or_MappedWrite:
  get_shmem_info aprog pos = (new_ffi_names,new_info) ==>
  EVERY (\x. ∃op. x = SharedMem op) new_ffi_names
Proof
  rw[get_shmem_info_def] \\ pairarg_tac \\ gvs[]
  \\ qspecl_then [`aprog`,`pos`,`([],[])`] strip_assume_tac
       secs_shmem_info_names
  \\ gvs[EVERY_REVERSE]
QED

Theorem instrs_shmem_info_no_share_mem[local]:
  ∀xs pos acc.
    EVERY (λi. ∀op r a. i ≠ ShareMem op r a) (MAP FST xs) ⇒
    SND (instrs_shmem_info xs pos acc) = acc
Proof
  ho_match_mp_tac instrs_shmem_info_ind \\ rw[instrs_shmem_info_def]
QED

Theorem instrs_shmem_info_no_share_mem_eq[local]:
  instrs_shmem_info xs pos acc = (p1,a1) ∧
  EVERY (λi. ∀op r a. i ≠ ShareMem op r a) (MAP FST xs) ⇒
  a1 = acc
Proof
  metis_tac[instrs_shmem_info_no_share_mem, SND]
QED

Theorem blocks_shmem_info_no_share_mem[local]:
  ∀bs pos acc p1 a1.
    blocks_shmem_info bs pos acc = (p1,a1) ∧
    EVERY (λb. case b of Block _ xs _ _ =>
             EVERY (λi. ∀op r a. i ≠ ShareMem op r a) xs)
          (MAP erase_ablock bs) ⇒
    a1 = acc
Proof
  ho_match_mp_tac blocks_shmem_info_ind
  \\ rw[blocks_shmem_info_def, erase_ablock_def]
  \\ pairarg_tac \\ gvs[]
  \\ drule_all instrs_shmem_info_no_share_mem_eq \\ rw[]
  \\ first_x_assum drule_all \\ simp[]
QED

Theorem secs_shmem_info_no_share_mem[local]:
  ∀aprog pos acc.
    EVERY (λs. EVERY (λb. case b of Block _ xs _ _ =>
                 EVERY (λi. ∀op r a. i ≠ ShareMem op r a) xs)
               (Section_blocks s)) (MAP erase_asec aprog) ⇒
    secs_shmem_info aprog pos acc = acc
Proof
  ho_match_mp_tac secs_shmem_info_ind
  \\ rw[secs_shmem_info_def, erase_asec_def]
  \\ pairarg_tac \\ gvs[]
  \\ drule_all blocks_shmem_info_no_share_mem \\ rw[]
QED

Theorem no_share_mem_IMP_get_shmem_info:
  remove_labels clock c A pos labs ffis code = SOME (aprog, labs') ∧
  no_share_mem_inst code ==>
  get_shmem_info aprog p = ([],[])
Proof
  rw[] \\ drule remove_labels_erase \\ rw[]
  \\ simp[get_shmem_info_def]
  \\ DEP_REWRITE_TAC [secs_shmem_info_no_share_mem]
  \\ gvs[no_share_mem_inst_def]
QED

Theorem remove_labels_domain_labs:
  remove_labels clock c A pos init_labs ffis code = SOME (aprog,labs) ⇒
  domain labs = IMAGE FST (get_code_labels code) ∪ domain init_labs
Proof
  rw[] \\ drule remove_labels_erase \\ rw[compute_labels_domain]
  \\ simp[IMAGE_FST_get_code_labels, MAP_MAP_o, o_DEF, ETA_AX]
QED

Theorem compile_lab_LENGTH:
  compile_lab asm_conf c code = SOME (bytes,c') ⇒
  c'.pos = LENGTH bytes + c.pos
Proof
  rw[compile_lab_def, assemble_def] \\ rpt (pairarg_tac \\ gvs[])
  \\ gvs[AllCaseEqs()] \\ rpt (pairarg_tac \\ gvs[])
QED

(* -- relating labLang states and machine states -- *)

(* the machine value of a labLang value: code addresses are relative to
   the start of the code, p *)
Definition word_loc_val_def:
  word_loc_val p labs (Word w) = SOME w ∧
  word_loc_val p labs (Loc n m) =
    case lab_lookup n m labs of
    | NONE => NONE
    | SOME q => SOME (p + n2w q)
End

Definition word_loc_val_byte_def:
  word_loc_val_byte p labs m a be =
    case word_loc_val p labs (m (byte_align a)) of
    | SOME w => SOME (get_byte a w be)
    | NONE => NONE
End

(* registers, floating-point registers and data memory; the
   instance obligations below are stated in terms of this relation *)
Definition dstate_rel_def:
  dstate_rel p labs (ds:'a dstate) (t:'a asm_state) ⇔
    (∀r v. FLOOKUP ds.regs r = SOME v ⇒ word_loc_val p labs v = SOME (t.regs r)) ∧
    (∀d f. FLOOKUP ds.fp_regs d = SOME f ⇒ t.fp_regs d = f) ∧
    (∀a. byte_align a ∈ ds.mem_domain ⇒
         a ∈ t.mem_domain ∧
         word_loc_val_byte p labs ds.mem a ds.be = SOME (t.mem a)) ∧
    ds.be = t.be
End

(* -- obligations on an instance of labLang and its assembler -- *)

(* An instance instruction, together with the nop padding that may
   follow it, runs as its encoding: the machine reaches a state related
   to the new dstate, with only the data memory changed. The padding is
   included because the flag relation fr must survive it. The literals
   of the instruction are in memory at the offsets of its encoding. *)
Definition inst_correct_def:
  inst_correct (:'ffi) tg fr isa (A:('i,'j) assembler) ⇔
    ∀(mc:('a,'state,'b) machine_config) i offs m ds ds' t ms p labs
     (ffi:'ffi ffi_state).
      mc.target = tg ∧ A.iok i offs ∧ isa.inst i ds = SOME ds' ∧
      dstate_rel p labs ds t ∧ fr ds.flags ms ∧
      target_state_rel tg t ms ∧ ¬t.failed ∧ t.mem_domain = mem_addresses mc ∧
      t.be = tg.config.big_endian ∧ t.align = tg.config.code_alignment ∧
      (case tg.config.link_reg of NONE => T | SOME r => t.lr = r) ∧
      (∀n q. lab_lookup n 0 labs = SOME q ⇒ EVEN q) ∧ (1w && p) = 0w ∧
      bytes_in_memory t.pc
        (A.ienc i offs ++ FLAT (REPLICATE m (tg.config.encode (Inst Skip))))
        t.mem t.mem_domain ∧
      LIST_REL (λoff l. bytes_in_memory (t.pc + i2w off) l t.mem t.mem_domain)
        offs (A.ilits i) ∧
      (∀k. k < LENGTH (A.ienc i offs) +
               m * LENGTH (tg.config.encode (Inst Skip)) ⇒
           ¬MEM (t.pc + n2w k) mc.ffi_entry_pcs ∧
           byte_align (t.pc + n2w k) ∉ ds.mem_domain) ∧
      encoder_correct tg ∧ good_dimindex (:'a) ⇒
      ∃n t' ms'.
        (∀k. evaluate mc ffi (k + n) ms = evaluate mc ffi k ms') ∧
        target_state_rel tg t' ms' ∧ ¬t'.failed ∧
        t'.pc = t.pc + n2w (LENGTH (A.ienc i offs) +
                            m * LENGTH (tg.config.encode (Inst Skip))) ∧
        dstate_rel p labs ds' t' ∧ fr ds'.flags ms' ∧
        ds'.mem_domain = ds.mem_domain ∧ ds'.be = ds.be ∧
        t'.mem_domain = t.mem_domain ∧ t'.be = t.be ∧ t'.align = t.align ∧
        t'.lr = t.lr ∧
        (∀a. byte_align a ∉ ds.mem_domain ⇒ t'.mem a = t.mem a)
End

(* A conditional branch runs as its encoding: only the pc changes. *)
Definition cond_correct_def:
  cond_correct (:'ffi) tg fr isa (A:('i,'j) assembler) ⇔
    ∀(mc:('a,'state,'b) machine_config) j off b ds t ms p labs (ffi:'ffi ffi_state).
      mc.target = tg ∧ A.cok j off ∧ isa.cond j ds = SOME b ∧
      dstate_rel p labs ds t ∧ fr ds.flags ms ∧
      target_state_rel tg t ms ∧ ¬t.failed ∧ t.mem_domain = mem_addresses mc ∧
      t.be = tg.config.big_endian ∧ t.align = tg.config.code_alignment ∧
      (case tg.config.link_reg of NONE => T | SOME r => t.lr = r) ∧
      (∀n q. lab_lookup n 0 labs = SOME q ⇒ EVEN q) ∧ (1w && p) = 0w ∧
      bytes_in_memory t.pc (A.cenc j off) t.mem t.mem_domain ∧
      (∀k. k < LENGTH (A.cenc j off) ⇒ ¬MEM (t.pc + n2w k) mc.ffi_entry_pcs) ∧
      encoder_correct tg ∧ good_dimindex (:'a) ⇒
      ∃n ms'.
        0 < n ∧ (∀k. evaluate mc ffi (k + n) ms = evaluate mc ffi k ms') ∧
        target_state_rel tg
          (t with pc := if b then t.pc + i2w off
                        else t.pc + n2w (LENGTH (A.cenc j off))) ms'
End

(* -- the code -- *)

Definition instr_rel_def:
  instr_rel (mc:('a,'state,'b) machine_config) A ffis p labs allb q (i,a,bs) ⇔
    instr_good mc.target.config A ffis labs allb q (i,a,bs) ∧
    (∀s. i = CallFFI s ⇒ MEM (ExtCall s) ffis) ∧
    (case i of
     | ShareMem op r ad =>
         ∃index. find_index (p + n2w q) mc.ffi_entry_pcs 0 = SOME index ∧
           LENGTH ffis ≤ index ∧
           EL index mc.ffi_names = SharedMem (FST (get_memop_info op)) ∧
           ALOOKUP mc.mmio_info index =
             SOME (SND (get_memop_info op), ad, r, p + n2w (q + LENGTH bs))
     | _ => ∀k. k < LENGTH bs ⇒ ¬MEM (p + n2w (q + k)) mc.ffi_entry_pcs)
End

Definition term_rel_def:
  term_rel (mc:('a,'state,'b) machine_config) A p labs allb q (t,a,bs,pl) ⇔
    term_good mc.target.config A labs allb q (t,a,bs,pl) ∧
    ∀k. k < LENGTH bs ⇒ ¬MEM (p + n2w (q + k)) mc.ffi_entry_pcs
End

Definition code_rel_def:
  code_rel (mc:('a,'state,'b) machine_config) A ffis p labs allb code ⇔
    (∀n m bs. fetch (Lab n m) code = SOME bs ⇒
       ∃abs q. lab_lookup n m labs = SOME q ∧ MAP erase_ablock abs = bs ∧
         blocks_lay (instr_rel mc A ffis p labs allb)
                    (term_rel mc A p labs allb) q abs) ∧
    (∀n m q. lab_lookup n m labs = SOME q ⇒
             q MOD 2 ** mc.target.config.code_alignment = 0) ∧
    (∀n q. lab_lookup n 0 labs = SOME q ⇒ EVEN q) ∧
    (∀n. MEM n (MAP Section_num code) ⇒ lookup n labs ≠ NONE)
End

Definition state_rel_def:
  state_rel (mc:('a,'state,'b) machine_config) fr A ffis p labs allb
            (s:('a,lab_to_target$config,'ffi,'i,'j) labSem$state) (t:'a asm_state) (ms:'state) ⇔
    (* the asm state and the machine *)
    target_state_rel mc.target t ms ∧ ¬t.failed ∧
    t.mem_domain = mem_addresses mc ∧
    t.be = mc.target.config.big_endian ∧
    t.align = mc.target.config.code_alignment ∧
    (case mc.target.config.link_reg of NONE => T | SOME r => t.lr = r) ∧
    good_dimindex (:'a) ∧ encoder_correct mc.target ∧
    assembler_ok mc.target.config A ∧
    (* the static configuration of the machine *)
    start_pc_ok mc p ∧
    (n2w (2 ** mc.target.config.code_alignment - 1) && p) = 0w ∧
    ffi_interfer_ok p mc ∧ malloc_interfer_ok p mc ∧ free_interfer_ok p mc ∧
    (∃cbspace. install_interfer_ok p cbspace mc ∧
               s.code_buffer.space_left ≤ cbspace) ∧
    DISJOINT mc.prog_addresses mc.shared_addresses ∧
    mc.ffi_names = ffis ++ DROP (LENGTH ffis) mc.ffi_names ∧
    mmio_pcs_min_index mc.ffi_names = SOME (LENGTH ffis) ∧
    (∀index. if LENGTH ffis ≤ index ∧ index < LENGTH mc.ffi_names
             then ∃info. ALOOKUP mc.mmio_info index = SOME info
             else ALOOKUP mc.mmio_info index = NONE) ∧
    (* registers with a fixed role *)
    s.ptr_reg = mc.ptr_reg ∧ s.len_reg = mc.len_reg ∧
    s.ptr2_reg = mc.ptr2_reg ∧ s.len2_reg = mc.len2_reg ∧
    s.link_reg = link_reg_of mc.target.config ∧
    reg_ok mc.ptr_reg mc.target.config ∧ reg_ok mc.len_reg mc.target.config ∧
    reg_ok mc.ptr2_reg mc.target.config ∧ reg_ok mc.len2_reg mc.target.config ∧
    reg_ok (link_reg_of mc.target.config) mc.target.config ∧
    link_reg_of mc.target.config ≠ mc.ptr_reg ∧
    link_reg_of mc.target.config ≠ mc.len_reg ∧
    link_reg_of mc.target.config ≠ mc.ptr2_reg ∧
    link_reg_of mc.target.config ≠ mc.len2_reg ∧
    s.ffi_save_regs ⊆ set mc.callee_saved_regs ∧
    (* shared memory *)
    s.shared_mem_domain = mc.shared_addresses ∩ byte_aligned ∧
    (∀a. byte_align a ∈ mc.shared_addresses ⇒ a ∈ mc.shared_addresses) ∧
    (* registers and data memory *)
    dstate_rel p labs s.ds t ∧ fr s.ds.flags ms ∧
    (* allocation *)
    s.malloc_oracle = mc.malloc_oracle ∧ s.malloc_state = mc.malloc_state ∧
    s.malloc_arena = mc.malloc_arena ∧
    malloc_inv mc.malloc_arena s.ds.mem_domain mc.malloc_state ∧
    (∀b. byte_align b ∈ mc.malloc_arena ⇒
         b ∉ mc.prog_addresses ∧ b ∉ mc.shared_addresses ∧
         b ≠ mc.halt_pc ∧ b ≠ mc.install_pc ∧
         b ≠ mc.malloc_pc ∧ b ≠ mc.free_pc ∧ ¬MEM b mc.ffi_entry_pcs) ∧
    (* the code *)
    code_rel mc A ffis p labs allb s.code ∧
    bytes_in_mem p allb t.mem mc.prog_addresses {a | byte_align a ∈ s.ds.mem_domain} ∧
    LENGTH allb MOD 2 ** mc.target.config.code_alignment = 0 ∧
    (* the code buffer follows the code *)
    s.code_buffer.buffer = [] ∧
    s.code_buffer.position = p + n2w (LENGTH allb) ∧
    (∀n. n < s.code_buffer.space_left ⇒
         p + n2w (LENGTH allb + n) ∈ mc.prog_addresses ∧
         byte_align (p + n2w (LENGTH allb + n)) ∉ s.ds.mem_domain ∧
         ¬MEM (p + n2w (LENGTH allb + n)) mc.ffi_entry_pcs) ∧
    LENGTH allb + s.code_buffer.space_left < dimword (:'a) ∧
    (* code installed at run time *)
    (no_install s.code ∨
     no_share_mem_inst s.code ∧ ffis = mc.ffi_names ∧
     (∀k. no_share_mem_inst (SND (s.compile_oracle k))) ∧
     (∀k cfg p. s.compile_oracle k = (cfg,p) ⇒
        s.compile cfg p = assemble A mc.target.config cfg p) ∧
     (FST (s.compile_oracle 0)).labels = entry_labels labs ∧
     (FST (s.compile_oracle 0)).pos = LENGTH allb ∧
     (FST (s.compile_oracle 0)).ffi_names = SOME mc.ffi_names)
End

Definition labs_ext_def:
  labs_ext labs labs' ⇔
    ∀n m q. lab_lookup n m labs = SOME q ⇒ lab_lookup n m labs' = SOME q
End

(* the parts of the machine configuration that never change *)
Definition mc_same_def:
  mc_same (mc:('a,'state,'b) machine_config) mc' ⇔
    mc'.target = mc.target ∧ mc'.ffi_entry_pcs = mc.ffi_entry_pcs ∧
    mc'.ffi_names = mc.ffi_names ∧ mc'.mmio_info = mc.mmio_info ∧
    mc'.prog_addresses = mc.prog_addresses ∧
    mc'.shared_addresses = mc.shared_addresses
End

Theorem clear_flags_simps[simp]:
  (clear_flags s).ffi = s.ffi ∧ (clear_flags s).code = s.code ∧
  (clear_flags s).pc = s.pc ∧
  clear_flags (clear_flags s) = clear_flags s
Proof
  simp[clear_flags_def]
QED

Theorem state_rel_with_clock[simp]:
  state_rel mc fr A ffis p labs allb (s with clock := k) t ms ⇔
  state_rel mc fr A ffis p labs allb s t ms
Proof
  simp[state_rel_def]
QED

Theorem state_rel_with_pc[simp]:
  state_rel mc fr A ffis p labs allb (s with pc := l) t ms ⇔
  state_rel mc fr A ffis p labs allb s t ms
Proof
  simp[state_rel_def]
QED

Theorem clear_flags_with_pc[simp]:
  clear_flags (s with pc := l) = clear_flags s with pc := l
Proof
  simp[clear_flags_def]
QED

Theorem state_rel_code_rel:
  state_rel mc fr A ffis p labs allb s t ms ⇒
  code_rel mc A ffis p labs allb s.code
Proof
  simp[state_rel_def]
QED

Theorem code_rel_fetch:
  code_rel mc A ffis p labs allb code ∧ fetch (Lab n m) code = SOME bs ∧
  lab_lookup n m labs = SOME q ⇒
  ∃abs. MAP erase_ablock abs = bs ∧
        blocks_lay (instr_rel mc A ffis p labs allb) (term_rel mc A p labs allb) q abs
Proof
  rw[code_rel_def]
  \\ qpat_x_assum `∀n m bs. fetch _ _ = _ ⇒ _` drule \\ strip_tac \\ gvs[]
  \\ qexists_tac `abs` \\ simp[]
QED

(* -- machine runs and monotonicity of the code relation -- *)

(* -- bytes in memory -- *)

Theorem n2w_SUC_add[local]:
  (a:'a word) + n2w (SUC n) = a + n2w n + 1w
Proof
  metis_tac[ADD1, word_add_n2w, WORD_ADD_ASSOC]
QED

Theorem bytes_in_mem_EL_imp:
  ∀xs a i. bytes_in_mem a xs m md k ∧ i < LENGTH xs ⇒
           a + n2w i ∈ md ∧ a + n2w i ∉ k ∧ m (a + n2w i) = EL i xs
Proof
  Induct \\ simp[bytes_in_mem_def] \\ rpt gen_tac \\ strip_tac
  \\ Cases_on `i` \\ fs[]
  \\ first_x_assum drule \\ disch_then drule \\ simp[n2w_SUC_add]
QED

Theorem code_at_bytes_in_mem:
  ∀bs q. bytes_in_mem p allb m md excl ∧ code_at allb q bs ⇒
         bytes_in_mem (p + n2w q) bs m md excl
Proof
  Induct \\ simp[bytes_in_mem_def] \\ rpt gen_tac \\ strip_tac
  \\ `code_at allb q ([h] ++ bs)` by simp[]
  \\ pop_assum (strip_assume_tac o REWRITE_RULE [code_at_APPEND])
  \\ `p + n2w q ∈ md ∧ p + n2w q ∉ excl ∧ m (p + n2w q) = h`
       by (fs[code_at_def] \\ drule bytes_in_mem_EL_imp
           \\ disch_then (qspec_then `q` mp_tac) \\ simp[])
  \\ simp[]
  \\ first_x_assum (qspec_then `q + 1` mp_tac)
  \\ fs[GSYM ADD1, n2w_SUC_add]
QED

Theorem bytes_in_mem_IMP_memory:
  bytes_in_mem a bs m md excl ∧ md ⊆ md' ⇒ bytes_in_memory a bs m md'
Proof
  rw[] \\ irule bytes_in_memory_SUBSET \\ qexists_tac `md` \\ simp[]
  \\ irule bytes_in_mem_IMP \\ metis_tac[]
QED

Theorem state_rel_code_bytes:
  state_rel mc fr A ffis p labs allb s t ms ∧ code_at allb q bs ⇒
  bytes_in_mem (p + n2w q) bs t.mem mc.prog_addresses
    {a | byte_align a ∈ s.ds.mem_domain} ∧
  bytes_in_memory (p + n2w q) bs t.mem t.mem_domain
Proof
  strip_tac
  \\ `bytes_in_mem p allb t.mem mc.prog_addresses
        {a | byte_align a ∈ s.ds.mem_domain} ∧ t.mem_domain = mem_addresses mc`
       by fs[state_rel_def]
  \\ drule_all code_at_bytes_in_mem \\ strip_tac \\ simp[]
  \\ irule bytes_in_mem_IMP_memory \\ first_assum (irule_at Any)
  \\ simp[mem_addresses_def]
QED

Theorem i2w_sub_nat[local,simp]:
  (i2w (&m - &n):'a word) = n2w m - n2w n
Proof
  rw [integerTheory.int_sub,GSYM integer_wordTheory.word_i2w_add,
      GSYM integer_wordTheory.MULT_MINUS_ONE,integer_wordTheory.i2w_pos]
  \\ metis_tac [WORD_NEG_MUL]
QED

Theorem i2w_neg_nat[local,simp]:
  (i2w (-&n):'a word) = -n2w n
Proof
  rw [GSYM integer_wordTheory.MULT_MINUS_ONE,integer_wordTheory.i2w_pos]
  \\ metis_tac [WORD_NEG_MUL]
QED

Theorem mc_same_refl[simp]:
  mc_same mc mc
Proof
  simp[mc_same_def]
QED

Theorem mc_same_trans:
  mc_same mc1 mc2 ∧ mc_same mc2 mc3 ⇒ mc_same mc1 mc3
Proof
  simp[mc_same_def]
QED

Theorem labs_ext_refl[simp]:
  labs_ext labs labs
Proof
  simp[labs_ext_def]
QED

Theorem labs_ext_trans:
  labs_ext l1 l2 ∧ labs_ext l2 l3 ⇒ labs_ext l1 l3
Proof
  simp[labs_ext_def]
QED

Theorem lab_defined_labs_ext:
  lab_defined l labs ∧ labs_ext labs labs' ⇒
  lab_defined l labs' ∧ lab_pos l labs' = lab_pos l labs
Proof
  Cases_on `l` \\ rw[lab_defined_lab_lookup, labs_ext_def]
  \\ res_tac \\ imp_res_tac lab_lookup_lab_pos \\ simp[]
QED

Theorem instr_code_labs_ext:
  EVERY (λl. lab_defined l labs) (instr_lab i) ∧ labs_ext labs labs' ⇒
  instr_code c ffis labs' q slot offs i = instr_code c ffis labs q slot offs i
Proof
  Cases_on `i` \\ simp[instr_lab_def, instr_code_def]
  \\ metis_tac[lab_defined_labs_ext]
QED

Theorem instr_lab_labs_ext:
  EVERY (λl. lab_defined l labs) (instr_lab i) ∧
  labs_ext (labs:num num_map num_map) labs' ⇒
  EVERY (λl. lab_defined l labs') (instr_lab i)
Proof
  Cases_on `i` \\ simp[instr_lab_def] \\ rw[]
  \\ drule_all lab_defined_labs_ext \\ simp[]
QED

Theorem term_code_labs_ext:
  EVERY (λl. lab_defined l labs) (term_lab t) ∧ labs_ext labs labs' ⇒
  term_code labs' q t = term_code labs q t
Proof
  Cases_on `t` \\ simp[term_lab_def, term_code_def] \\ rw[]
  \\ drule_all lab_defined_labs_ext \\ simp[]
QED

Theorem term_lab_labs_ext:
  EVERY (λl. lab_defined l labs) (term_lab t) ∧
  labs_ext (labs:num num_map num_map) labs' ⇒
  EVERY (λl. lab_defined l labs') (term_lab t)
Proof
  Cases_on `t` \\ simp[term_lab_def] \\ rw[]
  \\ drule_all lab_defined_labs_ext \\ simp[]
QED

Theorem code_lits_at_mono:
  code_lits_at A allb q a ⇒ code_lits_at A (allb ++ ext) q a
Proof
  rw[code_lits_at_def] \\ irule LIST_REL_mono
  \\ first_assum (irule_at Any) \\ simp[code_at_mono]
QED

Theorem instr_rel_mono:
  instr_rel mc (A:('i,'j) assembler) ffis p labs allb q x ∧
  mc_same mc mc' ∧ labs_ext labs labs' ∧ allb ≼ allb' ⇒
  instr_rel mc' A ffis p labs' allb' q x
Proof
  PairCases_on `x`
  \\ simp[instr_rel_def, instr_good_def, instr_chk_def, mc_same_def]
  \\ strip_tac
  \\ `(instr_code mc.target.config ffis labs' q (LENGTH x2) (icode_offs x1) x0
         : ('i,'j) icode) =
      instr_code mc.target.config ffis labs q (LENGTH x2) (icode_offs x1) x0`
       by (irule instr_code_labs_ext \\ simp[])
  \\ drule_all instr_lab_labs_ext \\ strip_tac
  \\ gvs[IS_PREFIX_APPEND, code_at_mono, code_lits_at_mono]
QED

Theorem term_rel_mono:
  term_rel mc (A:('i,'j) assembler) p labs allb q x ∧
  mc_same mc mc' ∧ labs_ext labs labs' ∧ allb ≼ allb' ⇒
  term_rel mc' A p labs' allb' q x
Proof
  PairCases_on `x`
  \\ simp[term_rel_def, term_good_def, term_chk_def, mc_same_def]
  \\ strip_tac
  \\ `(term_code labs' q x0 : ('i,'j) icode) = term_code labs q x0`
       by (irule term_code_labs_ext \\ simp[])
  \\ drule_all term_lab_labs_ext \\ strip_tac
  \\ gvs[IS_PREFIX_APPEND, code_at_mono]
QED

(* -- frame lemmas -- *)

(* only the pc changes; the next block forgets the flags *)
Theorem state_rel_pc:
  state_rel mc fr A ffis p labs allb s t ms ∧
  target_state_rel mc.target (t with pc := x) ms' ∧ (∀ms. fr FEMPTY ms) ⇒
  state_rel mc fr A ffis p labs allb (clear_flags s) (t with pc := x) ms'
Proof
  rw[state_rel_def, clear_flags_def, dstate_rel_def] \\ gvs[]
QED

Theorem state_rel_facts:
  state_rel (mc:('a,'state,'b) machine_config) fr A ffis p labs allb s
    (t:'a asm_state) ms ⇒
  target_state_rel mc.target t ms ∧ ¬t.failed ∧ t.mem_domain = mem_addresses mc ∧
  t.be = mc.target.config.big_endian ∧
  t.align = mc.target.config.code_alignment ∧
  (case mc.target.config.link_reg of NONE => T | SOME r => t.lr = r) ∧
  encoder_correct mc.target ∧ good_dimindex (:'a) ∧
  assembler_ok mc.target.config A ∧ start_pc_ok mc p ∧
  dstate_rel p labs s.ds t ∧ fr s.ds.flags ms ∧
  code_rel mc A ffis p labs allb s.code
Proof
  simp[state_rel_def]
QED

Theorem bytes_ok_split:
  bytes_ok c A a bs ⇒
  ∃n. bs = enc_code c A a ++ FLAT (REPLICATE n (c.encode (Inst Skip)))
Proof
  simp[bytes_ok_def]
QED

(* -- terminators -- *)

Theorem fallthrough_sim:
  state_rel mc fr A ffis p labs allb (s:('a,lab_to_target$config,'ffi,'i,'j) labSem$state) t ms ∧
  term_rel mc A p labs allb q (FallThrough,a,bs,pl) ∧ t.pc = p + n2w q ∧
  (∀ms. fr FEMPTY ms) ⇒
  ∃n t' ms'.
    mreach mc s.ffi ms n mc s.ffi ms' ∧
    state_rel mc fr A ffis p labs allb (clear_flags s) t' ms' ∧
    t'.pc = p + n2w (q + LENGTH bs)
Proof
  rw[term_rel_def, term_good_def, term_chk_def, term_code_def]
  \\ drule state_rel_facts \\ strip_tac
  \\ drule_all state_rel_code_bytes \\ strip_tac
  \\ drule bytes_ok_split
  \\ simp[enc_code_def, enc_asms_def] \\ strip_tac \\ gvs[]
  \\ Q.ISPECL_THEN [`mc`,`n`,`t`,`ms`,`s.ffi`] mp_tac nops_mreach
  \\ impl_tac
  >- (simp[] \\ rpt strip_tac \\ metis_tac[WORD_ADD_ASSOC, word_add_n2w])
  \\ strip_tac
  \\ qexistsl_tac [`m`,`t with pc := t.pc + n2w (n * LENGTH (mc.target.config.encode (Inst Skip)))`,`ms'`]
  \\ rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (irule state_rel_pc \\ simp[] \\ first_assum (irule_at Any))
  \\ simp[] \\ metis_tac[WORD_ADD_ASSOC, word_add_n2w]
QED

(* -- simulation: instructions, terminators, blocks -- *)

Definition term_res_rel_def:
  term_res_rel mc fr A ffis p labs allb q bs s ms res s1 ⇔
    case res of
    | NONE =>
        ∃n t' ms'.
          mreach mc s.ffi ms n mc s1.ffi ms' ∧ s.clock - s1.clock ≤ n ∧
          state_rel mc fr A ffis p labs allb (clear_flags s1) t' ms' ∧
          t'.pc = p + n2w (q + LENGTH bs)
    | SOME (NextBlock (Lab n1 n2)) =>
        ∃n t' ms' q'.
          mreach mc s.ffi ms n mc s1.ffi ms' ∧ s.clock - s1.clock ≤ n ∧
          state_rel mc fr A ffis p labs allb (clear_flags s1) t' ms' ∧
          lab_lookup n1 n2 labs = SOME q' ∧ t'.pc = p + n2w q'
    | SOME (Stop r) =>
        ∃k ms'. evaluate mc s.ffi (s.clock + k) ms = (r, ms', s1.ffi)
End

Theorem state_rel_cut_regs:
  state_rel mc fr A ffis p labs allb s t ms ⇒
  state_rel mc fr A ffis p labs allb (cut_regs c s) t ms
Proof
  Cases_on `c` \\ rw[cut_regs_def, state_rel_def, dstate_rel_def, FLOOKUP_DRESTRICT]
  \\ gvs[]
QED

Theorem goto_res:
  goto (Lab n1 n2) c s = (res,s1) ∧
  state_rel mc fr A ffis p labs allb s t ms ∧
  lab_lookup n1 n2 labs = SOME q' ∧
  (∃n ms'. 0 < n ∧ mreach mc s.ffi ms n mc s.ffi ms' ∧
           target_state_rel mc.target (t with pc := p + n2w q') ms') ∧
  (∀ms. fr FEMPTY ms) ⇒
  term_res_rel mc fr A ffis p labs allb q bs s ms res s1
Proof
  rw[goto_def, term_res_rel_def] \\ simp[]
  >- (qexistsl_tac [`0`,`ms`] \\ simp[Once targetSemTheory.evaluate_def])
  \\ qexistsl_tac [`n`,`t with pc := p + n2w q'`,`ms'`]
  \\ rpt conj_tac
  >- simp[dec_clock_def]
  >- (simp[dec_clock_def] \\ decide_tac)
  >- (simp[dec_clock_def] \\ irule state_rel_pc \\ simp[]
      \\ irule_at Any state_rel_cut_regs \\ simp[] \\ first_assum (irule_at Any))
  \\ simp[]
QED

Theorem jump_target[local]:
  (a:'a word) + b + c + -b = a + c
Proof
  metis_tac[WORD_ADD_ASSOC, WORD_ADD_COMM, WORD_ADD_RINV, WORD_ADD_0]
QED

Theorem halt_target[local]:
  (p:'a word) + n2w q + -n2w (q + k) = p - n2w k
Proof
  simp[GSYM word_add_n2w, WORD_NEG_ADD, jump_target]
QED

Theorem goto_term_sim:
  state_rel mc fr A ffis p labs allb (s:('a,lab_to_target$config,'ffi,'i,'j) labSem$state) t ms ∧
  term_rel mc A p labs allb q (Goto l,a,bs,pl) ∧ t.pc = p + n2w q ∧
  (∀ms. fr FEMPTY ms) ∧ goto l c s = (res,s1) ⇒
  term_res_rel mc fr A ffis p labs allb q bs s ms res s1
Proof
  Cases_on `l` \\ rename1 `Lab n1 n2`
  \\ rw[term_rel_def, term_good_def, term_chk_def, term_code_def, term_lab_def]
  \\ drule state_rel_facts \\ strip_tac
  \\ drule_all state_rel_code_bytes \\ strip_tac
  \\ fs[lab_defined_lab_lookup] \\ imp_res_tac lab_lookup_lab_pos \\ fs[]
  \\ drule bytes_ok_split \\ simp[enc_code_def, enc_asms_def] \\ strip_tac
  \\ fs[code_ok_def]
  \\ `∃n ms'. 0 < n ∧ mreach mc s.ffi ms n mc s.ffi ms' ∧
              target_state_rel mc.target (t with pc := p + n2w q') ms'`
       suffices_by (strip_tac \\ irule goto_res \\ metis_tac[])
  \\ Q.ISPECL_THEN [`mc`,`t`,`ms`,`s.ffi`,`Jump (&q' − &q)`] mp_tac asm_step_mreach
  \\ impl_tac
  >- (
    fs[asm_def, jump_to_offset_def, upd_pc_def]
    \\ conj_tac
    >- (
      qpat_x_assum `bytes_in_memory _ (_ ++ _) _ _` mp_tac
      \\ simp[bytes_in_memory_APPEND])
    \\ rpt strip_tac
    \\ qpat_x_assum `∀k. k < _ + _ ⇒ _` (qspec_then `k` mp_tac) \\ simp[]
    \\ metis_tac[WORD_ADD_ASSOC, word_add_n2w, WORD_ADD_COMM])
  \\ simp[asm_def, jump_to_offset_def, upd_pc_def, jump_target]
  \\ strip_tac \\ qexistsl_tac [`n'`,`ms'`] \\ fs[]
QED

Theorem state_rel_nops:
  state_rel mc fr A ffis p labs allb s t ms ∧
  target_state_rel mc.target (t with pc := x) ms1 ∧
  bytes_in_memory x (FLAT (REPLICATE n (mc.target.config.encode (Inst Skip))))
    t.mem t.mem_domain ∧
  (∀k. k < n * LENGTH (mc.target.config.encode (Inst Skip)) ⇒
       ¬MEM (x + n2w k) mc.ffi_entry_pcs) ∧
  (∀ms. fr FEMPTY ms) ⇒
  ∃m ms2. mreach mc ffi ms1 m mc ffi ms2 ∧
    state_rel mc fr A ffis p labs allb (clear_flags s)
      (t with pc := x + n2w (n * LENGTH (mc.target.config.encode (Inst Skip)))) ms2
Proof
  strip_tac \\ drule state_rel_facts \\ strip_tac
  \\ Q.ISPECL_THEN [`mc`,`n`,`t with pc := x`,`ms1`,`ffi`] mp_tac nops_mreach
  \\ fs[] \\ strip_tac
  \\ qexistsl_tac [`m`,`ms'`] \\ simp[]
  \\ irule state_rel_pc \\ simp[] \\ first_assum (irule_at Any)
QED

Theorem condgoto_term_sim:
  step_term isa (CondGoto j l) c (s:('a,lab_to_target$config,'ffi,'i,'j) labSem$state) = (res,s1) ∧
  res ≠ SOME (Stop Error) ∧
  state_rel (mc:('a,'state,'b) machine_config) fr A ffis p labs allb s t ms ∧
  term_rel mc A p labs allb q (CondGoto j l,a,bs,pl) ∧ t.pc = p + n2w q ∧
  cond_correct (:'ffi) mc.target fr isa A ∧ (∀ms. fr FEMPTY ms) ⇒
  term_res_rel mc fr A ffis p labs allb q bs s ms res s1
Proof
  Cases_on `l` \\ rename1 `Lab n1 n2`
  \\ rw[term_rel_def, term_good_def, term_chk_def, term_code_def, term_lab_def]
  \\ drule state_rel_facts \\ strip_tac
  \\ drule_all state_rel_code_bytes \\ strip_tac
  \\ fs[lab_defined_lab_lookup] \\ imp_res_tac lab_lookup_lab_pos \\ fs[]
  \\ drule bytes_ok_split \\ simp[enc_code_def] \\ strip_tac
  \\ fs[code_ok_def]
  \\ qpat_x_assum `step_term _ _ _ _ = _` mp_tac
  \\ simp[step_term_def] \\ Cases_on `isa.cond j s.ds` \\ simp[]
  \\ rename1 `isa.cond j s.ds = SOME b`
  \\ qpat_x_assum `cond_correct _ _ _ _ _` mp_tac
  \\ simp[cond_correct_def]
  \\ disch_then (qspecl_then [`mc`,`j`,`&q' − &q`,`b`,`s.ds`,`t`,`ms`,`p`,`labs`,`s.ffi`] mp_tac)
  \\ impl_tac
  >- (
    fs[] \\ rpt conj_tac
    >- fs[code_rel_def]
    >- fs[start_pc_ok_def]
    >- (
      qpat_x_assum `bytes_in_memory _ (_ ++ _) _ _` mp_tac
      \\ fs[bytes_in_memory_APPEND])
    \\ rpt strip_tac
    \\ qpat_x_assum `∀k. k < _ + _ ⇒ _` (qspec_then `k` mp_tac)
    \\ fs[GSYM word_add_n2w])
  \\ strip_tac \\ Cases_on `b` \\ fs[]
  >- (
    strip_tac
    \\ `∃n ms'. 0 < n ∧ mreach mc s.ffi ms n mc s.ffi ms' ∧
                target_state_rel mc.target (t with pc := p + n2w q') ms'` by (
      qexistsl_tac [`n'`,`ms''`]
      \\ `n2w q' + t.pc + -n2w q = p + n2w q'` by (
        fs[] \\ metis_tac[WORD_ADD_ASSOC, WORD_ADD_COMM, WORD_ADD_RINV, WORD_ADD_0])
      \\ fs[mreach_def])
    \\ irule goto_res \\ metis_tac[])
  \\ strip_tac \\ gvs[term_res_rel_def]
  \\ qabbrev_tac `cb = A.cenc j (&lab_pos (Lab n1 n2) labs − &q)`
  \\ qabbrev_tac `nop = mc.target.config.encode (Inst Skip)`
  \\ sg `∃m ms2. mreach mc s.ffi ms'' m mc s.ffi ms2 ∧
           state_rel mc fr A ffis p labs allb (clear_flags s)
             (t with pc := p + n2w q + n2w (LENGTH cb) + n2w (n * LENGTH nop)) ms2`
  >- (
    qunabbrev_tac `nop` \\ irule state_rel_nops
    \\ rpt conj_tac
    >- first_assum ACCEPT_TAC
    >- (
      rpt strip_tac
      \\ qpat_x_assum `∀k. k < LENGTH cb + _ ⇒ _` (qspec_then `LENGTH cb + k` mp_tac)
      \\ fs[GSYM word_add_n2w])
    >- first_assum ACCEPT_TAC
    >- (
      qpat_x_assum `bytes_in_memory _ (_ ++ _) _ _` mp_tac
      \\ fs[bytes_in_memory_APPEND])
    \\ metis_tac[])
  \\ fs[]
  \\ qexistsl_tac [`n' + m`,
       `t with pc := p + n2w q + n2w (LENGTH cb) + n2w (n * LENGTH nop)`, `ms2`]
  \\ rpt conj_tac
  >- (irule mreach_trans \\ first_assum (irule_at Any) \\ fs[mreach_def])
  >- first_assum ACCEPT_TAC
  \\ simp[GSYM word_add_n2w]
QED

Theorem gotoreg_term_sim:
  step_term isa (GotoReg r) c (s:('a,lab_to_target$config,'ffi,'i,'j) labSem$state) = (res,s1) ∧
  res ≠ SOME (Stop Error) ∧
  state_rel (mc:('a,'state,'b) machine_config) fr A ffis p labs allb s t ms ∧
  term_rel mc A p labs allb q (GotoReg r,a,bs,pl) ∧ t.pc = p + n2w q ∧
  (∀ms. fr FEMPTY ms) ⇒
  term_res_rel mc fr A ffis p labs allb q bs s ms res s1
Proof
  rw[term_rel_def, term_good_def, term_chk_def, term_code_def]
  \\ drule state_rel_facts \\ strip_tac
  \\ drule_all state_rel_code_bytes \\ strip_tac
  \\ drule bytes_ok_split \\ simp[enc_code_def, enc_asms_def] \\ strip_tac
  \\ fs[code_ok_def]
  \\ qpat_x_assum `step_term _ _ _ _ = _` mp_tac
  \\ simp[step_term_def] \\ Cases_on `get_reg r s.ds` \\ simp[]
  \\ rename1 `get_reg r s.ds = SOME v` \\ Cases_on `v` \\ simp[]
  \\ rename1 `get_reg r s.ds = SOME (Loc n1 n2)`
  \\ strip_tac
  \\ sg `∃q'. lab_lookup n1 n2 labs = SOME q' ∧ t.regs r = p + n2w q'`
  >- (
    fs[dstate_rel_def, get_reg_def]
    \\ first_x_assum drule \\ simp[word_loc_val_def, CaseEq"option"]
    \\ metis_tac[])
  \\ fs[]
  \\ sg `aligned mc.target.config.code_alignment (p + n2w q')`
  >- (
    irule (CONJUNCT1 (SPEC_ALL (UNDISCH (SPEC_ALL aligned_add_sub_cor))) |> DISCH_ALL)
    \\ conj_tac
    >- (fs[state_rel_def, aligned_bitwise_and] \\ metis_tac[WORD_AND_COMM])
    \\ irule MOD_0_aligned \\ fs[code_rel_def] \\ metis_tac[])
  \\ `∃n ms'. 0 < n ∧ mreach mc s.ffi ms n mc s.ffi ms' ∧
              target_state_rel mc.target (t with pc := p + n2w q') ms'`
       suffices_by (strip_tac \\ irule goto_res \\ metis_tac[])
  \\ Q.ISPECL_THEN [`mc`,`t`,`ms`,`s.ffi`,`JumpReg r`] mp_tac asm_step_mreach
  \\ impl_tac
  >- (
    fs[asm_def, upd_pc_def, read_reg_def, assert_def]
    \\ conj_tac
    >- (
      qpat_x_assum `bytes_in_memory _ (_ ++ _) _ _` mp_tac
      \\ simp[bytes_in_memory_APPEND])
    \\ rpt strip_tac
    \\ qpat_x_assum `∀k. k < _ + _ ⇒ _` (qspec_then `k` mp_tac) \\ simp[]
    \\ metis_tac[WORD_ADD_ASSOC, word_add_n2w, WORD_ADD_COMM])
  \\ fs[asm_def, upd_pc_def, read_reg_def, assert_def]
  \\ `t with <|pc := p + n2w q'; failed := F|> = t with pc := p + n2w q'`
       by fs[asm_state_component_equality]
  \\ pop_assum SUBST1_TAC \\ simp[]
QED

Theorem state_rel_special_pcs:
  state_rel mc fr A ffis p labs allb s t ms ⇒
  mc.halt_pc ∉ mem_addresses mc ∧ mc.install_pc ∉ mem_addresses mc ∧
  mc.malloc_pc ∉ mem_addresses mc ∧ mc.free_pc ∉ mem_addresses mc
Proof
  strip_tac
  \\ `start_pc_ok mc p ∧
      malloc_inv mc.malloc_arena s.ds.mem_domain mc.malloc_state ∧
      (∀b. byte_align b ∈ mc.malloc_arena ⇒
           b ≠ mc.halt_pc ∧ b ≠ mc.install_pc ∧
           b ≠ mc.malloc_pc ∧ b ≠ mc.free_pc)` by fs[state_rel_def]
  \\ qpat_x_assum `state_rel _ _ _ _ _ _ _ _ _ _` kall_tac
  \\ fs[start_pc_ok_def, mem_addresses_def, malloc_bytes_def, malloc_inv_def]
  \\ rpt strip_tac \\ metis_tac[IN_INTER]
QED

Theorem exit_term_sim:
  step_term isa Exit c (s:('a,lab_to_target$config,'ffi,'i,'j) labSem$state) = (res,s1) ∧
  res ≠ SOME (Stop Error) ∧
  state_rel (mc:('a,'state,'b) machine_config) fr A ffis p labs allb s t ms ∧
  term_rel mc A p labs allb q (Exit,a,bs,pl) ∧ t.pc = p + n2w q ∧
  (∀ms. fr FEMPTY ms) ⇒
  term_res_rel mc fr A ffis p labs allb q bs s ms res s1
Proof
  rw[term_rel_def, term_good_def, term_chk_def, term_code_def]
  \\ drule state_rel_facts \\ strip_tac
  \\ drule state_rel_special_pcs \\ strip_tac
  \\ drule_all state_rel_code_bytes \\ strip_tac
  \\ drule bytes_ok_split \\ simp[enc_code_def, enc_asms_def] \\ strip_tac
  \\ fs[code_ok_def]
  \\ qpat_x_assum `step_term _ _ _ _ = _` mp_tac
  \\ simp[step_term_def] \\ Cases_on `get_word s.ptr_reg s.ds` \\ simp[]
  \\ strip_tac \\ gvs[term_res_rel_def]
  \\ rename1 `get_word _ _ = SOME w`
  \\ sg `t.regs mc.ptr_reg = w`
  >- (
    `s.ptr_reg = mc.ptr_reg` by fs[state_rel_def]
    \\ gvs[get_word_def, AllCaseEqs(), dstate_rel_def]
    \\ first_x_assum drule \\ simp[word_loc_val_def])
  \\ Q.ISPECL_THEN [`mc`,`t`,`ms`,`s.ffi`,`Jump (-&(q + ffi_offset))`] mp_tac asm_step_mreach
  \\ impl_tac
  >- (
    fs[asm_def, jump_to_offset_def, upd_pc_def]
    \\ conj_tac
    >- (
      qpat_x_assum `bytes_in_memory _ (_ ++ _) _ _` mp_tac
      \\ simp[bytes_in_memory_APPEND])
    \\ rpt strip_tac
    \\ qpat_x_assum `∀k. k < _ + _ ⇒ _` (qspec_then `k` mp_tac) \\ simp[]
    \\ metis_tac[WORD_ADD_ASSOC, word_add_n2w, WORD_ADD_COMM])
  \\ simp[asm_def, jump_to_offset_def, upd_pc_def] \\ strip_tac
  \\ `p + n2w q + -n2w (q + ffi_offset) = mc.halt_pc` by fs[start_pc_ok_def, halt_target]
  \\ `mc.target.get_pc ms' = mc.halt_pc ∧ mc.target.get_reg ms' mc.ptr_reg = w` by (
    fs[target_state_rel_def]
    \\ `reg_ok mc.ptr_reg mc.target.config` by fs[state_rel_def]
    \\ fs[reg_ok_def])
  \\ sg `evaluate mc s.ffi (s.clock + 1) ms' =
        (Halt (if w = 0w then Success else Resource_limit_hit), ms', s.ffi)`
  >- (simp[Once targetSemTheory.evaluate_def] \\ rw[])
  \\ drule mreach_evaluate_res \\ disch_then drule
  \\ disch_then (qspec_then `s.clock` mp_tac) \\ simp[]
QED

Definition instr_res_rel_def:
  instr_res_rel mc fr A ffis p labs allb q bs s ms res s1 ⇔
    case res of
    | NONE =>
        ∃n mc' labs' allb' t' ms'.
          mreach mc s.ffi ms n mc' s1.ffi ms' ∧ s.clock - s1.clock ≤ n ∧
          state_rel mc' fr A ffis p labs' allb' s1 t' ms' ∧
          mc_same mc mc' ∧ labs_ext labs labs' ∧ allb ≼ allb' ∧
          t'.pc = p + n2w (q + LENGTH bs)
    | SOME r =>
        ∃k ms'. evaluate mc s.ffi (s.clock + k) ms = (r, ms', s1.ffi)
End

Theorem dstate_rel_get_word:
  dstate_rel p labs ds t ∧ get_word r ds = SOME w ⇒ t.regs r = w
Proof
  rw[dstate_rel_def, get_word_def, AllCaseEqs()] \\ res_tac \\ fs[word_loc_val_def]
QED

Theorem dstate_rel_get_reg:
  dstate_rel p labs ds t ∧ get_reg r ds = SOME v ⇒
  word_loc_val p labs v = SOME (t.regs r)
Proof
  rw[dstate_rel_def, get_reg_def]
QED

Theorem dstate_rel_get_fp:
  dstate_rel p labs ds t ∧ get_fp d ds = SOME f ⇒ t.fp_regs d = f
Proof
  rw[dstate_rel_def, get_fp_def]
QED

Theorem dstate_rel_set_reg:
  dstate_rel p labs ds t ∧ word_loc_val p labs v = SOME w ⇒
  dstate_rel p labs (set_reg r v ds) (upd_reg r w t)
Proof
  rw[dstate_rel_def, set_reg_def, upd_reg_def, FLOOKUP_UPDATE, APPLY_UPDATE_THM]
  \\ rw[] \\ gvs[]
QED

Theorem dstate_rel_set_fp:
  dstate_rel p labs ds t ⇒ dstate_rel p labs (set_fp d f ds) (upd_fp_reg d f t)
Proof
  rw[dstate_rel_def, set_fp_def, upd_fp_reg_def, FLOOKUP_UPDATE, APPLY_UPDATE_THM]
  \\ rw[] \\ gvs[]
QED

Theorem bytes_in_mem_mono:
  ∀xs a.
    bytes_in_mem a xs m d k ∧
    (∀x. x ∈ d ∧ x ∉ k ⇒ m' x = m x ∧ x ∈ d' ∧ x ∉ k') ⇒
    bytes_in_mem a xs m' d' k'
Proof
  Induct \\ rw[bytes_in_mem_def]
QED

Theorem state_rel_inst:
  state_rel mc fr A ffis p labs allb s t ms ∧
  target_state_rel mc.target t' ms' ∧ ¬t'.failed ∧
  t'.mem_domain = t.mem_domain ∧ t'.be = t.be ∧ t'.align = t.align ∧
  t'.lr = t.lr ∧ dstate_rel p labs ds' t' ∧ fr ds'.flags ms' ∧
  ds'.mem_domain = s.ds.mem_domain ∧
  (∀a. byte_align a ∉ s.ds.mem_domain ⇒ t'.mem a = t.mem a) ⇒
  state_rel mc fr A ffis p labs allb (s with ds := ds') t' ms'
Proof
  fs[state_rel_def] \\ rpt strip_tac
  \\ irule bytes_in_mem_mono \\ first_assum (irule_at Any) \\ fs[]
QED

Theorem n2w_Num_add_i2w[local]:
  0 ≤ &q + off ⇒ (n2w (Num (&q + off)) : 'a word) = n2w q + i2w off
Proof
  strip_tac
  \\ `(n2w (Num (&q + off)) : 'a word) = i2w (&q + off)`
       by gvs[integer_wordTheory.i2w_def, GSYM integerTheory.INT_NOT_LE]
  \\ simp[GSYM integer_wordTheory.word_i2w_add, integer_wordTheory.i2w_pos]
QED

(* the literals of an instruction at q are in memory, relative to its pc *)
Theorem state_rel_lits_in_mem:
  state_rel mc fr A ffis p labs allb s t ms ∧
  LIST_REL (λoff l. 0 ≤ &q + off ∧ code_at allb (Num (&q + off)) l) offs ls ⇒
  LIST_REL (λoff l. bytes_in_memory (p + n2w q + i2w off) l t.mem t.mem_domain)
    offs ls
Proof
  strip_tac \\ irule LIST_REL_mono \\ first_assum (irule_at Any)
  \\ rw[] \\ drule_all state_rel_code_bytes \\ simp[n2w_Num_add_i2w]
QED

Theorem asm_instr_sim:
  exec_instr isa (Asm i) (s:('a,lab_to_target$config,'ffi,'i,'j) labSem$state) = (res,s1) ∧
  res ≠ SOME Error ∧
  state_rel (mc:('a,'state,'b) machine_config) fr A ffis p labs allb s t ms ∧
  instr_rel mc A ffis p labs allb q (Asm i,a,bs) ∧ t.pc = p + n2w q ∧
  inst_correct (:'ffi) mc.target fr isa A ⇒
  instr_res_rel mc fr A ffis p labs allb q bs s ms res s1
Proof
  rw[instr_rel_def, instr_good_def, instr_chk_def]
  \\ Cases_on `a` \\ gvs[instr_code_def, icode_offs_def]
  \\ rename1 `IEnc i offs`
  \\ drule state_rel_facts \\ strip_tac
  \\ drule_all state_rel_code_bytes \\ strip_tac
  \\ `LIST_REL (λoff l. bytes_in_memory (p + n2w q + i2w off) l t.mem t.mem_domain)
        offs (A.ilits i)`
       by (drule state_rel_lits_in_mem \\ disch_then irule
           \\ fs[code_lits_at_def])
  \\ drule bytes_ok_split \\ simp[enc_code_def] \\ strip_tac
  \\ fs[code_ok_def]
  \\ qpat_x_assum `exec_instr _ _ _ = _` mp_tac
  \\ simp[exec_instr_def] \\ Cases_on `isa.inst i s.ds` \\ simp[]
  \\ rename1 `isa.inst i s.ds = SOME ds'` \\ strip_tac \\ gvs[instr_res_rel_def]
  \\ qpat_x_assum `inst_correct _ _ _ _ _` mp_tac
  \\ simp[inst_correct_def]
  \\ disch_then (qspecl_then [`mc`,`i`,`offs`,`n`,`s.ds`,`ds'`,`t`,`ms`,`p`,`labs`,
                              `s.ffi`] mp_tac)
  \\ impl_tac
  >- (
    fs[] \\ rpt conj_tac
    >- fs[code_rel_def]
    >- fs[start_pc_ok_def]
    \\ rpt strip_tac
    >- (
      qpat_x_assum `∀k. k < _ + _ ⇒ _` (qspec_then `k` mp_tac)
      \\ fs[GSYM word_add_n2w])
    \\ drule_then (qspec_then `k` mp_tac) bytes_in_mem_EL_imp
    \\ fs[GSYM word_add_n2w])
  \\ strip_tac
  \\ qexistsl_tac [`n'`,`mc`,`labs`,`allb`,`t''`,`ms''`]
  \\ simp[mreach_def]
  \\ conj_tac
  >- (
    irule state_rel_inst
    \\ qpat_assum `state_rel _ _ _ _ _ _ _ _ _ _` (irule_at Any) \\ fs[])
  \\ fs[GSYM word_add_n2w]
QED

Theorem state_rel_set_reg:
  state_rel mc fr A ffis p labs allb s t ms ∧
  target_state_rel mc.target t' ms' ∧ ¬t'.failed ∧
  t'.regs r = w ∧ (∀r'. r' ≠ r ⇒ t'.regs r' = t.regs r') ∧
  t'.fp_regs = t.fp_regs ∧ t'.mem = t.mem ∧ t'.mem_domain = t.mem_domain ∧
  t'.be = t.be ∧ t'.align = t.align ∧ t'.lr = t.lr ∧
  word_loc_val p labs v = SOME w ∧ (∀ms. fr FEMPTY ms) ⇒
  state_rel mc fr A ffis p labs allb (clear_flags (s with ds := set_reg r v s.ds)) t' ms'
Proof
  strip_tac \\ drule state_rel_facts \\ strip_tac
  \\ `clear_flags (s with ds := set_reg r v s.ds) =
      s with ds := (set_reg r v s.ds with flags := FEMPTY)` by simp[clear_flags_def]
  \\ pop_assum SUBST1_TAC
  \\ irule state_rel_inst
  \\ qpat_assum `state_rel _ _ _ _ _ _ _ _ _ _` (irule_at Any)
  \\ fs[set_reg_def, dstate_rel_def, FLOOKUP_UPDATE]
  \\ rw[] \\ gvs[] \\ res_tac \\ gvs[]
QED

Theorem locvalue_instr_sim:
  exec_instr isa (LocValue r l) (s:('a,lab_to_target$config,'ffi,'i,'j) labSem$state) = (res,s1) ∧
  state_rel (mc:('a,'state,'b) machine_config) fr A ffis p labs allb s t ms ∧
  instr_rel mc A ffis p labs allb q (LocValue r l,a,bs) ∧ t.pc = p + n2w q ∧
  (∀ms. fr FEMPTY ms) ⇒
  instr_res_rel mc fr A ffis p labs allb q bs s ms res s1
Proof
  Cases_on `l` \\ rename1 `Lab n1 n2`
  \\ rw[instr_rel_def, instr_good_def, instr_chk_def, instr_code_def, instr_lab_def]
  \\ drule state_rel_facts \\ strip_tac
  \\ drule_all state_rel_code_bytes \\ strip_tac
  \\ fs[lab_defined_lab_lookup] \\ imp_res_tac lab_lookup_lab_pos \\ fs[]
  \\ drule bytes_ok_split \\ simp[enc_code_def, enc_asms_def] \\ strip_tac
  \\ fs[code_ok_def]
  \\ gvs[exec_instr_def, instr_res_rel_def]
  \\ qabbrev_tac `q' = lab_pos (Lab n1 n2) labs`
  \\ qabbrev_tac `lv = asm$Loc r (&q' − &q)`
  \\ qabbrev_tac `nop = mc.target.config.encode (Inst Skip)`
  \\ Q.ISPECL_THEN [`mc`,`t`,`ms`,`s.ffi`,`lv`] mp_tac asm_step_mreach
  \\ impl_tac
  >- (
    fs[Abbr`lv`, asm_def, upd_pc_def, upd_reg_def]
    \\ conj_tac
    >- (
      qpat_x_assum `bytes_in_memory _ (_ ++ _) _ _` mp_tac
      \\ simp[bytes_in_memory_APPEND])
    \\ rpt strip_tac
    \\ qpat_x_assum `∀k. k < _ + _ ⇒ _` (qspec_then `k` mp_tac) \\ simp[]
    \\ metis_tac[WORD_ADD_ASSOC, word_add_n2w, WORD_ADD_COMM])
  \\ qabbrev_tac `t1 = asm lv (t.pc + n2w (LENGTH (mc.target.config.encode lv))) t`
  \\ strip_tac
  \\ Q.ISPECL_THEN [`mc`,`n`,`t1`,`ms'`,`s.ffi`] mp_tac nops_mreach
  \\ impl_tac
  >- (
    qpat_assum `target_state_rel _ t1 _` (fn th => rewrite_tac[th])
    \\ fs[Abbr`t1`, Abbr`lv`, Abbr`nop`, asm_def, upd_pc_def, upd_reg_def]
    \\ conj_tac
    >- (
      qpat_x_assum `bytes_in_memory _ (_ ++ _) _ _` mp_tac
      \\ simp[bytes_in_memory_APPEND])
    \\ rpt strip_tac
    \\ qpat_x_assum `∀k. k < _ + _ ⇒ _`
         (qspec_then `LENGTH (mc.target.config.encode (Loc r (&q' − &q))) + k` mp_tac)
    \\ fs[GSYM word_add_n2w])
  \\ strip_tac
  \\ qexistsl_tac [`n' + m`,`mc`,`labs`,`allb`,
       `t1 with pc := t1.pc + n2w (n * LENGTH nop)`,`ms''`]
  \\ rpt conj_tac
  >- (irule mreach_trans \\ first_assum (irule_at Any) \\ fs[])
  >- (
    irule state_rel_set_reg
    \\ qpat_assum `state_rel _ _ _ _ _ _ _ _ _ _` (irule_at Any)
    \\ simp[Abbr`t1`, Abbr`lv`, asm_def, upd_pc_def, upd_reg_def, APPLY_UPDATE_THM]
    \\ fs[asm_def, upd_pc_def, upd_reg_def, jump_target, word_loc_val_def]
    \\ `n2w q' + t.pc + -n2w q = p + n2w q'` by (
      fs[] \\ metis_tac[WORD_ADD_ASSOC, WORD_ADD_COMM, WORD_ADD_RINV, WORD_ADD_0])
    \\ fs[]
    \\ qpat_x_assum `target_state_rel _ _ ms''` mp_tac
    \\ match_mp_tac EQ_IMPLIES \\ AP_THM_TAC \\ AP_TERM_TAC
    \\ simp[asm_state_component_equality, Abbr`nop`])
  >- simp[]
  >- simp[]
  >- simp[]
  \\ simp[Abbr`t1`, Abbr`lv`, asm_def, upd_pc_def, upd_reg_def]
  \\ simp[GSYM word_add_n2w]
QED

Theorem call_seq_sim:
  state_rel (mc:('a,'state,'b) machine_config) fr A ffis p labs allb s t ms ∧
  t.pc = p + n2w q ∧
  bytes_ok mc.target.config A (Asms (call_asm mc.target.config q (LENGTH bs) k)) bs ∧
  code_ok mc.target.config A (Asms (call_asm mc.target.config q (LENGTH bs) k)) ∧
  code_at allb q bs ∧
  (∀j. j < LENGTH bs ⇒ ¬MEM (p + n2w (j + q)) mc.ffi_entry_pcs) ⇒
  ∃n ms2. 0 < n ∧ mreach mc s.ffi ms n mc s.ffi ms2 ∧
    target_state_rel mc.target
      (t with <| regs := (link_reg_of mc.target.config =+ p + n2w (q + LENGTH bs)) t.regs;
                 pc := p - n2w k |>) ms2
Proof
  strip_tac \\ drule state_rel_facts \\ strip_tac
  \\ drule_all state_rel_code_bytes \\ strip_tac
  \\ drule bytes_ok_split \\ simp[enc_code_def, call_asm_def, enc_asms_def] \\ strip_tac
  \\ fs[code_ok_def, call_asm_def]
  \\ qabbrev_tac `lr = link_reg_of mc.target.config`
  \\ qabbrev_tac `lv = asm$Loc lr (&LENGTH bs)`
  \\ qabbrev_tac `B1 = mc.target.config.encode lv`
  \\ qabbrev_tac `L1 = LENGTH B1`
  \\ qabbrev_tac `jm = asm$Jump (-&(k + (q + L1)))`
  \\ qabbrev_tac `B2 = mc.target.config.encode jm`
  \\ qabbrev_tac `nop = mc.target.config.encode (Inst Skip)`
  \\ `bytes_in_memory (p + n2w q) B1 t.mem t.mem_domain ∧
      bytes_in_memory (p + n2w q + n2w L1) B2 t.mem t.mem_domain ∧
      LENGTH bs = L1 + LENGTH B2 + n * LENGTH nop` by (
    qpat_x_assum `bytes_in_memory _ bs _ _` mp_tac
    \\ qpat_assum `bs = _` (fn th => rewrite_tac[th])
    \\ simp[bytes_in_memory_APPEND, Abbr`L1`])
  \\ qpat_assum `Abbrev (B1 = _)` (fn b1 => qpat_assum `Abbrev (L1 = _)` (fn l1 =>
       Q.ISPECL_THEN [`mc`,`t`,`ms`,`s.ffi`,`lv`]
         (mp_tac o REWRITE_RULE [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] l1)] o
          REWRITE_RULE [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] b1)])
         asm_step_mreach))
  \\ impl_tac
  >- (
    fs[] \\ rpt conj_tac
    >- (qpat_x_assum `bytes_in_memory (p + n2w q) B1 _ _` mp_tac \\ fs[])
    >- (
      rpt strip_tac
      \\ qpat_x_assum `∀j. j < _ ⇒ ¬MEM _ _` (qspec_then `k'` mp_tac)
      \\ fs[GSYM word_add_n2w])
    \\ simp[Abbr`lv`, asm_def, upd_pc_def, upd_reg_def])
  \\ qabbrev_tac `t1 = asm lv (t.pc + n2w L1) t` \\ strip_tac
  \\ qpat_assum `Abbrev (B2 = _)` (fn b2 =>
       Q.ISPECL_THEN [`mc`,`t1`,`ms'`,`s.ffi`,`jm`]
         (mp_tac o REWRITE_RULE [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] b2)])
         asm_step_mreach)
  \\ impl_tac
  >- (
    `t1.pc = t.pc + n2w L1 ∧ t1.mem = t.mem ∧ ¬t1.failed ∧
     t1.mem_domain = t.mem_domain ∧ t1.be = t.be ∧ t1.align = t.align ∧
     t1.lr = t.lr` by fs[Abbr`t1`, Abbr`lv`, asm_def, upd_pc_def, upd_reg_def]
    \\ fs[] \\ rpt conj_tac
    >- (qpat_x_assum `bytes_in_memory _ B2 _ _` mp_tac \\ fs[])
    >- (
      rpt strip_tac
      \\ qpat_x_assum `∀j. j < _ ⇒ ¬MEM _ _` (qspec_then `L1 + k'` mp_tac)
      \\ fs[GSYM word_add_n2w])
    \\ simp[Abbr`jm`, asm_def, jump_to_offset_def, upd_pc_def])
  \\ strip_tac
  \\ qexistsl_tac [`n' + n''`,`ms''`]
  \\ conj_tac >- simp[]
  \\ conj_tac >- (irule mreach_trans \\ metis_tac[])
  \\ qpat_x_assum `target_state_rel _ (asm jm _ _) _` mp_tac
  \\ match_mp_tac EQ_IMPLIES \\ AP_THM_TAC \\ AP_TERM_TAC
  \\ simp[Abbr`jm`, Abbr`t1`, Abbr`lv`, asm_def, jump_to_offset_def, upd_pc_def,
          upd_reg_def, asm_state_component_equality]
  \\ simp[GSYM word_add_n2w, WORD_NEG_ADD]
  \\ conj_tac
  >- simp[integer_wordTheory.i2w_def, GSYM word_add_n2w]
  \\ metis_tac[WORD_ADD_ASSOC, WORD_ADD_COMM, WORD_ADD_RINV, WORD_ADD_0]
QED

Theorem special_pcs_distinct:
  start_pc_ok (mc:('a,'state,'b) machine_config) p ∧ good_dimindex (:'a) ⇒
  mc.free_pc ≠ mc.halt_pc ∧ mc.free_pc ≠ mc.install_pc ∧ mc.free_pc ≠ mc.malloc_pc ∧
  mc.malloc_pc ≠ mc.halt_pc ∧ mc.malloc_pc ≠ mc.install_pc ∧
  mc.install_pc ≠ mc.halt_pc
Proof
  rw[start_pc_ok_def]
  \\ qpat_x_assum `_ = mc.free_pc` (SUBST_ALL_TAC o SYM)
  \\ qpat_x_assum `_ = mc.malloc_pc` (SUBST_ALL_TAC o SYM)
  \\ qpat_x_assum `_ = mc.install_pc` (SUBST_ALL_TAC o SYM)
  \\ qpat_x_assum `_ = mc.halt_pc` (SUBST_ALL_TAC o SYM)
  \\ fs[good_dimindex_def] \\ fs[dimword_def, ffi_offset_def]
QED

Theorem evaluate_free_step:
  mc.target.get_pc ms = mc.free_pc ∧ mc.free_pc ∉ mem_addresses mc ∧
  mc.free_pc ≠ mc.halt_pc ∧ mc.free_pc ≠ mc.install_pc ∧ mc.free_pc ≠ mc.malloc_pc ∧
  mc.target.get_reg ms mc.ptr_reg = a ∧
  (some n. (a, n) ∈ mc.malloc_state) = SOME n ⇒
  ∀ffi. mreach (mc:('a,'state,'b) machine_config) ffi ms 1
    (mc with <| malloc_state := mc.malloc_state DELETE (a, n);
                free_interfer := shift_seq 1 mc.free_interfer |>)
    ffi (mc.free_interfer 0 ms)
Proof
  rw[mreach_def] \\ simp[Once targetSemTheory.evaluate_def, apply_oracle_def]
QED

Theorem ret_addr_aligned:
  state_rel mc fr A ffis p labs allb s t ms ∧
  q MOD 2 ** mc.target.config.code_alignment = 0 ∧
  bytes_ok mc.target.config A c bs ∧ code_ok mc.target.config A c ⇒
  aligned mc.target.config.code_alignment (p + n2w (q + LENGTH bs))
Proof
  strip_tac
  \\ `enc_ok mc.target.config ∧ assembler_ok mc.target.config A ∧
      (n2w (2 ** mc.target.config.code_alignment - 1) && p) = 0w`
       by fs[state_rel_def, encoder_correct_def, target_ok_def]
  \\ drule_all bytes_ok_LENGTH_aligned \\ strip_tac
  \\ irule (CONJUNCT1 (SPEC_ALL (UNDISCH (SPEC_ALL aligned_add_sub_cor))) |> DISCH_ALL)
  \\ conj_tac
  >- (simp[aligned_bitwise_and] \\ metis_tac[WORD_AND_COMM])
  \\ irule MOD_0_aligned
  \\ once_rewrite_tac[GSYM MOD_PLUS] \\ simp[]
QED

Theorem code_rel_mc_same:
  code_rel mc (A:('i,'j) assembler) ffis p labs allb code ∧ mc_same mc mc' ⇒
  code_rel mc' A ffis p labs allb code
Proof
  rw[code_rel_def]
  >- (
    first_x_assum drule \\ strip_tac \\ qexistsl_tac [`abs`,`q`] \\ simp[]
    \\ irule blocks_lay_mono
    \\ qexistsl_tac [`instr_rel mc A ffis p labs allb`,`term_rel mc A p labs allb`]
    \\ simp[] \\ metis_tac[instr_rel_mono, term_rel_mono, labs_ext_refl,
                           rich_listTheory.IS_PREFIX_REFL])
  \\ fs[mc_same_def] \\ metis_tac[]
QED

Theorem interfer_ok_free_upd[local]:
  (start_pc_ok (mc with <| malloc_state := m; free_interfer := f |>) p ⇔
   start_pc_ok mc p) ∧
  (ffi_interfer_ok p (mc with <| malloc_state := m; free_interfer := f |>) ⇔
   ffi_interfer_ok p mc) ∧
  (malloc_interfer_ok p (mc with <| malloc_state := m; free_interfer := f |>) ⇔
   malloc_interfer_ok p mc) ∧
  (install_interfer_ok p cb (mc with <| malloc_state := m; free_interfer := f |>) ⇔
   install_interfer_ok p cb mc)
Proof
  simp[start_pc_ok_def, ffi_interfer_ok_def, malloc_interfer_ok_def,
       install_interfer_ok_def, read_ffi_bytearrays_def, read_ffi_bytearray_def,
       mem_addresses_def]
QED

Theorem free_interfer_ok_shift[local]:
  free_interfer_ok p mc ⇒
  free_interfer_ok p (mc with <| malloc_state := m;
                                 free_interfer := shift_seq 1 mc.free_interfer |>)
Proof
  rw[free_interfer_ok_def, shift_seq_def]
  \\ first_x_assum drule_all \\ disch_then (qspec_then `k + 1` mp_tac) \\ simp[]
QED

Theorem malloc_bytes_DELETE[local]:
  byte_align b ∉ malloc_span a n ⇒
  (b ∈ malloc_bytes (mst DELETE (a,n)) ⇔ b ∈ malloc_bytes mst)
Proof
  rw[malloc_bytes_def, IN_malloc_domain] \\ metis_tac[]
QED

Theorem free_instr_sim:
  exec_instr isa Free (s:('a,lab_to_target$config,'ffi,'i,'j) labSem$state) = (res,s1) ∧
  res ≠ SOME Error ∧
  state_rel (mc:('a,'state,'b) machine_config) fr A ffis p labs allb s t ms ∧
  instr_rel mc A ffis p labs allb q (Free,a,bs) ∧ t.pc = p + n2w q ∧
  (∀ms. fr FEMPTY ms) ⇒
  instr_res_rel mc fr A ffis p labs allb q bs s ms res s1
Proof
  rw[instr_rel_def, instr_good_def, instr_chk_def, instr_code_def]
  \\ drule_all call_seq_sim \\ strip_tac
  \\ qpat_x_assum `exec_instr _ _ _ = _` mp_tac
  \\ simp[exec_instr_def, free_def, AllCaseEqs()] \\ strip_tac \\ gvs[instr_res_rel_def]
  \\ `s.ptr_reg = mc.ptr_reg ∧ s.malloc_state = mc.malloc_state ∧
      reg_ok mc.ptr_reg mc.target.config ∧
      link_reg_of mc.target.config ≠ mc.ptr_reg ∧ start_pc_ok mc p ∧
      good_dimindex (:'a) ∧ free_interfer_ok p mc ∧ dstate_rel p labs s.ds t`
       by fs[state_rel_def]
  \\ fs[clear_flags_def]
  \\ `get_word mc.ptr_reg s.ds = SOME a` by fs[get_word_def]
  \\ `t.regs mc.ptr_reg = a` by metis_tac[dstate_rel_get_word]
  \\ qmatch_asmsub_abbrev_tac `target_state_rel _ t2 ms2`
  \\ sg `mc.target.get_pc ms2 = mc.free_pc ∧ mc.target.get_reg ms2 mc.ptr_reg = a`
  >- (
    fs[target_state_rel_def, Abbr`t2`, reg_ok_def, start_pc_ok_def, APPLY_UPDATE_THM])
  \\ drule state_rel_special_pcs \\ strip_tac
  \\ drule_all special_pcs_distinct \\ strip_tac
  \\ qpat_x_assum `free_interfer_ok _ _` (mp_tac o REWRITE_RULE[free_interfer_ok_def])
  \\ disch_then (qspecl_then [`ms2`,`t2`,`0`,`mc.malloc_state`,`a`,`n'`] mp_tac)
  \\ impl_tac
  >- (
    `t.mem_domain = mem_addresses mc` by fs[state_rel_def]
    \\ imp_res_tac some_malloc_state
    \\ fs[Abbr`t2`, APPLY_UPDATE_THM, GSYM link_reg_of_def, mem_addresses_def]
    \\ drule_all ret_addr_aligned \\ simp[])
  \\ simp[] \\ strip_tac
  \\ qabbrev_tac `ms3 = mc.free_interfer 0 ms2`
  \\ qabbrev_tac `mc' = mc with <| free_interfer := shift_seq 1 mc.free_interfer;
                                   malloc_state := mc.malloc_state DELETE (a,n') |>`
  \\ qabbrev_tac `t3 = t with <|
       regs := (λr. if MEM r mc.callee_saved_regs ∨ ¬(r < mc.target.config.reg_count) ∨
                       MEM r mc.target.config.avoid_regs
                    then t2.regs r else mc.target.get_reg ms3 r);
       fp_regs := (λr. mc.target.get_fp_reg ms3 r);
       mem_domain := mem_addresses mc';
       pc := p + n2w (q + LENGTH bs) |>`
  \\ qexistsl_tac [`n + 1`, `mc'`, `labs`, `allb`, `t3`, `ms3`]
  \\ rpt conj_tac
  >- (
    irule mreach_trans \\ qexistsl_tac [`s.ffi`,`mc`,`ms2`] \\ fs[]
    \\ simp[Abbr`mc'`, Abbr`ms3`] \\ irule evaluate_free_step \\ fs[])
  >- (
    qpat_x_assum `state_rel _ _ _ _ _ _ _ _ _ _` (fn th =>
      map_every assume_tac (CONJUNCTS (REWRITE_RULE [state_rel_def] th)))
    \\ imp_res_tac some_malloc_state
    \\ drule_all malloc_inv_free \\ strip_tac
    \\ simp[state_rel_def, Abbr`mc'`, Abbr`t3`, interfer_ok_free_upd,
            free_interfer_ok_shift]
    \\ `t2.regs (link_reg_of mc.target.config) = p + n2w (q + LENGTH bs) ∧
        t2.mem = t.mem` by simp[Abbr`t2`, APPLY_UPDATE_THM]
    \\ rpt conj_tac
    >- (
      fs[target_state_rel_def, mem_addresses_def, GSYM link_reg_of_def]
      \\ rw[] \\ fs[])
    >- fs[]
    >- (
      qpat_x_assum `dstate_rel _ _ _ _` (strip_assume_tac o REWRITE_RULE [dstate_rel_def])
      \\ simp[dstate_rel_def, call_regs_def, FLOOKUP_DRESTRICT, DOMSUB_FLOOKUP_THM,
              mem_addresses_def]
      \\ conj_tac
      >- (
        rpt strip_tac
        \\ `MEM r mc.callee_saved_regs` by fs[SUBSET_DEF]
        \\ fs[Abbr`t2`, APPLY_UPDATE_THM])
      \\ gen_tac \\ strip_tac
      \\ qpat_x_assum `∀a. byte_align a ∈ s.ds.mem_domain ⇒ _` drule
      \\ strip_tac \\ conj_tac
      >- (
        qpat_x_assum `a' ∈ t.mem_domain` mp_tac
        \\ qpat_x_assum `t.mem_domain = mem_addresses mc` (fn th => rewrite_tac [th])
        \\ drule_then (fn th => simp[th, mem_addresses_def]) malloc_bytes_DELETE)
      \\ qpat_x_assum `word_loc_val_byte _ _ _ _ _ = _` mp_tac
      \\ qpat_x_assum `s.ds.be ⇔ t.be` (fn th => rewrite_tac [th])
      \\ qpat_x_assum `t.be ⇔ _` (fn th => rewrite_tac [th]))
    >- (irule code_rel_mc_same \\ first_assum (irule_at Any) \\ simp[mc_same_def])
    >- (irule bytes_in_mem_mono \\ first_assum (irule_at Any) \\ simp[])
    \\ fs[])
  >- simp[mc_same_def, Abbr`mc'`]
  >- simp[]
  >- simp[]
  \\ simp[Abbr`t3`]
QED

Theorem evaluate_malloc_step:
  mc.target.get_pc ms = mc.malloc_pc ∧ mc.malloc_pc ∉ mem_addresses mc ∧
  mc.malloc_pc ≠ mc.halt_pc ∧ mc.malloc_pc ≠ mc.install_pc ∧
  w2n (mc.target.get_reg ms mc.ptr_reg) = sz ∧ FST (mc.malloc_oracle 0) = a ∧
  (ok ⇔ malloc_ok mc.malloc_arena (malloc_domain mc.malloc_state) a sz) ∧
  mc' = mc with <| malloc_oracle := shift_seq 1 mc.malloc_oracle;
                   malloc_state := (if ok then (a,sz) INSERT mc.malloc_state
                                    else mc.malloc_state);
                   malloc_interfer := shift_seq 1 mc.malloc_interfer |> ⇒
  ∀ffi. mreach (mc:('a,'state,'b) machine_config) ffi ms 1 mc' ffi
          (mc.malloc_interfer 0 ((if ok then a else 0w), ms))
Proof
  rw[mreach_def] \\ simp[Once targetSemTheory.evaluate_def, apply_oracle_def]
QED

Theorem malloc_bytes_INSERT[local]:
  b ∈ malloc_bytes ((a,n) INSERT mst) ⇔
  byte_align b ∈ malloc_span a n ∨ b ∈ malloc_bytes mst
Proof
  simp[malloc_bytes_def, IN_malloc_domain] \\ metis_tac[]
QED

Theorem malloc_ok_malloc_domain[local]:
  malloc_inv arena dom mst ⇒
  (malloc_ok arena (malloc_domain mst) a n ⇔ malloc_ok arena dom a n)
Proof
  strip_tac \\ irule malloc_ok_inv_eq \\ qexists_tac `mst` \\ simp[]
  \\ irule malloc_inv_SUBSET \\ first_assum (irule_at Any)
  \\ drule malloc_inv_domain_SUBSET \\ simp[]
QED

Theorem interfer_ok_malloc_upd[local]:
  (start_pc_ok (mc with <| malloc_oracle := mo; malloc_state := m;
                           malloc_interfer := mi |>) p ⇔ start_pc_ok mc p) ∧
  (ffi_interfer_ok p (mc with <| malloc_oracle := mo; malloc_state := m;
                                 malloc_interfer := mi |>) ⇔ ffi_interfer_ok p mc) ∧
  (free_interfer_ok p (mc with <| malloc_oracle := mo; malloc_state := m;
                                  malloc_interfer := mi |>) ⇔ free_interfer_ok p mc) ∧
  (install_interfer_ok p cb (mc with <| malloc_oracle := mo; malloc_state := m;
                                        malloc_interfer := mi |>) ⇔
   install_interfer_ok p cb mc)
Proof
  simp[start_pc_ok_def, ffi_interfer_ok_def, free_interfer_ok_def,
       install_interfer_ok_def, read_ffi_bytearrays_def, read_ffi_bytearray_def,
       mem_addresses_def]
QED

Theorem malloc_interfer_ok_shift[local]:
  malloc_interfer_ok p mc ⇒
  malloc_interfer_ok p (mc with <| malloc_oracle := shift_seq 1 mc.malloc_oracle;
                                   malloc_state := m;
                                   malloc_interfer := shift_seq 1 mc.malloc_interfer |>)
Proof
  rw[malloc_interfer_ok_def, shift_seq_def]
  \\ first_x_assum drule_all \\ disch_then (qspec_then `k + 1` mp_tac) \\ simp[]
QED

Theorem malloc_unified[local]:
  get_word s.ptr_reg s.ds = SOME sz ∧ s.malloc_oracle 0 = (a,c) ⇒
  malloc (clear_flags s) =
    (NONE, s with <|
       malloc_oracle := shift_seq 1 s.malloc_oracle;
       malloc_state :=
         (if malloc_ok s.malloc_arena s.ds.mem_domain a (w2n sz)
          then (a, w2n sz) INSERT s.malloc_state else s.malloc_state);
       ds := s.ds with <|
         flags := FEMPTY;
         mem_domain :=
           (if malloc_ok s.malloc_arena s.ds.mem_domain a (w2n sz)
            then s.ds.mem_domain ∪ malloc_span a (w2n sz) else s.ds.mem_domain);
         mem := (λx. if malloc_ok s.malloc_arena s.ds.mem_domain a (w2n sz) ∧
                        x ∈ malloc_span a (w2n sz) then Word (c x) else s.ds.mem x);
         regs := call_regs s |+
                   (s.ptr_reg, Word (if malloc_ok s.malloc_arena s.ds.mem_domain a (w2n sz)
                                     then a else 0w));
         fp_regs := FEMPTY |> |>)
Proof
  rw[malloc_def, clear_flags_def, get_word_def, call_regs_def]
  \\ simp[labSemTheory.state_component_equality, dstate_component_equality, FUN_EQ_THM]
QED

Theorem malloc_instr_sim:
  exec_instr isa Malloc (s:('a,lab_to_target$config,'ffi,'i,'j) labSem$state) = (res,s1) ∧
  res ≠ SOME Error ∧
  state_rel (mc:('a,'state,'b) machine_config) fr A ffis p labs allb s t ms ∧
  instr_rel mc A ffis p labs allb q (Malloc,an,bs) ∧ t.pc = p + n2w q ∧
  (∀ms. fr FEMPTY ms) ⇒
  instr_res_rel mc fr A ffis p labs allb q bs s ms res s1
Proof
  rw[instr_rel_def, instr_good_def, instr_chk_def, instr_code_def]
  \\ drule_all call_seq_sim \\ strip_tac
  \\ `s.ptr_reg = mc.ptr_reg ∧ s.malloc_oracle = mc.malloc_oracle ∧
      s.malloc_state = mc.malloc_state ∧ s.malloc_arena = mc.malloc_arena ∧
      reg_ok mc.ptr_reg mc.target.config ∧
      link_reg_of mc.target.config ≠ mc.ptr_reg ∧ start_pc_ok mc p ∧
      good_dimindex (:'a) ∧ malloc_interfer_ok p mc ∧ dstate_rel p labs s.ds t ∧
      malloc_inv mc.malloc_arena s.ds.mem_domain mc.malloc_state`
       by fs[state_rel_def]
  \\ `∃sz. get_word s.ptr_reg s.ds = SOME sz`
       by (Cases_on `get_word s.ptr_reg s.ds`
           \\ gvs[exec_instr_def, malloc_def, clear_flags_def, get_word_def])
  \\ Cases_on `s.malloc_oracle 0` \\ rename1 `s.malloc_oracle 0 = (a0,c)`
  \\ drule_all malloc_unified \\ strip_tac
  \\ qpat_x_assum `exec_instr _ _ _ = _` mp_tac
  \\ simp[exec_instr_def] \\ strip_tac \\ gvs[instr_res_rel_def]
  \\ qabbrev_tac `ok = malloc_ok mc.malloc_arena s.ds.mem_domain a0 (w2n sz)`
  \\ `t.regs mc.ptr_reg = sz` by metis_tac[dstate_rel_get_word]
  \\ qmatch_asmsub_abbrev_tac `target_state_rel _ t2 ms2`
  \\ `t2.regs mc.ptr_reg = sz ∧
      t2.regs (link_reg_of mc.target.config) = p + n2w (q + LENGTH bs) ∧
      t2.mem = t.mem` by fs[Abbr`t2`, APPLY_UPDATE_THM]
  \\ sg `mc.target.get_pc ms2 = mc.malloc_pc ∧ mc.target.get_reg ms2 mc.ptr_reg = sz`
  >- fs[target_state_rel_def, Abbr`t2`, reg_ok_def, start_pc_ok_def]
  \\ drule state_rel_special_pcs \\ strip_tac
  \\ drule_all special_pcs_distinct \\ strip_tac
  \\ `malloc_ok mc.malloc_arena (malloc_domain mc.malloc_state) a0 (w2n sz) ⇔ ok`
       by (drule malloc_ok_malloc_domain \\ simp[Abbr`ok`])
  \\ qpat_x_assum `malloc_interfer_ok _ _` (mp_tac o REWRITE_RULE[malloc_interfer_ok_def])
  \\ disch_then (qspecl_then [`ms2`,`t2`,`0`,`mc.malloc_state`] mp_tac)
  \\ impl_tac
  >- (
    `t.mem_domain = mem_addresses mc` by fs[state_rel_def]
    \\ fs[Abbr`t2`, APPLY_UPDATE_THM, GSYM link_reg_of_def, mem_addresses_def]
    \\ drule_all ret_addr_aligned \\ simp[])
  \\ simp[] \\ strip_tac
  \\ qabbrev_tac `ms3 = mc.malloc_interfer 0 ((if ok then a0 else 0w), ms2)`
  \\ qabbrev_tac `mc' = mc with <|
       malloc_oracle := shift_seq 1 mc.malloc_oracle;
       malloc_state := (if ok then (a0, w2n sz) INSERT mc.malloc_state
                        else mc.malloc_state);
       malloc_interfer := shift_seq 1 mc.malloc_interfer |>`
  \\ qabbrev_tac `t3 = t with <|
       regs := (mc.ptr_reg =+ (if ok then a0 else 0w))
                 (λr. if MEM r mc.callee_saved_regs ∨ ¬(r < mc.target.config.reg_count) ∨
                         MEM r mc.target.config.avoid_regs
                      then t2.regs r else mc.target.get_reg ms3 r);
       fp_regs := (λr. mc.target.get_fp_reg ms3 r);
       mem := (λb. if ok ∧ byte_align b ∈ malloc_span a0 (w2n sz)
                   then mc.target.get_byte ms3 b else t.mem b);
       mem_domain := mem_addresses mc';
       pc := p + n2w (q + LENGTH bs) |>`
  \\ qexistsl_tac [`n + 1`, `mc'`, `labs`, `allb`, `t3`, `ms3`]
  \\ rpt conj_tac
  >- (
    irule mreach_trans \\ qexistsl_tac [`s.ffi`,`mc`,`ms2`] \\ fs[]
    \\ simp[Abbr`ms3`] \\ irule evaluate_malloc_step \\ fs[Abbr`mc'`])
  >- (
    qpat_x_assum `state_rel _ _ _ _ _ _ _ _ _ _` (fn th =>
      map_every assume_tac (CONJUNCTS (REWRITE_RULE [state_rel_def] th)))
    \\ simp[state_rel_def, Abbr`mc'`, Abbr`t3`, interfer_ok_malloc_upd,
            malloc_interfer_ok_shift]
    \\ `ok ⇒ malloc_span a0 (w2n sz) ⊆ mc.malloc_arena`
         by (strip_tac \\ qpat_x_assum `Abbrev (ok ⇔ _)` mp_tac
             \\ simp[markerTheory.Abbrev_def, malloc_ok_def])
    \\ sg `∀x. ok ∧ x ∈ mc.prog_addresses ⇒ byte_align x ∉ malloc_span a0 (w2n sz)`
    >- (
      rpt strip_tac
      \\ `byte_align x ∈ mc.malloc_arena` by (qpat_x_assum `ok ⇒ _` mp_tac \\ simp[SUBSET_DEF])
      \\ qpat_x_assum `∀b. byte_align b ∈ mc.malloc_arena ⇒ _` drule \\ simp[])
    \\ rpt conj_tac
    >- (
      `t2.mem_domain = mem_addresses mc` by simp[Abbr`t2`]
      \\ simp[target_state_rel_def, GSYM link_reg_of_def, APPLY_UPDATE_THM]
      \\ conj_tac
      >- (
        gen_tac \\ Cases_on `ok ∧ byte_align a ∈ malloc_span a0 (w2n sz)`
        >- simp[]
        \\ pop_assum (fn th => rewrite_tac [th] \\ assume_tac th)
        \\ strip_tac
        \\ qpat_x_assum `∀b. b ∈ t2.mem_domain ⇒ _` irule
        \\ qpat_x_assum `a ∈ mem_addresses _` mp_tac
        \\ qpat_x_assum `¬(ok ∧ _)` mp_tac
        \\ Cases_on `ok` \\ simp[mem_addresses_def, malloc_bytes_INSERT])
      \\ rpt strip_tac
      \\ qpat_x_assum `∀r. (MEM r mc.callee_saved_regs ∨ r = mc.ptr_reg) ∧ _ ⇒ _`
           (qspec_then `i` mp_tac)
      \\ Cases_on `mc.ptr_reg = i` \\ Cases_on `MEM i mc.callee_saved_regs` \\ simp[])
    >- fs[]
    >- (
      qpat_x_assum `dstate_rel _ _ _ _` (strip_assume_tac o REWRITE_RULE [dstate_rel_def])
      \\ simp[dstate_rel_def, call_regs_def, FLOOKUP_DRESTRICT, DOMSUB_FLOOKUP_THM,
              FLOOKUP_UPDATE, APPLY_UPDATE_THM]
      \\ conj_tac
      >- (
        rpt gen_tac \\ Cases_on `mc.ptr_reg = r`
        >- (simp[] \\ strip_tac \\ rveq \\ simp[word_loc_val_def])
        \\ simp[] \\ strip_tac
        \\ `MEM r mc.callee_saved_regs`
             by (qpat_x_assum `s.ffi_save_regs ⊆ _` mp_tac \\ simp[SUBSET_DEF])
        \\ simp[Abbr`t2`, APPLY_UPDATE_THM])
      \\ gen_tac \\ Cases_on `ok ∧ byte_align a ∈ malloc_span a0 (w2n sz)`
      >- (
        simp[Abbr`ms3`, mem_addresses_def, malloc_bytes_INSERT, word_loc_val_byte_def,
             word_loc_val_def])
      \\ strip_tac
      \\ `byte_align a ∈ s.ds.mem_domain`
           by (qpat_x_assum `byte_align a ∈ (if _ then _ else _)` mp_tac
               \\ qpat_x_assum `¬(ok ∧ _)` mp_tac \\ Cases_on `ok` \\ simp[])
      \\ qpat_x_assum `∀a. byte_align a ∈ s.ds.mem_domain ⇒ _` drule \\ strip_tac
      \\ conj_tac
      >- (
        qpat_x_assum `a ∈ t.mem_domain` mp_tac
        \\ qpat_x_assum `t.mem_domain = mem_addresses mc` (fn th => rewrite_tac [th])
        \\ Cases_on `ok` \\ simp[mem_addresses_def, malloc_bytes_INSERT]
        \\ strip_tac \\ simp[])
      \\ qpat_x_assum `word_loc_val_byte _ _ _ _ _ = _` mp_tac
      \\ simp[word_loc_val_byte_def])
    >- (
      Cases_on `ok` \\ simp[]
      \\ `malloc_ok mc.malloc_arena s.ds.mem_domain a0 (w2n sz)`
           by fs[markerTheory.Abbrev_def]
      \\ drule_all malloc_inv_malloc \\ simp[])
    >- (irule code_rel_mc_same \\ first_assum (irule_at Any) \\ simp[mc_same_def])
    >- (
      irule bytes_in_mem_mono \\ first_assum (irule_at Any)
      \\ Cases_on `ok` \\ simp[])
    \\ gen_tac \\ strip_tac
    \\ qpat_x_assum `∀n. n < s.code_buffer.space_left ⇒ _` drule
    \\ Cases_on `ok` \\ simp[])
  >- simp[mc_same_def, Abbr`mc'`]
  >- simp[]
  >- simp[]
  \\ simp[Abbr`t3`]
QED

Theorem find_index_SOME_EL[local]:
  find_index x ls 0 = SOME i ⇒ i < LENGTH ls ∧ EL i ls = x
Proof
  strip_tac \\ `MEM x ls` by metis_tac[find_index_NOT_MEM, NOT_SOME_NONE]
  \\ drule find_index_MEM \\ disch_then (qspec_then `0` strip_assume_tac) \\ gvs[]
QED

Theorem ffi_interfer_ok_shift[local]:
  ffi_interfer_ok p mc ⇒
  ffi_interfer_ok p (mc with ffi_interfer := shift_seq 1 mc.ffi_interfer)
Proof
  simp[ffi_interfer_ok_def, shift_seq_def, read_ffi_bytearrays_def,
       read_ffi_bytearray_def, mem_addresses_def]
  \\ strip_tac \\ rpt gen_tac \\ strip_tac
  \\ first_x_assum (qspecl_then [`ms2`,`k + 1`,`index`,`new_bytes`,`t1`,`bytes`,
                                 `bytes2`,`i`,`mst`] mp_tac)
  \\ simp[]
QED

Theorem interfer_ok_ffi_upd[local]:
  (start_pc_ok (mc with ffi_interfer := f) p ⇔ start_pc_ok mc p) ∧
  (malloc_interfer_ok p (mc with ffi_interfer := f) ⇔ malloc_interfer_ok p mc) ∧
  (free_interfer_ok p (mc with ffi_interfer := f) ⇔ free_interfer_ok p mc) ∧
  (install_interfer_ok p cb (mc with ffi_interfer := f) ⇔ install_interfer_ok p cb mc) ∧
  mem_addresses (mc with ffi_interfer := f) = mem_addresses mc
Proof
  simp[start_pc_ok_def, malloc_interfer_ok_def, free_interfer_ok_def,
       install_interfer_ok_def, read_ffi_bytearrays_def, read_ffi_bytearray_def,
       mem_addresses_def]
QED

Theorem state_rel_ffi_shift[local]:
  state_rel mc fr A ffis p labs allb s t ms ⇒
  state_rel (mc with ffi_interfer := shift_seq 1 mc.ffi_interfer) fr A ffis p labs allb
    (s with ffi := f) t ms
Proof
  strip_tac
  \\ `ffi_interfer_ok p mc ∧ code_rel mc A ffis p labs allb s.code` by fs[state_rel_def]
  \\ drule ffi_interfer_ok_shift \\ strip_tac
  \\ `code_rel (mc with ffi_interfer := shift_seq 1 mc.ffi_interfer) A ffis p labs allb s.code`
       by (irule code_rel_mc_same \\ first_assum (irule_at Any) \\ simp[mc_same_def])
  \\ qpat_x_assum `state_rel _ _ _ _ _ _ _ _ _ _` (fn th =>
       map_every assume_tac (CONJUNCTS (REWRITE_RULE [state_rel_def] th)))
  \\ simp[state_rel_def, interfer_ok_ffi_upd] \\ fs[]
QED

Theorem state_rel_code_bytes_ms[local]:
  state_rel mc fr A ffis p labs allb s t ms ∧ code_at allb q (xs ++ ys) ⇒
  bytes_in_memory (p + n2w q) xs (mc.target.get_byte ms) mc.prog_addresses
Proof
  rw[code_at_APPEND] \\ qpat_x_assum `code_at _ (_ + _) _` kall_tac
  \\ drule_all state_rel_code_bytes \\ strip_tac
  \\ `bytes_in_mem (p + n2w q) xs (mc.target.get_byte ms) mc.prog_addresses
        {a | byte_align a ∈ s.ds.mem_domain}`
       suffices_by metis_tac[bytes_in_mem_IMP_memory, SUBSET_REFL]
  \\ irule bytes_in_mem_mono \\ first_assum (irule_at Any)
  \\ `target_state_rel mc.target t ms ∧ t.mem_domain = mem_addresses mc` by fs[state_rel_def]
  \\ fs[target_state_rel_def, mem_addresses_def]
QED

Theorem TAKE_word_to_bytes[local]:
  good_dimindex (:'a) ∧ (n = 1 ∨ n = 2 ∨ n = 4) ⇒
  TAKE n (word_to_bytes (w:'a word) F) = word_to_bytes_aux n w F
Proof
  rw[good_dimindex_def]
  \\ rw[word_to_bytes_def, CONV_RULE numLib.SUC_TO_NUMERAL_DEFN_CONV word_to_bytes_aux_def]
QED

Theorem byte_aligned_MOD[local]:
  good_dimindex (:'a) ∧ byte_aligned (v:'a word) ⇒
  w2n v MOD (dimindex (:'a) DIV 8) = 0
Proof
  rpt strip_tac \\ qpat_x_assum `byte_aligned _` mp_tac \\ fs[good_dimindex_def]
  \\ simp[byte_aligned_def, alignmentTheory.aligned_w2n, EVAL ``LOG2 4``, EVAL ``LOG2 8``]
QED

Theorem share_mem_op_memop[local]:
  share_mem_op op r a s =
    case get_memop_info op of
    | (MappedRead, nb) => share_mem_load r a s (w2n nb)
    | (MappedWrite, nb) => share_mem_store r a s (w2n nb)
Proof
  Cases_on `op` \\ simp[share_mem_op_def, get_memop_info_def]
QED

Theorem sharemem_instr_sim:
  exec_instr isa (ShareMem m r ad) (s:('a,lab_to_target$config,'ffi,'i,'j) labSem$state) =
    (res,s1) ∧ res ≠ SOME Error ∧
  state_rel (mc:('a,'state,'b) machine_config) fr A ffis p labs allb s t ms ∧
  instr_rel mc A ffis p labs allb q (ShareMem m r ad,an,bs) ∧ t.pc = p + n2w q ∧
  (∀ms. fr FEMPTY ms) ⇒
  instr_res_rel mc fr A ffis p labs allb q bs s ms res s1
Proof
  rw[instr_rel_def, instr_good_def, instr_chk_def, instr_code_def]
  \\ Cases_on `s.clock = 0`
  >- (
    gvs[exec_instr_def, instr_res_rel_def]
    \\ qexists_tac `0` \\ simp[Once targetSemTheory.evaluate_def])
  \\ drule state_rel_facts \\ strip_tac
  \\ `s.shared_mem_domain = mc.shared_addresses ∩ byte_aligned ∧
      (∀a. byte_align a ∈ mc.shared_addresses ⇒ a ∈ mc.shared_addresses) ∧
      dstate_rel p labs s.ds t ∧ ffi_interfer_ok p mc ∧
      mmio_pcs_min_index mc.ffi_names = SOME (LENGTH ffis) ∧
      malloc_inv mc.malloc_arena s.ds.mem_domain mc.malloc_state`
       by fs[state_rel_def]
  \\ drule find_index_SOME_EL \\ strip_tac
  \\ `index < LENGTH mc.ffi_names ∧
      p + n2w q ≠ mc.halt_pc ∧ p + n2w q ≠ mc.install_pc ∧
      p + n2w q ≠ mc.malloc_pc ∧ p + n2w q ≠ mc.free_pc`
       by (fs[start_pc_ok_def] \\ gvs[] \\ metis_tac[])
  \\ Cases_on `ad` \\ rename1 `Addr r' off`
  \\ qpat_x_assum `exec_instr _ _ _ = _` mp_tac
  \\ simp[exec_instr_def, share_mem_op_memop]
  \\ Cases_on `get_memop_info m` \\ rename1 `get_memop_info m = (mop,nb)`
  \\ Cases_on `mop` \\ simp[]
  >- (
    `get_word r' (s.ds with flags := FEMPTY) = get_word r' s.ds` by simp[get_word_def]
    \\ simp[share_mem_load_def, eff_addr_def, clear_flags_def, dec_clock_def]
    \\ Cases_on `get_word r' s.ds` \\ simp[] \\ rename1 `get_word r' s.ds = SOME w`
    \\ IF_CASES_TAC \\ simp[]
    \\ fs[]
    \\ `t.regs r' = w` by metis_tac[dstate_rel_get_word]
    \\ `reg_ok r' mc.target.config` by fs[code_ok_def, asm_ok_def, inst_ok_def]
    \\ `mc.target.get_reg ms r' = w ∧ mc.target.get_pc ms = p + n2w q`
         by fs[target_state_rel_def, reg_ok_def]
    \\ `MEM (p + n2w q) mc.ffi_entry_pcs` by metis_tac[MEM_EL]
    \\ sg `(nb = 0w ⇒ w2n (w + i2w off) MOD (dimindex (:'a) DIV 8) = 0) ∧
           w + i2w off ∈ mc.shared_addresses ∧
           is_valid_mapped_read (p + n2w q) nb (Addr r' off) r (p + n2w (q + LENGTH bs))
             mc.target ms mc.prog_addresses`
    >- (
      qpat_x_assum `bytes_ok _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [bytes_ok_def, enc_code_def, enc_asms_def])
      \\ `code_at allb q (mc.target.config.encode (Inst (Mem m r (Addr r' off))) ++
            FLAT (REPLICATE n (mc.target.config.encode (Inst Skip))))`
           by (qpat_x_assum `code_at _ _ bs` mp_tac \\ simp[])
      \\ drule_all state_rel_code_bytes_ms \\ strip_tac
      \\ qpat_x_assum `sh_mem_ok _ _ _` mp_tac
      \\ Cases_on `m` \\ fs[get_memop_info_def] \\ rveq
      \\ simp[sh_mem_ok_def, is_valid_mapped_read_def, byte_aligned_MOD])
    \\ `∀k. evaluate mc s.ffi (k + 1) ms =
          case call_FFI s.ffi (SharedMem MappedRead) [nb] (word_to_bytes (w + i2w off) F) of
          | FFI_final outcome => (Halt (FFI_outcome outcome), ms, s.ffi)
          | FFI_return new_ffi new_bytes =>
              evaluate (mc with ffi_interfer := shift_seq 1 mc.ffi_interfer) new_ffi k
                (mc.ffi_interfer 0 (index, new_bytes, ms))`
         by (gen_tac \\ simp[Once targetSemTheory.evaluate_def, apply_oracle_def])
    \\ Cases_on `call_FFI s.ffi (SharedMem MappedRead) [nb] (word_to_bytes (w + i2w off) F)`
    \\ simp[] \\ strip_tac \\ gvs[instr_res_rel_def]
    >- (
      qabbrev_tac `t' = t with <| pc := p + n2w (q + LENGTH bs);
          regs := (λn. if n = r then word_of_bytes F 0w l else t.regs n) |>`
      \\ sg `target_state_rel mc.target t' (mc.ffi_interfer 0 (index, l, ms))`
      >- (
        qpat_x_assum `ffi_interfer_ok _ _` (mp_tac o REWRITE_RULE [ffi_interfer_ok_def])
        \\ disch_then (qspecl_then [`ms`,`0`,`index`,`l`,`t`,`[]`,`[]`,`LENGTH ffis`,
                                    `mc.malloc_state`] mp_tac)
        \\ impl_tac
        >- (
          simp[mem_addresses_def] \\ qpat_x_assum `malloc_inv _ _ _` mp_tac
          \\ simp[malloc_inv_def] \\ metis_tac[INTER_SUBSET])
        \\ disch_then (mp_tac o CONJUNCT2)
        \\ `(t with pc := p + n2w q) = t` by simp[asm_state_component_equality]
        \\ simp[Abbr`t'`])
      \\ `state_rel (mc with ffi_interfer := shift_seq 1 mc.ffi_interfer) fr A ffis p labs allb
            (dec_clock s with ffi := f) t ms`
           by (irule state_rel_ffi_shift \\ simp[dec_clock_def])
      \\ sg `state_rel (mc with ffi_interfer := shift_seq 1 mc.ffi_interfer) fr A ffis p labs allb
            (clear_flags ((dec_clock s with ffi := f) with
               ds := set_reg r (Word (word_of_bytes F 0w l)) (dec_clock s with ffi := f).ds))
            t' (mc.ffi_interfer 0 (index, l, ms))`
      >- (
        irule state_rel_set_reg
        \\ qpat_assum `state_rel _ _ _ _ _ _ _ (_ with ffi := _) _ _` (irule_at Any)
        \\ qpat_x_assum `target_state_rel _ t' _` mp_tac
        \\ simp[Abbr`t'`, word_loc_val_def])
      \\ qexistsl_tac [`1`, `mc with ffi_interfer := shift_seq 1 mc.ffi_interfer`, `labs`,
                       `allb`, `t'`, `mc.ffi_interfer 0 (index, l, ms)`]
      \\ simp[mreach_def, mc_same_def]
      \\ conj_tac >- (
        qpat_x_assum `state_rel _ _ _ _ _ _ _ (clear_flags _) _ _` mp_tac
        \\ simp[clear_flags_def, dec_clock_def, set_reg_def])
      \\ simp[Abbr`t'`])
    \\ qexistsl_tac [`0`,`ms`]
    \\ qpat_x_assum `∀k. evaluate _ _ (k + 1) _ = _` (qspec_then `s.clock - 1` mp_tac)
    \\ simp[])
  \\ `get_word r' (s.ds with flags := FEMPTY) = get_word r' s.ds ∧
   get_word r (s.ds with flags := FEMPTY) = get_word r s.ds` by simp[get_word_def]
  \\ simp[share_mem_store_def, eff_addr_def, clear_flags_def, dec_clock_def]
  \\ Cases_on `get_word r s.ds` \\ simp[] \\ rename1 `get_word r s.ds = SOME wv`
  \\ Cases_on `get_word r' s.ds` \\ simp[] \\ rename1 `get_word r' s.ds = SOME w`
  \\ IF_CASES_TAC \\ simp[]
  \\ fs[]
  \\ `t.regs r' = w ∧ t.regs r = wv` by metis_tac[dstate_rel_get_word]
  \\ `reg_ok r' mc.target.config ∧ reg_ok r mc.target.config`
       by fs[code_ok_def, asm_ok_def, inst_ok_def]
  \\ `mc.target.get_reg ms r' = w ∧ mc.target.get_reg ms r = wv ∧
      mc.target.get_pc ms = p + n2w q` by fs[target_state_rel_def, reg_ok_def]
  \\ `MEM (p + n2w q) mc.ffi_entry_pcs` by metis_tac[MEM_EL]
  \\ sg `(nb = 0w ⇒ w2n (w + i2w off) MOD (dimindex (:'a) DIV 8) = 0) ∧
         w + i2w off ∈ mc.shared_addresses ∧
         is_valid_mapped_write (p + n2w q) nb (Addr r' off) r (p + n2w (q + LENGTH bs))
           mc.target ms mc.prog_addresses ∧
         (nb ≠ 0w ⇒ TAKE (w2n nb) (word_to_bytes wv F) = word_to_bytes_aux (w2n nb) wv F)`
  >- (
    qpat_x_assum `bytes_ok _ _ _ _`
      (strip_assume_tac o REWRITE_RULE [bytes_ok_def, enc_code_def, enc_asms_def])
    \\ `code_at allb q (mc.target.config.encode (Inst (Mem m r (Addr r' off))) ++
          FLAT (REPLICATE n (mc.target.config.encode (Inst Skip))))`
         by (qpat_x_assum `code_at _ _ bs` mp_tac \\ simp[])
    \\ drule_all state_rel_code_bytes_ms \\ strip_tac
    \\ qpat_x_assum `sh_mem_ok _ _ _` mp_tac
    \\ Cases_on `m` \\ fs[get_memop_info_def] \\ rveq
    \\ simp[sh_mem_ok_def, is_valid_mapped_write_def, byte_aligned_MOD, TAKE_word_to_bytes])
  \\ `∀k. evaluate mc s.ffi (k + 1) ms =
        case call_FFI s.ffi (SharedMem MappedWrite) [nb]
               ((if nb = 0w then word_to_bytes wv F else TAKE (w2n nb) (word_to_bytes wv F)) ++
                word_to_bytes (w + i2w off) F) of
        | FFI_final outcome => (Halt (FFI_outcome outcome), ms, s.ffi)
        | FFI_return new_ffi new_bytes =>
            evaluate (mc with ffi_interfer := shift_seq 1 mc.ffi_interfer) new_ffi k
              (mc.ffi_interfer 0 (index, new_bytes, ms))`
       by (gen_tac \\ simp[Once targetSemTheory.evaluate_def, apply_oracle_def])
  \\ Cases_on `call_FFI s.ffi (SharedMem MappedWrite) [nb]
                 ((if nb = 0w then word_to_bytes wv F else TAKE (w2n nb) (word_to_bytes wv F)) ++
                  word_to_bytes (w + i2w off) F)`
  \\ simp[] \\ strip_tac \\ gvs[instr_res_rel_def]
  >- (
    sg `target_state_rel mc.target (t with pc := p + n2w (q + LENGTH bs))
          (mc.ffi_interfer 0 (index, l, ms))`
    >- (
      qpat_x_assum `ffi_interfer_ok _ _` (mp_tac o REWRITE_RULE [ffi_interfer_ok_def])
      \\ disch_then (qspecl_then [`ms`,`0`,`index`,`l`,`t`,`[]`,`[]`,`LENGTH ffis`,
                                  `mc.malloc_state`] mp_tac)
      \\ impl_tac
      >- (
        simp[mem_addresses_def] \\ qpat_x_assum `malloc_inv _ _ _` mp_tac
        \\ simp[malloc_inv_def] \\ metis_tac[INTER_SUBSET])
      \\ disch_then (mp_tac o CONJUNCT2)
      \\ `(t with pc := p + n2w q) = t` by simp[asm_state_component_equality]
      \\ simp[])
    \\ `state_rel (mc with ffi_interfer := shift_seq 1 mc.ffi_interfer) fr A ffis p labs allb
          (dec_clock s with ffi := f) t ms`
         by (irule state_rel_ffi_shift \\ simp[dec_clock_def])
    \\ `state_rel (mc with ffi_interfer := shift_seq 1 mc.ffi_interfer) fr A ffis p labs allb
          (clear_flags (dec_clock s with ffi := f)) (t with pc := p + n2w (q + LENGTH bs))
          (mc.ffi_interfer 0 (index, l, ms))`
         by (irule state_rel_pc
             \\ qpat_assum `state_rel _ _ _ _ _ _ _ (_ with ffi := _) _ _` (irule_at Any)
             \\ simp[])
    \\ qexistsl_tac [`1`, `mc with ffi_interfer := shift_seq 1 mc.ffi_interfer`, `labs`,
                     `allb`, `t with pc := p + n2w (q + LENGTH bs)`,
                     `mc.ffi_interfer 0 (index, l, ms)`]
    \\ simp[mreach_def, mc_same_def]
    \\ qpat_x_assum `state_rel _ _ _ _ _ _ _ (clear_flags _) _ _` mp_tac
    \\ simp[clear_flags_def, dec_clock_def])
  \\ qexistsl_tac [`0`,`ms`]
  \\ qpat_x_assum `∀k. evaluate _ _ (k + 1) _ = _` (qspec_then `s.clock - 1` mp_tac)
  \\ simp[]
QED

Theorem read_bytearray_dstate_rel:
  ∀n a x.
    dstate_rel p labs ds t ∧ (∀a. a ∈ t.mem_domain ⇒ g a = SOME (t.mem a)) ∧
    read_bytearray a n (mem_load_byte_aux ds.mem ds.mem_domain ds.be) = SOME x ⇒
    read_bytearray a n g = SOME x
Proof
  Induct \\ simp[read_bytearray_def] \\ rpt strip_tac
  \\ Cases_on `mem_load_byte_aux ds.mem ds.mem_domain ds.be a` \\ fs[]
  \\ Cases_on `read_bytearray (a + 1w) n (mem_load_byte_aux ds.mem ds.mem_domain ds.be)`
  \\ fs[] \\ res_tac \\ fs[] \\ rveq
  \\ fs[dstate_rel_def, mem_load_byte_aux_def, AllCaseEqs()]
  \\ first_x_assum drule \\ strip_tac
  \\ gvs[word_loc_val_byte_def, word_loc_val_def]
QED

Theorem write_bytearray_NOT_Loc[local]:
  ∀xs c1 m a c. m a = Word c ⇒ write_bytearray c1 xs m dm be a ≠ Loc n n0
Proof
  Induct \\ simp[write_bytearray_def, mem_store_byte_aux_def] \\ rpt strip_tac
  \\ first_x_assum drule \\ disch_then (qspec_then `c1 + 1w` assume_tac)
  \\ Cases_on `write_bytearray (c1 + 1w) xs m dm be (byte_align c1)`
  \\ fs[] \\ Cases_on `byte_align c1 ∈ dm` \\ fs[APPLY_UPDATE_THM]
  \\ Cases_on `byte_align c1 = a` \\ fs[]
QED

Theorem write_bytearray_word_loc_val_byte:
  ∀xs x c1 tm.
    byte_align a ∈ ds.mem_domain ∧ good_dimindex (:'a) ∧
    read_bytearray c1 (LENGTH xs) (mem_load_byte_aux ds.mem ds.mem_domain ds.be) = SOME x ∧
    word_loc_val_byte p labs ds.mem (a:'a word) ds.be = SOME (tm a) ⇒
    word_loc_val_byte p labs (write_bytearray c1 xs ds.mem ds.mem_domain ds.be) a ds.be =
    SOME (asm_write_bytearray c1 xs tm a)
Proof
  Induct \\ simp[asm_write_bytearray_def, write_bytearray_def, read_bytearray_def]
  \\ rpt strip_tac
  \\ Cases_on `mem_load_byte_aux ds.mem ds.mem_domain ds.be c1` \\ fs[]
  \\ Cases_on `read_bytearray (c1 + 1w) (LENGTH xs)
                 (mem_load_byte_aux ds.mem ds.mem_domain ds.be)` \\ fs[] \\ rveq
  \\ first_x_assum (qspecl_then [`x''`, `c1 + 1w`, `tm`] mp_tac) \\ simp[] \\ strip_tac
  \\ `byte_align c1 ∈ ds.mem_domain ∧ ∃v0. ds.mem (byte_align c1) = Word v0`
       by fs[mem_load_byte_aux_def, AllCaseEqs()]
  \\ `∃v. write_bytearray (c1 + 1w) xs ds.mem ds.mem_domain ds.be (byte_align c1) = Word v`
       by (Cases_on `write_bytearray (c1 + 1w) xs ds.mem ds.mem_domain ds.be (byte_align c1)`
           \\ simp[] \\ metis_tac[write_bytearray_NOT_Loc])
  \\ simp[mem_store_byte_aux_def]
  \\ qpat_x_assum `word_loc_val_byte _ _ (write_bytearray _ _ _ _ _) _ _ = _` mp_tac
  \\ simp[word_loc_val_byte_def, APPLY_UPDATE_THM]
  \\ Cases_on `byte_align c1 = byte_align a` \\ simp[word_loc_val_def]
  \\ Cases_on `a = c1`
  \\ fs[good_dimindex_get_byte_set_byte, get_byte_set_byte_diff, word_loc_val_def]
QED

Theorem asm_write_bytearray_frame:
  read_bytearray c1 (LENGTH xs) (mem_load_byte_aux ds.mem ds.mem_domain ds.be) = SOME x ∧
  byte_align b ∉ ds.mem_domain ⇒
  asm_write_bytearray c1 xs m b = m b
Proof
  strip_tac \\ irule asm_write_bytearray_unchanged_all_words \\ simp[]
  \\ strip_tac \\ drule read_bytearray_IMP_mem_SOME \\ disch_then drule
  \\ simp[mem_load_byte_aux_def] \\ Cases_on `ds.mem (byte_align b)` \\ simp[]
QED

Theorem get_ffi_index_MEM[local]:
  MEM x ffis ⇒ get_ffi_index ffis x < LENGTH ffis ∧ EL (get_ffi_index ffis x) ffis = x
Proof
  strip_tac \\ drule find_index_MEM \\ disch_then (qspec_then `0` strip_assume_tac)
  \\ simp[get_ffi_index_def, miscTheory.the_def]
QED

Theorem get_word_with_flags[local,simp]:
  get_word r (ds with flags := f) = get_word r ds
Proof
  simp[get_word_def]
QED

Theorem callffi_instr_sim:
  exec_instr isa (CallFFI nm) (s:('a,lab_to_target$config,'ffi,'i,'j) labSem$state) =
    (res,s1) ∧ res ≠ SOME Error ∧
  state_rel (mc:('a,'state,'b) machine_config) fr A ffis p labs allb s t ms ∧
  instr_rel mc A ffis p labs allb q (CallFFI nm,an,bs) ∧ t.pc = p + n2w q ∧
  (∀ms. fr FEMPTY ms) ⇒
  instr_res_rel mc fr A ffis p labs allb q bs s ms res s1
Proof
  rw[instr_rel_def, instr_good_def, instr_chk_def, instr_code_def]
  \\ drule_all call_seq_sim \\ strip_tac
  \\ qabbrev_tac `idx = get_ffi_index ffis (ExtCall nm)`
  \\ `idx < LENGTH ffis ∧ EL idx ffis = ExtCall nm`
       by (simp[Abbr`idx`] \\ irule get_ffi_index_MEM \\ simp[])
  \\ drule state_rel_facts \\ strip_tac
  \\ `s.ptr_reg = mc.ptr_reg ∧ s.len_reg = mc.len_reg ∧
      s.ptr2_reg = mc.ptr2_reg ∧ s.len2_reg = mc.len2_reg ∧
      reg_ok mc.ptr_reg mc.target.config ∧ reg_ok mc.len_reg mc.target.config ∧
      reg_ok mc.ptr2_reg mc.target.config ∧ reg_ok mc.len2_reg mc.target.config ∧
      link_reg_of mc.target.config ≠ mc.ptr_reg ∧
      link_reg_of mc.target.config ≠ mc.len_reg ∧
      link_reg_of mc.target.config ≠ mc.ptr2_reg ∧
      link_reg_of mc.target.config ≠ mc.len2_reg ∧
      dstate_rel p labs s.ds t ∧ ffi_interfer_ok p mc ∧
      mc.ffi_names = ffis ++ DROP (LENGTH ffis) mc.ffi_names ∧
      mmio_pcs_min_index mc.ffi_names = SOME (LENGTH ffis) ∧
      malloc_inv mc.malloc_arena s.ds.mem_domain mc.malloc_state ∧
      (∀index. if LENGTH ffis ≤ index ∧ index < LENGTH mc.ffi_names
               then ∃info. ALOOKUP mc.mmio_info index = SOME info
               else ALOOKUP mc.mmio_info index = NONE)`
       by fs[state_rel_def]
  \\ `ALOOKUP mc.mmio_info idx = NONE`
       by (qpat_x_assum `∀index. if _ then _ else _` (qspec_then `idx` mp_tac) \\ simp[])
  \\ qmatch_asmsub_abbrev_tac `target_state_rel _ t2 ms2`
  \\ `t2.regs mc.ptr_reg = t.regs mc.ptr_reg ∧ t2.regs mc.len_reg = t.regs mc.len_reg ∧
      t2.regs mc.ptr2_reg = t.regs mc.ptr2_reg ∧
      t2.regs mc.len2_reg = t.regs mc.len2_reg ∧
      t2.regs (link_reg_of mc.target.config) = p + n2w (q + LENGTH bs) ∧
      t2.mem = t.mem ∧ t2.mem_domain = t.mem_domain`
       by simp[Abbr`t2`, APPLY_UPDATE_THM]
  \\ qpat_x_assum `exec_instr _ _ _ = _` mp_tac
  \\ simp[exec_instr_def, call_ffi_def, clear_flags_def, option_case_eq, pair_case_eq]
  \\ strip_tac
  \\ `t.regs mc.ptr_reg = w2 ∧ t.regs mc.len_reg = w ∧
   t.regs mc.ptr2_reg = w4 ∧ t.regs mc.len2_reg = w3`
     by metis_tac[dstate_rel_get_word]
  \\ `mc.target.get_pc ms2 = p + -n2w (ffi_offset * (idx + 5)) ∧
      mc.target.get_reg ms2 mc.ptr_reg = w2 ∧ mc.target.get_reg ms2 mc.len_reg = w ∧
      mc.target.get_reg ms2 mc.ptr2_reg = w4 ∧ mc.target.get_reg ms2 mc.len2_reg = w3 ∧
      (∀a. a ∈ mem_addresses mc ⇒ mc.target.get_byte ms2 a = t.mem a)`
       by (qpat_x_assum `target_state_rel _ t2 ms2` mp_tac
           \\ simp[target_state_rel_def, reg_ok_def, Abbr`t2`, APPLY_UPDATE_THM]
           \\ fs[reg_ok_def])
  \\ `find_index (p + -n2w (ffi_offset * (idx + 5))) mc.ffi_entry_pcs 0 = SOME idx ∧
      p + -n2w (ffi_offset * (idx + 5)) ≠ mc.halt_pc ∧
      p + -n2w (ffi_offset * (idx + 5)) ≠ mc.install_pc ∧
      p + -n2w (ffi_offset * (idx + 5)) ≠ mc.malloc_pc ∧
      p + -n2w (ffi_offset * (idx + 5)) ≠ mc.free_pc`
       by (qpat_x_assum `start_pc_ok _ _` mp_tac \\ simp[start_pc_ok_def] \\ strip_tac
           \\ gvs[] \\ qpat_x_assum `∀index. index < LENGTH ffis ⇒ _` (qspec_then `idx` mp_tac)
           \\ simp[])
  \\ `MEM (p + -n2w (ffi_offset * (idx + 5))) mc.ffi_entry_pcs`
       by (drule find_index_SOME_EL \\ metis_tac[MEM_EL])
  \\ `EL idx mc.ffi_names = ExtCall nm`
       by (qpat_x_assum `mc.ffi_names = _` (fn th => once_rewrite_tac [th])
           \\ simp[EL_APPEND1])
  \\ `read_ffi_bytearrays mc ms2 = (SOME bytes, SOME bytes2)`
       by (simp[read_ffi_bytearrays_def, read_ffi_bytearray_def] \\ conj_tac
           \\ drule_then irule read_bytearray_dstate_rel \\ simp[])
  \\ sg `∀k. evaluate mc s.ffi (k + 1) ms2 =
        case call_FFI s.ffi (ExtCall nm) bytes bytes2 of
        | FFI_final outcome => (Halt (FFI_outcome outcome), ms2, s.ffi)
        | FFI_return new_ffi new_bytes =>
            evaluate (mc with ffi_interfer := shift_seq 1 mc.ffi_interfer) new_ffi k
              (mc.ffi_interfer 0 (idx, new_bytes, ms2))`
  >- (
    rpt gen_tac \\ simp[Once targetSemTheory.evaluate_def, apply_oracle_def])
  \\ Cases_on `call_FFI s.ffi (ExtCall nm) bytes bytes2` \\ gvs[instr_res_rel_def]
  >- (
    qpat_x_assum `ffi_interfer_ok _ _` (mp_tac o REWRITE_RULE [ffi_interfer_ok_def])
    \\ disch_then (qspecl_then [`ms2`,`0`,`idx`,`l`,`t2`,`bytes`,`bytes2`,`LENGTH ffis`,
                                `mc.malloc_state`] mp_tac)
    \\ impl_tac
    >- (
      qpat_x_assum `malloc_inv _ _ _` mp_tac
      \\ qpat_assum `mc.ffi_names = _` (fn th => once_rewrite_tac [th])
      \\ simp[malloc_inv_def, mem_addresses_def] \\ metis_tac[INTER_SUBSET])
    \\ disch_then (mp_tac o CONJUNCT1)
    \\ impl_tac >- simp[]
    \\ impl_tac
    >- (
      rpt conj_tac
      >- (
        qpat_x_assum `read_ffi_bytearrays _ _ = _` mp_tac
        \\ simp[read_ffi_bytearrays_def, read_ffi_bytearray_def, mem_addresses_def])
      >- (drule evaluatePropsTheory.call_FFI_LENGTH \\ simp[])
      >- (
        strip_tac \\ `nm = «»` by fs[]
        \\ qpat_x_assum `call_FFI _ _ _ _ = _` mp_tac \\ simp[ffiTheory.call_FFI_def])
      >- (
        `t2 with pc := -n2w ((5 + idx) * ffi_offset) + p = t2`
          by simp[Abbr`t2`, asm_state_component_equality]
        \\ simp[])
      \\ simp[GSYM link_reg_of_def] \\ drule_all ret_addr_aligned \\ simp[])
    \\ simp[] \\ strip_tac
    \\ qabbrev_tac `ms3 = mc.ffi_interfer 0 (idx,l,ms2)`
    \\ qabbrev_tac `t3 = t with <|
         regs := (λr. if MEM r mc.callee_saved_regs ∨ ¬(r < mc.target.config.reg_count) ∨
                         MEM r mc.target.config.avoid_regs
                      then t2.regs r else mc.target.get_reg ms3 r);
         fp_regs := (λr. mc.target.get_fp_reg ms3 r);
         mem := asm_write_bytearray (t2.regs mc.ptr2_reg) l t.mem;
         pc := p + n2w (q + LENGTH bs) |>`
    \\ qexistsl_tac [`n + 1`, `mc with ffi_interfer := shift_seq 1 mc.ffi_interfer`, `labs`,
                     `allb`, `t3`, `ms3`]
    \\ rpt conj_tac
    >- (
      irule mreach_trans \\ qexistsl_tac [`s.ffi`, `mc`, `ms2`]
      \\ simp[mreach_def, Abbr`ms3`])
    >- (
      qpat_x_assum `state_rel _ _ _ _ _ _ _ _ _ _` (fn th =>
        map_every assume_tac (CONJUNCTS (REWRITE_RULE [state_rel_def] th)))
      \\ simp[state_rel_def, Abbr`t3`, interfer_ok_ffi_upd, ffi_interfer_ok_shift]
      \\ `LENGTH l = w2n (t2.regs mc.len2_reg)`
         by (imp_res_tac read_bytearray_LENGTH \\ imp_res_tac evaluatePropsTheory.call_FFI_LENGTH
             \\ fs[])
      \\ `read_bytearray (t2.regs mc.ptr2_reg) (LENGTH l)
            (mem_load_byte_aux s.ds.mem s.ds.mem_domain s.ds.be) = SOME bytes2` by simp[]
      \\ rpt conj_tac
      >- (
        simp[target_state_rel_def, GSYM link_reg_of_def] \\ rpt strip_tac
        \\ Cases_on `MEM i mc.callee_saved_regs` \\ simp[])
      >- fs[]
      >- (
        qpat_x_assum `dstate_rel _ _ _ _` (strip_assume_tac o REWRITE_RULE [dstate_rel_def])
        \\ simp[dstate_rel_def, call_regs_def, FLOOKUP_DRESTRICT, DOMSUB_FLOOKUP_THM]
        \\ conj_tac
        >- (
          rpt strip_tac
          \\ `MEM r mc.callee_saved_regs`
               by (qpat_x_assum `s.ffi_save_regs ⊆ _` mp_tac \\ simp[SUBSET_DEF])
          \\ simp[Abbr`t2`, APPLY_UPDATE_THM])
        \\ gen_tac \\ strip_tac
        \\ qpat_x_assum `∀a. byte_align a ∈ s.ds.mem_domain ⇒ _` drule \\ strip_tac
        \\ conj_tac >- (qpat_x_assum `a ∈ t.mem_domain` mp_tac \\ simp[])
        \\ `word_loc_val_byte p labs
              (write_bytearray (t2.regs mc.ptr2_reg) l s.ds.mem s.ds.mem_domain s.ds.be) a s.ds.be =
            SOME (asm_write_bytearray (t2.regs mc.ptr2_reg) l t.mem a)`
             by (irule write_bytearray_word_loc_val_byte \\ simp[])
        \\ pop_assum mp_tac
        \\ qpat_x_assum `s.ds.be ⇔ t.be` (fn th => rewrite_tac [th])
        \\ qpat_x_assum `t.be ⇔ _` (fn th => rewrite_tac [th]))
      >- (irule code_rel_mc_same \\ first_assum (irule_at Any) \\ simp[mc_same_def])
      >- (
        irule bytes_in_mem_mono \\ first_assum (irule_at Any) \\ rpt strip_tac \\ fs[]
        \\ irule asm_write_bytearray_frame \\ metis_tac[])
      \\ fs[])
    >- simp[mc_same_def]
    >- simp[]
    >- simp[]
    \\ simp[Abbr`t3`])
  \\ qexistsl_tac [`n + 1`, `ms2`]
  \\ qpat_x_assum `mreach _ _ _ _ _ _ _` (mp_tac o REWRITE_RULE [mreach_def])
  \\ disch_then (qspec_then `s.clock + 1` mp_tac) \\ simp[]
QED

Theorem no_install_APPEND[local]:
  no_install (xs ++ ys) ⇔ no_install xs ∧ no_install ys
Proof
  simp[labPropsTheory.no_install_def]
QED

Theorem find_block_EVERY[local]:
  ∀bs bs'. find_block m bs = SOME bs' ∧ EVERY P bs ⇒ EVERY P bs'
Proof
  Induct \\ simp[find_block_def] \\ Cases \\ rw[find_block_def] \\ gvs[]
QED

Theorem fetch_no_install[local]:
  fetch l code = SOME bs ∧ no_install code ⇒
  EVERY (λb. case b of Block _ xs _ _ => ¬MEM Install xs) bs
Proof
  `∀n code bs0. find_section n code = SOME bs0 ∧ no_install code ⇒
              EVERY (λb. case b of Block _ xs _ _ => ¬MEM Install xs) bs0`
    by (gen_tac \\ Induct \\ simp[find_section_def] \\ Cases
        \\ rw[find_section_def, labPropsTheory.no_install_def]
        \\ fs[labPropsTheory.no_install_def])
  \\ Cases_on `l` \\ rw[fetch_def, AllCaseEqs()]
  \\ irule find_block_EVERY \\ metis_tac[]
QED

Theorem exec_instr_code[local]:
  exec_instr isa i s = (NONE,s1) ⇒ ∃new. s1.code = s.code ++ new
Proof
  Cases_on `i`
  >- (rw[exec_instr_def, AllCaseEqs()] \\ simp[])
  >- (Cases_on `l` \\ rw[exec_instr_def] \\ simp[clear_flags_def])
  >- (
    rw[exec_instr_def, share_mem_op_memop, AllCaseEqs(), share_mem_load_def,
       share_mem_store_def, clear_flags_def, dec_clock_def] \\ simp[])
  >- (rw[exec_instr_def, call_ffi_def, AllCaseEqs(), clear_flags_def] \\ simp[])
  >- (
    rw[exec_instr_def, install_def, AllCaseEqs(), clear_flags_def]
    \\ pairarg_tac \\ gvs[AllCaseEqs()])
  >- (
    rw[exec_instr_def, malloc_def, AllCaseEqs(), clear_flags_def]
    \\ Cases_on `s.malloc_oracle 0` \\ qpat_x_assum `_ = (NONE,s1)` mp_tac
    \\ rw[] \\ simp[])
  \\ rw[exec_instr_def, free_def, AllCaseEqs(), clear_flags_def] \\ simp[]
QED

Theorem step_term_code[local]:
  step_term isa tm c s = (r,s1) ⇒ s1.code = s.code
Proof
  Cases_on `tm` \\ Cases_on `c`
  \\ rw[step_term_def, goto_def, cut_regs_def, AllCaseEqs()] \\ simp[dec_clock_def]
QED

Theorem run_body_no_install[local]:
  ∀xs s s1. run_body isa xs s = (NONE,s1) ∧ no_install s1.code ⇒ no_install s.code
Proof
  Induct \\ simp[run_body_def] \\ rpt gen_tac
  \\ Cases_on `exec_instr isa h s` \\ rename1 `exec_instr isa h s = (res0,s')`
  \\ Cases_on `res0` \\ simp[] \\ strip_tac
  \\ first_x_assum drule_all \\ strip_tac
  \\ drule exec_instr_code \\ strip_tac \\ gvs[no_install_APPEND]
QED

Theorem list_add_if_fresh_MEM[local]:
  ∀ls. MEM x (list_add_if_fresh e ls) ⇔ x = e ∨ MEM x ls
Proof
  Induct \\ rw[list_add_if_fresh_def] \\ metis_tac[]
QED

Theorem instrs_ffi_names_MEM[local]:
  ∀xs acc.
    (∀x. MEM x acc ⇒ MEM x (instrs_ffi_names xs acc)) ∧
    (∀s. MEM (CallFFI s) xs ⇒ MEM (ExtCall s) (instrs_ffi_names xs acc))
Proof
  ho_match_mp_tac instrs_ffi_names_ind
  \\ rw[instrs_ffi_names_def, list_add_if_fresh_MEM] \\ fs[list_add_if_fresh_MEM]
QED

Theorem blocks_ffi_names_MEM[local]:
  ∀bs acc.
    (∀x. MEM x acc ⇒ MEM x (blocks_ffi_names bs acc)) ∧
    EVERY (λb. case b of Block _ xs _ _ =>
             ∀s. MEM (CallFFI s) xs ⇒ MEM (ExtCall s) (blocks_ffi_names bs acc)) bs
Proof
  ho_match_mp_tac blocks_ffi_names_ind
  \\ rw[blocks_ffi_names_def] \\ metis_tac[instrs_ffi_names_MEM]
QED

Theorem find_ffi_names_MEM[local]:
  ∀code acc.
    (∀x. MEM x acc ⇒ MEM x (find_ffi_names code acc)) ∧
    EVERY (λs. EVERY (λb. case b of Block _ xs _ _ =>
             ∀s. MEM (CallFFI s) xs ⇒ MEM (ExtCall s) (find_ffi_names code acc))
           (Section_blocks s)) code
Proof
  ho_match_mp_tac find_ffi_names_ind \\ simp[find_ffi_names_def]
  \\ rpt gen_tac \\ strip_tac
  \\ qspecl_then [`bs`,`acc'`] strip_assume_tac blocks_ffi_names_MEM
  \\ conj_tac >- (rpt strip_tac \\ first_x_assum irule \\ simp[])
  \\ irule EVERY_MONOTONIC \\ first_assum (irule_at Any)
  \\ Cases \\ simp[] \\ rpt strip_tac \\ first_x_assum irule \\ simp[]
QED

Theorem fetch_EVERY[local]:
  fetch l code = SOME bs ∧ EVERY (λs. EVERY P (Section_blocks s)) code ⇒ EVERY P bs
Proof
  `∀n code bs0. find_section n code = SOME bs0 ∧
                EVERY (λs. EVERY P (Section_blocks s)) code ⇒ EVERY P bs0`
    by (gen_tac \\ Induct \\ simp[find_section_def] \\ Cases
        \\ rw[find_section_def] \\ fs[])
  \\ Cases_on `l` \\ rw[fetch_def, AllCaseEqs()]
  \\ irule find_block_EVERY \\ metis_tac[]
QED

Theorem instrs_lay_instr_prop[local]:
  ∀xs q. EVERY P (MAP FST xs) ⇒ instrs_lay (λq (i,a,bs). P i) q xs
Proof
  Induct \\ simp[instrs_lay_def, FORALL_PROD] \\ rw[instrs_lay_def]
QED

Theorem blocks_lay_instr_prop[local]:
  ∀abs q.
    EVERY (λb. case b of Block _ xs _ _ => EVERY P xs) (MAP erase_ablock abs) ⇒
    blocks_lay (λq (i,a,bs). P i) (λq x. T) q abs
Proof
  Induct \\ simp[blocks_lay_def] \\ Cases \\ rename1 `ABlock lo xs tt`
  \\ PairCases_on `tt` \\ simp[blocks_lay_def, erase_ablock_def, instrs_lay_instr_prop]
QED

Theorem fetch_APPEND[local]:
  fetch (Lab n m) (xs ++ ys) =
    case find_section n xs of
    | SOME bs => find_block m bs
    | NONE => fetch (Lab n m) ys
Proof
  `∀xs. find_section n (xs ++ ys) =
        case find_section n xs of SOME bs => SOME bs | NONE => find_section n ys`
    by (Induct \\ simp[find_section_def] \\ Cases \\ rw[find_section_def])
  \\ simp[fetch_def] \\ Cases_on `find_section n xs` \\ simp[]
QED

Theorem assemble_SOME[local]:
  assemble A c cfg code = SOME (bytes,cfg') ⇒
  ∃ffis aprog all_labs.
    (case cfg.ffi_names of
     | SOME f => ffis = f ∧ list_subset (find_ffi_names code []) f
     | NONE => ffis = find_ffi_names code []) ∧
    remove_labels cfg.init_clock c A cfg.pos cfg.labels ffis code = SOME (aprog,all_labs) ∧
    cfg'.labels = entry_labels all_labs ∧
    bytes = append (if EVEN (prog_length aprog) then prog_bytes aprog
                    else Append (prog_bytes aprog) (List (c.encode (Inst Skip)))) ∧
    cfg'.pos = LENGTH bytes + cfg.pos ∧
    cfg'.ffi_names = SOME (ffis ++ FST (get_shmem_info aprog cfg.pos)) ∧
    cfg'.shmem_extra = SND (get_shmem_info aprog cfg.pos)
Proof
  rw[assemble_def] \\ rpt (pairarg_tac \\ gvs[]) \\ gvs[AllCaseEqs()]
  \\ rpt (pairarg_tac \\ gvs[]) \\ Cases_on `cfg.ffi_names` \\ gvs[]
QED

Theorem remove_labels_check:
  remove_labels clock c A pos init_labs ffis code = SOME (aprog,labs) ⇒
  check_aprog c A ffis pos init_labs labs aprog ∧ EVERY (asec_wf c A) aprog ∧
  MAP erase_asec aprog = code
Proof
  strip_tac \\ drule remove_labels_wf \\ drule remove_labels_erase
  \\ fs[remove_labels_def, AllCaseEqs()]
QED

Theorem check_aprog_labs_ext[local]:
  check_aprog c A ffis pos init_labs labs aprog ⇒ labs_ext init_labs labs
Proof
  rw[check_aprog_def, labs_ext_def, lab_lookup_def, AllCaseEqs()]
  \\ drule_then (qspecl_then [`pos`,`init_labs`] strip_assume_tac) compute_labels_thm
  \\ `¬MEM n (MAP asec_num aprog)` by (strip_tac \\ fs[EVERY_MEM] \\ res_tac \\ fs[])
  \\ res_tac \\ simp[]
QED

(* -- assembling against the entry labels --

   The assembler returns only the entry labels (entry_labels) of the
   full label table, and code installed later is assembled against
   them. Every label that the new code mentions is checked to be
   defined, and the entry labels agree with the full table, so the
   check passes against the full table too. *)

Theorem lab_lookup_entry_labels:
  lab_lookup n m (entry_labels labs) =
  if m = 0 then lab_lookup n 0 labs else NONE
Proof
  simp[entry_labels_def, lab_lookup_def, lookup_map]
  \\ Cases_on `lookup n labs` \\ simp[]
  \\ CASE_TAC \\ rw[lookup_insert]
QED

Theorem domain_entry_labels[simp]:
  domain (entry_labels labs) = domain labs
Proof
  simp[entry_labels_def, domain_map]
QED

Theorem labs_ext_entry_labels:
  labs_ext (entry_labels labs) labs
Proof
  rw[labs_ext_def, lab_lookup_entry_labels]
QED

Theorem entry_labels_idem[simp]:
  entry_labels (entry_labels labs) = entry_labels labs
Proof
  simp[entry_labels_def, map_map_o]
  \\ AP_THM_TAC \\ AP_TERM_TAC
  \\ rw[FUN_EQ_THM] \\ CASE_TAC \\ simp[lookup_insert]
QED

Theorem compute_labels_entry_labels[local]:
  ∀aprog pos labs labs'.
    entry_labels labs = entry_labels labs' ⇒
    entry_labels (compute_labels pos aprog labs) =
    entry_labels (compute_labels pos aprog labs')
Proof
  Induct \\ simp[compute_labels_def] \\ Cases
  \\ simp[compute_labels_def, UNCURRY] \\ rpt strip_tac
  \\ first_x_assum irule \\ fs[entry_labels_def, map_insert]
QED

Theorem entry_labels_compute_labels:
  entry_labels (compute_labels pos aprog (entry_labels labs)) =
  entry_labels (compute_labels pos aprog labs)
Proof
  irule compute_labels_entry_labels \\ simp[]
QED

Theorem compute_labels_lookup_not_MEM[local]:
  ∀aprog pos labs k.
    ¬MEM k (MAP asec_num aprog) ⇒
    lookup k (compute_labels pos aprog labs) = lookup k labs
Proof
  Induct \\ simp[compute_labels_def] \\ Cases
  \\ simp[compute_labels_def, UNCURRY, lookup_insert]
QED

Theorem compute_labels_lookup_MEM[local]:
  ∀aprog pos labs labs' k.
    MEM k (MAP asec_num aprog) ⇒
    lookup k (compute_labels pos aprog labs) =
    lookup k (compute_labels pos aprog labs')
Proof
  Induct \\ simp[compute_labels_def] \\ Cases
  \\ simp[compute_labels_def, UNCURRY] \\ rw[]
  \\ Cases_on `MEM k (MAP asec_num aprog)`
  \\ gvs[compute_labels_lookup_not_MEM, lookup_insert]
QED

Theorem compute_labels_labs_ext[local]:
  ∀aprog pos labs labs'.
    labs_ext labs labs' ⇒
    labs_ext (compute_labels pos aprog labs) (compute_labels pos aprog labs')
Proof
  Induct \\ simp[compute_labels_def] \\ Cases
  \\ simp[compute_labels_def, UNCURRY] \\ rpt strip_tac
  \\ first_x_assum irule
  \\ fs[labs_ext_def, lab_lookup_def, lookup_insert] \\ rw[] \\ res_tac
QED

Theorem instrs_ok_labs_ext[local]:
  ∀xs pos.
    SND (instrs_ok c A ffis labs lits pos xs) ∧ labs_ext labs labs' ⇒
    instrs_ok c A ffis labs' lits pos xs = instrs_ok c A ffis labs lits pos xs
Proof
  Induct \\ simp[instrs_ok_def, FORALL_PROD, UNCURRY] \\ rpt gen_tac \\ strip_tac
  \\ drule_all instr_code_labs_ext \\ drule_all instr_lab_labs_ext \\ simp[]
QED

Theorem blocks_ok_labs_ext[local]:
  ∀bs pos.
    SND (blocks_ok c A ffis labs lits pos bs) ∧ labs_ext labs labs' ⇒
    blocks_ok c A ffis labs' lits pos bs = blocks_ok c A ffis labs lits pos bs
Proof
  Induct \\ simp[blocks_ok_def] \\ Cases \\ rename1 `ABlock lo xs tt`
  \\ PairCases_on `tt` \\ simp[blocks_ok_def, UNCURRY] \\ rpt gen_tac \\ strip_tac
  \\ drule_all instrs_ok_labs_ext \\ drule_all term_lab_labs_ext \\ simp[]
  \\ metis_tac[term_code_labs_ext]
QED

Theorem secs_ok_labs_ext[local]:
  ∀ss pos.
    secs_ok c A ffis labs lits pos ss ∧ labs_ext labs labs' ∧
    (∀k. MEM k (MAP asec_num ss) ⇒ lookup k labs' = lookup k labs) ⇒
    secs_ok c A ffis labs' lits pos ss
Proof
  Induct \\ simp[secs_ok_def] \\ Cases \\ simp[secs_ok_def, UNCURRY]
  \\ rpt gen_tac \\ strip_tac \\ drule_all blocks_ok_labs_ext
  \\ gvs[lab_pos_def, lookup_any_def]
QED

Theorem check_aprog_init_labs_ext:
  check_aprog c A ffis pos init_labs labs aprog ∧
  labs_ext init_labs init_labs' ∧ domain init_labs' = domain init_labs ⇒
  check_aprog c A ffis pos init_labs' (compute_labels pos aprog init_labs') aprog
Proof
  rw[check_aprog_def]
  \\ drule_then (qspecl_then [`aprog`,`pos`] assume_tac) compute_labels_labs_ext
  >- (
    irule secs_ok_labs_ext \\ first_assum (irule_at Any)
    \\ simp[] \\ metis_tac[compute_labels_lookup_MEM])
  >- (
    Cases_on `aprog` \\ fs[first_sec_ok_def]
    \\ drule_all lab_defined_labs_ext \\ simp[])
  \\ fs[EVERY_MEM, lookup_NONE_domain]
QED

Theorem blocks_items_head[local]:
  ∀b bs q. ∃it. MEM (q,it) (blocks_items q (b::bs))
Proof
  Cases \\ rename1 `ABlock lo xs tt` \\ PairCases_on `tt` \\ rpt gen_tac
  \\ Cases_on `xs` \\ simp[blocks_items_def, instrs_items_def, instrs_length_def,
                           EXISTS_OR_THM]
  \\ PairCases_on `h` \\ simp[instrs_items_def, EXISTS_OR_THM]
QED

Theorem blocks_labs_items[local]:
  ∀bs q m q'. ALOOKUP (blocks_labs q bs) m = SOME q' ⇒
              ∃it. MEM (q',it) (blocks_items q bs)
Proof
  Induct \\ simp[blocks_labs_def] \\ Cases \\ rename1 `ABlock lo xs tt`
  \\ PairCases_on `tt` \\ simp[ALOOKUP_APPEND] \\ rpt gen_tac
  \\ Cases_on `lo` \\ simp[]
  >- (
    strip_tac \\ first_x_assum drule \\ strip_tac \\ simp[blocks_items_def]
    \\ qexists_tac `it` \\ simp[])
  \\ rw[] >- metis_tac[blocks_items_head]
  \\ first_x_assum drule \\ strip_tac \\ simp[blocks_items_def]
  \\ qexists_tac `it` \\ simp[]
QED

Theorem MEM_asec_num_sec_positions[local]:
  ∀ss pos. MEM n (MAP asec_num ss) ⇒
           ∃q pad bs md. MEM (q,n,pad,bs,md) (sec_positions pos ss)
Proof
  Induct \\ simp[sec_positions_def] \\ Cases \\ simp[sec_positions_def]
  \\ metis_tac[]
QED

Theorem check_aprog_sec_facts[local]:
  check_aprog c A ffis pos init_labs labs aprog ∧ EVERY (asec_wf c A) aprog ∧
  code_at allb pos (append (prog_bytes aprog)) ∧ enc_ok c ∧ assembler_ok c A ∧
  pos MOD 2 ** c.code_alignment = 0 ∧ MEM n (MAP asec_num aprog) ⇒
  ∃q bs. blocks_lay (instr_good c A ffis labs allb) (term_good c A labs allb) q bs ∧
         EVEN (lab_pos (Lab n 0) labs) ∧ ALL_DISTINCT (block_labels bs) ∧
         lookup n labs = SOME (fromAList (REVERSE (blocks_labs q bs)))
Proof
  strip_tac \\ drule_all check_aprog_secs_lay
  \\ simp[secs_lay_EVERY_pos, EVERY_MEM, FORALL_PROD] \\ strip_tac
  \\ drule MEM_asec_num_sec_positions \\ disch_then (qspec_then `pos` strip_assume_tac)
  \\ first_x_assum drule \\ simp[] \\ metis_tac[]
QED

Theorem sec_labels_aligned[local]:
  blocks_lay (instr_good c A ffis labs allb) (term_good c A labs allb) q bs ∧
  ALL_DISTINCT (block_labels bs) ∧
  lookup m (fromAList (REVERSE (blocks_labs q bs))) = SOME q' ⇒
  q' MOD 2 ** c.code_alignment = 0
Proof
  strip_tac \\ drule lookup_fromAList_REVERSE_blocks_labs \\ disch_then (qspecl_then [`q`,`m`] assume_tac)
  \\ fs[] \\ drule blocks_labs_items \\ strip_tac
  \\ fs[blocks_lay_EVERY, EVERY_MEM] \\ first_x_assum drule
  \\ Cases_on `it` \\ simp[item_pred_def]
  >- (PairCases_on `x` \\ simp[instr_good_def])
  \\ PairCases_on `y` \\ simp[term_good_def]
QED

Theorem code_rel_append_check:
  code_rel mc (A:('i,'j) assembler) ffis p labs allb code ∧
  check_aprog mc.target.config A ffis (LENGTH allb) labs labs' aprog ∧
  EVERY (asec_wf mc.target.config A) aprog ∧ MAP erase_asec aprog = new ∧
  allb ≼ allb' ∧ code_at allb' (LENGTH allb) (append (prog_bytes aprog)) ∧
  enc_ok mc.target.config ∧ assembler_ok mc.target.config A ∧
  LENGTH allb MOD 2 ** mc.target.config.code_alignment = 0 ∧
  no_share_mem_inst new ∧ list_subset (find_ffi_names new []) ffis ∧
  (∀j. j < LENGTH allb' ⇒ ¬MEM (p + n2w j) mc.ffi_entry_pcs) ⇒
  code_rel mc A ffis p labs' allb' (code ++ new) ∧ labs_ext labs labs'
Proof
  strip_tac
  \\ drule check_aprog_labs_ext \\ strip_tac \\ simp[]
  \\ qpat_assum `check_aprog _ _ _ _ _ _ _` (strip_assume_tac o SIMP_RULE std_ss [LET_THM] o REWRITE_RULE [check_aprog_def])
  \\ drule_then (qspecl_then [`LENGTH allb`,`labs`] strip_assume_tac) compute_labels_thm
  \\ simp[code_rel_def] \\ rpt conj_tac
  >- (
    rpt gen_tac \\ simp[fetch_APPEND] \\ Cases_on `find_section n code` \\ simp[]
    >- (
      strip_tac
      \\ `fetch (Lab n m) (MAP erase_asec aprog) = SOME bs` by simp[]
      \\ drule_all check_aprog_fetch \\ strip_tac
      \\ qexistsl_tac [`abs`,`q`] \\ simp[]
      \\ qabbrev_tac `IP = λi:'i instr. (∀s. i = CallFFI s ⇒ MEM (ExtCall s) ffis) ∧
                                        ∀op r a. i ≠ ShareMem op r a`
      \\ sg `EVERY (λs. EVERY (λb. case b of Block _ ys _ _ => EVERY IP ys)
                        (Section_blocks s)) new`
      >- (
        qspecl_then [`new`,`[]`] (assume_tac o CONJUNCT2) find_ffi_names_MEM
        \\ qpat_x_assum `no_share_mem_inst _` mp_tac
        \\ qpat_x_assum `list_subset _ _` mp_tac
        \\ qpat_x_assum `EVERY _ new` mp_tac
        \\ simp[no_share_mem_inst_def, list_subset_def, EVERY_MEM, Abbr`IP`]
        \\ rpt strip_tac \\ Cases_on `b` \\ fs[] \\ rpt strip_tac
        \\ res_tac \\ fs[] \\ res_tac \\ fs[])
      \\ `EVERY (λb. case b of Block _ ys _ _ => EVERY IP ys) (MAP erase_ablock abs)`
           by (qpat_x_assum `MAP erase_ablock abs = bs` SUBST1_TAC
               \\ irule fetch_EVERY \\ metis_tac[])
      \\ drule_then (qspec_then `q` assume_tac) blocks_lay_instr_prop
      \\ `blocks_lay (λq x. instr_good mc.target.config A ffis labs' allb' q x ∧
                            (λq (i,a,bs). IP i) q x)
                     (λq x. term_good mc.target.config A labs' allb' q x ∧ (λq x. T) q x) q abs`
           by (rewrite_tac[blocks_lay_conj] \\ simp[])
      \\ drule_then irule blocks_lay_mono
      \\ conj_tac
      >- (
        rpt gen_tac \\ PairCases_on `x` \\ simp[Abbr`IP`, instr_rel_def] \\ strip_tac
        \\ rename1 `instr_good _ _ _ _ _ q1 (i1,a1,bs1)`
        \\ `∀k. k < LENGTH bs1 ⇒ ¬MEM (p + n2w (q1 + k)) mc.ffi_entry_pcs`
             by (fs[instr_good_def, code_at_def] \\ rpt strip_tac
                 \\ first_x_assum (qspec_then `q1 + k` mp_tac) \\ simp[])
        \\ Cases_on `i1` \\ fs[])
      \\ rpt gen_tac \\ PairCases_on `x` \\ simp[term_rel_def] \\ strip_tac
      \\ rename1 `term_good _ _ _ _ q1 (t1,a1,bs1,pl1)`
      \\ fs[term_good_def, code_at_def] \\ rpt strip_tac
      \\ first_x_assum (qspec_then `q1 + k` mp_tac) \\ simp[])
    \\ strip_tac
    \\ `fetch (Lab n m) code = SOME bs` by simp[fetch_def]
    \\ qpat_x_assum `code_rel _ _ _ _ _ _ _` (mp_tac o REWRITE_RULE[code_rel_def])
    \\ strip_tac \\ first_x_assum drule \\ strip_tac
    \\ qexistsl_tac [`abs`,`q`] \\ fs[labs_ext_def]
    \\ irule blocks_lay_mono
    \\ qexistsl_tac [`instr_rel mc A ffis p labs allb`, `term_rel mc A p labs allb`]
    \\ simp[] \\ metis_tac[instr_rel_mono, term_rel_mono, mc_same_refl, labs_ext_def])
  >- (
    rpt gen_tac \\ Cases_on `MEM n (MAP asec_num aprog)`
    >- (
      drule_all check_aprog_sec_facts \\ strip_tac
      \\ simp[lab_lookup_def] \\ strip_tac \\ drule_all sec_labels_aligned \\ simp[])
    \\ `lab_lookup n m labs' = lab_lookup n m labs`
         by (qpat_x_assum `compute_labels _ _ _ = labs'` (SUBST1_TAC o SYM)
             \\ simp[lab_lookup_def])
    \\ strip_tac
    \\ qpat_x_assum `code_rel _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [code_rel_def])
    \\ first_x_assum irule \\ qexistsl_tac [`m`,`n`] \\ fs[])
  >- (
    rpt gen_tac \\ Cases_on `MEM n (MAP asec_num aprog)`
    >- (
      drule_all check_aprog_sec_facts \\ strip_tac \\ strip_tac
      \\ drule lab_lookup_lab_pos \\ disch_then (fn th => fs[GSYM th]))
    \\ `lab_lookup n 0 labs' = lab_lookup n 0 labs`
         by (qpat_x_assum `compute_labels _ _ _ = labs'` (SUBST1_TAC o SYM)
             \\ simp[lab_lookup_def])
    \\ strip_tac
    \\ qpat_x_assum `code_rel _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [code_rel_def])
    \\ first_x_assum irule \\ qexists_tac `n` \\ fs[])
  \\ gen_tac \\ simp[MAP_APPEND] \\ strip_tac
  >- (
    qpat_x_assum `code_rel _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [code_rel_def])
    \\ first_x_assum drule \\ strip_tac
    \\ `¬MEM n (MAP asec_num aprog)`
         by (strip_tac
             \\ qpat_x_assum `EVERY _ (MAP asec_num aprog)` (mp_tac o REWRITE_RULE [EVERY_MEM])
             \\ disch_then drule \\ simp[])
    \\ `lookup n labs' = lookup n labs`
         by (qpat_x_assum `compute_labels _ _ _ = labs'` (SUBST1_TAC o SYM) \\ simp[])
    \\ simp[])
  \\ `MEM n (MAP asec_num aprog)`
       by (qpat_x_assum `MAP erase_asec aprog = new` (SUBST_ALL_TAC o SYM)
           \\ fs[MAP_MAP_o, o_DEF, ETA_AX])
  \\ drule_all check_aprog_sec_facts \\ strip_tac \\ simp[]
QED

Theorem word_loc_val_labs_ext[local]:
  labs_ext labs labs' ∧ word_loc_val p labs v = SOME w ⇒ word_loc_val p labs' v = SOME w
Proof
  Cases_on `v` \\ rw[word_loc_val_def, labs_ext_def, AllCaseEqs()] \\ res_tac \\ simp[]
QED

Theorem word_loc_val_byte_labs_ext[local]:
  labs_ext labs labs' ∧ word_loc_val_byte p labs m a be = SOME b ⇒
  word_loc_val_byte p labs' m a be = SOME b
Proof
  rw[word_loc_val_byte_def, AllCaseEqs()] \\ drule_all word_loc_val_labs_ext \\ simp[]
QED

Theorem bytes_in_mem_APPEND[local]:
  ∀xs a. bytes_in_mem a (xs ++ ys) m d k ⇔
         bytes_in_mem a xs m d k ∧ bytes_in_mem (a + n2w (LENGTH xs)) ys m d k
Proof
  Induct \\ simp[bytes_in_mem_def] \\ rpt gen_tac
  \\ simp[ADD1, GSYM word_add_n2w, WORD_ADD_ASSOC] \\ metis_tac[]
QED

Theorem bytes_in_mem_mem_eq[local]:
  ∀xs a. bytes_in_mem a xs m d k ∧
         (∀i. i < LENGTH xs ⇒ m' (a + n2w i) = m (a + n2w i)) ⇒
         bytes_in_mem a xs m' d k
Proof
  Induct \\ simp[bytes_in_mem_def] \\ rpt strip_tac
  >- (first_x_assum (qspec_then `0` mp_tac) \\ simp[])
  \\ first_x_assum irule \\ simp[] \\ rpt strip_tac
  \\ first_x_assum (qspec_then `SUC i` mp_tac) \\ simp[n2w_SUC_add]
QED

Theorem bytes_in_mem_intro[local]:
  ∀xs a. (∀i. i < LENGTH xs ⇒ a + n2w i ∈ d ∧ a + n2w i ∉ k ∧ m (a + n2w i) = EL i xs) ⇒
         bytes_in_mem a xs m d k
Proof
  Induct \\ simp[bytes_in_mem_def] \\ rpt gen_tac \\ strip_tac
  \\ first_assum (qspec_then `0` mp_tac) \\ simp_tac (srw_ss()) [] \\ strip_tac \\ simp[]
  \\ first_x_assum irule \\ gen_tac \\ strip_tac
  \\ first_x_assum (qspec_then `SUC i` mp_tac) \\ simp[n2w_SUC_add]
QED

Theorem MOD_0_ADD[local]:
  0 < d ∧ a MOD d = 0 ∧ b MOD d = 0 ⇒ (a + b) MOD d = 0
Proof
  metis_tac[MOD_PLUS, ADD, ZERO_MOD]
QED

Theorem instrs_length_aligned_good[local]:
  ∀xs q. instrs_lay (instr_good c A ffis labs allb) q xs ∧ enc_ok c ∧ assembler_ok c A ⇒
         instrs_length xs MOD 2 ** c.code_alignment = 0
Proof
  Induct \\ simp[instrs_length_def, instrs_lay_def, FORALL_PROD]
  \\ rw[instrs_length_def, instrs_lay_def, instr_good_def, instr_chk_def]
  \\ irule MOD_0_ADD \\ simp[ZERO_LT_EXP] \\ conj_tac
  >- metis_tac[bytes_ok_LENGTH_aligned]
  \\ first_x_assum irule \\ metis_tac[]
QED

Theorem blocks_length_aligned_good[local]:
  ∀bs q. blocks_lay (instr_good c A ffis labs allb) (term_good c A labs allb) q bs ∧
         enc_ok c ∧ assembler_ok c A ⇒ blocks_length bs MOD 2 ** c.code_alignment = 0
Proof
  Induct \\ simp[blocks_length_def] \\ Cases \\ rename1 `ABlock lo xs tt`
  \\ PairCases_on `tt` \\ simp[blocks_lay_def, blocks_length_def, ablock_length_def]
  \\ rw[term_good_def, term_chk_def, pool_ok_def]
  \\ `instrs_length xs MOD 2 ** c.code_alignment = 0`
       by metis_tac[instrs_length_aligned_good]
  \\ `LENGTH tt2 MOD 2 ** c.code_alignment = 0` by metis_tac[bytes_ok_LENGTH_aligned]
  \\ `blocks_length bs MOD 2 ** c.code_alignment = 0`
       by (first_x_assum irule \\ metis_tac[])
  \\ simp[MOD_0_ADD, ZERO_LT_EXP]
QED

Theorem prog_length_aligned_aux[local]:
  ∀ss pos.
    EVERY (λ(q,k,pad,bs,md).
             blocks_lay (instr_good c A ffis labs allb) (term_good c A labs allb) q bs)
          (sec_positions pos ss) ∧
    EVERY (asec_wf c A) ss ∧ enc_ok c ∧ assembler_ok c A ⇒
    prog_length ss MOD 2 ** c.code_alignment = 0
Proof
  Induct \\ simp[prog_length_def, sec_positions_def] \\ Cases
  \\ simp[sec_positions_def, prog_length_def, asec_length_def, asec_wf_def]
  \\ rpt gen_tac \\ disch_then (fn th => map_every assume_tac (CONJUNCTS th))
  \\ `LENGTH l MOD 2 ** c.code_alignment = 0`
       by (qpat_x_assum `l = [] ∨ _` strip_assume_tac \\ gvs[enc_ok_def])
  \\ irule MOD_0_ADD \\ simp[ZERO_LT_EXP]
  \\ irule MOD_0_ADD \\ simp[ZERO_LT_EXP] \\ conj_tac
  >- metis_tac[blocks_length_aligned_good]
  \\ first_x_assum irule \\ metis_tac[]
QED

Theorem prog_length_aligned[local]:
  check_aprog c A ffis pos init_labs labs aprog ∧ EVERY (asec_wf c A) aprog ∧
  code_at allb pos (append (prog_bytes aprog)) ∧ enc_ok c ∧ assembler_ok c A ∧
  pos MOD 2 ** c.code_alignment = 0 ⇒
  prog_length aprog MOD 2 ** c.code_alignment = 0
Proof
  strip_tac \\ drule_all check_aprog_secs_lay \\ simp[secs_lay_EVERY_pos] \\ strip_tac
  \\ irule prog_length_aligned_aux \\ simp[]
  \\ qexistsl_tac [`A`,`allb`,`ffis`,`labs`,`pos`] \\ simp[]
  \\ irule EVERY_MONOTONIC \\ first_assum (irule_at Any) \\ simp[FORALL_PROD]
QED

Theorem entry_pcs_not_prog[local]:
  start_pc_ok mc p ∧ mmio_pcs_min_index mc.ffi_names = SOME (LENGTH mc.ffi_names) ∧
  MEM a mc.ffi_entry_pcs ⇒ a ∉ mc.prog_addresses
Proof
  rw[start_pc_ok_def] \\ gvs[]
  \\ drule (iffLR MEM_EL) \\ strip_tac \\ gvs[]
  \\ first_x_assum (qspec_then `n` mp_tac) \\ simp[] \\ strip_tac
  \\ drule find_index_SOME_EL \\ simp[]
QED

Theorem interfer_ok_install_upd[local]:
  (start_pc_ok (mc with install_interfer := f) p ⇔ start_pc_ok mc p) ∧
  (ffi_interfer_ok p (mc with install_interfer := f) ⇔ ffi_interfer_ok p mc) ∧
  (malloc_interfer_ok p (mc with install_interfer := f) ⇔ malloc_interfer_ok p mc) ∧
  (free_interfer_ok p (mc with install_interfer := f) ⇔ free_interfer_ok p mc) ∧
  mem_addresses (mc with install_interfer := f) = mem_addresses mc
Proof
  simp[start_pc_ok_def, ffi_interfer_ok_def, malloc_interfer_ok_def, free_interfer_ok_def,
       read_ffi_bytearrays_def, read_ffi_bytearray_def, mem_addresses_def]
QED

Theorem install_interfer_ok_shift[local]:
  install_interfer_ok p cb mc ⇒
  install_interfer_ok p cb (mc with install_interfer := shift_seq 1 mc.install_interfer)
Proof
  simp[install_interfer_ok_def, shift_seq_def, read_ffi_bytearray_def, mem_addresses_def]
  \\ strip_tac \\ rpt gen_tac \\ strip_tac
  \\ first_x_assum (qspecl_then [`ms2`,`t1`,`k + 1`,`bytes`,`mst`] mp_tac) \\ simp[]
  \\ strip_tac \\ fs[]
QED

Theorem code_at_APPEND_mid[local]:
  ∀xs ys zs. code_at (xs ++ ys ++ zs) (LENGTH xs) ys
Proof
  rw[code_at_def] \\ simp[EL_APPEND2, EL_APPEND1]
QED

Theorem install_instr_sim:
  exec_instr isa Install (s:('a,lab_to_target$config,'ffi,'i,'j) labSem$state) =
    (res,s1) ∧ res ≠ SOME Error ∧
  state_rel (mc:('a,'state,'b) machine_config) fr A ffis p labs allb s t ms ∧
  instr_rel mc A ffis p labs allb q (Install,an,bs) ∧ t.pc = p + n2w q ∧
  ¬no_install s.code ∧ (∀ms. fr FEMPTY ms) ⇒
  instr_res_rel mc fr A ffis p labs allb q bs s ms res s1
Proof
  rw[instr_rel_def, instr_good_def, instr_chk_def, instr_code_def]
  \\ drule_all call_seq_sim \\ strip_tac
  \\ drule state_rel_facts \\ strip_tac
  \\ qpat_assum `state_rel _ _ _ _ _ _ _ _ _ _` (fn th =>
       map_every assume_tac (CONJUNCTS (REWRITE_RULE [state_rel_def] th)))
  \\ `no_share_mem_inst s.code ∧ ffis = mc.ffi_names ∧
      (∀k. no_share_mem_inst (SND (s.compile_oracle k))) ∧
      (∀k cfg p. s.compile_oracle k = (cfg,p) ⇒
         s.compile cfg p = assemble A mc.target.config cfg p) ∧
      (FST (s.compile_oracle 0)).labels = entry_labels labs ∧
      (FST (s.compile_oracle 0)).pos = LENGTH allb ∧
      (FST (s.compile_oracle 0)).ffi_names = SOME mc.ffi_names`
       by (qpat_x_assum `no_install _ ∨ _` mp_tac
           \\ qpat_assum `¬no_install _` (rewrite_tac o single))
  \\ qpat_x_assum `exec_instr _ _ _ = _` mp_tac
  \\ simp[exec_instr_def, install_def, clear_flags_def]
  \\ Cases_on `s.compile_oracle 0` \\ rename1 `s.compile_oracle 0 = (cfg,new_code)`
  \\ simp[] \\ strip_tac
  \\ gvs[AllCaseEqs(), code_buffer_install_SOME, instr_res_rel_def]
  \\ qabbrev_tac `nc = Section k v14 v15 :: v7`
  \\ qabbrev_tac `cfg' = FST (shift_seq 1 s.compile_oracle 0)`
  \\ `no_share_mem_inst nc`
       by (qpat_x_assum `∀k. no_share_mem_inst _` (qspec_then `0` mp_tac) \\ simp[])
  \\ `s.compile cfg nc = assemble A mc.target.config cfg nc`
       by (qpat_x_assum `∀k cfg p. _ ⇒ _ = assemble _ _ _ _` irule \\ metis_tac[])
  \\ pop_assum SUBST_ALL_TAC
  \\ drule assemble_SOME \\ simp[] \\ strip_tac
  \\ qabbrev_tac `labs1 = compute_labels (LENGTH allb) aprog labs`
  \\ `check_aprog mc.target.config A mc.ffi_names (LENGTH allb) labs labs1 aprog ∧
      EVERY (asec_wf mc.target.config A) aprog ∧ MAP erase_asec aprog = nc ∧
      cfg'.labels = entry_labels labs1`
       by (drule remove_labels_check \\ drule remove_labels_erase \\ rpt strip_tac
           \\ gvs[Abbr`labs1`, entry_labels_compute_labels]
           \\ irule check_aprog_init_labs_ext \\ first_assum (irule_at Any)
           \\ simp[labs_ext_entry_labels])
  \\ drule_all no_share_mem_IMP_get_shmem_info
  \\ disch_then (qspec_then `LENGTH allb` assume_tac) \\ fs[]
  \\ `t.regs mc.ptr_reg = ptrw ∧ t.regs mc.len_reg = lenw ∧
      t.regs mc.ptr2_reg = p + n2w (LENGTH allb)`
       by (fs[dstate_rel_def] \\ res_tac \\ fs[word_loc_val_def])
  \\ qmatch_asmsub_abbrev_tac `target_state_rel _ t2 ms2`
  \\ `t2.regs mc.ptr_reg = ptrw ∧ t2.regs mc.len_reg = lenw ∧
      t2.regs mc.ptr2_reg = p + n2w (LENGTH allb) ∧
      t2.regs (link_reg_of mc.target.config) = p + n2w (q + LENGTH bs) ∧
      t2.mem = t.mem ∧ t2.mem_domain = t.mem_domain`
       by simp[Abbr`t2`, APPLY_UPDATE_THM]
  \\ `mc.target.get_pc ms2 = mc.install_pc ∧ mc.target.get_reg ms2 mc.ptr_reg = ptrw ∧
      mc.target.get_reg ms2 mc.len_reg = lenw ∧
      (∀a. a ∈ mem_addresses mc ⇒ mc.target.get_byte ms2 a = t.mem a)`
       by (qpat_x_assum `target_state_rel _ t2 ms2` mp_tac
           \\ fs[target_state_rel_def, reg_ok_def, start_pc_ok_def, Abbr`t2`,
                 APPLY_UPDATE_THM])
  \\ `read_ffi_bytearray mc mc.ptr_reg mc.len_reg ms2 = SOME bytes`
       by (simp[read_ffi_bytearray_def]
           \\ drule_then irule read_bytearray_dstate_rel \\ simp[])
  \\ drule state_rel_special_pcs \\ strip_tac
  \\ drule_all special_pcs_distinct \\ strip_tac
  \\ `∀k. evaluate mc s.ffi (k + 1) ms2 =
          evaluate (mc with install_interfer := shift_seq 1 mc.install_interfer) s.ffi k
            (mc.install_interfer 0 (bytes,ms2))`
       by (gen_tac \\ simp[Once targetSemTheory.evaluate_def, apply_oracle_def])
  \\ qpat_assum `install_interfer_ok _ _ _` (mp_tac o REWRITE_RULE [install_interfer_ok_def])
  \\ disch_then (qspecl_then [`ms2`,`t2`,`0`,`bytes`,`mc.malloc_state`] mp_tac)
  \\ impl_tac
  >- (
    rpt conj_tac
    >- simp[mem_addresses_def]
    >- (qpat_x_assum `read_ffi_bytearray _ _ _ _ = _` mp_tac
        \\ simp[read_ffi_bytearray_def, mem_addresses_def])
    >- simp[]
    >- (`t2 with pc := -n2w (2 * ffi_offset) + p = t2`
          by simp[Abbr`t2`, asm_state_component_equality]
        \\ simp[])
    \\ simp[GSYM link_reg_of_def]
    \\ qpat_x_assum `LENGTH allb MOD _ = 0`
         (fn th => drule_all ret_addr_aligned \\ assume_tac th)
    \\ simp[])
  \\ simp[] \\ strip_tac
  \\ sg `code_rel mc A mc.ffi_names p labs1 (allb ++ bytes) (s.code ++ nc) ∧
         labs_ext labs labs1`
  >- (
    irule code_rel_append_check
    \\ qpat_assum `check_aprog _ _ _ _ _ _ _` (irule_at Any)
    \\ `enc_ok mc.target.config` by fs[encoder_correct_def, target_ok_def]
    \\ simp[]
    \\ conj_tac
    >- (
      rpt strip_tac \\ Cases_on `j < LENGTH allb`
      >- (
        qpat_x_assum `bytes_in_mem p allb _ _ _` assume_tac
        \\ drule_all bytes_in_mem_EL_imp \\ strip_tac
        \\ drule_all entry_pcs_not_prog \\ simp[])
      \\ qpat_x_assum `∀n'. n' < s.code_buffer.space_left ⇒ _`
           (qspec_then `j - LENGTH allb` mp_tac)
      \\ simp[])
    \\ Cases_on `EVEN (prog_length aprog)` \\ simp[]
    >- (qspecl_then [`allb`,`append (prog_bytes aprog)`,`[]`] mp_tac code_at_APPEND_mid
        \\ simp[])
    \\ qspecl_then [`allb`,`append (prog_bytes aprog)`,`mc.target.config.encode (Inst Skip)`]
         mp_tac code_at_APPEND_mid \\ simp[])
  \\ qabbrev_tac `ms3 = mc.install_interfer 0 (bytes,ms2)`
  \\ qabbrev_tac `t3 = t with <|
       regs := (mc.ptr_reg =+ p + n2w (LENGTH allb))
                 (λr. if MEM r mc.callee_saved_regs ∨ ¬(r < mc.target.config.reg_count) ∨
                         MEM r mc.target.config.avoid_regs
                      then t2.regs r else mc.target.get_reg ms3 r);
       fp_regs := (λr. mc.target.get_fp_reg ms3 r);
       mem := asm_write_bytearray (p + n2w (LENGTH allb)) bytes t.mem;
       pc := p + n2w (q + LENGTH bs) |>`
  \\ qexistsl_tac [`n + 1`, `mc with install_interfer := shift_seq 1 mc.install_interfer`,
                   `labs1`, `allb ++ bytes`, `t3`, `ms3`]
  \\ rpt conj_tac
  >- (irule mreach_trans \\ qexistsl_tac [`s.ffi`, `mc`, `ms2`]
      \\ simp[mreach_def, Abbr`ms3`])
  >- (
    simp[state_rel_def, Abbr`t3`, interfer_ok_install_upd, install_interfer_ok_shift]
    \\ qpat_x_assum `bytes = _` SUBST_ALL_TAC
    \\ qabbrev_tac `B = append (if EVEN (prog_length aprog) then prog_bytes aprog
                             else Append (prog_bytes aprog)
                                    (List (mc.target.config.encode (Inst Skip))))`
    \\ `w2n lenw = LENGTH B`
         by (qpat_x_assum `read_bytearray ptrw _ _ = _`
               (assume_tac o MATCH_MP read_bytearray_LENGTH) \\ simp[])
    \\ rpt conj_tac
    >- (
      simp[target_state_rel_def, Abbr`ms3`, GSYM link_reg_of_def, APPLY_UPDATE_THM,
           interfer_ok_install_upd]
      \\ rpt strip_tac
      \\ qpat_x_assum `∀r. (MEM r mc.callee_saved_regs ∨ r = mc.ptr_reg) ∧ _ ⇒ _`
           (qspec_then `i` mp_tac)
      \\ Cases_on `mc.ptr_reg = i` \\ Cases_on `MEM i mc.callee_saved_regs` \\ simp[])
    >- (qexists_tac `cbspace` \\ simp[install_interfer_ok_shift])
    >- (
      sg `lab_lookup k 0 labs1 = SOME (LENGTH allb)`
      >- (
        Cases_on `aprog` \\ fs[Abbr`nc`]
        \\ rename1 `erase_asec h = _` \\ Cases_on `h` \\ fs[erase_asec_def]
        \\ fs[check_aprog_def, first_sec_ok_def, lab_defined_lab_lookup]
        \\ imp_res_tac lab_lookup_lab_pos \\ fs[])
      \\ qpat_x_assum `dstate_rel _ _ _ _` (strip_assume_tac o REWRITE_RULE [dstate_rel_def])
      \\ simp[dstate_rel_def, call_regs_def, FLOOKUP_DRESTRICT, DOMSUB_FLOOKUP_THM,
              FLOOKUP_UPDATE, APPLY_UPDATE_THM]
      \\ conj_tac
      >- (
        rpt gen_tac \\ Cases_on `mc.ptr_reg = r`
        >- (simp[] \\ strip_tac \\ rveq \\ simp[word_loc_val_def])
        \\ simp[] \\ strip_tac
        \\ `MEM r mc.callee_saved_regs`
             by (qpat_x_assum `s.ffi_save_regs ⊆ _` mp_tac \\ simp[SUBSET_DEF])
        \\ simp[Abbr`t2`, APPLY_UPDATE_THM]
        \\ irule word_loc_val_labs_ext \\ qexists_tac `labs` \\ simp[])
      \\ gen_tac \\ strip_tac
      \\ qpat_x_assum `∀a. byte_align a ∈ s.ds.mem_domain ⇒ _` drule \\ strip_tac
      \\ conj_tac >- (qpat_x_assum `a ∈ t.mem_domain` mp_tac \\ simp[])
      \\ sg `asm_write_bytearray (p + n2w (LENGTH allb)) B t.mem a = t.mem a`
      >- (
        irule asm_write_bytearray_unchanged_alt \\ simp[] \\ rpt strip_tac
        \\ rename1 `a = p + n2w j + n2w (LENGTH allb)`
        \\ `j < s.code_buffer.space_left` by simp[]
        \\ qpat_x_assum `∀n'. n' < s.code_buffer.space_left ⇒ _` drule \\ strip_tac
        \\ `p + n2w j + n2w (LENGTH allb) = p + n2w (j + LENGTH allb)`
             by simp_tac bool_ss [GSYM word_add_n2w, WORD_ADD_ASSOC]
        \\ qpat_x_assum `byte_align a ∈ _` mp_tac \\ simp[])
      \\ simp[]
      \\ qpat_x_assum `word_loc_val_byte _ _ _ _ _ = _` mp_tac
      \\ qpat_x_assum `s.ds.be ⇔ t.be` (fn th => rewrite_tac [th])
      \\ qpat_x_assum `t.be ⇔ _` (fn th => rewrite_tac [th])
      \\ strip_tac \\ drule_all word_loc_val_byte_labs_ext \\ simp[])
    >- (
      irule code_rel_mc_same \\ qpat_assum `code_rel _ _ _ _ _ _ _` (irule_at Any)
      \\ simp[mc_same_def])
    >- (
      simp[bytes_in_mem_APPEND] \\ conj_tac
      >- (
        irule bytes_in_mem_mem_eq \\ qexists_tac `t.mem` \\ simp[]
        \\ rpt strip_tac \\ irule asm_write_bytearray_unchanged_alt \\ simp[]
        \\ rpt strip_tac
        \\ `n2w i = n2w (k' + LENGTH allb) :'a word`
             by (qpat_x_assum `p + n2w i = _` mp_tac
                 \\ simp_tac bool_ss [GSYM WORD_ADD_ASSOC, word_add_n2w, WORD_EQ_ADD_LCANCEL])
        \\ `i < dimword (:'a) ∧ k' + LENGTH allb < dimword (:'a)` by simp[]
        \\ qpat_x_assum `n2w i = _` mp_tac \\ simp[LESS_MOD])
      \\ irule bytes_in_mem_intro \\ rpt gen_tac \\ strip_tac
      \\ `i < s.code_buffer.space_left` by simp[]
      \\ qpat_x_assum `∀n'. n' < s.code_buffer.space_left ⇒ _` drule \\ strip_tac
      \\ `p + n2w (LENGTH allb) + n2w i = p + n2w (i + LENGTH allb)`
           by simp_tac bool_ss [GSYM word_add_n2w, AC WORD_ADD_ASSOC WORD_ADD_COMM]
      \\ simp[]
      \\ qpat_x_assum `_ = p + n2w (i + LENGTH allb)` (once_rewrite_tac o single o GSYM)
      \\ irule asm_write_bytearray_EL \\ simp[])
    >- (
      `enc_ok mc.target.config` by fs[encoder_correct_def, target_ok_def]
      \\ `code_at (allb ++ B) (LENGTH allb) (append (prog_bytes aprog))`
           by (simp[Abbr`B`] \\ Cases_on `EVEN (prog_length aprog)` \\ simp[]
               >- (qspecl_then [`allb`,`append (prog_bytes aprog)`,`[]`] mp_tac
                     code_at_APPEND_mid \\ simp[])
               \\ qspecl_then [`allb`,`append (prog_bytes aprog)`,
                               `mc.target.config.encode (Inst Skip)`] mp_tac
                    code_at_APPEND_mid \\ simp[])
      \\ drule_all prog_length_aligned \\ strip_tac
      \\ irule MOD_0_ADD \\ simp[ZERO_LT_EXP]
      \\ Cases_on `EVEN (prog_length aprog)` \\ simp[Abbr`B`, LENGTH_prog_bytes]
      \\ irule MOD_0_ADD \\ fs[enc_ok_def])
    >- (
      `lenw = n2w (LENGTH B)`
        by (qpat_x_assum `w2n lenw = _` (fn th => rewrite_tac [GSYM th, n2w_w2n]))
      \\ qpat_x_assum `lenw = _` SUBST1_TAC
      \\ rewrite_tac [GSYM word_add_n2w]
      \\ simp_tac bool_ss [AC WORD_ADD_ASSOC WORD_ADD_COMM])
    >- (
      gen_tac \\ strip_tac
      \\ qpat_x_assum `∀n'. n' < s.code_buffer.space_left ⇒ _`
           (qspec_then `n' + LENGTH B` mp_tac)
      \\ simp[])
    >- simp[]
    \\ disj2_tac \\ simp[shift_seq_def]
    \\ qpat_x_assum `no_share_mem_inst s.code` mp_tac
    \\ qpat_x_assum `no_share_mem_inst nc` mp_tac
    \\ simp[labPropsTheory.no_share_mem_inst_def]
    \\ rpt strip_tac
    \\ qpat_x_assum `∀k cfg p. _ ⇒ _ = assemble _ _ _ _` drule \\ simp[])
  >- simp[mc_same_def]
  >- simp[]
  >- simp[]
  \\ simp[Abbr`t3`]
QED

Theorem exec_instr_sim:
  exec_instr isa i (s:('a,lab_to_target$config,'ffi,'i,'j) labSem$state) = (res,s1) ∧ res ≠ SOME Error ∧
  state_rel (mc:('a,'state,'b) machine_config) fr A ffis p labs allb s t ms ∧
  instr_rel mc A ffis p labs allb q (i,a,bs) ∧ t.pc = p + n2w q ∧
  (i = Install ⇒ ¬no_install s.code) ∧
  inst_correct (:'ffi) mc.target fr isa A ∧ (∀ms. fr FEMPTY ms) ⇒
  instr_res_rel mc fr A ffis p labs allb q bs s ms res s1
Proof
  Cases_on `i` \\ rpt strip_tac
  >- (drule_all asm_instr_sim \\ simp[])
  >- (drule_all locvalue_instr_sim \\ simp[])
  >- (drule_all sharemem_instr_sim \\ simp[])
  >- (drule_all callffi_instr_sim \\ simp[])
  >- (fs[] \\ drule_all install_instr_sim \\ simp[])
  >- (drule_all malloc_instr_sim \\ simp[])
  \\ drule_all free_instr_sim \\ simp[]
QED



Theorem step_term_sim:
  step_term isa tm c (s:('a,lab_to_target$config,'ffi,'i,'j) labSem$state) = (res,s1) ∧ res ≠ SOME (Stop Error) ∧
  state_rel (mc:('a,'state,'b) machine_config) fr A ffis p labs allb s t ms ∧
  term_rel mc A p labs allb q (tm,a,bs,pl) ∧ t.pc = p + n2w q ∧
  cond_correct (:'ffi) mc.target fr isa A ∧ (∀ms. fr FEMPTY ms) ⇒
  term_res_rel mc fr A ffis p labs allb q bs s ms res s1
Proof
  rpt strip_tac \\ Cases_on `tm`
  >- (fs[step_term_def] \\ irule goto_term_sim \\ metis_tac[])
  >- (irule condgoto_term_sim \\ metis_tac[])
  >- (
    gvs[step_term_def, term_res_rel_def]
    \\ drule_all fallthrough_sim \\ strip_tac
    \\ qexistsl_tac [`n`,`t'`,`ms'`] \\ simp[])
  >- (drule_all gotoreg_term_sim \\ simp[])
  \\ drule_all exit_term_sim \\ simp[]
QED

Theorem run_body_sim:
  ∀xs s res s1 axs q mc labs allb t ms.
    run_body isa xs (s:('a,lab_to_target$config,'ffi,'i,'j) labSem$state) = (res,s1) ∧
    res ≠ SOME Error ∧ MAP FST axs = xs ∧
    instrs_lay (instr_rel mc A ffis p labs allb) q axs ∧
    state_rel (mc:('a,'state,'b) machine_config) fr A ffis p labs allb s t ms ∧ t.pc = p + n2w q ∧
    (no_install s.code ⇒ ¬MEM Install xs) ∧
    inst_correct (:'ffi) mc.target fr isa A ∧ (∀ms. fr FEMPTY ms) ⇒
    case res of
    | NONE =>
        ∃n mc' labs' allb' t' ms'.
          mreach mc s.ffi ms n mc' s1.ffi ms' ∧ s.clock - s1.clock ≤ n ∧
          state_rel mc' fr A ffis p labs' allb' s1 t' ms' ∧
          mc_same mc mc' ∧ labs_ext labs labs' ∧ allb ≼ allb' ∧
          t'.pc = p + n2w (q + instrs_length axs)
    | SOME r => ∃k ms'. evaluate mc s.ffi (s.clock + k) ms = (r, ms', s1.ffi)
Proof
  Induct
  >- (
    rw[run_body_def] \\ gvs[instrs_length_def]
    \\ qexistsl_tac [`0`,`mc`,`labs`,`allb`,`t`,`ms`] \\ simp[])
  \\ rpt gen_tac \\ Cases_on `axs` \\ simp[]
  \\ rename1 `FST x = h` \\ rename1 `MAP FST rest = xs` \\ PairCases_on `x`
  \\ simp[run_body_def, instrs_lay_def, instrs_length_def] \\ strip_tac
  \\ Cases_on `exec_instr isa x0 s` \\ rename1 `exec_instr isa x0 s = (r0,s0)`
  \\ `r0 ≠ SOME Error` by (Cases_on `r0` \\ gvs[])
  \\ `x0 = Install ⇒ ¬no_install s.code` by (rpt strip_tac \\ fs[])
  \\ drule_all exec_instr_sim \\ simp[instr_res_rel_def]
  \\ Cases_on `r0` \\ gvs[] \\ strip_tac
  \\ `no_install s0.code ⇒ ¬MEM Install (MAP FST rest)`
       by (strip_tac \\ drule exec_instr_code \\ strip_tac \\ gvs[no_install_APPEND])
  \\ rename1 `mreach mc s.ffi ms n1 mc1 s0.ffi ms1`
  \\ rename1 `state_rel mc1 fr A ffis p labs1 allb1 s0 t1 ms1`
  \\ first_x_assum (qspecl_then [`s0`,`res`,`s1`,`rest`,`q + LENGTH x2`,
                                 `mc1`,`labs1`,`allb1`,`t1`,`ms1`] mp_tac)
  \\ impl_tac
  >- (
    simp[] \\ conj_tac
    >- (irule instrs_lay_mono \\ first_assum (irule_at Any)
        \\ metis_tac[instr_rel_mono])
    \\ fs[mc_same_def])
  \\ Cases_on `res` \\ simp[] \\ strip_tac
  >- (
    rename1 `mreach mc1 s0.ffi ms1 n2 mc2 s1.ffi ms2`
    \\ rename1 `state_rel mc2 fr A ffis p labs2 allb2 s1 t2 ms2`
    \\ qexistsl_tac [`n1 + n2`,`mc2`,`labs2`,`allb2`,`t2`,`ms2`]
    \\ simp[] \\ rpt conj_tac
    >- metis_tac[mreach_trans]
    >- metis_tac[mc_same_trans]
    >- metis_tac[labs_ext_trans]
    \\ metis_tac[IS_PREFIX_TRANS])
  \\ drule mreach_evaluate \\ disch_then drule
  \\ disch_then (qspec_then `s.clock` mp_tac) \\ simp[] \\ metis_tac[]
QED

(* control continues with the next block only after a terminator that
   can fall through, which has no pool *)
Theorem step_term_NONE_can_fall:
  step_term isa t c s = (NONE, s1) ⇒ can_fall t
Proof
  Cases_on `t` \\ Cases_on `c`
  \\ rw[step_term_def, can_fall_def, goto_def, cut_regs_def, AllCaseEqs()]
QED

Theorem run_blocks_sim:
  ∀bs s nx s1 abs q mc labs allb t ms.
    run_blocks isa bs (s:('a,lab_to_target$config,'ffi,'i,'j) labSem$state) = (nx,s1) ∧
    nx ≠ Stop Error ∧
    MAP erase_ablock abs = bs ∧
    blocks_lay (instr_rel mc A ffis p labs allb) (term_rel mc A p labs allb) q abs ∧
    state_rel (mc:('a,'state,'b) machine_config) fr A ffis p labs allb (clear_flags s) t ms ∧ t.pc = p + n2w q ∧
    (no_install s.code ⇒ EVERY (λb. case b of Block _ xs _ _ => ¬MEM Install xs) bs) ∧
    inst_correct (:'ffi) mc.target fr isa A ∧ cond_correct (:'ffi) mc.target fr isa A ∧
    (∀ms. fr FEMPTY ms) ⇒
    case nx of
    | NextBlock (Lab n1 n2) =>
        ∃n mc' labs' allb' t' ms' q'.
          mreach mc s.ffi ms n mc' s1.ffi ms' ∧ s.clock - s1.clock ≤ n ∧
          state_rel mc' fr A ffis p labs' allb' (clear_flags s1) t' ms' ∧
          mc_same mc mc' ∧
          lab_lookup n1 n2 labs' = SOME q' ∧ t'.pc = p + n2w q'
    | Stop r => ∃k ms'. evaluate mc s.ffi (s.clock + k) ms = (r, ms', s1.ffi)
Proof
  Induct \\ simp[run_blocks_def]
  \\ rpt gen_tac \\ Cases_on `abs` \\ simp[]
  \\ rename1 `erase_ablock ab = h` \\ rename1 `MAP erase_ablock rest = bs`
  \\ Cases_on `ab` \\ rename1 `ABlock lo xs tt cs` \\ PairCases_on `tt`
  \\ simp[erase_ablock_def, blocks_lay_def] \\ strip_tac
  \\ Cases_on `run_body isa (MAP FST xs) (clear_flags s)`
  \\ rename1 `_ = (r0,s0)`
  \\ gvs[step_block_def]
  \\ `r0 ≠ SOME Error` by (Cases_on `r0` \\ gvs[])
  \\ `no_install s.code ⇒ ¬MEM Install (MAP FST xs) ∧
      EVERY (λb. case b of Block _ ys _ _ => ¬MEM Install ys) (MAP erase_ablock rest)`
       by (strip_tac \\ fs[])
  \\ drule run_body_sim
  \\ disch_then (qspecl_then [`p`,`fr`,`ffis`,`A`,`xs`,`q`,`mc`,`labs`,`allb`,
                              `t`,`ms`] mp_tac)
  \\ simp[] \\ Cases_on `r0` \\ gvs[]
  \\ strip_tac
  \\ rename1 `mreach mc s.ffi ms n1 mc1 s0.ffi ms1`
  \\ rename1 `state_rel mc1 fr A ffis p labs1 allb1 s0 t1 ms1`
  \\ `cond_correct (:'ffi) mc1.target fr isa A ∧
      inst_correct (:'ffi) mc1.target fr isa A` by fs[mc_same_def]
  \\ `term_rel mc1 A p labs1 allb1 (q + instrs_length xs) (tt0,tt1,tt2,tt3)`
       by metis_tac[term_rel_mono]
  \\ `blocks_lay (instr_rel mc1 A ffis p labs1 allb1) (term_rel mc1 A p labs1 allb1)
        (q + instrs_length xs + LENGTH tt2 + LENGTH (FLAT tt3)) rest`
       by (irule blocks_lay_mono \\ qexistsl_tac
             [`instr_rel mc A ffis p labs allb`,`term_rel mc A p labs allb`]
           \\ fs[] \\ metis_tac[instr_rel_mono, term_rel_mono])
  \\ Cases_on `step_term isa tt0 cs s0` \\ rename1 `step_term isa tt0 cs s0 = (r1,s2)`
  \\ `r1 ≠ SOME (Stop Error)` by (strip_tac \\ gvs[])
  \\ drule_all step_term_sim \\ simp[term_res_rel_def]
  \\ Cases_on `r1` \\ gvs[]
  >- (
    strip_tac
    \\ rename1 `mreach mc1 s0.ffi ms1 n2 mc1 s2.ffi ms2`
    \\ rename1 `state_rel mc1 fr A ffis p labs1 allb1 (clear_flags s2) t2 ms2`
    \\ `pool_ok mc1.target.config tt0 tt3`
         by fs[term_rel_def, term_good_def, term_chk_def]
    \\ `tt3 = []` by (drule step_term_NONE_can_fall \\ fs[pool_ok_def])
    \\ `mreach mc s.ffi ms (n1 + n2) mc1 s2.ffi ms2` by metis_tac[mreach_trans]
    \\ `no_install s2.code ⇒ no_install s.code`
         by (strip_tac \\ imp_res_tac step_term_code \\ drule run_body_no_install
             \\ fs[])
    \\ first_x_assum (qspecl_then [`s2`,`nx`,`s1`,`rest`,
         `q + instrs_length xs + LENGTH tt2`,`mc1`,`labs1`,`allb1`,`t2`,`ms2`]
         mp_tac)
    \\ impl_tac >- fs[]
    \\ Cases_on `nx` \\ simp[]
    >- (
      Cases_on `l` \\ simp[] \\ strip_tac
      \\ rename1 `mreach mc1 s2.ffi ms2 n3 mc3 s1.ffi ms3`
      \\ rename1 `state_rel mc3 fr A ffis p labs3 allb3 (clear_flags s1) t3 ms3`
      \\ rename1 `lab_lookup n n0 labs3 = SOME q3`
      \\ qexistsl_tac [`n1 + n2 + n3`,`mc3`,`labs3`,`allb3`,`t3`,`ms3`,`q3`]
      \\ simp[] \\ metis_tac[mreach_trans, mc_same_trans])
    \\ strip_tac
    \\ drule mreach_evaluate_res \\ disch_then drule
    \\ disch_then (qspec_then `s.clock` mp_tac) \\ simp[])
  \\ rename1 `step_term isa tt0 cs s0 = (SOME nx1,s2)`
  \\ Cases_on `nx1` \\ gvs[]
  >- (
    Cases_on `l` \\ simp[] \\ strip_tac
    \\ rename1 `mreach mc1 s0.ffi ms1 n2 mc1 s2.ffi ms2`
    \\ rename1 `state_rel mc1 fr A ffis p labs1 allb1 (clear_flags s2) t2 ms2`
    \\ rename1 `lab_lookup n n0 labs1 = SOME q2`
    \\ qexistsl_tac [`n1 + n2`,`mc1`,`labs1`,`allb1`,`t2`,`ms2`,`q2`]
    \\ simp[] \\ metis_tac[mreach_trans])
  \\ strip_tac
  \\ drule mreach_evaluate_res \\ disch_then drule
  \\ disch_then (qspec_then `s.clock` mp_tac) \\ simp[]
QED

Theorem compile_correct:
  ∀isa (s:('a,lab_to_target$config,'ffi,'i,'j) labSem$state) r s1.
    evaluate isa s = (r,s1) ⇒ r ≠ Error ⇒
    ∀mc labs allb t ms n1 n2 q.
      state_rel (mc:('a,'state,'b) machine_config) fr A ffis p labs allb (clear_flags s) t ms ∧
      s.pc = Lab n1 n2 ∧ lab_lookup n1 n2 labs = SOME q ∧ t.pc = p + n2w q ∧
      inst_correct (:'ffi) mc.target fr isa A ∧ cond_correct (:'ffi) mc.target fr isa A ∧
      (∀ms. fr FEMPTY ms) ⇒
      ∃k ms'. evaluate mc s.ffi (s.clock + k) ms = (r, ms', s1.ffi)
Proof
  recInduct labSemTheory.evaluate_ind \\ rpt gen_tac \\ strip_tac
  \\ rpt gen_tac \\ once_rewrite_tac [labSemTheory.evaluate_def]
  \\ Cases_on `fetch s.pc s.code` \\ simp[]
  \\ rename1 `fetch s.pc s.code = SOME bs`
  \\ Cases_on `run_blocks isa bs s` \\ rename1 `run_blocks isa bs s = (nx,s0)`
  \\ simp[] \\ strip_tac \\ strip_tac \\ rpt gen_tac \\ strip_tac
  \\ `code_rel mc A ffis p labs allb s.code`
       by (drule state_rel_code_rel \\ simp[])
  \\ `fetch (Lab n1 n2) s.code = SOME bs` by gvs[]
  \\ drule_all code_rel_fetch \\ strip_tac
  \\ `nx ≠ Stop Error` by (strip_tac \\ gvs[])
  \\ `no_install s.code ⇒ EVERY (λb. case b of Block _ ys _ _ => ¬MEM Install ys) bs`
       by metis_tac[fetch_no_install]
  \\ drule run_blocks_sim
  \\ disch_then (qspecl_then [`p`,`fr`,`ffis`,`A`,`abs`,`q`,`mc`,`labs`,`allb`,
                              `t`,`ms`] mp_tac)
  \\ simp[] \\ Cases_on `nx` \\ gvs[]
  \\ Cases_on `l` \\ simp[] \\ strip_tac
  \\ rename1 `mreach mc s.ffi ms nn mc1 s0.ffi ms1`
  \\ rename1 `state_rel mc1 fr A ffis p labs1 allb1 (clear_flags s0) t1 ms1`
  \\ rename1 `lab_lookup a1 a2 labs1 = SOME q1`
  \\ first_x_assum (qspecl_then [`mc1`,`labs1`,`allb1`,`t1`,`ms1`,`a1`,`a2`,`q1`]
       mp_tac)
  \\ impl_tac >- fs[mc_same_def]
  \\ strip_tac
  \\ drule mreach_evaluate_res \\ disch_then drule
  \\ disch_then (qspec_then `s.clock` mp_tac) \\ simp[]
QED

(* -- the observable semantics -- *)

Theorem machine_evaluate_det[local]:
  targetSem$evaluate mc ffi k1 ms = (r1,ms1,st1) ∧ r1 ≠ TimeOut ∧
  targetSem$evaluate mc ffi k2 ms = (r2,ms2,st2) ∧ r2 ≠ TimeOut ⇒
  (r1,ms1,st1) = (r2,ms2,st2)
Proof
  strip_tac \\ imp_res_tac targetPropsTheory.evaluate_add_clock \\ fs[]
  \\ pop_assum (qspec_then `k2` mp_tac)
  \\ pop_assum (qspec_then `k1` mp_tac)
  \\ fs[AC ADD_ASSOC ADD_COMM]
QED

Theorem lab_semantics_Terminate[local]:
  labSem$evaluate isa (s with clock := k) = (Halt outcome, s1) ∧
  (∀k. FST (labSem$evaluate isa (s with clock := k)) ≠ Error) ⇒
  semantics isa s = Terminate outcome s1.ffi.io_events
Proof
  rw[labSemTheory.semantics_def]
  \\ DEEP_INTRO_TAC some_intro \\ rw[]
  >- metis_tac[lab_evaluate_det, targetSemTheory.machine_result_distinct,
               targetSemTheory.machine_result_11]
  \\ metis_tac[]
QED

Theorem machine_sem_Halt[local]:
  targetSem$evaluate mc ffi k ms = (Halt outcome,ms1,ffi1) ⇒
  machine_sem mc ffi ms = {Terminate outcome ffi1.io_events}
Proof
  strip_tac \\ rw[EXTENSION, IN_DEF] \\ Cases_on `x` \\ simp[machine_sem_def]
  >- (disj1_tac \\ qexists_tac `k` \\ simp[])
  >- (
    eq_tac \\ rw[]
    \\ metis_tac[machine_evaluate_det, targetSemTheory.machine_result_distinct,
                 targetSemTheory.machine_result_11, PAIR_EQ])
  \\ rpt strip_tac
  \\ Cases_on `evaluate mc ffi k' ms` \\ PairCases_on `r` \\ gvs[]
  \\ metis_tac[machine_evaluate_det, targetSemTheory.machine_result_distinct,
               PAIR_EQ]
QED

Theorem mono_lprefix_chain[local]:
  (∀k1 k2. (k1:num) ≤ k2 ⇒ f k1 ≼ f k2) ⇒
  lprefix_chain (IMAGE (λk. fromList (f k)) UNIV)
Proof
  strip_tac
  \\ `IMAGE (λk. fromList (f k)) UNIV = IMAGE fromList (IMAGE f UNIV)`
       by (simp[EXTENSION] \\ metis_tac[])
  \\ pop_assum SUBST1_TAC \\ irule prefix_chain_lprefix_chain
  \\ simp[prefix_chain_def, PULL_EXISTS] \\ rpt gen_tac
  \\ Cases_on `x ≤ x'` \\ simp[]
  \\ disj2_tac \\ first_x_assum irule \\ simp[]
QED

Theorem equiv_chain_lemma[local]:
  (∀k1 k2. (k1:num) ≤ k2 ⇒ g k1 ≼ g k2) ∧ (∀k. ∃k'. g (k + k') = f k) ∧
  lprefix_chain (IMAGE (λk. fromList (g k)) UNIV) ∧
  lprefix_chain (IMAGE (λk. fromList (f k)) UNIV) ⇒
  equiv_lprefix_chain (IMAGE (λk. fromList (g k)) UNIV)
                      (IMAGE (λk. fromList (f k)) UNIV)
Proof
  rw[equiv_lprefix_chain_thm, PULL_EXISTS, LNTH_fromList]
  >- (
    qexists_tac `k`
    \\ qpat_x_assum `∀k. ∃k'. _` (qspec_then `k` strip_assume_tac)
    \\ `g k ≼ f k`
         by (qpat_x_assum `g (k + k') = f k` (SUBST1_TAC o SYM)
             \\ first_x_assum irule \\ simp[])
    \\ gvs[IS_PREFIX_APPEND, EL_APPEND1])
  \\ qpat_x_assum `∀k. ∃k'. _` (qspec_then `k` strip_assume_tac)
  \\ qexists_tac `k + k'` \\ simp[]
QED

Theorem lprefix_lub_equiv_lemma[local]:
  (∀k1 k2. (k1:num) ≤ k2 ⇒ f k1 ≼ f k2) ∧ (∀k1 k2. (k1:num) ≤ k2 ⇒ g k1 ≼ g k2) ∧
  (∀k. ∃k'. g (k + k') = f k) ⇒
  (lprefix_lub (IMAGE (λk. fromList (g k)) UNIV) l ⇔
   l = build_lprefix_lub (IMAGE (λk. fromList (f k)) UNIV))
Proof
  strip_tac
  \\ qmatch_goalsub_abbrev_tac `lprefix_lub l1 l ⇔ l = build_lprefix_lub l2`
  \\ `lprefix_chain l1 ∧ lprefix_chain l2`
       by (unabbrev_all_tac \\ simp[mono_lprefix_chain])
  \\ `equiv_lprefix_chain l1 l2`
       by (unabbrev_all_tac \\ irule equiv_chain_lemma \\ simp[])
  \\ `equiv_lprefix_chain l2 l1` by fs[equiv_lprefix_chain_def]
  \\ metis_tac[build_lprefix_lub_thm, unique_lprefix_lub, lprefix_lub_new_chain]
QED

Theorem lab_evaluate_TimeOut[local]:
  (∀k s1 outcome. labSem$evaluate isa (s with clock := k) ≠ (Halt outcome,s1)) ∧
  (∀k. FST (labSem$evaluate isa (s with clock := k)) ≠ Error) ⇒
  ∀k. ∃s1. labSem$evaluate isa (s with clock := k) = (TimeOut,s1)
Proof
  rpt strip_tac \\ Cases_on `labSem$evaluate isa (s with clock := k)`
  \\ rename1 `_ = (r1,s1)` \\ Cases_on `r1` \\ metis_tac[FST]
QED

Theorem lab_semantics_Diverge[local]:
  (∀k. ∃s1. labSem$evaluate isa (s with clock := k) = (TimeOut,s1)) ⇒
  semantics isa s =
  Diverge (build_lprefix_lub (IMAGE (λk. fromList
    (SND (labSem$evaluate isa (s with clock := k))).ffi.io_events) UNIV))
Proof
  rw[labSemTheory.semantics_def]
  >- (qexists_tac `k` \\ Cases_on `labSem$evaluate isa (s with clock := k)`
      \\ gvs[])
  \\ DEEP_INTRO_TAC some_intro \\ rw[]
  \\ first_x_assum (qspec_then `k` strip_assume_tac) \\ gvs[]
QED

Theorem machine_TimeOut[local]:
  (∀k. ∃s1. labSem$evaluate isa (s with clock := k) = (TimeOut,s1)) ∧
  (∀k r s1. labSem$evaluate isa (s with clock := k) = (r,s1) ∧ r ≠ Error ⇒
            ∃k' ms'. evaluate mc s.ffi (k + k') ms = (r,ms',s1.ffi)) ⇒
  ∀k. ∃ms' st'. evaluate mc s.ffi k ms = (TimeOut,ms',st')
Proof
  rpt strip_tac \\ last_x_assum (qspec_then `k` strip_assume_tac)
  \\ first_x_assum drule \\ simp[] \\ strip_tac
  \\ Cases_on `evaluate mc s.ffi k ms` \\ PairCases_on `r` \\ simp[]
  \\ CCONTR_TAC \\ drule targetPropsTheory.evaluate_add_clock \\ simp[]
  \\ qexists_tac `k'` \\ simp[]
QED

Theorem machine_sem_EQ_sem_lemma:
  (∀k r s1. labSem$evaluate isa (s with clock := k) = (r,s1) ∧ r ≠ Error ⇒
            ∃k' ms'. evaluate mc s.ffi (k + k') ms = (r, ms', s1.ffi)) ∧
  semantics isa s ≠ Fail ⇒
  machine_sem mc s.ffi ms = {semantics isa s}
Proof
  rpt strip_tac
  \\ `∀k. FST (labSem$evaluate isa (s with clock := k)) ≠ Error`
       by (CCONTR_TAC \\ fs[labSemTheory.semantics_def] \\ metis_tac[])
  \\ Cases_on `∃k s1 outcome. labSem$evaluate isa (s with clock := k) = (Halt outcome, s1)`
  >- (
    fs[] \\ drule_all lab_semantics_Terminate \\ strip_tac
    \\ first_x_assum (qspecl_then [`k`,`Halt outcome`,`s1`] mp_tac)
    \\ simp[] \\ strip_tac \\ drule machine_sem_Halt \\ simp[])
  \\ fs[] \\ drule_all lab_evaluate_TimeOut \\ strip_tac
  \\ drule lab_semantics_Diverge \\ strip_tac
  \\ drule_all machine_TimeOut \\ strip_tac
  \\ simp[EXTENSION, IN_DEF] \\ Cases \\ simp[machine_sem_def]
  >- (
    ho_match_mp_tac lprefix_lub_equiv_lemma \\ rpt conj_tac
    >- (rw[LESS_EQ_EXISTS] \\ simp[lab_evaluate_io_events_mono])
    >- simp[targetPropsTheory.evaluate_add_clock_io_events_mono]
    \\ gen_tac
    \\ qpat_x_assum `∀k. ∃s1. labSem$evaluate _ _ = _`
         (qspec_then `k` strip_assume_tac)
    \\ first_x_assum drule \\ simp[] \\ strip_tac
    \\ qexists_tac `k'` \\ simp[])
  \\ rpt strip_tac
  \\ qpat_x_assum `∀k. ∃ms' st'. _` (qspec_then `k` strip_assume_tac)
  \\ gvs[]
QED



Theorem machine_sem_EQ_sem:
  state_rel (mc:('a,'state,'b) machine_config) fr A ffis p labs allb
    (s:('a,lab_to_target$config,'ffi,'i,'j) labSem$state) t ms ∧
  s.ds.flags = FEMPTY ∧
  s.pc = Lab n1 n2 ∧ lab_lookup n1 n2 labs = SOME q ∧ t.pc = p + n2w q ∧
  inst_correct (:'ffi) mc.target fr isa A ∧ cond_correct (:'ffi) mc.target fr isa A ∧
  (∀ms. fr FEMPTY ms) ∧ semantics isa s ≠ Fail ⇒
  machine_sem mc s.ffi ms = {semantics isa s}
Proof
  strip_tac \\ irule machine_sem_EQ_sem_lemma \\ simp[]
  \\ rpt strip_tac
  \\ drule compile_correct \\ simp[]
  \\ disch_then irule
  \\ `clear_flags s = s`
       by simp[clear_flags_def, labSemTheory.state_component_equality,
               labSemTheory.dstate_component_equality]
  \\ simp[] \\ metis_tac[]
QED

(* -- the initial state -- *)

(* the items of a whole laid-out program, and the shared memory
   information that each item contributes *)
Definition prog_items_def:
  prog_items pos [] = [] ∧
  prog_items pos (ASec k pad bs md :: rest) =
    blocks_items (pos + LENGTH pad) bs ++
    prog_items (pos + LENGTH pad + blocks_length bs) rest
End

Definition item_len_def:
  item_len (q:num, INL (i,a,bs:word8 list)) = LENGTH bs ∧
  item_len (q:num, INR (t,a,bs:word8 list,pl:word8 list list)) = LENGTH bs
End

Definition item_shmem_def:
  item_shmem (q:num, INL (ShareMem m r ad, a, bs:word8 list)) =
    [(SharedMem (FST (get_memop_info m)),
      <| entry_pc := q
       ; nbytes := SND (get_memop_info m)
       ; addr_reg := (case ad of Addr r off => r)
       ; addr_off := (case ad of Addr r off => off)
       ; reg := r
       ; exit_pc := q + LENGTH bs |>)] ∧
  item_shmem _ = []
End

Theorem secs_lay_prog_items[local]:
  ∀ss pos. secs_lay (λq s. case s of ASec k pad bs md => blocks_lay P Q q bs) pos ss ⇔
           EVERY (item_pred P Q) (prog_items pos ss)
Proof
  Induct \\ simp[secs_lay_def, prog_items_def] \\ Cases
  \\ simp[secs_lay_def, prog_items_def, blocks_lay_EVERY]
QED

Theorem instrs_shmem_info_items[local]:
  ∀xs pos names infos.
    instrs_shmem_info xs pos (names,infos) =
      (pos + instrs_length xs,
       REVERSE (MAP FST (FLAT (MAP item_shmem
         (instrs_items pos xs : (num # ('a instr # ('a,'b) icode # word8 list +
                                       'b term # ('a,'b) icode # word8 list #
                                       word8 list list)) list)))) ++ names,
       REVERSE (MAP SND (FLAT (MAP item_shmem
         (instrs_items pos xs : (num # ('a instr # ('a,'b) icode # word8 list +
                                       'b term # ('a,'b) icode # word8 list #
                                       word8 list list)) list)))) ++ infos)
Proof
  Induct \\ simp[instrs_shmem_info_def, instrs_items_def, instrs_length_def]
  \\ rpt gen_tac \\ PairCases_on `h` \\ Cases_on `h0`
  \\ simp[instrs_shmem_info_def, instrs_items_def, instrs_length_def, item_shmem_def]
  \\ Cases_on `get_memop_info m` \\ simp[]
QED

Theorem blocks_shmem_info_items[local]:
  ∀bs pos names infos.
    blocks_shmem_info bs pos (names,infos) =
      (pos + blocks_length bs,
       REVERSE (MAP FST (FLAT (MAP item_shmem (blocks_items pos bs)))) ++ names,
       REVERSE (MAP SND (FLAT (MAP item_shmem (blocks_items pos bs)))) ++ infos)
Proof
  Induct \\ simp[blocks_shmem_info_def, blocks_items_def, blocks_length_def]
  \\ Cases \\ rename1 `ABlock lo xs tt` \\ PairCases_on `tt`
  \\ simp[blocks_shmem_info_def, blocks_items_def, blocks_length_def, ablock_length_def,
          instrs_shmem_info_items, item_shmem_def, MAP_APPEND, FLAT_APPEND, REVERSE_APPEND]
QED

Theorem get_shmem_info_items[local]:
  get_shmem_info aprog pos =
    (MAP FST (FLAT (MAP item_shmem (prog_items pos aprog))),
     MAP SND (FLAT (MAP item_shmem (prog_items pos aprog))))
Proof
  `∀ss pos names infos.
     secs_shmem_info ss pos (names,infos) =
       (REVERSE (MAP FST (FLAT (MAP item_shmem (prog_items pos ss)))) ++ names,
        REVERSE (MAP SND (FLAT (MAP item_shmem (prog_items pos ss)))) ++ infos)`
    by (Induct \\ simp[secs_shmem_info_def, prog_items_def] \\ Cases
        \\ simp[secs_shmem_info_def, prog_items_def, blocks_shmem_info_items,
                MAP_APPEND, FLAT_APPEND, REVERSE_APPEND])
  \\ simp[get_shmem_info_def]
QED

Definition item_before_def:
  item_before x y ⇔ FST x + item_len x ≤ FST y
End

Theorem transitive_item_before[local]:
  transitive item_before
Proof
  rw[transitive_def, item_before_def]
QED

Theorem instrs_items_sorted[local]:
  ∀xs q.
    SORTED item_before
      (instrs_items q xs : (num # ('a instr # ('a,'b) icode # word8 list +
                                  'b term # ('a,'b) icode # word8 list #
                                       word8 list list)) list) ∧
    EVERY (λit. q ≤ FST it ∧ FST it + item_len it ≤ q + instrs_length xs)
      (instrs_items q xs : (num # ('a instr # ('a,'b) icode # word8 list +
                                  'b term # ('a,'b) icode # word8 list #
                                       word8 list list)) list)
Proof
  Induct \\ simp[instrs_items_def] \\ rpt gen_tac \\ PairCases_on `h`
  \\ simp[instrs_items_def, instrs_length_def, SORTED_EQ, transitive_item_before,
          item_len_def]
  \\ first_x_assum (qspec_then `q + LENGTH h2` strip_assume_tac)
  \\ fs[EVERY_MEM, item_before_def, item_len_def]
  \\ rpt strip_tac \\ res_tac \\ simp[]
QED

Theorem blocks_items_sorted[local]:
  ∀bs q.
    SORTED item_before (blocks_items q bs) ∧
    EVERY (λit. q ≤ FST it ∧ FST it + item_len it ≤ q + blocks_length bs)
      (blocks_items q bs)
Proof
  Induct \\ simp[blocks_items_def] \\ Cases \\ rename1 `ABlock lo xs tt`
  \\ PairCases_on `tt` \\ rpt gen_tac
  \\ qspecl_then [`xs`,`q`] strip_assume_tac instrs_items_sorted
  \\ first_x_assum (qspec_then `q + instrs_length xs + LENGTH tt2 + LENGTH (FLAT tt3)`
                    strip_assume_tac)
  \\ simp[blocks_items_def, blocks_length_def, ablock_length_def, SORTED_APPEND,
          SORTED_EQ, transitive_item_before]
  \\ fs[EVERY_MEM, item_before_def, item_len_def]
  \\ rpt strip_tac \\ gvs[item_len_def] \\ res_tac \\ simp[]
QED

Theorem prog_items_sorted[local]:
  ∀ss pos.
    SORTED item_before (prog_items pos ss) ∧
    EVERY (λit. pos ≤ FST it ∧ FST it + item_len it ≤ pos + prog_length ss)
      (prog_items pos ss)
Proof
  Induct \\ simp[prog_items_def] \\ Cases \\ rename1 `ASec k pad bs md` \\ rpt gen_tac
  \\ qspecl_then [`bs`,`pos + LENGTH pad`] strip_assume_tac blocks_items_sorted
  \\ first_x_assum (qspec_then `pos + LENGTH pad + blocks_length bs` strip_assume_tac)
  \\ simp[prog_items_def, prog_length_def, asec_length_def, SORTED_APPEND,
          transitive_item_before]
  \\ fs[EVERY_MEM, item_before_def]
  \\ rpt strip_tac \\ res_tac \\ simp[]
QED

Theorem item_shmem_cases[local]:
  ∀it. item_shmem it = [] ∨ ∃e. item_shmem it = [e] ∧ (SND e).entry_pc = FST it
Proof
  gen_tac \\ PairCases_on `it` \\ Cases_on `it1`
  >- (PairCases_on `x` \\ Cases_on `x0` \\ simp[item_shmem_def])
  \\ simp[item_shmem_def]
QED

Theorem items_shmem_find[local]:
  ∀its it.
    SORTED item_before its ∧
    EVERY (λy. item_shmem y ≠ [] ⇒ 0 < item_len y) its ∧ MEM it its ⇒
    (∀e. MEM e (item_shmem it) ⇒
         ∃j. find_index (FST it)
               (MAP (λe. (SND e).entry_pc) (FLAT (MAP item_shmem its))) 0 = SOME j ∧
             j < LENGTH (FLAT (MAP item_shmem its)) ∧
             EL j (FLAT (MAP item_shmem its)) = e) ∧
    (item_shmem it = [] ⇒
       ∀k. k < item_len it ⇒
           ¬MEM (FST it + k) (MAP (λe. (SND e).entry_pc) (FLAT (MAP item_shmem its))))
Proof
  Induct \\ simp[] \\ rpt gen_tac
  \\ simp[SORTED_EQ, transitive_item_before] \\ strip_tac
  >- (
    gvs[] \\ qspec_then `h` strip_assume_tac item_shmem_cases \\ gvs[find_index_def]
    \\ simp[MEM_MAP, MEM_FLAT, PULL_EXISTS] \\ rpt strip_tac
    \\ rename1 `MEM y its`
    \\ qspec_then `y` strip_assume_tac item_shmem_cases \\ gvs[]
    \\ rpt strip_tac \\ res_tac \\ fs[item_before_def])
  \\ qpat_x_assum `∀it. SORTED _ _ ∧ _ ⇒ _` (qspec_then `it` mp_tac) \\ simp[]
  \\ strip_tac
  \\ `FST h + item_len h ≤ FST it` by (res_tac \\ fs[item_before_def])
  \\ qspec_then `h` strip_assume_tac item_shmem_cases \\ gvs[]
  \\ rpt strip_tac \\ first_x_assum drule \\ strip_tac
  \\ qexists_tac `SUC j` \\ simp[find_index_def]
  \\ drule find_index_shift \\ simp[]
QED

Theorem find_index_MAP_inj[local]:
  ∀l f x n. (∀y. MEM y l ∧ f y = f x ⇒ y = x) ⇒
        find_index (f x) (MAP f l) n = find_index x l n
Proof
  Induct \\ rw[find_index_def] \\ metis_tac[]
QED

Definition entry_ok_def:
  entry_ok (mc:('a,'state,'b) machine_config) ffis p q (i,a,bs:word8 list) ⇔
    case i of
    | ShareMem op r ad =>
        ∃index. find_index (p + n2w q) mc.ffi_entry_pcs 0 = SOME index ∧
          LENGTH ffis ≤ index ∧
          EL index mc.ffi_names = SharedMem (FST (get_memop_info op)) ∧
          ALOOKUP mc.mmio_info index =
            SOME (SND (get_memop_info op), ad, r, p + n2w (q + LENGTH bs))
    | _ => ∀k. k < LENGTH bs ⇒ ¬MEM (p + n2w (q + k)) mc.ffi_entry_pcs
End

Theorem check_aprog_fetch_extra[local]:
  check_aprog c A ffis pos init_labs labs aprog ∧ EVERY (asec_wf c A) aprog ∧
  code_at allb pos (append (prog_bytes aprog)) ∧
  enc_ok c ∧ assembler_ok c A ∧ pos MOD 2 ** c.code_alignment = 0 ∧
  EVERY (item_pred P Q) (prog_items pos aprog) ⇒
  ∀n m bs. fetch (Lab n m) (MAP erase_asec aprog) = SOME bs ⇒
    ∃abs q. lab_lookup n m labs = SOME q ∧ MAP erase_ablock abs = bs ∧
      blocks_lay (λq x. instr_good c A ffis labs allb q x ∧ P q x)
                 (λq x. term_good c A labs allb q x ∧ Q q x) q abs
Proof
  rpt strip_tac \\ drule_all check_aprog_secs_lay \\ strip_tac
  \\ qpat_x_assum `EVERY _ (prog_items _ _)` (assume_tac o REWRITE_RULE [GSYM secs_lay_prog_items])
  \\ qpat_x_assum `secs_lay _ pos aprog` mp_tac
  \\ qpat_x_assum `secs_lay _ pos aprog` mp_tac
  \\ rewrite_tac[AND_IMP_INTRO, GSYM secs_lay_conj] \\ strip_tac
  \\ gvs[fetch_def, AllCaseEqs()]
  \\ drule_all find_section_secs_lay \\ simp[] \\ strip_tac \\ gvs[]
  \\ drule find_block_blocks_labs
  \\ disch_then (qspec_then `q` strip_assume_tac) \\ gvs[]
  \\ qexists_tac `DROP j abs` \\ simp[GSYM MAP_DROP]
  \\ simp[lab_lookup_def, lookup_fromAList_REVERSE_blocks_labs, blocks_lay_conj]
  \\ imp_res_tac blocks_lay_DROP \\ CONV_TAC (DEPTH_CONV ETA_CONV) \\ simp[]
QED

Theorem code_rel_append_remove_labels_gen[local]:
  code_rel mc (A:('i,'j) assembler) ffis p labs allb code ∧
  remove_labels clock mc.target.config A (LENGTH allb) labs ffis new = SOME (aprog,labs') ∧
  allb ≼ allb' ∧ code_at allb' (LENGTH allb) (append (prog_bytes aprog)) ∧
  enc_ok mc.target.config ∧ assembler_ok mc.target.config A ∧
  LENGTH allb MOD 2 ** mc.target.config.code_alignment = 0 ∧
  list_subset (find_ffi_names new []) ffis ∧
  EVERY (item_pred (entry_ok mc ffis p)
           (λq (t,a,bs:word8 list,pl:word8 list list). ∀k. k < LENGTH bs ⇒ ¬MEM (p + n2w (q + k)) mc.ffi_entry_pcs))
        (prog_items (LENGTH allb) aprog) ⇒
  code_rel mc A ffis p labs' allb' (code ++ new) ∧ labs_ext labs labs'
Proof
  strip_tac
  \\ `check_aprog mc.target.config A ffis (LENGTH allb) labs labs' aprog`
       by fs[remove_labels_def, AllCaseEqs()]
  \\ drule remove_labels_wf \\ strip_tac
  \\ drule remove_labels_erase \\ strip_tac
  \\ qpat_x_assum `labs' = _` kall_tac
  \\ drule check_aprog_labs_ext \\ strip_tac \\ simp[]
  \\ qpat_assum `check_aprog _ _ _ _ _ _ _` (strip_assume_tac o SIMP_RULE std_ss [LET_THM] o REWRITE_RULE [check_aprog_def])
  \\ drule_then (qspecl_then [`LENGTH allb`,`labs`] strip_assume_tac) compute_labels_thm
  \\ simp[code_rel_def] \\ rpt conj_tac
  >- (
    rpt gen_tac \\ simp[fetch_APPEND] \\ Cases_on `find_section n code` \\ simp[]
    >- (
      strip_tac
      \\ `fetch (Lab n m) (MAP erase_asec aprog) = SOME bs` by simp[]
      \\ drule_all check_aprog_fetch_extra \\ strip_tac
      \\ qexistsl_tac [`abs`,`q`] \\ simp[]
      \\ qabbrev_tac `IP = λi:'i instr. ∀s. i = CallFFI s ⇒ MEM (ExtCall s) ffis`
      \\ sg `EVERY (λs. EVERY (λb. case b of Block _ ys _ _ => EVERY IP ys)
                        (Section_blocks s)) new`
      >- (
        qspecl_then [`new`,`[]`] (assume_tac o CONJUNCT2) find_ffi_names_MEM
        \\ qpat_x_assum `list_subset _ _` mp_tac
        \\ qpat_x_assum `EVERY _ new` mp_tac
        \\ simp[list_subset_def, EVERY_MEM, Abbr`IP`]
        \\ rpt strip_tac \\ Cases_on `b` \\ fs[] \\ rpt strip_tac
        \\ res_tac \\ fs[] \\ res_tac \\ fs[])
      \\ `EVERY (λb. case b of Block _ ys _ _ => EVERY IP ys) (MAP erase_ablock abs)`
           by (qpat_x_assum `MAP erase_ablock abs = bs` SUBST1_TAC
               \\ irule fetch_EVERY \\ metis_tac[])
      \\ drule_then (qspec_then `q` assume_tac) blocks_lay_instr_prop
      \\ qpat_x_assum `blocks_lay (λq x. instr_good _ _ _ _ _ q x ∧ _) _ _ _` mp_tac
      \\ qpat_x_assum `blocks_lay (λq (i,a,bs). IP i) _ _ _` mp_tac
      \\ rewrite_tac[AND_IMP_INTRO, GSYM blocks_lay_conj] \\ strip_tac
      \\ drule_then irule blocks_lay_mono
      \\ conj_tac
      >- (rpt gen_tac \\ PairCases_on `x` \\ simp[Abbr`IP`, instr_rel_def, entry_ok_def])
      \\ rpt gen_tac \\ PairCases_on `x` \\ simp[term_rel_def])
    \\ strip_tac
    \\ `fetch (Lab n m) code = SOME bs` by simp[fetch_def]
    \\ qpat_x_assum `code_rel _ _ _ _ _ _ _` (mp_tac o REWRITE_RULE[code_rel_def])
    \\ strip_tac \\ first_x_assum drule \\ strip_tac
    \\ qexistsl_tac [`abs`,`q`] \\ fs[labs_ext_def]
    \\ irule blocks_lay_mono
    \\ qexistsl_tac [`instr_rel mc A ffis p labs allb`, `term_rel mc A p labs allb`]
    \\ simp[] \\ metis_tac[instr_rel_mono, term_rel_mono, mc_same_refl, labs_ext_def])
  >- (
    rpt gen_tac \\ Cases_on `MEM n (MAP asec_num aprog)`
    >- (
      drule_all check_aprog_sec_facts \\ strip_tac
      \\ simp[lab_lookup_def] \\ strip_tac \\ drule_all sec_labels_aligned \\ simp[])
    \\ `lab_lookup n m labs' = lab_lookup n m labs`
         by (qpat_x_assum `compute_labels _ _ _ = labs'` (SUBST1_TAC o SYM)
             \\ simp[lab_lookup_def])
    \\ strip_tac
    \\ qpat_x_assum `code_rel _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [code_rel_def])
    \\ first_x_assum irule \\ qexistsl_tac [`m`,`n`] \\ fs[])
  >- (
    rpt gen_tac \\ Cases_on `MEM n (MAP asec_num aprog)`
    >- (
      drule_all check_aprog_sec_facts \\ strip_tac \\ strip_tac
      \\ drule lab_lookup_lab_pos \\ disch_then (fn th => fs[GSYM th]))
    \\ `lab_lookup n 0 labs' = lab_lookup n 0 labs`
         by (qpat_x_assum `compute_labels _ _ _ = labs'` (SUBST1_TAC o SYM)
             \\ simp[lab_lookup_def])
    \\ strip_tac
    \\ qpat_x_assum `code_rel _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [code_rel_def])
    \\ first_x_assum irule \\ qexists_tac `n` \\ fs[])
  \\ gen_tac \\ simp[MAP_APPEND] \\ strip_tac
  >- (
    qpat_x_assum `code_rel _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [code_rel_def])
    \\ first_x_assum drule \\ strip_tac
    \\ `¬MEM n (MAP asec_num aprog)`
         by (strip_tac
             \\ qpat_x_assum `EVERY _ (MAP asec_num aprog)` (mp_tac o REWRITE_RULE [EVERY_MEM])
             \\ disch_then drule \\ simp[])
    \\ `lookup n labs' = lookup n labs`
         by (qpat_x_assum `compute_labels _ _ _ = labs'` (SUBST1_TAC o SYM) \\ simp[])
    \\ simp[])
  \\ `MEM n (MAP asec_num aprog)`
       by (qpat_x_assum `MAP erase_asec aprog = new` (SUBST_ALL_TAC o SYM)
           \\ fs[MAP_MAP_o, o_DEF, ETA_AX])
  \\ drule_all check_aprog_sec_facts \\ strip_tac \\ simp[]
QED

Theorem prog_items_entry_ok[local]:
  check_aprog mc.target.config A ffis 0 LN labs aprog ∧
  EVERY (asec_wf mc.target.config A) aprog ∧
  code_at bytes 0 (append (prog_bytes aprog)) ∧
  enc_ok mc.target.config ∧ assembler_ok mc.target.config A ∧
  LENGTH bytes < dimword (:'a) ∧
  (∀k. k < LENGTH bytes ⇒ (p:'a word) + n2w k ∈ mc.prog_addresses) ∧
  mc.ffi_entry_pcs =
    pre ++ MAP (λrec. p + n2w rec.entry_pc)
             (MAP SND (FLAT (MAP item_shmem (prog_items 0 aprog)))) ∧
  LENGTH pre = LENGTH ffis ∧ (∀a. MEM a pre ⇒ a ∉ mc.prog_addresses) ∧
  mc.ffi_names = ffis ++ MAP FST (FLAT (MAP item_shmem (prog_items 0 aprog))) ∧
  mc.mmio_info =
    ZIP (GENLIST (λindex. index + LENGTH ffis)
           (LENGTH (MAP SND (FLAT (MAP item_shmem (prog_items 0 aprog))))),
         MAP (λrec. (rec.nbytes, Addr rec.addr_reg rec.addr_off, rec.reg,
                     n2w rec.exit_pc + p))
             (MAP SND (FLAT (MAP item_shmem (prog_items 0 aprog))))) ⇒
  (∀e. MEM e (FLAT (MAP item_shmem (prog_items 0 aprog))) ⇒
       (SND e).entry_pc < LENGTH bytes) ∧
  EVERY (item_pred (entry_ok mc ffis p)
           (λq (t,a,bs:word8 list,pl:word8 list list). ∀k. k < LENGTH bs ⇒ ¬MEM (p + n2w (q + k)) mc.ffi_entry_pcs))
        (prog_items 0 aprog)
Proof
  strip_tac
  \\ qpat_x_assum `mc.ffi_entry_pcs = _` (assume_tac o SYM)
  \\ qabbrev_tac `L = FLAT (MAP item_shmem (prog_items 0 aprog))`
  \\ qspecl_then [`aprog`,`0`] strip_assume_tac prog_items_sorted
  \\ sg `EVERY (item_pred (instr_good mc.target.config A ffis labs bytes)
                          (term_good mc.target.config A labs bytes)) (prog_items 0 aprog)`
  >- (
    drule check_aprog_secs_lay \\ simp[ZERO_LT_EXP]
    \\ disch_then (qspec_then `bytes` mp_tac) \\ simp[] \\ strip_tac
    \\ simp[GSYM secs_lay_prog_items]
    \\ irule secs_lay_mono \\ first_x_assum (irule_at Any)
    \\ rpt gen_tac \\ Cases_on `s` \\ simp[])
  \\ `prog_length aprog ≤ LENGTH bytes`
       by (qpat_x_assum `code_at _ _ _` mp_tac \\ simp[code_at_def, LENGTH_prog_bytes])
  \\ sg `EVERY (λy. item_shmem y ≠ [] ⇒ 0 < item_len y) (prog_items 0 aprog)`
  >- (
    qpat_x_assum `EVERY (item_pred _ _) _` mp_tac
    \\ simp[EVERY_MEM] \\ rpt strip_tac \\ first_x_assum drule
    \\ PairCases_on `y` \\ Cases_on `y1` \\ fs[item_shmem_def]
    \\ PairCases_on `x` \\ Cases_on `x0` \\ fs[item_shmem_def]
    \\ simp[item_pred_def, instr_good_def, instr_chk_def, instr_code_def, bytes_ok_def]
    \\ strip_tac \\ gvs[enc_code_def, enc_asms_def, item_len_def]
    \\ `LENGTH (mc.target.config.encode (Inst (Mem m n a))) ≠ 0` by fs[enc_ok_def]
    \\ simp[])
  \\ sg `∀e. MEM e L ⇒ (SND e).entry_pc < LENGTH bytes`
  >- (
    simp[Abbr`L`, MEM_FLAT, MEM_MAP, PULL_EXISTS] \\ rpt strip_tac
    \\ rename1 `MEM y (prog_items 0 aprog)`
    \\ qspec_then `y` strip_assume_tac item_shmem_cases \\ gvs[]
    \\ `0 < item_len y ∧ FST y + item_len y ≤ prog_length aprog` by fs[EVERY_MEM]
    \\ simp[])
  \\ conj_tac >- (first_assum ACCEPT_TAC)
  \\ sg `∀n. n < LENGTH bytes ∧ ¬MEM n (MAP (λe. (SND e).entry_pc) L) ⇒
             ¬MEM (p + n2w n) mc.ffi_entry_pcs`
  >- (
    rpt strip_tac
    \\ qpat_x_assum `MEM _ mc.ffi_entry_pcs` mp_tac
    \\ qpat_x_assum `_ = mc.ffi_entry_pcs` (rewrite_tac o single o GSYM)
    \\ simp[MEM_MAP, PULL_EXISTS] \\ rpt strip_tac
    >- (res_tac \\ fs[])
    \\ rename1 `MEM y L`
    \\ `(SND y).entry_pc < LENGTH bytes` by simp[]
    \\ `(SND y).entry_pc < dimword (:'a)` by simp[]
    \\ `n = (SND y).entry_pc` by (qpat_x_assum `n = _` mp_tac \\ simp[LESS_MOD])
    \\ qpat_x_assum `¬MEM _ _` mp_tac \\ simp[MEM_MAP]
    \\ qexists_tac `y` \\ simp[])
  \\ simp[EVERY_MEM] \\ qx_gen_tac `it` \\ strip_tac
  \\ qspecl_then [`prog_items 0 aprog`,`it`] mp_tac items_shmem_find
  \\ simp[] \\ strip_tac
  \\ `FST it + item_len it ≤ LENGTH bytes` by (fs[EVERY_MEM] \\ res_tac \\ fs[])
  \\ PairCases_on `it` \\ Cases_on `it1`
  >- (
    PairCases_on `x` \\ simp[item_pred_def, entry_ok_def]
    \\ Cases_on `x0` \\ fs[item_shmem_def, item_len_def]
    >~ [`ShareMem m r ad`] >- (
      qexists_tac `LENGTH ffis + j`
      \\ `0 < LENGTH x2` by (fs[EVERY_MEM] \\ res_tac \\ fs[item_shmem_def, item_len_def])
      \\ rpt conj_tac
      >- (
        `it0 < LENGTH bytes` by simp[]
        \\ `find_index (p + n2w it0) pre 0 = NONE`
             by (simp[GSYM find_index_NOT_MEM] \\ strip_tac \\ res_tac \\ fs[])
        \\ `MAP (λrec. p + n2w rec.entry_pc) (MAP SND L) =
            MAP (λx. p + n2w x) (MAP (λe. (SND e).entry_pc) L)` by simp[MAP_MAP_o, o_DEF]
        \\ qpat_x_assum `_ = mc.ffi_entry_pcs` mp_tac
        \\ pop_assum SUBST1_TAC \\ disch_then (SUBST1_TAC o SYM)
        \\ qpat_x_assum `find_index it0 _ 0 = _` (assume_tac o MATCH_MP find_index_shift)
        \\ simp[find_index_APPEND]
        \\ qspecl_then [`MAP (λe. (SND e).entry_pc) L`, `λx. p + n2w x`, `it0`, `LENGTH ffis`]
             mp_tac find_index_MAP_inj
        \\ impl_tac
        >- (
          simp[MEM_MAP, PULL_EXISTS] \\ rpt strip_tac
          \\ `(SND e).entry_pc < LENGTH bytes` by simp[]
          \\ `(SND e).entry_pc < dimword (:'a)` by simp[]
          \\ qpat_x_assum `_ MOD _ = it0` mp_tac \\ simp[LESS_MOD])
        \\ simp[])
      >- simp[]
      >- simp[EL_APPEND2, EL_MAP]
      \\ irule ALOOKUP_ALL_DISTINCT_MEM
      \\ simp[MAP_ZIP, ALL_DISTINCT_GENLIST, MEM_ZIP]
      \\ qexists_tac `j` \\ simp[EL_MAP]
      \\ Cases_on `ad` \\ simp[])
    \\ rpt strip_tac \\ qpat_x_assum `∀n. n < LENGTH bytes ∧ _ ⇒ _` irule \\ simp[])
  \\ PairCases_on `y` \\ fs[item_pred_def, item_shmem_def, item_len_def]
  \\ rpt strip_tac \\ qpat_x_assum `∀n. n < LENGTH bytes ∧ _ ⇒ _` irule \\ simp[]
QED

Theorem find_ffi_names_ExtCall[local]:
  ∀code acc. EVERY (λx. ∃s. x = ExtCall s) acc ⇒
             EVERY (λx. ∃s. x = ExtCall s) (find_ffi_names code acc)
Proof
  `∀xs acc. EVERY (λx. ∃s. x = ExtCall s) acc ⇒
            EVERY (λx. ∃s. x = ExtCall s) (instrs_ffi_names xs acc)`
    by (ho_match_mp_tac instrs_ffi_names_ind
        \\ rw[instrs_ffi_names_def] \\ first_x_assum irule
        \\ fs[EVERY_MEM, list_add_if_fresh_MEM] \\ rw[] \\ simp[])
  \\ `∀bs acc. EVERY (λx. ∃s. x = ExtCall s) acc ⇒
               EVERY (λx. ∃s. x = ExtCall s) (blocks_ffi_names bs acc)`
    by (ho_match_mp_tac blocks_ffi_names_ind \\ rw[blocks_ffi_names_def])
  \\ ho_match_mp_tac find_ffi_names_ind \\ rw[find_ffi_names_def]
QED

Theorem IMP_state_rel_make_init:
  mc_conf_ok (mc_conf:('a,'state,'b) machine_config) ∧
  assembler_ok mc_conf.target.config A ∧
  (no_share_mem_inst code ⇒
     (∀k. no_share_mem_inst (SND (coracle k))) ∧
     (∀k cfg p. coracle k = (cfg,p) ⇒
        cmp cfg p = assemble A mc_conf.target.config cfg p) ∧
     (FST (coracle 0)).labels = c'.labels ∧
     (FST (coracle 0)).pos = LENGTH bytes ∧
     (FST (coracle 0)).ffi_names = SOME mc_conf.ffi_names) ∧
  c.labels = LN ∧ c.pos = 0 ∧
  assemble A mc_conf.target.config c code = SOME (bytes,c') ∧
  c'.ffi_names = SOME mc_conf.ffi_names ∧
  good_init_state mc_conf ms bytes cbspace t m dm sdm ∧
  mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧
  MAP (λrec. w2n (mc_conf.target.get_pc ms) + rec.entry_pc) c'.shmem_extra =
    DROP i (MAP w2n mc_conf.ffi_entry_pcs) ∧
  mc_conf.mmio_info = ZIP (GENLIST (λindex. index + i) (LENGTH c'.shmem_extra),
                            (MAP (λrec. (rec.nbytes, Addr rec.addr_reg rec.addr_off,
                              rec.reg, n2w rec.exit_pc + mc_conf.target.get_pc ms))
                                 c'.shmem_extra)) ∧
  no_install_or_no_share_mem code mc_conf.ffi_names ∧
  cbspace + LENGTH bytes + ffi_offset * (i + 5) < dimword (:'a) ∧
  (∀ffis. c.ffi_names = SOME ffis ⇒ EVERY (λx. ∃s. x = ExtCall s) ffis) ∧
  code ≠ [] ∧ (∀ms. fr FEMPTY ms) ⇒
  ∃ffis labs q.
    state_rel mc_conf fr A ffis (mc_conf.target.get_pc ms) labs bytes
      (make_init mc_conf (ffi:'ffi ffi_state) t m (dm ∩ byte_aligned)
         (sdm ∩ byte_aligned) ms code cmp
         (mc_conf.target.get_pc ms + n2w (LENGTH bytes)) cbspace coracle) t ms ∧
    (∃n1 n2. start_pc code = Lab n1 n2 ∧ lab_lookup n1 n2 labs = SOME q) ∧
    t.pc = mc_conf.target.get_pc ms + n2w q
Proof
  strip_tac
  \\ qpat_x_assum `good_init_state _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [good_init_state_def, target_configured_def])
  \\ qpat_x_assum `mc_conf_ok _` (strip_assume_tac o REWRITE_RULE [mc_conf_ok_def])
  \\ drule assemble_SOME \\ simp[] \\ strip_tac
  \\ sg `list_subset (find_ffi_names code []) ffis ∧ EVERY (λx. ∃s. x = ExtCall s) ffis`
  >- (
    Cases_on `c.ffi_names` \\ gvs[]
    \\ conj_tac >- simp[list_subset_def, EVERY_MEM]
    \\ irule find_ffi_names_ExtCall \\ simp[])
  \\ qabbrev_tac `L = FLAT (MAP item_shmem (prog_items 0 aprog))`
  \\ `get_shmem_info aprog 0 = (MAP FST L, MAP SND L)` by simp[get_shmem_info_items, Abbr`L`]
  \\ `EVERY (λx. ∀s. x ≠ ExtCall s) (MAP FST L)`
       by (drule get_shmem_info_MappedRead_or_MappedWrite \\ simp[Sh_not_Ext])
  \\ `mc_conf.ffi_names = ffis ++ MAP FST L` by simp[]
  \\ `i = LENGTH ffis` by (drule_all mmio_pcs_min_index_APPEND_thm \\ gvs[])
  \\ `check_aprog mc_conf.target.config A ffis 0 LN all_labs aprog`
       by fs[remove_labels_def, AllCaseEqs()]
  \\ drule remove_labels_wf \\ strip_tac
  \\ `code_at bytes 0 (append (prog_bytes aprog))`
       by (qpat_x_assum `bytes = _` SUBST1_TAC \\ Cases_on `EVEN (prog_length aprog)`
           \\ simp[code_at_def]
           \\ qspecl_then [`[]`,`append (prog_bytes aprog)`,
                           `mc_conf.target.config.encode (Inst Skip)`] mp_tac code_at_APPEND_mid
           \\ simp[code_at_def])
  \\ qpat_x_assum `i = _` SUBST_ALL_TAC
  \\ `∀k. k < LENGTH bytes ⇒ mc_conf.target.get_pc ms + n2w k ∈ mc_conf.prog_addresses`
       by (rpt strip_tac \\ qpat_x_assum `bytes_in_mem _ _ _ _ _` assume_tac
           \\ drule_all bytes_in_mem_EL_imp \\ fs[])
  \\ sg `TAKE (LENGTH ffis) mc_conf.ffi_entry_pcs ++
         MAP (λrec. mc_conf.target.get_pc ms + n2w rec.entry_pc) (MAP SND L) =
         mc_conf.ffi_entry_pcs`
  >- (
    `∀e. n2w (e + w2n (mc_conf.target.get_pc ms)) = mc_conf.target.get_pc ms + n2w e ∧
         n2w (w2n (mc_conf.target.get_pc ms) + e) = mc_conf.target.get_pc ms + n2w e`
       by (rewrite_tac[GSYM word_add_n2w, n2w_w2n] \\ simp[WORD_ADD_COMM])
    \\ `DROP (LENGTH ffis) mc_conf.ffi_entry_pcs =
        MAP (λrec. mc_conf.target.get_pc ms + n2w rec.entry_pc) (MAP SND L)`
         by (qpat_x_assum `MAP _ _ = DROP _ (MAP w2n _)`
               (mp_tac o AP_TERM ``MAP (n2w:num -> 'a word)``)
             \\ simp[MAP_MAP_o, o_DEF, GSYM MAP_DROP])
    \\ pop_assum (SUBST1_TAC o SYM) \\ simp[TAKE_DROP])
  \\ sg `LENGTH (TAKE (LENGTH ffis) mc_conf.ffi_entry_pcs) = LENGTH ffis ∧
         ∀a. MEM a (TAKE (LENGTH ffis) mc_conf.ffi_entry_pcs) ⇒ a ∉ mc_conf.prog_addresses`
  >- (
    qpat_x_assum `start_pc_ok _ _` (strip_assume_tac o REWRITE_RULE [start_pc_ok_def])
    \\ `i = LENGTH ffis` by fs[]
    \\ pop_assum SUBST_ALL_TAC
    \\ `LENGTH ffis ≤ LENGTH mc_conf.ffi_entry_pcs`
         by (qpat_x_assum `LENGTH mc_conf.ffi_names = _` mp_tac \\ simp[])
    \\ simp[LENGTH_TAKE, MEM_EL, PULL_EXISTS, EL_TAKE] \\ rpt strip_tac
    \\ qpat_x_assum `∀index. index < LENGTH ffis ⇒ _` (qspec_then `n` mp_tac)
    \\ simp[] \\ strip_tac
    \\ drule find_index_SOME_EL \\ simp[] \\ strip_tac \\ fs[])
  \\ sg `(∀e. MEM e L ⇒ (SND e).entry_pc < LENGTH bytes) ∧
         EVERY (item_pred (entry_ok mc_conf ffis (mc_conf.target.get_pc ms))
           (λq (t,a,bs:word8 list,pl:word8 list list). ∀k. k < LENGTH bs ⇒
              ¬MEM (mc_conf.target.get_pc ms + n2w (q + k)) mc_conf.ffi_entry_pcs))
           (prog_items 0 aprog)`
  >- (
    qpat_x_assum `bytes = _` kall_tac \\ qunabbrev_tac `L`
    \\ irule prog_items_entry_ok
    \\ qpat_assum `check_aprog _ _ _ _ _ _ _` (irule_at Any)
    \\ qpat_assum `code_at _ _ _` (irule_at Any)
    \\ qexists_tac `TAKE (LENGTH ffis) mc_conf.ffi_entry_pcs`
    \\ fs[])
  \\ pop_assum strip_assume_tac
  \\ sg `code_rel mc_conf A ffis (mc_conf.target.get_pc ms) all_labs bytes code`
  >- (
    qpat_x_assum `bytes = _` kall_tac
    \\ `remove_labels c.init_clock mc_conf.target.config A (LENGTH ([]:word8 list)) LN ffis code =
       SOME (aprog,all_labs)` by simp[]
    \\ `code_rel mc_conf A ffis (mc_conf.target.get_pc ms) all_labs bytes ([] ++ code) ∧
        labs_ext LN all_labs` suffices_by simp[]
    \\ irule code_rel_append_remove_labels_gen
    \\ qpat_assum `remove_labels _ _ _ (LENGTH []) _ _ _ = _` (irule_at Any)
    \\ rewrite_tac[LENGTH]
    \\ qpat_assum `EVERY (item_pred _ _) _` (irule_at Any)
    \\ simp[code_rel_def, lab_lookup_def, fetch_def, find_section_def])
  \\ qexistsl_tac [`ffis`, `all_labs`, `0`]
  \\ conj_tac
  >- (
    `LENGTH bytes MOD 2 ** mc_conf.target.config.code_alignment = 0`
      by (`0 MOD 2 ** mc_conf.target.config.code_alignment = 0` by simp[ZERO_LT_EXP]
          \\ drule_all prog_length_aligned \\ strip_tac
          \\ qpat_x_assum `bytes = _` SUBST1_TAC
          \\ Cases_on `EVEN (prog_length aprog)` \\ simp[LENGTH_prog_bytes]
          \\ irule MOD_0_ADD \\ fs[enc_ok_def])
    \\ qpat_x_assum `bytes = _` kall_tac
    \\ simp[state_rel_def, make_init_def]
    \\ rpt conj_tac
    >~ [`dstate_rel _ _ _ _`] >- (
      simp[dstate_rel_def, FLOOKUP_FUN_FMAP, word_loc_val_def, word_loc_val_byte_def]
      \\ rpt strip_tac
      >- (qpat_x_assum `dm ⊆ _` mp_tac \\ simp[SUBSET_DEF])
      \\ qpat_x_assum `∀a. ∃w. _` (qspec_then `a` strip_assume_tac) \\ simp[word_loc_val_def])
    >~ [`DISJOINT _ mc_conf.malloc_arena`] >- (
      simp[IN_DISJOINT] \\ rpt strip_tac
      \\ Cases_on `x ∈ dm` \\ simp[] \\ Cases_on `x ∈ byte_aligned` \\ simp[]
      \\ `byte_align x = x`
           by fs[IN_DEF, byte_aligned_def, byte_align_def, alignmentTheory.aligned_def]
      \\ strip_tac
      \\ qpat_x_assum `∀b. byte_align b ∈ mc_conf.malloc_arena ⇒ _` (qspec_then `x` mp_tac)
      \\ qpat_x_assum `dm ⊆ _` mp_tac
      \\ simp[SUBSET_DEF])
    >~ [`bytes_in_mem _ _ _ mc_conf.prog_addresses _`] >- (
      irule bytes_in_mem_intro \\ rpt gen_tac \\ strip_tac
      \\ qpat_x_assum `bytes_in_mem _ _ _ _ _` assume_tac
      \\ drule_all bytes_in_mem_EL_imp \\ strip_tac
      \\ qpat_x_assum `t.pc = _` (SUBST_ALL_TAC o SYM)
      \\ qpat_x_assum `t.mem_domain = _` SUBST_ALL_TAC
      \\ simp[] \\ disj1_tac \\ strip_tac \\ res_tac \\ fs[WORD_ADD_COMM])
    >~ [`ALOOKUP _ _ = NONE`] >- (
      rw[]
      >- (
        qmatch_goalsub_abbrev_tac `ALOOKUP al index`
        \\ Cases_on `ALOOKUP al index` \\ simp[]
        \\ fs[ALOOKUP_NONE, Abbr`al`, MAP_ZIP, MEM_GENLIST]
        \\ first_x_assum (qspec_then `index - LENGTH ffis` mp_tac) \\ simp[])
      \\ simp[ALOOKUP_NONE, MAP_ZIP, MEM_GENLIST])
    >~ [`no_install _ ∨ _`] >- (
      qpat_x_assum `no_install_or_no_share_mem _ _` mp_tac
      \\ simp[no_install_or_no_share_mem_def] \\ strip_tac \\ simp[]
      \\ `L = []`
           by (Cases_on `L` \\ simp[]
               \\ qpat_x_assum `EVERY (λx. ∀s. x ≠ ExtCall s) _` mp_tac
               \\ qpat_x_assum `EVERY (λx. ∃s. x = ExtCall s) (MAP FST _)` mp_tac
               \\ simp[PULL_EXISTS])
      \\ qpat_x_assum `no_share_mem_inst code ⇒ _` mp_tac \\ simp[]
      \\ strip_tac \\ disj2_tac \\ first_assum ACCEPT_TAC)
    >~ [`n2w (_ + LENGTH bytes) + _ ∈ mc_conf.prog_addresses`] >- (
      gen_tac \\ strip_tac
      \\ qpat_x_assum `∀n. n < cbspace ⇒ _` (qspec_then `n` mp_tac) \\ simp[] \\ strip_tac
      \\ qpat_x_assum `t.pc = _` (SUBST_ALL_TAC o SYM)
      \\ qpat_x_assum `t.mem_domain = _` SUBST_ALL_TAC
      \\ simp[] \\ conj_tac
      >- (disj1_tac \\ strip_tac \\ res_tac \\ fs[])
      \\ qpat_x_assum `_ = mc_conf.ffi_entry_pcs` (once_rewrite_tac o single o GSYM)
      \\ simp[MEM_MAP, PULL_EXISTS] \\ rpt strip_tac
      >- (res_tac \\ fs[])
      \\ `(SND y).entry_pc < LENGTH bytes` by simp[]
      \\ `(SND y).entry_pc < dimword (:'a)` by simp[]
      \\ qpat_x_assum `_ = _ MOD _` mp_tac \\ simp[LESS_MOD])
    >~ [`∃cb. install_interfer_ok _ cb _ ∧ _ ≤ cb`] >- (qexists_tac `cbspace` \\ rfs[])
    \\ rfs[mem_addresses_def, malloc_bytes_def, link_reg_of_def, DROP_APPEND, DROP_LENGTH_NIL])
  \\ simp[]
  \\ qpat_x_assum `remove_labels _ _ _ _ _ _ _ = _`
       (strip_assume_tac o MATCH_MP remove_labels_erase)
  \\ qpat_x_assum `_ = compute_labels _ _ _` kall_tac
  \\ Cases_on `code` \\ fs[]
  \\ Cases_on `aprog` \\ fs[]
  \\ rename1 `erase_asec s1 = _` \\ Cases_on `s1` \\ fs[erase_asec_def]
  \\ fs[start_pc_def, check_aprog_def, first_sec_ok_def, lab_defined_lab_lookup]
  \\ imp_res_tac lab_lookup_lab_pos \\ fs[]
  \\ qpat_x_assum `Section _ _ _ = h` (SUBST1_TAC o SYM) \\ simp[start_pc_def]
QED


Theorem implements_intro[local]:
  (x ≠ Fail ⇒ y = {x}) ⇒ implements' T y {x}
Proof
  rw[semanticsPropsTheory.implements'_def,
     semanticsPropsTheory.extend_with_resource_limit'_def]
QED

Theorem semantics_compile_gen:
  mc_conf_ok (mc_conf:('a,'state,'b) machine_config) ∧
  assembler_ok mc_conf.target.config A ∧
  inst_correct (:'ffi) mc_conf.target fr isa A ∧
  cond_correct (:'ffi) mc_conf.target fr isa A ∧ (∀ms. fr FEMPTY ms) ∧
  (no_share_mem_inst code ⇒
     (∀k. no_share_mem_inst (SND (coracle k))) ∧
     (∀k cfg p. coracle k = (cfg,p) ⇒
        cmp cfg p = assemble A mc_conf.target.config cfg p) ∧
     (FST (coracle 0)).labels = c'.labels ∧
     (FST (coracle 0)).pos = LENGTH bytes ∧
     (FST (coracle 0)).ffi_names = SOME mc_conf.ffi_names) ∧
  c.labels = LN ∧ c.pos = 0 ∧
  assemble A mc_conf.target.config c code = SOME (bytes,c') ∧
  c'.ffi_names = SOME mc_conf.ffi_names ∧
  good_init_state mc_conf ms bytes cbspace t m dm sdm ∧
  mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧
  MAP (λrec. w2n (mc_conf.target.get_pc ms) + rec.entry_pc) c'.shmem_extra =
    DROP i (MAP w2n mc_conf.ffi_entry_pcs) ∧
  mc_conf.mmio_info = ZIP (GENLIST (λindex. index + i) (LENGTH c'.shmem_extra),
                            (MAP (λrec. (rec.nbytes, Addr rec.addr_reg rec.addr_off,
                              rec.reg, n2w rec.exit_pc + mc_conf.target.get_pc ms))
                                 c'.shmem_extra)) ∧
  no_install_or_no_share_mem code mc_conf.ffi_names ∧
  cbspace + LENGTH bytes + ffi_offset * (i + 5) < dimword (:'a) ∧
  (∀ffis. c.ffi_names = SOME ffis ⇒ EVERY (λx. ∃s. x = ExtCall s) ffis) ⇒
  implements' T (machine_sem mc_conf (ffi:'ffi ffi_state) ms)
    {semantics isa
       (make_init mc_conf ffi t m (dm ∩ byte_aligned) (sdm ∩ byte_aligned) ms code cmp
          (mc_conf.target.get_pc ms + n2w (LENGTH bytes)) cbspace coracle)}
Proof
  strip_tac
  \\ irule implements_intro \\ strip_tac
  \\ sg `code ≠ []`
  >- (
    strip_tac \\ qpat_x_assum `code = []` SUBST_ALL_TAC
    \\ qmatch_asmsub_abbrev_tac `semantics isa s0 ≠ Fail`
    \\ `∀k. FST (evaluate isa (s0 with clock := k)) = Error`
         by simp[Once labSemTheory.evaluate_def, Abbr`s0`, make_init_def, fetch_def,
                 find_section_def, start_pc_def]
    \\ qpat_x_assum `semantics _ _ ≠ Fail` mp_tac \\ simp[labSemTheory.semantics_def])
  \\ drule_all IMP_state_rel_make_init
  \\ disch_then (qspec_then `ffi` strip_assume_tac)
  \\ qmatch_goalsub_abbrev_tac `semantics isa s0`
  \\ `ffi = s0.ffi` by simp[Abbr`s0`, make_init_def]
  \\ pop_assum SUBST1_TAC
  \\ qunabbrev_tac `s0`
  \\ irule machine_sem_EQ_sem \\ fs[]
  \\ qexistsl_tac [`A`,`bytes`,`ffis`,`fr`,`labs`,`mc_conf.target.get_pc ms`,
                   `q`,`t`]
  \\ simp[]
QED

(* -- the target-neutral instance -- *)

(* The assembler asm_assembler does not check the asm instructions. The
   proof is about checked_assembler, which does. The two agree on code
   that satisfies asm_insts_ok. *)
Definition checked_assembler_def:
  checked_assembler c =
    asm_assembler c with iok := (λi offs. asm_ok (Inst i) c)
End

Theorem upd_bytes_iok[local]:
  upd_bytes c (A with iok := f) nop a1 a bs = upd_bytes c A nop a1 a bs
Proof
  Cases_on `a1` \\ simp[upd_bytes_def, enc_code_def]
QED

Theorem upd_instrs_iok[local]:
  ∀xs lps pos.
    upd_instrs c (A with iok := f) nop ffis labs lps pos xs =
    upd_instrs c A nop ffis labs lps pos xs
Proof
  Induct \\ simp[upd_instrs_def, FORALL_PROD]
  \\ Cases \\ simp[upd_bytes_iok, lit_offsets_def]
QED

Theorem upd_blocks_iok[local]:
  ∀bs lps pos.
    upd_blocks c (A with iok := f) nop ffis labs lps pos bs =
    upd_blocks c A nop ffis labs lps pos bs
Proof
  Induct \\ simp[upd_blocks_def]
  \\ Cases \\ rename1 `ABlock lo xs tt` \\ PairCases_on `tt`
  \\ simp[upd_blocks_def, upd_instrs_iok, upd_bytes_iok]
QED

Theorem upd_secs_iok[local]:
  ∀ss lps pos.
    upd_secs c (A with iok := f) nop ffis labs lps pos ss =
    upd_secs c A nop ffis labs lps pos ss
Proof
  Induct \\ simp[upd_secs_def] \\ Cases \\ simp[upd_secs_def, upd_blocks_iok]
QED

Theorem remove_labels_loop_iok[local]:
  ∀clock aprog.
    remove_labels_loop clock c (A with iok := f) nop ffis pos init_labs aprog =
    remove_labels_loop clock c A nop ffis pos init_labs aprog
Proof
  Induct \\ once_rewrite_tac[remove_labels_loop_def] \\ simp[upd_secs_iok]
QED

Theorem init_sec_iok[local]:
  init_sec (A with iok := f) = init_sec A
Proof
  `∀xs. instrs_lits (A with iok := f) xs = instrs_lits A xs`
    by (Induct \\ simp[instrs_lits_def] \\ Cases \\ simp[instrs_lits_def])
  \\ `∀bs ls. init_blocks (A with iok := f) ls bs = init_blocks A ls bs`
    by (Induct \\ simp[init_blocks_def] \\ Cases \\ simp[init_blocks_def])
  \\ simp[FUN_EQ_THM] \\ Cases \\ simp[init_sec_def]
QED

Theorem instrs_ok_checked[local]:
  ∀xs pos.
    EVERY (λi. ∀j. i = Asm j ⇒ inst_ok j c) (MAP FST xs) ⇒
    instrs_ok c (checked_assembler c) ffis labs lits pos xs =
    instrs_ok c (asm_assembler c) ffis labs lits pos xs
Proof
  Induct \\ simp[instrs_ok_def, FORALL_PROD] \\ rpt strip_tac
  \\ qmatch_goalsub_rename_tac `instr_code c ffis labs pos (LENGTH bs) (icode_offs a) i`
  \\ `instr_code c ffis labs pos (LENGTH bs) (icode_offs a) i = a ⇒
      (code_ok c (checked_assembler c) a ⇔ code_ok c (asm_assembler c) a) ∧
      (code_lits_ok (checked_assembler c) lits pos a ⇔
       code_lits_ok (asm_assembler c) lits pos a)`
       by (Cases_on `i`
           \\ simp[instr_code_def] \\ disch_then (SUBST1_TAC o SYM)
           \\ fs[code_ok_def, code_lits_ok_def, checked_assembler_def,
                 asm_assembler_def, asm_ok_def])
  \\ first_x_assum drule \\ strip_tac \\ simp[]
  \\ pairarg_tac \\ simp[] \\ metis_tac[]
QED

Theorem blocks_ok_checked[local]:
  ∀bs pos.
    EVERY (λb. case b of Block _ xs _ _ =>
             EVERY (λi. ∀j. i = Asm j ⇒ inst_ok j c) xs) (MAP erase_ablock bs) ⇒
    blocks_ok c (checked_assembler c) ffis labs lits pos bs =
    blocks_ok c (asm_assembler c) ffis labs lits pos bs
Proof
  Induct \\ simp[blocks_ok_def]
  \\ Cases \\ rename1 `ABlock lo xs tt` \\ PairCases_on `tt`
  \\ rename1 `(t,ta,tb,pl)`
  \\ simp[blocks_ok_def, erase_ablock_def] \\ rpt strip_tac
  \\ drule instrs_ok_checked \\ strip_tac \\ simp[]
  \\ `∀p. term_code labs p t = ta ⇒
          (code_ok c (checked_assembler c) ta ⇔ code_ok c (asm_assembler c) ta)`
       by (Cases_on `t` \\ simp[term_code_def] \\ rpt strip_tac \\ rveq
           \\ simp[code_ok_def, checked_assembler_def])
  \\ first_x_assum drule \\ strip_tac \\ simp[]
  \\ rpt (pairarg_tac \\ simp[]) \\ metis_tac[]
QED

Theorem secs_ok_checked[local]:
  ∀ss pos.
    asm_insts_ok c (MAP erase_asec ss) ⇒
    secs_ok c (checked_assembler c) ffis labs lits pos ss =
    secs_ok c (asm_assembler c) ffis labs lits pos ss
Proof
  Induct \\ simp[secs_ok_def, asm_insts_ok_def]
  \\ Cases \\ simp[secs_ok_def, erase_asec_def] \\ rpt strip_tac
  \\ drule blocks_ok_checked \\ strip_tac \\ simp[]
  \\ fs[asm_insts_ok_def]
QED

Theorem assemble_checked:
  asm_insts_ok c code ⇒
  assemble (asm_assembler c) c cfg code =
  assemble (checked_assembler c) c cfg code
Proof
  strip_tac
  \\ `∀clock pos labs ffis.
        remove_labels clock c (asm_assembler c) pos labs ffis code =
        remove_labels clock c (checked_assembler c) pos labs ffis code`
       by (rpt gen_tac \\ simp[remove_labels_def]
           \\ `∀nop. remove_labels_loop clock c (checked_assembler c) nop ffis pos labs
                       (MAP (init_sec (checked_assembler c)) code) =
                     remove_labels_loop clock c (asm_assembler c) nop ffis pos labs
                       (MAP (init_sec (asm_assembler c)) code)`
                by simp[checked_assembler_def, remove_labels_loop_iok, init_sec_iok]
           \\ simp[]
           \\ CASE_TAC \\ simp[] \\ CASE_TAC \\ simp[]
           \\ drule remove_labels_loop_erase
           \\ simp[MAP_MAP_o, combinTheory.o_DEF] \\ strip_tac
           \\ simp[check_aprog_def, secs_ok_checked])
  \\ simp[assemble_def]
QED

Theorem assembler_ok_asm:
  enc_ok c ⇒ assembler_ok c (checked_assembler c)
Proof
  strip_tac
  \\ `∀w. LENGTH (c.encode w) MOD 2 ** c.code_alignment = 0` by fs[enc_ok_def]
  \\ simp[assembler_ok_def, checked_assembler_def, asm_assembler_def, FORALL_PROD]
QED

Theorem set_reg_consts[local,simp]:
  (set_reg r v ds).mem_domain = ds.mem_domain ∧ (set_reg r v ds).be = ds.be ∧
  (set_fp d f ds).mem_domain = ds.mem_domain ∧ (set_fp d f ds).be = ds.be
Proof
  simp[set_reg_def, set_fp_def]
QED

Theorem upd_reg_failed[local,simp]:
  (upd_reg r w (s:'a asm_state)).failed = s.failed ∧
  (upd_fp_reg d f (s:'a asm_state)).failed = s.failed
Proof
  simp[upd_reg_def, upd_fp_reg_def]
QED

Theorem dstate_rel_with_failed[local,simp]:
  dstate_rel p labs ds (t with failed := b) ⇔ dstate_rel p labs ds t
Proof
  simp[dstate_rel_def]
QED

Theorem arith_sem_sim:
  arith_sem a ds = SOME ds' ∧ dstate_rel p labs ds t ∧ ¬(t:'a asm_state).failed ⇒
  ¬(arith_upd a t).failed ∧ dstate_rel p labs ds' (arith_upd a t) ∧
  ds'.mem_domain = ds.mem_domain ∧ ds'.be = ds.be
Proof
  Cases_on `a` \\ strip_tac
  >- (
    qpat_x_assum `arith_sem _ _ = _` mp_tac
    \\ simp[arith_sem_def] \\ IF_CASES_TAC
    >- (
      simp[AllCaseEqs()] \\ strip_tac \\ gvs[]
      \\ imp_res_tac dstate_rel_get_reg
      \\ simp[arith_upd_def, binop_upd_def, read_reg_def, asmSemTheory.reg_imm_def]
      \\ irule dstate_rel_set_reg \\ simp[])
    \\ simp[AllCaseEqs()] \\ strip_tac \\ gvs[]
    \\ imp_res_tac dstate_rel_get_word
    \\ `reg_imm r t = w2` by (
      Cases_on `r` \\ gvs[ri_val_def, asmSemTheory.reg_imm_def, read_reg_def]
      \\ fs[dstate_rel_def] \\ res_tac \\ fs[word_loc_val_def])
    \\ simp[arith_upd_def, read_reg_def]
    \\ Cases_on `b` \\ simp[binop_upd_def, binop_word_def]
    \\ irule dstate_rel_set_reg \\ simp[word_loc_val_def])
  >- (
    qpat_x_assum `arith_sem _ _ = _` mp_tac
    \\ simp[arith_sem_def, AllCaseEqs()] \\ strip_tac \\ gvs[]
    \\ imp_res_tac dstate_rel_get_word
    \\ `reg_imm r t = w2` by (
      Cases_on `r` \\ gvs[ri_val_def, asmSemTheory.reg_imm_def, read_reg_def]
      \\ fs[dstate_rel_def] \\ res_tac \\ fs[word_loc_val_def])
    \\ simp[arith_upd_def, read_reg_def]
    \\ Cases_on `r` \\ gvs[asmSemTheory.reg_imm_def, read_reg_def, asmSemTheory.assert_def]
    \\ irule dstate_rel_set_reg \\ simp[word_loc_val_def])
  \\ gvs[arith_sem_def, AllCaseEqs()]
  \\ imp_res_tac dstate_rel_get_word
  \\ gvs[arith_upd_def, read_reg_def, asmSemTheory.assert_def]
  \\ rpt (irule dstate_rel_set_reg \\ simp[word_loc_val_def])
  \\ fs[]
QED

Theorem fp_sem_sim:
  fp_sem f ds = SOME ds' ∧ dstate_rel p labs ds t ∧ ¬(t:'a asm_state).failed ⇒
  ¬(fp_upd f t).failed ∧ dstate_rel p labs ds' (fp_upd f t) ∧
  ds'.mem_domain = ds.mem_domain ∧ ds'.be = ds.be
Proof
  Cases_on `f` \\ strip_tac
  \\ gvs[fp_sem_def, AllCaseEqs()]
  \\ imp_res_tac dstate_rel_get_fp \\ imp_res_tac dstate_rel_get_word
  \\ gvs[fp_upd_def, read_fp_reg_def, read_reg_def, fpSemTheory.fpfma_def]
  \\ simp[asmSemTheory.assert_def]
  >~ [`bit_field_insert`]
  >- (Cases_on `ODD n` \\ gvs[] \\ irule dstate_rel_set_fp \\ fs[])
  \\ rpt (irule dstate_rel_set_reg \\ simp[word_loc_val_def])
  \\ rpt (irule dstate_rel_set_fp)
  \\ fs[]
QED

Theorem MULT_ADD_LESS_MULT[local]:
  !m n k l j. m < l /\ n < k /\ j <= k ==> m * j + n < l * k:num
Proof
  rpt strip_tac
  \\ `SUC m <= l` by asm_rewrite_tac [GSYM LESS_EQ]
  \\ `m * k + k <= l * k` by asm_simp_tac bool_ss [LE_MULT_RCANCEL,GSYM MULT]
  \\ `m * j <= m * k` by asm_simp_tac bool_ss [LE_MULT_LCANCEL]
  \\ decide_tac
QED

Theorem aligned_IMP_ADD_LESS_dimword[local]:
  aligned k (x:'a word) /\ k <= dimindex (:'a) ==>
    w2n x + (2 ** k - 1) < dimword (:'a)
Proof
  Cases_on `x` \\ fs [aligned_w2n,dimword_def] \\ rw []
  \\ full_simp_tac std_ss [ONCE_REWRITE_RULE [ADD_COMM]LESS_EQ_EXISTS]
  \\ pop_assum (fn th => full_simp_tac std_ss [th])
  \\ full_simp_tac std_ss [MOD_EQ_0_DIVISOR]
  \\ var_eq_tac
  \\ full_simp_tac std_ss [EXP_ADD]
  \\ match_mp_tac MULT_ADD_LESS_MULT \\ fs []
QED

Theorem byte_aligned_add:
  good_dimindex (:'a) ∧ byte_aligned (x:'a word) ∧ i < dimindex(:'a) DIV 8 ⇒
  byte_align (x + n2w i) = x ∧ w2n (x + n2w i) = w2n x + i ∧
  w2n x MOD (dimindex(:'a) DIV 8) = 0
Proof
  strip_tac
  \\ `2 ** LOG2 (dimindex(:'a) DIV 8) = dimindex(:'a) DIV 8 ∧
      LOG2 (dimindex(:'a) DIV 8) ≤ dimindex(:'a) ∧ 0 < dimindex(:'a) DIV 8`
       by (fs[good_dimindex_def] \\ EVAL_TAC)
  \\ fs[byte_aligned_def]
  \\ drule_all aligned_IMP_ADD_LESS_dimword \\ strip_tac
  \\ fs[aligned_w2n]
  \\ qabbrev_tac `d = dimindex(:'a) DIV 8`
  \\ Cases_on `x` \\ fs[word_add_n2w]
  \\ `n + i < dimword(:'a)` by fs[]
  \\ `∃q. n = q * d` by (fs[MOD_EQ_0_DIVISOR] \\ metis_tac[MULT_COMM])
  \\ `(i + q * d) DIV d = q` by (once_rewrite_tac[ADD_COMM] \\ simp[DIV_MULT])
  \\ fs[markerTheory.Abbrev_def] \\ gvs[byte_align_def, align_w2n]
QED

Theorem get_byte_aligned_add:
  good_dimindex (:'a) ∧ byte_aligned (x:'a word) ∧ i < dimindex(:'a) DIV 8 ⇒
  get_byte (x + n2w i) v be =
  w2w (v >>> (if be then 8 * (dimindex(:'a) DIV 8 - 1 - i) else 8 * i))
Proof
  strip_tac \\ drule_all byte_aligned_add \\ strip_tac
  \\ `0 < dimindex(:'a) DIV 8` by fs[good_dimindex_def]
  \\ `(i + w2n x) MOD (dimindex(:'a) DIV 8) = i` by (
    once_rewrite_tac[GSYM MOD_PLUS] \\ simp[])
  \\ simp[get_byte_def, byte_index_def]
QED

Theorem read_mem_word_aligned:
  good_dimindex (:'a) ∧ byte_aligned (x:'a word) ∧
  (∀i. i < dimindex(:'a) DIV 8 ⇒
       x + n2w i ∈ s.mem_domain ∧ s.mem (x + n2w i) = get_byte (x + n2w i) v s.be) ⇒
  read_mem_word (if s.be then x + n2w (dimindex(:'a) DIV 8 - 1) else x)
    (dimindex(:'a) DIV 8) s = (v, s)
Proof
  strip_tac
  \\ `∀i. i < dimindex(:'a) DIV 8 ⇒
          x + n2w i ∈ s.mem_domain ∧
          s.mem (x + n2w i) =
          w2w (v >>> (if s.be then 8 * (dimindex(:'a) DIV 8 - 1 - i) else 8 * i))`
       by metis_tac[get_byte_aligned_add]
  \\ qpat_x_assum `∀i. _ ⇒ _ ∧ _ = get_byte _ _ _` kall_tac
  \\ fs[good_dimindex_def]
  >- (
    pop_assum (fn th => MAP_EVERY (fn i => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC i th)))
                          [`0`,`1`,`2`,`3`])
    \\ Cases_on `s.be` \\ fs[read_mem_word_compute, asmSemTheory.assert_def, read_mem_def]
    \\ srw_tac [wordsLib.WORD_BIT_EQ_ss, boolSimps.CONJ_ss] [])
  \\ pop_assum (fn th => MAP_EVERY (fn i => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC i th)))
                        [`0`,`1`,`2`,`3`,`4`,`5`,`6`,`7`])
  \\ Cases_on `s.be` \\ fs[read_mem_word_compute, asmSemTheory.assert_def, read_mem_def]
  \\ srw_tac [wordsLib.WORD_BIT_EQ_ss, boolSimps.CONJ_ss] []
QED

Theorem byte_align_cases:
  good_dimindex (:'a) ⇒
  ∃i. i < dimindex(:'a) DIV 8 ∧ (a:'a word) = byte_align a + n2w i
Proof
  strip_tac
  \\ `2 ** LOG2 (dimindex(:'a) DIV 8) = dimindex(:'a) DIV 8 ∧ 0 < dimindex(:'a) DIV 8`
       by (fs[good_dimindex_def] \\ EVAL_TAC)
  \\ qexists_tac `w2n a MOD (dimindex(:'a) DIV 8)`
  \\ simp[byte_align_def, align_w2n, word_add_n2w]
  \\ Cases_on `a` \\ fs[]
  \\ `n DIV (dimindex(:'a) DIV 8) * (dimindex(:'a) DIV 8) +
      n MOD (dimindex(:'a) DIV 8) = n` by metis_tac[DIVISION]
  \\ simp[]
QED

Theorem write_mem_word_aligned:
  good_dimindex (:'a) ∧ byte_aligned (x:'a word) ∧
  (∀i. i < dimindex(:'a) DIV 8 ⇒ x + n2w i ∈ s.mem_domain) ⇒
  write_mem_word (if s.be then x + n2w (dimindex(:'a) DIV 8 - 1) else x)
    (dimindex(:'a) DIV 8) w s =
  s with mem := (λa. if byte_align a = x then get_byte a w s.be else s.mem a)
Proof
  strip_tac
  \\ `∀i. i < dimindex(:'a) DIV 8 ⇒
          byte_align (x + n2w i) = x ∧
          get_byte (x + n2w i) w s.be =
          w2w (w >>> (if s.be then 8 * (dimindex(:'a) DIV 8 - 1 - i) else 8 * i))`
       by metis_tac[byte_aligned_add, get_byte_aligned_add]
  \\ `∀a. byte_align a = x ⇒ ∃i. i < dimindex(:'a) DIV 8 ∧ a = x + n2w i`
       by metis_tac[byte_align_cases]
  \\ simp[asm_state_component_equality, FUN_EQ_THM]
  \\ fs[good_dimindex_def]
  >- (
    qpat_assum `dimindex _ = _` (fn th => fs[th] \\ assume_tac th)
    \\ qpat_x_assum `∀i. i < 4 ⇒ x + _ ∈ _` (fn th => MAP_EVERY
      (fn i => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC i th))) [`0`,`1`,`2`,`3`])
    \\ qpat_x_assum `∀i. i < 4 ⇒ byte_align _ = _ ∧ _` (fn th => MAP_EVERY
      (fn i => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC i th))) [`0`,`1`,`2`,`3`])
    \\ Cases_on `s.be` \\ simp[write_mem_word_compute, asmSemTheory.assert_def, upd_mem_def]
    \\ simp[APPLY_UPDATE_THM] \\ gen_tac
    \\ Cases_on `x' = x` \\ fs[dimword_def]
    \\ Cases_on `x' = x + 1w` \\ fs[dimword_def]
    \\ Cases_on `x' = x + 2w` \\ fs[dimword_def]
    \\ Cases_on `x' = x + 3w` \\ fs[dimword_def]
    \\ IF_CASES_TAC \\ simp[]
    \\ first_x_assum drule \\ strip_tac
    \\ `i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3` by decide_tac \\ gvs[])
  \\ qpat_assum `dimindex _ = _` (fn th => fs[th] \\ assume_tac th)
  \\ qpat_x_assum `∀i. i < 8 ⇒ x + _ ∈ _` (fn th => MAP_EVERY
    (fn i => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC i th)))
    [`0`,`1`,`2`,`3`,`4`,`5`,`6`,`7`])
  \\ qpat_x_assum `∀i. i < 8 ⇒ byte_align _ = _ ∧ _` (fn th => MAP_EVERY
    (fn i => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC i th)))
    [`0`,`1`,`2`,`3`,`4`,`5`,`6`,`7`])
  \\ Cases_on `s.be` \\ simp[write_mem_word_compute, asmSemTheory.assert_def, upd_mem_def]
  \\ simp[APPLY_UPDATE_THM] \\ gen_tac
  \\ Cases_on `x' = x` \\ fs[dimword_def]
  \\ Cases_on `x' = x + 1w` \\ fs[dimword_def]
  \\ Cases_on `x' = x + 2w` \\ fs[dimword_def]
  \\ Cases_on `x' = x + 3w` \\ fs[dimword_def]
  \\ Cases_on `x' = x + 4w` \\ fs[dimword_def]
  \\ Cases_on `x' = x + 5w` \\ fs[dimword_def]
  \\ Cases_on `x' = x + 6w` \\ fs[dimword_def]
  \\ Cases_on `x' = x + 7w` \\ fs[dimword_def]
  \\ IF_CASES_TAC \\ simp[]
  \\ first_x_assum drule \\ strip_tac
  \\ `i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7` by decide_tac
  \\ gvs[]
QED

Theorem aligned2_byte_align:
  good_dimindex (:'a) ∧ aligned 2 (x:'a word) ∧ i < 4 ⇒
  byte_align (x + n2w i) = byte_align x ∧ w2n (x + n2w i) = w2n x + i
Proof
  strip_tac
  \\ `2 ≤ dimindex(:'a)` by fs[good_dimindex_def]
  \\ drule_all aligned_IMP_ADD_LESS_dimword \\ strip_tac
  \\ fs[aligned_w2n]
  \\ Cases_on `x` \\ fs[word_add_n2w]
  \\ `n + i < dimword(:'a)` by fs[]
  \\ simp[byte_align_def, align_w2n]
  \\ `(i + n) DIV 4 = n DIV 4 ∧ (i + n) DIV 8 = n DIV 8` by intLib.ARITH_TAC
  \\ fs[good_dimindex_def]
QED

Theorem word_of_bytes_32[local]:
  word_of_bytes be (0w:word32) [b0;b1;b2;b3] =
  if be then w2w b0 << 24 || w2w b1 << 16 || w2w b2 << 8 || w2w b3
  else w2w b0 || w2w b1 << 8 || w2w b2 << 16 || w2w b3 << 24
Proof
  rw[word_of_bytes_def] \\ EVAL_TAC \\ srw_tac [wordsLib.WORD_BIT_EQ_ss] []
QED

Theorem read_mem_word_32:
  good_dimindex (:'a) ∧
  (∀i. i < 4 ⇒ (x:'a word) + n2w i ∈ s.mem_domain ∧ s.mem (x + n2w i) = bs i) ⇒
  read_mem_word (if s.be then x + 3w else x) 4 s =
  (w2w (word_of_bytes s.be (0w:word32) [bs 0; bs 1; bs 2; bs 3]) : 'a word, s)
Proof
  strip_tac
  \\ pop_assum (fn th => MAP_EVERY
       (fn i => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC i th))) [`0`,`1`,`2`,`3`])
  \\ Cases_on `s.be`
  \\ fs[read_mem_word_compute, read_mem_def, asmSemTheory.assert_def,
        word_of_bytes_32]
  \\ fs[good_dimindex_def] \\ srw_tac [wordsLib.WORD_BIT_EQ_ss] []
QED

Theorem write_mem_word_32:
  good_dimindex (:'a) ∧ (∀i. i < 4 ⇒ (x:'a word) + n2w i ∈ s.mem_domain) ⇒
  write_mem_word (if s.be then x + 3w else x) 4 (w:'a word) s =
  s with mem := (λa. if a = x then get_byte (0w:word32) (w2w w) s.be
                     else if a = x + 1w then get_byte (1w:word32) (w2w w) s.be
                     else if a = x + 2w then get_byte (2w:word32) (w2w w) s.be
                     else if a = x + 3w then get_byte (3w:word32) (w2w w) s.be
                     else s.mem a)
Proof
  strip_tac
  \\ pop_assum (fn th => MAP_EVERY
       (fn i => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC i th))) [`0`,`1`,`2`,`3`])
  \\ `4 < dimword(:'a)` by fs[good_dimindex_def, dimword_def]
  \\ `1 MOD dimword(:'a) = 1 ∧ 2 MOD dimword(:'a) = 2 ∧ 3 MOD dimword(:'a) = 3`
       by (rw[] \\ irule LESS_MOD \\ decide_tac)
  \\ simp[asm_state_component_equality, FUN_EQ_THM]
  \\ Cases_on `s.be`
  \\ simp[write_mem_word_compute, asmSemTheory.assert_def, upd_mem_def,
          APPLY_UPDATE_THM]
  \\ rw[] \\ rfs[LESS_MOD]
  \\ fs[get_byte_def, byte_index_def]
  \\ fs[good_dimindex_def] \\ srw_tac [wordsLib.WORD_BIT_EQ_ss] []
QED

Theorem word_eq_add_self[local]:
  ((x:'a word) = x + y ⇔ y = 0w) ∧ (x + y = x ⇔ y = 0w)
Proof
  metis_tac[WORD_ADD_INV_0_EQ]
QED

Theorem mem_sem_sim:
  mem_sem m r a ds = SOME ds' ∧ dstate_rel p labs ds t ∧ good_dimindex (:'a) ∧
  ¬(t:'a asm_state).failed ⇒
  ¬(mem_op m r a t).failed ∧ dstate_rel p labs ds' (mem_op m r a t) ∧
  ds'.mem_domain = ds.mem_domain ∧ ds'.be = ds.be ∧
  (∀y. byte_align y ∉ ds.mem_domain ⇒ (mem_op m r a t).mem y = t.mem y)
Proof
  Cases_on `a` \\ rename1 `Addr b off`
  \\ Cases_on `m` \\ strip_tac
  >- (
    gvs[mem_sem_def, eff_addr_def, AllCaseEqs()]
    \\ imp_res_tac dstate_rel_get_word \\ gvs[]
    \\ qabbrev_tac `x = i2w off + t.regs b`
    \\ `addr (Addr b off) t = x` by simp[addr_def, Abbr`x`, read_reg_def]
    \\ `0 < dimindex(:'a) DIV 8` by fs[good_dimindex_def]
    \\ `byte_align x = x` by (
      drule_then (qspecl_then [`x`,`0`] mp_tac) byte_aligned_add \\ simp[])
    \\ `∃v. word_loc_val p labs (ds.mem x) = SOME v` by (
      fs[dstate_rel_def] \\ first_x_assum (qspec_then `x` mp_tac)
      \\ simp[word_loc_val_byte_def, CaseEq"option"] \\ metis_tac[])
    \\ `∀i. i < dimindex(:'a) DIV 8 ⇒ x + n2w i ∈ t.mem_domain ∧
            t.mem (x + n2w i) = get_byte (x + n2w i) v t.be` by (
      rpt strip_tac \\ drule_all byte_aligned_add \\ strip_tac
      \\ fs[dstate_rel_def] \\ first_x_assum (qspec_then `x + n2w i` mp_tac)
      \\ simp[word_loc_val_byte_def])
    \\ drule_all read_mem_word_aligned \\ strip_tac
    \\ fs[mem_op_def, mem_load_def, GSYM byte_aligned_def]
    \\ simp[asmSemTheory.assert_def]
    \\ conj_tac >- (irule dstate_rel_set_reg \\ simp[])
    \\ simp[upd_reg_def])
  >- (
    gvs[mem_sem_def, eff_addr_def, AllCaseEqs(), mem_load_byte_aux_def]
    \\ imp_res_tac dstate_rel_get_word \\ gvs[]
    \\ qabbrev_tac `x = i2w off + t.regs b`
    \\ `addr (Addr b off) t = x` by simp[addr_def, Abbr`x`, read_reg_def]
    \\ `x ∈ t.mem_domain ∧ t.mem x = get_byte x v t.be` by (
      fs[dstate_rel_def] \\ first_x_assum drule
      \\ simp[word_loc_val_byte_def, word_loc_val_def])
    \\ `ds.be = t.be` by fs[dstate_rel_def]
    \\ fs[mem_op_def, mem_load_def, read_mem_word_compute, asmSemTheory.assert_def,
          read_mem_def, alignmentTheory.aligned_0]
    \\ conj_tac >- (irule dstate_rel_set_reg \\ fs[word_loc_val_def])
    \\ simp[upd_reg_def])
  >- (
    fs[mem_sem_def])
  >- (
    gvs[mem_sem_def, eff_addr_def, AllCaseEqs(), mem_load_32_def]
    \\ imp_res_tac dstate_rel_get_word \\ gvs[]
    \\ qabbrev_tac `x = i2w off + t.regs b`
    \\ rename1 `ds.mem (byte_align x) = Word v`
    \\ `addr (Addr b off) t = x` by simp[addr_def, Abbr`x`, read_reg_def]
    \\ `ds.be = t.be` by fs[dstate_rel_def]
    \\ `∀i. i < 4 ⇒ x + n2w i ∈ t.mem_domain ∧
            t.mem (x + n2w i) = get_byte (x + n2w i) v t.be` by (
      rpt strip_tac \\ drule_all aligned2_byte_align \\ strip_tac
      \\ fs[dstate_rel_def] \\ first_x_assum (qspec_then `x + n2w i` mp_tac)
      \\ simp[word_loc_val_byte_def, word_loc_val_def])
    \\ mp_tac (Q.INST [`bs` |-> `λi. get_byte ((x:'a word) + n2w i) (v:'a word) (t:'a asm_state).be`,
                      `s` |-> `t:'a asm_state`] read_mem_word_32)
    \\ impl_tac >- fs[]
    \\ simp[] \\ strip_tac
    \\ fs[mem_op_def, mem_load_def, asmSemTheory.assert_def]
    \\ conj_tac
    >- (
      irule dstate_rel_set_reg \\ fs[word_loc_val_def])
    \\ simp[upd_reg_def])
  >- (
    gvs[mem_sem_def, eff_addr_def, AllCaseEqs()]
    \\ imp_res_tac dstate_rel_get_word \\ imp_res_tac dstate_rel_get_reg \\ gvs[]
    \\ qabbrev_tac `x = i2w off + t.regs b`
    \\ `addr (Addr b off) t = x` by simp[addr_def, Abbr`x`, read_reg_def]
    \\ `∀i. i < dimindex(:'a) DIV 8 ⇒ x + n2w i ∈ t.mem_domain` by (
      rpt strip_tac \\ drule_all byte_aligned_add \\ strip_tac
      \\ fs[dstate_rel_def] \\ first_x_assum (qspec_then `x + n2w i` mp_tac)
      \\ simp[])
    \\ drule_all write_mem_word_aligned
    \\ disch_then (qspec_then `t.regs r` assume_tac)
    \\ fs[mem_op_def, mem_store_def, read_reg_def, GSYM byte_aligned_def,
          asmSemTheory.assert_def]
    \\ conj_tac
    >- (
      fs[dstate_rel_def, word_loc_val_byte_def, APPLY_UPDATE_THM]
      \\ rpt strip_tac \\ Cases_on `byte_align a = x` \\ fs[]
      \\ `x ≠ byte_align a` by metis_tac[]
      \\ first_x_assum drule \\ fs[])
    \\ rw[] \\ fs[])
  >- (
    gvs[mem_sem_def, eff_addr_def, AllCaseEqs(), mem_store_byte_aux_def]
    \\ imp_res_tac dstate_rel_get_word \\ gvs[]
    \\ qabbrev_tac `x = i2w off + t.regs b`
    \\ `addr (Addr b off) t = x` by simp[addr_def, Abbr`x`, read_reg_def]
    \\ `x ∈ t.mem_domain` by (fs[dstate_rel_def] \\ first_x_assum drule \\ simp[])
    \\ fs[mem_op_def, mem_store_def, write_mem_word_compute, asmSemTheory.assert_def,
          upd_mem_def, read_reg_def]
    \\ simp[alignmentTheory.aligned_0]
    \\ conj_tac
    >- (
      `ds.be = t.be` by fs[dstate_rel_def]
      \\ fs[dstate_rel_def, word_loc_val_byte_def, APPLY_UPDATE_THM]
      \\ rpt strip_tac
      \\ first_assum drule \\ strip_tac
      \\ Cases_on `byte_align x = byte_align a` \\ fs[word_loc_val_def]
      >- (
        Cases_on `x = a` \\ fs[good_dimindex_get_byte_set_byte]
        \\ `get_byte a (set_byte x (w2w (t.regs r)) v' t.be) t.be = get_byte a v' t.be`
             by (irule get_byte_set_byte_diff \\ fs[])
        \\ gvs[word_loc_val_def]
        \\ first_x_assum drule \\ fs[word_loc_val_def])
      \\ `x ≠ a` by metis_tac[] \\ fs[])
    \\ rw[APPLY_UPDATE_THM] \\ fs[])
  >- (
    fs[mem_sem_def])
  \\ gvs[mem_sem_def, eff_addr_def, AllCaseEqs(), mem_store_32_def]
  \\ imp_res_tac dstate_rel_get_word \\ gvs[]
  \\ qabbrev_tac `x = i2w off + t.regs b`
  \\ rename1 `ds.mem (byte_align x) = Word vv`
  \\ `addr (Addr b off) t = x` by simp[addr_def, Abbr`x`, read_reg_def]
  \\ `ds.be = t.be` by fs[dstate_rel_def]
  \\ `∀i. i < 4 ⇒ byte_align (x + n2w i) = byte_align x` by metis_tac[aligned2_byte_align]
  \\ `∀i. i < 4 ⇒ x + n2w i ∈ t.mem_domain` by (
    rpt strip_tac \\ res_tac
    \\ fs[dstate_rel_def] \\ first_x_assum (qspec_then `x + n2w i` mp_tac) \\ simp[])
  \\ drule_all write_mem_word_32 \\ disch_then (qspec_then `t.regs r` assume_tac)
  \\ fs[mem_op_def, mem_store_def, read_reg_def, asmSemTheory.assert_def]
  \\ conj_tac
  >- (
    `dimindex(:'a) = 32 ∨ dimindex(:'a) = 64` by fs[good_dimindex_def]
    \\ pop_assum strip_assume_tac
    \\ qpat_x_assum `∀i. i < 4 ⇒ byte_align _ = _` (fn th => MAP_EVERY
         (fn i => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC i th))) [`1`,`2`,`3`])
    \\ fs[dstate_rel_def, word_loc_val_byte_def, APPLY_UPDATE_THM]
    \\ rpt strip_tac
    \\ first_assum drule \\ strip_tac
    \\ Cases_on `byte_align x = byte_align a` \\ fs[]
    \\ rw[word_loc_val_def]
    \\ fs[get_byte_set_byte_diff, good_dimindex_get_byte_set_byte, dimword_def,
          word_eq_add_self]
    \\ gvs[word_loc_val_def]
    \\ first_x_assum drule \\ fs[word_loc_val_def])
  \\ qpat_x_assum `∀i. i < 4 ⇒ byte_align _ = _` (fn th => MAP_EVERY
       (fn i => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC i th))) [`1`,`2`,`3`])
  \\ rw[] \\ gvs[]
QED

Theorem asm_isem_sim:
  asm_isem i ds = SOME ds' ∧ dstate_rel p labs ds t ∧ good_dimindex (:'a) ∧
  ¬(t:'a asm_state).failed ⇒
  ¬(inst i t).failed ∧ dstate_rel p labs ds' (inst i t) ∧
  ds'.mem_domain = ds.mem_domain ∧ ds'.be = ds.be ∧
  (∀a. byte_align a ∉ ds.mem_domain ⇒ (inst i t).mem a = t.mem a)
Proof
  Cases_on `i` \\ simp[asm_isem_def, inst_def]
  >- (rw[] \\ simp[])
  >- (
    rw[] \\ simp[set_reg_def, upd_reg_def]
    \\ irule (SIMP_RULE (srw_ss()) [set_reg_def, upd_reg_def] dstate_rel_set_reg)
    \\ simp[word_loc_val_def])
  >- (rpt strip_tac \\ drule_all arith_sem_sim \\ simp[])
  >- (rpt strip_tac \\ drule_all mem_sem_sim \\ simp[])
  \\ rpt strip_tac \\ drule_all fp_sem_sim \\ simp[]
QED

Theorem inst_consts[local,simp]:
  (inst i (s:'a asm_state)).be = s.be ∧ (inst i s).lr = s.lr ∧
  (inst i s).align = s.align ∧ (inst i s).mem_domain = s.mem_domain
Proof
  mp_tac (Q.SPECL [`Inst i`,`0w`,`s`] asm_consts |> REWRITE_RULE [asm_def, upd_pc_def])
  \\ simp[]
QED

Theorem dstate_rel_with_pc[local,simp]:
  dstate_rel p labs ds (t with pc := x) ⇔ dstate_rel p labs ds t
Proof
  simp[dstate_rel_def]
QED

Theorem bytes_in_memory_mem_eq:
  ∀bs a. bytes_in_memory a bs m dm ∧
         (∀k. k < LENGTH bs ⇒ m' (a + n2w k) = m (a + n2w k)) ⇒
         bytes_in_memory a bs m' dm
Proof
  Induct \\ simp[bytes_in_memory_def] \\ rpt strip_tac
  >- (first_x_assum (qspec_then `0` mp_tac) \\ simp[])
  \\ first_x_assum irule \\ simp[] \\ rpt strip_tac
  \\ first_x_assum (qspec_then `SUC k` mp_tac) \\ simp[n2w_SUC_add]
QED

Theorem inst_correct_asm:
  inst_correct (:'ffi) tg (λf ms. T) asm_instance (checked_assembler tg.config)
Proof
  rw[inst_correct_def, asm_instance_def, checked_assembler_def,
     asm_assembler_def]
  \\ drule_all asm_isem_sim \\ strip_tac
  \\ qabbrev_tac `nop = mc.target.config.encode (Inst Skip)`
  \\ Q.ISPECL_THEN [`mc`,`t`,`ms`,`ffi`,`Inst i`] mp_tac asm_step_mreach
  \\ impl_tac
  >- (
    fs[asm_def, upd_pc_def]
    \\ qpat_x_assum `bytes_in_memory _ (_ ++ _) _ _` mp_tac
    \\ fs[bytes_in_memory_APPEND])
  \\ qabbrev_tac `t1 = asm (Inst i) (t.pc + n2w (LENGTH (mc.target.config.encode (Inst i)))) t`
  \\ strip_tac
  \\ Q.ISPECL_THEN [`mc`,`m`,`t1`,`ms'`,`ffi`] mp_tac nops_mreach
  \\ impl_tac
  >- (
    fs[Abbr`t1`] \\ simp[asm_def, upd_pc_def]
    \\ conj_tac
    >- (
      irule bytes_in_memory_mem_eq \\ qexists_tac `t.mem`
      \\ conj_tac
      >- (
        rpt strip_tac
        \\ qpat_x_assum `∀a. byte_align a ∉ _ ⇒ _` irule
        \\ qpat_x_assum `∀k. k < _ + _ ⇒ _`
             (qspec_then `LENGTH (mc.target.config.encode (Inst i)) + k` mp_tac)
        \\ fs[GSYM word_add_n2w])
      \\ qpat_x_assum `bytes_in_memory _ (_ ++ _) _ _` mp_tac
      \\ fs[bytes_in_memory_APPEND])
    \\ rpt strip_tac
    \\ qpat_x_assum `∀k. k < _ + _ ⇒ _`
         (qspec_then `LENGTH (mc.target.config.encode (Inst i)) + k` mp_tac)
    \\ fs[GSYM word_add_n2w])
  \\ strip_tac
  \\ qexistsl_tac [`n + m'`, `t1 with pc := t1.pc + n2w (m * LENGTH nop)`, `ms''`]
  \\ `mreach mc ffi ms (n + m') mc ffi ms''` by (irule mreach_trans \\ metis_tac[])
  \\ fs[mreach_def, Abbr`t1`, Abbr`nop`, asm_def, upd_pc_def, GSYM word_add_n2w]
QED

Theorem EVEN_add_AND:
  (1w && p) = 0w ∧ EVEN x ⇒ (1w && (p + n2w x)) = 0w
Proof
  rw[]>>
  `p = n2w(w2n p)` by fs[n2w_w2n]>>
  pop_assum SUBST1_TAC>>
  simp[word_add_n2w]>>
  PURE_REWRITE_TAC [Once WORD_AND_COMM]>>
  PURE_REWRITE_TAC [addressTheory.n2w_and_1]>>
  FULL_SIMP_TAC std_ss [arithmeticTheory.EVEN_MOD2]>>
  `0 < 2n` by fs[]>>
  (qspecl_then [`2`,`x`,`w2n p`] SUBST_ALL_TAC)
    (GSYM arithmeticTheory.MOD_PLUS)>>
  first_x_assum SUBST_ALL_TAC>>
  SIMP_TAC (std_ss++ARITH_ss) []>>
  PURE_REWRITE_TAC [GSYM addressTheory.n2w_and_1]>>
  simp[]
QED

Theorem word_cmp_word_loc_val:
  wordSem$word_cmp cmp x y = SOME b ∧
  word_loc_val p labs x = SOME wx ∧ word_loc_val p labs y = SOME wy ∧
  (∀n q. lab_lookup n 0 labs = SOME q ⇒ EVEN q) ∧ (1w && p) = 0w ⇒
  word_cmp cmp wx wy = b
Proof
  Cases_on `x` \\ Cases_on `y` \\ Cases_on `cmp`
  \\ rw[wordSemTheory.word_cmp_def, asmTheory.word_cmp_def, word_loc_val_def,
        AllCaseEqs()]
  \\ metis_tac[EVEN_add_AND, WORD_AND_COMM]
QED

Theorem asm_cond_lemma:
  asm_cond (cmp,r,ri) ds = SOME b ∧ dstate_rel p labs ds t ∧
  (∀n q. lab_lookup n 0 labs = SOME q ⇒ EVEN q) ∧ (1w && p) = 0w ⇒
  word_cmp cmp (read_reg r t) (reg_imm ri t) = b
Proof
  rw[asm_cond_def, CaseEq"option", PULL_EXISTS]
  \\ fs[dstate_rel_def, get_reg_def]
  \\ `word_loc_val p labs x = SOME (read_reg r t)` by (res_tac \\ fs[read_reg_def])
  \\ `word_loc_val p labs y = SOME (reg_imm ri t)` by (
    Cases_on `ri`
    \\ gvs[ri_val_def, asmSemTheory.reg_imm_def, read_reg_def, word_loc_val_def])
  \\ drule_all word_cmp_word_loc_val \\ simp[]
QED

Theorem cond_correct_asm:
  cond_correct (:'ffi) tg (λf ms. T) asm_instance (checked_assembler tg.config)
Proof
  rw[cond_correct_def] \\ PairCases_on `j`
  \\ fs[asm_instance_def, checked_assembler_def, asm_assembler_def]
  \\ Q.ISPECL_THEN [`mc`,`t`,`ms`,`ffi`,`JumpCmp j0 j1 j2 off`] mp_tac asm_step_mreach
  \\ impl_tac
  >- (fs[asm_def, jump_to_offset_def, upd_pc_def] \\ rw[])
  \\ strip_tac \\ qexistsl_tac [`n`,`ms'`] \\ fs[mreach_def]
  \\ drule asm_cond_lemma \\ disch_then drule \\ simp[]
  \\ impl_tac >- first_assum ACCEPT_TAC
  \\ strip_tac \\ Cases_on `b`
  \\ fs[asm_def, jump_to_offset_def, upd_pc_def]
QED


Theorem semantics_compile:
  mc_conf_ok (mc_conf:('a,'state,'b) machine_config) ∧
  (no_share_mem_inst code ==>
    compiler_oracle_ok coracle c'.labels (LENGTH bytes) asm_conf mc_conf.ffi_names) ∧
  good_code asm_conf c.labels code ∧
  asm_conf = mc_conf.target.config ∧
  c.labels = LN ∧ c.pos = 0 ∧
  compile asm_conf c (code:labLang$prog) = SOME (bytes,c') ∧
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
     {semantics asm_instance
        (make_init mc_conf ffi t m (dm ∩ byte_aligned) (sdm ∩ byte_aligned) ms code
           (compile asm_conf) (mc_conf.target.get_pc ms + n2w (LENGTH bytes))
           cbspace coracle)}
Proof
  strip_tac
  \\ `∀cfg p. asm_insts_ok asm_conf p ⇒
        compile asm_conf cfg p = assemble (checked_assembler asm_conf) asm_conf cfg p`
       by simp[compile_def, compile_lab_def, assemble_checked]
  \\ qpat_x_assum `asm_conf = _` SUBST_ALL_TAC
  \\ `asm_insts_ok mc_conf.target.config code` by fs[good_code_def]
  \\ irule semantics_compile_gen \\ simp[]
  \\ qexistsl_tac [`checked_assembler mc_conf.target.config`,`c`,`c'`,`λf ms. T`]
  \\ simp[inst_correct_asm, cond_correct_asm]
  \\ rpt conj_tac
  >- fs[]
  >- (qpat_x_assum `compile _ _ _ = _` mp_tac \\ simp[])
  >- (
    strip_tac \\ fs[compiler_oracle_ok_def]
    \\ Cases_on `coracle 0` \\ fs[]
    \\ rpt strip_tac
    \\ qpat_x_assum `∀k. _` (qspec_then `k` mp_tac)
    \\ Cases_on `coracle k` \\ simp[good_code_def] \\ fs[])
  \\ fs[mc_conf_ok_def, assembler_ok_asm]
QED
