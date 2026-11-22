(*
  Correctness proof for lab_to_target: simulation of each labLang
  step by the target machine (compile_correct)
*)
Theory lab_to_target_compileProof
Ancestors
  ffi wordSem labSem labProps lab_to_target lab_filterProof asm
  asmSem asmProps targetSem targetProps backendProps mallocSem
  lab_to_target_stateProof lab_to_target_remove_labelsProof
Libs
  preamble BasicProvers

val _ = temp_delsimps ["NORMEQ_CONV"]
val _ = diminish_srw_ss ["ABBREV"]
val _ = temp_remove_rules_for_term"step";

fun say0 pfx s g = (print (pfx ^ ": " ^ s ^ "\n"); ALL_TAC g)

Overload len_no_lab[local] = ``λxs. LENGTH (FILTER ($~ o is_Label) xs)``

val s1 = ``s1:('a,lab_to_target$config,'ffi) labSem$state``;

val case_eq_thms0 = map TypeBase.case_eq_of [``:lab``, ``:'a option``]
val bool_case_eq_thms = map (fn th =>
  let val v = th |> concl |> lhs |> rhs
  in th |> GEN v |> Q.ISPEC`T` |> SIMP_RULE bool_ss [] end) case_eq_thms0

val IMP_IMP2 = METIS_PROVE [] ``a /\ (a /\ b ==> c) ==> ((a ==> b) ==> c)``

val share_mem_state_rel_tac =
  rw[] >>
  gvs[IMP_CONJ_THM, AND_IMP_INTRO] >>
  first_x_assum (drule_all_then strip_assume_tac) >> gvs[]

(** End syntactic stuff **)

Theorem LENGTH_prog_to_bytes:
   ∀code n c labs ffi pos.
   all_enc_ok c labs ffi pos code ⇒
   FOLDL (λpos sec. sec_length (Section_lines sec) pos) n code =
   LENGTH (prog_to_bytes code) + n
Proof
  recInduct prog_to_bytes_ind>>
  fs[all_enc_ok_def,prog_to_bytes_def,sec_length_def]>>rw[]
  >-
    metis_tac[]
  >>
  Cases_on`y`>>simp[sec_length_def,line_bytes_def]>>
  TRY(Cases_on`a`)>>
  fs[line_ok_def,line_length_def]>>
  fs(bool_case_eq_thms) \\ imp_res_tac lab_lookup_IMP \\ rw[] >>
  metis_tac[ADD_ASSOC]
QED

Theorem LENGTH_prog_to_bytes2:
   ∀code n c labs ffi pos.
   all_enc_ok c labs ffi pos code ⇒
   SUM (MAP (SUM o MAP line_length o Section_lines) code) =
   LENGTH (prog_to_bytes code)
Proof
  recInduct prog_to_bytes_ind>>
  fs[all_enc_ok_def,prog_to_bytes_def,sec_length_def]>>rw[]
  >-
    metis_tac[]
  >>
  Cases_on`y`>>simp[sec_length_def,line_bytes_def]>>
  TRY(Cases_on`a`)>>
  fs[line_ok_def,line_length_def]>>
  fs(bool_case_eq_thms) \\ imp_res_tac lab_lookup_IMP \\ rw[]>>
  metis_tac[ADD_ASSOC]
QED

Theorem prog_to_bytes_APPEND:
    prog_to_bytes (c1++c2) = prog_to_bytes c1 ++ prog_to_bytes c2
Proof
  fs[prog_to_bytes_MAP]
QED

Theorem line_ok_line_byte_length:
    line_ok c labs ffi n l ⇒
  LENGTH (line_bytes l) = line_length l
Proof
  Cases_on`l`>>EVAL_TAC>>rw[]
QED

Theorem lines_ok_MAP_line_byte_length:
    ∀ls c labs ffi n.
  lines_ok c labs ffi n ls ⇒
  MAP LENGTH (MAP line_bytes ls) = MAP line_length ls
Proof
  Induct>>rw[lines_ok_def]>> metis_tac[line_ok_line_byte_length]
QED

Theorem all_enc_ok_prog_to_bytes_EVEN:
  ∀code n c labs ffi pos.
   EVEN pos ∧
   all_enc_ok c labs ffi pos code ⇒
   EVEN (LENGTH (prog_to_bytes code))
Proof
  fs[prog_to_bytes_MAP]>>
  Induct>>fs[]>>Cases>>
  fs[all_enc_ok_cons]>>rw[EVEN_ADD]>>
  rfs[]>>
  fs[LENGTH_FLAT]>>
  `MAP line_length l = MAP LENGTH (MAP line_bytes l)` by
    metis_tac[lines_ok_MAP_line_byte_length]>>
  pop_assum SUBST_ALL_TAC >>simp[]>>
  metis_tac[EVEN_ADD]
QED

Theorem loc_to_pc_append[local]:
  ∀l1 l2 c1 c2 conf labs ffis pos.
  EVERY sec_labels_ok (c1++c2) ⇒
  loc_to_pc l1 l2 (c1++c2) =
  case loc_to_pc l1 l2 c1 of
    SOME x => SOME x
  | NONE =>
    case loc_to_pc l1 l2 c2 of
      SOME x => SOME (x + SUM (MAP (len_no_lab o Section_lines) c1))
    | NONE => NONE
Proof
  Induct_on`c1`
  >-
    (fs[loc_to_pc_thm]>>
    rw[]>>every_case_tac>>fs[]>>metis_tac[])
  >>
  simp[Once loc_to_pc_thm,SimpLHS]>>
  simp[Once loc_to_pc_thm,SimpRHS]>>
  rw[]>>
  rpt(TOP_CASE_TAC>>fs[])
QED

Theorem all_enc_ok_append:
   ∀conf labs ffi n c1 c2.
  all_enc_ok conf labs ffi n c1 ∧
  all_enc_ok conf labs ffi (n+LENGTH (prog_to_bytes c1)) c2 ⇒
  all_enc_ok conf labs ffi n (c1++c2)
Proof
  Induct_on`c1`>>fs[prog_to_bytes_def,all_enc_ok_def] >>
  Cases>>rw[]>>
  fs[all_enc_ok_cons]>>
  first_x_assum match_mp_tac>>
  fs[prog_to_bytes_MAP,LENGTH_FLAT]>>
  drule lines_ok_MAP_line_byte_length>>
  rw[]>>
  metis_tac[ADD_COMM]
QED

Theorem extract_labels_loc_to_pc:
    !l1 l2 code.
  EVERY sec_labels_ok code ∧
  MEM (l1,l2) (FLAT (MAP (extract_labels o Section_lines) code)) ==>
  ∃y. loc_to_pc l1 l2 code = SOME y
Proof
  ho_match_mp_tac loc_to_pc_ind>>rw[]>>
  simp[Once loc_to_pc_def]
  >-
    (IF_CASES_TAC>- simp[]>>
    pop_assum (assume_tac o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def])>>
    TOP_CASE_TAC>>fs[]>>
    Cases_on`h`>>fs[]>>
    rw[]>>rfs[markerTheory.Abbrev_def])
  >>
    IF_CASES_TAC>- simp[]>>
    pop_assum (assume_tac o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def])>>
    TOP_CASE_TAC>>fs[]
    >-
      rfs[markerTheory.Abbrev_def]
    >>
    Cases_on`h`>>fs[]>>
    rw[]>>rfs[markerTheory.Abbrev_def]
QED

Theorem all_enc_ok_labs_mono:
    ∀conf labs ffi n c labs2.
  (∀l1 l2 x.
    lab_lookup l1 l2 labs = SOME x ⇒
    lab_lookup l1 l2 labs2 = SOME x) ∧
  all_enc_ok conf labs ffi n c ==>
  all_enc_ok conf labs2 ffi n c
Proof
  ho_match_mp_tac all_enc_ok_ind>>rw[]>>
  fs[all_enc_ok_def]>>
  Cases_on`y`>>fs[line_ok_def]>>
  Cases_on`a`>>fs[line_ok_def]>>
  fs(bool_case_eq_thms) \\ imp_res_tac lab_lookup_IMP \\ rw[]>>
  metis_tac[]
QED

Theorem pos_val_append:
    ∀c1 i pos c2.
  EVERY sec_label_zero c2 ⇒
  pos_val i pos (c1++c2) =
  if i <= (SUM (MAP (len_no_lab o Section_lines) c1)) then
    pos_val i pos c1
  else
     pos_val (i - (SUM (MAP (len_no_lab o Section_lines) c1))) (pos+ (SUM (MAP (SUM o MAP line_length o Section_lines) c1))) c2
Proof
  Induct
  >- (
    fs[pos_val_def]>>rw[]>>
    metis_tac[sec_label_zero_pos_val_0])
  >>
  rw[]
  >-(
    Cases_on`h`>>simp[pos_val_thm,SimpLHS]>>
    simp[pos_val_thm,SimpRHS]>>
    TOP_CASE_TAC>>fs[]
  )>>
    Cases_on`h`>>simp[pos_val_thm,SimpLHS]>>
    fs[]>>
    TOP_CASE_TAC>>fs[]>>
    `sec_pos_val i pos l = NONE` suffices_by fs[]>>
    match_mp_tac sec_pos_val_too_big>>
    fs[]
QED

Theorem sec_pos_val_acc:
    ∀l n i.
  len_no_lab l ≤ i ⇒
  sec_pos_val i n l = NONE
Proof
  Induct>>
  rw[sec_pos_val_def]
QED

Theorem pos_val_acc:
    ∀ls n.
  pos_val (SUM (MAP (len_no_lab o Section_lines) ls)) n ls =
  n+ SUM (MAP (SUM o (MAP line_length) ∘ Section_lines) ls)
Proof
  Induct>>fs[pos_val_thm]>>
  Cases>>rw[pos_val_thm]>>
  TOP_CASE_TAC >> fs[]>>
  qmatch_asmsub_abbrev_tac`sec_pos_val ll _ _`>>
  `sec_pos_val ll n' l = NONE` suffices_by fs[]>>
  match_mp_tac sec_pos_val_acc>>
  fs[Abbr`ll`]
QED

Theorem pos_val_bound:
    ∀i pos code conf labs ffi n.
  all_enc_ok conf labs ffi n code ==>
  pos_val i pos code ≤ pos + LENGTH(prog_to_bytes code)
Proof
  ho_match_mp_tac pos_val_ind>>
  rw[]>>fs[prog_to_bytes_def,pos_val_def,all_enc_ok_def]
  >-
    metis_tac[]
  >>
  IF_CASES_TAC>-
    (Cases_on`y`>>fs[is_Label_def,line_ok_def,line_length_def,line_bytes_def]>>
    rfs[]>>
    metis_tac[])>>
  IF_CASES_TAC>- fs[]>>
  fs[]>>
  metis_tac[]
QED

Theorem sec_loc_to_pc_bound:
    ∀n xs x.
  sec_loc_to_pc n xs = SOME x ⇒
  x ≤ len_no_lab xs
Proof
  ho_match_mp_tac sec_loc_to_pc_ind>>rw[]>>
  pop_assum mp_tac>>
  simp[Once sec_loc_to_pc_def]>>
  every_case_tac>>fs[]>>
  rw[]>>
  res_tac>>fs[]
QED

Theorem loc_to_pc_bound:
    ∀code l1 l2 x.
  EVERY sec_labels_ok code ∧
  loc_to_pc l1 l2 code = SOME x ⇒
  x ≤  SUM (MAP (len_no_lab ∘ Section_lines) code)
Proof
  Induct>>rw[]>>rfs[Once loc_to_pc_thm]>>
  pop_assum mp_tac>>
  TOP_CASE_TAC>>fs[]>>
  TOP_CASE_TAC>>fs[]
  >-(
    TOP_CASE_TAC>>fs[]>>
    rw[]>>res_tac>>fs[]>>
    drule sec_loc_to_pc_bound>>
    fs[])
  >>
    rw[]>>
    res_tac>>fs[]
QED

Theorem find_ffi_names_append[local]:
  ∀l1 l2.
  find_ffi_names (l1++l2) =
  (find_ffi_names l2) ++
  FILTER (λn. ¬ MEM n (find_ffi_names l2)) (find_ffi_names l1)
Proof
  ho_match_mp_tac find_ffi_names_ind>>rw[find_ffi_names_def]>>
  fs[FILTER_EQ_ID]>>
  TOP_CASE_TAC>>fs[]>>
  TOP_CASE_TAC>>fs[]>>
  fs[list_add_if_fresh_thm]>>rw[]>>
  fs[MEM_FILTER,FILTER_APPEND]>>
  fs[]
QED

Theorem all_enc_ok_aligned_pos_val:
  !(mc_conf : ('a, 'b, 'c) machine_config) labs code2 pc ffi_names.
   all_enc_ok mc_conf.target.config labs ffi_names 0 code2 /\
   (has_odd_inst code2 ==> mc_conf.target.config.code_alignment = 0) /\
   encoder_correct mc_conf.target ==>
   aligned mc_conf.target.config.code_alignment (n2w (pos_val pc 0 code2):'a word)
Proof
  metis_tac [MOD_0_aligned,pos_val_MOD_0]
QED

Theorem read_ffi_bytearrays_ffi_interfer[simp]:
  read_ffi_bytearrays (mc with ffi_interfer := ffi) = read_ffi_bytearrays mc
Proof
  rw[FUN_EQ_THM, read_ffi_bytearrays_def, read_ffi_bytearray_def,
     mem_addresses_def]
QED

Theorem read_ffi_bytearray_ffi_interfer[simp]:
  read_ffi_bytearray (mc with ffi_interfer := ffi) = read_ffi_bytearray mc
Proof
  rw[FUN_EQ_THM, read_ffi_bytearray_def, mem_addresses_def]
QED

Theorem read_ffi_bytearray_install_interfer[simp]:
  read_ffi_bytearray (mc with install_interfer := i) = read_ffi_bytearray mc
Proof
  rw[FUN_EQ_THM, read_ffi_bytearray_def, mem_addresses_def]
QED

Theorem read_ffi_bytearrays_install_interfer[simp]:
  read_ffi_bytearrays (mc with install_interfer := i) = read_ffi_bytearrays mc
Proof
  rw[FUN_EQ_THM, read_ffi_bytearrays_def, read_ffi_bytearray_def,
     mem_addresses_def]
QED

Theorem read_ffi_bytearray_malloc_interfer[simp]:
  read_ffi_bytearray (mc with malloc_interfer := i) = read_ffi_bytearray mc
Proof
  rw[FUN_EQ_THM, read_ffi_bytearray_def, mem_addresses_def]
QED

Theorem read_ffi_bytearrays_malloc_interfer[simp]:
  read_ffi_bytearrays (mc with malloc_interfer := i) = read_ffi_bytearrays mc
Proof
  rw[FUN_EQ_THM, read_ffi_bytearrays_def, read_ffi_bytearray_def,
     mem_addresses_def]
QED

Theorem read_ffi_bytearray_malloc_oracle[simp]:
  read_ffi_bytearray (mc with malloc_oracle := i) = read_ffi_bytearray mc
Proof
  rw[FUN_EQ_THM, read_ffi_bytearray_def, mem_addresses_def]
QED

Theorem read_ffi_bytearrays_malloc_oracle[simp]:
  read_ffi_bytearrays (mc with malloc_oracle := i) = read_ffi_bytearrays mc
Proof
  rw[FUN_EQ_THM, read_ffi_bytearrays_def, read_ffi_bytearray_def,
     mem_addresses_def]
QED

Theorem read_ffi_bytearray_free_interfer[simp]:
  read_ffi_bytearray (mc with free_interfer := i) = read_ffi_bytearray mc
Proof
  rw[FUN_EQ_THM, read_ffi_bytearray_def, mem_addresses_def]
QED

Theorem read_ffi_bytearrays_free_interfer[simp]:
  read_ffi_bytearrays (mc with free_interfer := i) = read_ffi_bytearrays mc
Proof
  rw[FUN_EQ_THM, read_ffi_bytearrays_def, read_ffi_bytearray_def,
     mem_addresses_def]
QED

Theorem IMP_ffi_entry_pcs_disjoint_Asm:
!^s1 (mc_conf: ('a,'state,'b) machine_config).
  code_similar s1.code code2 /\
  all_enc_ok mc_conf.target.config labs ffi_names 0 code2 /\
  asm_fetch_aux s1.pc s1.code = SOME (Asm instr _bytes _len) /\
  (!op re a. instr <> ShareMem op re a) /\
  share_mem_domain_code_rel mc_conf p code2 s1.shared_mem_domain /\
  bytes_in_mem (p + n2w (pos_val s1.pc 0 code2)) bytes' t1.mem
    t1.mem_domain s1.mem_domain /\
  pos_val (s1.pc + 1) 0 code2 = LENGTH bytes' + pos_val s1.pc 0 code2 /\
  t1.pc = p + n2w (pos_val s1.pc 0 code2)
  ==>
  ffi_entry_pcs_disjoint (mc_conf: ('a, 'state, 'b) machine_config) t1 (LENGTH bytes')
Proof
  rpt strip_tac >>
  fs[ffi_entry_pcs_disjoint_def, addressTheory.word_arith_lemma1] >>
  drule code_similar_IMP_asm_fetch_aux_line_similar >>
  disch_then $ qspec_then `s1.pc` (assume_tac o
    REWRITE_RULE[OPTREL_def]) >>
  gvs[] >>
  Cases_on `y0` >> gvs[line_similar_def] >>
  gvs[share_mem_domain_code_rel_def] >>
  first_x_assum drule >>
  gvs[addressTheory.word_arith_lemma1, line_length_def] >>
  `LENGTH l = LENGTH bytes'` suffices_by simp[] >>
  drule_all asm_fetch_aux_pos_val_LENGTH_EQ >>
  PURE_REWRITE_TAC[line_bytes_def] >>
  simp[]
QED

Theorem IMP_ffi_entry_pcs_disjoint_LabAsm:
!^s1 (mc_conf: ('a,'state,'b) machine_config).
  code_similar s1.code code2 /\
  all_enc_ok mc_conf.target.config labs ffi_names 0 code2 /\
  asm_fetch_aux s1.pc s1.code = SOME (LabAsm instr _pos _bytes _len) /\
  share_mem_domain_code_rel mc_conf p code2 s1.shared_mem_domain /\
  bytes_in_mem (p + n2w (pos_val s1.pc 0 code2)) bytes' t1.mem
    t1.mem_domain s1.mem_domain /\
  pos_val (s1.pc + 1) 0 code2 = LENGTH bytes' + pos_val s1.pc 0 code2 /\
  t1.pc = p + n2w (pos_val s1.pc 0 code2)
  ==>
  ffi_entry_pcs_disjoint (mc_conf: ('a, 'state, 'b) machine_config) t1 (LENGTH bytes')
Proof
  rpt strip_tac >>
  fs[ffi_entry_pcs_disjoint_def, addressTheory.word_arith_lemma1] >>
  drule code_similar_IMP_asm_fetch_aux_line_similar >>
  disch_then $ qspec_then `s1.pc` (assume_tac o
    REWRITE_RULE[OPTREL_def]) >>
  gvs[] >>
  Cases_on `y0` >> gvs[line_similar_def] >>
  gvs[share_mem_domain_code_rel_def] >>
  first_x_assum drule >>
  gvs[addressTheory.word_arith_lemma1, line_length_def] >>
  `LENGTH l = LENGTH bytes'` suffices_by simp[] >>
  drule_all asm_fetch_aux_pos_val_LENGTH_EQ >>
  PURE_REWRITE_TAC[line_bytes_def] >>
  simp[]
QED

Theorem asm_fetch_SOME_IMP_LESS_num_pcs:
  !pc secs x.
    asm_fetch_aux pc secs = SOME x ==>
    pc < num_pcs secs
Proof
  ho_match_mp_tac asm_fetch_aux_ind >>
  rpt strip_tac >>
  gvs[asm_fetch_aux_def,num_pcs_def] >>
  Cases_on `is_Label y` >>
  gvs[] >>
  Cases_on `pc` >>
  gvs[num_pcs_def]
QED

Theorem GENLIST_asm_fetch_aux_next:
  ~is_Label x ==>
  GENLIST (\i.
    (i,asm_fetch_aux i (Section k (x::xs) md::rest)))
    (n+1) =
  (0,SOME x)::(
    GENLIST (\i.
      (i+1, asm_fetch_aux i (Section k xs md::rest))) n)
Proof
  rpt strip_tac >>
  Induct_on `n` >>
  gvs[GENLIST,asm_fetch_aux_def,GSYM ADD1]
QED

Theorem pos_val_acc_sum:
  !i pos secs x y.
    x + y = pos ==>
    x + pos_val i y secs = pos_val i pos secs
Proof
  ho_match_mp_tac pos_val_ind >>
  rpt strip_tac >>
  gvs[pos_val_def] >>
  Cases_on `is_Label y` >>
  gvs[pos_val_def] >>
  Cases_on `i` >>
  gvs[pos_val_def]
QED

Theorem pos_val_acc_0:
  !i pos secs.
  pos + pos_val i 0 secs = pos_val i pos secs
Proof
  gvs[pos_val_acc_sum]
QED

Theorem FILTER_mmio_pcs_min_index:
  EVERY (\x. ∃op. x = SharedMem op) l ==>
  mmio_pcs_min_index
    (FILTER (λx. ∃s. x = ExtCall s) ffis ++ l) =
  SOME $ LENGTH $
    FILTER (λx. ∃s. x = ExtCall s) ffis
Proof
  rpt strip_tac >>
  qpat_abbrev_tac `P = λx. ∃s. x = ExtCall s` >>
  fs[mmio_pcs_min_index_def] >>
  gvs[some_def] >>
  SELECT_ELIM_TAC >>
  rw[]
  >~ [ `x = LENGTH _`]
  >- (
    spose_not_then assume_tac >>
    Cases_on `x < LENGTH (FILTER P ffis)`>>
    gvs[]
    >- (
      first_x_assum $ qspec_then `x`assume_tac >>
      gvs[EL_APPEND_EQN,EVERY_EL] >>
      qspecl_then [`P`,`P`, `ffis`] assume_tac EVERY_FILTER >>
      gvs[EVERY_EL,Abbr`P`]>>
      first_x_assum $ qspec_then `x`assume_tac >>gvs[]
    ) >>
    `LENGTH (FILTER P ffis) < x` by gvs[] >>
    gvs[] >>
    last_x_assum drule >>
    first_x_assum drule >>
    gvs[EVERY_EL,EL_APPEND_EQN,Abbr`P`] >>
    Cases_on ‘LENGTH l’>>fs[]>>
    last_x_assum $ qspec_then ‘0’ assume_tac>>fs[]
  ) >> (
   qexists_tac `LENGTH $ FILTER P ffis` >>
   gvs[] >>
   rw[] >>
   gvs[EL_APPEND_EQN,EVERY_EL] >>
   qspecl_then [`P`,`P`,`ffis`]
     assume_tac EVERY_FILTER >>
   gvs[EVERY_EL,Abbr`P`]
  )
QED

Theorem pos_val_GE_pc:
!i p code2.
  p <= pos_val i p code2
Proof
  ho_match_mp_tac pos_val_ind >>
  gvs[pos_val_def] >>
  rw[]
QED

Theorem enc_ok_LENGTH_GT_0:
  enc_ok c ==>
  0 < LENGTH (c.encode l)
Proof
  rw[enc_ok_def] >>
  last_x_assum $ qspec_then `l` mp_tac >>
  gvs[NOT_NIL_EQ_LENGTH_NOT_0]
QED

Theorem pos_val_mono:
!i p code2 j p'.
  i < j /\
  j <= num_pcs code2 /\
  all_enc_ok c labs ffis p' code2 /\
  enc_ok c ==>
  pos_val i p code2 < pos_val j p code2
Proof
  ho_match_mp_tac pos_val_ind >>
  rw[] >>
  gvs[pos_val_def,num_pcs_def,all_enc_ok_def]
  >- res_tac >>
  IF_CASES_TAC >>
  gvs[all_enc_ok_def,pos_val_def]
  >- res_tac >>
  IF_CASES_TAC >>
  gvs[pos_val_def]
  >- (
    simp[Once $ GSYM pos_val_acc_0] >>
    Cases_on `y` >>
    gvs[is_Label_def,line_length_def,line_ok_def] >>
    gvs[enc_with_nop_thm] >>
    gvs[ZERO_LESS_ADD] >>
    disj1_tac
    >- (
      irule enc_ok_LENGTH_GT_0 >>
      gvs[]
    ) >>
    gvs[DefnBase.one_line_ify NONE line_ok_def,AllCaseEqs(),
      enc_with_nop_thm,is_Label_def,line_length_def,line_ok_def] >>
    rpt (pop_assum mp_tac) >>
    rpt (TOP_CASE_TAC >> gvs[]) >>
    rpt strip_tac >>
    gvs[enc_with_nop_thm] >>
    gvs[ZERO_LESS_ADD] >>
    disj1_tac >>
    irule enc_ok_LENGTH_GT_0 >>
    simp[]
  ) >>
  res_tac >>
  gvs[]
QED

Theorem pos_val_mono_inv:
!i p code2 j.
  pos_val i p code2 < pos_val j p code2 /\
  i <= num_pcs code2 /\
  all_enc_ok c labs ffis p' code2 /\
  enc_ok c
  ==>
  i < j
Proof
  rpt strip_tac >>
  spose_not_then assume_tac >>
  `j <= i` by decide_tac >>
  Cases_on `j = i`>>
  gvs[] >>
  `j < i` by decide_tac >>
  gvs[] >>
  drule_at_then (Pos $ el 2) drule pos_val_mono >>
  disch_then drule_all >>
  simp[] >>
  qexists `p` >>
  simp[]
QED

Theorem pos_val_inj:
!p code2 j.
  pos_val i p code2 = pos_val j p code2 /\
  i <= num_pcs code2 /\ j <= num_pcs code2 /\
  all_enc_ok c labs ffis p' code2 /\
  enc_ok c ==>
  i = j
Proof
  rpt strip_tac >>
  spose_not_then assume_tac >>
  Cases_on `i < j`
  >- (
    drule_all pos_val_mono >>
    simp[] >>
    qexists `p` >>
    simp[]
  ) >>
  `j < i` by decide_tac >>
  drule_all pos_val_mono >>
  simp[] >>
  qexists `p` >>
  simp[]
QED

Theorem pos_val_num_pcs:
!c labs ffis p' code2.
  all_enc_ok c labs ffis p' code2 ==>
  pos_val (num_pcs code2) p code2 = p + LENGTH (prog_to_bytes code2)
Proof
  ho_match_mp_tac all_enc_ok_ind >>
  rpt strip_tac >>
  gvs[pos_val_def,num_pcs_def,prog_to_bytes_def,all_enc_ok_def,
    line_bytes_def] >>
  qpat_x_assum `line_ok _ _ _ _ _` mp_tac >>
  simp[DefnBase.one_line_ify NONE line_ok_def] >>
  TOP_CASE_TAC >>
  gvs[pos_val_def,num_pcs_def,prog_to_bytes_def,all_enc_ok_def,
    line_bytes_def,line_length_def,line_ok_def] >>
  simp[Once $ GSYM pos_val_acc_0] >>
  fs[Once $ GSYM pos_val_acc_0]
QED

Theorem pos_val_GE_num_pcs:
!pc p code2.
  num_pcs code2 <= pc ==>
  pos_val (num_pcs code2) p code2 = pos_val pc p code2
Proof
  ho_match_mp_tac pos_val_ind >>
  rpt strip_tac >>
  gvs[num_pcs_def,pos_val_def] >>
  Cases_on `y` >>
  gvs[num_pcs_def,pos_val_def]
QED

Theorem pos_val_0_aux:
!c labs ffis p xs pos.
  all_enc_ok c labs ffis p xs ==> (pos_val 0 pos xs = pos)
Proof
  ho_match_mp_tac all_enc_ok_ind >>
  gvs[pos_val_def,all_enc_ok_def] >>
  rpt strip_tac >>
  res_tac >>
  Cases_on `y` >>
  gvs[is_Label_def,line_length_def,line_ok_def,pos_val_def]
QED

Theorem asm_fetch_aux_pos_val_SUC:
!pc p code2 p'.
  all_enc_ok c labs ffi p' code2 /\
  asm_fetch_aux pc (code2: sec list) = SOME line ==>
  LENGTH (line_bytes line) + pos_val pc p code2 = pos_val (pc+1) p code2
Proof
  ho_match_mp_tac pos_val_ind >>
  rpt strip_tac >>
  gvs[asm_fetch_aux_def,pos_val_def,all_enc_ok_def]
  >- res_tac >>
  Cases_on `y` >>
  gvs[is_Label_def,asm_fetch_aux_def,pos_val_def,all_enc_ok_def]
  >- res_tac >>
  Cases_on `pc` >>
  gvs[asm_fetch_aux_def,pos_val_def] >>
  metis_tac[pos_val_0_aux]
QED

Theorem pos_val_asm_fetch_aux_distinct:
  all_enc_ok c labs ffis p' (code2: sec list) /\
  enc_ok c /\
  asm_fetch_aux pc code2 = SOME line /\
  a < LENGTH (line_bytes line) /\
  LENGTH (prog_to_bytes code2) < dimword (:'a) /\
  pc' <> pc ==>
  a + pos_val pc p code2 <> pos_val pc' p code2
Proof
  rpt strip_tac >>
  drule_then (qspec_then `0` assume_tac) pos_val_num_pcs >>
  `p + pos_val pc 0 code2 = pos_val pc p code2` by irule pos_val_acc_0 >>
  `p + pos_val pc' 0 code2 = pos_val pc' p code2` by irule pos_val_acc_0 >>
  gvs[] >>
  drule pos_val_bound >>
  disch_then $ qspecl_then [`pc`, `0`] assume_tac >>
  drule pos_val_bound >>
  disch_then $ qspecl_then [`pc'`, `0`] assume_tac >>
  drule asm_fetch_aux_pos_val_SUC >>
  disch_then imp_res_tac >>
  first_x_assum $ qspec_then `0` assume_tac >>
  gvs[] >>
  drule pos_val_bound >>
  disch_then $ qspecl_then [`pc + 1`, `0`] assume_tac >>
  gvs[] >>
  drule_then assume_tac asm_fetch_SOME_IMP_LESS_num_pcs >>
  drule_then assume_tac LESS_OR >>
  gvs[arithmeticTheory.ADD1] >>
  assume_tac ZERO_LT_dimword >>
  `(a + pos_val pc 0 code2) MOD dimword (:'a) =
    (pos_val pc' 0 code2) MOD dimword (:'a)` by (
      drule_then match_mp_tac $ iffLR ADD_MOD >>
      gvs[] >>
      metis_tac[]
  ) >>
  Cases_on `num_pcs code2 <= pc'`
  >- (
    drule pos_val_GE_num_pcs >>
    disch_then $ qspec_then `0` assume_tac >>
    gvs[]
  ) >>
  `pc' < num_pcs code2` by decide_tac >>
  gvs[] >>
  `pos_val pc p code2 < pos_val pc' p code2` by (
    Cases_on `a` >>
    gvs[] >>
    drule_then (qspecl_then [`p'`,`labs`,`ffis`,`c`] mp_tac) pos_val_inj >>
    gvs[]
  ) >>
  drule pos_val_mono_inv >>
  disch_then imp_res_tac >>
  gvs[] >>
  `pc' < pc + 1` suffices_by gvs[] >>
  `pos_val pc' 0 code2 < pos_val (pc+1) 0 code2` by gvs[] >>
  drule pos_val_mono_inv >>
  disch_then imp_res_tac >>
  gvs[]
QED

Theorem bytes_in_memory_eq_mem:
  !pc bytes.
    (∀a. a ∈ t1.mem_domain ⇒ mc_conf.target.get_byte ms1 a = t1.mem a) /\
    bytes_in_memory pc bytes t1.mem t1.mem_domain ==>
    bytes_in_memory pc bytes (mc_conf.target.get_byte ms1) t1.mem_domain
Proof
  Induct_on `bytes`
  \\ rpt strip_tac
  \\ fs[bytes_in_memory_def]
QED

fun map_first_cj t =
  let
    fun gen_list n =
      case total (cj n) t of
        NONE => []
      | SOME t' => t'::gen_list (n+1)
  in
  MAP_FIRST ho_match_mp_tac $ gen_list 1
end

val enc_is_valid_mapped_access_tac =
    fs[is_valid_mapped_read_def,is_valid_mapped_write_def]
    \\ fs[enc_with_nop_thm]
    \\ rfs[]
    \\ drule_then assume_tac $
        cj 1 $ cj 1 $ PURE_REWRITE_RULE [EQ_IMP_THM] bytes_in_memory_APPEND
    \\ drule_then assume_tac bytes_in_memory_in_domain
    \\ irule bytes_in_memory_change_mem
    \\ qexists `t1.mem`
    \\ simp[]
    \\ imp_res_tac bytes_in_mem_IMP
    \\ fs[bytes_in_memory_APPEND];

fun share_mem_load_compile_correct_tac ffi_name new_t1 nb new_ffi =
  qpat_assum `!i. _ ==> mc_conf.target.get_reg ms1 i = t1.regs i` $
    qspec_then `n''` drule_all
  \\ strip_tac
  \\ fs[call_FFI_def]
  \\ last_x_assum irule
  \\ simp[]
  \\ conj_tac
  >- (rpt gen_tac
      \\ strip_tac
      \\ first_x_assum $ qspecl_then [`ms2`, `t1'`, `k`, `a1`, `a2`] mp_tac
      \\ simp[] )
  \\ conj_tac
  >- (rpt gen_tac
    \\ simp[apply_oracle_def,shift_seq_def]
    \\ fs[IMP_CONJ_THM, AND_IMP_INTRO]
    \\ conj_tac
    \\ strip_tac
    \\ first_x_assum map_first_cj
    \\ fs[]
    \\ qexistsl [`st`, `new_st`]
    \\ simp[]
    \\ irule $ cj 2 RTC_RULES
    \\ qexists new_ffi
    \\ simp[evaluatePropsTheory.call_FFI_rel_def]
    \\ qexists ffi_name
    \\ simp[call_FFI_def, AllCaseEqs()]
    \\ metis_tac[] )
  >- (
    rpt gen_tac
    \\ simp[apply_oracle_def,shift_seq_def]
    \\ conj_tac
    >- (
      rpt gen_tac
      \\ strip_tac
      \\ first_x_assum $ qspecl_then
        [`ms2`,`k+1`,`index'`,`new_bytes`,`t1'`,`bytes'`,`bytes2`,`st`,`new_st`]
        assume_tac
      \\ first_x_assum ho_match_mp_tac
      \\ fs[]
      \\ irule $ cj 2 RTC_RULES
      \\ qexists new_ffi
      \\ simp[evaluatePropsTheory.call_FFI_rel_def]
      \\ qexists ffi_name
      \\ simp[call_FFI_def, AllCaseEqs()]
      \\ metis_tac[] )
    >- (
      simp[apply_oracle_def,shift_seq_def]
      \\ first_x_assum $ qspecl_then
        [`ms1`, `0`,`index`,`v4`, `t1`, nb,`n''`,`c`,`n'`,
          `p + n2w (LENGTH bytes + pos_val s1.pc 0 code2)`,`s1.ffi`,
          new_ffi] mp_tac
      \\ simp[]
      \\ impl_tac
      >- (
        simp[target_state_rel_def]
        \\ drule find_index_LESS_LENGTH
        \\ simp[]
        \\ disch_then kall_tac
        \\ fs[find_index_INDEX_OF, INDEX_OF_eq_SOME] )
      \\ impl_tac
      >- (
        gvs[is_valid_mapped_write_def,is_valid_mapped_read_def,good_dimindex_def]
        \\ gvs[enc_with_nop_thm]
        \\ drule $ cj 1 $ cj 1 $ PURE_REWRITE_RULE [EQ_IMP_THM] bytes_in_memory_APPEND
        \\ strip_tac
        \\ drule_all bytes_in_memory_eq_mem
        \\ simp[]
      )
      \\ rpt strip_tac
      \\ fs[target_state_rel_def]
      \\ first_x_assum $ irule_at (Pat `all_enc_ok`)
      \\ qexists new_t1
      \\ rw[]
      >- (first_x_assum irule >> metis_tac[])
      \\ simp[APPLY_UPDATE_THM]
      \\ IF_CASES_TAC
      \\ fs[word_loc_val_def]
    )
  );

fun share_mem_store_compile_correct_tac ffi_name new_t1 (nb: term frag list) new_ffi =
  let
    val (wnb: term frag list) = `n2w (` @ nb @ `)`
  in
  qpat_assum `!i. _ ==> mc_conf.target.get_reg ms1 i = t1.regs i` $
    qspec_then `n''` drule_all
  \\ rpt strip_tac
  \\ `mc_conf.target.get_reg ms1 n' = t1.regs n'` by (
        qpat_x_assum `!i. _ ==> mc_conf.target.get_reg ms1 i = t1.regs i` $
          qspec_then `n'` irule
        \\ simp[] )
  \\ `(dimindex (:α) DIV 8) MOD 256 = dimindex (:α) DIV 8` by fs[good_dimindex_def]
  \\ gvs[call_FFI_def,LENGTH_APPEND,inc_pc_def,dec_clock_def]
  \\ last_x_assum irule
  \\ simp[]
  \\ conj_tac
  >- (rpt gen_tac
      \\ strip_tac
      \\ first_x_assum $ qspecl_then [`ms2`, `t1'`, `k`, `a1`, `a2`] mp_tac
      \\ simp[] )
  \\ conj_tac
  >- (rpt gen_tac
    \\ simp[apply_oracle_def,shift_seq_def]
    \\ fs[IMP_CONJ_THM, AND_IMP_INTRO]
    \\ conj_tac
    \\ strip_tac
    \\ first_x_assum map_first_cj
    \\ fs[]
    \\ qexistsl [`st`, `new_st`]
    \\ simp[]
    \\ irule $ cj 2 RTC_RULES
    \\ qexists new_ffi
    \\ simp[evaluatePropsTheory.call_FFI_rel_def]
    \\ qexists ffi_name
    \\ simp[call_FFI_def, AllCaseEqs()]
    \\ qexistsl [
      `[` @ wnb @ `]`,
      `w2wlist_le (t1.regs n') (`  @ nb @ `) ++ addr2w8list (c + t1.regs n'')`,
      `v4`, `ffi'`]
    \\ gvs[LENGTH_APPEND] )
  >- (
    rpt gen_tac
    \\ simp[apply_oracle_def,shift_seq_def]
    \\ conj_tac
    >- (
      rpt gen_tac
      \\ strip_tac
      \\ first_x_assum $ qspecl_then
        [`ms2`,`k+1`,`index'`,`new_bytes`,`t1'`,`bytes'`,`bytes2`,`st`,`new_st`]
        assume_tac
      \\ first_x_assum ho_match_mp_tac
      \\ fs[]
      \\ irule $ cj 2 RTC_RULES
      \\ qexists new_ffi
      \\ simp[evaluatePropsTheory.call_FFI_rel_def]
      \\ qexists ffi_name
      \\ simp[call_FFI_def, AllCaseEqs()]
      \\ qexistsl [
        `[` @ wnb @ `]`,
        `w2wlist_le (t1.regs n') (`  @ nb @ `) ++ addr2w8list (c + t1.regs n'')`,
        `v4`, `ffi'`]
      \\ fs[LENGTH_APPEND] )
    >- (
      simp[apply_oracle_def,shift_seq_def]
      \\ first_x_assum $ qspecl_then
        [`ms1`, `0`,`index`,`v4`, `t1`, wnb,`n''`,`c`,`n'`,
          `p + n2w (LENGTH bytes + pos_val s1.pc 0 code2)`,`s1.ffi`,
          new_ffi] mp_tac
      \\ simp[]
      \\ impl_tac
      >- (
        simp[target_state_rel_def]
        \\ drule find_index_LESS_LENGTH
        \\ simp[]
        \\ disch_then kall_tac
        \\ fs[find_index_INDEX_OF, INDEX_OF_eq_SOME] )
      \\ impl_tac
      >- (
        gvs[is_valid_mapped_write_def,is_valid_mapped_read_def,good_dimindex_def]
        \\ gvs[enc_with_nop_thm]
        \\ drule $ cj 1 $ cj 1 $ PURE_REWRITE_RULE [EQ_IMP_THM] bytes_in_memory_APPEND
        \\ strip_tac
        \\ drule_all bytes_in_memory_eq_mem
        \\ simp[]
      )
      \\ rpt strip_tac
      \\ fs[target_state_rel_def]
      \\ first_x_assum $ irule_at (Pat `all_enc_ok`)
      \\ qexists new_t1
      \\ rw[]
      >- (first_x_assum irule >> metis_tac[])
      \\ simp[APPLY_UPDATE_THM]
      \\ IF_CASES_TAC
      \\ fs[word_loc_val_def]
    )
  )
end

Theorem ffi_entry_pcs_NOT_install_OR_halt_pc:
   find_index pc mc_conf.ffi_entry_pcs 0 =
      SOME index /\
   mc_conf.halt_pc <> EL index mc_conf.ffi_entry_pcs /\
   mc_conf.install_pc <> EL index mc_conf.ffi_entry_pcs /\
   mc_conf.malloc_pc <> EL index mc_conf.ffi_entry_pcs /\
   mc_conf.free_pc <> EL index mc_conf.ffi_entry_pcs ==>
   pc <> mc_conf.install_pc /\
   pc <> mc_conf.halt_pc /\
   pc <> mc_conf.malloc_pc /\
   pc <> mc_conf.free_pc
Proof
  rpt strip_tac >>
  gvs[find_index_INDEX_OF,INDEX_OF_eq_SOME]
QED

val share_mem_eval_expand_tac =
  fs[share_mem_op_def,share_mem_load_def,share_mem_store_def,AllCaseEqs(),call_FFI_def]
  \\ simp[Once targetSemTheory.evaluate_def]
  \\ fs[state_rel_def,share_mem_domain_code_rel_def,asm_fetch_def,
    ELIM_UNCURRY,get_memop_info_def]
  \\ drule_all $ GEN_ALL IMP_bytes_in_memory_ShareMem
  \\ strip_tac
  \\ qpat_assum `!pc op re a inst len i. asm_fetch_aux _ _ = SOME _ /\
      mmio_pcs_min_index _ = SOME _ ==> _` drule_all
  \\ strip_tac
  \\ drule find_index_is_MEM
  \\ fs[target_state_rel_def]
  \\ disch_then kall_tac
  \\ fs[share_mem_state_rel_def]
  \\ qpat_assum `!index' i'. mmio_pcs_min_index _ = SOME i' /\ index' < _ /\
      _ ==> _` $ qspec_then `index` drule
  \\ (
    impl_tac >- (drule find_index_LESS_LENGTH >> fs[])
    \\ disch_then assume_tac
    \\ `mc_conf.target.get_pc ms1 <> mc_conf.install_pc /\
        mc_conf.target.get_pc ms1 <> mc_conf.halt_pc /\
        mc_conf.target.get_pc ms1 <> mc_conf.malloc_pc /\
        mc_conf.target.get_pc ms1 <> mc_conf.free_pc` by (
          irule ffi_entry_pcs_NOT_install_OR_halt_pc >> gvs[])
    \\ rfs[get_memop_info_def]
    \\ TOP_CASE_TAC
    \\ fs[labSemTheory.addr_def,AllCaseEqs()]
    \\ rw[GSYM PULL_EXISTS]
    \\ `(dimindex (:'a) DIV 8) MOD 256 <> 1` by (
      rfs[good_dimindex_def] >> fs[])
    \\ fs[asm_ok_def,inst_ok_def,reg_ok_def]
  );

Theorem ffi_name_NOT_Mapped:
  mmio_pcs_min_index ffi_names = SOME i /\ (∃str. s = ExtCall str) ∧
  MEM s ffi_names ==>
  get_ffi_index ffi_names s < i
Proof
  rpt strip_tac >>
  drule_then assume_tac EL_get_ffi_index_MEM >>
  fs[mmio_pcs_min_index_def] >>
  gvs[some_def] >>
  SELECT_ELIM_TAC >>
  conj_tac >- metis_tac[] >>
  rw[] >>
  ntac 3 $ last_x_assum kall_tac >>
  res_tac >>
  Cases_on `get_ffi_index ffi_names s < x'` >>
  gvs[get_ffi_index_def] >>
  drule_then assume_tac find_index_MEM >>
  first_x_assum $ qspec_then `0` assume_tac >>
  rw[] >>
  gvs[backendPropsTheory.the_eqn] >>
  spose_not_then assume_tac>>fs[NOT_LESS]>>
  first_x_assum $ qspec_then `i` assume_tac >>gvs[]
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

Theorem no_share_mem_lemma:
  mmio_pcs_min_index ffi_names = SOME i /\
  asm_fetch_aux pc code = SOME (LabAsm Install c l n) /\
  no_install_or_no_share_mem code ffi_names ==>
  i = LENGTH ffi_names
Proof
  rpt strip_tac >>
  drule mmio_pcs_min_index_is_SOME >>
  rpt strip_tac >>
  gvs[no_install_or_no_share_mem_def,no_install_def,no_share_mem_inst_def,EVERY_EL] >>
  spose_not_then assume_tac>>fs[LESS_OR_EQ]>>
  first_x_assum $ qspec_then `i` assume_tac >>
  first_x_assum $ qspec_then `i` assume_tac >>gvs[]
QED

Theorem asm_fetch_aux_APPEND1:
!pc code.
  pc < num_pcs code ==>
  asm_fetch_aux pc (code ++ sec_list) = asm_fetch_aux pc code
Proof
  ho_match_mp_tac asm_fetch_aux_ind >>
  rpt strip_tac >>
  gvs[num_pcs_def,asm_fetch_aux_def] >>
  Cases_on `y` >>
  gvs[is_Label_def,asm_fetch_aux_def,num_pcs_def]
QED

Theorem pos_val_APPEND1:
!pc code.
  pc < num_pcs code ==>
  pos_val pc 0 (code ++ sec_list) = pos_val pc 0 code
Proof
  Induct_on `code` >>
  gvs[num_pcs_def, pos_val_def] >>
  Induct_on `h` >>
  Induct_on `l` >>
  rw[num_pcs_def, pos_val_def]
  >- metis_tac[pos_val_acc_0]
  >- metis_tac[pos_val_acc_0]
  >- (
    first_x_assum $ qspecl_then [`n`,`m`,`pc-1`] mp_tac >>
    impl_tac
    >- decide_tac >>
    metis_tac[pos_val_acc_0]
  )
QED

Theorem asm_fetch_aux_APPEND2:
!code.
  asm_fetch_aux (pc + num_pcs code) (code ++ sec_list) =
    asm_fetch_aux pc sec_list
Proof
  ho_match_mp_tac num_pcs_ind >>
  rpt strip_tac >>
  gvs[num_pcs_def,asm_fetch_aux_def] >>
  Cases_on `x` >>
  gvs[is_Label_def,num_pcs_def,asm_fetch_def]
QED

Theorem pos_val_APPEND2:
!c labs ffis p code.
  all_enc_ok c labs ffis p code ==>
  pos_val (pc + num_pcs code) 0 (code ++ sec_list) =
    LENGTH (prog_to_bytes code) + pos_val pc 0 sec_list
Proof
  ho_match_mp_tac all_enc_ok_ind >>
  rpt strip_tac >>
  gvs[num_pcs_def,pos_val_def,all_enc_ok_def,prog_to_bytes_def] >>
  Cases_on `y` >>
  gvs[is_Label_def,num_pcs_def,pos_val_def,line_length_def,
    line_ok_def,prog_to_bytes_def,line_bytes_def] >>
  metis_tac[pos_val_acc_0]
QED

Theorem get_shmem_info_MappedRead_or_MappedWrite:
!sec pos ffi_names info new_ffi_names new_info.
  get_shmem_info sec pos ffi_names info =
    (new_ffi_names,new_info) ==>
  ?l. new_ffi_names = ffi_names ++ l /\
    EVERY (\x. ∃op. x = SharedMem op) l
Proof
  ho_match_mp_tac get_shmem_info_ind >>
  rpt strip_tac >>
  gvs[get_shmem_info_def] >>
  Cases_on `m` >>
  gvs[get_memop_info_def]
QED

Theorem no_share_mem_APPEND:
  no_share_mem_inst code /\
  no_share_mem_inst secs ==>
  no_share_mem_inst (code ++ secs)
Proof
  rpt strip_tac >>
  gvs[no_share_mem_inst_def] >>
  rpt strip_tac >>
  Cases_on `p < num_pcs code`
  >- metis_tac[asm_fetch_aux_APPEND1] >>
  `num_pcs code <= p` by decide_tac >>
  drule LESS_EQUAL_ADD >>
  strip_tac >>
  gvs[] >>
  metis_tac[asm_fetch_aux_APPEND2]
QED

Theorem no_install_APPEND_IMP:
  no_install (code ++ secs) ==>
  no_install code /\ no_install secs
Proof
  rw[] >>
  gvs[no_install_def] >>
  rw[] >>
  spose_not_then assume_tac >>
  last_x_assum mp_tac >>
  simp[] >>
  drule_then assume_tac asm_fetch_SOME_IMP_LESS_num_pcs >>
  irule_at (Pos hd) EQ_TRANS >>
  first_x_assum $ irule_at (Pos last) >>
  metis_tac[asm_fetch_aux_APPEND1,asm_fetch_aux_APPEND2]
QED

Theorem code_similar_IMP_both_no_share_mem:
  code_similar code sec_list /\
  no_share_mem_inst code ==>
  no_share_mem_inst sec_list
Proof
  rpt strip_tac >>
  drule code_similar_IMP_asm_fetch_aux_line_similar >>
  gvs[no_share_mem_inst_def,OPTREL_def,line_similar_def] >>
  rw[] >>
  first_x_assum $ qspec_then `p` assume_tac >>
  gvs[DefnBase.one_line_ify NONE line_similar_def] >>
  pop_assum mp_tac >>
  rpt TOP_CASE_TAC >>
  metis_tac[]
QED

Theorem code_similar_IMP_both_no_install_or_no_share_mem:
  code_similar code sec_list /\
  no_install_or_no_share_mem code ffi_names ==>
  no_install_or_no_share_mem sec_list ffi_names
Proof
  rpt strip_tac >>
  drule code_similar_IMP_asm_fetch_aux_line_similar >>
  gvs[OPTREL_def,no_install_or_no_share_mem_def] >>
  rw[]
  >- (
    disj1_tac >>
    gvs[no_share_mem_inst_def] >>
    rw[] >>
    first_x_assum $ qspec_then `p` assume_tac >>
    rw[] >>
    gvs[] >>
    pop_assum mp_tac >>
    simp[DefnBase.one_line_ify NONE line_similar_def] >>
    rpt TOP_CASE_TAC >>
    metis_tac[]
  ) >>
  disj2_tac >>
  gvs[no_install_def] >>
  rw[] >>
  first_x_assum $ qspec_then `p` assume_tac >>
  rw[] >>
  gvs[] >>
  pop_assum mp_tac >>
  simp[DefnBase.one_line_ify NONE line_similar_def] >>
  rpt TOP_CASE_TAC >>
  metis_tac[]
QED

Theorem no_share_mem_IMP_get_shmem_info:
!code p ffi_names shmem_info.
  no_share_mem_inst code ==>
  get_shmem_info code p ffi_names shmem_info = (ffi_names,shmem_info)
Proof
  ho_match_mp_tac get_shmem_info_ind >>
  rw[] >>
  gvs[no_share_mem_inst_def,get_shmem_info_def,asm_fetch_aux_def]
  >- (
    pairarg_tac >>
    fs[] >>
    irule EQ_TRANS >>
    first_x_assum $ irule_at (Pos hd) >>
    simp[] >>
    last_x_assum mp_tac >>
    simp[AllCaseEqs()] >>
    metis_tac[]
  ) >>
  last_x_assum irule >>
  rw[] >>
  strip_tac >>
  last_x_assum mp_tac >>
  simp[AllCaseEqs()] >>
  qexists `p + 1` >>
  simp[]
QED

(* move *)
Theorem Sh_not_Ext:
  (∃s. x = SharedMem s) ⇔ (∀s. x ≠ ExtCall s)
Proof
  Cases_on ‘x’>>gvs[]
QED

Theorem not_Sh_Ext:
  (∀s. x ≠ SharedMem s) ⇔ (∃s. x = ExtCall s)
Proof
  Cases_on ‘x’>>gvs[]
QED

Theorem oracle_tie_shift_gen:
  ∀mc_conf mc2 ms1 s1 ms2 l.
  oracle_tie mc_conf ms1 (s1:('a,'c,'ffi) labSem$state) ∧
  (∀k. find_next_interference mc_conf s1.ffi (k + l) ms1 =
       find_next_interference mc2 s1.ffi k ms2) ∧
  mc2.target = mc_conf.target ∧
  mc2.callee_saved_regs = mc_conf.callee_saved_regs ∧
  mc2.ptr_reg = mc_conf.ptr_reg ⇒
  oracle_tie mc2 ms2 s1
Proof
  rpt gen_tac \\ strip_tac
  \\ `next_interference mc_conf s1.ffi ms1 = next_interference mc2 s1.ffi ms2`
       by (irule next_interference_shift \\ metis_tac[])
  \\ drule constructed_oracles_EQ
  \\ simp[]
  \\ strip_tac
  \\ gvs[oracle_tie_def]
QED

Theorem oracle_tie_install_residues:
  ∀mc_conf mc2 ms1 s1 ms2 l t1 bytes.
  oracle_tie mc_conf ms1 (s1:('a,'c,'ffi) labSem$state) ∧
  (∀k. find_next_interference mc_conf s1.ffi (k + l) ms1 =
       find_next_interference mc2 s1.ffi k ms2) ∧
  mc2.target = mc_conf.target ∧
  mc2.ptr_reg = mc_conf.ptr_reg ∧
  mc2.len_reg = mc_conf.len_reg ∧
  mc2.install_interfer = mc_conf.install_interfer ∧
  read_ffi_bytearray mc2 mc2.ptr_reg mc2.len_reg ms2 = SOME bytes ∧
  mc2.target.get_pc ms2 ∉ mem_addresses mc2 DIFF set mc2.ffi_entry_pcs ∧
  mc2.target.get_pc ms2 ≠ mc2.halt_pc ∧
  mc2.target.get_pc ms2 = mc2.install_pc ⇒
  (λa. get_reg_value (s1.cc_regs 0 a) (t1.regs a) I) =
    (λa. if MEM a mc_conf.callee_saved_regs ∨ a = mc_conf.ptr_reg ∨
            ¬(a < mc_conf.target.config.reg_count) ∨
            MEM a mc_conf.target.config.avoid_regs
         then t1.regs a
         else mc_conf.target.get_reg
                (mc_conf.install_interfer 0 (bytes,ms2)) a) ∧
  (λn. s1.cc_fp_regs 0 n) =
    (λn. mc_conf.target.get_fp_reg
           (mc_conf.install_interfer 0 (bytes,ms2)) n)
Proof
  rpt gen_tac \\ strip_tac
  \\ `next_interference mc_conf s1.ffi ms1 = next_interference mc2 s1.ffi ms2`
       by (irule next_interference_shift \\ metis_tac[])
  \\ sg `next_interference mc2 s1.ffi ms2 =
         SOME (InstallApp bytes ms2 (mc2.install_interfer 0 (bytes,ms2)),
               mc2 with install_interfer := shift_seq 1 mc2.install_interfer,
               s1.ffi)`
  >- (irule next_interference_install \\ simp[])
  \\ `next_interference mc_conf s1.ffi ms1 =
      SOME (InstallApp bytes ms2 (mc_conf.install_interfer 0 (bytes,ms2)),
            mc2 with install_interfer := shift_seq 1 mc_conf.install_interfer,
            s1.ffi)` by gvs[]
  \\ drule_all oracle_tie_install_step
  \\ strip_tac
  \\ conj_tac
  >- (simp[FUN_EQ_THM] \\ rw[] \\ gvs[get_reg_value_def])
  \\ simp[FUN_EQ_THM]
QED

val say = say0 "compile_correct";

(* Malloc and Free helpers *)

Theorem mem_domain_gap_prog[local]:
  mem_addresses (mc_conf:('a,'state,'b) machine_config) = dt ∧
  malloc_rel mc_conf p dl mst arena oracle pr lr ∧
  (∀a. byte_align a ∈ dl ⇒
       a ∈ dt ∧ a ∈ dl ∧ word_loc_val_byte p labs m a be = SOME (tm a)) ∧
  x ∈ dt ∧ x ∉ dl ⇒
  x ∈ mc_conf.prog_addresses
Proof
  rw[malloc_rel_def, mem_addresses_def, malloc_bytes_def]
  \\ imp_res_tac malloc_inv_domain_SUBSET
  \\ gvs[SUBSET_DEF]
  \\ CCONTR_TAC \\ gvs[]
  \\ first_x_assum drule \\ strip_tac
  \\ res_tac
QED

Theorem malloc_rel_malloc_domain_SUBSET[local]:
  malloc_rel mc_conf p dl mst arena oracle pr lr ⇒
  malloc_domain mc_conf.malloc_state ⊆ mc_conf.malloc_arena
Proof
  rw[malloc_rel_def, malloc_inv_def]
  \\ qpat_x_assum `_ = malloc_domain _` (fn th => rewrite_tac[GSYM th])
  \\ simp[SUBSET_DEF]
QED

Theorem state_rel_special_pcs[local]:
  state_rel (mc_conf,code2,labs,p) s1 t1 ms1 ⇒
  mc_conf.halt_pc ∉ t1.mem_domain ∧ mc_conf.install_pc ∉ t1.mem_domain ∧
  mc_conf.malloc_pc ∉ t1.mem_domain ∧ mc_conf.free_pc ∉ t1.mem_domain
Proof
  strip_tac
  \\ `mem_addresses mc_conf = t1.mem_domain ∧
      mc_conf.halt_pc ∉ mc_conf.prog_addresses ∧
      mc_conf.install_pc ∉ mc_conf.prog_addresses ∧
      malloc_rel mc_conf p s1.mem_domain s1.malloc_state s1.malloc_arena
        s1.malloc_oracle s1.ptr_reg s1.link_reg` by fs[state_rel_def]
  \\ qpat_x_assum `state_rel _ _ _ _` kall_tac
  \\ fs[malloc_rel_def]
  \\ `malloc_domain s1.malloc_state ⊆ s1.malloc_arena` by
       (fs[malloc_inv_def]
        \\ qpat_x_assum `_ = malloc_domain _` (fn th => rewrite_tac[GSYM th])
        \\ simp[SUBSET_DEF])
  \\ qpat_x_assum `mem_addresses _ = _` (fn th => rewrite_tac[GSYM th])
  \\ fs[mem_addresses_def, malloc_bytes_def]
  \\ rpt strip_tac \\ fs[SUBSET_DEF] \\ res_tac
  \\ qpat_x_assum `∀b. byte_align b ∈ s1.malloc_arena ⇒ _` drule
  \\ simp[]
QED

Theorem state_rel_malloc_free_pcs[local]:
  state_rel (mc_conf,code2,labs,p) s1 t1 ms1 ⇒
  mc_conf.malloc_pc ≠ mc_conf.halt_pc ∧
  mc_conf.malloc_pc ≠ mc_conf.install_pc ∧
  mc_conf.free_pc ≠ mc_conf.halt_pc ∧
  mc_conf.free_pc ≠ mc_conf.install_pc ∧
  mc_conf.free_pc ≠ mc_conf.malloc_pc
Proof
  strip_tac
  \\ `good_dimindex (:'a) ∧
      p - n2w ffi_offset = mc_conf.halt_pc ∧
      p - n2w (2*ffi_offset) = mc_conf.install_pc ∧
      p - n2w (3*ffi_offset) = mc_conf.malloc_pc ∧
      p - n2w (4*ffi_offset) = mc_conf.free_pc` by
       fs[state_rel_def, malloc_rel_def]
  \\ fs[good_dimindex_def, ffi_offset_def]
  \\ rpt (qpat_x_assum `p + _ = _` (SUBST_ALL_TAC o SYM))
  \\ rw[WORD_EQ_ADD_LCANCEL, WORD_EQ_NEG] \\ fs[dimword_def]
QED

Theorem bytes_in_mem_IMP_prog[local]:
  ∀bs w.
    mem_addresses (mc_conf:('a,'state,'b) machine_config) = dt ∧
    malloc_rel mc_conf p dl mst arena oracle pr lr ∧
    (∀a. byte_align a ∈ dl ⇒
         a ∈ dt ∧ a ∈ dl ∧ word_loc_val_byte p labs m a be = SOME (tm a)) ∧
    bytes_in_mem w bs m' dt dl ⇒
    bytes_in_mem w bs m' mc_conf.prog_addresses dl
Proof
  Induct \\ rw[bytes_in_mem_def]
  \\ metis_tac[mem_domain_gap_prog]
QED

Theorem malloc_ok_target_eq[local]:
  good_dimindex (:'a) ∧ malloc_inv arena (dom ∩ byte_aligned) mst ⇒
  (malloc_ok arena (malloc_domain mst) (a:'a word) n ⇔ malloc_ok arena dom a n)
Proof
  strip_tac
  \\ `malloc_inv arena (malloc_domain mst) mst` by
       (irule malloc_inv_SUBSET \\ simp[]
        \\ qexists_tac `dom ∩ byte_aligned`
        \\ imp_res_tac malloc_inv_domain_SUBSET
        \\ fs[])
  \\ metis_tac[malloc_ok_inv_eq, malloc_ok_INTER_byte_aligned]
QED

Theorem malloc_rel_step[local]:
  malloc_rel mc p dom mst arena oracle pr lr ∧
  mc'.prog_addresses = mc.prog_addresses ∧
  mc'.halt_pc = mc.halt_pc ∧ mc'.install_pc = mc.install_pc ∧
  mc'.malloc_pc = mc.malloc_pc ∧ mc'.free_pc = mc.free_pc ∧
  mc'.ffi_names = mc.ffi_names ∧ mc'.ffi_entry_pcs = mc.ffi_entry_pcs ∧
  mc'.target = mc.target ∧ mc'.callee_saved_regs = mc.callee_saved_regs ∧
  mc'.malloc_arena = arena ∧ mc'.malloc_oracle = oracle' ∧
  mc'.malloc_state = mst' ∧
  (∀k. oracle' k = oracle (k + j)) ∧
  (∀k. mc'.malloc_interfer k = mc.malloc_interfer (k + j)) ∧
  (∀k. mc'.free_interfer k = mc.free_interfer (k + j')) ∧
  malloc_inv arena (dom' ∩ byte_aligned) mst' ∧
  (∃w. w ∈ dom' ∧ ¬byte_aligned w ∧ byte_align w ∉ arena) ⇒
  malloc_rel mc' p dom' mst' arena oracle' pr lr
Proof
  rw[malloc_rel_def]
QED

Theorem bytes_in_mem_mono[local]:
  ∀xs a.
    bytes_in_mem a xs m d k ∧
    (∀x. x ∈ d ∧ x ∉ k ⇒ m' x = m x ∧ x ∈ d' ∧ x ∉ k') ⇒
    bytes_in_mem a xs m' d' k'
Proof
  Induct \\ rw[bytes_in_mem_def]
QED

Theorem state_rel_Malloc_ok[local]:
  state_rel (mc_conf,code2,labs,p) s1 t1 ms1 ∧
  read_reg s1.ptr_reg s1 = Word sz ∧
  read_reg s1.link_reg s1 = Loc n1 n2 ∧
  loc_to_pc n1 n2 s1.code = SOME new_pc ∧
  s1.malloc_oracle 0 = (a,cc) ∧
  malloc_ok s1.malloc_arena s1.mem_domain a (w2n sz) ∧
  (∀r. s1.mf_regs 0 r =
       if MEM r mc_conf.callee_saved_regs ∨
          ¬(r < mc_conf.target.config.reg_count) ∨
          MEM r mc_conf.target.config.avoid_regs
       then NONE else SOME (mc_conf.target.get_reg ms3 r)) ∧
  (∀i. s1.mf_fp_regs 0 i = mc_conf.target.get_fp_reg ms3 i) ∧
  target_state_rel mc_conf.target
    (t1 with
       <|regs := (λr. if MEM r mc_conf.callee_saved_regs ∨
                         r = s1.ptr_reg ∨
                         ¬(r < mc_conf.target.config.reg_count) ∨
                         MEM r mc_conf.target.config.avoid_regs
                      then (if r = s1.ptr_reg then a else t1.regs r)
                      else mc_conf.target.get_reg ms3 r);
         fp_regs := (λn. mc_conf.target.get_fp_reg ms3 n);
         mem := (λb. if byte_align b ∈ malloc_span a (w2n sz)
                     then get_byte b (cc (byte_align b))
                            mc_conf.target.config.big_endian
                     else t1.mem b);
         mem_domain := t1.mem_domain ∪ malloc_bytes {(a,w2n sz)};
         pc := t1.regs s1.link_reg|>) ms3 ⇒
  state_rel
    (mc_conf with <|
       malloc_interfer := shift_seq 1 mc_conf.malloc_interfer;
       malloc_oracle := shift_seq 1 mc_conf.malloc_oracle;
       malloc_state := (a,w2n sz) INSERT mc_conf.malloc_state |>,
     code2,labs,p)
    (s1 with
       <|regs :=
           (λr. get_reg_value (s1.mf_regs 0 r) (read_reg r s1) Word)⦇
             s1.ptr_reg ↦ Word a⦈;
         fp_regs := (λn. s1.mf_fp_regs 0 n);
         mem := (λx. if x ∈ malloc_span a (w2n sz) then Word (cc x)
                     else s1.mem x);
         mem_domain := s1.mem_domain ∪
                       malloc_extent s1.mem_domain (malloc_span a (w2n sz));
         pc := new_pc; mf_regs := shift_seq 1 s1.mf_regs;
         mf_fp_regs := shift_seq 1 s1.mf_fp_regs;
         malloc_oracle := shift_seq 1 s1.malloc_oracle;
         malloc_state := (a,w2n sz) INSERT s1.malloc_state;
         clock := s1.clock − 1|>)
    (t1 with
       <|regs := (λr. if MEM r mc_conf.callee_saved_regs ∨
                         r = s1.ptr_reg ∨
                         ¬(r < mc_conf.target.config.reg_count) ∨
                         MEM r mc_conf.target.config.avoid_regs
                      then (if r = s1.ptr_reg then a else t1.regs r)
                      else mc_conf.target.get_reg ms3 r);
         fp_regs := (λn. mc_conf.target.get_fp_reg ms3 n);
         mem := (λb. if byte_align b ∈ malloc_span a (w2n sz)
                     then get_byte b (cc (byte_align b))
                            mc_conf.target.config.big_endian
                     else t1.mem b);
         mem_domain := t1.mem_domain ∪ malloc_bytes {(a,w2n sz)};
         pc := t1.regs s1.link_reg|>) ms3
Proof
  strip_tac
  \\ `good_dimindex (:'a) ∧
      malloc_rel mc_conf p s1.mem_domain s1.malloc_state s1.malloc_arena
        s1.malloc_oracle s1.ptr_reg s1.link_reg` by fs[state_rel_def]
  \\ `malloc_inv s1.malloc_arena
        ((s1.mem_domain ∪
          malloc_extent s1.mem_domain (malloc_span a (w2n sz))) ∩
         byte_aligned)
        ((a,w2n sz) INSERT s1.malloc_state)` by
       (drule_all malloc_extent_UNION_INTER_byte_aligned
        \\ disch_then (fn th => rewrite_tac[th])
        \\ `malloc_extent (s1.mem_domain ∩ byte_aligned)
              (malloc_span a (w2n sz)) = malloc_span a (w2n sz)` by
             (irule malloc_extent_all_aligned \\ simp[IN_DEF])
        \\ pop_assum (fn th => rewrite_tac[th])
        \\ `malloc_inv s1.malloc_arena (s1.mem_domain ∩ byte_aligned)
              s1.malloc_state` by fs[malloc_rel_def]
        \\ `malloc_ok s1.malloc_arena (s1.mem_domain ∩ byte_aligned) a
              (w2n sz)` by metis_tac[malloc_ok_INTER_byte_aligned]
        \\ drule_all malloc_inv_malloc
        \\ simp[])
  \\ `malloc_extent s1.mem_domain (malloc_span a (w2n sz)) =
      malloc_bytes {(a,w2n sz)}` by
       (fs[malloc_rel_def]
        \\ rw[malloc_extent_def, malloc_bytes_def, malloc_domain_def]
        \\ metis_tac[])
  \\ pop_assum SUBST_ALL_TAC
  \\ `∀x. x ∈ t1.mem_domain ∧ x ∉ s1.mem_domain ⇒
          byte_align x ∉ malloc_span a (w2n sz)` by
       (rpt strip_tac
        \\ `x ∈ mc_conf.prog_addresses` by
             (fs[state_rel_def] \\ drule_all mem_domain_gap_prog \\ simp[])
        \\ fs[malloc_rel_def, malloc_ok_def, SUBSET_DEF]
        \\ metis_tac[])
  \\ fs[state_rel_def, read_ffi_bytearrays_def, read_ffi_bytearray_def,
        mem_addresses_def, share_mem_state_rel_def,
        share_mem_domain_code_rel_def]
  \\ rfs[]
  \\ conj_tac >-
    (qpat_x_assum `_ ∪ malloc_bytes mc_conf.malloc_state = t1.mem_domain`
       (fn th => rewrite_tac[GSYM th])
     \\ simp[EXTENSION, malloc_bytes_def, malloc_domain_def]
     \\ metis_tac[])
  \\ conj_tac >-
    (qpat_x_assum `LENGTH _ = LENGTH _` (assume_tac o GSYM) \\ fs[])
  \\ conj_tac >- first_assum ACCEPT_TAC
  \\ conj_tac >-
    (qpat_x_assum `p + -n2w (2 * ffi_offset) = _` (assume_tac o GSYM)
     \\ fs[] \\ first_assum ACCEPT_TAC)
  \\ conj_tac >- first_assum ACCEPT_TAC
  \\ conj_tac >-
    (rw[APPLY_UPDATE_THM] \\ fs[get_reg_value_def, word_loc_val_def])
  \\ conj_tac >-
    (`∀x:'a word. byte_align (byte_align x) = byte_align x` by
       simp[byte_align_def, alignmentTheory.align_align]
     \\ simp[malloc_bytes_def, malloc_domain_def]
     \\ gen_tac \\ strip_tac
     >- (
       `byte_align a' ∉ malloc_span a (w2n sz)` by
         (fs[malloc_ok_def, IN_DISJOINT] \\ metis_tac[])
       \\ qpat_x_assum `∀a. byte_align a ∈ s1.mem_domain ⇒ _` drule
       \\ fs[word_loc_val_byte_def])
     \\ simp[word_loc_val_byte_def, word_loc_val_def])
  \\ conj_tac >-
    (simp[malloc_bytes_def, malloc_domain_def]
     \\ gen_tac \\ strip_tac
     \\ qpat_x_assum `∀n. n < s1.code_buffer.space_left ⇒ _` drule
     \\ qpat_x_assum `s1.code_buffer.position = _` (fn th => rewrite_tac[th])
     \\ metis_tac[WORD_ADD_COMM])
  \\ conj_tac >-
    (irule bytes_in_mem_mono
     \\ qpat_assum `bytes_in_mem p _ _ _ _` (irule_at Any)
     \\ simp[malloc_bytes_def, malloc_domain_def]
     \\ metis_tac[])
  \\ conj_tac >-
    (irule bytes_in_mem_mono
     \\ qpat_assum `bytes_in_mem (p + _) _ _ _ _` (irule_at Any)
     \\ simp[malloc_bytes_def, malloc_domain_def]
     \\ metis_tac[])
  \\ conj_tac >-
    (qpat_x_assum `∀r. word_loc_val p labs (read_reg r s1) = _`
       (qspec_then `s1.link_reg` mp_tac)
     \\ qpat_x_assum `read_reg s1.link_reg s1 = _` (fn th => rewrite_tac[th])
     \\ qpat_x_assum `∀l1 l2 x2. _` drule
     \\ simp[word_loc_val_def])
  \\ conj_tac >- metis_tac[]
  \\ conj_tac >-
    (qpat_x_assum `LENGTH _ = LENGTH _` (fn th => rewrite_tac[GSYM th])
     \\ qpat_x_assum `mc_conf.shared_addresses = _`
          (fn th => rewrite_tac[GSYM th])
     \\ first_assum ACCEPT_TAC)
  \\ irule malloc_rel_step
  \\ qpat_assum `malloc_rel _ _ _ _ _ _ _ _` (irule_at Any)
  \\ simp[shift_seq_def]
  \\ qpat_x_assum `malloc_rel _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [malloc_rel_def])
  \\ qexistsl_tac [`w`,`0`,`1`]
  \\ fs[]
QED

Theorem state_rel_Malloc_fail[local]:
  state_rel (mc_conf,code2,labs,p) s1 t1 ms1 ∧
  read_reg s1.ptr_reg s1 = Word sz ∧
  read_reg s1.link_reg s1 = Loc n1 n2 ∧
  loc_to_pc n1 n2 s1.code = SOME new_pc ∧
  (∀r. s1.mf_regs 0 r =
       if MEM r mc_conf.callee_saved_regs ∨
          ¬(r < mc_conf.target.config.reg_count) ∨
          MEM r mc_conf.target.config.avoid_regs
       then NONE else SOME (mc_conf.target.get_reg ms3 r)) ∧
  (∀i. s1.mf_fp_regs 0 i = mc_conf.target.get_fp_reg ms3 i) ∧
  target_state_rel mc_conf.target
    (t1 with
       <|regs := (λr. if MEM r mc_conf.callee_saved_regs ∨
                         r = s1.ptr_reg ∨
                         ¬(r < mc_conf.target.config.reg_count) ∨
                         MEM r mc_conf.target.config.avoid_regs
                      then (if r = s1.ptr_reg then 0w else t1.regs r)
                      else mc_conf.target.get_reg ms3 r);
         fp_regs := (λn. mc_conf.target.get_fp_reg ms3 n);
         pc := t1.regs s1.link_reg|>) ms3 ⇒
  state_rel
    (mc_conf with <|
       malloc_interfer := shift_seq 1 mc_conf.malloc_interfer;
       malloc_oracle := shift_seq 1 mc_conf.malloc_oracle;
       malloc_state := mc_conf.malloc_state |>,
     code2,labs,p)
    (s1 with
       <|regs :=
           (λr. get_reg_value (s1.mf_regs 0 r) (read_reg r s1) Word)⦇
             s1.ptr_reg ↦ Word 0w⦈;
         fp_regs := (λn. s1.mf_fp_regs 0 n); pc := new_pc;
         mf_regs := shift_seq 1 s1.mf_regs;
         mf_fp_regs := shift_seq 1 s1.mf_fp_regs;
         malloc_oracle := shift_seq 1 s1.malloc_oracle;
         clock := s1.clock − 1|>)
    (t1 with
       <|regs := (λr. if MEM r mc_conf.callee_saved_regs ∨
                         r = s1.ptr_reg ∨
                         ¬(r < mc_conf.target.config.reg_count) ∨
                         MEM r mc_conf.target.config.avoid_regs
                      then (if r = s1.ptr_reg then 0w else t1.regs r)
                      else mc_conf.target.get_reg ms3 r);
         fp_regs := (λn. mc_conf.target.get_fp_reg ms3 n);
         pc := t1.regs s1.link_reg|>) ms3
Proof
  strip_tac
  \\ `mc_conf with <|malloc_interfer := shift_seq 1 mc_conf.malloc_interfer;
                     malloc_oracle := shift_seq 1 mc_conf.malloc_oracle;
                     malloc_state := mc_conf.malloc_state|> =
      mc_conf with <|malloc_interfer := shift_seq 1 mc_conf.malloc_interfer;
                     malloc_oracle := shift_seq 1 mc_conf.malloc_oracle|>` by
       simp[machine_config_component_equality]
  \\ pop_assum SUBST1_TAC
  \\ fs[state_rel_def, read_ffi_bytearrays_def, read_ffi_bytearray_def,
        mem_addresses_def, share_mem_state_rel_def,
        share_mem_domain_code_rel_def]
  \\ rfs[]
  \\ conj_tac >-
    (qpat_x_assum `LENGTH _ = LENGTH _` (assume_tac o GSYM) \\ fs[])
  \\ conj_tac >- first_assum ACCEPT_TAC
  \\ conj_tac >-
    (qpat_x_assum `p + -n2w (2 * ffi_offset) = _` (assume_tac o GSYM)
     \\ fs[] \\ first_assum ACCEPT_TAC)
  \\ conj_tac >- first_assum ACCEPT_TAC
  \\ conj_tac >-
    (rw[APPLY_UPDATE_THM] \\ fs[get_reg_value_def, word_loc_val_def])
  \\ conj_tac >-
    (rpt strip_tac
     \\ qpat_x_assum `∀a. byte_align a ∈ s1.mem_domain ⇒ _` drule
     \\ fs[])
  \\ conj_tac >-
    (rpt strip_tac
     \\ qpat_x_assum `∀n. n < s1.code_buffer.space_left ⇒ _` drule
     \\ qpat_x_assum `s1.code_buffer.position = _` (fn th => rewrite_tac[th])
     \\ metis_tac[WORD_ADD_COMM])
  \\ conj_tac >-
    (qpat_x_assum `∀r. word_loc_val p labs (read_reg r s1) = _`
       (qspec_then `s1.link_reg` mp_tac)
     \\ qpat_x_assum `read_reg s1.link_reg s1 = _` (fn th => rewrite_tac[th])
     \\ qpat_x_assum `∀l1 l2 x2. _` drule
     \\ simp[word_loc_val_def])
  \\ conj_tac >- metis_tac[]
  \\ conj_tac >-
    (qpat_x_assum `LENGTH _ = LENGTH _` (fn th => rewrite_tac[GSYM th])
     \\ qpat_x_assum `mc_conf.shared_addresses = _`
          (fn th => rewrite_tac[GSYM th])
     \\ first_assum ACCEPT_TAC)
  \\ irule malloc_rel_step
  \\ qpat_assum `malloc_rel _ _ _ _ _ _ _ _` (irule_at Any)
  \\ simp[shift_seq_def]
  \\ qpat_x_assum `malloc_rel _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [malloc_rel_def])
  \\ qexistsl_tac [`w`,`0`,`1`]
  \\ fs[]
QED

Theorem state_rel_Free[local]:
  state_rel (mc_conf,code2,labs,p) s1 t1 ms1 ∧
  read_reg s1.link_reg s1 = Loc n1 n2 ∧
  loc_to_pc n1 n2 s1.code = SOME new_pc ∧
  (a,sz) ∈ s1.malloc_state ∧
  (∀r. s1.mf_regs 0 r =
       if MEM r mc_conf.callee_saved_regs ∨
          ¬(r < mc_conf.target.config.reg_count) ∨
          MEM r mc_conf.target.config.avoid_regs
       then NONE else SOME (mc_conf.target.get_reg ms3 r)) ∧
  (∀i. s1.mf_fp_regs 0 i = mc_conf.target.get_fp_reg ms3 i) ∧
  target_state_rel mc_conf.target
    (t1 with
       <|regs := (λr. if MEM r mc_conf.callee_saved_regs ∨
                         ¬(r < mc_conf.target.config.reg_count) ∨
                         MEM r mc_conf.target.config.avoid_regs
                      then t1.regs r
                      else mc_conf.target.get_reg ms3 r);
         fp_regs := (λn. mc_conf.target.get_fp_reg ms3 n);
         mem_domain := mc_conf.prog_addresses ∪
                       malloc_bytes (s1.malloc_state DELETE (a,sz));
         pc := t1.regs s1.link_reg|>) ms3 ⇒
  state_rel
    (mc_conf with <|
       free_interfer := shift_seq 1 mc_conf.free_interfer;
       malloc_state := mc_conf.malloc_state DELETE (a,sz) |>,
     code2,labs,p)
    (s1 with
       <|regs := (λr. get_reg_value (s1.mf_regs 0 r) (read_reg r s1) Word);
         fp_regs := (λn. s1.mf_fp_regs 0 n);
         mem_domain :=
           s1.mem_domain DIFF malloc_extent s1.mem_domain (malloc_span a sz);
         pc := new_pc; mf_regs := shift_seq 1 s1.mf_regs;
         mf_fp_regs := shift_seq 1 s1.mf_fp_regs;
         malloc_state := s1.malloc_state DELETE (a,sz);
         clock := s1.clock − 1|>)
    (t1 with
       <|regs := (λr. if MEM r mc_conf.callee_saved_regs ∨
                         ¬(r < mc_conf.target.config.reg_count) ∨
                         MEM r mc_conf.target.config.avoid_regs
                      then t1.regs r
                      else mc_conf.target.get_reg ms3 r);
         fp_regs := (λn. mc_conf.target.get_fp_reg ms3 n);
         mem_domain := mc_conf.prog_addresses ∪
                       malloc_bytes (s1.malloc_state DELETE (a,sz));
         pc := t1.regs s1.link_reg|>) ms3
Proof
  strip_tac
  \\ `good_dimindex (:'a) ∧
      malloc_rel mc_conf p s1.mem_domain s1.malloc_state s1.malloc_arena
        s1.malloc_oracle s1.ptr_reg s1.link_reg` by fs[state_rel_def]
  \\ `malloc_span a sz ⊆ s1.malloc_arena` by
       (fs[malloc_rel_def, malloc_inv_def, SUBSET_DEF, EXTENSION,
           IN_malloc_domain]
        \\ metis_tac[])
  \\ `malloc_inv s1.malloc_arena
        ((s1.mem_domain DIFF
          malloc_extent s1.mem_domain (malloc_span a sz)) ∩ byte_aligned)
        (s1.malloc_state DELETE (a,sz))` by
       (rewrite_tac[malloc_extent_DIFF_INTER_byte_aligned]
        \\ `malloc_extent (s1.mem_domain ∩ byte_aligned)
              (malloc_span a sz) = malloc_span a sz` by
             (irule malloc_extent_all_aligned \\ simp[IN_DEF])
        \\ pop_assum (fn th => rewrite_tac[th])
        \\ `malloc_inv s1.malloc_arena (s1.mem_domain ∩ byte_aligned)
              s1.malloc_state` by fs[malloc_rel_def]
        \\ drule_all malloc_inv_free
        \\ simp[])
  \\ `malloc_extent s1.mem_domain (malloc_span a sz) =
      malloc_bytes {(a,sz)}` by
       (fs[malloc_rel_def]
        \\ rw[malloc_extent_def, malloc_bytes_def, malloc_domain_def]
        \\ metis_tac[])
  \\ pop_assum SUBST_ALL_TAC
  \\ `∀x. x ∈ t1.mem_domain ∧ x ∉ s1.mem_domain ⇒
          x ∈ mc_conf.prog_addresses` by
       (rpt strip_tac \\ fs[state_rel_def]
        \\ drule_all mem_domain_gap_prog \\ simp[])
  \\ `∀x. x ∈ mc_conf.prog_addresses ⇒ byte_align x ∉ malloc_span a sz` by
       (fs[malloc_rel_def, SUBSET_DEF] \\ metis_tac[])
  \\ fs[state_rel_def, read_ffi_bytearrays_def, read_ffi_bytearray_def,
        mem_addresses_def, share_mem_state_rel_def,
        share_mem_domain_code_rel_def]
  \\ rfs[]
  \\ conj_tac >- fs[malloc_rel_def]
  \\ conj_tac >-
    (qpat_x_assum `LENGTH _ = LENGTH _` (assume_tac o GSYM) \\ fs[])
  \\ conj_tac >- first_assum ACCEPT_TAC
  \\ conj_tac >-
    (qpat_x_assum `p + -n2w (2 * ffi_offset) = _` (assume_tac o GSYM)
     \\ fs[] \\ first_assum ACCEPT_TAC)
  \\ conj_tac >- first_assum ACCEPT_TAC
  \\ conj_tac >- (rw[] \\ fs[get_reg_value_def, word_loc_val_def])
  \\ conj_tac >-
    (`∀x:'a word. byte_align (byte_align x) = byte_align x` by
       simp[byte_align_def, alignmentTheory.align_align]
     \\ gen_tac \\ strip_tac
     \\ qpat_x_assum `∀a. byte_align a ∈ s1.mem_domain ⇒ _` drule
     \\ strip_tac
     \\ `mc_conf.malloc_state = s1.malloc_state` by fs[malloc_rel_def]
     \\ qpat_x_assum `byte_align a' ∉ malloc_bytes _` mp_tac
     \\ qpat_assum `∀x. byte_align (byte_align x) = _`
          (fn th => simp[th, malloc_bytes_def, malloc_domain_def])
     \\ strip_tac
     \\ qpat_x_assum `word_loc_val_byte _ _ _ _ _ = _` mp_tac
     \\ qpat_assum `s1.be ⇔ t1.be` (fn th => rewrite_tac[th])
     \\ qpat_assum `t1.be ⇔ _` (fn th => rewrite_tac[th])
     \\ disch_then (fn th => rewrite_tac[th])
     \\ qpat_x_assum `_ ∪ malloc_bytes mc_conf.malloc_state = t1.mem_domain`
          (fn th => qpat_x_assum `a' ∈ t1.mem_domain`
                      (mp_tac o REWRITE_RULE [GSYM th]))
     \\ qpat_x_assum `mc_conf.malloc_state = _` (fn th => rewrite_tac[th])
     \\ qpat_x_assum `byte_align a' ∉ malloc_span a sz` mp_tac
     \\ rpt (pop_assum kall_tac)
     \\ simp[malloc_bytes_def, malloc_domain_def, PULL_EXISTS, EXISTS_PROD]
     \\ metis_tac[])
  \\ conj_tac >-
    (gen_tac \\ strip_tac
     \\ qpat_x_assum `∀n. n < s1.code_buffer.space_left ⇒ _` drule
     \\ qpat_x_assum `s1.code_buffer.position = _` (fn th => rewrite_tac[th])
     \\ strip_tac
     \\ `p + n2w (LENGTH (prog_to_bytes code2)) +
         n2w (n + LENGTH s1.code_buffer.buffer) =
         n2w (n + LENGTH s1.code_buffer.buffer) +
         (p + n2w (LENGTH (prog_to_bytes code2)))` by irule WORD_ADD_COMM
     \\ pop_assum (fn th => rewrite_tac[th])
     \\ qpat_x_assum `∀x. x ∈ t1.mem_domain ∧ x ∉ s1.mem_domain ⇒ _`
          drule_all
     \\ strip_tac
     \\ qpat_assum `_ ∉ s1.mem_domain` (fn th => simp[th])
     \\ qpat_assum `_ ∈ mc_conf.prog_addresses` (fn th => simp[th]))
  \\ conj_tac >-
    (irule bytes_in_mem_mono
     \\ qpat_assum `bytes_in_mem p _ _ _ _` (irule_at Any)
     \\ gen_tac \\ strip_tac
     \\ qpat_x_assum `∀x. x ∈ t1.mem_domain ∧ x ∉ s1.mem_domain ⇒ _`
          drule_all
     \\ strip_tac
     \\ qpat_assum `x ∉ s1.mem_domain` (fn th => simp[th])
     \\ qpat_assum `x ∈ mc_conf.prog_addresses` (fn th => simp[th]))
  \\ conj_tac >-
    (irule bytes_in_mem_mono
     \\ qpat_assum `bytes_in_mem (p + _) _ _ _ _` (irule_at Any)
     \\ gen_tac \\ strip_tac
     \\ qpat_x_assum `∀x. x ∈ t1.mem_domain ∧ x ∉ s1.mem_domain ⇒ _`
          drule_all
     \\ strip_tac
     \\ qpat_assum `x ∉ s1.mem_domain` (fn th => simp[th])
     \\ qpat_assum `x ∈ mc_conf.prog_addresses` (fn th => simp[th]))
  \\ conj_tac >-
    (qpat_x_assum `∀r. word_loc_val p labs (read_reg r s1) = _`
       (qspec_then `s1.link_reg` mp_tac)
     \\ qpat_x_assum `read_reg s1.link_reg s1 = _` (fn th => rewrite_tac[th])
     \\ qpat_x_assum `∀l1 l2 x2. _` drule
     \\ simp[word_loc_val_def])
  \\ conj_tac >- metis_tac[]
  \\ conj_tac >-
    (qpat_x_assum `LENGTH _ = LENGTH _` (fn th => rewrite_tac[GSYM th])
     \\ qpat_x_assum `mc_conf.shared_addresses = _`
          (fn th => rewrite_tac[GSYM th])
     \\ first_assum ACCEPT_TAC)
  \\ irule malloc_rel_step
  \\ qpat_assum `malloc_rel _ _ _ _ _ _ _ _` (irule_at Any)
  \\ simp[shift_seq_def]
  \\ qpat_x_assum `malloc_rel _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [malloc_rel_def])
  \\ `byte_align w ∉ malloc_span a sz` by
       (strip_tac \\ fs[SUBSET_DEF] \\ res_tac)
  \\ qexistsl_tac [`w`,`1`,`0`]
  \\ fs[malloc_bytes_def, malloc_domain_def]
QED

Theorem compile_correct:
  !^s1 res (mc_conf: ('a,'state,'b) machine_config) s2 code2 labs t1 ms1.
     oracle_tie mc_conf ms1 s1 /\
     (evaluate s1 = (res,s2)) /\ (res <> Error) /\
     encoder_correct mc_conf.target /\
     state_rel (mc_conf,code2,labs,p) s1 t1 ms1 ==>
     ?k t2 ms2.
       (evaluate mc_conf s1.ffi (s1.clock + k) ms1 =
          (res,
           ms2,s2.ffi))
Proof
  HO_MATCH_MP_TAC labSemTheory.evaluate_ind \\ NTAC 2 STRIP_TAC
  \\ ONCE_REWRITE_TAC [labSemTheory.evaluate_def]
  \\ Cases_on `s1.clock = 0` \\ full_simp_tac(srw_ss())[]
  \\ REPEAT (Q.PAT_X_ASSUM `T` (K ALL_TAC)) \\ REPEAT STRIP_TAC
  THEN1 (Q.EXISTS_TAC `0` \\ full_simp_tac(srw_ss())[Once targetSemTheory.evaluate_def]
         \\ metis_tac [])
  \\ Cases_on `asm_fetch s1` \\ full_simp_tac(srw_ss())[]
  \\ Cases_on `x` \\ full_simp_tac(srw_ss())[] \\ Cases_on `a` \\ full_simp_tac(srw_ss())[]
  \\ REPEAT (Q.PAT_X_ASSUM `T` (K ALL_TAC)) \\ full_simp_tac(srw_ss())[LET_DEF]
  THEN1 suspend "Asm"
  THEN1 suspend "ShareMemOp"
  THEN1 suspend "Jump"
  THEN1 suspend "JumpCmp"
  THEN1 suspend "Call"
  THEN1 suspend "LocValue"
  THEN1 suspend "CallFFI"
  THEN1 suspend "Install"
  THEN1 suspend "Halt"
  THEN1 suspend "Malloc"
  THEN1 suspend "Free"
QED

Resume compile_correct[Asm]:
  fs[case_eq_thms]>>rw[]
  THEN1 (* Asm Inst *) (
     say "Asm Inst"
     \\ qmatch_assum_rename_tac `asm_fetch s1 = SOME (Asm (Asmi(Inst i)) bytes len)`
     \\ qabbrev_tac `ffi_names = TAKE (THE (mmio_pcs_min_index mc_conf.ffi_names)) mc_conf.ffi_names`
     \\ mp_tac IMP_bytes_in_memory_Inst
     \\ full_simp_tac(srw_ss())[]
     \\ impl_tac
     THEN1 (full_simp_tac(srw_ss())[state_rel_def])
     \\ rpt strip_tac \\ pop_assum mp_tac \\ pop_assum mp_tac
     \\ qpat_abbrev_tac `jj = asm$Inst i` \\ rpt strip_tac
     \\ (Q.ISPECL_THEN [`mc_conf`,`t1`,`ms1`,`s1.ffi`,`jj`]MP_TAC
          asm_step_IMP_evaluate_step_nop) \\ full_simp_tac(srw_ss())[]
     \\ disch_then (mp_tac o Q.SPEC `bytes'`)
     \\ impl_tac>-
      (imp_res_tac Inst_lemma \\ pop_assum (K all_tac)
       \\ full_simp_tac(srw_ss())[state_rel_def,asm_def,LET_DEF] \\ unabbrev_all_tac \\ full_simp_tac(srw_ss())[]
       \\ full_simp_tac(srw_ss())[asm_step_nop_def,asm_def,LET_DEF]
       \\ full_simp_tac(srw_ss())[asm_def,upd_pc_def,upd_reg_def]
       \\ conj_tac
       >- (fs[asm_fetch_def] >>
        `!op re a. Asmi (Inst i) <> ShareMem op re a` by simp[] >>
        drule_all $ GEN_ALL IMP_ffi_entry_pcs_disjoint_Asm >>
        simp[])
       \\ qpat_x_assum `bytes_in_mem ww bytes' t1.mem
             t1.mem_domain s1.mem_domain` mp_tac
       \\ match_mp_tac bytes_in_mem_IMP_memory \\ full_simp_tac(srw_ss())[])
     \\ rpt strip_tac \\ full_simp_tac(srw_ss())[]
     \\ rfs[] \\ fs[]
     \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`mc_conf`,
          `code2`,`labs`,
          `(asm jj (t1.pc + n2w (LENGTH (bytes':word8 list))) t1)`,`ms2`])
     \\ impl_tac THEN1
      (conj_tac
       >- (irule oracle_tie_step
           \\ qpat_assum `oracle_tie _ _ _` (irule_at Any)
           \\ simp[labSemTheory.inc_pc_def,labSemTheory.dec_clock_def,
                   labSemTheory.upd_pc_def,asm_inst_consts]
           \\ metis_tac[])
       \\ unabbrev_all_tac \\ rpt strip_tac \\ full_simp_tac(srw_ss())[asm_def]
       \\ full_simp_tac(srw_ss())[GSYM PULL_FORALL]
       \\ drule_then (qspecl_then [`t1`,`p`,`ms2`,`ms1`,`mc_conf`,`labs`,`code2`,`bytes'`] mp_tac)
            Inst_lemma
       \\ fs[])
     \\ rpt strip_tac \\ full_simp_tac(srw_ss())[inc_pc_def,dec_clock_def,labSemTheory.upd_reg_def]
     \\ FIRST_X_ASSUM (Q.SPEC_THEN `s1.clock - 1 + k` mp_tac)
     \\ rpt strip_tac
     \\ Q.EXISTS_TAC `k + l - 1` \\ full_simp_tac(srw_ss())[]
     \\ `^s1.clock - 1 + k + l = ^s1.clock + (k + l - 1)` by decide_tac
     \\ fs[asm_inst_consts])
  THEN1 (* Asm JumpReg *) (
    say "Asm JumpReg"
    \\ qmatch_assum_rename_tac `read_reg r1 s1 = Loc l1 l2`
    \\ Cases_on `loc_to_pc l1 l2 s1.code` \\ full_simp_tac(srw_ss())[]
    \\ (Q.ISPECL_THEN [`mc_conf`,`t1`,`ms1`, `s1.ffi`, `JumpReg r1`]MP_TAC
         asm_step_IMP_evaluate_step_find_next) \\ full_simp_tac(srw_ss())[]
    \\ impl_tac >-
     (full_simp_tac(srw_ss())[state_rel_def,asm_def,LET_DEF]
      \\ conj_tac
      >- (fs[asm_fetch_def]
        \\ drule_all $ GEN_ALL IMP_bytes_in_memory
        \\ strip_tac
        \\ fs[]
        \\ `!op re a. Asmi (JumpReg r1) <> ShareMem op re a` by simp[]
        \\ drule_all $ GEN_ALL IMP_ffi_entry_pcs_disjoint_Asm
        \\ `LENGTH ((mc_conf.target.config.encode (JumpReg r1))) <=
          LENGTH (line_bytes j)`
          suffices_by metis_tac[ffi_entry_pcs_disjoint_LENGTH_shorter]
        \\ Cases_on `j`
        \\ fs[line_similar_def,line_ok_def]
        \\ fs[enc_with_nop_thm,line_length_def]
        \\ Cases_on `a` >> fs[]
        \\ metis_tac[LENGTH_APPEND,LESS_EQ_ADD])
      \\ full_simp_tac(srw_ss())[asm_step_def,asm_def,LET_DEF]
      \\ imp_res_tac bytes_in_mem_IMP
      \\ full_simp_tac(srw_ss())[IMP_bytes_in_memory_JumpReg,asmSemTheory.upd_pc_def,
             asmSemTheory.assert_def]
      \\ imp_res_tac IMP_bytes_in_memory_JumpReg \\ full_simp_tac(srw_ss())[]
      \\ full_simp_tac(srw_ss())[asmSemTheory.read_reg_def]
      \\ full_simp_tac(srw_ss())[shift_seq_def]
      \\ FIRST_X_ASSUM (kall_tac o Q.SPEC `r1:num`)
      \\ qpat_x_assum `!n. n<s1.code_buffer.space_left ==> _` kall_tac
      \\ qpat_x_assum `!r. word_loc_val _ _ (read_reg r _) = _` (MP_TAC o Q.SPEC `r1:num`)
      \\ strip_tac \\ rev_full_simp_tac(srw_ss())[]
      \\ full_simp_tac(srw_ss())[word_loc_val_def]
      \\ Cases_on `lab_lookup l1 l2 labs` \\ full_simp_tac(srw_ss())[]
      \\ Q.PAT_X_ASSUM `xx = t1.regs r1` (fn th => full_simp_tac(srw_ss())[GSYM th])
      \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`l1`,`l2`]) \\ full_simp_tac(srw_ss())[] \\ srw_tac[][]
      \\ (alignmentTheory.aligned_add_sub_cor
          |> SPEC_ALL |> UNDISCH |> CONJUNCT1 |> DISCH_ALL |> irule)
      \\ conj_tac >- fs[alignmentTheory.aligned_bitwise_and]
      \\ simp[aligned_w2n]
      \\ qmatch_goalsub_abbrev_tac`pv MOD dw MOD _`
      \\ `pv MOD dw = pv` by (
        simp[Abbr`pv`,Abbr`dw`]
        \\ irule LESS_EQ_LESS_TRANS
        \\ qexists_tac`LENGTH (prog_to_bytes code2)`
        \\ simp[]
        \\ drule pos_val_bound
        \\ disch_then(qspec_then`0`mp_tac o CONV_RULE SWAP_FORALL_CONV)
        \\ simp[] )
      \\ simp[]
      \\ qunabbrev_tac`pv`
      \\ qabbrev_tac `ffi_names = TAKE (THE (mmio_pcs_min_index mc_conf.ffi_names)) mc_conf.ffi_names`
      \\ match_mp_tac pos_val_MOD_0 \\ gvs[]
      \\ metis_tac[has_odd_inst_alignment] )
    \\ rpt strip_tac
    \\ rfs[] \\ fs[] \\ rfs[]
    \\ FIRST_X_ASSUM (qspecl_then [`mc_conf`,
         `code2`,`labs`,`(asm (JumpReg r1)
            (t1.pc + n2w (LENGTH (mc_conf.target.config.encode (JumpReg r1)))) t1)`,`ms2`] mp_tac)
    \\ impl_tac >-
     (conj_tac
       >- (irule oracle_tie_step
           \\ qpat_assum `oracle_tie _ _ _` (irule_at Any)
           \\ simp[labSemTheory.upd_pc_def,labSemTheory.dec_clock_def]
           \\ metis_tac[])
      \\ full_simp_tac(srw_ss())[state_rel_def,asm_def,LET_DEF] \\ rev_full_simp_tac(srw_ss())[]
      \\ full_simp_tac(srw_ss())[asmSemTheory.upd_pc_def,asmSemTheory.assert_def,
             asmSemTheory.read_reg_def,dec_clock_def,labSemTheory.upd_pc_def,
             labSemTheory.assert_def]
      \\ full_simp_tac(srw_ss())[shift_seq_def]
      \\ FIRST_X_ASSUM (K ALL_TAC o Q.SPEC `r1:num`)
      \\ FIRST_X_ASSUM (K ALL_TAC o Q.SPEC `r1:num`)
      \\ FIRST_X_ASSUM (K ALL_TAC o Q.SPEC `r1:num`)
      \\ FIRST_X_ASSUM (MP_TAC o Q.SPEC `r1:num`)
      \\ strip_tac \\ rev_full_simp_tac(srw_ss())[]
      \\ full_simp_tac(srw_ss())[word_loc_val_def]
      \\ Cases_on `lab_lookup l1 l2 labs` \\ full_simp_tac(srw_ss())[]
      \\ Q.PAT_X_ASSUM `xx = t1.regs r1` (fn th => full_simp_tac(srw_ss())[GSYM th])
      \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`l1`,`l2`]) \\ full_simp_tac(srw_ss())[] \\ srw_tac[][]
      \\ RES_TAC \\ full_simp_tac(srw_ss())[] \\ rpt strip_tac \\ res_tac \\ srw_tac[][]
      >- ((alignmentTheory.aligned_add_sub_cor
          |> SPEC_ALL |> UNDISCH |> CONJUNCT1 |> DISCH_ALL |> irule)
        \\ conj_tac >- fs[alignmentTheory.aligned_bitwise_and]
        \\ simp[aligned_w2n]
        \\ qmatch_goalsub_abbrev_tac`pv MOD dw MOD _`
        \\ `pv MOD dw = pv` by (
          simp[Abbr`pv`,Abbr`dw`]
          \\ irule LESS_EQ_LESS_TRANS
          \\ qexists_tac`LENGTH (prog_to_bytes code2)`
          \\ simp[]
          \\ drule pos_val_bound
          \\ disch_then(qspec_then`0`mp_tac o CONV_RULE SWAP_FORALL_CONV)
          \\ simp[] )
        \\ simp[]
        \\ qunabbrev_tac`pv`
        \\ match_mp_tac $ Q.GEN `ffi_names` pos_val_MOD_0 \\ fs[]
        \\ qexists_tac `TAKE i mc_conf.ffi_names` \\ simp[]
        \\ metis_tac[has_odd_inst_alignment])
      >- (fs[share_mem_state_rel_def] >> share_mem_state_rel_tac) )
    \\ rpt strip_tac
    \\ FIRST_X_ASSUM (Q.SPEC_THEN `s1.clock - 1 + k`MP_TAC) \\ srw_tac[][]
    \\ `s1.clock - 1 + k + l' = s1.clock + (k + l' - 1)` by DECIDE_TAC
    \\ Q.EXISTS_TAC `k + l' - 1` \\ full_simp_tac(srw_ss())[]
    \\ Q.EXISTS_TAC `ms2'` \\ fs[state_rel_def] )
QED

Resume compile_correct[ShareMemOp]:
(* share_mem_op *)
  say "share_mem_op"
  \\ Cases_on `m` >>
  fs[share_mem_op_def,share_mem_load_def,share_mem_store_def]>>
  gvs[pair_case_eq,option_case_eq, ffi_result_case_eq,CaseEq"word_loc"]>>
  fs[asm_fetch_def,state_rel_def]>>
  drule_all IMP_bytes_in_memory_ShareMem>>strip_tac>>
  drule_all bytes_in_mem_IMP_prog>>strip_tac>>
  fs[share_mem_domain_code_rel_def]>>
  qpat_assum `!pc op re a inst len i. asm_fetch_aux _ _ = SOME _ /\
  mmio_pcs_min_index _ = SOME _ ==> _` drule_all>>strip_tac>>
  fs[get_memop_info_def]>>
  drule find_index_is_MEM>>strip_tac>>
  simp[Once targetSemTheory.evaluate_def]>>
  qpat_x_assum ‘target_state_rel _ _ _’ assume_tac>>
  fs[target_state_rel_def]>>

  qpat_assum ‘share_mem_state_rel _ _ _ _ ’ assume_tac>>
  fs[share_mem_state_rel_def]>>
  qpat_assum `!index' i'. mmio_pcs_min_index _ = SOME i' /\ index' < _ /\
  _ ==> _` $ drule_then (qspec_then `index` mp_tac)>>

  (impl_tac>-(drule find_index_LESS_LENGTH >> fs[]))>>
  strip_tac>>
  `mc_conf.target.get_pc ms1 <> mc_conf.install_pc /\
  mc_conf.target.get_pc ms1 <> mc_conf.halt_pc /\
  mc_conf.target.get_pc ms1 <> mc_conf.malloc_pc /\
  mc_conf.target.get_pc ms1 <> mc_conf.free_pc` by (
    irule ffi_entry_pcs_NOT_install_OR_halt_pc >> gvs[])>>
  fs[]>>

  Cases_on ‘a'’>>
  fs[labSemTheory.addr_def,CaseEq"word_loc"]>>
  qpat_assum ‘∀r. word_loc_val _ _ _ = SOME _’ $ qspec_then ‘n''’ assume_tac>>
  TRY (qpat_assum ‘∀r. word_loc_val _ _ _ = SOME _’ $ qspec_then ‘n'’ assume_tac)>>
  fs[option_case_eq,CaseEq"word_loc"]>>
  qpat_x_assum ‘read_reg n'' _ = _ ’ $ assume_tac>>
  TRY (qpat_x_assum ‘read_reg n' _ = _ ’ $ assume_tac)>>
  fs[word_loc_val_def]>>
  qpat_x_assum ‘_ = v'’ $ assume_tac o GSYM>>

  qpat_assum ‘asm_ok _ _’ mp_tac>>
  rewrite_tac[asm_ok_def,inst_ok_def,reg_ok_def]>>strip_tac>>
  rfs[]>>
  ‘∀x. word_to_bytes_aux 1n x F = [get_byte 0w x F]’
    by (rewrite_tac[word_to_bytes_aux_def,ONE]>>simp[])>>
  ‘∀x:'a word. TAKE 1 (word_to_bytes x F) = [get_byte 0w x F]’
    by (qhdtm_x_assum ‘good_dimindex’ mp_tac >>
        rw[good_dimindex_def] >>
        rw[word_to_bytes_def,
           CONV_RULE numLib.SUC_TO_NUMERAL_DEFN_CONV word_to_bytes_aux_def]) >>
  ‘∀x:'a word. TAKE 2 (word_to_bytes x F) = word_to_bytes_aux 2 x F’
    by (qhdtm_x_assum ‘good_dimindex’ mp_tac >>
        rw[good_dimindex_def] >>
        rw[word_to_bytes_def,
           CONV_RULE numLib.SUC_TO_NUMERAL_DEFN_CONV word_to_bytes_aux_def]) >>
  ‘∀x:'a word. TAKE 4 (word_to_bytes x F) = word_to_bytes_aux 4 x F’
    by (qhdtm_x_assum ‘good_dimindex’ mp_tac >>
        rw[good_dimindex_def] >>
        rw[word_to_bytes_def,
           CONV_RULE numLib.SUC_TO_NUMERAL_DEFN_CONV word_to_bytes_aux_def]) >>
  Cases_on ‘ALOOKUP mc_conf.mmio_info index’>>fs[]>>
  fs[]
  >>~- ([‘Halt (FFI_outcome _)’],
        IF_CASES_TAC>>fs[]>>
        pop_assum irule>>
        enc_is_valid_mapped_access_tac>>fs[])>>
  gvs[]>>
  simp[bool_case_eq]>>
  simp[GSYM PULL_EXISTS]>>
  (conj_asm1_tac >-
    enc_is_valid_mapped_access_tac)>>fs[]>>
  pairarg_tac>>fs[inc_pc_def,dec_clock_def]>>
  last_x_assum $ irule>>fs[]>>
  (conj_tac >- first_assum ACCEPT_TAC)>>
    rename1 ‘apply_oracle _ _ = (ms1', new_oracle)’>>
  (conj_tac >-
   (rpt gen_tac>>strip_tac>>
    fs[apply_oracle_def,shift_seq_def]>>
    qpat_x_assum ‘_ = new_oracle’ $ assume_tac o GSYM>>fs[]>>
    first_x_assum irule>>
    fs[PULL_EXISTS]>>qexists_tac `mst`>>fs[]>>
    irule (cj 2 RTC_RULES)>>
    rfs[evaluatePropsTheory.call_FFI_rel_def]>>
    last_assum $ irule_at Any>>fs[]))>>
  (conj_tac >-
   (rpt gen_tac>>strip_tac>>
    fs[apply_oracle_def,shift_seq_def]>>
    qpat_x_assum ‘_ = new_oracle’ $ assume_tac o GSYM>>fs[]>>
    first_x_assum irule>>fs[]>>
    qexistsl [‘bytes'’,‘bytes2’,‘mst’,‘new_st’,‘st’]>>fs[]>>
    irule (cj 2 RTC_RULES)>>
    rfs[evaluatePropsTheory.call_FFI_rel_def]>>
    last_assum $ irule_at Any>>fs[]))>>


  fs[apply_oracle_def,shift_seq_def]>>
  qpat_x_assum ‘_ = ms1'’ $ assume_tac o GSYM>>fs[]>>
  qpat_x_assum ‘∀a b c d e f g h i j k l m. _ ⇒ _’ mp_tac>>
  disch_then $ drule>>fs[]>>
  drule find_index_LESS_LENGTH>>strip_tac>>
  strip_tac>>
  (conj_tac >-
    (pop_assum mp_tac>>
     simp[target_state_rel_def]>>strip_tac>>
     pop_assum $ irule o cj 1>>
     fs[find_index_INDEX_OF, INDEX_OF_eq_SOME]>>
     `mc_conf.prog_addresses ∪ malloc_bytes mc_conf.malloc_state =
      t1.mem_domain` by fs[mem_addresses_def]>>
     imp_res_tac malloc_rel_malloc_domain_SUBSET>>
     rpt (last_x_assum $ irule_at Any)>>fs[]))>>
  (conj_tac >-
    (qpat_x_assum `_ = new_oracle` (SUBST_ALL_TAC o SYM)
     \\ irule (REWRITE_RULE [shift_seq_def] oracle_tie_ffi_next)
     \\ qpat_assum `oracle_tie _ _ _` (irule_at Any)
     \\ simp[]
     \\ irule_at Any (REWRITE_RULE [shift_seq_def] next_interference_SharedMem)
     \\ gvs[]))>>

  qabbrev_tac ‘pc = p + n2w (LENGTH bytes + pos_val s1.pc 0n code2)’>>
  qmatch_asmsub_abbrev_tac ‘call_FFI _ _ [nb] _ = _’>>
  last_x_assum $ qspecl_then [‘ms1’, ‘0’, ‘new_bytes’, ‘t1’, ‘s1.ffi’, ‘new_ffi’,
                               ‘mc_conf.malloc_state’] mp_tac>>
  (impl_tac>-
    (imp_res_tac malloc_rel_malloc_domain_SUBSET>>
     fs[target_state_rel_def,find_index_INDEX_OF, INDEX_OF_eq_SOME,
        mem_addresses_def]))>>
  strip_tac>>rfs[Abbr ‘nb’]>>

  qmatch_asmsub_abbrev_tac ‘target_state_rel mc_conf.target t1_new’>>

  qexistsl [‘code2’, ‘labs’, ‘t1_new’] >> fs[]>>
  fs[Abbr ‘t1_new’]>>
  qpat_x_assum ‘∀a b c d e f. _ ⇒ _’ mp_tac>>
  ‘call_FFI_rel꙳ s1.ffi s1.ffi’ by fs[cj 1 RTC_RULES]>>
  rpt (disch_then $ drule_at Any)>>
  fs[find_index_INDEX_OF, INDEX_OF_eq_SOME]>>
  fs[target_state_rel_def,UPDATE_def]>>
  rw[word_loc_val_def]>>
  metis_tac[word_loc_val_def]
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

Resume compile_correct[Jump]:
(* Jump *)
  say "Jump"
  \\ qmatch_assum_rename_tac
       `asm_fetch s1 = SOME (LabAsm (Jump jtarget) l1 l2 l3)`
  \\ qmatch_assum_rename_tac
       `asm_fetch s1 = SOME (LabAsm (Jump jtarget) l bytes n)`
  \\ Cases_on `get_pc_value jtarget s1` \\ full_simp_tac(srw_ss())[]
  \\ qabbrev_tac `ffi_names = TAKE (THE (mmio_pcs_min_index mc_conf.ffi_names)) mc_conf.ffi_names`
  \\ mp_tac IMP_bytes_in_memory_Jump \\ full_simp_tac(srw_ss())[]
  \\ match_mp_tac IMP_IMP \\ strip_tac
  THEN1 (full_simp_tac(srw_ss())[state_rel_def] \\ imp_res_tac bytes_in_mem_IMP \\ full_simp_tac(srw_ss())[])
  \\ rpt strip_tac \\ pop_assum mp_tac
  \\ qpat_abbrev_tac `jj = asm$Jump lll` \\ rpt strip_tac
  \\ (Q.ISPECL_THEN [`mc_conf`,`t1`,`ms1`,`s1.ffi`,`jj`]MP_TAC
       asm_step_IMP_evaluate_step_find_next) \\ full_simp_tac(srw_ss())[]
  \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
   (full_simp_tac(srw_ss())[state_rel_def,asm_def,LET_DEF]
    \\ full_simp_tac(srw_ss())[asm_step_def,asm_def,LET_DEF]
    \\ imp_res_tac bytes_in_mem_IMP
    \\ full_simp_tac(srw_ss())[asmSemTheory.jump_to_offset_def,asmSemTheory.upd_pc_def]
    \\ rev_full_simp_tac(srw_ss())[] \\ unabbrev_all_tac
    \\ full_simp_tac(srw_ss())[asmSemTheory.jump_to_offset_def,asmSemTheory.upd_pc_def,asm_def]
    \\ fs[asm_fetch_def]
    \\ drule_all $ GEN_ALL IMP_bytes_in_memory
    \\ strip_tac
    \\ fs[]
    \\ drule_all $ GEN_ALL IMP_ffi_entry_pcs_disjoint_LabAsm
    \\ `LENGTH
          ((mc_conf.target.config.encode
            (Jump
               (&(find_pos jtarget labs) -
                &(pos_val s1.pc 0 code2)))))
        <= LENGTH (line_bytes j)` suffices_by
      metis_tac[ffi_entry_pcs_disjoint_LENGTH_shorter]
    \\ Cases_on `j`
    \\ gvs[line_similar_def,line_ok_def,line_length_def,line_bytes_def]
    \\ fs[get_label_def]
    \\ Cases_on `jtarget`
    \\ fs[]
    \\ Cases_on `lab_lookup n'' n0 labs`
    \\ gvs[lab_inst_def,enc_with_nop_thm, LENGTH_APPEND]
    \\ drule lab_lookup_IMP
    \\ fs[]
  )
  \\ rpt strip_tac
  \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`mc_conf`,
       `code2`,`labs`,
       `(asm jj (t1.pc + n2w (LENGTH (mc_conf.target.config.encode jj))) t1)`,`ms2`])
  \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
   (conj_tac
     >- (irule oracle_tie_step
         \\ qpat_assum `oracle_tie _ _ _` (irule_at Any)
         \\ simp[labSemTheory.inc_pc_def,labSemTheory.dec_clock_def,
                 labSemTheory.upd_pc_def,labSemTheory.upd_reg_def,asm_inst_consts]
         \\ metis_tac[])
    \\ unabbrev_all_tac
    \\ full_simp_tac(srw_ss())[state_rel_def,asm_def,LET_DEF] \\ rev_full_simp_tac(srw_ss())[]
    \\ full_simp_tac(srw_ss())[asmSemTheory.upd_pc_def,asmSemTheory.assert_def,
           asmSemTheory.read_reg_def, dec_clock_def,labSemTheory.upd_pc_def,
           labSemTheory.assert_def,asm_def,
           jump_to_offset_def]
    \\ full_simp_tac(srw_ss())[shift_seq_def,read_reg_def]
    \\ rewrite_tac [GSYM word_add_n2w,GSYM word_sub_def,WORD_SUB_PLUS,
          WORD_ADD_SUB] \\ full_simp_tac(srw_ss())[get_pc_value_def]
    \\ Cases_on `jtarget` \\ full_simp_tac(srw_ss())[]
    \\ qmatch_assum_rename_tac `loc_to_pc l1 l2 s1.code = SOME x`
    \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`l1`,`l2`]) \\ full_simp_tac(srw_ss())[] \\ srw_tac[][]
    \\ imp_res_tac lab_lookup_IMP \\ full_simp_tac(srw_ss())[]
    >- metis_tac[]
    >- metis_tac[]
    >- metis_tac[]
    >- (fs[share_mem_state_rel_def] >> share_mem_state_rel_tac) )
  \\ rpt strip_tac>>
  irule_at Any EQ_TRANS>>
  first_x_assum $ irule_at Any>>
  irule_at Any EQ_TRANS>>
  `!k. evaluate mc_conf s1.ffi (k + l') ms1 =
       evaluate mc_conf s1.ffi k ms2` by metis_tac[]>>
  first_x_assum $ irule_at (Pos last)>>
  `l' <> 0` by metis_tac[]>>
  `s1.clock - 1 + k + l' = s1.clock + (k + l' - 1)` by DECIDE_TAC>>
  metis_tac[]
QED

Resume compile_correct[JumpCmp]:
(* JumpCmp *)
  say "JumpCmp"
  \\ qmatch_assum_rename_tac
       `asm_fetch s1 = SOME (LabAsm (JumpCmp cmp rr ri jtarget) l1 l2 l3)`
  \\ qmatch_assum_rename_tac
       `asm_fetch s1 = SOME (LabAsm (JumpCmp cmp rr ri jtarget) l bytes n)`
  \\ `word_cmp cmp (read_reg rr s1) (labSem$reg_imm ri s1) =
      SOME (asm$word_cmp cmp (read_reg rr t1) (reg_imm ri t1))` by
   (Cases_on `word_cmp cmp (read_reg rr s1) (reg_imm ri s1)` \\ full_simp_tac(srw_ss())[]
    \\ imp_res_tac word_cmp_lemma \\ full_simp_tac(srw_ss())[])
  \\ full_simp_tac(srw_ss())[]
  \\ qabbrev_tac `ffi_names = TAKE (THE (mmio_pcs_min_index mc_conf.ffi_names)) mc_conf.ffi_names`
  \\ Cases_on `word_cmp cmp (read_reg rr t1) (reg_imm ri t1)` \\ full_simp_tac(srw_ss())[]


  THEN1
   (Cases_on `get_pc_value jtarget s1` \\ full_simp_tac(srw_ss())[]
    \\ mp_tac IMP_bytes_in_memory_JumpCmp \\ full_simp_tac(srw_ss())[]
    \\ match_mp_tac IMP_IMP \\ strip_tac
    THEN1 (full_simp_tac(srw_ss())[state_rel_def] \\ imp_res_tac bytes_in_mem_IMP \\ full_simp_tac(srw_ss())[])
    \\ rpt strip_tac \\ pop_assum mp_tac
    \\ qpat_abbrev_tac `jj = asm$JumpCmp cmp rr ri lll` \\ rpt strip_tac
    \\ (Q.ISPECL_THEN [`mc_conf`,`t1`,`ms1`,`s1.ffi`,`jj`]mp_tac
         asm_step_IMP_evaluate_step_find_next) \\ full_simp_tac(srw_ss())[]
    \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
     (full_simp_tac(srw_ss())[state_rel_def,asm_def,LET_DEF]
      \\ unabbrev_all_tac \\ full_simp_tac(srw_ss())[asm_step_def,asm_def,LET_DEF]
      \\ imp_res_tac bytes_in_mem_IMP
      \\ full_simp_tac(srw_ss())[asmSemTheory.jump_to_offset_def,asmSemTheory.upd_pc_def]
      \\ rev_full_simp_tac(srw_ss())[] \\ unabbrev_all_tac
      \\ full_simp_tac(srw_ss())[asmSemTheory.jump_to_offset_def,asmSemTheory.upd_pc_def,asm_def]
      \\ fs[asm_fetch_def]
      \\ drule_all $ GEN_ALL IMP_bytes_in_memory
      \\ strip_tac
      \\ fs[]
      \\ drule_all $ GEN_ALL IMP_ffi_entry_pcs_disjoint_LabAsm
      \\ ho_match_mp_tac (
        PURE_REWRITE_RULE [satTheory.AND_IMP] o
        PURE_REWRITE_RULE [Once CONJ_SYM] $
        GEN_ALL ffi_entry_pcs_disjoint_LENGTH_shorter )
      \\ Cases_on `j`
      \\ gvs[line_similar_def,line_ok_def,line_length_def,line_bytes_def]
      \\ fs[get_label_def]
      \\ Cases_on `jtarget`
      \\ fs[]
      \\ Cases_on `lab_lookup n'' n0 labs`
      \\ gvs[lab_inst_def,enc_with_nop_thm, LENGTH_APPEND]
      \\ drule lab_lookup_IMP
      \\ fs[]
    )
    \\ rpt strip_tac
    \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`mc_conf`,
         `code2`,`labs`,
         `(asm jj (t1.pc + n2w (LENGTH (mc_conf.target.config.encode jj))) t1)`,`ms2`])
    \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
     (conj_tac
       >- (irule oracle_tie_step
           \\ qpat_assum `oracle_tie _ _ _` (irule_at Any)
           \\ simp[labSemTheory.inc_pc_def,labSemTheory.dec_clock_def,
                   labSemTheory.upd_pc_def,labSemTheory.upd_reg_def,asm_inst_consts]
           \\ metis_tac[])
      \\ unabbrev_all_tac
      \\ full_simp_tac(srw_ss())[state_rel_def,asm_def,LET_DEF] \\ rev_full_simp_tac(srw_ss())[]
      \\ full_simp_tac(srw_ss())[asmSemTheory.upd_pc_def,asmSemTheory.assert_def,
             asmSemTheory.read_reg_def, dec_clock_def,labSemTheory.upd_pc_def,
             labSemTheory.assert_def,asm_def,
             jump_to_offset_def]
      \\ full_simp_tac(srw_ss())[shift_seq_def,read_reg_def]
      \\ rewrite_tac [GSYM word_add_n2w,GSYM word_sub_def,WORD_SUB_PLUS,
            WORD_ADD_SUB] \\ full_simp_tac(srw_ss())[get_pc_value_def]
      \\ Cases_on `jtarget` \\ full_simp_tac(srw_ss())[]
      \\ qmatch_assum_rename_tac `loc_to_pc l1 l2 s1.code = SOME x`
      \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`l1`,`l2`]) \\ full_simp_tac(srw_ss())[] \\ srw_tac[][]
      \\ imp_res_tac lab_lookup_IMP \\ full_simp_tac(srw_ss())[]
      >- metis_tac []
      >- metis_tac []
      >- metis_tac []
      >- (fs[share_mem_state_rel_def] >> share_mem_state_rel_tac) )
    \\ rpt strip_tac>>
    irule_at Any EQ_TRANS>>
    first_x_assum $ irule_at Any>>
    irule_at Any EQ_TRANS>>
    `!k. evaluate mc_conf s1.ffi (k + l') ms1 =
         evaluate mc_conf s1.ffi k ms2` by metis_tac[]>>
    first_x_assum $ irule_at (Pos last)>>
    `l' <> 0` by metis_tac[]>>
    `s1.clock - 1 + k + l' = s1.clock + (k + l' - 1)` by DECIDE_TAC>>
    metis_tac[])
  \\ mp_tac (IMP_bytes_in_memory_JumpCmp_1) \\ full_simp_tac(srw_ss())[]
  \\ match_mp_tac IMP_IMP \\ strip_tac
  THEN1 (full_simp_tac(srw_ss())[state_rel_def] \\ imp_res_tac bytes_in_mem_IMP \\ full_simp_tac(srw_ss())[])
  \\ rpt strip_tac \\ pop_assum mp_tac \\ pop_assum mp_tac
  \\ qpat_abbrev_tac `jj = asm$JumpCmp cmp rr ri lll` \\ rpt strip_tac
  \\ (Q.ISPECL_THEN [`mc_conf`,`t1`,`ms1`,`s1.ffi`,`jj`]mp_tac
       asm_step_IMP_evaluate_step_nop) \\ full_simp_tac(srw_ss())[]
  \\ strip_tac \\ pop_assum (mp_tac o Q.SPEC `bytes'`)
  \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
   (full_simp_tac(srw_ss())[state_rel_def,asm_def,LET_DEF] \\ unabbrev_all_tac \\ full_simp_tac(srw_ss())[]
    \\ full_simp_tac(srw_ss())[asm_step_nop_def,asm_def,LET_DEF]
    \\ full_simp_tac(srw_ss())[asm_def,upd_pc_def,upd_reg_def]
    \\ fs[asm_fetch_def]
    \\ drule_all $ GEN_ALL IMP_bytes_in_memory
    \\ strip_tac
    \\ fs[]
    \\ drule_all $ GEN_ALL IMP_ffi_entry_pcs_disjoint_LabAsm
    \\ ho_match_mp_tac (
      PURE_REWRITE_RULE [satTheory.AND_IMP] o
      PURE_REWRITE_RULE [Once CONJ_SYM] $
      GEN_ALL ffi_entry_pcs_disjoint_LENGTH_shorter )
    \\ Cases_on `j`
    \\ gvs[line_similar_def,line_ok_def,line_length_def,line_bytes_def] )
  \\ rpt strip_tac
  \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`mc_conf`,
       `code2`,`labs`,
       `(asm jj (t1.pc + n2w (LENGTH (bytes':word8 list))) t1)`,`ms2`])
  \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
   (conj_tac
     >- (irule oracle_tie_step
         \\ qpat_assum `oracle_tie _ _ _` (irule_at Any)
         \\ simp[labSemTheory.inc_pc_def,labSemTheory.dec_clock_def,
                 labSemTheory.upd_pc_def,labSemTheory.upd_reg_def,asm_inst_consts]
         \\ metis_tac[])
    \\ unabbrev_all_tac
    \\ full_simp_tac(srw_ss())[state_rel_def,asm_def,LET_DEF] \\ rev_full_simp_tac(srw_ss())[]
    \\ full_simp_tac(srw_ss())[asmSemTheory.upd_pc_def,asmSemTheory.assert_def,
           asmSemTheory.read_reg_def, dec_clock_def,labSemTheory.upd_pc_def,
           labSemTheory.assert_def,asm_def,
           jump_to_offset_def,inc_pc_def,asmSemTheory.upd_reg_def,
           labSemTheory.upd_reg_def]
    \\ full_simp_tac(srw_ss())[shift_seq_def,read_reg_def]
    \\ rewrite_tac [GSYM word_add_n2w,GSYM word_sub_def,WORD_SUB_PLUS,
          WORD_ADD_SUB] \\ full_simp_tac(srw_ss())[get_pc_value_def]
    \\ rpt strip_tac \\ res_tac \\ full_simp_tac(srw_ss())[]
    >- (fs[share_mem_state_rel_def] >> share_mem_state_rel_tac) )
  \\ rpt strip_tac \\ full_simp_tac(srw_ss())[inc_pc_def,dec_clock_def,labSemTheory.upd_reg_def]
  \\ FIRST_X_ASSUM (Q.SPEC_THEN `s1.clock - 1 + k`mp_tac)
  \\ rpt strip_tac>>
  irule_at Any EQ_TRANS>>
  first_x_assum $ irule_at Any>>
  irule_at Any EQ_TRANS>>
  first_x_assum $ irule_at (Pos last)>>
  `s1.clock - 1 + k + l' = s1.clock + (k + l' - 1)` by DECIDE_TAC>>
  metis_tac[]
QED

Resume compile_correct[Call]:
(* Call *)
  say "Call"
  \\ qmatch_assum_rename_tac
       `asm_fetch s1 = SOME (LabAsm (Call lab) x1 x2 x3)`
  \\ Cases_on `lab`
  \\ qmatch_assum_rename_tac
       `asm_fetch s1 = SOME (LabAsm (Call (Lab l1 l2)) l bytes len)`
  \\ qabbrev_tac `ffi_names = TAKE (THE (mmio_pcs_min_index mc_conf.ffi_names)) mc_conf.ffi_names`
  \\ (Q.SPECL_THEN [`Lab l1 l2`,`len`]mp_tac
          (Q.GENL[`ww`,`n`]IMP_bytes_in_memory_Call))
  \\ match_mp_tac IMP_IMP \\ strip_tac \\ full_simp_tac(srw_ss())[]
  \\ full_simp_tac(srw_ss())[state_rel_def] \\ imp_res_tac bytes_in_mem_IMP \\ full_simp_tac(srw_ss())[]
QED

Resume compile_correct[LocValue]:
(* LocValue *)
  say "LocValue"
  \\ qmatch_assum_rename_tac
       `asm_fetch s1 = SOME (LabAsm (LocValue reg lab) x1 x2 x3)`
  \\ Cases_on `lab`
  \\ qmatch_assum_rename_tac
       `asm_fetch s1 = SOME (LabAsm (LocValue reg (Lab l1 l2)) ww bytes len)`
  \\ full_simp_tac(srw_ss())[lab_to_loc_def]
  \\ qabbrev_tac `ffi_names = TAKE (THE (mmio_pcs_min_index mc_conf.ffi_names)) mc_conf.ffi_names`
  \\ mp_tac (Q.INST [`l`|->`ww`,`n`|->`len`]
             IMP_bytes_in_memory_LocValue) \\ full_simp_tac(srw_ss())[]
  \\ match_mp_tac IMP_IMP \\ strip_tac
  THEN1 (full_simp_tac(srw_ss())[state_rel_def]
         \\ imp_res_tac bytes_in_mem_IMP \\ full_simp_tac(srw_ss())[])
  \\ rpt strip_tac \\ pop_assum mp_tac
  \\ Cases_on `get_pc_value (Lab l1 l2) s1` \\ fs []
  \\ qpat_abbrev_tac `jj = asm$Loc reg lll` \\ rpt strip_tac
  \\ (Q.ISPECL_THEN [`mc_conf`,`t1`,`ms1`,`s1.ffi`,`jj`]mp_tac
       asm_step_IMP_evaluate_step_nop) \\ full_simp_tac(srw_ss())[]
  \\ strip_tac \\ pop_assum (mp_tac o Q.SPEC `bytes'`)
  \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
   (full_simp_tac(srw_ss())[state_rel_def,asm_def,LET_DEF]
    \\ unabbrev_all_tac \\ full_simp_tac(srw_ss())[]
    \\ full_simp_tac(srw_ss())[asm_step_nop_def,asm_def,LET_DEF]
    \\ full_simp_tac(srw_ss())[asm_def,upd_pc_def,upd_reg_def]
    \\ fs[asm_fetch_def]
    \\ drule_all $ GEN_ALL IMP_bytes_in_memory
    \\ strip_tac
    \\ fs[]
    \\ drule_all $ GEN_ALL IMP_ffi_entry_pcs_disjoint_LabAsm
    \\ ho_match_mp_tac (
      PURE_REWRITE_RULE [satTheory.AND_IMP] o
      PURE_REWRITE_RULE [Once CONJ_SYM] $
      GEN_ALL ffi_entry_pcs_disjoint_LENGTH_shorter )
    \\ Cases_on `j`
    \\ gvs[line_similar_def,line_ok_def,line_length_def,line_bytes_def] )
  \\ rpt strip_tac
  \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`mc_conf`,
       `code2`,`labs`,
       `(asm jj (t1.pc + n2w (LENGTH (bytes':word8 list))) t1)`,`ms2`])
  \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1
   (conj_tac
     >- (irule oracle_tie_step
         \\ qpat_assum `oracle_tie _ _ _` (irule_at Any)
         \\ simp[labSemTheory.inc_pc_def,labSemTheory.dec_clock_def,
                 labSemTheory.upd_pc_def,labSemTheory.upd_reg_def,asm_inst_consts]
         \\ metis_tac[])
    \\ unabbrev_all_tac
    \\ full_simp_tac(srw_ss())[state_rel_def,asm_def,LET_DEF]
    \\ rev_full_simp_tac(srw_ss())[]
    \\ full_simp_tac(srw_ss())[asmSemTheory.upd_pc_def,asmSemTheory.assert_def,
           asmSemTheory.read_reg_def, dec_clock_def,labSemTheory.upd_pc_def,
           labSemTheory.assert_def,asm_def,
           jump_to_offset_def,inc_pc_def,asmSemTheory.upd_reg_def,
           labSemTheory.upd_reg_def]
    \\ full_simp_tac(srw_ss())[shift_seq_def,read_reg_def]
    \\ rewrite_tac [GSYM word_add_n2w,GSYM word_sub_def,WORD_SUB_PLUS,
          WORD_ADD_SUB] \\ full_simp_tac(srw_ss())[get_pc_value_def]
    \\ full_simp_tac(srw_ss())[APPLY_UPDATE_THM] \\ srw_tac[][word_loc_val_def]
    \\ res_tac \\ full_simp_tac(srw_ss())[]
    >- (
      Cases_on `lab_lookup l1 l2 labs` \\ full_simp_tac(srw_ss())[]
      \\ imp_res_tac lab_lookup_IMP \\ srw_tac[][] )
    >- (fs[share_mem_state_rel_def] >> share_mem_state_rel_tac) )
  \\ rpt strip_tac>>
  gvs[inc_pc_def,dec_clock_def,labSemTheory.upd_reg_def]>>
  irule_at Any EQ_TRANS>>
  first_x_assum $ irule_at Any>>
  first_x_assum $ qspec_then ‘k + s1.clock - 1’ assume_tac>>
  fs[]>>
  qpat_x_assum ‘evaluate _ _ _ _ = evaluate _ _ _ _’ mp_tac>>
  `k + s1.clock - 1 + l = k + l - 1 + s1.clock` by DECIDE_TAC>>
  pop_assum (fn h => rewrite_tac[h])>>strip_tac>>
  first_assum $ irule_at Any
QED

Resume compile_correct[CallFFI]:
(* CallFFI *)
  say "CallFFI"
  \\ qmatch_assum_rename_tac `asm_fetch s1 = SOME (LabAsm (CallFFI s) l1 l2 l3)`
  \\ qmatch_assum_rename_tac
       `asm_fetch s1 = SOME (LabAsm (CallFFI s) l bytes n)`
  \\ Cases_on `s1.regs s1.len_reg` \\ full_simp_tac(srw_ss())[]
  \\ Cases_on `s1.regs s1.len2_reg` \\ full_simp_tac(srw_ss())[]
  \\ Cases_on `s1.regs s1.link_reg` \\ full_simp_tac(srw_ss())[]
  \\ Cases_on `s1.regs s1.ptr_reg` \\ full_simp_tac(srw_ss())[]
  \\ Cases_on `s1.regs s1.ptr2_reg` \\ full_simp_tac(srw_ss())[]
  \\ qmatch_assum_rename_tac `read_reg _.len2_reg _ = Word c2`
  \\ qmatch_assum_rename_tac `read_reg _.ptr2_reg _ = Word c2'`
  \\ qmatch_assum_rename_tac `read_reg _.ptr_reg _ = Word c'`
  \\ Cases_on `read_bytearray c' (w2n c) (mem_load_byte_aux s1.mem s1.mem_domain s1.be)`
  \\ full_simp_tac(srw_ss())[]
  \\ Cases_on `read_bytearray c2' (w2n c2) (mem_load_byte_aux s1.mem s1.mem_domain s1.be)`
  \\ full_simp_tac(srw_ss())[]
  \\ qmatch_assum_rename_tac `s1.regs s1.link_reg = Loc n1 n2`
  \\ qmatch_asmsub_abbrev_tac `loc_to_pc a1 a2 a3`
  \\ Cases_on `loc_to_pc a1 a2 a3` >- fs[]
  \\ unabbrev_all_tac \\ fs[]
  \\ qabbrev_tac `ffi_names = TAKE (THE (mmio_pcs_min_index mc_conf.ffi_names)) mc_conf.ffi_names`
  \\ mp_tac (Q.GEN `name` IMP_bytes_in_memory_CallFFI) \\ full_simp_tac(srw_ss())[]
  \\ match_mp_tac IMP_IMP \\ strip_tac
  THEN1 (
    full_simp_tac(srw_ss())[state_rel_def]
    \\ imp_res_tac bytes_in_mem_IMP \\ full_simp_tac(srw_ss())[]
  )
  \\ rpt strip_tac \\ pop_assum mp_tac
  \\ qpat_abbrev_tac `jj = asm$Jump lll` \\ rpt strip_tac
  \\ (Q.ISPECL_THEN [`mc_conf`,`t1`,`ms1`,`s1.ffi`,`jj`]mp_tac
       asm_step_IMP_evaluate_step_find_next) \\ full_simp_tac(srw_ss())[]
  \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1 (
    full_simp_tac(srw_ss())[state_rel_def,asm_def,LET_DEF]
    \\ full_simp_tac(srw_ss())[asm_step_def,asm_def,LET_DEF]
    \\ imp_res_tac bytes_in_mem_IMP
    \\ full_simp_tac(srw_ss())[asmSemTheory.jump_to_offset_def,
         asmSemTheory.upd_pc_def]
    \\ rev_full_simp_tac(srw_ss())[] \\ unabbrev_all_tac
    \\ full_simp_tac(srw_ss())[asmSemTheory.jump_to_offset_def,
         asmSemTheory.upd_pc_def,asm_def]
    \\ fs[asm_fetch_def]
    \\ drule_all $ GEN_ALL IMP_bytes_in_memory
    \\ strip_tac
    \\ fs[]
    \\ drule_all $ GEN_ALL IMP_ffi_entry_pcs_disjoint_LabAsm
    \\ ho_match_mp_tac (
      PURE_REWRITE_RULE [satTheory.AND_IMP] o
      PURE_REWRITE_RULE [Once CONJ_SYM] $
      GEN_ALL ffi_entry_pcs_disjoint_LENGTH_shorter )
    \\ Cases_on `j`
    \\ gvs[line_similar_def,line_ok_def,line_length_def,line_bytes_def]
    \\ gvs[lab_inst_def,enc_with_nop_thm, LENGTH_APPEND]
  )
  \\ rpt strip_tac
  \\ Cases_on `loc_to_pc n1 n2 s1.code` \\ full_simp_tac(srw_ss())[]
  \\ qmatch_assum_rename_tac `loc_to_pc n1 n2 s1.code = SOME new_pc`
  \\ `mc_conf.target.get_pc ms2 = p - n2w ((5 + get_ffi_index ffi_names (ExtCall s)) * ffi_offset)` by
   (full_simp_tac(srw_ss())[GSYM PULL_FORALL]
    \\ full_simp_tac(srw_ss())[state_rel_def] \\ rev_full_simp_tac(srw_ss())[]
    \\ full_simp_tac(srw_ss())
         [encoder_correct_def,target_ok_def,target_state_rel_def]
    \\ unabbrev_all_tac
    \\ full_simp_tac(srw_ss())[asm_def,asmSemTheory.jump_to_offset_def,
         asmSemTheory.upd_pc_def]
    \\ rewrite_tac [GSYM word_sub_def,WORD_SUB_PLUS,
         GSYM word_add_n2w,WORD_ADD_SUB]) \\ full_simp_tac(srw_ss())[]
  \\ `has_io_name s s1.code` by
        (imp_res_tac IMP_has_io_name \\ NO_TAC)
  \\ `MEM (ExtCall s) mc_conf.ffi_names` by (
    imp_res_tac has_io_name_find_index>>
    imp_res_tac find_index_is_MEM>>
    gvs[list_subset_def,state_rel_def,EVERY_MEM,Abbr`ffi_names`]>>
    drule_all mmio_pcs_min_index_is_SOME >>
    strip_tac >>
    gvs[MEM_FILTER] >>
    `MEM s mc_conf.ffi_names` by (
      first_x_assum irule >> gvs[]) >>
    gvs[MEM_EL] >>
    `n'' < i` by (
      spose_not_then assume_tac >>
      `i <= n''` by decide_tac >>
      first_x_assum drule_all >>
      gvs[]
    ) >>
    qexists `n''` >>
    gvs[] >>
    irule $ GSYM EL_TAKE >>
    simp[]
  )
  \\ `~(mc_conf.target.get_pc ms2 IN mc_conf.prog_addresses) /\
      ~(mc_conf.target.get_pc ms2 = mc_conf.halt_pc) /\
      ~(mc_conf.target.get_pc ms2 = mc_conf.install_pc) /\
      (find_index (mc_conf.target.get_pc ms2) mc_conf.ffi_entry_pcs 0 =
         SOME (get_ffi_index mc_conf.ffi_names (ExtCall s))) /\
      get_ffi_index mc_conf.ffi_names (ExtCall s) = get_ffi_index ffi_names (ExtCall s)` by (
     full_simp_tac(srw_ss())[state_rel_def]>>
     first_x_assum $ qspecl_then [`ExtCall s`, `i`] drule >>
     gvs[] >>
     impl_keep_tac
     >- (irule ffi_name_NOT_Mapped >> fs[]) >>
     `get_ffi_index mc_conf.ffi_names (ExtCall s) = get_ffi_index ffi_names (ExtCall s)`
       suffices_by gvs[] >>
     gvs[get_ffi_index_def,backendPropsTheory.the_eqn] >>
     gvs[Abbr`ffi_names`] >>
     imp_res_tac find_index_MEM >>
     first_x_assum $ qspec_then `0` assume_tac >>fs[]>>
     fs[CaseEq"option"]>>irule OR_INTRO_THM2>>
     Cases_on ‘i ≤ LENGTH mc_conf.ffi_names’>>fs[]>-
      (
      drule LENGTH_TAKE>>strip_tac>>
      irule find_index_APPEND1>>fs[]>>
      qexists_tac `DROP i mc_conf.ffi_names` >>
      fs[TAKE_DROP])>>
     fs[NOT_LESS_EQUAL,TAKE_LENGTH_TOO_LONG])

  \\ `EL (get_ffi_index mc_conf.ffi_names (ExtCall s)) mc_conf.ffi_names = (ExtCall s)` by (
    irule EL_get_ffi_index_MEM >> simp[]
  )
  \\ `mc_conf.target.get_pc ms2 <> mc_conf.malloc_pc /\
      mc_conf.target.get_pc ms2 <> mc_conf.free_pc` by (
     fs[state_rel_def,malloc_rel_def]
     \\ `get_ffi_index ffi_names (ExtCall s) < i` by
        (qpat_x_assum `get_ffi_index mc_conf.ffi_names _ = _`
           (fn th => rewrite_tac[GSYM th])
         \\ irule ffi_name_NOT_Mapped
         \\ simp[]
         \\ first_assum ACCEPT_TAC)
     \\ first_x_assum drule_all \\ simp[])
  \\ sg `(mc_conf.target.get_reg ms2 mc_conf.ptr_reg = t1.regs mc_conf.ptr_reg) /\
      (mc_conf.target.get_reg ms2 mc_conf.len_reg = t1.regs mc_conf.len_reg) /\
      (mc_conf.target.get_reg ms2 mc_conf.ptr2_reg = t1.regs mc_conf.ptr2_reg) /\
      (mc_conf.target.get_reg ms2 mc_conf.len2_reg = t1.regs mc_conf.len2_reg) /\
      !a. a IN mem_addresses mc_conf ==>
          (mc_conf.target.get_byte ms2 a = t1.mem a)`
  >- (
    qpat_x_assum `!k. _` (strip_assume_tac o SPEC_ALL)
    \\ gvs[asmPropsTheory.target_state_rel_def,asm_def,jump_to_offset_def,
           asmSemTheory.upd_pc_def]
    \\ unabbrev_all_tac \\ full_simp_tac(srw_ss())[state_rel_def,asm_def,
         jump_to_offset_def,asmSemTheory.upd_pc_def,AND_IMP_INTRO]
    \\ rpt strip_tac \\ first_x_assum match_mp_tac
    \\ full_simp_tac(srw_ss())[reg_ok_def]
  )
  \\ full_simp_tac(srw_ss())[]
  \\ `(t1.regs mc_conf.ptr_reg = c') /\
      (t1.regs mc_conf.len_reg = c) /\
      (t1.regs mc_conf.ptr2_reg = c2') /\
      (t1.regs mc_conf.len2_reg = c2)` by
   (full_simp_tac(srw_ss())[state_rel_def]
    \\ Q.PAT_X_ASSUM `!r. word_loc_val p labs (s1.regs r) = SOME (t1.regs r)`
         (fn th =>
        MP_TAC (Q.SPEC `(mc_conf: ('a,'state,'b) machine_config).ptr_reg` th)
        \\ MP_TAC (Q.SPEC `(mc_conf: ('a,'state,'b) machine_config).len_reg` th)
        \\ MP_TAC (Q.SPEC `(mc_conf: ('a,'state,'b) machine_config).ptr2_reg` th)
        \\ MP_TAC (Q.SPEC `(mc_conf: ('a,'state,'b) machine_config).len2_reg` th))
    \\ Q.PAT_X_ASSUM `xx = s1.ptr_reg` (ASSUME_TAC o GSYM)
    \\ Q.PAT_X_ASSUM `xx = s1.len_reg` (ASSUME_TAC o GSYM)
    \\ Q.PAT_X_ASSUM `xx = s1.ptr2_reg` (ASSUME_TAC o GSYM)
    \\ Q.PAT_X_ASSUM `xx = s1.len2_reg` (ASSUME_TAC o GSYM)
    \\ full_simp_tac(srw_ss())[word_loc_val_def] \\ NO_TAC)
  \\ full_simp_tac(srw_ss())[]
  \\ imp_res_tac read_bytearray_state_rel \\ full_simp_tac(srw_ss())[]
  \\ reverse(Cases_on `call_FFI s1.ffi (ExtCall s) x x'`) THEN1
   ((* FFI_final *)
   `MEM (mc_conf.target.get_pc ms2) mc_conf.ffi_entry_pcs` by
     metis_tac[find_index_is_MEM]
   \\ FIRST_X_ASSUM (Q.SPEC_THEN `s1.clock`mp_tac) \\ rpt strip_tac
   \\ fs[] \\ rveq \\ fs[]
   \\ Q.EXISTS_TAC `l'` \\ full_simp_tac(srw_ss())[ADD_ASSOC]
   \\ `ALOOKUP mc_conf.mmio_info (get_ffi_index ffi_names (ExtCall s)) = NONE` by (
     fs[state_rel_def]
     \\ `get_ffi_index ffi_names (ExtCall s) < i` by
        (qpat_x_assum `get_ffi_index mc_conf.ffi_names _ = _`
           (fn th => rewrite_tac[GSYM th])
         \\ irule ffi_name_NOT_Mapped
         \\ simp[]
         \\ first_assum ACCEPT_TAC)
     \\ qpat_x_assum `!index. if _ then _ else _`
          (qspec_then `get_ffi_index ffi_names (ExtCall s)` mp_tac)
     \\ rw[])
   \\ once_rewrite_tac [targetSemTheory.evaluate_def]
   \\ fs[read_ffi_bytearrays_def, read_ffi_bytearray_def]
   \\ qpat_x_assum `get_ffi_index mc_conf.ffi_names _ = _` (fn th => fs[GSYM th]))
  (* FFI_return *)
  \\ full_simp_tac(srw_ss())[]
  \\ qmatch_assum_rename_tac
       `call_FFI s1.ffi (ExtCall s) x x' = FFI_return new_ffi new_bytes`
  \\ FIRST_X_ASSUM (Q.SPECL_THEN [
       `mc_conf with
        ffi_interfer := shift_seq 1 mc_conf.ffi_interfer`,
       `code2`,`labs`,
       `t1 with <| pc := p + n2w (pos_val new_pc 0 (code2:sec list)) ;
                   mem := asm_write_bytearray c2' new_bytes t1.mem ;
                   regs := \a. get_reg_value (s1.io_regs 0 (ExtCall s) a) (t1.regs a) I ;
                   fp_regs := \n. s1.io_fp_regs 0 n |>`,
       `mc_conf.ffi_interfer 0 (get_ffi_index mc_conf.ffi_names (ExtCall s),new_bytes,ms2)`]mp_tac)
  \\ MATCH_MP_TAC IMP_IMP \\ STRIP_TAC THEN1 (
    (conj_tac
      >- (
        sg `oracle_tie mc_conf ms2 s1`
        >- (
          irule oracle_tie_find_next
          \\ qpat_assum `oracle_tie _ _ _` (irule_at Any)
          \\ metis_tac[]
        )
        \\ sg `next_interference mc_conf s1.ffi ms2 =
            SOME (FfiApp (get_ffi_index mc_conf.ffi_names (ExtCall s)) new_bytes ms2
                    (mc_conf.ffi_interfer 0
                       (get_ffi_index mc_conf.ffi_names (ExtCall s),new_bytes,ms2)),
                  mc_conf with
                    ffi_interfer := shift_seq 1 mc_conf.ffi_interfer, new_ffi)`
        >- (
          irule next_interference_ExtCall
          \\ imp_res_tac find_index_is_MEM
          \\ full_simp_tac(srw_ss())[state_rel_def,
               read_ffi_bytearrays_def,read_ffi_bytearray_def]
          \\ conj_tac
          >- (
            `get_ffi_index ffi_names (ExtCall s) < i` by
               (qpat_x_assum `get_ffi_index mc_conf.ffi_names _ = _`
                  (fn th => rewrite_tac[GSYM th])
                \\ irule ffi_name_NOT_Mapped
                \\ simp[]
                \\ first_assum ACCEPT_TAC)
            \\ qpat_x_assum `!index. if _ then _ else _`
                 (qspec_then `get_ffi_index ffi_names (ExtCall s)` mp_tac)
            \\ rw[]
          )
          \\ qexists_tac `x` \\ qexists_tac `x'`
          \\ full_simp_tac(srw_ss())[]
          \\ rev_full_simp_tac(srw_ss())[]
        )
        >- (
          irule oracle_tie_ffi_next
          \\ qpat_assum `next_interference mc_conf _ _ = _`
               (irule_at Any)
          \\ simp[]
          \\ first_assum ACCEPT_TAC
        )
      )
     \\ rpt strip_tac
     THEN1 (full_simp_tac(srw_ss())[encoder_correct_def]
            \\ metis_tac [])
     >- (
       unabbrev_all_tac
       \\ imp_res_tac bytes_in_mem_asm_write_bytearray
       \\ full_simp_tac(srw_ss())[state_rel_def,
              asm_def,jump_to_offset_def,
              asmSemTheory.upd_pc_def] \\ rev_full_simp_tac(srw_ss())[]
       \\ rewrite_tac [GSYM word_add_n2w,GSYM word_sub_def,WORD_SUB_PLUS,
             WORD_ADD_SUB] \\ full_simp_tac(srw_ss())[get_pc_value_def]
       \\ full_simp_tac bool_ss [GSYM word_add_n2w,GSYM word_sub_def,WORD_SUB_PLUS,
             WORD_ADD_SUB] \\ full_simp_tac(srw_ss())[get_pc_value_def]
       \\ full_simp_tac(srw_ss())[]
       \\ `p + n2w (pos_val new_pc 0 code2) = t1.regs s1.link_reg` by
        (Q.PAT_X_ASSUM `!r. word_loc_val p labs (s1.regs r) = SOME (t1.regs r)`
            (Q.SPEC_THEN `s1.link_reg`mp_tac)
         \\ full_simp_tac(srw_ss())[word_loc_val_def]
         \\ Cases_on `lab_lookup n1 n2 labs` \\ full_simp_tac(srw_ss())[]
         \\ ONCE_REWRITE_TAC [EQ_SYM_EQ] \\ full_simp_tac(srw_ss())[]
         \\ res_tac \\ full_simp_tac(srw_ss())[]) \\ full_simp_tac(srw_ss())[]
       \\ `w2n c2 = LENGTH new_bytes` by
        (imp_res_tac read_bytearray_LENGTH
         \\ imp_res_tac evaluatePropsTheory.call_FFI_LENGTH \\ full_simp_tac(srw_ss())[])
       \\ qmatch_goalsub_abbrev_tac`mc_conf.ffi_interfer _ (index,_,_)`
       \\ `index < i` by (
         imp_res_tac mmio_pcs_min_index_is_SOME>>gvs[]>>
         simp[get_ffi_index_def,backendPropsTheory.the_eqn] >>
        imp_res_tac find_index_MEM >>
         first_x_assum $ qspec_then `0` assume_tac >>fs[]>>
         Cases_on ‘i' < i’>>fs[NOT_LESS]>>
         first_x_assum $ qspec_then `i'` assume_tac >>gvs[]
       )
       \\ `index < LENGTH mc_conf.ffi_names` by (
         drule mmio_pcs_min_index_is_SOME >> gvs[]
         )
       \\ qunabbrev_tac`index`
       \\ conj_tac >- (
         `read_ffi_bytearrays mc_conf ms2 = (SOME x, SOME x')` by
            full_simp_tac(srw_ss())[read_ffi_bytearrays_def,read_ffi_bytearray_def]
         \\ qspecl_then [`mc_conf`,`ms1`,`s1`,`ms2`,`l'`,
                         `get_ffi_index (TAKE i mc_conf.ffi_names) (ExtCall s)`,`s`,
                         `x`,`x'`,`new_ffi`,`new_bytes`,`t1`] mp_tac
              oracle_tie_ExtCall_residues
         \\ impl_tac
         >- (
           qpat_assum `mc_conf.target.get_pc ms2 = _` $ rewrite_tac o single
           \\ rpt conj_tac
           >- first_assum ACCEPT_TAC
           >- (gen_tac
               \\ qpat_x_assum `!k. _ /\ _ /\ _ /\ _` (qspec_then `k` strip_assume_tac)
               \\ first_assum ACCEPT_TAC)
           >- (rewrite_tac[pred_setTheory.IN_DIFF]
               \\ metis_tac[find_index_is_MEM])
           >- first_assum ACCEPT_TAC
           >- first_assum ACCEPT_TAC
           >- fs[]
           >- fs[]
           >- first_assum ACCEPT_TAC
           >- first_assum ACCEPT_TAC
           >- (qpat_x_assum `!index. if _ then _ else _`
                 (qspec_then `get_ffi_index (TAKE i mc_conf.ffi_names) (ExtCall s)` mp_tac)
               \\ qpat_x_assum `get_ffi_index (TAKE i mc_conf.ffi_names) (ExtCall s) < i` mp_tac
               \\ rw[])
           >- first_assum ACCEPT_TAC
           \\ first_assum ACCEPT_TAC
         )
         >- (
           strip_tac
           \\ pop_assum $ rewrite_tac o single
           \\ pop_assum $ rewrite_tac o single
           \\ qpat_x_assum `!ms2' k index new_bytes' t1' bytes' bytes2 st new_st. _`
                (qspecl_then [`ms2`,`0`,
                              `get_ffi_index (TAKE i mc_conf.ffi_names) (ExtCall s)`,
                              `new_bytes`,`t1`,`x`,`x'`,`s1.ffi`,`new_ffi`,
                              `mc_conf.malloc_state`] mp_tac)
           \\ impl_tac
           >- (
             rpt conj_tac
             >- first_assum ACCEPT_TAC
             >- fs[]
             >- MATCH_ACCEPT_TAC relationTheory.RTC_REFL
             >- (qpat_x_assum `mc_conf.ffi_names❲_❳ = ExtCall s` $ rewrite_tac o single
                 \\ first_assum ACCEPT_TAC)
             >- metis_tac[mem_addresses_def]
             >- metis_tac[malloc_rel_malloc_domain_SUBSET]
             >- (qpat_x_assum `!k. _ /\ _ /\ _ /\ _` (qspec_then `0` strip_assume_tac)
                 \\ first_assum ACCEPT_TAC)
             \\ `aligned mc_conf.target.config.code_alignment p` by
                  fs [alignmentTheory.aligned_bitwise_and]
             \\ qpat_x_assum `_ = t1.regs s1.link_reg` (fn th => rewrite_tac [GSYM th])
             \\ simp [ONCE_REWRITE_RULE [WORD_ADD_COMM] alignmentTheory.aligned_add_sub]
             \\ drule all_enc_ok_aligned_pos_val \\ simp []
             \\ disch_then (qspec_then `new_pc` mp_tac)
             \\ impl_tac >- metis_tac[has_odd_inst_alignment]
             \\ rw[]
           )
           >- (
             qpat_x_assum `t1.regs s1.ptr2_reg = c2'` (fn th => rewrite_tac[GSYM th])
             \\ qpat_x_assum `new_pc = x''` (fn th => rewrite_tac[GSYM th])
             \\ qpat_x_assum `p + n2w (pos_val new_pc 0 code2) = t1.regs s1.link_reg`
                  $ rewrite_tac o single
             \\ rewrite_tac[LET_THM]
             \\ BETA_TAC
             \\ disch_then ACCEPT_TAC
           )
         )
       )
       \\ conj_tac >- (
         rpt gen_tac \\ strip_tac
         \\ qpat_x_assum `!ms2'' k' index' new_bytes'' t1'' bytes'' bytes2' st' new_st'. _`
              (qspecl_then [`ms2'`,`k+1`,`index`,`new_bytes'`,`t1'`,`bytes'`,`bytes2`,
                            `st`,`new_st`,`mst`] mp_tac)
         \\ impl_tac
         >- (
           rpt conj_tac
           >- first_assum ACCEPT_TAC
           >- first_assum ACCEPT_TAC
           >- (once_rewrite_tac[RTC_CASES1]
               \\ disj2_tac
               \\ qexists_tac `new_ffi`
               \\ conj_tac
               >- (rewrite_tac[evaluatePropsTheory.call_FFI_rel_def]
                   \\ goal_assum (first_assum o mp_then Any mp_tac))
               \\ first_assum ACCEPT_TAC)
           \\ first_assum ACCEPT_TAC
         )
         >- (
           rewrite_tac[shift_seq_def, LET_THM]
           \\ BETA_TAC
           \\ disch_then ACCEPT_TAC
         )
       )
       \\ conj_tac THEN1 first_assum ACCEPT_TAC
       \\ conj_tac THEN1 metis_tac[]
       \\ conj_tac THEN1
        (Cases_on `s1.io_regs 0 (ExtCall s) r`
         \\ full_simp_tac(srw_ss())[get_reg_value_def,word_loc_val_def])
       \\ conj_tac THEN1
        (rpt strip_tac \\ qpat_x_assum `!a.
            byte_align a IN s1.mem_domain ==> bbb` (MP_TAC o Q.SPEC `a`)
         \\ full_simp_tac(srw_ss())[] \\ REPEAT STRIP_TAC
         \\ match_mp_tac (SIMP_RULE std_ss [] (Q.INST [`x` |-> `x'`] CallFFI_bytearray_lemma))
         \\ full_simp_tac(srw_ss())[])
       \\ rw[]
       >- (
         match_mp_tac (MP_CANON (Q.INST [`x`|->`x'`] bytes_in_mem_asm_write_bytearray))
         \\ simp[] \\ fs[])
       >- (
         match_mp_tac (MP_CANON (Q.INST [`x`|->`x'`] bytes_in_mem_asm_write_bytearray))
         \\ simp[] \\ fs[])
       >- (
           fs[share_mem_state_rel_def] >>
           gvs[]>>
           rpt gen_tac>>strip_tac>>fs[]>>
           gvs[IMP_CONJ_THM,AND_IMP_INTRO,shift_seq_def] >>
           first_assum $ irule_at Any>>
           fs[]>>
           conj_tac >- metis_tac[] >>
           irule $ cj 2 RTC_RULES >>
           qexists `new_ffi` >>
           gvs[evaluatePropsTheory.call_FFI_rel_def] >>
           metis_tac[]
       )
       >- fs[share_mem_domain_code_rel_def]
     ))
  )
  \\ rpt strip_tac
  \\ FIRST_X_ASSUM (Q.SPEC_THEN `s1.clock + k`mp_tac) \\ rpt strip_tac
  \\ Q.EXISTS_TAC `k + l'` \\ full_simp_tac(srw_ss())[ADD_ASSOC]
  \\ Q.LIST_EXISTS_TAC [`ms2'`] \\ full_simp_tac(srw_ss())[]
  \\ fs[]
  \\ `MEM (mc_conf.target.get_pc ms2) mc_conf.ffi_entry_pcs` by
       metis_tac[find_index_is_MEM]
  \\ simp_tac std_ss [Once evaluate_def]
  \\ full_simp_tac(srw_ss())[]
  \\ full_simp_tac(srw_ss())[AC ADD_COMM ADD_ASSOC,AC MULT_COMM MULT_ASSOC]
  \\ rev_full_simp_tac(srw_ss())[LET_DEF]
  \\ rewrite_tac[read_ffi_bytearrays_def, read_ffi_bytearray_def]
  \\ TOP_CASE_TAC>>fs[]
  \\ TRY (TOP_CASE_TAC>>fs[])
  \\ TRY (TOP_CASE_TAC>>fs[])
  >- (pairarg_tac>>fs[]>>
      irule EQ_TRANS>>
      first_x_assum $ irule_at (Pos last)>>
      simp[]>>
      fs[apply_oracle_def])>>
  qabbrev_tac ‘j = get_ffi_index ffi_names (ExtCall s)’>>
  fs[state_rel_def]>>
  drule mmio_pcs_min_index_is_SOME>>
  strip_tac>>fs[]>>
  last_x_assum $ qspec_then ‘j’ assume_tac>>fs[]>>
  Cases_on ‘j < i’>>fs[NOT_LESS]>>
  drule find_index_LESS_LENGTH>>strip_tac>>fs[]>>
  first_x_assum $ qspec_then ‘j’ assume_tac>>gvs[]
QED

Resume compile_correct[Install]:
(* Install *)
  say "Install" >>
  qmatch_assum_rename_tac `asm_fetch s1 = SOME (LabAsm Install c l n)` >>
  qpat_x_assum`_ =(res,s2)` mp_tac >>
  ntac 4 (TOP_CASE_TAC >> fs[])>>
  pairarg_tac \\ fs[] \\
  ntac 5 (TOP_CASE_TAC \\ fs[]) >>
  strip_tac >> rfs[]>>
  qabbrev_tac `ffi_names = TAKE (THE (mmio_pcs_min_index mc_conf.ffi_names)) mc_conf.ffi_names` >>
  mp_tac IMP_bytes_in_memory_Install>>
  fs[]>>impl_tac>-
    fs[state_rel_def]>>
  strip_tac>>
  pop_assum mp_tac >>
  qpat_abbrev_tac `jj = asm$Jump lll` \\ rpt strip_tac>>
  (Q.ISPECL_THEN [`mc_conf`,`t1`,`ms1`,`s1.ffi`,`jj`]mp_tac
       asm_step_IMP_evaluate_step_find_next) \\ full_simp_tac(srw_ss())[]>>
  impl_tac>-
    (full_simp_tac(srw_ss())[state_rel_def,asm_def,LET_DEF]
    \\ full_simp_tac(srw_ss())[asm_step_def,asm_def,LET_DEF]
    \\ imp_res_tac bytes_in_mem_IMP
    \\ full_simp_tac(srw_ss())[asmSemTheory.jump_to_offset_def,
          asmSemTheory.upd_pc_def]
    \\ rev_full_simp_tac(srw_ss())[] \\ unabbrev_all_tac
    \\ full_simp_tac(srw_ss())[asmSemTheory.jump_to_offset_def,
          asmSemTheory.upd_pc_def,asm_def]
    \\ fs[asm_fetch_def]
    \\ drule_all $ GEN_ALL IMP_bytes_in_memory
    \\ strip_tac
    \\ fs[]
    \\ drule_all $ GEN_ALL IMP_ffi_entry_pcs_disjoint_LabAsm
    \\ ho_match_mp_tac (
      PURE_REWRITE_RULE [satTheory.AND_IMP] o
      PURE_REWRITE_RULE [Once CONJ_SYM] $
      GEN_ALL ffi_entry_pcs_disjoint_LENGTH_shorter )
    \\ Cases_on `j`
    \\ gvs[line_similar_def,line_ok_def,line_length_def,line_bytes_def]
    \\ gvs[enc_with_nop_thm,LENGTH_APPEND] )>>
  strip_tac
  \\ `mc_conf.target.get_pc ms2 = mc_conf.install_pc` by
   (
    fs[Abbr`jj`,asm_def]>>
    fs[encoder_correct_def,target_ok_def,target_state_rel_def]>>
    fs[jump_to_offset_def,state_rel_def]>>
    metis_tac[GSYM word_add_n2w,GSYM word_sub_def,WORD_SUB_PLUS,
         WORD_ADD_SUB])
  \\ `~(mc_conf.target.get_pc ms2 IN t1.mem_domain)` by
    (drule state_rel_special_pcs \\ simp[])
  \\ qmatch_assum_rename_tac`s1.compile cfg _ = SOME (bytes,new_cfg)`
  \\ qpat_x_assum `code_buffer_install _ _ _ _ _ = SOME _` mp_tac
  \\ simp[wordSemTheory.code_buffer_install_SOME]
  \\ strip_tac
  \\ `(t1.regs mc_conf.ptr_reg = ptrw) /\
      (t1.regs mc_conf.len_reg = lenw) /\
      (t1.regs mc_conf.ptr2_reg = s1.code_buffer.position)` by
    (fs[state_rel_def]>>
    Q.PAT_X_ASSUM `!r. word_loc_val p labs (s1.regs r) = SOME (t1.regs r)`
         (fn th =>
        MP_TAC (Q.SPEC `(mc_conf: ('a,'state,'b) machine_config).ptr_reg` th)
        \\ MP_TAC (Q.SPEC `(mc_conf: ('a,'state,'b) machine_config).len_reg` th)
        \\ MP_TAC (Q.SPEC `(mc_conf: ('a,'state,'b) machine_config).ptr2_reg` th))
    \\ Q.PAT_X_ASSUM `xx = s1.ptr_reg` (ASSUME_TAC o GSYM)
    \\ Q.PAT_X_ASSUM `xx = s1.len_reg` (ASSUME_TAC o GSYM)
    \\ Q.PAT_X_ASSUM `xx = s1.ptr2_reg` (ASSUME_TAC o GSYM)
    \\ full_simp_tac(srw_ss())[word_loc_val_def])
  \\ rfs[]
  \\ fs[asm_def,Abbr`jj`,jump_to_offset_def,upd_pc_def,FORALL_AND_THM]
  \\ sg `(mc_conf.target.get_reg ms2 mc_conf.ptr_reg = t1.regs mc_conf.ptr_reg) /\
      (mc_conf.target.get_reg ms2 mc_conf.len_reg = t1.regs mc_conf.len_reg) /\
      !a. a IN mem_addresses mc_conf ==>
          (mc_conf.target.get_byte ms2 a = t1.mem a)`
  >- (
    qpat_x_assum `!k. _` (strip_assume_tac o SPEC_ALL)
    \\ gvs[asmPropsTheory.target_state_rel_def,asm_def,jump_to_offset_def,
           asmSemTheory.upd_pc_def]
    \\ unabbrev_all_tac \\ full_simp_tac(srw_ss())[state_rel_def,asm_def,
         jump_to_offset_def,asmSemTheory.upd_pc_def,AND_IMP_INTRO]
    \\ rpt strip_tac
    \\ qpat_x_assum
         `!i. i < mc_conf.target.config.reg_count /\ _ ==> _ = t1.regs i`
         match_mp_tac
    \\ full_simp_tac(srw_ss())[reg_ok_def])
  \\ `read_ffi_bytearray mc_conf mc_conf.ptr_reg mc_conf.len_reg ms2 = SOME bytes` by
    (fs[read_ffi_bytearray_def]
     \\ imp_res_tac read_bytearray_state_rel \\ fs[])
  \\ sg `target_state_rel mc_conf.target
      (t1 with  <| regs := (s1.ptr_reg =+ t1.regs s1.ptr2_reg)
                            (λa. get_reg_value (s1.cc_regs 0 a) (t1.regs a) I);
                    fp_regs := (λn. s1.cc_fp_regs 0 n);
                    mem := asm_write_bytearray (t1.regs s1.ptr2_reg) bytes t1.mem;
                    pc := t1.regs s1.link_reg |>)
      (mc_conf.install_interfer 0 (bytes,ms2))`
  >- (
    qspecl_then [`mc_conf`,`mc_conf`,`ms1`,`s1`,`ms2`,`l''`,`t1`,`bytes`] mp_tac
       oracle_tie_install_residues
    \\ impl_tac
    >- (
      fs[]
      \\ rpt conj_tac
      >- (disj1_tac \\ drule state_rel_special_pcs \\ fs[state_rel_def]
          \\ metis_tac[])
      \\ fs[state_rel_def]
      \\ qpat_x_assum `p + -n2w (2 * ffi_offset) = _` (fn th => rewrite_tac[GSYM th])
      \\ qpat_x_assum `p + -n2w ffi_offset = _` (fn th => rewrite_tac[GSYM th])
      \\ rfs[good_dimindex_def,ffi_offset_def]
      \\ EVAL_TAC
      \\ simp[dimword_def]
    )
    \\ `mc_conf.ptr_reg = s1.ptr_reg` by fs[state_rel_def]
    \\ qpat_x_assum `mc_conf.ptr_reg = s1.ptr_reg` $ rewrite_tac o single
    \\ strip_tac
    \\ pop_assum $ rewrite_tac o single
    \\ pop_assum $ rewrite_tac o single
    \\ once_rewrite_tac[UPDATE_COND_SELF]
    \\ fs[state_rel_def]
    \\ first_x_assum irule
    \\ conj_tac >- first_assum ACCEPT_TAC
    \\ conj_tac >- (qexists_tac `mc_conf.malloc_state` \\ fs[]
                    \\ metis_tac[mem_addresses_def])
    \\ conj_tac
    >- (
      qpat_x_assum `∀r. word_loc_val p labs (read_reg r s1) = SOME (t1.regs r)`
            (qspec_then `s1.link_reg` mp_tac) \\ simp [] \\ strip_tac
      \\ rename [`word_loc_val p labs (Loc l1 l2) = SOME (t1.regs r1)`]
      \\ full_simp_tac(srw_ss())[word_loc_val_def]
      \\ Cases_on `lab_lookup l1 l2 labs` \\ full_simp_tac(srw_ss())[]
      \\ first_x_assum (qspecl_then [`l1`,`l2`] mp_tac) \\ fs [] \\ rw []
      \\ `aligned mc_conf.target.config.code_alignment p` by
             fs [alignmentTheory.aligned_bitwise_and]
      \\ qpat_x_assum `_ = t1.regs r1` (fn th => rewrite_tac [GSYM th])
      \\ simp [ONCE_REWRITE_RULE [WORD_ADD_COMM] alignmentTheory.aligned_add_sub]
      \\ drule all_enc_ok_aligned_pos_val \\ simp []
      \\ disch_then match_mp_tac \\ fs []
      \\ metis_tac[has_odd_inst_alignment]
    )
    \\ sg `t1.pc + -n2w (2 * ffi_offset + pos_val s1.pc 0 code2) =
           p + -n2w (2 * ffi_offset)`
    >- (
      `t1.pc = p + n2w (pos_val s1.pc 0 code2)` by fs[state_rel_def]
      \\ pop_assum $ rewrite_tac o single
      \\ simp[GSYM word_add_n2w, WORD_NEG_ADD]
      \\ qpat_x_assum `p + -n2w (2 * ffi_offset) = mc_conf.install_pc`
           (fn th => rewrite_tac[GSYM th])
      \\ CONV_TAC wordsLib.WORD_ARITH_CONV
      \\ rewrite_tac[WORD_ADD_RINV]
    )
    \\ pop_assum (fn th => rewrite_tac[GSYM th])
    \\ first_assum ACCEPT_TAC)
  \\ qmatch_assum_abbrev_tac`target_state_rel _ t2 ms12`
  \\ qpat_assum`s1.compile _ _ = _`mp_tac
  \\ `s1.compile = compile_lab mc_conf.target.config` by fs[state_rel_def]
  \\ pop_assum SUBST1_TAC
  \\ simp[compile_lab_def]
  \\ pairarg_tac \\ simp[]
  \\ qmatch_assum_abbrev_tac`s1.compile cfg new_code = _`
  \\ TOP_CASE_TAC
  \\ split_pair_case_tac \\ fs[]
  \\ strip_tac
  \\ first_x_assum(qspecl_then
      [`mc_conf with install_interfer := shift_seq 1 mc_conf.install_interfer`,
       `code2 ++ sec_list`,
       `new_cfg.labels`,`t2`,`ms12`]mp_tac)
  \\ impl_tac
  >- (
     `w2n lenw = LENGTH bytes` by (imp_res_tac read_bytearray_LENGTH \\ simp[]) \\
     `n2w (LENGTH bytes) = lenw` by
       (qpat_x_assum `w2n lenw = _` (fn th => rewrite_tac[GSYM th]) \\ simp[]) \\
     conj_tac >- (
       sg `oracle_tie mc_conf ms2 s1`
       >- (
         qspecl_then [`mc_conf`,`mc_conf`,`ms1`,`s1`,`ms2`,`l''`] mp_tac
           oracle_tie_shift_gen
         \\ impl_tac
         >- (rpt conj_tac
             >- first_assum ACCEPT_TAC
             >- first_assum ACCEPT_TAC
             \\ simp[])
         \\ disch_then ACCEPT_TAC
       )
       \\ sg `next_interference mc_conf s1.ffi ms2 =
              SOME (InstallApp bytes ms2 (mc_conf.install_interfer 0 (bytes,ms2)),
                    mc_conf with install_interfer := shift_seq 1 mc_conf.install_interfer,
                    s1.ffi)`
       >- (
         irule next_interference_install
         \\ simp[]
         \\ conj_tac
         >- (fs[state_rel_def]
             \\ qpat_x_assum `p + -n2w (2 * ffi_offset) = _`
                  (fn th => rewrite_tac[GSYM th])
             \\ qpat_x_assum `p + -n2w ffi_offset = _` (fn th => rewrite_tac[GSYM th])
             \\ rfs[good_dimindex_def,ffi_offset_def]
             \\ EVAL_TAC
             \\ simp[dimword_def])
         \\ disj1_tac \\ fs[state_rel_def]
       )
       >- (
         simp[Abbr`ms12`]
         \\ irule oracle_tie_install_next
         \\ qpat_assum `next_interference mc_conf _ _ = _` (irule_at Any)
         \\ simp[]
         \\ first_assum ACCEPT_TAC
       )
     )
     \\ fs[ELIM_UNCURRY]
     \\ pop_assum $ assume_tac o GSYM
     \\ fs[state_rel_def,Abbr`t2`,Abbr`ms12`]
     \\ reverse $ rfs[no_install_or_no_share_mem_def]
     >- (
       fs[no_install_def,asm_fetch_def] >>
       drule code_similar_IMP_asm_fetch_aux_line_similar >>
       disch_then $ qspec_then `s1.pc` assume_tac >>
       gvs[DefnBase.one_line_ify NONE line_similar_def,OPTREL_def] >>
       pop_assum mp_tac >>
       TOP_CASE_TAC >>
       strip_tac >>
       gvs[]) >>
     qpat_assum `_ ==> !k. _ (s1.compile_oracle k)`
       (drule_then $ qspec_then`0` mp_tac)>>
     qpat_assum`s1.compile_oracle 0 = _` SUBST1_TAC>>
     SIMP_TAC (srw_ss()) [] >>
     strip_tac>>
     drule remove_labels_thm >> impl_tac>-
       (fs[good_code_def]>>
       rw[]>>fs[]>>
       Cases_on`lab_lookup l1' l2 cfg.labels`>>
       fs[]>>
       metis_tac[])>>
    strip_tac >>
    fs[]>>rfs[] >>
    drule_all code_similar_IMP_both_no_share_mem >>
    strip_tac >>
    `no_share_mem_inst (code2 ++ sec_list)` by (
      irule no_share_mem_APPEND >>
      simp[]) >>
    simp[] >>
    `~(no_install (code2 ++ sec_list))` by (
      irule $ SRULE[Once $ DECIDE ``(B ==> A) <=> (~A ==> ~B)``] $
        cj 1 no_install_APPEND_IMP >>
      simp[no_install_def] >>
      rev_drule code_similar_IMP_asm_fetch_aux_line_similar >>
      disch_then $ qspec_then `s1.pc` (assume_tac o
        SRULE[DefnBase.one_line_ify NONE OPTREL_def,
          DefnBase.one_line_ify NONE line_similar_def]) >>
      gvs[asm_fetch_def] >>
      pop_assum mp_tac >>
      TOP_CASE_TAC >>
      strip_tac >>
      var_eq_tac >>
      metis_tac[])
    \\ conj_tac >- (
      fs[read_ffi_bytearrays_def, read_ffi_bytearray_def, shift_seq_def]
      \\ rw[] \\ first_x_assum irule
      \\ rw[] \\ qexistsl [‘bytes'’,‘bytes2’,‘mst’,‘new_st’,‘st’] \\ rw[]
      \\ fs[]
    )
    \\ conj_tac >- (
      fs[shift_seq_def]
      \\ rw[] \\ first_x_assum irule \\ fs[]
      \\ qexists_tac `mst` \\ fs[]
    )
    \\ conj_tac
    >- (
      fs[shift_seq_def]
      \\ rw[]
      \\ pairarg_tac \\ fs[]
      \\ conj_tac
      >- (
        rpt(first_x_assum(qspec_then`k+1`mp_tac))
        \\ simp[] ) \\
      conj_tac
      >- (
        rpt(first_x_assum(qspec_then`k+1`mp_tac))
        \\ simp[] ) \\
      strip_tac \\
      rpt(first_x_assum(qspec_then`0` assume_tac))>>
      rfs[]>>
      fs[]>>
      simp[prog_to_bytes_MAP,no_share_mem_IMP_get_shmem_info]
    )
    \\ conj_tac >- (
      rw[]>>
      metis_tac[])
    \\ conj_tac >-(
      fs[find_ffi_names_append,list_subset_def]>>
      fs[EVERY_FILTER,EVERY_MEM])
    \\ conj_tac >- (
      fs[prog_to_bytes_APPEND,EVEN_ADD]>>
      metis_tac[all_enc_ok_prog_to_bytes_EVEN])
    \\ conj_asm2_tac >- (
      `EVERY sec_labels_ok (s1.code++new_code)` by
        (fs[good_code_def]>>
        metis_tac[code_similar_sym,code_similar_sec_labels_ok])>>
      `EVERY sec_label_zero sec_list` by
        metis_tac[all_enc_ok_imp_sec_label_zero]>>
      simp[loc_to_pc_append]>>
      ntac 3 strip_tac>>
      reverse (TOP_CASE_TAC >> fs[])
      >-
        (rw[]>> first_x_assum drule>>
        strip_tac>>
        first_x_assum drule>>
        simp[pos_val_append]>>
        rw[]>>
        metis_tac[code_similar_loc_to_pc,loc_to_pc_bound])
      >>
        TOP_CASE_TAC>>fs[]>>
        first_x_assum drule>>rw[]>>
        simp[pos_val_append]>>
        rw[]
        >-
          (imp_res_tac code_similar_len_no_lab>>
          fs[]>>
          `x''=0` by fs[]>>
          simp[]>>
          simp[pos_val_acc]>>
          imp_res_tac pos_val_0>>
          simp[]>>
          metis_tac[LENGTH_prog_to_bytes2])
        >>
          imp_res_tac code_similar_len_no_lab>>
          simp[]>>
          metis_tac[LENGTH_prog_to_bytes2])
    \\ conj_tac >- (
      rw[]
      \\ reverse(rw[APPLY_UPDATE_THM])
      \\ rfs[]
      >- (
        qmatch_goalsub_rename_tac`s1.cc_regs 0 reg`
        \\ Cases_on`s1.cc_regs 0 reg`
        >- (
          simp[get_reg_value_def]
          \\ first_assum(qspec_then`reg`(CHANGED_TAC o SUBST1_TAC o SYM))
          \\ Cases_on`read_reg reg s1` \\ simp[word_loc_val_def]
          \\ match_mp_tac EQ_SYM
          \\ TOP_CASE_TAC
          >- (
            rpt(first_x_assum(qspec_then`reg`mp_tac))
            \\ simp[word_loc_val_def] )
          \\ first_x_assum drule
          \\ simp[])
        \\ simp[get_reg_value_def]
        \\ simp[word_loc_val_def] )
      \\ simp[word_loc_val_def]
      \\ fs[Abbr`new_code`]
      \\ first_x_assum (qspecl_then [`n''`,`0`,`0`] mp_tac)
      \\ simp[Once loc_to_pc_def]
      \\ imp_res_tac pos_val_0
      \\ rw[]
      \\ rfs[])
    \\ conj_tac >- (
      rw[]
      \\ `asm_write_bytearray (p + n2w (LENGTH (prog_to_bytes code2)))
            (prog_to_bytes sec_list) t1.mem a = t1.mem a` by
       (irule asm_write_bytearray_unchanged_alt
        \\ simp[] \\ rw[] \\ strip_tac
        \\ qpat_x_assum `!n. n < s1.code_buffer.space_left ==> _ IN t1.mem_domain /\ _`
             $ qspec_then `k` mp_tac
        \\ impl_tac >- fs[]
        \\ simp[GSYM word_add_n2w])
      \\ pop_assum $ rewrite_tac o single
      \\ irule word_loc_val_byte_labs_mono
      \\ qexists_tac `cfg.labels`
      \\ conj_tac >- first_assum ACCEPT_TAC
      \\ res_tac \\ fs[word_loc_val_byte_def])
    \\ conj_tac >- (
      rw[]
      \\ rename1 `nn < s1.code_buffer.space_left - _`
      \\ qpat_x_assum `!n. n < s1.code_buffer.space_left ==> _ IN t1.mem_domain /\ _`
           $ qspec_then `LENGTH (prog_to_bytes sec_list) + nn` mp_tac
      \\ impl_tac >- fs[]
      \\ simp[GSYM word_add_n2w])
    \\ conj_tac >- (
      simp[prog_to_bytes_APPEND]
      \\ irule bytes_in_mem_APPEND_asm_write_bytearray
      \\ rpt conj_tac
      >- (rw[]
          \\ qpat_x_assum `!n. n < s1.code_buffer.space_left ==> _ IN t1.mem_domain /\ _`
               $ qspec_then `j` mp_tac
          \\ impl_tac >- fs[]
          \\ simp[GSYM word_add_n2w])
      >- fs[]
      \\ fs[])
    \\ conj_tac >- (
      simp[prog_to_bytes_APPEND]
      \\ simp[GSYM word_add_n2w])
    \\ conj_tac >- simp[bytes_in_mem_def]
    \\ conj_tac >- gvs[prog_to_bytes_APPEND]
    \\ conj_tac >- (
       rw[] >>
       qpat_x_assum `!bn. bn < s1.code_buffer.space_left ==> ~(MEM _ _)` $
         qspec_then `bn + LENGTH (prog_to_bytes sec_list)` mp_tac >>
       impl_tac >- fs[] >>
       simp[GSYM word_add_n2w]
    )
    \\ conj_tac>- (
      `EVERY sec_label_zero sec_list` by
        metis_tac[all_enc_ok_imp_sec_label_zero]>>
      qmatch_assum_rename_tac `loc_to_pc ll1 ll2 s1.code = SOME xx`>>
      rfs[]>>fs[]>>
      `pos_val xx 0 (code2 ++ sec_list) = pos_val xx 0 code2` by
        (simp[pos_val_append]>>
        metis_tac[loc_to_pc_bound,code_similar_sec_labels_ok,code_similar_loc_to_pc])>>
      simp[]>>
      last_x_assum(qspecl_then[`ll1`,`ll2`,`xx`] assume_tac)>>
      last_x_assum(qspecl_then[`ll1`,`ll2`,`xx`] assume_tac)>>
      rfs[]>>
      fs[]>>
      qpat_x_assum`!r. word_loc_val _ _ _ = _` (qspec_then`s1.link_reg` assume_tac)>>
      rfs[word_loc_val_def])
    \\ conj_tac>-
      (match_mp_tac all_enc_ok_append>>
      rw[]>>fs[]>>
      match_mp_tac all_enc_ok_labs_mono
      >- metis_tac[] >>
      qexists `l1` >>
      gvs[asm_fetch_def] >>
      rev_drule code_similar_IMP_asm_fetch_aux_line_similar >>
      simp[OPTREL_def,DefnBase.one_line_ify NONE line_similar_def,AllCaseEqs()] >>
      disch_then $ qspec_then `s1.pc` assume_tac >>
      gvs[] >>
      first_x_assum mp_tac >>
      TOP_CASE_TAC >>
      strip_tac >>
      var_eq_tac >>
      drule $ GEN_ALL no_share_mem_lemma >>
      rpt strip_tac >>
      gvs[Abbr`ffi_names`] >>
      pop_assum drule >>
      impl_tac >-
      simp[no_install_or_no_share_mem_def] >>
      metis_tac[TAKE_LENGTH_ID] )
    \\ conj_tac>-
      (fs[good_code_def]>>
      metis_tac[code_similar_sec_labels_ok])
    \\ conj_tac >- metis_tac[code_similar_append]
    \\ conj_tac >-
      (gvs[share_mem_state_rel_def] >>
       share_mem_state_rel_tac)
    \\ gvs[share_mem_domain_code_rel_def] >>
       conj_tac >- gvs[no_share_mem_inst_def] >>
       rw[IN_DISJOINT] >>
       spose_not_then assume_tac >>
       gvs[asm_fetch_def] >>
       Cases_on `pc < num_pcs code2`
       >- (
         gvs[asm_fetch_aux_APPEND1,pos_val_APPEND1] >>
         first_x_assum drule_all >>
         gvs[IN_DISJOINT] >>
         metis_tac[]
       ) >>
       `?pc'. pc = num_pcs code2 + pc'` by (
         irule LESS_EQUAL_ADD >>
         decide_tac
       ) >>
       gvs[asm_fetch_aux_APPEND2] >>
       rev_drule_then (qspecl_then [`sec_list`,`pc'`] assume_tac)
         pos_val_APPEND2 >>
       gvs[] >>
       pop_assum kall_tac >>
       drule_then drule $ GEN_ALL no_share_mem_lemma >>
       impl_tac >- (
         irule code_similar_IMP_both_no_install_or_no_share_mem >>
         irule_at (Pos hd) code_similar_sym >>
         first_x_assum $ irule_at (Pos hd) >>
         simp[no_install_or_no_share_mem_def]) >>
       strip_tac >>
       drule_all $ GEN_ALL asm_fetch_aux_pos_val_SUC >>
       disch_then $ qspec_then `0` assume_tac >>
       drule_then (qspecl_then [`pc'+1`,`0`] (assume_tac o SIMP_RULE(srw_ss())[]))
         pos_val_bound >>
       qpat_x_assum `!bn. bn < s1.code_buffer.space_left ==> ~(MEM _ _)` mp_tac >>
       simp[] >>
       qexists `a + pos_val pc' 0 sec_list` >>
       simp[GSYM word_add_n2w] >>
       metis_tac[word_add_n2w,WORD_ADD_ASSOC,WORD_ADD_COMM]
  )
  >- (
    disch_then(qx_choose_then`k`strip_assume_tac)
    \\ qpat_x_assum `!k'. evaluate mc_conf _ _ _ = _`
         (qspec_then `s1.clock+k` assume_tac)
    \\ qmatch_asmsub_rename_tac`s1.clock + k + k0`
    \\ qexists_tac`k + k0` \\ fs[]
    \\ simp[Abbr`ms12`]
    \\ simp[Once evaluate_def]
    \\ fs[]
    \\ IF_CASES_TAC >- (
      drule state_rel_special_pcs \\ fs[state_rel_def] \\ metis_tac[]
    )
    \\ IF_CASES_TAC
    >- (
      fs[state_rel_def]
      \\ `F` suffices_by rw[]
      \\ pop_assum mp_tac
      \\ simp[]
      \\ rfs[good_dimindex_def,ffi_offset_def]
      \\ rpt(qpat_x_assum`_ = _.halt_pc`(mp_tac o SYM))
      \\ simp[]
      \\ EVAL_TAC
      \\ simp[dimword_def]
    )
    >- (
      rfs[apply_oracle_def,target_state_rel_def,state_rel_def,reg_ok_def]
    )
  )
QED

Resume compile_correct[Halt]:
(* Halt *)
  say "Halt"
  \\ srw_tac[][]
  \\ qmatch_assum_rename_tac `asm_fetch s1 = SOME (LabAsm Halt l1 l2 l3)`
  \\ qmatch_assum_rename_tac `asm_fetch s1 = SOME (LabAsm Halt l bytes n)`
  \\ qabbrev_tac `ffi_names = TAKE (THE (mmio_pcs_min_index mc_conf.ffi_names)) mc_conf.ffi_names`
  \\ mp_tac IMP_bytes_in_memory_Halt \\ full_simp_tac(srw_ss())[]
  \\ match_mp_tac IMP_IMP \\ strip_tac
  THEN1 (full_simp_tac(srw_ss())[state_rel_def]
         \\ imp_res_tac bytes_in_mem_IMP \\ full_simp_tac(srw_ss())[])
  \\ rpt strip_tac \\ pop_assum mp_tac
  \\ qpat_abbrev_tac `jj = asm$Jump lll` \\ rpt strip_tac
  \\ (Q.ISPECL_THEN [`mc_conf`,`t1`,`ms1`,`s1.ffi`,`jj`]mp_tac
       asm_step_IMP_evaluate_step_find_next) \\ full_simp_tac(srw_ss())[]
  \\ MATCH_MP_TAC IMP_IMP2 \\ STRIP_TAC THEN1
   (full_simp_tac(srw_ss())[state_rel_def,asm_def,LET_DEF]
    \\ full_simp_tac(srw_ss())[asm_step_def,asm_def,LET_DEF]
    \\ imp_res_tac bytes_in_mem_IMP
    \\ full_simp_tac(srw_ss())[asmSemTheory.jump_to_offset_def,
          asmSemTheory.upd_pc_def]
    \\ rev_full_simp_tac(srw_ss())[] \\ unabbrev_all_tac
    \\ full_simp_tac(srw_ss())[asmSemTheory.jump_to_offset_def,
          asmSemTheory.upd_pc_def,asm_def]
    \\ fs[asm_fetch_def]
    \\ drule_all $ GEN_ALL IMP_bytes_in_memory
    \\ strip_tac
    \\ fs[]
    \\ drule_all $ GEN_ALL IMP_ffi_entry_pcs_disjoint_LabAsm
    \\ ho_match_mp_tac (
      PURE_REWRITE_RULE [satTheory.AND_IMP] o
      PURE_REWRITE_RULE [Once CONJ_SYM] $
      GEN_ALL ffi_entry_pcs_disjoint_LENGTH_shorter )
    \\ Cases_on `j`
    \\ gvs[line_similar_def,line_ok_def,line_length_def,line_bytes_def]
    \\ gvs[enc_with_nop_thm,LENGTH_APPEND]
  )
  \\ rpt strip_tac
  \\ unabbrev_all_tac \\ full_simp_tac(srw_ss())[asm_def]
  \\ FIRST_X_ASSUM (Q.SPEC_THEN `s1.clock`mp_tac) \\ srw_tac[][]
  \\ Q.EXISTS_TAC `l'` \\ full_simp_tac(srw_ss())[]
  \\ once_rewrite_tac [evaluate_def] \\ full_simp_tac(srw_ss())[]
  \\ full_simp_tac(srw_ss())[]
  \\ `mc_conf.target.get_pc ms2 = mc_conf.halt_pc` by
   (full_simp_tac(srw_ss())
      [encoder_correct_def,target_ok_def,target_state_rel_def]
    \\ res_tac
    \\ full_simp_tac(srw_ss())[]
    \\ full_simp_tac(srw_ss())[jump_to_offset_def,asmSemTheory.upd_pc_def]
    \\ full_simp_tac(srw_ss())[state_rel_def]
    \\ rewrite_tac [GSYM word_add_n2w,GSYM word_sub_def,WORD_SUB_PLUS,
         WORD_ADD_SUB] \\ full_simp_tac(srw_ss())[])
  \\ `~(mc_conf.target.get_pc ms2 IN t1.mem_domain)` by
          (drule state_rel_special_pcs \\ simp[])
  \\ full_simp_tac(srw_ss())[state_rel_def,jump_to_offset_def,
        asmSemTheory.upd_pc_def]
  \\ Cases_on `s1.regs s1.ptr_reg` \\ full_simp_tac(srw_ss())[]
  \\ `word_loc_val p labs (s1.regs s1.ptr_reg) =
       SOME (t1.regs s1.ptr_reg)` by full_simp_tac(srw_ss())[]
  \\ Cases_on `s1.regs s1.ptr_reg`
  \\ full_simp_tac(srw_ss())[word_loc_val_def] \\ srw_tac[][]
  \\ `s1 = s2` by (Cases_on `t1.regs s1.ptr_reg = 0w`
  \\ full_simp_tac(srw_ss())[] \\ srw_tac[][]) \\ srw_tac[][]
  \\ full_simp_tac(srw_ss())
       [encoder_correct_def,target_ok_def,target_state_rel_def]
  \\ first_x_assum (qspec_then `s1.ptr_reg` mp_tac)
  \\ first_x_assum (qspec_then `s1.ptr_reg` mp_tac)
  \\ full_simp_tac(srw_ss())[reg_ok_def]
  \\ srw_tac[][] \\ full_simp_tac(srw_ss())[]
QED

Resume compile_correct[Malloc]:
  say "Malloc" >>
  qmatch_assum_rename_tac `asm_fetch s1 = SOME (LabAsm Malloc c l n)` >>
  qpat_x_assum`_ =(res,s2)` mp_tac >>
  Cases_on `read_reg s1.link_reg s1` >> fs[] >>
  Cases_on `read_reg s1.ptr_reg s1` >> fs[] >>
  rename1 `read_reg s1.ptr_reg s1 = Word sz` >>
  rename1 `read_reg s1.link_reg s1 = Loc n1 n2` >>
  Cases_on `loc_to_pc n1 n2 s1.code` >> fs[] >>
  rename1 `loc_to_pc n1 n2 s1.code = SOME new_pc` >>
  Cases_on `s1.malloc_oracle 0` >> fs[] >>
  rename1 `s1.malloc_oracle 0 = (a,cc)` >>
  strip_tac >>
  qabbrev_tac `ffi_names = TAKE (THE (mmio_pcs_min_index mc_conf.ffi_names)) mc_conf.ffi_names` >>
  mp_tac IMP_bytes_in_memory_Malloc >>
  fs[] >> impl_tac >- fs[state_rel_def] >>
  strip_tac >>
  pop_assum mp_tac >>
  qpat_abbrev_tac `jj = asm$Jump lll` \\ rpt strip_tac >>
  (Q.ISPECL_THEN [`mc_conf`,`t1`,`ms1`,`s1.ffi`,`jj`] mp_tac
       asm_step_IMP_evaluate_step_find_next) \\ full_simp_tac(srw_ss())[] >>
  impl_tac >- (
    full_simp_tac(srw_ss())[state_rel_def,asm_def,LET_DEF]
      \\ full_simp_tac(srw_ss())[asm_step_def,asm_def,LET_DEF]
      \\ imp_res_tac bytes_in_mem_IMP
      \\ full_simp_tac(srw_ss())[asmSemTheory.jump_to_offset_def,
            asmSemTheory.upd_pc_def]
      \\ rev_full_simp_tac(srw_ss())[] \\ unabbrev_all_tac
      \\ full_simp_tac(srw_ss())[asmSemTheory.jump_to_offset_def,
            asmSemTheory.upd_pc_def,asm_def]
      \\ fs[asm_fetch_def]
      \\ drule_all $ GEN_ALL IMP_bytes_in_memory
      \\ strip_tac
      \\ fs[]
      \\ drule_all $ GEN_ALL IMP_ffi_entry_pcs_disjoint_LabAsm
      \\ ho_match_mp_tac (
        PURE_REWRITE_RULE [satTheory.AND_IMP] o
        PURE_REWRITE_RULE [Once CONJ_SYM] $
        GEN_ALL ffi_entry_pcs_disjoint_LENGTH_shorter )
      \\ Cases_on `j`
      \\ gvs[line_similar_def,line_ok_def,line_length_def,line_bytes_def]
      \\ gvs[enc_with_nop_thm,LENGTH_APPEND]) >>
  strip_tac
  \\ `mc_conf.target.get_pc ms2 = mc_conf.malloc_pc` by
   (fs[Abbr`jj`,asm_def]
    \\ fs[encoder_correct_def,target_ok_def,target_state_rel_def]
    \\ fs[jump_to_offset_def,state_rel_def,malloc_rel_def]
    \\ metis_tac[GSYM word_add_n2w,GSYM word_sub_def,WORD_SUB_PLUS,
         WORD_ADD_SUB])
  \\ `~(mc_conf.target.get_pc ms2 IN t1.mem_domain)` by
    (drule state_rel_special_pcs \\ simp[])
  \\ `t1.regs s1.ptr_reg = sz` by
    (fs[state_rel_def]
     \\ qpat_x_assum `∀r. word_loc_val _ _ _ = SOME (t1.regs r)`
          (qspec_then `s1.ptr_reg` mp_tac)
     \\ fs[word_loc_val_def])
  \\ `aligned mc_conf.target.config.code_alignment (t1.regs s1.link_reg)` by
    (fs[state_rel_def]
     \\ qpat_x_assum `∀r. word_loc_val p labs _ = SOME (t1.regs r)`
          (qspec_then `s1.link_reg` mp_tac)
     \\ simp [] \\ strip_tac
     \\ full_simp_tac(srw_ss())[word_loc_val_def]
     \\ Cases_on `lab_lookup n1 n2 labs` \\ full_simp_tac(srw_ss())[]
     \\ first_x_assum (qspecl_then [`n1`,`n2`] mp_tac) \\ fs [] \\ rw []
     \\ `aligned mc_conf.target.config.code_alignment p` by
          fs [alignmentTheory.aligned_bitwise_and]
     \\ qpat_x_assum `_ = t1.regs s1.link_reg` (fn th => rewrite_tac [GSYM th])
     \\ simp [ONCE_REWRITE_RULE [WORD_ADD_COMM] alignmentTheory.aligned_add_sub]
     \\ drule all_enc_ok_aligned_pos_val \\ simp []
     \\ disch_then match_mp_tac \\ fs []
     \\ metis_tac[has_odd_inst_alignment])
  \\ `target_state_rel mc_conf.target (t1 with pc := mc_conf.malloc_pc) ms2` by
    (qpat_x_assum `!k. _` (strip_assume_tac o SPEC_ALL)
     \\ fs[Abbr`jj`,asm_def,jump_to_offset_def,asmSemTheory.upd_pc_def,
           target_state_rel_def])
  \\ `malloc_rel mc_conf p s1.mem_domain s1.malloc_state s1.malloc_arena
        s1.malloc_oracle s1.ptr_reg s1.link_reg ∧ good_dimindex (:'a) ∧
      mem_addresses mc_conf = t1.mem_domain ∧ mc_conf.ptr_reg = s1.ptr_reg` by
       fs[state_rel_def]
  \\ `malloc_ok mc_conf.malloc_arena (malloc_domain mc_conf.malloc_state) a (w2n sz) ⇔
      malloc_ok s1.malloc_arena s1.mem_domain a (w2n sz)` by
       (fs[malloc_rel_def] \\ irule malloc_ok_target_eq \\ fs[])
  \\ qabbrev_tac `ok = malloc_ok s1.malloc_arena s1.mem_domain a (w2n sz)`
  \\ qabbrev_tac `ms3 = mc_conf.malloc_interfer 0 ((if ok then a else 0w),ms2)`
  \\ `target_state_rel mc_conf.target
        (t1 with
          <|regs := (λr. if MEM r mc_conf.callee_saved_regs ∨
                            r = s1.ptr_reg ∨
                            ¬(r < mc_conf.target.config.reg_count) ∨
                            MEM r mc_conf.target.config.avoid_regs
                         then (if r = s1.ptr_reg then (if ok then a else 0w)
                               else t1.regs r)
                         else mc_conf.target.get_reg ms3 r);
            fp_regs := (λn. mc_conf.target.get_fp_reg ms3 n);
            mem := (λb. if ok ∧ byte_align b ∈ malloc_span a (w2n sz)
                        then get_byte b (cc (byte_align b))
                               mc_conf.target.config.big_endian
                        else t1.mem b);
            mem_domain := (if ok then t1.mem_domain ∪ malloc_bytes {(a,w2n sz)}
                           else t1.mem_domain);
            pc := t1.regs s1.link_reg|>) ms3` by
    (qpat_x_assum `malloc_rel _ _ _ _ _ _ _ _` mp_tac
     \\ rewrite_tac[malloc_rel_def] \\ strip_tac
     \\ first_x_assum (qspecl_then [`ms2`,`t1`,`0`,`s1.malloc_state`] mp_tac)
     \\ impl_tac >- gvs[mem_addresses_def]
     \\ gvs[Abbr`ms3`,Abbr`ok`])
  \\ drule state_rel_malloc_free_pcs \\ strip_tac
  \\ `mc_conf.malloc_oracle 0 = (a,cc)` by fs[malloc_rel_def]
  \\ `mc_conf.target.get_reg ms2 mc_conf.ptr_reg = sz` by
       (`reg_ok s1.ptr_reg mc_conf.target.config` by fs[state_rel_def]
        \\ qpat_x_assum `target_state_rel _ (t1 with pc := mc_conf.malloc_pc) _`
             mp_tac
        \\ fs[target_state_rel_def, reg_ok_def])
  \\ `oracle_tie mc_conf ms2 s1` by
       (irule oracle_tie_find_next
        \\ qpat_assum `oracle_tie _ _ _` (irule_at Any)
        \\ metis_tac[])
  \\ qabbrev_tac `mc' = mc_conf with <|
       malloc_interfer := shift_seq 1 mc_conf.malloc_interfer;
       malloc_oracle := shift_seq 1 mc_conf.malloc_oracle;
       malloc_state := if ok then (a,w2n sz) INSERT mc_conf.malloc_state
                       else mc_conf.malloc_state |>`
  \\ `next_interference mc_conf s1.ffi ms2 = SOME (MallocApp ms2 ms3, mc', s1.ffi)` by
       (qunabbrev_tac `mc'` \\ qunabbrev_tac `ms3`
        \\ irule next_interference_malloc
        \\ qpat_x_assum `mem_addresses _ = _` (fn th => rewrite_tac[th])
        \\ fs[Abbr`ok`])
  \\ drule_then drule oracle_tie_mf_step
  \\ simp[is_mf_app_def, app_post_def] \\ strip_tac
  \\ `∀k. evaluate mc_conf s1.ffi (k + 1) ms2 = evaluate mc' s1.ffi k ms3` by
       (gen_tac \\ simp[Once evaluate_def]
        \\ fs[apply_oracle_def, Abbr`mc'`, Abbr`ms3`]
        \\ `mc_conf.malloc_pc ∉ t1.mem_domain` by metis_tac[]
        \\ fs[])
  \\ `∃k ms4. evaluate mc' s1.ffi (k + s1.clock − 1) ms3 = (res,ms4,s2.ffi)`
       suffices_by
       (strip_tac
        \\ qexists_tac `k + l'`
        \\ `k + l' + s1.clock = (k + s1.clock) + l'` by decide_tac
        \\ pop_assum (fn th => rewrite_tac[th])
        \\ qpat_x_assum `∀k. evaluate mc_conf s1.ffi (k + l') ms1 = _ ∧ _`
             (qspec_then `k + s1.clock` (fn th => rewrite_tac[CONJUNCT1 th]))
        \\ `k + s1.clock = (k + s1.clock − 1) + 1` by decide_tac
        \\ pop_assum (fn th => once_rewrite_tac[th])
        \\ qpat_x_assum `∀k. evaluate mc_conf s1.ffi (k + 1) ms2 = _`
             (fn th => rewrite_tac[th])
        \\ qexists_tac `ms4` \\ first_assum ACCEPT_TAC)
  \\ Cases_on `ok` \\ RULE_ASSUM_TAC (REWRITE_RULE [])
  >- (
    qpat_x_assum `∀res' mc_conf' s2 code2' labs' t1' ms1'. _` irule
    \\ conj_tac >- fs[Abbr`mc'`]
    \\ conj_tac >- fs[]
    \\ conj_tac >- first_assum ACCEPT_TAC
    \\ conj_tac >-
      (`ms3 = app_post (MallocApp ms2 ms3)` by simp[app_post_def]
       \\ pop_assum (fn th => once_rewrite_tac[th])
       \\ irule oracle_tie_mf_next
       \\ qpat_assum `next_interference _ _ _ = _` (irule_at Any)
       \\ simp[])
    \\ qunabbrev_tac `mc'`
    \\ irule_at Any state_rel_Malloc_ok
    \\ qpat_assum `state_rel _ s1 t1 ms1` (irule_at Any)
    \\ qpat_assum `read_reg s1.link_reg s1 = _` (irule_at Any)
    \\ qpat_assum `read_reg s1.ptr_reg s1 = _` (irule_at Any)
    \\ fs[markerTheory.Abbrev_def])
  \\ qpat_x_assum `∀res' mc_conf' s2 code2' labs' t1' ms1'. _` irule
  \\ conj_tac >- fs[Abbr`mc'`]
  \\ conj_tac >- fs[]
  \\ conj_tac >- first_assum ACCEPT_TAC
  \\ conj_tac >-
    (`ms3 = app_post (MallocApp ms2 ms3)` by simp[app_post_def]
     \\ pop_assum (fn th => once_rewrite_tac[th])
     \\ irule oracle_tie_mf_next
     \\ qpat_assum `next_interference _ _ _ = _` (irule_at Any)
     \\ simp[])
  \\ qunabbrev_tac `mc'`
  \\ irule_at Any state_rel_Malloc_fail
  \\ qpat_assum `state_rel _ s1 t1 ms1` (irule_at Any)
  \\ qpat_assum `read_reg s1.link_reg s1 = _` (irule_at Any)
  \\ qpat_assum `read_reg s1.ptr_reg s1 = _` (irule_at Any)
  \\ fs[markerTheory.Abbrev_def]
  \\ qpat_x_assum `target_state_rel _ (t1 with <|regs := _; fp_regs := _;
                     mem := _; mem_domain := _; pc := _|>) _` mp_tac
  \\ simp[ETA_AX, asmPropsTheory.target_state_rel_def]
QED

Resume compile_correct[Free]:
  say "Free" >>
  qmatch_assum_rename_tac `asm_fetch s1 = SOME (LabAsm Free c l n)` >>
  qpat_x_assum`_ =(res,s2)` mp_tac >>
  Cases_on `read_reg s1.link_reg s1` >> fs[] >>
  Cases_on `read_reg s1.ptr_reg s1` >> fs[] >>
  rename1 `read_reg s1.ptr_reg s1 = Word a` >>
  rename1 `read_reg s1.link_reg s1 = Loc n1 n2` >>
  Cases_on `some m. (a,m) ∈ s1.malloc_state` >> fs[] >>
  rename1 `(some m. (a,m) ∈ s1.malloc_state) = SOME sz` >>
  Cases_on `loc_to_pc n1 n2 s1.code` >> fs[] >>
  rename1 `loc_to_pc n1 n2 s1.code = SOME new_pc` >>
  strip_tac >>
  qabbrev_tac `ffi_names = TAKE (THE (mmio_pcs_min_index mc_conf.ffi_names)) mc_conf.ffi_names` >>
  mp_tac IMP_bytes_in_memory_Free >>
  fs[] >> impl_tac >- fs[state_rel_def] >>
  strip_tac >>
  pop_assum mp_tac >>
  qpat_abbrev_tac `jj = asm$Jump lll` \\ rpt strip_tac >>
  (Q.ISPECL_THEN [`mc_conf`,`t1`,`ms1`,`s1.ffi`,`jj`] mp_tac
       asm_step_IMP_evaluate_step_find_next) \\ full_simp_tac(srw_ss())[] >>
  impl_tac >- (
    full_simp_tac(srw_ss())[state_rel_def,asm_def,LET_DEF]
    \\ full_simp_tac(srw_ss())[asm_step_def,asm_def,LET_DEF]
    \\ imp_res_tac bytes_in_mem_IMP
    \\ full_simp_tac(srw_ss())[asmSemTheory.jump_to_offset_def,
          asmSemTheory.upd_pc_def]
    \\ rev_full_simp_tac(srw_ss())[] \\ unabbrev_all_tac
    \\ full_simp_tac(srw_ss())[asmSemTheory.jump_to_offset_def,
          asmSemTheory.upd_pc_def,asm_def]
    \\ fs[asm_fetch_def]
    \\ drule_all $ GEN_ALL IMP_bytes_in_memory
    \\ strip_tac
    \\ fs[]
    \\ drule_all $ GEN_ALL IMP_ffi_entry_pcs_disjoint_LabAsm
    \\ ho_match_mp_tac (
      PURE_REWRITE_RULE [satTheory.AND_IMP] o
      PURE_REWRITE_RULE [Once CONJ_SYM] $
      GEN_ALL ffi_entry_pcs_disjoint_LENGTH_shorter )
    \\ Cases_on `j`
    \\ gvs[line_similar_def,line_ok_def,line_length_def,line_bytes_def]
    \\ gvs[enc_with_nop_thm,LENGTH_APPEND]) >>
  strip_tac
  \\ `mc_conf.target.get_pc ms2 = mc_conf.free_pc` by
   (fs[Abbr`jj`,asm_def]
    \\ fs[encoder_correct_def,target_ok_def,target_state_rel_def]
    \\ fs[jump_to_offset_def,state_rel_def,malloc_rel_def]
    \\ metis_tac[GSYM word_add_n2w,GSYM word_sub_def,WORD_SUB_PLUS,
         WORD_ADD_SUB])
  \\ `~(mc_conf.target.get_pc ms2 IN t1.mem_domain)` by
    (drule state_rel_special_pcs \\ simp[])
  \\ `t1.regs s1.ptr_reg = a` by
    (fs[state_rel_def]
     \\ qpat_x_assum `∀r. word_loc_val _ _ _ = SOME (t1.regs r)`
          (qspec_then `s1.ptr_reg` mp_tac)
     \\ fs[word_loc_val_def])
  \\ `aligned mc_conf.target.config.code_alignment (t1.regs s1.link_reg)` by
    (fs[state_rel_def]
     \\ qpat_x_assum `∀r. word_loc_val p labs _ = SOME (t1.regs r)`
          (qspec_then `s1.link_reg` mp_tac)
     \\ simp [] \\ strip_tac
     \\ full_simp_tac(srw_ss())[word_loc_val_def]
     \\ Cases_on `lab_lookup n1 n2 labs` \\ full_simp_tac(srw_ss())[]
     \\ first_x_assum (qspecl_then [`n1`,`n2`] mp_tac) \\ fs [] \\ rw []
     \\ `aligned mc_conf.target.config.code_alignment p` by
          fs [alignmentTheory.aligned_bitwise_and]
     \\ qpat_x_assum `_ = t1.regs s1.link_reg` (fn th => rewrite_tac [GSYM th])
     \\ simp [ONCE_REWRITE_RULE [WORD_ADD_COMM] alignmentTheory.aligned_add_sub]
     \\ drule all_enc_ok_aligned_pos_val \\ simp []
     \\ disch_then match_mp_tac \\ fs []
     \\ metis_tac[has_odd_inst_alignment])
  \\ `target_state_rel mc_conf.target (t1 with pc := mc_conf.free_pc) ms2` by
    (qpat_x_assum `!k. _` (strip_assume_tac o SPEC_ALL)
     \\ fs[Abbr`jj`,asm_def,jump_to_offset_def,asmSemTheory.upd_pc_def,
           target_state_rel_def])
  \\ `malloc_rel mc_conf p s1.mem_domain s1.malloc_state s1.malloc_arena
        s1.malloc_oracle s1.ptr_reg s1.link_reg ∧ good_dimindex (:'a) ∧
      mem_addresses mc_conf = t1.mem_domain ∧ mc_conf.ptr_reg = s1.ptr_reg` by
       fs[state_rel_def]
  \\ `(a,sz) ∈ s1.malloc_state` by
       (qpat_x_assum `(some m. _) = SOME sz` mp_tac
        \\ DEEP_INTRO_TAC some_intro \\ simp[])
  \\ qabbrev_tac `ms3 = mc_conf.free_interfer 0 ms2`
  \\ `target_state_rel mc_conf.target
        (t1 with
          <|regs := (λr. if MEM r mc_conf.callee_saved_regs ∨
                            ¬(r < mc_conf.target.config.reg_count) ∨
                            MEM r mc_conf.target.config.avoid_regs
                         then t1.regs r
                         else mc_conf.target.get_reg ms3 r);
            fp_regs := (λn. mc_conf.target.get_fp_reg ms3 n);
            mem_domain := mc_conf.prog_addresses ∪
                          malloc_bytes (s1.malloc_state DELETE (a,sz));
            pc := t1.regs s1.link_reg|>) ms3` by
    (qpat_x_assum `malloc_rel _ _ _ _ _ _ _ _` mp_tac
     \\ rewrite_tac[malloc_rel_def] \\ strip_tac
     \\ qpat_x_assum `∀ms2 t1 k a n mst1. _`
          (qspecl_then [`ms2`,`t1`,`0`,`a`,`sz`,`s1.malloc_state`] mp_tac)
     \\ impl_tac >- gvs[mem_addresses_def]
     \\ gvs[Abbr`ms3`])
  \\ drule state_rel_malloc_free_pcs \\ strip_tac
  \\ `mc_conf.malloc_state = s1.malloc_state` by fs[malloc_rel_def]
  \\ `mc_conf.target.get_reg ms2 mc_conf.ptr_reg = a` by
       (`reg_ok s1.ptr_reg mc_conf.target.config` by fs[state_rel_def]
        \\ qpat_x_assum `target_state_rel _ (t1 with pc := mc_conf.free_pc) _`
             mp_tac
        \\ fs[target_state_rel_def, reg_ok_def])
  \\ `oracle_tie mc_conf ms2 s1` by
       (irule oracle_tie_find_next
        \\ qpat_assum `oracle_tie _ _ _` (irule_at Any)
        \\ metis_tac[])
  \\ qabbrev_tac `mc' = mc_conf with <|
       free_interfer := shift_seq 1 mc_conf.free_interfer;
       malloc_state := mc_conf.malloc_state DELETE (a,sz) |>`
  \\ `next_interference mc_conf s1.ffi ms2 = SOME (FreeApp ms2 ms3, mc', s1.ffi)` by
       (qunabbrev_tac `mc'` \\ qunabbrev_tac `ms3`
        \\ qpat_assum `mc_conf.target.get_reg ms2 mc_conf.ptr_reg = a`
             (SUBST1_TAC o SYM)
        \\ irule next_interference_free
        \\ qpat_x_assum `mem_addresses _ = _` (fn th => rewrite_tac[th])
        \\ fs[])
  \\ drule_then drule oracle_tie_mf_step
  \\ simp[is_mf_app_def, app_post_def] \\ strip_tac
  \\ `∀k. evaluate mc_conf s1.ffi (k + 1) ms2 = evaluate mc' s1.ffi k ms3` by
       (gen_tac \\ simp[Once evaluate_def]
        \\ fs[apply_oracle_def, Abbr`mc'`, Abbr`ms3`]
        \\ `mc_conf.free_pc ∉ t1.mem_domain` by metis_tac[]
        \\ fs[])
  \\ `∃k ms4. evaluate mc' s1.ffi (k + s1.clock − 1) ms3 = (res,ms4,s2.ffi)`
       suffices_by
       (strip_tac
        \\ qexists_tac `k + l'`
        \\ `k + l' + s1.clock = (k + s1.clock) + l'` by decide_tac
        \\ pop_assum (fn th => rewrite_tac[th])
        \\ qpat_x_assum `∀k. evaluate mc_conf s1.ffi (k + l') ms1 = _ ∧ _`
             (qspec_then `k + s1.clock` (fn th => rewrite_tac[CONJUNCT1 th]))
        \\ `k + s1.clock = (k + s1.clock − 1) + 1` by decide_tac
        \\ pop_assum (fn th => once_rewrite_tac[th])
        \\ qpat_x_assum `∀k. evaluate mc_conf s1.ffi (k + 1) ms2 = _`
             (fn th => rewrite_tac[th])
        \\ qexists_tac `ms4` \\ first_assum ACCEPT_TAC)
  \\ qpat_x_assum `∀mc_conf' code2' labs' t1' ms1'. _` irule
  \\ conj_tac >- fs[Abbr`mc'`]
  \\ conj_tac >-
    (`ms3 = app_post (FreeApp ms2 ms3)` by simp[app_post_def]
     \\ pop_assum (fn th => once_rewrite_tac[th])
     \\ irule oracle_tie_mf_next
     \\ qpat_assum `next_interference _ _ _ = _` (irule_at Any)
     \\ simp[])
  \\ qunabbrev_tac `mc'`
  \\ irule_at Any state_rel_Free
  \\ qpat_assum `state_rel _ s1 t1 ms1` (irule_at Any)
  \\ qpat_assum `read_reg s1.link_reg s1 = _` (irule_at Any)
  \\ fs[markerTheory.Abbrev_def]
QED

Finalise compile_correct;

