(*
  Correctness proof for lab_to_target: the state relation and the
  instruction-level simulation lemmas
*)
Theory lab_to_target_stateProof
Ancestors
  ffi wordSem labSem labProps lab_to_target lab_filterProof asm
  asmSem asmProps targetSem targetProps backendProps mallocSem
Libs
  preamble BasicProvers

val _ = temp_delsimps ["NORMEQ_CONV"]
val _ = diminish_srw_ss ["ABBREV"]

fun say0 pfx s g = (print (pfx ^ ": " ^ s ^ "\n"); ALL_TAC g)

Theorem evaluate_ignore_clocks:
  evaluate mc_conf ffi k ms = (r1,ms1,st1) /\ r1 <> TimeOut /\
    evaluate mc_conf ffi k' ms = (r2,ms2,st2) /\ r2 <> TimeOut ==>
    (r1,ms1,st1) = (r2,ms2,st2)
Proof
  srw_tac[][] \\ imp_res_tac evaluate_add_clock \\ full_simp_tac(srw_ss())[]
  \\ pop_assum (qspec_then `k'` mp_tac)
  \\ pop_assum (qspec_then `k` mp_tac)
  \\ full_simp_tac(srw_ss())[AC ADD_ASSOC ADD_COMM]
QED

Definition sec_loc_to_pc_def:
  (sec_loc_to_pc n2 xs =
   if n2 = 0 then SOME 0
   else case xs of [] => NONE
   | (z::zs) =>
     if (?n1 k. z = Label n1 n2 k) then SOME 0
     else if is_Label z then sec_loc_to_pc n2 zs
     else OPTION_MAP SUC (sec_loc_to_pc n2 zs))
End

val sec_loc_to_pc_ind = theorem"sec_loc_to_pc_ind"

Theorem sec_loc_to_pc_cons:
   sec_loc_to_pc n2 (l::lines) =
   if n2 = 0 ∨ (∃n1 k. l = Label n1 n2 k)then SOME 0
   else OPTION_MAP (if is_Label l then I else SUC) (sec_loc_to_pc n2 lines)
Proof
  rw[Once sec_loc_to_pc_def] \\ fs[]
QED

Overload len_no_lab[local] = ``λxs. LENGTH (FILTER ($~ o is_Label) xs)``

Theorem loc_to_pc_thm:
   ∀n1 n2 ls.
     EVERY sec_labels_ok ls ⇒
     loc_to_pc n1 n2 ls =
       case ls of [] => NONE
       | (Section k xs _::ys) =>
         if n1 = k then
           case sec_loc_to_pc n2 xs of
           | NONE => OPTION_MAP ($+ (LENGTH (FILTER ($~ o is_Label) xs))) (loc_to_pc n1 n2 ys)
           | x => x
         else OPTION_MAP ($+ (LENGTH (FILTER ($~ o is_Label) xs))) (loc_to_pc n1 n2 ys)
Proof
  ho_match_mp_tac loc_to_pc_ind
  \\ rw[]
  >- rw[Once loc_to_pc_def]
  >- (
    rw[Once loc_to_pc_def]
    >- ( rw[Once sec_loc_to_pc_def] )
    \\ rw[Once sec_loc_to_pc_def]
    \\ TOP_CASE_TAC \\ fs[plus_0_I]
    \\ TOP_CASE_TAC \\ fs[]
    \\ TOP_CASE_TAC \\ fs[]
    >- ( Cases_on`h` \\ fs[] \\ fs[] )
    \\ IF_CASES_TAC \\ fs[] \\ fs[]
    \\ CASE_TAC \\ fs[]
    \\ CASE_TAC \\ fs[] )
  \\ rw[Once loc_to_pc_def]
  \\ TOP_CASE_TAC \\ fs[]
  \\ Cases_on`is_Label h`
  >- ( Cases_on`h` \\ fs[] )
  \\ simp[]
  \\ `¬(∃k. h = Label n1 n2 k)` by (CCONTR_TAC \\ fs[] \\ fs[])
  \\ simp[] \\ rfs[]
  \\ Cases_on`loc_to_pc n1 n2 ls` \\ fs[]
QED

(* -- *)

(* -- evaluate-level semantics preservation of compiler -- *)

(* relate asm step to evaluate step *)

val _ = temp_remove_rules_for_term"step";

Definition enc_with_nop_def:
  enc_with_nop enc (b:asm) bytes =
    let init = enc b in
    let step = enc (asm$Inst Skip) in
      if LENGTH step = 0 then bytes = init else
        let n = (LENGTH bytes - LENGTH init) DIV LENGTH step in
          bytes = init ++ FLAT (REPLICATE n step)
End

Theorem enc_with_nop_thm:
  enc_with_nop enc (b:asm) bytes =
      ?n. bytes = enc b ++ FLAT (REPLICATE n (enc (asm$Inst Skip)))
Proof
  fs [enc_with_nop_def,LENGTH_NIL]
  \\ IF_CASES_TAC \\ fs [FLAT_REPLICATE_NIL]
  \\ EQ_TAC \\ rw [] THEN1 metis_tac []
  \\ fs [LENGTH_APPEND,LENGTH_FLAT,map_replicate,SUM_REPLICATE]
  \\ full_simp_tac (std_ss++ARITH_ss) [GSYM LENGTH_NIL,MULT_DIV]
QED

Definition asm_step_nop_def:
  asm_step_nop bytes c s1 i s2 <=>
    bytes_in_memory s1.pc bytes s1.mem s1.mem_domain /\
    enc_with_nop c.encode i bytes /\
    (case c.link_reg of NONE => T | SOME r => s1.lr = r) /\
    (s1.be <=> c.big_endian) /\ s1.align = c.code_alignment /\
    asm i (s1.pc + n2w (LENGTH bytes)) s1 = s2 /\ ~s2.failed /\
    asm_ok i c
End

val evaluate_nop_step =
  asm_step_IMP_evaluate_step_find_next
    |> SIMP_RULE std_ss [asm_step_def]
    |> SPEC_ALL |> Q.INST [`i`|->`Inst Skip`]
    |> SIMP_RULE (srw_ss()) [asm_def,inst_def,asm_ok_def,inst_ok_def,
         Once upd_pc_def,GSYM CONJ_ASSOC]

Theorem upd_pc_with_pc[local]:
  upd_pc s1.pc s1 = s1:'a asm_state
Proof
  full_simp_tac(srw_ss())[asm_state_component_equality,upd_pc_def]
QED

Theorem evaluate_nop_steps[local]:
  !n s1 ms1 c.
      encoder_correct c.target /\
      mem_addresses c = s1.mem_domain /\
      ffi_entry_pcs_disjoint c s1
        (n * LENGTH (c.target.config.encode (Inst Skip))) /\
      bytes_in_memory s1.pc
        (FLAT (REPLICATE n (c.target.config.encode (Inst Skip)))) s1.mem
        s1.mem_domain /\
      (case c.target.config.link_reg of NONE => T | SOME r => s1.lr = r) /\
      (s1.be <=> c.target.config.big_endian) /\
      s1.align = c.target.config.code_alignment /\ ~s1.failed /\
      target_state_rel c.target (s1:'a asm_state) (ms1:'state) ==>
      ?l ms2.
        !k.
          (evaluate c io (k + l) ms1 =
           evaluate c io k ms2) /\
          (find_next_interference c io (k + l) ms1 =
           find_next_interference c io k ms2) /\
          target_state_rel c.target
            (upd_pc
              (s1.pc +
               n2w (n * LENGTH (c.target.config.encode (Inst Skip)))) s1)
            ms2
Proof
  Induct \\ full_simp_tac(srw_ss())[] THEN1
   (rpt strip_tac \\ Q.LIST_EXISTS_TAC [`0`,`ms1`]
    \\ full_simp_tac(srw_ss())[upd_pc_with_pc])
  \\ rpt strip_tac \\ full_simp_tac(srw_ss())[REPLICATE,bytes_in_memory_APPEND]
  \\ mp_tac evaluate_nop_step \\ full_simp_tac(srw_ss())[] \\ rpt strip_tac
  \\ full_simp_tac(srw_ss())[GSYM PULL_FORALL]
  \\ pop_assum mp_tac
  \\ impl_tac
  >- (
    fs[ffi_entry_pcs_disjoint_def,IN_DISJOINT,DISJOINT_SUBSET]
    \\ rw[]
    \\ last_x_assum $ qspec_then `x` assume_tac
    \\ fs[addressTheory.word_arith_lemma1,MULT_SUC]
    \\ disj2_tac
    \\ strip_tac
    \\ first_x_assum $ qspec_then `a` assume_tac
    \\ disch_then assume_tac
    \\ first_x_assum $ drule_then assume_tac
    \\ rw[]
  )
  \\ strip_tac
  \\ first_x_assum (mp_tac o
       Q.SPECL [`(upd_pc (s1.pc +
          n2w (LENGTH ((c:('a,'state,'b) machine_config).target.config.encode
            (Inst Skip)))) s1)`,`ms2`,`c`])
  \\ match_mp_tac IMP_IMP \\ strip_tac
  THEN1 (
    fs[upd_pc_def,
      ffi_entry_pcs_disjoint_def,IN_DISJOINT,DISJOINT_SUBSET]
    \\ strip_tac
    \\ last_x_assum $ qspec_then `x` assume_tac
    \\ fs[addressTheory.word_arith_lemma1,MULT_SUC]
    \\ disj2_tac
    \\ strip_tac
    \\ first_x_assum $ qspec_then `a + LENGTH (c.target.config.encode (Inst Skip))` assume_tac
    \\ disch_then assume_tac
    \\ first_x_assum $ drule_then assume_tac
    \\ rw[]
  )
  \\ rpt strip_tac
  \\ full_simp_tac(srw_ss())[upd_pc_def]
  \\ Q.LIST_EXISTS_TAC [`l'+l`,`ms2'`]
  \\ full_simp_tac std_ss [GSYM WORD_ADD_ASSOC,
       word_add_n2w,AC ADD_COMM ADD_ASSOC,MULT_CLAUSES]
  \\ full_simp_tac(srw_ss())[ADD_ASSOC] \\ rpt strip_tac
  \\ first_x_assum (mp_tac o Q.SPEC `k`)
  \\ first_x_assum (mp_tac o Q.SPEC `k+l'`)
  \\ full_simp_tac(srw_ss())[AC ADD_COMM ADD_ASSOC]
  \\ gvs [word_add_n2w]
QED

Theorem ffi_entry_pcs_disjoint_LENGTH_shorter:
!l1 l2.
  ffi_entry_pcs_disjoint c s1 l1 /\
  l2 <= l1 ==>
  ffi_entry_pcs_disjoint c s1 l2
Proof
  rpt strip_tac >>
  fs[ffi_entry_pcs_disjoint_def,IN_DISJOINT] >>
  strip_tac >>
  first_x_assum $ qspec_then `x` assume_tac >>
  fs[] >>
  disj2_tac >>
  strip_tac >>
  disch_then assume_tac >>
  first_x_assum drule >>
  rpt strip_tac >>
  fs[LE_LT1]
QED

Theorem asm_step_IMP_evaluate_step_nop:
   !c s1 ms1 io i s2 bytes.
      encoder_correct c.target /\
      mem_addresses c = s1.mem_domain /\
      ffi_entry_pcs_disjoint c s1 (LENGTH bytes) /\
      bytes_in_memory s1.pc bytes s2.mem s1.mem_domain /\
      asm_step_nop bytes c.target.config s1 i s2 /\
      s2 = asm i (s1.pc + n2w (LENGTH bytes)) s1 /\
      target_state_rel c.target (s1:'a asm_state) (ms1:'state) /\
      (!x. i <> Call x) ==>
      ?l ms2.
        !k.
          (evaluate c io (k + l) ms1 =
           evaluate c io k ms2) /\
          (find_next_interference c io (k + l) ms1 =
           find_next_interference c io k ms2) /\
          target_state_rel c.target s2 ms2 /\ l <> 0
Proof
  full_simp_tac(srw_ss())[asm_step_nop_def] \\ rpt strip_tac
  \\ (asm_step_IMP_evaluate_step_find_next
      |> SIMP_RULE std_ss [asm_step_def] |> SPEC_ALL |> mp_tac) \\ fs[]
  \\ full_simp_tac(srw_ss())[enc_with_nop_thm]
  \\ match_mp_tac IMP_IMP \\ strip_tac THEN1
   (conj_tac
    >- (
      fs[LENGTH_APPEND]
      \\ drule ffi_entry_pcs_disjoint_LENGTH_shorter
      \\ disch_then $ qspec_then `LENGTH (c.target.config.encode i)` assume_tac
      \\ fs[])
    \\ fs[bytes_in_memory_APPEND]
    \\ Cases_on `i`
    \\ fs[asm_def,upd_pc_def,jump_to_offset_def,upd_reg_def,LET_DEF,assert_def]
    \\ srw_tac[][] \\ fs[] \\ rfs[])
  \\ rpt strip_tac \\ full_simp_tac(srw_ss())[GSYM PULL_FORALL]
  \\ Cases_on `?w. i = Jump w` \\ full_simp_tac(srw_ss())[]
  THEN1 (
    full_simp_tac(srw_ss())[asm_def]
    \\ Q.LIST_EXISTS_TAC [`l`,`ms2`]
    \\ full_simp_tac(srw_ss())[])
  \\ Cases_on `?c n r w. (i = JumpCmp c n r w) /\
                  word_cmp c (read_reg n s1) (reg_imm r s1)` \\ fs[]
  THEN1 (
    srw_tac[][]
    \\ full_simp_tac(srw_ss())[asm_def]
    \\ Q.LIST_EXISTS_TAC [`l`,`ms2`]
    \\ full_simp_tac(srw_ss())[])
  \\ Cases_on `?r. (i = JumpReg r)` \\ fs[]
  THEN1 (
    srw_tac[][]
    \\ full_simp_tac(srw_ss())[asm_def,LET_DEF]
    \\ Q.LIST_EXISTS_TAC [`l`,`ms2`]
    \\ full_simp_tac(srw_ss())[]
    \\ rev_full_simp_tac(srw_ss())[])
  \\ qspecl_then
      [`n`,`asm i (s1.pc + n2w (LENGTH (c.target.config.encode i))) s1`,`ms2`,
       `c`] mp_tac evaluate_nop_steps
  \\ match_mp_tac IMP_IMP \\ strip_tac
  THEN1 (full_simp_tac(srw_ss())[] \\ rpt strip_tac
    THEN1 (
      fs[ffi_entry_pcs_disjoint_def,IN_DISJOINT]
      \\ Cases_on `i`
      \\ fs[asm_def]
      \\ rw[]
      \\ first_x_assum $ qspec_then `x` assume_tac
      \\ fs[addressTheory.word_arith_lemma1]
      \\ disj2_tac
      \\ ntac 2 strip_tac
      \\ first_x_assum drule
      \\ gvs[]
    )
    THEN1
     (Q.ABBREV_TAC
        `mm = (asm i (s1.pc + n2w (LENGTH (c.target.config.encode i))) s1).mem`
      \\ full_simp_tac(srw_ss())[Once (asm_mem_ignore_new_pc |> Q.SPECL [`i`,`0w`])]
      \\ `!w. (asm i w s1).pc = w` by (Cases_on `i` \\ full_simp_tac(srw_ss())[asm_def,upd_pc_def])
      \\ full_simp_tac(srw_ss())[bytes_in_memory_APPEND])
    \\ metis_tac [asm_failed_ignore_new_pc])
  \\ rpt strip_tac \\ full_simp_tac(srw_ss())[GSYM PULL_FORALL]
  \\ Q.LIST_EXISTS_TAC [`l+l'`,`ms2'`]
  \\ full_simp_tac(srw_ss())[PULL_FORALL] \\ strip_tac
  \\ qpat_x_assum `!k. evaluate _ io _ ms2 = _ /\ _` (mp_tac o Q.SPEC `k:num`)
  \\ qpat_x_assum `!k. evaluate _ io _ ms1 = _ /\ _` (mp_tac o Q.SPEC `k+l':num`)
  \\ rpt strip_tac \\ full_simp_tac(srw_ss())[AC ADD_COMM ADD_ASSOC]
  \\ full_simp_tac(srw_ss())[]
  \\ qpat_x_assum `target_state_rel c.target xx yy` mp_tac
  \\ match_mp_tac (METIS_PROVE [] ``(x = z) ==> (f x y ==> f z y)``)
  \\ Cases_on `i` \\ full_simp_tac(srw_ss())[asm_def]
  \\ full_simp_tac(srw_ss())[LENGTH_FLAT,SUM_REPLICATE,map_replicate]
  \\ full_simp_tac std_ss [GSYM WORD_ADD_ASSOC,word_add_n2w]
  \\ fs [GSYM word_add_n2w]
  THEN1 (Cases_on `i'` \\ full_simp_tac(srw_ss())[inst_def,upd_pc_def]
    \\ full_simp_tac std_ss [GSYM WORD_ADD_ASSOC,word_add_n2w])
  \\ full_simp_tac(srw_ss())[jump_to_offset_def,upd_pc_def]
  \\ full_simp_tac std_ss [GSYM WORD_ADD_ASSOC,word_add_n2w]
QED

(* define relation between labSem and targetSem states *)

Definition lab_lookup_def:
  lab_lookup k1 k2 labs =
    case lookup k1 labs of
    | NONE => NONE
    | SOME f => lookup k2 f
End

Theorem lab_lookup_IMP:
  (lab_lookup l1 l2 labs = SOME x) ==>
    (find_pos (Lab l1 l2) labs = x)
Proof
  full_simp_tac(srw_ss())[lab_lookup_def,find_pos_def,lookup_any_def]
  \\ BasicProvers.EVERY_CASE_TAC
QED

Definition labs_domain_def:
  labs_domain labs = { (n1, n2) | lab_lookup n1 n2 labs ≠ NONE }
End

Theorem labs_domain_LN[simp]:
   labs_domain LN = {}
Proof
  EVAL_TAC \\ rw[lookup_def]
QED

Theorem labs_domain_insert:
   k ∉ domain labs ⇒
   labs_domain (insert k s labs) = IMAGE (λn2. (k,n2)) (domain s) ∪ labs_domain labs
Proof
  rw[labs_domain_def,lab_lookup_def, lookup_insert, EXTENSION, EQ_IMP_THM]
  \\ fs[case_eq_thms] \\ fs[domain_lookup]
  \\ metis_tac[NOT_SOME_NONE,option_CASES]
QED


Definition has_odd_inst_def:
  (has_odd_inst [] = F) /\
  (has_odd_inst ((Section k [] md)::xs) = has_odd_inst xs) /\
  (has_odd_inst ((Section k (y::ys) md)::xs) <=>
     ~EVEN (line_length y) \/ has_odd_inst ((Section k ys md)::xs))
End

Definition line_similar_def:
  (line_similar (Label k1 k2 l) (Label k1' k2' l') <=> (k1 = k1') /\ (k2 = k2')) /\
  (line_similar (Asm b bytes l) (Asm b' bytes' l') <=> (b = b')) /\
  (line_similar (LabAsm a w bytes l) (LabAsm a' w' bytes' l') <=> (a = a')) /\
  (line_similar _ _ <=> F)
End

val line_similar_ind = theorem"line_similar_ind";

Definition code_similar_def:
  (code_similar [] [] = T) /\
  (code_similar ((Section s1 lines1 _)::rest1) ((Section s2 lines2 _)::rest2) <=>
     code_similar rest1 rest2 /\
     EVERY2 line_similar lines1 lines2 /\ (s1 = s2)) /\
  (code_similar _ _ = F)
End

val code_similar_ind = theorem "code_similar_ind";

Theorem line_similar_sym:
   line_similar l1 l2 ⇒ line_similar l2 l1
Proof
  Cases_on`l1`>>Cases_on`l2`>>EVAL_TAC>>srw_tac[][]
QED

Theorem code_similar_sym:
   ∀code1 code2. code_similar code1 code2 ⇒ code_similar code2 code1
Proof
  Induct >> simp[code_similar_def]
  >> Cases_on`code2`>>simp[code_similar_def]
  >> Cases >> simp[code_similar_def]
  >> Cases_on`h` >> simp[code_similar_def]
  >> srw_tac[][]
  >> match_mp_tac (GEN_ALL (MP_CANON EVERY2_sym))
  >> metis_tac[line_similar_sym]
QED

Theorem line_similar_refl[simp]:
   ∀l. line_similar l l
Proof
  Cases >> EVAL_TAC
QED

Theorem code_similar_refl[simp]:
   ∀code. code_similar code code
Proof
  Induct >> simp[code_similar_def] >>
  Cases >> simp[code_similar_def] >>
  match_mp_tac EVERY2_refl >> simp[]
QED

Theorem line_similar_trans:
  line_similar x y /\ line_similar y z ==> line_similar x z
Proof
  Cases_on `x` \\ Cases_on `y` \\ Cases_on `z` \\ fs[line_similar_def]
QED

Theorem code_similar_trans:
   !c1 c2 c3. code_similar c1 c2 /\ code_similar c2 c3 ==> code_similar c1 c3
Proof
  HO_MATCH_MP_TAC code_similar_ind \\ fs [] \\ rw []
  \\ Cases_on `c3` \\ fs [code_similar_def] \\ rw []
  \\ Cases_on `h` \\ fs [code_similar_def] \\ rw []
  \\ metis_tac [line_similar_trans,LIST_REL_trans]
QED

Theorem code_similar_nil:
   (code_similar [] l ⇔ l = []) ∧
   (code_similar l [] ⇔ l = [])
Proof
   Cases_on`l`>>EVAL_TAC
QED

Theorem code_similar_append:
  ∀l1 l2 r1 r2.
    code_similar l1 l2 ∧
    code_similar r1 r2 ⇒
    code_similar (l1++r1) (l2++r2)
Proof
  ho_match_mp_tac code_similar_ind>>fs[code_similar_def]
QED

Theorem line_similar_sec_label_ok:
    ∀l1 l2.
  EVERY (sec_label_ok s) l1 /\
  LIST_REL line_similar l1 l2 ⇒
  EVERY (sec_label_ok s) l2
Proof
  Induct>>rw[]>>
  fs[]>>
  Cases_on`h`>>Cases_on`y`>>fs[line_similar_def]
QED

Theorem code_similar_sec_labels_ok:
    ∀c1 c2.
  EVERY sec_labels_ok c1 ∧
  code_similar c1 c2 ⇒
  EVERY sec_labels_ok c2
Proof
  ho_match_mp_tac code_similar_ind>>fs[code_similar_def]>>rw[]>>
  fs[]>>
  metis_tac[line_similar_sec_label_ok]
QED

Theorem line_similar_len_no_lab:
    ∀l1 l2.
  LIST_REL line_similar l1 l2 ⇒
  len_no_lab l1 = len_no_lab l2
Proof
  Induct>>rw[]>>
  res_tac>>fs[]>>
  Cases_on`h`>> Cases_on`y`>>fs[line_similar_def]
QED

Theorem code_similar_len_no_lab:
    ∀(c1:labLang$prog) (c2:labLang$prog).
  code_similar c1 c2 ⇒
  MAP (len_no_lab ∘ Section_lines) c1 =
  MAP (len_no_lab ∘ Section_lines) c2
Proof
  recInduct code_similar_ind>>
  fs[code_similar_def]>>rw[]>>
  metis_tac[line_similar_len_no_lab]
QED

Definition word_loc_val_def:
  (word_loc_val p labs (Word w) = SOME w) /\
  (word_loc_val p labs (Loc k1 k2) =
     case lab_lookup k1 k2 labs of
     | NONE => NONE
     | SOME q => SOME (p + n2w q))
End

Definition has_io_name_def:
  (has_io_name index [] = F) /\
  (has_io_name index ((Section k [] md)::xs) = has_io_name index xs) /\
  (has_io_name index ((Section k (y::ys) md)::xs) <=>
     has_io_name index ((Section k ys md)::xs) \/
     case y of LabAsm (CallFFI i) _ _ _ => (i = index) | _ => F)
End

val has_io_name_ind = theorem"has_io_name_ind"

Definition word_loc_val_byte_def:
  word_loc_val_byte p labs m a be =
    case word_loc_val p labs (m (byte_align a)) of
    | SOME w => SOME (get_byte a w be)
    | NONE => NONE
End

Definition line_ok_def:
  (line_ok (c:asm_config) labs ffis pos (Label _ _ l) <=>
     EVEN pos /\ (l = 0)) /\
  (line_ok c labs ffis pos (Asm b bytes l) <=>
     enc_with_nop c.encode (compile_shmem b) bytes /\
     (LENGTH bytes = l) /\ asm_ok (compile_shmem b) c) /\
  (line_ok c labs ffis pos (LabAsm Halt w bytes l) <=>
     let w1 = -& (pos + ffi_offset) in
       enc_with_nop c.encode (Jump w1) bytes /\
       (LENGTH bytes = l) /\ asm_ok (Jump w1) c) /\
  (line_ok c labs ffis pos (LabAsm Install w bytes l) <=>
     let w1 = -& (pos + 2 * ffi_offset) in
       enc_with_nop c.encode (Jump w1) bytes /\
       (LENGTH bytes = l) /\ asm_ok (Jump w1) c) /\
  (line_ok c labs ffis pos (LabAsm Malloc w bytes l) <=>
     let w1 = -& (pos + 3 * ffi_offset) in
       enc_with_nop c.encode (Jump w1) bytes /\
       (LENGTH bytes = l) /\ asm_ok (Jump w1) c) /\
  (line_ok c labs ffis pos (LabAsm Free w bytes l) <=>
     let w1 = -& (pos + 4 * ffi_offset) in
       enc_with_nop c.encode (Jump w1) bytes /\
       (LENGTH bytes = l) /\ asm_ok (Jump w1) c) /\
  (line_ok c labs ffis pos (LabAsm (CallFFI index) w bytes l) <=>
     let w1 = -& (pos + (5 + get_ffi_index ffis (ExtCall index)) * ffi_offset) in
       enc_with_nop c.encode (Jump w1) bytes /\
       (LENGTH bytes = l) /\ asm_ok (Jump w1) c) /\
  (line_ok c labs ffis pos (LabAsm (Call v24) w bytes l) <=>
     F (* Call not yet supported *)) /\
  (line_ok c labs ffis pos (LabAsm a w bytes l) <=>
     case get_label a of Lab l1 l2 =>
     (case lab_lookup l1 l2 labs of
       NONE => F
     | SOME t =>
     let w1 = &t - &pos in
       enc_with_nop c.encode (lab_inst w1 a) bytes /\
       (LENGTH bytes = l) /\ asm_ok (lab_inst w1 a) c))
End

val line_ok_ind = theorem"line_ok_ind";

Definition lines_ok_def:
  (lines_ok c labs ffis pos [] = T) ∧
  (lines_ok c labs ffis pos (y::ys) ⇔
   line_ok c labs ffis pos y ∧
   lines_ok c labs ffis (pos + line_length y) ys)
End

Definition all_enc_ok_def:
  (all_enc_ok c labs ffis pos [] = T) /\
  (all_enc_ok c labs ffis pos ((Section k [] md)::xs) <=>
     EVEN pos /\ all_enc_ok c labs ffis pos xs) /\
  (all_enc_ok c labs ffis pos ((Section k (y::ys) md)::xs) <=>
     line_ok c labs ffis pos y /\
     all_enc_ok c labs ffis (pos + line_length y) ((Section k ys md)::xs))
End

val all_enc_ok_ind = theorem"all_enc_ok_ind";

Theorem all_enc_ok_cons:
   ∀ls pos.
   all_enc_ok c labs ffis pos (Section k ls md::xs) ⇔
   all_enc_ok c labs ffis (pos + SUM (MAP line_length ls)) xs ∧
   EVEN (pos + SUM (MAP line_length ls)) ∧
   lines_ok c labs ffis pos ls
Proof
  Induct >> srw_tac[][all_enc_ok_def,lines_ok_def] >>
  simp[] >> metis_tac[]
QED

Definition pos_val_def:
  (pos_val i pos [] = (pos:num)) /\
  (pos_val i pos ((Section k [] md)::xs) = pos_val i pos xs) /\
  (pos_val i pos ((Section k (y::ys) md)::xs) =
     if is_Label y
     then pos_val i (pos + line_length y) ((Section k ys md)::xs)
     else if i = 0:num then pos
          else pos_val (i-1) (pos + line_length y) ((Section k ys md)::xs))
End

val pos_val_ind = theorem"pos_val_ind";

Theorem pos_val_0:
   !xs c enc labs ffis pos.
      all_enc_ok c labs ffis pos xs ==> (pos_val 0 pos xs = pos)
Proof
  Induct \\ full_simp_tac(srw_ss())[pos_val_def] \\ Cases_on `h`
  \\ Induct_on `l` \\ full_simp_tac(srw_ss())[pos_val_def,all_enc_ok_def]
  \\ rpt strip_tac  \\ res_tac  \\ srw_tac[][]
  \\ Cases_on `h` \\ full_simp_tac(srw_ss())[line_ok_def,line_length_def,is_Label_def]
QED

Definition sec_pos_val_def:
  (sec_pos_val i pos [] = NONE) ∧
  (sec_pos_val i pos (y::ys) =
   if is_Label y then
     sec_pos_val i (pos + line_length y) ys
   else if i = 0n then SOME pos
   else sec_pos_val (i-1) (pos + line_length y) ys)
End

Theorem sec_pos_val_too_big:
   ∀i pos lines.
    LENGTH (FILTER ($~ o is_Label) lines) ≤ i ⇒ sec_pos_val i pos lines = NONE
Proof
  Induct_on`lines` \\ rw[sec_pos_val_def]
QED

Theorem EVERY_is_Label_sec_pos_val:
   ∀n pos lines. EVERY is_Label lines ⇒ sec_pos_val n pos lines = NONE
Proof
  Induct_on`lines` \\ rw[sec_pos_val_def]
QED

Theorem pos_val_thm0[local]:
  ∀i pos acc.
    pos_val i pos acc =
      case acc of [] => pos
      | Section k s _ :: ss =>
        case sec_pos_val i pos s of NONE =>
        pos_val (i - LENGTH (FILTER ($~ o is_Label) s)) (pos + SUM (MAP line_length s)) ss
        | SOME x => x
Proof
  ho_match_mp_tac pos_val_ind
  \\ rw[pos_val_def,sec_pos_val_def,ADD1]
QED

Theorem pos_val_thm:
   (pos_val i pos [] = pos) ∧
   (pos_val i pos (Section k s md::ss) =
    case sec_pos_val i pos s of NONE =>
      pos_val (i - LENGTH (FILTER ($~ o is_Label) s)) (pos + SUM (MAP line_length s)) ss
    | SOME x => x)
Proof
  rw[Once pos_val_thm0] \\ rw[Once pos_val_thm0]
QED

Definition good_code_def:
  good_code c labs code ⇔
   EVERY sec_ends_with_label code /\
   EVERY sec_labels_ok code /\
   ALL_DISTINCT (MAP Section_num code) /\
   EVERY (ALL_DISTINCT o extract_labels o Section_lines) code /\
   DISJOINT (domain labs) (set (MAP Section_num code)) ∧
   restrict_nonzero (get_labels code) ⊆ get_code_labels code ∪ labs_domain labs ∧
   all_enc_ok_pre c code
End

Definition num_pcs_def:
  num_pcs [] = (0:num) /\
  num_pcs ((Section _ [] md)::rest) = num_pcs rest /\
  num_pcs ((Section k (x::xs) md)::rest) = if is_Label x
    then num_pcs ((Section k xs md)::rest)
    else 1 + num_pcs ((Section k xs md)::rest)
End

Definition share_mem_domain_code_rel_def:
  share_mem_domain_code_rel mc_conf p code2 (s1_shared_mem_domain: ('a word->bool))
  <=>
    (* whenever the pc is accessing share mem, the pc is in ffi_entry_pcs
    * after mmio_pcs_min_index and the mmio_info for it is correct *)
    (!pc op re a inst len i.
        (asm_fetch_aux pc code2 = SOME (Asm (ShareMem op re a) inst len) /\
        mmio_pcs_min_index mc_conf.ffi_names = SOME i)
        ==>
        (?index.
          i <= index /\
          find_index (p + n2w (pos_val pc 0 code2)) mc_conf.ffi_entry_pcs 0 =
            SOME index /\
          (let (name, nb) = get_memop_info op in
            EL index mc_conf.ffi_names = SharedMem name /\
            (ALOOKUP mc_conf.mmio_info index
             = SOME (nb, a, re, p + n2w (pos_val pc 0 code2 + len)))))) /\
     (* if the bytes of the instruction intersect with the ffi_entry_pcs,
     * it must be fetching ShareMem instruction *)
    (!pc line.
      asm_fetch_aux pc code2 = SOME line /\
      (!op re a inst len. line <> Asm (ShareMem op re a) inst len) ==>
      DISJOINT (set mc_conf.ffi_entry_pcs)
        {p + n2w a + n2w (pos_val pc 0 code2) |
          a < LENGTH (line_bytes line)}) /\
     (* restriction for shared memory domain *)
     (!a.
        byte_align a IN s1_shared_mem_domain ==>
        a IN s1_shared_mem_domain) /\
     (mc_conf.shared_addresses = s1_shared_mem_domain)
End

Definition share_mem_state_rel_def:
  share_mem_state_rel mc_conf (s1:('a, lab_to_target$config,'ffi) labSem$state) t1 ms1 <=>
     (* ffi interfers for mapped read/write are ok *)
     (!ms2 k index new_bytes t1 nb ad offs re pc' ad' st new_st i mst.
      mmio_pcs_min_index mc_conf.ffi_names = SOME i /\
      i <= index /\ index < LENGTH mc_conf.ffi_names /\
      call_FFI_rel^* s1.ffi st /\
      ALOOKUP mc_conf.mmio_info index = SOME (nb,Addr ad offs,re,pc') /\
      (mc_conf.prog_addresses ∪ malloc_bytes mst = t1.mem_domain) ∧
      malloc_domain mst ⊆ mc_conf.malloc_arena ∧
      ad' = mc_conf.target.get_reg ms2 ad + i2w offs /\ (* eval the address value *)
      target_state_rel mc_conf.target
        (t1 with pc := EL index mc_conf.ffi_entry_pcs) ms2 ==>
      (∃op. EL index mc_conf.ffi_names = SharedMem op /\
         (case op of
          | MappedRead =>
        (* If we are doing mapped read, and addresses are fine *)
         ((if nb = 0w
          then (w2n ad' MOD (dimindex (:'a) DIV 8)) = 0 else T) ∧
         (ad' IN mc_conf.shared_addresses) /\
         is_valid_mapped_read (mc_conf.target.get_pc ms2) nb (Addr ad offs) re pc'
           mc_conf.target ms2 mc_conf.prog_addresses /\
         call_FFI st (SharedMem MappedRead)
           [nb]
           (word_to_bytes ad' F) =
           FFI_return new_st new_bytes ==>
          target_state_rel mc_conf.target
            (t1 with
            <|pc := pc'
              ; regs := (\n. if n = re then
                   (word_of_bytes F 0w new_bytes) else t1.regs n)|>)
              (mc_conf.ffi_interfer k (index,new_bytes,ms2)))
          | MappedWrite =>
        (* If we are doing mapped write, and the addresses are fine *)
         ((if nb = 0w
           then (w2n ad' MOD (dimindex (:'a) DIV 8)) = 0 else T) /\
          (ad' IN mc_conf.shared_addresses) /\
          is_valid_mapped_write (mc_conf.target.get_pc ms2) nb (Addr ad offs) re pc'
            mc_conf.target ms2 mc_conf.prog_addresses /\
         call_FFI st (SharedMem MappedWrite)
          [nb]
          ((let w = mc_conf.target.get_reg ms2 re in
              if nb = 0w then word_to_bytes w F
              else word_to_bytes_aux (w2n nb) w F)
           ++ (word_to_bytes ad' F)) =
          FFI_return new_st new_bytes ==>
          target_state_rel mc_conf.target
            (t1 with pc := pc')
            (mc_conf.ffi_interfer k (index,new_bytes,ms2)))
    ))) /\
   (* requirements for location of share memory access pcs *)
   (!index i. mmio_pcs_min_index mc_conf.ffi_names = SOME i /\
      index < LENGTH mc_conf.ffi_names /\ i <= index ==>
      mc_conf.halt_pc <> (EL index mc_conf.ffi_entry_pcs) /\
      mc_conf.install_pc <> (EL index mc_conf.ffi_entry_pcs) /\
      mc_conf.malloc_pc <> (EL index mc_conf.ffi_entry_pcs) /\
      mc_conf.free_pc <> (EL index mc_conf.ffi_entry_pcs))
End

Definition no_install_or_no_share_mem_def:
  no_install_or_no_share_mem code ffi_names <=>
   (no_share_mem_inst code /\
    EVERY (\x. ∃s. x = ExtCall s) ffi_names) \/
    no_install code
End

(* The lab-level oracles record the register residues that the machine run
   starting from ms actually leaves behind: the k-th entry of each family is
   read off the k-th interference application of that family.
   This is positional, so it is kept out of state_rel and threaded through
   compile_correct separately. *)
Definition oracle_tie_def:
  oracle_tie (mc_conf:('a,'state,'b) machine_config) ms
             (s1:('a,'c,'ffi) labSem$state) ⇔
    s1.io_regs = target_io_regs mc_conf s1.ffi ms ∧
    s1.io_fp_regs = target_io_fp_regs mc_conf s1.ffi ms ∧
    s1.cc_regs = target_cc_regs mc_conf s1.ffi ms ∧
    s1.cc_fp_regs = target_cc_fp_regs mc_conf s1.ffi ms ∧
    s1.mf_regs = target_mf_regs mc_conf s1.ffi ms ∧
    s1.mf_fp_regs = target_mf_fp_regs mc_conf s1.ffi ms
End

Theorem oracle_tie_find_next:
  oracle_tie mc_conf ms1 s1 ∧
  (∀k. find_next_interference mc_conf s1.ffi (k + l) ms1 =
       find_next_interference mc_conf s1.ffi k ms2) ⇒
  oracle_tie mc_conf ms2 s1
Proof
  strip_tac
  \\ ‘next_interference mc_conf s1.ffi ms1 =
      next_interference mc_conf s1.ffi ms2’
       by (irule next_interference_shift \\ metis_tac[])
  \\ drule constructed_oracles_EQ
  \\ simp[]
  \\ strip_tac
  \\ gvs[oracle_tie_def]
QED

Theorem oracle_tie_step:
  oracle_tie mc_conf ms1 (s1:('a,'c,'ffi) labSem$state) ∧
  (∀k. find_next_interference mc_conf s1.ffi (k + l) ms1 =
       find_next_interference mc_conf s1.ffi k ms2) ∧
  (s2:('a,'c,'ffi) labSem$state).io_regs = s1.io_regs ∧
  s2.io_fp_regs = s1.io_fp_regs ∧
  s2.cc_regs = s1.cc_regs ∧ s2.cc_fp_regs = s1.cc_fp_regs ∧
  s2.mf_regs = s1.mf_regs ∧ s2.mf_fp_regs = s1.mf_fp_regs ∧
  s2.ffi = s1.ffi ⇒
  oracle_tie mc_conf ms2 s2
Proof
  strip_tac
  \\ drule_all oracle_tie_find_next
  \\ simp[oracle_tie_def]
QED

Theorem oracle_tie_ffi_step:
  oracle_tie mc_conf ms1 s1 ∧
  next_interference mc_conf s1.ffi ms1 =
    SOME (FfiApp index new_bytes ms_pre ms_post, mc', ffi') ⇒
  (∀name r.
     s1.io_regs 0 name r =
       if MEM r mc_conf.callee_saved_regs ∨
          ¬(r < mc_conf.target.config.reg_count) ∨
          MEM r mc_conf.target.config.avoid_regs
       then NONE else SOME (mc_conf.target.get_reg ms_post r)) ∧
  (∀i. s1.io_fp_regs 0 i = mc_conf.target.get_fp_reg ms_post i) ∧
  target_io_regs mc' ffi' ms_post = shift_seq 1 s1.io_regs ∧
  target_io_fp_regs mc' ffi' ms_post = shift_seq 1 s1.io_fp_regs ∧
  target_cc_regs mc' ffi' ms_post = s1.cc_regs ∧
  target_cc_fp_regs mc' ffi' ms_post = s1.cc_fp_regs ∧
  target_mf_regs mc' ffi' ms_post = s1.mf_regs ∧
  target_mf_fp_regs mc' ffi' ms_post = s1.mf_fp_regs
Proof
  strip_tac
  \\ drule constructed_oracles_ffi_step
  \\ gvs[oracle_tie_def, FUN_EQ_THM, shift_seq_def, ADD1]
  \\ metis_tac[]
QED

Theorem oracle_tie_install_step:
  oracle_tie mc_conf ms1 s1 ∧
  next_interference mc_conf s1.ffi ms1 =
    SOME (InstallApp bytes ms_pre ms_post, mc', ffi') ⇒
  (∀r.
     s1.cc_regs 0 r =
       if MEM r mc_conf.callee_saved_regs ∨ r = mc_conf.ptr_reg ∨
          ¬(r < mc_conf.target.config.reg_count) ∨
          MEM r mc_conf.target.config.avoid_regs
       then NONE else SOME (mc_conf.target.get_reg ms_post r)) ∧
  (∀i. s1.cc_fp_regs 0 i = mc_conf.target.get_fp_reg ms_post i) ∧
  target_cc_regs mc' ffi' ms_post = shift_seq 1 s1.cc_regs ∧
  target_cc_fp_regs mc' ffi' ms_post = shift_seq 1 s1.cc_fp_regs ∧
  target_io_regs mc' ffi' ms_post = s1.io_regs ∧
  target_io_fp_regs mc' ffi' ms_post = s1.io_fp_regs ∧
  target_mf_regs mc' ffi' ms_post = s1.mf_regs ∧
  target_mf_fp_regs mc' ffi' ms_post = s1.mf_fp_regs
Proof
  strip_tac
  \\ drule constructed_oracles_cc_step
  \\ gvs[oracle_tie_def, FUN_EQ_THM, shift_seq_def, ADD1]
  \\ metis_tac[]
QED

Theorem oracle_tie_ffi_next:
  oracle_tie mc_conf ms1 (s1:('a,'c,'ffi) labSem$state) ∧
  next_interference mc_conf s1.ffi ms1 =
    SOME (FfiApp index new_bytes ms_pre ms_post, mc', ffi') ∧
  (s2:('a,'c,'ffi) labSem$state).io_regs = shift_seq 1 s1.io_regs ∧
  s2.io_fp_regs = shift_seq 1 s1.io_fp_regs ∧
  s2.cc_regs = s1.cc_regs ∧ s2.cc_fp_regs = s1.cc_fp_regs ∧
  s2.mf_regs = s1.mf_regs ∧ s2.mf_fp_regs = s1.mf_fp_regs ∧
  s2.ffi = ffi' ⇒
  oracle_tie mc' ms_post s2
Proof
  strip_tac
  \\ drule_all oracle_tie_ffi_step
  \\ simp[oracle_tie_def]
QED

Theorem oracle_tie_install_next:
  oracle_tie mc_conf ms1 (s1:('a,'c,'ffi) labSem$state) ∧
  next_interference mc_conf s1.ffi ms1 =
    SOME (InstallApp bytes ms_pre ms_post, mc', ffi') ∧
  (s2:('a,'c,'ffi) labSem$state).cc_regs = shift_seq 1 s1.cc_regs ∧
  s2.cc_fp_regs = shift_seq 1 s1.cc_fp_regs ∧
  s2.io_regs = s1.io_regs ∧ s2.io_fp_regs = s1.io_fp_regs ∧
  s2.mf_regs = s1.mf_regs ∧ s2.mf_fp_regs = s1.mf_fp_regs ∧
  s2.ffi = ffi' ⇒
  oracle_tie mc' ms_post s2
Proof
  strip_tac
  \\ drule_all oracle_tie_install_step
  \\ simp[oracle_tie_def]
QED

Theorem oracle_tie_mf_step:
  oracle_tie mc_conf ms1 s1 ∧
  next_interference mc_conf s1.ffi ms1 = SOME (app, mc', ffi') ∧
  is_mf_app app ⇒
  (∀r.
     s1.mf_regs 0 r =
       if MEM r mc_conf.callee_saved_regs ∨
          ¬(r < mc_conf.target.config.reg_count) ∨
          MEM r mc_conf.target.config.avoid_regs
       then NONE else SOME (mc_conf.target.get_reg (app_post app) r)) ∧
  (∀i. s1.mf_fp_regs 0 i = mc_conf.target.get_fp_reg (app_post app) i) ∧
  target_mf_regs mc' ffi' (app_post app) = shift_seq 1 s1.mf_regs ∧
  target_mf_fp_regs mc' ffi' (app_post app) = shift_seq 1 s1.mf_fp_regs ∧
  target_io_regs mc' ffi' (app_post app) = s1.io_regs ∧
  target_io_fp_regs mc' ffi' (app_post app) = s1.io_fp_regs ∧
  target_cc_regs mc' ffi' (app_post app) = s1.cc_regs ∧
  target_cc_fp_regs mc' ffi' (app_post app) = s1.cc_fp_regs
Proof
  strip_tac
  \\ drule_all constructed_oracles_mf_step
  \\ gvs[oracle_tie_def, FUN_EQ_THM, shift_seq_def, ADD1]
  \\ metis_tac[]
QED

Theorem oracle_tie_mf_next:
  oracle_tie mc_conf ms1 (s1:('a,'c,'ffi) labSem$state) ∧
  next_interference mc_conf s1.ffi ms1 = SOME (app, mc', ffi') ∧
  is_mf_app app ∧
  (s2:('a,'c,'ffi) labSem$state).mf_regs = shift_seq 1 s1.mf_regs ∧
  s2.mf_fp_regs = shift_seq 1 s1.mf_fp_regs ∧
  s2.io_regs = s1.io_regs ∧ s2.io_fp_regs = s1.io_fp_regs ∧
  s2.cc_regs = s1.cc_regs ∧ s2.cc_fp_regs = s1.cc_fp_regs ∧
  s2.ffi = ffi' ⇒
  oracle_tie mc' (app_post app) s2
Proof
  strip_tac
  \\ drule_all oracle_tie_mf_step
  \\ simp[oracle_tie_def]
QED

Theorem oracle_tie_ExtCall_residues:
  ∀mc_conf ms1 s1 ms2 l index name bytes bytes2 new_ffi new_bytes t1.
  oracle_tie mc_conf ms1 (s1:('a,'c,'ffi) labSem$state) ∧
  (∀k. find_next_interference mc_conf s1.ffi (k + l) ms1 =
       find_next_interference mc_conf s1.ffi k ms2) ∧
  mc_conf.target.get_pc ms2 ∉ mem_addresses mc_conf DIFF set mc_conf.ffi_entry_pcs ∧
  mc_conf.target.get_pc ms2 ≠ mc_conf.halt_pc ∧
  mc_conf.target.get_pc ms2 ≠ mc_conf.install_pc ∧
  mc_conf.target.get_pc ms2 ≠ mc_conf.malloc_pc ∧
  mc_conf.target.get_pc ms2 ≠ mc_conf.free_pc ∧
  find_index (mc_conf.target.get_pc ms2) mc_conf.ffi_entry_pcs 0 = SOME index ∧
  EL index mc_conf.ffi_names = ExtCall name ∧
  ALOOKUP mc_conf.mmio_info index = NONE ∧
  read_ffi_bytearrays mc_conf ms2 = (SOME bytes, SOME bytes2) ∧
  call_FFI s1.ffi (ExtCall name) bytes bytes2 = FFI_return new_ffi new_bytes ⇒
  (λa. get_reg_value (s1.io_regs 0 (ExtCall name) a) (t1.regs a) I) =
    (λa. if MEM a mc_conf.callee_saved_regs ∨
            ¬(a < mc_conf.target.config.reg_count) ∨
            MEM a mc_conf.target.config.avoid_regs
         then t1.regs a
         else mc_conf.target.get_reg
                (mc_conf.ffi_interfer 0 (index,new_bytes,ms2)) a) ∧
  (λn. s1.io_fp_regs 0 n) =
    (λn. mc_conf.target.get_fp_reg
           (mc_conf.ffi_interfer 0 (index,new_bytes,ms2)) n)
Proof
  rpt gen_tac \\ strip_tac
  \\ `next_interference mc_conf s1.ffi ms1 =
      next_interference mc_conf s1.ffi ms2`
       by (irule next_interference_shift \\ metis_tac[])
  \\ sg `next_interference mc_conf s1.ffi ms1 =
      SOME (FfiApp index new_bytes ms2
              (mc_conf.ffi_interfer 0 (index,new_bytes,ms2)),
            mc_conf with ffi_interfer := shift_seq 1 mc_conf.ffi_interfer,
            new_ffi)`
  >- (pop_assum $ rewrite_tac o single
      \\ irule next_interference_ExtCall
      \\ simp[])
  \\ drule_all oracle_tie_ffi_step
  \\ strip_tac
  \\ conj_tac
  >- (simp[FUN_EQ_THM] \\ rw[] \\ gvs[get_reg_value_def])
  \\ simp[FUN_EQ_THM]
QED

(* The code buffer is set-up to immediately follow the current code:
  |---code---|---cb---|
*)
(* Malloc and Free: the entry points, the malloc state of the lab-level
   state (whose domain dom is kept at byte granularity), and the promises
   of the malloc and free transitions. *)
Definition malloc_rel_def:
  malloc_rel (mc_conf:('a,'state,'b) machine_config) (p:'a word) dom mst arena
             oracle ptr_reg link_reg ⇔
    ~(mc_conf.malloc_pc IN mc_conf.prog_addresses) /\
    ~(mc_conf.free_pc IN mc_conf.prog_addresses) /\
    (p - n2w (3*ffi_offset) = mc_conf.malloc_pc) /\
    (p - n2w (4*ffi_offset) = mc_conf.free_pc) /\
    (!index i. mmio_pcs_min_index mc_conf.ffi_names = SOME i /\ index < i ==>
       p - n2w ((5 + index) * ffi_offset) <> mc_conf.malloc_pc /\
       p - n2w ((5 + index) * ffi_offset) <> mc_conf.free_pc) /\
    mc_conf.malloc_oracle = oracle /\
    mc_conf.malloc_state = mst /\
    mc_conf.malloc_arena = arena /\
    malloc_inv arena (dom ∩ byte_aligned) mst /\
    (∃w. w ∈ dom ∧ ¬byte_aligned w ∧ byte_align w ∉ arena) /\
    (∀b. byte_align b ∈ arena ⇒
         b ∉ mc_conf.prog_addresses ∧
         b ≠ mc_conf.halt_pc ∧ b ≠ mc_conf.install_pc ∧
         b ≠ mc_conf.malloc_pc ∧ b ≠ mc_conf.free_pc ∧
         ¬MEM b mc_conf.ffi_entry_pcs) /\
    (* malloc behaves correctly *)
    (∀ms2 t1 k mst1.
      (mc_conf.prog_addresses ∪ malloc_bytes mst1 = t1.mem_domain) ∧
      target_state_rel mc_conf.target
        (t1 with pc := p - n2w (3 * ffi_offset)) ms2 /\
      aligned mc_conf.target.config.code_alignment (t1.regs link_reg) ⇒
      (let a = FST (oracle k) in
       let c = SND (oracle k) in
       let sz = w2n (t1.regs ptr_reg) in
       let ok = malloc_ok arena
                  (malloc_domain mst1) a sz in
       let res = if ok then a else 0w in
       let ms' = mc_conf.malloc_interfer k (res,ms2) in
         target_state_rel mc_conf.target
           (t1 with
             <|regs := (\r. if MEM r mc_conf.callee_saved_regs ∨
                               r = ptr_reg ∨
                               ¬(r < mc_conf.target.config.reg_count) ∨
                               MEM r mc_conf.target.config.avoid_regs
                            then (if r = ptr_reg then res else t1.regs r)
                            else mc_conf.target.get_reg ms' r);
               fp_regs := (\n. mc_conf.target.get_fp_reg ms' n);
               mem := (\b. if ok ∧ byte_align b ∈ malloc_span a sz
                           then get_byte b (c (byte_align b))
                                  mc_conf.target.config.big_endian
                           else t1.mem b);
               mem_domain := (if ok then t1.mem_domain ∪ malloc_bytes {(a,sz)}
                              else t1.mem_domain);
               pc := t1.regs link_reg|>)
           ms')) /\
    (* free behaves correctly *)
    (∀ms2 t1 k a n mst1.
      (mc_conf.prog_addresses ∪ malloc_bytes mst1 = t1.mem_domain) ∧
      (a,n) ∈ mst1 ∧ t1.regs ptr_reg = a ∧
      target_state_rel mc_conf.target
        (t1 with pc := p - n2w (4 * ffi_offset)) ms2 /\
      aligned mc_conf.target.config.code_alignment (t1.regs link_reg) ⇒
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
               pc := t1.regs link_reg|>)
           ms'))
End

Theorem malloc_rel_ffi_interfer[simp]:
  malloc_rel (mc_conf with ffi_interfer := x) = malloc_rel mc_conf
Proof
  rw[FUN_EQ_THM, malloc_rel_def, mem_addresses_def]
QED

Theorem malloc_rel_install_interfer[simp]:
  malloc_rel (mc_conf with install_interfer := x) = malloc_rel mc_conf
Proof
  rw[FUN_EQ_THM, malloc_rel_def, mem_addresses_def]
QED

Theorem mem_addresses_ffi_interfer[simp]:
  mem_addresses (mc with ffi_interfer := x) = mem_addresses mc
Proof
  rw[mem_addresses_def]
QED

Theorem mem_addresses_install_interfer[simp]:
  mem_addresses (mc with install_interfer := x) = mem_addresses mc
Proof
  rw[mem_addresses_def]
QED

Theorem mem_addresses_malloc_interfer[simp]:
  mem_addresses (mc with malloc_interfer := x) = mem_addresses mc
Proof
  rw[mem_addresses_def]
QED

Theorem mem_addresses_malloc_oracle[simp]:
  mem_addresses (mc with malloc_oracle := x) = mem_addresses mc
Proof
  rw[mem_addresses_def]
QED

Theorem mem_addresses_free_interfer[simp]:
  mem_addresses (mc with free_interfer := x) = mem_addresses mc
Proof
  rw[mem_addresses_def]
QED

Definition state_rel_def:
  state_rel (mc_conf, code2, labs, p) (s1:('a,lab_to_target$config,'ffi) labSem$state) t1 ms1 <=>
    target_state_rel mc_conf.target t1 ms1 /\ good_dimindex (:'a) /\
    (mem_addresses mc_conf = t1.mem_domain) /\
    ~(mc_conf.halt_pc IN mc_conf.prog_addresses) /\
    ~(mc_conf.install_pc IN mc_conf.prog_addresses) /\
    reg_ok s1.ptr_reg mc_conf.target.config /\ (mc_conf.ptr_reg = s1.ptr_reg) /\
    reg_ok s1.len_reg mc_conf.target.config /\ (mc_conf.len_reg = s1.len_reg) /\
    reg_ok s1.ptr2_reg mc_conf.target.config /\ (mc_conf.ptr2_reg = s1.ptr2_reg) /\
    reg_ok s1.len2_reg mc_conf.target.config /\ (mc_conf.len2_reg = s1.len2_reg) /\
    reg_ok s1.link_reg mc_conf.target.config /\
    (* FFI behaves correctly *)
    (?i. mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧
         (∀index. if i ≤ index ∧ index < LENGTH mc_conf.ffi_names
                  then ∃info. ALOOKUP mc_conf.mmio_info index = SOME info
                  else ALOOKUP mc_conf.mmio_info index = NONE)) /\
    (!ms2 k index new_bytes t1 bytes bytes2 st new_st i mst. (* for normal ffis *)
       mmio_pcs_min_index mc_conf.ffi_names = SOME i /\
       index < i ∧
       read_ffi_bytearrays (mc_conf with malloc_state := mst) ms2 =
         (SOME bytes, SOME bytes2) ∧
       call_FFI_rel^* s1.ffi st ∧
       call_FFI st (EL index mc_conf.ffi_names) bytes bytes2 = FFI_return new_st new_bytes ∧
       (mc_conf.prog_addresses ∪ malloc_bytes mst = t1.mem_domain) ∧
       malloc_domain mst ⊆ mc_conf.malloc_arena ∧
       target_state_rel mc_conf.target
         (t1 with pc := p - n2w ((5 + index) * ffi_offset)) ms2 /\
       aligned mc_conf.target.config.code_alignment (t1.regs s1.link_reg) ==>
       (let ms' = mc_conf.ffi_interfer k (index,new_bytes,ms2) in
          target_state_rel mc_conf.target
            (t1 with
            <|regs := (\a. if MEM a mc_conf.callee_saved_regs ∨
                              ¬(a < mc_conf.target.config.reg_count) ∨
                              MEM a mc_conf.target.config.avoid_regs
                           then t1.regs a
                           else mc_conf.target.get_reg ms' a);
              fp_regs := (\n. mc_conf.target.get_fp_reg ms' n);
              mem := asm_write_bytearray (t1.regs s1.ptr2_reg) new_bytes t1.mem;
              pc := t1.regs s1.link_reg|>)
            ms')) /\
    (* install behaves correctly *)
    (∀ms2 t1 k bytes mst.
      (mc_conf.prog_addresses ∪ malloc_bytes mst = t1.mem_domain) ∧
      read_ffi_bytearray (mc_conf with malloc_state := mst)
        mc_conf.ptr_reg mc_conf.len_reg ms2 = SOME bytes ∧
      LENGTH bytes ≤ s1.code_buffer.space_left ∧
      target_state_rel mc_conf.target
        (t1 with pc := p - n2w ((2 * ffi_offset))) ms2 /\
      aligned mc_conf.target.config.code_alignment (t1.regs s1.link_reg) ⇒
      (let ms' = mc_conf.install_interfer k (bytes,ms2) in
         target_state_rel mc_conf.target
           (t1 with
             <|regs := (\a. if MEM a mc_conf.callee_saved_regs ∨
                               a = s1.ptr_reg ∨
                               ¬(a < mc_conf.target.config.reg_count) ∨
                               MEM a mc_conf.target.config.avoid_regs
                            then (if a = s1.ptr_reg then t1.regs s1.ptr2_reg
                                  else t1.regs a)
                            else mc_conf.target.get_reg ms' a);
               fp_regs := (\n. mc_conf.target.get_fp_reg ms' n);
               mem := asm_write_bytearray (t1.regs s1.ptr2_reg) bytes t1.mem;
               pc := t1.regs s1.link_reg|>)
           ms')) /\
    s1.compile = compile_lab mc_conf.target.config ∧
    (no_share_mem_inst code2 ==> (∀k. let (cfg,code) = s1.compile_oracle k in
            good_code mc_conf.target.config cfg.labels code ∧
            no_share_mem_inst code /\
            (* Initial configuration for oracle
               Note: this should not be stated as a record cfg = <|...|>
               because some parts of it can be freely chosen (e.g. the clock)
            *)
            (k = 0 ⇒
            cfg.labels = labs ∧
            cfg.pos = LENGTH (prog_to_bytes code2) ∧
            cfg.ffi_names = SOME(mc_conf.ffi_names)
            ))) ∧
    (!l1 l2 x.
       (lab_lookup l1 l2 labs = SOME x) ==> EVEN x) /\
    ((1w && p) = 0w) /\
    (list_subset
      (FILTER (λx. ∃s. x = ExtCall s) $ find_ffi_names s1.code)
      mc_conf.ffi_names) ∧
    (* this is possibly already implied *)
    EVEN (LENGTH (prog_to_bytes code2)) ∧
    (* FFIs are located at the right positions *)
    (!name i.
        MEM name mc_conf.ffi_names /\
        mmio_pcs_min_index mc_conf.ffi_names = SOME i /\
        get_ffi_index mc_conf.ffi_names name < i ==>
        (∃s. name = ExtCall s) ∧
       ~(p - n2w ((5 + get_ffi_index mc_conf.ffi_names name) * ffi_offset) IN mc_conf.prog_addresses) /\
       ~(p - n2w ((5 + get_ffi_index mc_conf.ffi_names name) * ffi_offset) = mc_conf.halt_pc) /\
       ~(p - n2w ((5 + get_ffi_index mc_conf.ffi_names name) * ffi_offset) = mc_conf.install_pc) /\
       (find_index (p - n2w ((5 + get_ffi_index mc_conf.ffi_names name) * ffi_offset))
                   mc_conf.ffi_entry_pcs 0 = SOME (get_ffi_index mc_conf.ffi_names name))) /\
    (* Halt/ClearCache are at the right positions *)
    (p - n2w ffi_offset = mc_conf.halt_pc) /\
    (p - n2w (2*ffi_offset) = mc_conf.install_pc) /\
    (!l1 l2 x2.
       (loc_to_pc l1 l2 s1.code = SOME x2) ==>
       (lab_lookup l1 l2 labs = SOME (pos_val x2 0 code2))) /\
    (* Relating register *)
    (!r. s1.fp_regs r = t1.fp_regs r) /\
    (!r. word_loc_val p labs (s1.regs r) = SOME (t1.regs r)) /\
    (* Relating (data) memories *)
    (!a. byte_align a IN s1.mem_domain ==>
         a IN t1.mem_domain /\ a IN s1.mem_domain /\
         (word_loc_val_byte p labs s1.mem a s1.be = SOME (t1.mem a))) /\
    (* Remaining space for code buffer exists *)
    (∀n.
      n < s1.code_buffer.space_left ⇒
      let addr = s1.code_buffer.position + n2w (LENGTH (s1.code_buffer.buffer) + n) in
      addr ∈ t1.mem_domain ∧
      addr ∉ s1.mem_domain ) ∧
    (* Position of code memory *)
    bytes_in_mem p (prog_to_bytes code2)
      t1.mem t1.mem_domain s1.mem_domain /\
    (* Position of code buffer pointer *)
    s1.code_buffer.position = p + n2w (LENGTH (prog_to_bytes code2)) /\
    (* Code buffer's bytes are in the right position *)
    bytes_in_mem s1.code_buffer.position s1.code_buffer.buffer
      t1.mem t1.mem_domain s1.mem_domain /\
    (* Code buffer writes do not overwrite memory *)
    LENGTH (prog_to_bytes code2) + LENGTH s1.code_buffer.buffer + s1.code_buffer.space_left < dimword(:'a) /\
    (* code buffer does not intersect with ffi_entry_pcs *)
    (∀bn.
      bn < LENGTH s1.code_buffer.buffer + s1.code_buffer.space_left ==>
      ~MEM (s1.code_buffer.position + n2w bn) mc_conf.ffi_entry_pcs ) /\
    ~s1.failed /\ ~t1.failed /\ (s1.be = t1.be) /\
    (t1.pc = p + n2w (pos_val s1.pc 0 code2)) /\
    ((p && n2w (2 ** t1.align - 1)) = 0w) /\
    (case mc_conf.target.config.link_reg of NONE => T | SOME r => t1.lr = r) /\
    (t1.be <=> mc_conf.target.config.big_endian) /\
    (t1.align = mc_conf.target.config.code_alignment) /\
    (enc_ok mc_conf.target.config) ∧
    all_enc_ok mc_conf.target.config labs
      (TAKE (THE $ mmio_pcs_min_index mc_conf.ffi_names) mc_conf.ffi_names) 0 code2 /\
    EVERY sec_labels_ok code2 /\
    code_similar s1.code code2 /\
    share_mem_state_rel mc_conf s1 t1 ms1 /\
    share_mem_domain_code_rel mc_conf p code2 s1.shared_mem_domain /\
    LENGTH mc_conf.ffi_names = LENGTH mc_conf.ffi_entry_pcs /\
    no_install_or_no_share_mem code2 mc_conf.ffi_names ∧
    malloc_rel mc_conf p s1.mem_domain s1.malloc_state s1.malloc_arena
      s1.malloc_oracle s1.ptr_reg s1.link_reg
End

Theorem oracle_tie_clock:
  oracle_tie mc_conf ms s1 ⇒
  oracle_tie mc_conf ms (s1 with clock := k)
Proof
  simp[oracle_tie_def]
QED

Theorem state_rel_clock:
  state_rel x s1 t1 ms ==>
    state_rel x (s1 with clock := k) (t1) ms
Proof
  PairCases_on `x`
  \\ rewrite_tac[state_rel_def, share_mem_state_rel_def,
                 labSemTheory.state_accfupds, combinTheory.K_THM]
  \\ DISCH_THEN ACCEPT_TAC
QED

(* bytes_in_memory lemmas *)
Theorem prog_to_bytes_lemma[local]:
  !code2 code1 pc i pos.
      code_similar code1 code2 /\
      all_enc_ok (mc_conf:('a,'state,'b) machine_config).target.config
        labs ffi_names pos code2 /\
      (asm_fetch_aux pc code1 = SOME i) ==>
      ?bs j bs2.
        (prog_to_bytes code2 = bs ++ line_bytes j ++ bs2) /\
        (LENGTH bs + pos = pos_val pc pos code2) /\
        (LENGTH bs + pos + LENGTH (line_bytes j) = pos_val (pc+1) pos code2) /\
        line_similar i j /\
        line_ok mc_conf.target.config labs ffi_names (pos_val pc pos code2) j
Proof
  HO_MATCH_MP_TAC asm_code_length_ind \\ REPEAT STRIP_TAC
  THEN1 (Cases_on `code1` \\ full_simp_tac(srw_ss())[code_similar_def,asm_fetch_aux_def])
  THEN1
   (Cases_on `code1` \\ full_simp_tac(srw_ss())[code_similar_def]
    \\ Cases_on `h` \\ full_simp_tac(srw_ss())[code_similar_def]
    \\ Cases_on `l` \\ full_simp_tac(srw_ss())[asm_fetch_aux_def,pos_val_def] \\ srw_tac[][]
    \\ full_simp_tac(srw_ss())[prog_to_bytes_def,all_enc_ok_def] \\ metis_tac [])
  \\ Cases_on `code1` \\ full_simp_tac(srw_ss())[code_similar_def]
  \\ Cases_on `h` \\ full_simp_tac(srw_ss())[code_similar_def]
  \\ Cases_on`l` \\ full_simp_tac(srw_ss())[asm_fetch_aux_def,pos_val_def]
  \\ rpt var_eq_tac
  \\ Q.MATCH_ASSUM_RENAME_TAC `line_similar x1 x2`
  \\ Q.MATCH_ASSUM_RENAME_TAC `LIST_REL line_similar ys1 ys2`
  \\ `is_Label x2 = is_Label x1` by
    (Cases_on `x1` \\ Cases_on `x2` \\ full_simp_tac(srw_ss())[line_similar_def,is_Label_def])
  \\ full_simp_tac(srw_ss())[] \\ Cases_on `is_Label x1` \\ full_simp_tac(srw_ss())[]
  THEN1
   (full_simp_tac(srw_ss())[prog_to_bytes_def,LET_DEF]
    \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`(Section k ys1 m)::t`,`pc`,`i`,
       `(pos + LENGTH (line_bytes x2))`])
    \\ full_simp_tac(srw_ss())[all_enc_ok_def,code_similar_def] \\ rpt strip_tac
    \\ full_simp_tac(srw_ss())[prog_to_bytes_def,LET_DEF]
    \\ Cases_on `x2` \\ full_simp_tac(srw_ss())[line_ok_def,is_Label_def] \\ srw_tac[][]
    \\ full_simp_tac(srw_ss())[line_length_def,line_bytes_def]
    \\ full_simp_tac(srw_ss())[AC ADD_COMM ADD_ASSOC])
  \\ Cases_on `pc = 0` \\ full_simp_tac(srw_ss())[] \\ srw_tac[][]
  THEN1
   (full_simp_tac(srw_ss())[listTheory.LENGTH_NIL] \\ qexists_tac `x2`
    \\ full_simp_tac(srw_ss())[prog_to_bytes_def,LET_DEF,all_enc_ok_def] \\ full_simp_tac(srw_ss())[pos_val_0]
    \\ imp_res_tac pos_val_0
    \\ full_simp_tac(srw_ss())[] \\ Cases_on `x2`
    \\ full_simp_tac(srw_ss())[line_ok_def,is_Label_def,line_bytes_def,line_length_def] \\ srw_tac[][])
  \\ full_simp_tac(srw_ss())[prog_to_bytes_def,LET_DEF]
  \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`(Section k ys1 m)::t`,`pc-1`,`i`,
       `(pos + LENGTH (line_bytes x2))`])
  \\ full_simp_tac(srw_ss())[all_enc_ok_def,code_similar_def]
  \\ rpt strip_tac \\ full_simp_tac(srw_ss())[]
  \\ Q.LIST_EXISTS_TAC [`line_bytes x2 ++ bs`,
        `j`,`bs2`] \\ full_simp_tac(srw_ss())[] \\ `pc - 1 + 1 = pc` by decide_tac
  \\ full_simp_tac(srw_ss())[AC ADD_COMM ADD_ASSOC]
QED

val prog_to_bytes_lemma = prog_to_bytes_lemma
  |> Q.SPECL [`code2`,`code1`,`pc`,`i`,`0`]
  |> SIMP_RULE std_ss [];

Theorem bytes_in_mem_APPEND[local]:
  !xs ys a m md md1.
      bytes_in_mem a (xs ++ ys) m md md1 <=>
      bytes_in_mem a xs m md md1 /\
      bytes_in_mem (a + n2w (LENGTH xs)) ys m md md1
Proof
  Induct \\ full_simp_tac(srw_ss())[bytes_in_mem_def,ADD1,GSYM word_add_n2w,CONJ_ASSOC]
QED

Theorem bytes_in_mem_UPDATE:
   ∀ls a m md md2 w1 w2.
  (∀n. n < LENGTH ls ⇒
    a + n2w n ≠ w1) /\
  bytes_in_mem a ls m md md2 ⇒
  bytes_in_mem a ls ((w1 =+ w2) m) md md2
Proof
  Induct>>fs[bytes_in_mem_def]>>rw[]
  >-
    (first_x_assum (qspec_then `0` assume_tac)>>
    rfs[APPLY_UPDATE_THM])
  >>
  first_x_assum match_mp_tac>>rw[]>>
  first_x_assum (qspec_then `n+1` assume_tac)>>
  rfs[GSYM word_add_n2w]
QED

Theorem word_add_1w_n2w[local]:
  ∀(a:'a word) n. a + 1w + n2w n = a + n2w (n + 1)
Proof
  ONCE_REWRITE_TAC[GSYM WORD_ADD_ASSOC] \\ simp[word_add_n2w]
QED

Theorem word_add_n2w_n2w[local]:
  ∀(a:'a word) i j. a + n2w i + n2w j = a + n2w (i + j)
Proof
  ONCE_REWRITE_TAC[GSYM WORD_ADD_ASSOC] \\ simp[word_add_n2w]
QED

Theorem word_add_1_n2w_NEQ[local]:
  ∀(a:'a word) n. n + 1 < dimword (:'a) ⇒ a + 1w + n2w n ≠ a
Proof
  rw[word_add_1w_n2w,WORD_ADD_RID_UNIQ] \\ fs[n2w_11]
QED

Theorem word_add_n2w_NEQ[local]:
  ∀(a:'a word) i j.
    i < dimword (:'a) ∧ j < dimword (:'a) ∧ i ≠ j ⇒ a + n2w i ≠ a + n2w j
Proof
  rw[WORD_EQ_ADD_LCANCEL] \\ fs[n2w_11]
QED

(* Reading back a block just written at the same address. Unlike
   bytes_in_mem_asm_write_bytearray below, this covers writes that land
   OUTSIDE the excluded set, which is where the code buffer lives. *)
Theorem bytes_in_mem_asm_write_bytearray_self:
  ∀bs a m md k.
    LENGTH bs < dimword (:'a) ∧
    (∀j. j < LENGTH bs ⇒ (a:'a word) + n2w j ∈ md ∧ a + n2w j ∉ k) ⇒
    bytes_in_mem a bs (asm_write_bytearray a bs m) md k
Proof
  Induct \\ rw[bytes_in_mem_def,asm_write_bytearray_def]
  >- (qpat_x_assum ‘∀j. j < SUC _ ⇒ _’ (qspec_then ‘0’ mp_tac) \\ simp[])
  >- (qpat_x_assum ‘∀j. j < SUC _ ⇒ _’ (qspec_then ‘0’ mp_tac) \\ simp[])
  \\ irule bytes_in_mem_UPDATE
  \\ conj_tac
  >- (gen_tac \\ strip_tac \\ irule word_add_1_n2w_NEQ \\ fs[])
  \\ first_x_assum irule
  \\ conj_tac
  >- (gen_tac \\ strip_tac
      \\ qpat_x_assum ‘∀j. j < SUC _ ⇒ _’ (qspec_then ‘j + 1’ mp_tac)
      \\ simp[word_add_1w_n2w])
  \\ fs[]
QED

(* The prefix is untouched when the written range is disjoint from it. *)
Theorem bytes_in_mem_asm_write_bytearray_disjoint:
  ∀xs a w bs m md k.
    bytes_in_mem (a:'a word) xs m md k ∧
    (∀i j. i < LENGTH xs ∧ j < LENGTH bs ⇒ a + n2w i ≠ w + n2w j) ⇒
    bytes_in_mem a xs (asm_write_bytearray w bs m) md k
Proof
  Induct \\ rw[bytes_in_mem_def]
  >- (irule asm_write_bytearray_unchanged_alt \\ simp[]
      \\ rw[] \\ first_x_assum (qspecl_then [‘0’,‘k'’] mp_tac) \\ simp[])
  \\ first_x_assum irule \\ fs[]
  \\ rw[] \\ first_x_assum (qspecl_then [‘i + 1’,‘j’] mp_tac)
  \\ fs[GSYM word_add_n2w]
QED

(* Installing a block immediately after the existing code extends it. *)
Theorem bytes_in_mem_APPEND_asm_write_bytearray:
  ∀xs bs a m md k.
    LENGTH xs + LENGTH bs < dimword (:'a) ∧
    bytes_in_mem (a:'a word) xs m md k ∧
    (∀j. j < LENGTH bs ⇒ a + n2w (LENGTH xs + j) ∈ md ∧
                         a + n2w (LENGTH xs + j) ∉ k) ⇒
    bytes_in_mem a (xs ++ bs)
      (asm_write_bytearray (a + n2w (LENGTH xs)) bs m) md k
Proof
  rw[bytes_in_mem_APPEND]
  >- (irule bytes_in_mem_asm_write_bytearray_disjoint \\ fs[]
      \\ rw[] \\ simp[word_add_n2w_n2w]
      \\ irule word_add_n2w_NEQ \\ fs[])
  \\ irule bytes_in_mem_asm_write_bytearray_self \\ fs[]
  \\ rw[] \\ first_x_assum (qspec_then ‘j’ mp_tac)
  \\ simp[word_add_n2w_n2w]
QED

Theorem UPDATE_COND_SELF:
  ∀cs rc ar (regs:num -> 'a word) g k v.
    (λa. if MEM a cs ∨ a = k ∨ ¬(a < rc) ∨ MEM a ar then regs a else g a)⦇ k ↦ v ⦈ =
    (λa. if MEM a cs ∨ a = k ∨ ¬(a < rc) ∨ MEM a ar
         then (if a = k then v else regs a) else g a)
Proof
  rpt gen_tac \\ once_rewrite_tac[FUN_EQ_THM]
  \\ qx_gen_tac `aa` \\ rewrite_tac[APPLY_UPDATE_THM] \\ BETA_TAC
  \\ Cases_on `aa = k` \\ simp[]
QED

Theorem UPDATE_COND_PUSH:
  ∀cs rc ar (regs:num -> 'a word) g k v.
    (λa. if MEM a cs ∨ ¬(a < rc) ∨ MEM a ar then regs a else g a)⦇ k ↦ v ⦈ =
    (λa. if MEM a cs ∨ a = k ∨ ¬(a < rc) ∨ MEM a ar
         then (if a = k then v else regs a) else g a)
Proof
  rpt gen_tac \\ once_rewrite_tac[FUN_EQ_THM]
  \\ qx_gen_tac `aa` \\ rewrite_tac[APPLY_UPDATE_THM] \\ BETA_TAC
  \\ Cases_on `aa = k` \\ simp[]
QED

Theorem word_loc_val_byte_labs_mono:
  (∀l1 l2 x. lab_lookup l1 l2 labs = SOME x ⇒ lab_lookup l1 l2 labs' = SOME x) ∧
  word_loc_val_byte p labs m a be = SOME v ⇒
  word_loc_val_byte p labs' m a be = SOME v
Proof
  rw[word_loc_val_byte_def]
  \\ Cases_on `m (byte_align a)` \\ gvs[word_loc_val_def]
  \\ Cases_on `lab_lookup n n0 labs` \\ gvs[]
  \\ first_x_assum drule \\ simp[]
QED

val s1 = ``s1:('a,lab_to_target$config,'ffi) labSem$state``;

Theorem IMP_bytes_in_memory:
  code_similar code1 code2 /\
    all_enc_ok mc_conf.target.config labs ffi_names 0 code2 /\
    (asm_fetch_aux pc code1 = SOME i) /\
    bytes_in_mem p (prog_to_bytes code2) m (dm:'a word set) dm1 ==>
    ?j.
      bytes_in_mem (p + n2w (pos_val pc 0 code2)) (line_bytes j) m dm dm1 /\
      line_ok (mc_conf:('a,'state,'b) machine_config).target.config
        labs ffi_names (pos_val pc 0 code2) j /\
      (pos_val (pc+1) 0 code2 = pos_val pc 0 code2 + LENGTH (line_bytes j)) /\
      line_similar i j
Proof
  rpt strip_tac
  \\ mp_tac prog_to_bytes_lemma \\ fs[] \\ rpt strip_tac
  \\ fs[bytes_in_mem_APPEND]
  \\ Q.EXISTS_TAC `j` \\ fs[] \\ decide_tac
QED

Theorem IMP_bytes_in_memory_JumpReg:
  code_similar s1.code code2 /\
    all_enc_ok mc_conf.target.config labs ffi_names 0 code2 /\
    bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain /\
    (asm_fetch s1 = SOME (Asm (Asmi (JumpReg r1)) l n)) ==>
    bytes_in_memory ((p:'a word) + n2w (pos_val s1.pc 0 code2))
      (mc_conf.target.config.encode (JumpReg r1)) t1.mem t1.mem_domain /\
    asm_ok (JumpReg r1) (mc_conf: ('a,'state,'b) machine_config).target.config
Proof
  fs[asm_fetch_def,LET_DEF]
  \\ Q.SPEC_TAC (`s1.pc`,`pc`) \\ strip_tac
  \\ Q.SPEC_TAC (`s1.code`,`code1`) \\ strip_tac \\ strip_tac
  \\ mp_tac (IMP_bytes_in_memory |> Q.GENL [`m`,`dm`,`i`,`dm1`]) \\ fs[]
  \\ strip_tac \\ res_tac
  \\ Cases_on `j` \\ fs[line_similar_def] \\ srw_tac[][]
  \\ fs[line_ok_def,enc_with_nop_thm] \\ srw_tac[][] \\ fs[]
  \\ imp_res_tac bytes_in_mem_IMP \\ fs[]
  \\ fs[asm_fetch_aux_def,prog_to_bytes_def,LET_DEF,line_bytes_def,
         bytes_in_memory_APPEND]
QED

val case_eq_thms0 = map TypeBase.case_eq_of [``:lab``, ``:'a option``]
val bool_case_eq_thms = map (fn th =>
  let val v = th |> concl |> lhs |> rhs
  in th |> GEN v |> Q.ISPEC`T` |> SIMP_RULE bool_ss [] end) case_eq_thms0

Theorem IMP_bytes_in_memory_Jump:
  code_similar ^s1.code code2 /\
    all_enc_ok mc_conf.target.config labs ffi_names 0 code2 /\
    bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain /\
    (asm_fetch s1 = SOME (LabAsm (Jump jtarget) l bytes n)) ==>
    ?tt enc.
      (tt = &(find_pos jtarget labs) -
            &(pos_val s1.pc 0 code2)) /\
      (enc = mc_conf.target.config.encode (Jump tt)) /\
      bytes_in_memory ((p:'a word) + n2w (pos_val s1.pc 0 code2))
        enc t1.mem t1.mem_domain /\
      asm_ok (Jump tt) (mc_conf: ('a,'state,'b) machine_config).target.config
Proof
  fs[asm_fetch_def,LET_DEF]
  \\ Q.SPEC_TAC (`s1.pc`,`pc`) \\ strip_tac
  \\ Q.SPEC_TAC (`s1.code`,`code1`) \\ strip_tac \\ strip_tac
  \\ mp_tac (IMP_bytes_in_memory |> Q.GENL [`m`,`dm`,`i`,`dm1`]) \\ fs[]
  \\ strip_tac \\ res_tac
  \\ Cases_on `j` \\ fs[line_similar_def]
  \\ rveq
  \\ fs[line_ok_def,enc_with_nop_thm,LET_DEF,get_label_def]
  \\ fs(bool_case_eq_thms) \\ imp_res_tac lab_lookup_IMP
  \\ fs[LET_DEF,lab_inst_def,get_label_def] \\ srw_tac[][]
  \\ imp_res_tac bytes_in_mem_IMP \\ fs[]
  \\ fs[asm_fetch_aux_def,prog_to_bytes_def,LET_DEF,line_bytes_def,
         bytes_in_memory_APPEND]
QED

Theorem IMP_bytes_in_memory_JumpCmp:
  code_similar ^s1.code code2 /\
    all_enc_ok mc_conf.target.config labs ffi_names 0 code2 /\
    bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain /\
    (asm_fetch s1 = SOME (LabAsm (JumpCmp cmp rr ri jtarget) l bytes n)) ==>
    ?tt enc.
      (tt = &(find_pos jtarget labs) -
            &(pos_val s1.pc 0 code2)) /\
      (enc = mc_conf.target.config.encode (JumpCmp cmp rr ri tt)) /\
      bytes_in_memory ((p:'a word) + n2w (pos_val s1.pc 0 code2))
        enc t1.mem t1.mem_domain /\
      asm_ok (JumpCmp cmp rr ri tt) (mc_conf: ('a,'state,'b) machine_config).target.config
Proof
  fs[asm_fetch_def,LET_DEF]
  \\ Q.SPEC_TAC (`s1.pc`,`pc`) \\ strip_tac
  \\ Q.SPEC_TAC (`s1.code`,`code1`) \\ strip_tac \\ strip_tac
  \\ mp_tac (IMP_bytes_in_memory |> Q.GENL [`m`,`dm`,`i`,`dm1`]) \\ fs[]
  \\ strip_tac \\ res_tac
  \\ Cases_on `j` \\ fs[line_similar_def]
  \\ rveq
  \\ fs[line_ok_def,enc_with_nop_thm,LET_DEF,get_label_def]
  \\ fs(bool_case_eq_thms) \\ imp_res_tac lab_lookup_IMP
  \\ fs[LET_DEF,lab_inst_def,get_label_def] \\ srw_tac[][]
  \\ imp_res_tac bytes_in_mem_IMP \\ fs[]
  \\ fs[asm_fetch_aux_def,prog_to_bytes_def,LET_DEF,line_bytes_def,
         bytes_in_memory_APPEND]
QED

Theorem IMP_bytes_in_memory_JumpCmp_1:
  code_similar ^s1.code code2 /\
    all_enc_ok mc_conf.target.config labs ffi_names 0 code2 /\
    bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain /\
    (asm_fetch s1 = SOME (LabAsm (JumpCmp cmp rr ri jtarget) l bytes n)) ==>
    ?tt bytes.
      (tt = &(find_pos jtarget labs) -
            &(pos_val s1.pc 0 code2)) /\
      enc_with_nop mc_conf.target.config.encode (JumpCmp cmp rr ri tt) bytes /\
      bytes_in_memory ((p:'a word) + n2w (pos_val s1.pc 0 code2))
        bytes t1.mem t1.mem_domain /\
      (pos_val (s1.pc+1) 0 code2 = pos_val s1.pc 0 code2 + LENGTH bytes) /\
      asm_ok (JumpCmp cmp rr ri tt) (mc_conf: ('a,'state,'b) machine_config).target.config
Proof
  fs[asm_fetch_def,LET_DEF]
  \\ Q.SPEC_TAC (`s1.pc`,`pc`) \\ strip_tac
  \\ Q.SPEC_TAC (`s1.code`,`code1`) \\ strip_tac \\ strip_tac
  \\ mp_tac (IMP_bytes_in_memory |> Q.GENL [`m`,`dm`,`i`,`dm1`]) \\ fs[]
  \\ strip_tac \\ res_tac
  \\ Cases_on `j` \\ fs[line_similar_def]
  \\ rveq
  \\ fs[line_ok_def,enc_with_nop_thm,LET_DEF,get_label_def]
  \\ fs(bool_case_eq_thms) \\ imp_res_tac lab_lookup_IMP
  \\ Q.EXISTS_TAC `l'` \\ fs[enc_with_nop_thm,PULL_EXISTS,line_length_def]
  \\ imp_res_tac bytes_in_mem_IMP \\ fs[line_bytes_def]
  \\ rveq \\ fs[lab_inst_def]
  \\ metis_tac[]
QED

Theorem IMP_bytes_in_memory_Call:
  code_similar ^s1.code code2 /\
    all_enc_ok
      (mc_conf: ('a,'state,'b) machine_config).target.config labs ffi_names 0 code2 /\
    bytes_in_mem p (prog_to_bytes code2) t1.mem
      (t1:'a asm_state).mem_domain s1.mem_domain /\
    (asm_fetch s1 = SOME (LabAsm (Call ww) l bytes n)) ==>
    F
Proof
  rpt strip_tac
  \\ full_simp_tac(srw_ss())[asm_fetch_def,LET_DEF]
  \\ imp_res_tac IMP_bytes_in_memory
  \\ Cases_on `j` \\ full_simp_tac(srw_ss())[line_similar_def] \\ srw_tac[][]
  \\ full_simp_tac(srw_ss())[line_ok_def] \\ rev_full_simp_tac(srw_ss())[]
QED

Theorem IMP_bytes_in_memory_LocValue:
  code_similar ^s1.code code2 /\
    all_enc_ok mc_conf.target.config labs ffi_names 0 code2 /\
    bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain /\
    (asm_fetch s1 = SOME (LabAsm (LocValue reg (Lab l1 l2)) l bytes n)) ==>
    ?tt bytes.
      (tt = &(find_pos (Lab l1 l2) labs) -
            &(pos_val s1.pc 0 code2)) /\
      enc_with_nop mc_conf.target.config.encode (Loc reg tt) bytes /\
      bytes_in_memory ((p:'a word) + n2w (pos_val s1.pc 0 code2))
        bytes t1.mem t1.mem_domain /\
      (pos_val (s1.pc+1) 0 code2 = pos_val s1.pc 0 code2 + LENGTH bytes) /\
      asm_ok (Loc reg tt) (mc_conf: ('a,'state,'b) machine_config).target.config
Proof
  fs[asm_fetch_def,LET_DEF]
  \\ Q.SPEC_TAC (`s1.pc`,`pc`) \\ strip_tac
  \\ Q.SPEC_TAC (`s1.code`,`code1`) \\ strip_tac \\ strip_tac
  \\ mp_tac (IMP_bytes_in_memory |> Q.GENL [`m`,`dm`,`i`,`dm1`]) \\ fs[]
  \\ strip_tac \\ res_tac
  \\ Cases_on `j` \\ fs[line_similar_def] \\ srw_tac[][]
  \\ fs[line_ok_def,LET_DEF] \\ srw_tac[][]
  \\ fs(bool_case_eq_thms) \\ imp_res_tac lab_lookup_IMP
  \\ Q.EXISTS_TAC `l'` \\ fs[enc_with_nop_thm,PULL_EXISTS,line_length_def]
  \\ fs[LET_DEF,lab_inst_def,get_label_def] \\ srw_tac[][]
  \\ imp_res_tac bytes_in_mem_IMP \\ fs[]
  \\ fs[asm_fetch_aux_def,prog_to_bytes_def,LET_DEF,line_bytes_def,
         bytes_in_memory_APPEND] \\ srw_tac[][] \\ metis_tac[]
QED

Theorem IMP_bytes_in_memory_Inst:
  code_similar ^s1.code code2 /\
    all_enc_ok mc_conf.target.config labs ffi_names 0 code2 /\
    bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain /\
    (asm_fetch s1 = SOME (Asm (Asmi(Inst i)) bytes len)) ==>
    ?bytes.
      enc_with_nop mc_conf.target.config.encode (Inst i) bytes /\
      bytes_in_memory ((p:'a word) + n2w (pos_val s1.pc 0 code2))
        bytes t1.mem t1.mem_domain /\
      bytes_in_mem ((p:'a word) + n2w (pos_val s1.pc 0 code2))
        bytes t1.mem t1.mem_domain s1.mem_domain /\
      (pos_val (s1.pc+1) 0 code2 = pos_val s1.pc 0 code2 + LENGTH bytes) /\
      asm_ok (Inst i) (mc_conf: ('a,'state,'b) machine_config).target.config
Proof
  fs[asm_fetch_def,LET_DEF]
  \\ Q.SPEC_TAC (`s1.pc`,`pc`) \\ strip_tac
  \\ Q.SPEC_TAC (`s1.code`,`code1`) \\ strip_tac \\ strip_tac
  \\ mp_tac (IMP_bytes_in_memory |> Q.GENL [`m`,`dm`,`i`,`dm1`]) \\ fs[]
  \\ strip_tac \\ res_tac
  \\ Cases_on `j` \\ fs[line_similar_def] \\ srw_tac[][]
  \\ fs[line_ok_def,LET_DEF] \\ srw_tac[][]
  \\ Q.EXISTS_TAC `l` \\ fs[enc_with_nop_thm,PULL_EXISTS,line_length_def]
  \\ qexists_tac `n` \\ fs[]
  \\ fs[LET_DEF,lab_inst_def,get_label_def] \\ srw_tac[][]
  \\ imp_res_tac bytes_in_mem_IMP \\ fs[]
  \\ fs[asm_fetch_aux_def,prog_to_bytes_def,LET_DEF,line_bytes_def,
         bytes_in_memory_APPEND] \\ srw_tac[][]
QED

Theorem IMP_bytes_in_memory_CallFFI:
  code_similar ^s1.code code2 /\
    all_enc_ok mc_conf.target.config labs ffi_names 0 code2 /\
    bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain /\
    (asm_fetch s1 = SOME (LabAsm (CallFFI name) l bytes n)) ==>
    ?tt enc.
      (tt = -&(pos_val s1.pc 0 code2 + (5 + get_ffi_index ffi_names (ExtCall name)) * ffi_offset)) /\
      (enc = mc_conf.target.config.encode (Jump tt)) /\
      bytes_in_memory ((p:'a word) + n2w (pos_val s1.pc 0 code2))
        enc t1.mem t1.mem_domain /\
      asm_ok (Jump tt) (mc_conf: ('a,'state,'b) machine_config).target.config
Proof
  fs[asm_fetch_def,LET_DEF]
  \\ Q.SPEC_TAC (`s1.pc`,`pc`) \\ strip_tac
  \\ Q.SPEC_TAC (`s1.code`,`code1`) \\ strip_tac \\ strip_tac
  \\ mp_tac (IMP_bytes_in_memory |> Q.GENL [`m`,`dm`,`i`,`dm1`]) \\ fs[]
  \\ strip_tac \\ res_tac
  \\ Cases_on `j` \\ fs[line_similar_def] \\ srw_tac[][]
  \\ fs[line_ok_def,enc_with_nop_thm,LET_DEF] \\ srw_tac[][]
  \\ fs[LET_DEF,lab_inst_def,get_label_def] \\ srw_tac[][]
  \\ imp_res_tac bytes_in_mem_IMP \\ fs[]
  \\ fs[asm_fetch_aux_def,prog_to_bytes_def,LET_DEF,line_bytes_def,
         bytes_in_memory_APPEND]
QED

Theorem IMP_bytes_in_memory_Halt:
  code_similar ^s1.code code2 /\
    all_enc_ok mc_conf.target.config labs ffi_names 0 code2 /\
    bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain /\
    (asm_fetch s1 = SOME (LabAsm Halt l bytes n)) ==>
    ?tt enc.
      (tt = -&(pos_val s1.pc 0 code2 + ffi_offset)) /\
      (enc = mc_conf.target.config.encode (Jump tt)) /\
      bytes_in_memory ((p:'a word) + n2w (pos_val s1.pc 0 code2))
        enc t1.mem t1.mem_domain /\
      asm_ok (Jump tt) (mc_conf: ('a,'state,'b) machine_config).target.config
Proof
  fs[asm_fetch_def,LET_DEF]
  \\ Q.SPEC_TAC (`s1.pc`,`pc`) \\ strip_tac
  \\ Q.SPEC_TAC (`s1.code`,`code1`) \\ strip_tac \\ strip_tac
  \\ mp_tac (IMP_bytes_in_memory |> Q.GENL [`m`,`dm`,`i`,`dm1`]) \\ fs[]
  \\ strip_tac \\ res_tac
  \\ Cases_on `j` \\ fs[line_similar_def] \\ srw_tac[][]
  \\ fs[line_ok_def,enc_with_nop_thm,LET_DEF] \\ srw_tac[][]
  \\ fs[LET_DEF,lab_inst_def,get_label_def] \\ srw_tac[][]
  \\ imp_res_tac bytes_in_mem_IMP \\ fs[]
  \\ fs[asm_fetch_aux_def,prog_to_bytes_def,LET_DEF,line_bytes_def,
         bytes_in_memory_APPEND]
QED

Theorem IMP_bytes_in_memory_Install:
  code_similar ^s1.code code2 /\
    all_enc_ok mc_conf.target.config labs ffi_names 0 code2 /\
    bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain /\
    (asm_fetch s1 = SOME (LabAsm Install c l n)) ==>
    ?tt enc.
      (tt = -&(pos_val s1.pc 0 code2 + 2 * ffi_offset)) /\
      (enc = mc_conf.target.config.encode (Jump tt)) /\
      bytes_in_memory ((p:'a word) + n2w (pos_val s1.pc 0 code2))
        enc t1.mem t1.mem_domain /\
      asm_ok (Jump tt) (mc_conf: ('a,'state,'b) machine_config).target.config
Proof
  fs[asm_fetch_def]
  \\ Q.SPEC_TAC (`s1.pc`,`pc`) \\ strip_tac
  \\ Q.SPEC_TAC (`s1.code`,`code1`) \\ strip_tac \\ strip_tac
  \\ mp_tac (IMP_bytes_in_memory |> Q.GENL [`m`,`dm`,`i`,`dm1`]) \\ fs[]
  \\ strip_tac \\ res_tac
  \\ Cases_on `j` \\ fs[line_similar_def] \\ srw_tac[][]
  \\ fs[line_ok_def,enc_with_nop_thm] \\ srw_tac[][]
  \\ fs[lab_inst_def,get_label_def] \\ srw_tac[][]
  \\ imp_res_tac bytes_in_mem_IMP \\ fs[]
  \\ fs[asm_fetch_aux_def,prog_to_bytes_def,LET_DEF,line_bytes_def,
         bytes_in_memory_APPEND]
QED

Theorem IMP_bytes_in_memory_Malloc:
  code_similar ^s1.code code2 /\
    all_enc_ok mc_conf.target.config labs ffi_names 0 code2 /\
    bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain /\
    (asm_fetch s1 = SOME (LabAsm Malloc c l n)) ==>
    ?tt enc.
      (tt = -&(pos_val s1.pc 0 code2 + 3 * ffi_offset)) /\
      (enc = mc_conf.target.config.encode (Jump tt)) /\
      bytes_in_memory ((p:'a word) + n2w (pos_val s1.pc 0 code2))
        enc t1.mem t1.mem_domain /\
      asm_ok (Jump tt) (mc_conf: ('a,'state,'b) machine_config).target.config
Proof
  fs[asm_fetch_def]
  \\ Q.SPEC_TAC (`s1.pc`,`pc`) \\ strip_tac
  \\ Q.SPEC_TAC (`s1.code`,`code1`) \\ strip_tac \\ strip_tac
  \\ mp_tac (IMP_bytes_in_memory |> Q.GENL [`m`,`dm`,`i`,`dm1`]) \\ fs[]
  \\ strip_tac \\ res_tac
  \\ Cases_on `j` \\ fs[line_similar_def] \\ srw_tac[][]
  \\ fs[line_ok_def,enc_with_nop_thm] \\ srw_tac[][]
  \\ fs[lab_inst_def,get_label_def] \\ srw_tac[][]
  \\ imp_res_tac bytes_in_mem_IMP \\ fs[]
  \\ fs[asm_fetch_aux_def,prog_to_bytes_def,LET_DEF,line_bytes_def,
         bytes_in_memory_APPEND]
QED

Theorem IMP_bytes_in_memory_Free:
  code_similar ^s1.code code2 /\
    all_enc_ok mc_conf.target.config labs ffi_names 0 code2 /\
    bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain /\
    (asm_fetch s1 = SOME (LabAsm Free c l n)) ==>
    ?tt enc.
      (tt = -&(pos_val s1.pc 0 code2 + 4 * ffi_offset)) /\
      (enc = mc_conf.target.config.encode (Jump tt)) /\
      bytes_in_memory ((p:'a word) + n2w (pos_val s1.pc 0 code2))
        enc t1.mem t1.mem_domain /\
      asm_ok (Jump tt) (mc_conf: ('a,'state,'b) machine_config).target.config
Proof
  fs[asm_fetch_def]
  \\ Q.SPEC_TAC (`s1.pc`,`pc`) \\ strip_tac
  \\ Q.SPEC_TAC (`s1.code`,`code1`) \\ strip_tac \\ strip_tac
  \\ mp_tac (IMP_bytes_in_memory |> Q.GENL [`m`,`dm`,`i`,`dm1`]) \\ fs[]
  \\ strip_tac \\ res_tac
  \\ Cases_on `j` \\ fs[line_similar_def] \\ srw_tac[][]
  \\ fs[line_ok_def,enc_with_nop_thm] \\ srw_tac[][]
  \\ fs[lab_inst_def,get_label_def] \\ srw_tac[][]
  \\ imp_res_tac bytes_in_mem_IMP \\ fs[]
  \\ fs[asm_fetch_aux_def,prog_to_bytes_def,LET_DEF,line_bytes_def,
         bytes_in_memory_APPEND]
QED

Theorem all_enc_ok_asm_fetch_aux_IMP_line_ok:
  !pc n code2.
    all_enc_ok c labs ffis n code2 /\
    asm_fetch_aux pc code2 = SOME line ==>
    line_ok c labs ffis (pos_val pc n code2) line
Proof
  ho_match_mp_tac pos_val_ind >>
  rpt strip_tac
  >- gvs[asm_fetch_aux_def]
  >- gvs[asm_fetch_aux_def,all_enc_ok_def,pos_val_def]
  >- (
    Cases_on `y` >>
    fs[is_Label_def,all_enc_ok_def,line_ok_def,pos_val_def,asm_fetch_aux_def] >>
    Cases_on `pc` >>
    fs[] >>
    Cases_on `a` >>
    gvs[line_ok_def])
QED

Theorem code_similar_IMP_asm_fetch_aux_line_similar:
  !pc code1 code2.
    code_similar code1 code2 ==>
    OPTREL line_similar (asm_fetch_aux pc code1) (asm_fetch_aux pc code2)
Proof
  ho_match_mp_tac asm_fetch_aux_ind >>
  rpt strip_tac >>
  Cases_on `code2` >>
  fs[code_similar_def] >>
  Cases_on `h` >>
  fs[code_similar_def,line_similar_def,asm_fetch_aux_def] >>
  Cases_on `y` >>
  Cases_on `y'` >>
  fs[line_similar_def,asm_fetch_aux_def,code_similar_def] >>
  Cases_on `pc` >>
  fs[line_similar_def,code_similar_def,asm_fetch_aux_def]
QED

Theorem asm_fetch_aux_pos_val_LENGTH_EQ:
!pc n code2 line.
  asm_fetch_aux pc code2 = SOME line /\
  all_enc_ok conf labs ffi_names n code2 /\
  pos_val (pc + 1) n code2 = LENGTH bytes' + pos_val pc n code2 ==>
  LENGTH (line_bytes line) = LENGTH (bytes': word8 list)
Proof
  ho_match_mp_tac pos_val_ind >>
  rpt strip_tac
  >- gvs[asm_fetch_aux_def]
  >- gvs[all_enc_ok_def, pos_val_def,asm_fetch_aux_def]
  >- (
    Cases_on `y` >> gvs[is_Label_def]
    >- gvs[pos_val_def,all_enc_ok_def,asm_fetch_aux_def] >>
    Cases_on `pc` >>
    gvs[line_length_def,all_enc_ok_def,pos_val_def,line_ok_def,asm_fetch_aux_def] >>
    drule pos_val_0 >>
    gvs[])
QED

Theorem IMP_bytes_in_memory_ShareMem:
  (asm_fetch_aux s1.pc s1.code = SOME (Asm (ShareMem mop r ad) l n)) /\
  code_similar ^s1.code code2 /\
  all_enc_ok mc_conf.target.config labs ffi_names 0 code2 /\
  bytes_in_mem p (prog_to_bytes code2) t1.mem t1.mem_domain s1.mem_domain
  ==>
  ?bytes.
    asm_fetch_aux s1.pc code2 = SOME (Asm (ShareMem mop r ad)
      bytes (LENGTH bytes)) /\
    enc_with_nop mc_conf.target.config.encode (Inst (Mem mop r ad)) bytes /\
    bytes_in_memory ((p:'a word) + n2w (pos_val s1.pc 0 code2))
      bytes t1.mem t1.mem_domain /\
    bytes_in_mem ((p:'a word) + n2w (pos_val s1.pc 0 code2))
      bytes t1.mem t1.mem_domain s1.mem_domain /\
    (pos_val (s1.pc+1) 0 code2 = pos_val s1.pc 0 code2 + LENGTH bytes) /\
    asm_ok (Inst (Mem mop r ad)) (mc_conf: ('a,'state,'b) machine_config).target.config
Proof
  rpt strip_tac
  \\ drule_all IMP_bytes_in_memory
  \\ rpt strip_tac
  \\ Cases_on `j` >> gvs[line_similar_def,line_ok_def,enc_with_nop_thm]
  \\ rw[PULL_EXISTS]
  \\ imp_res_tac bytes_in_mem_IMP
  \\ qexists `n''`
  \\ fs[asm_fetch_aux_def,prog_to_bytes_def,line_bytes_def,
    bytes_in_mem_APPEND,line_length_def]
  \\ drule_all $ GEN_ALL code_similar_IMP_asm_fetch_aux_line_similar
  \\ disch_then $ qspec_then `s1.pc` assume_tac o REWRITE_RULE[OPTREL_def]
  \\ gvs[AllCaseEqs()]
  \\ drule_all $ GEN_ALL all_enc_ok_asm_fetch_aux_IMP_line_ok
  \\ Cases_on `y0`
  \\ gvs[line_similar_def,line_ok_def, compile_shmem_def]
  \\ strip_tac
  \\ `l' = mc_conf.target.config.encode (Inst (Mem mop r ad)) ++
        FLAT (REPLICATE n'' (mc_conf.target.config.encode (Inst Skip)))`
     suffices_by gvs[]
  \\ qabbrev_tac
     `bytes = mc_conf.target.config.encode (Inst (Mem mop r ad)) ++
        FLAT (REPLICATE n'' (mc_conf.target.config.encode (Inst Skip)))`
  \\ drule $ GEN_ALL asm_fetch_aux_pos_val_LENGTH_EQ
  \\ disch_then imp_res_tac
  \\ first_x_assum $ qspec_then `bytes` mp_tac
  \\ impl_tac
  >- (qunabbrev_tac `bytes` >> fs[LENGTH_APPEND])
  \\ strip_tac
  \\ qunabbrev_tac `bytes`
  \\ gvs[line_length_def,enc_with_nop_thm,FLAT_REPLICATE_NIL]
QED

Theorem bytes_in_mem_IMP_memory:
  !xs a.
      (!a. ~(a IN dm1) ==> m a = m1 a) ==>
      bytes_in_mem a xs m dm dm1 ==>
      bytes_in_memory a xs m1 dm
Proof
  Induct \\ full_simp_tac(srw_ss())[bytes_in_memory_def,bytes_in_mem_def]
QED

(* read/write bytearrays for FFI *)

Theorem read_bytearray_state_rel:
  !n a x.
      state_rel (mc_conf,code2,labs,p) s1 t1 ms1 /\
      (read_bytearray a n (mem_load_byte_aux s1.mem s1.mem_domain s1.be) = SOME x) ==>
      (read_bytearray a n
        (\a. if a IN mem_addresses mc_conf then SOME (t1.mem a) else NONE) =
       SOME x)
Proof
  Induct
  \\ full_simp_tac(srw_ss())[read_bytearray_def]
  \\ rpt strip_tac
  \\ Cases_on `mem_load_byte_aux s1.mem s1.mem_domain s1.be a` \\ full_simp_tac(srw_ss())[]
  \\ Cases_on `read_bytearray (a + 1w) n (mem_load_byte_aux s1.mem s1.mem_domain s1.be)` \\ full_simp_tac(srw_ss())[]
  \\ res_tac \\ full_simp_tac(srw_ss())[] \\ full_simp_tac(srw_ss())[state_rel_def,mem_load_byte_aux_def]
  \\ Cases_on `s1.mem (byte_align a)` \\ full_simp_tac(srw_ss())[] \\ srw_tac[][]
  \\ FIRST_X_ASSUM (Q.SPEC_THEN `a` mp_tac) \\ full_simp_tac(srw_ss())[]
  \\ rpt strip_tac \\ full_simp_tac(srw_ss())[word_loc_val_def]
  \\ rev_full_simp_tac(srw_ss())[word_loc_val_byte_def,word_loc_val_def]
QED

Theorem IMP_has_io_name:
  (asm_fetch s1 = SOME (LabAsm (CallFFI index) l bytes n)) ==>
    has_io_name index s1.code
Proof
  full_simp_tac(srw_ss())[asm_fetch_def]
  \\ Q.SPEC_TAC (`s1.pc`,`pc`)
  \\ Q.SPEC_TAC (`s1.code`,`code`)
  \\ HO_MATCH_MP_TAC asm_code_length_ind \\ rpt strip_tac
  \\ full_simp_tac(srw_ss())[asm_fetch_aux_def,has_io_name_def] \\ res_tac
  \\ Cases_on `is_Label y` \\ full_simp_tac(srw_ss())[]
  THEN1 (Cases_on `y` \\ full_simp_tac(srw_ss())[is_Label_def] \\ res_tac)
  \\ Cases_on `pc = 0` \\ full_simp_tac(srw_ss())[] \\ res_tac \\ full_simp_tac(srw_ss())[]
QED

Theorem bytes_in_mem_asm_write_bytearray_lemma[local]:
  !xs p.
      (!a. ~(a IN k) ==> (m1 a = m2 a)) ==>
      bytes_in_mem p xs m1 d k ==>
      bytes_in_mem p xs m2 d k
Proof
  Induct \\ full_simp_tac(srw_ss())[bytes_in_mem_def]
QED

Theorem bytes_in_mem_asm_write_bytearray:
  (∀a. byte_align a ∈ s1.mem_domain ⇒ a ∈ s1.mem_domain) ∧
    (read_bytearray c1 (LENGTH new_bytes) (mem_load_byte_aux s1.mem s1.mem_domain s1.be) = SOME x) ==>
    bytes_in_mem p xs t1.mem t1.mem_domain s1.mem_domain ==>
    bytes_in_mem p xs
      (asm_write_bytearray c1 new_bytes t1.mem) t1.mem_domain s1.mem_domain
Proof
  STRIP_TAC \\ match_mp_tac bytes_in_mem_asm_write_bytearray_lemma
  \\ POP_ASSUM MP_TAC
  \\ Q.SPEC_TAC (`c1`,`a`)
  \\ Q.SPEC_TAC (`x`,`x`)
  \\ Q.SPEC_TAC (`t1.mem`,`m`)
  \\ Induct_on `new_bytes`
  \\ full_simp_tac(srw_ss())[asm_write_bytearray_def]
  \\ REPEAT STRIP_TAC
  \\ full_simp_tac(srw_ss())[read_bytearray_def]
  \\ BasicProvers.EVERY_CASE_TAC \\ full_simp_tac(srw_ss())[] \\ srw_tac[][]
  \\ full_simp_tac(srw_ss())[PULL_FORALL]
  \\ res_tac
  \\ POP_ASSUM (fn th => ONCE_REWRITE_TAC [GSYM th])
  \\ full_simp_tac(srw_ss())[mem_load_byte_aux_def]
  \\ BasicProvers.EVERY_CASE_TAC \\ full_simp_tac(srw_ss())[] \\ srw_tac[][]
  \\ srw_tac[][combinTheory.APPLY_UPDATE_THM]
  \\ full_simp_tac(srw_ss())[] \\ res_tac
QED

Theorem write_bytearray_NOT_Loc[local]:
  !xs c1 s1 a c.
      (s1.mem a = Word c) ==>
      (write_bytearray c1 xs s1.mem s1.mem_domain s1.be) a <> Loc n n0
Proof
  Induct \\ full_simp_tac(srw_ss())[write_bytearray_def,mem_store_byte_aux_def]
  \\ rpt strip_tac \\ res_tac
  \\ BasicProvers.EVERY_CASE_TAC \\ full_simp_tac(srw_ss())[]
  \\ full_simp_tac(srw_ss())[labSemTheory.upd_mem_def] \\ srw_tac[][] \\ full_simp_tac(srw_ss())[APPLY_UPDATE_THM]
  \\ BasicProvers.EVERY_CASE_TAC \\ full_simp_tac(srw_ss())[] \\ rev_full_simp_tac(srw_ss())[]
QED

Theorem CallFFI_bytearray_lemma:
  byte_align (a:'a word) IN s1.mem_domain /\ good_dimindex (:'a) /\
    a IN t1.mem_domain /\
    a IN s1.mem_domain /\
    (s1.be = mc_conf.target.config.big_endian) /\
    (read_bytearray c1 (LENGTH new_bytes) (mem_load_byte_aux s1.mem s1.mem_domain s1.be) = SOME x) /\
    (word_loc_val_byte p labs s1.mem a mc_conf.target.config.big_endian =
       SOME (t1.mem a)) ==>
    (word_loc_val_byte p labs (write_bytearray c1 new_bytes s1.mem s1.mem_domain s1.be) a
       mc_conf.target.config.big_endian =
     SOME (asm_write_bytearray c1 new_bytes t1.mem a))
Proof
  Q.SPEC_TAC (`s1`,`s1`) \\ Q.SPEC_TAC (`t1`,`t1`) \\ Q.SPEC_TAC (`c1`,`c1`)
  \\ Q.SPEC_TAC (`x`,`x`) \\ Q.SPEC_TAC (`new_bytes`,`xs`) \\ Induct
  \\ full_simp_tac(srw_ss())[asm_write_bytearray_def,write_bytearray_def,read_bytearray_def]
  \\ rpt strip_tac
  \\ Cases_on `mem_load_byte_aux s1.mem s1.mem_domain s1.be c1` \\ full_simp_tac(srw_ss())[]
  \\ Cases_on `read_bytearray (c1 + 1w) (LENGTH xs) (mem_load_byte_aux s1.mem s1.mem_domain s1.be)`
  \\ full_simp_tac(srw_ss())[] \\ srw_tac[][]
  \\ qmatch_assum_rename_tac
       `read_bytearray (c1 + 1w) (LENGTH xs) (mem_load_byte_aux s1.mem s1.mem_domain s1.be) = SOME y`
  \\ FIRST_X_ASSUM (MP_TAC o Q.SPECL [`y`,`c1+1w`,`t1`,`s1`])
  \\ full_simp_tac(srw_ss())[] \\ rpt strip_tac \\ full_simp_tac(srw_ss())[mem_store_byte_aux_def]
  \\ reverse (Cases_on `(write_bytearray (c1 + 1w)
       xs s1.mem s1.mem_domain mc_conf.target.config.big_endian) (byte_align c1)`)
  \\ full_simp_tac(srw_ss())[] THEN1
   (full_simp_tac(srw_ss())[mem_load_byte_aux_def]
    \\ Cases_on `s1.mem (byte_align c1)` \\ full_simp_tac(srw_ss())[] \\ srw_tac[][]
    \\ imp_res_tac write_bytearray_NOT_Loc \\ rev_full_simp_tac(srw_ss())[] \\ full_simp_tac(srw_ss())[])
  \\ `byte_align c1 IN s1.mem_domain` by
    (full_simp_tac(srw_ss())[mem_load_byte_aux_def] \\ every_case_tac \\ full_simp_tac(srw_ss())[])
  \\ full_simp_tac(srw_ss())[labSemTheory.upd_mem_def,word_loc_val_byte_def,APPLY_UPDATE_THM]
  \\ Cases_on `a = c1` \\ full_simp_tac(srw_ss())[word_loc_val_def,good_dimindex_get_byte_set_byte]
  \\ Cases_on `byte_align c1 = byte_align a` \\ full_simp_tac(srw_ss())[word_loc_val_def]
  \\ full_simp_tac(srw_ss())[get_byte_set_byte_diff]
QED

(* inst correct *)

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

Theorem aligned_2_imp:
   aligned 2 (x:'a word) /\ dimindex (:'a) = 32 ==>
    byte_align x = x ∧
    byte_align (x + 1w) = x ∧
    byte_align (x + 2w) = x ∧
    byte_align (x + 3w) = x
Proof
  rw [alignmentTheory.byte_align_def, GSYM alignmentTheory.aligned_def]
  \\ match_mp_tac alignmentTheory.align_add_aligned
  \\ simp [wordsTheory.dimword_def]
QED

Theorem aligned_2_not_eq:
   aligned 2 (x:'a word) ∧ dimindex(:'a) = 32 ∧
    x ≠ byte_align a ⇒
    x ≠ a ∧
    x+1w ≠ a ∧
    x+2w ≠ a ∧
    x+3w ≠ a
Proof
  metis_tac[aligned_2_imp]
QED

Theorem aligned_3_imp:
   aligned 3 (x:'a word) /\ dimindex (:'a) = 64 ==>
    byte_align x = x ∧
    byte_align (x + 1w) = x ∧
    byte_align (x + 2w) = x ∧
    byte_align (x + 3w) = x ∧
    byte_align (x + 4w) = x ∧
    byte_align (x + 5w) = x ∧
    byte_align (x + 6w) = x ∧
    byte_align (x + 7w) = x
Proof
  rw [alignmentTheory.byte_align_def, GSYM alignmentTheory.aligned_def]
  \\ match_mp_tac alignmentTheory.align_add_aligned
  \\ simp [wordsTheory.dimword_def]
QED

Theorem aligned_3_not_eq:
   aligned 3 (x:'a word) ∧ dimindex(:'a) = 64 ∧
    x ≠ byte_align a ⇒
    x ≠ a ∧
    x+1w ≠ a ∧
    x+2w ≠ a ∧
    x+3w ≠ a ∧
    x+4w ≠ a ∧
    x+5w ≠ a ∧
    x+6w ≠ a ∧
    x+7w ≠ a
Proof
    metis_tac[aligned_3_imp]
QED

Theorem dimword_eq_32_imp_or_bytes[local]:
  dimindex (:'a) = 32 ==>
    (w2w ((w2w (x:'a word)):word8) ||
     w2w ((w2w (x ⋙ 8)):word8) ≪ 8 ||
     w2w ((w2w (x ⋙ 16)):word8) ≪ 16 ||
     w2w ((w2w (x ⋙ 24)):word8) ≪ 24) = x
Proof
  srw_tac [wordsLib.WORD_BIT_EQ_ss, boolSimps.CONJ_ss] []
QED

Theorem dimword_eq_64_imp_or_bytes[local]:
  dimindex (:'a) = 64 ==>
    (w2w ((w2w (x:'a word)):word8) ||
     w2w ((w2w (x ⋙ 8)):word8) ≪ 8 ||
     w2w ((w2w (x ⋙ 16)):word8) ≪ 16 ||
     w2w ((w2w (x ⋙ 24)):word8) ≪ 24 ||
     w2w ((w2w (x ⋙ 32)):word8) ≪ 32 ||
     w2w ((w2w (x ⋙ 40)):word8) ≪ 40 ||
     w2w ((w2w (x ⋙ 48)):word8) ≪ 48 ||
     w2w ((w2w (x ⋙ 56)):word8) ≪ 56) = x
Proof
  srw_tac [wordsLib.WORD_BIT_EQ_ss, boolSimps.CONJ_ss] []
QED

Theorem byte_align_32_eq[local]:
  dimindex (:'a) = 32 ⇒
  byte_align (a:'a word) +n2w (w2n a MOD 4) = a
Proof
  Cases_on`a`>>
  rw[alignmentTheory.byte_align_def]>>
  fs[alignmentTheory.align_w2n,word_add_n2w]>>rfs[dimword_def]>>
  Q.SPEC_THEN `4n` mp_tac DIVISION>>
  fs[]>>disch_then (Q.SPEC_THEN`n` assume_tac)>>
  simp[]
QED

Theorem byte_align_64_eq[local]:
  dimindex (:'a) = 64 ⇒
  byte_align (a:'a word) +n2w (w2n a MOD 8) = a
Proof
  Cases_on`a`>>
  rw[alignmentTheory.byte_align_def]>>
  fs[alignmentTheory.align_w2n,word_add_n2w]>>rfs[dimword_def]>>
  Q.SPEC_THEN `8n` mp_tac DIVISION>>
  fs[]>>disch_then (Q.SPEC_THEN`n` assume_tac)>>
  simp[]
QED

Theorem byte_align_32_IMP[local]:
  dimindex(:'a) = 32 ⇒
  (byte_align a = a ⇒ w2n a MOD 4 = 0) ∧
  (byte_align a + (1w:'a word) = a ⇒ w2n a MOD 4 = 1) ∧
  (byte_align a + (2w:'a word) = a ⇒ w2n a MOD 4 = 2) ∧
  (byte_align a + (3w:'a word) = a ⇒ w2n a MOD 4 = 3)
Proof
  rw[]>>imp_res_tac byte_align_32_eq>>fs[]>>
  qpat_x_assum`_=a` mp_tac>>
  qabbrev_tac`ba = byte_align a`>>
  qabbrev_tac`ca = w2n a MOD 4`>>
  first_x_assum(qspec_then`a` (SUBST1_TAC o SYM))>>
  unabbrev_all_tac>>
  fs[dimword_def,addressTheory.WORD_EQ_ADD_CANCEL]>>
  Q.ISPECL_THEN[`32n`,`w2n a MOD 4`] assume_tac bitTheory.MOD_ZERO_GT>>
  fs[]>>
  Q.ISPECL_THEN [`w2n a`,`4n`] assume_tac MOD_LESS>>
  DECIDE_TAC
QED

Theorem MOD4_CASES[local]:
  ∀n. n MOD 4 = 0 ∨ n MOD 4 = 1 ∨ n MOD 4 = 2 ∨ n MOD 4 = 3
Proof
  rw[]>>`n MOD 4 < 4` by fs []
  \\ IMP_RES_TAC (DECIDE
       ``n < 4 ==> (n = 0) \/ (n = 1) \/ (n = 2) \/ (n = 3:num)``)
  \\ fs []
QED

Theorem byte_align_32_CASES[local]:
  dimindex(:'a) = 32 ⇒
  byte_align a + (3w:'a word) = a ∨
  byte_align a + (2w:'a word) = a ∨
  byte_align a + (1w:'a word) = a ∨
  byte_align a = a
Proof
  rw[]>>imp_res_tac byte_align_32_eq>>
  pop_assum(qspec_then`a` assume_tac)>>
  Q.SPEC_THEN `w2n a` mp_tac MOD4_CASES>>rw[]>>
  fs[]
QED

Theorem MOD8_CASES[local]:
  ∀n. n MOD 8 = 0 ∨ n MOD 8 = 1 ∨ n MOD 8 = 2 ∨ n MOD 8 = 3 ∨
      n MOD 8 = 4 ∨ n MOD 8 = 5 ∨ n MOD 8 = 6 ∨ n MOD 8 = 7
Proof
  rw[]>>`n MOD 8 < 8` by fs []
  \\ IMP_RES_TAC (DECIDE
       ``n < 8 ==> (n = 0) \/ (n = 1) \/ (n = 2) \/ (n = 3:num) \/
                   (n = 4) \/ (n = 5) \/ (n = 6) \/ (n = 7)``)
  \\ fs []
QED

Theorem byte_align_64_CASES[local]:
  dimindex(:'a) = 64 ⇒
  byte_align a + (7w:'a word) = a ∨
  byte_align a + (6w:'a word) = a ∨
  byte_align a + (5w:'a word) = a ∨
  byte_align a + (4w:'a word) = a ∨
  byte_align a + (3w:'a word) = a ∨
  byte_align a + (2w:'a word) = a ∨
  byte_align a + (1w:'a word) = a ∨
  byte_align a = a
Proof
  rw[]>>imp_res_tac byte_align_64_eq>>
  pop_assum(qspec_then`a` assume_tac)>>
  Q.SPEC_THEN `w2n a` mp_tac MOD8_CASES>>rw[]>>
  fs[]
QED

Theorem byte_align_64_IMP[local]:
  dimindex(:'a) = 64 ⇒
  (byte_align a + (7w:'a word) = a ⇒ w2n a MOD 8 = 7) ∧
  (byte_align a + (6w:'a word) = a ⇒ w2n a MOD 8 = 6) ∧
  (byte_align a + (5w:'a word) = a ⇒ w2n a MOD 8 = 5) ∧
  (byte_align a + (4w:'a word) = a ⇒ w2n a MOD 8 = 4) ∧
  (byte_align a + (3w:'a word) = a ⇒ w2n a MOD 8 = 3) ∧
  (byte_align a + (2w:'a word) = a ⇒ w2n a MOD 8 = 2) ∧
  (byte_align a + (1w:'a word) = a ⇒ w2n a MOD 8 = 1) ∧
  (byte_align a = a ⇒ w2n a MOD 8 = 0)
Proof
  rw[]>>imp_res_tac byte_align_64_eq>>fs[]>>
  qpat_x_assum`_=a` mp_tac>>
  qabbrev_tac`ba = byte_align a`>>
  qabbrev_tac`ca = w2n a MOD 8`>>
  first_x_assum(qspec_then`a` (SUBST1_TAC o SYM))>>
  unabbrev_all_tac>>
  fs[dimword_def,addressTheory.WORD_EQ_ADD_CANCEL]>>
  Q.ISPECL_THEN[`64n`,`w2n a MOD 8`] assume_tac bitTheory.MOD_ZERO_GT>>
  fs[]>>
  Q.ISPECL_THEN [`w2n a`,`8n`] assume_tac MOD_LESS>>
  DECIDE_TAC
QED

Theorem arith_upd_lemma[local]:
  (∀r. word_loc_val p labs (read_reg r s1) = SOME (t1.regs r)) ∧ ¬(arith_upd a s1).failed ⇒
   ∀r. word_loc_val p labs (read_reg r (arith_upd a s1)) =
       SOME ((arith_upd a t1).regs r)
Proof
  Cases_on`a`>>srw_tac[][arith_upd_def]>- (
    every_case_tac >> full_simp_tac(srw_ss())[] >>
    EVAL_TAC >> srw_tac[][] >>
    metis_tac[] )
  >- (
    pop_assum mp_tac >>
    reverse BasicProvers.TOP_CASE_TAC >- EVAL_TAC >>
    reverse BasicProvers.TOP_CASE_TAC >- EVAL_TAC >>
    qmatch_assum_rename_tac`read_reg rr _ = _` >>
    first_assum(qspec_then`rr`mp_tac) >>
    first_assum(SUBST1_TAC) >>
    EVAL_TAC >> strip_tac >>
    Cases_on`b` >> EVAL_TAC >> srw_tac[][] >> full_simp_tac(srw_ss())[] >>
    EVAL_TAC >>
    qpat_x_assum`_ = Word c`mp_tac >>
    Cases_on`r` >> EVAL_TAC >> srw_tac[][] >>
    qmatch_assum_rename_tac`read_reg r2 _ = _` >>
    first_x_assum(qspec_then`r2`mp_tac) >>
    simp[] >> EVAL_TAC >> srw_tac[][])
  >- (
    computeLib.RESTR_EVAL_TAC [``integer_word$i2w``] >>
    every_case_tac >> full_simp_tac(srw_ss())[APPLY_UPDATE_THM] >> srw_tac[][] >>
    gvs [] >>
    rpt $ pop_assum mp_tac >>
    computeLib.RESTR_EVAL_TAC [``integer_word$i2w``] >>
    rw [] >>
    Cases_on`r` >> computeLib.RESTR_EVAL_TAC [``integer_word$i2w``] >> srw_tac[][] >> gvs [reg_imm_def]
    >- (* TODO Don't rely on auto-generated names... *)
     (first_assum(qspec_then`n`mp_tac) >>
      first_x_assum(qspec_then‘n0’mp_tac) >>
      simp[] >> computeLib.RESTR_EVAL_TAC [``integer_word$i2w``] >> srw_tac[][]) >>
    qmatch_assum_rename_tac`read_reg r2 _ = _` >>
    first_x_assum(qspec_then`r2`mp_tac) >>
    simp[] >> computeLib.RESTR_EVAL_TAC [``integer_word$i2w``] >> srw_tac[][])
  >> (
    unabbrev_all_tac
    \\ first_assum(qspec_then`n0`mp_tac)
    \\ first_assum(qspec_then`n1`mp_tac)
    \\ first_assum(qspec_then`n2`mp_tac)
    \\ first_assum(qspec_then`n3`mp_tac)
    \\ first_x_assum(qspec_then`r`mp_tac)
    \\ every_case_tac \\ fs[]
    \\ EVAL_TAC \\ rw[] \\ EVAL_TAC \\ fs[]
    \\ fs[read_reg_def]
    \\ fs[labSemTheory.assert_def])
QED

(* The lab and asm versions should be in their individual props *)
Theorem arith_upd_fp_regs[simp]:
    ((arith_upd a s).fp_regs = s.fp_regs ∧
  (arith_upd a (t:'a asm_state)).fp_regs = t.fp_regs)
Proof
  Cases_on`a`>>
  TRY(Cases_on`b`)>>
  EVAL_TAC>>fs[]>>every_case_tac>>
  fs[]
QED

Theorem fp_upd_lemma[local]:
  (∀r. word_loc_val p labs (read_reg r s1) = SOME (t1.regs r)) ∧
  (!r. s1.fp_regs r = t1.fp_regs r) /\
   ¬(fp_upd f s1).failed ⇒
  (∀r. (fp_upd f s1).fp_regs r = (fp_upd f t1).fp_regs r) ∧
  ∀r.
    word_loc_val p labs (read_reg r (fp_upd f s1)) =
    SOME ((fp_upd f t1).regs r)
Proof
  strip_tac>>Cases_on`f`>>fs[fp_upd_def,read_fp_reg_def,labSemTheory.read_fp_reg_def,upd_reg_def,labSemTheory.upd_reg_def]>>
  TRY(rw[]>>EVAL_TAC>>rw[]>>EVAL_TAC>>NO_TAC)
  >-
    (IF_CASES_TAC>>fs[]>>
    Cases_on`read_reg n0 s1`>>fs[labSemTheory.assert_def]
    >-
      (last_assum(qspec_then`n0` mp_tac)>>
      pop_assum SUBST1_TAC>>EVAL_TAC>>rw[])
    >>
      Cases_on`read_reg n1 s1`>>fs[labSemTheory.assert_def]>>
      last_assum(qspec_then`n0` mp_tac)>>
      last_assum(qspec_then`n1` mp_tac)>>
      pop_assum SUBST1_TAC>>
      pop_assum SUBST1_TAC>>
      EVAL_TAC>>rw[])
  >>
    TOP_CASE_TAC>>rfs[]>>fs[labSemTheory.assert_def]>>
    IF_CASES_TAC>>fs[]>>
    rw[]>>EVAL_TAC>>rw[]
QED

Theorem Inst_share_mem_pc_update_helper:
  share_mem_state_rel mc_conf s1 t1 ms1 /\
  target_state_rel mc_conf.target (t1 with pc := pc') ms2 ==>
  share_mem_state_rel mc_conf (s1 with <|pc := s1.pc + 1; clock := s1.clock − 1|>)
    (t1 with pc := pc') ms2
Proof
  rw[share_mem_state_rel_def]
  >> metis_tac[]
QED

Theorem Inst_share_mem_reg_update_helper:
  share_mem_state_rel mc_conf s1 t1 ms1 /\
  target_state_rel mc_conf.target
    (t1 with <| regs := (n =+ c) t1.regs; pc := pc'|>) ms2 ==>
  share_mem_state_rel mc_conf (s1 with
    <| regs := (n =+ Word c) s1.regs; pc := s1.pc + 1; clock := s1.clock − 1|>)
    (t1 with <|regs := (n =+ c) t1.regs; pc := pc'|>) ms2
Proof
  rw[share_mem_state_rel_def]
  >> metis_tac[]
QED

Theorem arith_upd_share_mem_domain_unchange:
  (arith_upd a s1).shared_mem_domain = s1.shared_mem_domain
Proof
  Cases_on `a`
  \\ fs[arith_upd_def]
  \\ rpt (TOP_CASE_TAC >> fs[labSemTheory.upd_reg_def,labSemTheory.assert_def])
  \\ Cases_on `b`
  \\ fs[labSemTheory.binop_upd_def, labSemTheory.upd_reg_def]
QED

Theorem fp_upd_share_mem_domain_unchange:
  (fp_upd f s1).shared_mem_domain = s1.shared_mem_domain
Proof
  Cases_on `f` >> fs[fp_upd_def,labSemTheory.upd_reg_def, labSemTheory.upd_fp_reg_def]
  \\ rpt (TOP_CASE_TAC >>
  fs[labSemTheory.assert_def,labSemTheory.upd_fp_reg_def,APPLY_UPDATE_THM])
QED

val share_mem_state_rel_tac =
  rw[] >>
  gvs[IMP_CONJ_THM, AND_IMP_INTRO] >>
  first_x_assum (drule_all_then strip_assume_tac) >> gvs[]

Theorem align2_not_align3_4w:
  ¬ aligned 3 x ∧ aligned 2 (x:'a word) ∧ dimindex (:'a) = 64 ⇒
  x = byte_align x + 4w ∧
  x + 1w = byte_align x + 5w ∧
  x + 2w = byte_align x + 6w ∧
  x + 3w = byte_align x + 7w
Proof
  strip_tac>>
  drule_then (qspec_then ‘x’ mp_tac) byte_align_64_CASES>>
  strip_tac
  >~[‘byte_align x + 4w = x’]
  >- (rw[]>>pop_assum (fn h => simp[Once (GSYM h),SimpLHS]))>>
  TRY (qpat_x_assum ‘¬aligned 3 _’ mp_tac>>
  pop_assum (fn h => fs[Once (GSYM h)])>>
  strip_tac>>fs[byte_align_def,aligned_def]>>
  gvs[align_align]>>NO_TAC)>>
  qpat_x_assum ‘aligned 2 _’ mp_tac>>
  pop_assum (fn h => fs[Once (GSYM h)])>>
  fs[aligned_def,byte_align_def]>>
  ‘aligned 2 (align 3 x)’ by fs[aligned_def,align_align_MAX]>>
  fs[align_add_aligned_gen]>>
  rfs[align_w2n,dimword_def]>>gvs[]
QED

Theorem arith_upd_not_failed[local]:
  ¬(t:'a asm_state).failed ∧
  (∀r. word_loc_val p labs
    (read_reg r (s:('a,'c,'ffi) labSem$state)) = SOME (t.regs r)) ∧
  ¬(labSem$arith_upd a s).failed ⇒
  ¬(asmSem$arith_upd a t).failed
Proof
  strip_tac >>
  namedCases_on `a`
    ["b rd ra ri", "sh rd ra ri", "rd ra rb", "rh rl ra rb",
     "rq rr rh rl rb", "rd ra rb rc", "rd ra rb ro", "rd ra rb ro",
     "rd ra rb ro", "rq rr ra rb"] >>
  simp[asmSemTheory.arith_upd_def, asmSemTheory.upd_reg_def,
       asmSemTheory.assert_def]
  >- (
    namedCases_on `ri` ["rc", "imm"] >> simp[] >>
    qpat_assum `!r. word_loc_val _ _ _ = SOME _`
      (qspec_then `rc` assume_tac) >>
    namedCases_on `read_reg ra s` ["wa", "la oa"] >>
    namedCases_on `read_reg rc s` ["wc", "lc oc"] >>
    gvs[labSemTheory.arith_upd_def, labSemTheory.reg_imm_def,
        labSemTheory.assert_def, labSemTheory.upd_reg_def,
        word_loc_val_def, asmSemTheory.read_reg_def])
  >- (
    qpat_assum `!r. word_loc_val _ _ _ = SOME _`
      (qspec_then `rb` assume_tac) >>
    namedCases_on `read_reg ra s` ["wa", "la oa"] >>
    namedCases_on `read_reg rb s` ["wb", "lb ob"] >>
    gvs[labSemTheory.arith_upd_def, labSemTheory.assert_def,
        labSemTheory.upd_reg_def, word_loc_val_def,
        asmSemTheory.read_reg_def])
  >- (
    qpat_assum `!r. word_loc_val _ _ _ = SOME _`
      (qspec_then `rh` assume_tac) >>
    qpat_assum `!r. word_loc_val _ _ _ = SOME _`
      (qspec_then `rl` assume_tac) >>
    qpat_assum `!r. word_loc_val _ _ _ = SOME _`
      (qspec_then `rb` assume_tac) >>
    namedCases_on `read_reg rh s` ["wh", "lh oh"] >>
    namedCases_on `read_reg rl s` ["wl", "ll ol"] >>
    namedCases_on `read_reg rb s` ["wb", "lb ob"] >>
    gvs[labSemTheory.arith_upd_def, labSemTheory.assert_def,
        labSemTheory.upd_reg_def, word_loc_val_def,
        asmSemTheory.read_reg_def, ADD_COMM, MULT_COMM])
  >> qpat_assum `!r. word_loc_val _ _ _ = SOME _`
       (qspec_then `ra` assume_tac)
  >> qpat_assum `!r. word_loc_val _ _ _ = SOME _`
       (qspec_then `rb` assume_tac)
  >> namedCases_on `read_reg ra s` ["wa", "la oa"]
  >> namedCases_on `read_reg rb s` ["wb", "lb ob"]
  >> gvs[labSemTheory.arith_upd_def, labSemTheory.assert_def,
         labSemTheory.upd_reg_def, word_loc_val_def,
         asmSemTheory.read_reg_def]
QED

Theorem arith_upd_state_rel[local]:
  ¬(arith_upd a s1).failed ∧
  state_rel (mc_conf,code2,labs,p) s1 t1 ms1 ∧
  (pos_val (s1.pc + 1) 0 code2 = pos_val s1.pc 0 code2 + LENGTH bytes') ⇒
  ¬(arith_upd a t1).failed ∧
  (target_state_rel mc_conf.target
     (upd_pc (n2w (LENGTH bytes') + t1.pc) (arith_upd a t1)) ms2 ⇒
   state_rel (mc_conf,code2,labs,p) (inc_pc (dec_clock (arith_upd a s1)))
     (upd_pc (n2w (LENGTH bytes') + t1.pc) (arith_upd a t1)) ms2)
Proof
  strip_tac >>
  conj_asm1_tac >- (
    fs[state_rel_def] >> metis_tac[arith_upd_not_failed]) >>
  strip_tac >>
  simp[inc_pc_dec_clock, dec_clock_def] >>
  match_mp_tac state_rel_clock >>
  fs[state_rel_def] >>
  simp[GSYM word_add_n2w] >>
  fsrw_tac[ARITH_ss][] >>
  conj_tac >- metis_tac[] >>
  conj_tac >- (rw[] >> metis_tac[]) >>
  conj_tac >- metis_tac[] >>
  conj_tac >- (match_mp_tac arith_upd_lemma >> rw[]) >>
  conj_tac >- fs[GSYM word_add_n2w] >>
  conj_tac >- metis_tac[] >>
  conj_tac >- rfs[] >>
  fs[upd_pc_def, inc_pc_def, arith_upd_def, share_mem_state_rel_def] >>
  rw[] >> gvs[IMP_CONJ_THM, AND_IMP_INTRO] >>
  first_x_assum (drule_all_then strip_assume_tac) >> gvs[]
QED

Theorem Inst_lemma:
  ~(asm_inst i s1).failed /\
   state_rel ((mc_conf: ('a,'state,'b) machine_config),code2,labs,p) s1 t1 ms1 /\
   (pos_val (s1.pc + 1) 0 code2 = pos_val s1.pc 0 code2 + LENGTH bytes') ==>
   ~(inst i t1).failed /\
    (!a. ~(a IN s1.mem_domain) ==> (inst i t1).mem a = t1.mem a) /\
   (target_state_rel mc_conf.target
      (upd_pc (t1.pc + n2w (LENGTH bytes')) (inst i t1)) ms2 ==>
    state_rel (mc_conf,code2,labs,p)
      (inc_pc (dec_clock (asm_inst i s1)))
      (upd_pc (t1.pc + n2w (LENGTH (bytes':word8 list))) (inst i t1)) ms2)
Proof
  Cases_on `i` \\ full_simp_tac(srw_ss())[asm_inst_def,inst_def]
  THEN1
   (full_simp_tac(srw_ss())[state_rel_def,inc_pc_def,upd_pc_def,dec_clock_def]
    \\ rpt strip_tac \\ rfs[] \\ res_tac
    \\ fs[GSYM word_add_n2w]
    \\ gvs[Inst_share_mem_reg_update_helper]
    >- (drule_all Inst_share_mem_pc_update_helper >> fs[]))
  THEN1
   (full_simp_tac(srw_ss())[state_rel_def,inc_pc_def,upd_pc_def,
        dec_clock_def,asmSemTheory.upd_reg_def,labSemTheory.upd_reg_def]
    \\ rpt strip_tac \\ rfs[] \\ res_tac \\ fs[GSYM word_add_n2w]
    \\ full_simp_tac(srw_ss())[APPLY_UPDATE_THM] \\ srw_tac[][word_loc_val_def]
    >- (drule_all Inst_share_mem_reg_update_helper >> fs[]))
  THEN1 (metis_tac[arith_upd_state_rel])
  THEN1
    (strip_tac >>
    Cases_on`m`>>fs[mem_op_def,labSemTheory.assert_def]
  >-
    (`good_dimindex(:'a)` by fs[state_rel_def]>>
    fs[good_dimindex_def]>>
    Cases_on`a`>>last_x_assum mp_tac>>
    fs[mem_load_byte_def,labSemTheory.assert_def,labSemTheory.upd_reg_def,dec_clock_def,assert_def,
       read_mem_word_compute,mem_load_def,upd_reg_def,upd_pc_def,mem_load_byte_aux_def,
       labSemTheory.addr_def,addr_def,read_reg_def,labSemTheory.mem_load_def]>>
    TOP_CASE_TAC>>fs[]>>
    pop_assum mp_tac>>TOP_CASE_TAC>>fs[]>>
    ntac 2 strip_tac>>fs[state_rel_def]>>
    `t1.regs n' = c` by
      (
      qpat_x_assum `!bn. bn < _ ==> ~(MEM _ _)` kall_tac>>
      first_x_assum(qspec_then`n'` assume_tac)>>
      first_x_assum(qspec_then`n'` assume_tac)>>
      rfs[word_loc_val_def])>>
    fs[]
    >-
      (`aligned 2 x` by fs [aligned_w2n]>>
       drule aligned_2_imp>>
       disch_then (strip_assume_tac o UNDISCH)>>
      `byte_align (x+1w) ∈ s1.mem_domain ∧
       byte_align (x+2w) ∈ s1.mem_domain ∧
       byte_align (x+3w) ∈ s1.mem_domain ∧
       byte_align x ∈ s1.mem_domain` by fs[]>>
       IF_CASES_TAC>>simp[GSYM word_add_n2w]>>
       (reverse (rw[])
       >- (fs[read_mem_def,APPLY_UPDATE_THM,share_mem_state_rel_def] >>
          share_mem_state_rel_tac)
       >- rfs[]
       >- metis_tac[]
       >-
         (Cases_on`n=r`>>fs[APPLY_UPDATE_THM,word_loc_val_def]>>
          fs[asmSemTheory.read_mem_def]>>
          qpat_x_assum `!a. byte_align a IN s1.mem_domain ==> _` imp_res_tac >>
          fs[word_loc_val_byte_def]>>
          ntac 4 (FULL_CASE_TAC>>fs[])>>
          rfs[get_byte_def,byte_index_def]>>rveq>>
          Cases_on `i2w i + t1.regs n'`>>
          rename1 `k < dimword (:α)`>>
          drule aligned_IMP_ADD_LESS_dimword >>
          full_simp_tac std_ss [] \\ fs [] >>
          strip_tac \\ fs [word_add_n2w] >>
          rfs [ADD_MOD_EQ_LEMMA] >>
          rpt (qpat_x_assum `w2w _ = _` (mp_tac o GSYM)) >>
          imp_res_tac dimword_eq_32_imp_or_bytes >> fs [])
        >>
          metis_tac[]
        ))
    >>
      `aligned 3 x` by fs [aligned_w2n]>>
       drule aligned_3_imp>>
       disch_then (strip_assume_tac o UNDISCH)>>
      `byte_align (x+1w) ∈ s1.mem_domain ∧
       byte_align (x+2w) ∈ s1.mem_domain ∧
       byte_align (x+3w) ∈ s1.mem_domain ∧
       byte_align (x+4w) ∈ s1.mem_domain ∧
       byte_align (x+5w) ∈ s1.mem_domain ∧
       byte_align (x+6w) ∈ s1.mem_domain ∧
       byte_align (x+7w) ∈ s1.mem_domain ∧
       byte_align x ∈ s1.mem_domain` by fs[]>>
       IF_CASES_TAC>>simp[GSYM word_add_n2w]>>
       (reverse(rw[])
       >- (fs[read_mem_def,APPLY_UPDATE_THM,share_mem_state_rel_def] >>
          share_mem_state_rel_tac)
       >- rfs[]
       >- metis_tac[]
       >-
         (Cases_on`n=r`>>fs[APPLY_UPDATE_THM,word_loc_val_def]>>
          fs[asmSemTheory.read_mem_def]>>
          qpat_x_assum `!a. byte_align a IN s1.mem_domain ==> _` imp_res_tac >>
          fs[word_loc_val_byte_def]>>
          ntac 8 (FULL_CASE_TAC>>fs[])>>
          rfs[get_byte_def,byte_index_def]>>rveq>>
          Cases_on `i2w i + t1.regs n'`>>
          rename1 `k < dimword (:α)`>>
          drule aligned_IMP_ADD_LESS_dimword >>
          full_simp_tac std_ss [] \\ fs [] >>
          strip_tac \\ fs [word_add_n2w] >>
          rfs [ADD_MOD_EQ_LEMMA] >>
          rpt (qpat_x_assum `w2w _ = _` (mp_tac o GSYM)) >>
          imp_res_tac dimword_eq_64_imp_or_bytes >> fs [])
        >>
          metis_tac[]))
  >- (*Load8*)
    (Cases_on`a`>>last_x_assum mp_tac>>
    fs[mem_load_byte_def,labSemTheory.assert_def,labSemTheory.upd_reg_def,dec_clock_def,state_rel_def,assert_def,
       read_mem_word_compute,mem_load_def,upd_reg_def,upd_pc_def,mem_load_byte_aux_def,labSemTheory.addr_def,addr_def,read_reg_def]>>
    ntac 2 (TOP_CASE_TAC>>fs[])>>
    ntac 2 (pop_assum mp_tac)>>
    ntac 2 (TOP_CASE_TAC>>fs[])>>
    ntac 2 strip_tac>>
    qpat_x_assum `!a. byte_align a IN s1.mem_domain ==> _` imp_res_tac >>
    fs[word_loc_val_byte_def]>>
    FULL_CASE_TAC>>fs[]>>
    qpat_x_assum `!n. n < s1.code_buffer.space_left ==> _` kall_tac >>
    qpat_assum `!r.word_loc_val _ _ _ = SOME _` (qspec_then`n'` assume_tac)>>
    qpat_x_assum`_=Word c` SUBST_ALL_TAC>>
    fs[word_loc_val_def,GSYM word_add_n2w,alignmentTheory.aligned_extract]>>
    rw[]
    >- metis_tac[]
    >- metis_tac[]
    >- metis_tac[]
    >- metis_tac[]
    >-
      (Cases_on`n=r`>>fs[APPLY_UPDATE_THM,word_loc_val_def]>>
      fs[asmSemTheory.read_mem_def]>>
      rfs[word_loc_val_def])
    >- metis_tac[]
    >- rfs[]
    >- (fs[read_mem_def,APPLY_UPDATE_THM,share_mem_state_rel_def] >>
        share_mem_state_rel_tac))
  >- (*Load32*)
    (`good_dimindex(:'a)` by fs[state_rel_def]>>
    fs[good_dimindex_def]>>
    Cases_on`a`>>last_x_assum mp_tac>>
    fs[mem_load32_def,labSemTheory.assert_def,labSemTheory.upd_reg_def,dec_clock_def,assert_def,
       read_mem_word_compute,mem_load_def,upd_reg_def,upd_pc_def,mem_load_32_alt,
       labSemTheory.addr_def,addr_def,read_reg_def,labSemTheory.mem_load_def]>>
    TOP_CASE_TAC>>fs[]>>
    pop_assum mp_tac>>TOP_CASE_TAC>>fs[]>>
    ntac 2 strip_tac>>fs[state_rel_def]>>
    `t1.regs n' = c` by
      (
      qpat_x_assum `!bn. bn < _ ==> ~(MEM _ _)` kall_tac>>
      first_x_assum(qspec_then`n'` assume_tac)>>
      first_x_assum(qspec_then`n'` assume_tac)>>
      rfs[word_loc_val_def])>>

    ntac 2 (pop_assum mp_tac)>>TOP_CASE_TAC>>fs[]>>
    pop_assum mp_tac>>TOP_CASE_TAC>>fs[]>>
    ntac 2 strip_tac >>
    fs[]
    >- (* 32 word *)
     (`aligned 2 x` by fs[aligned_w2n] >>
       drule aligned_2_imp>>
       disch_then (strip_assume_tac o UNDISCH)>>
      `byte_align (x+1w) ∈ s1.mem_domain ∧
       byte_align (x+2w) ∈ s1.mem_domain ∧
       byte_align (x+3w) ∈ s1.mem_domain ∧
       byte_align x ∈ s1.mem_domain` by fs[]>>
       IF_CASES_TAC>>simp[GSYM word_add_n2w]>>
       (reverse (rw[])
       >- (fs[read_mem_def,APPLY_UPDATE_THM,share_mem_state_rel_def] >>
          share_mem_state_rel_tac)
       >- rfs[]
       >- metis_tac[]
       >-
         (Cases_on`n=r`>>fs[APPLY_UPDATE_THM,word_loc_val_def]>>
          fs[asmSemTheory.read_mem_def]>>
          ‘byte_align (i2w i + t1.regs n') ∈ s1.mem_domain’ by fs[]>>
          qpat_x_assum `!a. byte_align a IN s1.mem_domain ==> _` imp_res_tac >>
          fs[word_loc_val_byte_def]>>
          ntac 4 (FULL_CASE_TAC>>fs[])>>
          rfs[get_byte_def,byte_index_def]>>
          fs[word_loc_val_def]>>
          simp[GSYM WORD_w2w_OVER_BITWISE]>>
          simp[w2w_LSL,word_bits_w2w,WORD_ALL_BITS,w2w_w2w])
        >>
          metis_tac[]
        ))

    >> (* word64 *)
    Cases_on ‘aligned 3 x’>>fs[]
     >- (drule aligned_3_imp>>
         disch_then (strip_assume_tac o UNDISCH)>>
         `byte_align (x+1w) ∈ s1.mem_domain ∧
         byte_align (x+2w) ∈ s1.mem_domain ∧
         byte_align (x+3w) ∈ s1.mem_domain ∧
         byte_align x ∈ s1.mem_domain` by fs[]>>
         IF_CASES_TAC>>simp[GSYM word_add_n2w]>>
         (reverse(rw[])
          >- (fs[read_mem_def,APPLY_UPDATE_THM,share_mem_state_rel_def] >>
              share_mem_state_rel_tac)
          >- rfs[]
          >- metis_tac[]
          >-
           (Cases_on`n=r`>>fs[APPLY_UPDATE_THM,word_loc_val_def]>>
            fs[asmSemTheory.read_mem_def]>>
            ‘byte_align (i2w i + t1.regs n') ∈ s1.mem_domain’ by fs[]>>
            qpat_x_assum `!a. byte_align a IN s1.mem_domain ==> _` imp_res_tac >>
            fs[word_loc_val_byte_def]>>
            ntac 4 (FULL_CASE_TAC>>fs[])>>
            rfs[get_byte_def,byte_index_def]>>
            fs[word_loc_val_def]>>
            simp[GSYM WORD_w2w_OVER_BITWISE]>>
            simp[w2w_LSL,word_bits_w2w,WORD_ALL_BITS,w2w_w2w])
          >>
          metis_tac[]))
     >>
     ‘aligned 3 (byte_align x)’ by fs[byte_align_def,aligned_align]>>
     drule aligned_3_imp>>
     disch_then (strip_assume_tac o UNDISCH)>>
     `byte_align (byte_align x+4w) ∈ s1.mem_domain ∧
     byte_align (byte_align x+5w) ∈ s1.mem_domain ∧
     byte_align (byte_align x+6w) ∈ s1.mem_domain ∧
     byte_align (byte_align x+7w) ∈ s1.mem_domain` by fs[]>>
     drule_all align2_not_align3_4w>>
     strip_tac>>
     IF_CASES_TAC>>simp[GSYM word_add_n2w]>>
     (reverse(rw[])
      >- (fs[read_mem_def,APPLY_UPDATE_THM,share_mem_state_rel_def] >>
          share_mem_state_rel_tac)
      >- rfs[]
      >- metis_tac[]
      >-
       (Cases_on`n=r`>>fs[APPLY_UPDATE_THM,word_loc_val_def]>>
        fs[asmSemTheory.read_mem_def]>>
        ‘byte_align (i2w i + t1.regs n') ∈ s1.mem_domain’ by fs[]>>
        qpat_x_assum `!a. byte_align a IN s1.mem_domain ==> _` imp_res_tac >>
        fs[word_loc_val_byte_def]>>
        PURE_FULL_CASE_TAC>-fs[]>>
        rfs[word_loc_val_def]>>
        rfs[get_byte_def,byte_index_def]>>
        fs[word_loc_val_def]>>
        simp[GSYM WORD_w2w_OVER_BITWISE]>>
        simp[w2w_LSL,word_bits_w2w,WORD_ALL_BITS,w2w_w2w])
      >>
      metis_tac[]))
  >-
    (*Store*)
    (`good_dimindex(:'a)` by fs[state_rel_def]>>
    fs[good_dimindex_def]>>
    Cases_on`a`>>last_x_assum mp_tac>>
    fs[mem_store_byte_def,labSemTheory.assert_def,mem_store_byte_aux_def,mem_store_def,labSemTheory.addr_def,
       addr_def,write_mem_word_compute,upd_pc_def,read_reg_def,assert_def,upd_mem_def,dec_clock_def,
       labSemTheory.mem_store_def,read_reg_def,labSemTheory.upd_mem_def]>>
    TOP_CASE_TAC>>fs[]>>
    pop_assum mp_tac>>TOP_CASE_TAC>>fs[]>>
    ntac 2 strip_tac>>fs[state_rel_def]>>
    `t1.regs n' = c` by
      (
      qpat_x_assum `!bn.bn < _ ==> ~(MEM _ _)`kall_tac>>
      first_x_assum(qspec_then`n'` assume_tac)>>
      first_x_assum(qspec_then`n'` assume_tac)>>
      rfs[word_loc_val_def])>>
    fs[]
    >-
      (`aligned 2 x` by fs [aligned_w2n]>>
       drule aligned_2_imp>>
       disch_then (strip_assume_tac o UNDISCH)>>
      `byte_align (x+1w) ∈ s1.mem_domain ∧
       byte_align (x+2w) ∈ s1.mem_domain ∧
       byte_align (x+3w) ∈ s1.mem_domain ∧
       byte_align x ∈ s1.mem_domain` by fs[]>>
       IF_CASES_TAC>>simp[GSYM word_add_n2w]>>
       (rw[]
       >-
         (simp[APPLY_UPDATE_THM]>>
         qpat_x_assum `!a. byte_align a IN s1.mem_domain ==> _` imp_res_tac >>
         fs[]>>
         rpt(IF_CASES_TAC>>fs[]))
       >-
         metis_tac[]
       >-
         metis_tac[]
       >-
         metis_tac[]
       >-
         (simp[word_loc_val_byte_def,APPLY_UPDATE_THM]>>
         IF_CASES_TAC>>fs[]
         >-
           (fs[get_byte_def,byte_index_def]>>
           drule byte_align_32_IMP>>
           rpt IF_CASES_TAC>>fs[]>>
           metis_tac[byte_align_32_CASES])
         >>
           qpat_x_assum `!a. byte_align a IN s1.mem_domain ==> _` imp_res_tac >>
           imp_res_tac aligned_2_not_eq>>fs[word_loc_val_byte_def])
       >-
         (match_mp_tac (GEN_ALL bytes_in_mem_asm_write_bytearray_lemma|>REWRITE_RULE[AND_IMP_INTRO])>>
         simp[APPLY_UPDATE_THM]>>
         qexists_tac`t1.mem`>>rfs[]>>
         rw[APPLY_UPDATE_THM]>>
         rfs[])
       >-
         (match_mp_tac (GEN_ALL bytes_in_mem_asm_write_bytearray_lemma|>REWRITE_RULE[AND_IMP_INTRO])>>
         simp[APPLY_UPDATE_THM]>>
         qexists_tac`t1.mem`>>rfs[]>>
         rw[APPLY_UPDATE_THM]>>
         rfs[])
       >- rfs[]
       >- (
          fs[read_mem_def,APPLY_UPDATE_THM,share_mem_state_rel_def] >>
          share_mem_state_rel_tac)))
     >>
       (`aligned 3 x` by fs [aligned_w2n]>>
       drule aligned_3_imp>>
       disch_then (strip_assume_tac o UNDISCH)>>
       `byte_align (x+1w) ∈ s1.mem_domain ∧
       byte_align (x+2w) ∈ s1.mem_domain ∧
       byte_align (x+3w) ∈ s1.mem_domain ∧
       byte_align (x+4w) ∈ s1.mem_domain ∧
       byte_align (x+5w) ∈ s1.mem_domain ∧
       byte_align (x+6w) ∈ s1.mem_domain ∧
       byte_align (x+7w) ∈ s1.mem_domain ∧
       byte_align x ∈ s1.mem_domain` by fs[]>>
       IF_CASES_TAC>>simp[GSYM word_add_n2w]>>
       (rw[]
       >-
         (simp[APPLY_UPDATE_THM]>>
         qpat_x_assum `!a. byte_align a IN s1.mem_domain ==> _` imp_res_tac >>fs[]>>
         rpt(IF_CASES_TAC>>fs[]))
       >-
         metis_tac[]
       >-
         metis_tac[]
       >-
         metis_tac[]
       >-
         (simp[word_loc_val_byte_def,APPLY_UPDATE_THM]>>
         IF_CASES_TAC>>fs[]
         >-
           (fs[get_byte_def,byte_index_def]>>
           drule byte_align_64_IMP>>
           rpt IF_CASES_TAC>>fs[]>>
           metis_tac[byte_align_64_CASES])
         >>
           qpat_x_assum `!a. byte_align a IN s1.mem_domain ==> _` imp_res_tac >>
           imp_res_tac aligned_3_not_eq>>fs[word_loc_val_byte_def])
       >-
         (match_mp_tac (GEN_ALL bytes_in_mem_asm_write_bytearray_lemma|>REWRITE_RULE[AND_IMP_INTRO])>>HINT_EXISTS_TAC>>fs[]>>
         rw[APPLY_UPDATE_THM]>>
         rfs[])
       >-
         (match_mp_tac (GEN_ALL bytes_in_mem_asm_write_bytearray_lemma|>REWRITE_RULE[AND_IMP_INTRO])>>
         simp[APPLY_UPDATE_THM]>>
         qexists_tac`t1.mem`>>rfs[]>>
         rw[APPLY_UPDATE_THM]>>
         rfs[])
       >-rfs[]
       >- (
          fs[read_mem_def,APPLY_UPDATE_THM,share_mem_state_rel_def] >>
          share_mem_state_rel_tac))))
  >-
    (* Store8 *)
    (Cases_on`a`>>last_x_assum mp_tac>>
    fs[mem_store_byte_def,labSemTheory.assert_def,mem_store_byte_aux_def,mem_store_def,labSemTheory.addr_def,
       addr_def,write_mem_word_compute,upd_pc_def,read_reg_def,assert_def,upd_mem_def,dec_clock_def]>>
    ntac 3 (TOP_CASE_TAC>>fs[])>>
    ntac 3 (pop_assum mp_tac)>>
    ntac 2 (TOP_CASE_TAC>>fs[])>>
    ntac 3 strip_tac>>
    fs[state_rel_def]>>
    qpat_assum `!a. byte_align a IN s1.mem_domain ==> _` imp_res_tac >>
    fs[word_loc_val_byte_def]>>
    FULL_CASE_TAC>>fs[]>>
    qpat_x_assum `!n. n < s1.code_buffer.space_left ==> _` kall_tac >>
    qpat_assum `!r.word_loc_val _ _ _ = SOME _` (qspec_then`n'` assume_tac)>>
    qpat_x_assum`_=Word c'` SUBST_ALL_TAC>>
    fs[word_loc_val_def,GSYM word_add_n2w,alignmentTheory.aligned_extract]>>
    rw[]
      >-
        (fs[APPLY_UPDATE_THM]>>
        IF_CASES_TAC>>fs[])
      >- metis_tac[]
      >- metis_tac[]
      >- metis_tac[]
      >- metis_tac[]
      >-
        (simp[APPLY_UPDATE_THM]>>
        IF_CASES_TAC>>fs[word_loc_val_def]>>
        IF_CASES_TAC>>fs[]
        >-
          (simp[good_dimindex_get_byte_set_byte]>>
          qpat_x_assum `!r. word_loc_val _ _ (read_reg r _) = SOME _`
            (qspec_then`n` assume_tac)>>
          rfs[word_loc_val_def])
        >>
        simp[get_byte_set_byte_diff]>>
        first_x_assum(qspec_then`a` mp_tac)>>
        TOP_CASE_TAC>>rfs[word_loc_val_def])
      >-
        (match_mp_tac (GEN_ALL bytes_in_mem_asm_write_bytearray_lemma|>REWRITE_RULE[AND_IMP_INTRO])>>
        qexists_tac`t1.mem`>>rfs[]>>
        rw[APPLY_UPDATE_THM]>>
        rfs[])
    >-
      (match_mp_tac (GEN_ALL bytes_in_mem_asm_write_bytearray_lemma|>REWRITE_RULE[AND_IMP_INTRO])>>
      qexists_tac`t1.mem`>>rfs[]>>
      rw[APPLY_UPDATE_THM]>>
      rfs[])
    >- rfs[]
    >- (
      fs[read_mem_def,APPLY_UPDATE_THM,share_mem_state_rel_def] >>
      share_mem_state_rel_tac))
  >-
    (* Store32 *)
   (`good_dimindex(:'a)` by fs[state_rel_def]>>
    fs[good_dimindex_def]>>
    Cases_on`a`>>last_x_assum mp_tac>>
    fs[mem_store32_def,labSemTheory.assert_def,mem_store_32_alt,mem_store_def,labSemTheory.addr_def,
       addr_def,write_mem_word_compute,upd_pc_def,read_reg_def,assert_def,upd_mem_def,dec_clock_def,
       labSemTheory.mem_store_def,read_reg_def,labSemTheory.upd_mem_def]>>
    ntac 3 (TOP_CASE_TAC>>fs[])>>
    ntac 4 (pop_assum mp_tac)>>
    ntac 2 (TOP_CASE_TAC>>fs[])>>
    ntac 5 strip_tac>>fs[state_rel_def]>>

    qpat_assum `!a. byte_align a IN s1.mem_domain ==> _` imp_res_tac >>
    fs[word_loc_val_byte_def]>>
    pop_assum mp_tac>>TOP_CASE_TAC>>
    strip_tac>>
    qpat_x_assum `!n. n < s1.code_buffer.space_left ==> _` kall_tac >>
    qpat_assum `!r.word_loc_val _ _ _ = SOME _` (qspec_then`n'` assume_tac)>>
    qpat_x_assum`_=Word c'` SUBST_ALL_TAC>>
    fs[word_loc_val_def]
    >- (* store32 - word32 *)
      (`aligned 2 x` by fs [aligned_w2n]>>
       drule aligned_2_imp>>
       disch_then (strip_assume_tac o UNDISCH)>>
      `byte_align (x+1w) ∈ s1.mem_domain ∧
       byte_align (x+2w) ∈ s1.mem_domain ∧
       byte_align (x+3w) ∈ s1.mem_domain ∧
       byte_align x ∈ s1.mem_domain` by fs[]>>
       IF_CASES_TAC>>simp[GSYM word_add_n2w]>>
       (rw[]
       >-
         (simp[APPLY_UPDATE_THM]>>
         qpat_x_assum `!a. byte_align a IN s1.mem_domain ==> _` imp_res_tac >>
         fs[]>>
         rpt(IF_CASES_TAC>>fs[]))
       >-
         metis_tac[]
       >-
         metis_tac[]
       >-
        (simp[APPLY_UPDATE_THM]>>
         Cases_on ‘s1.be’>>fs[]>>gvs[]>>
         rpt (IF_CASES_TAC>>fs[word_loc_val_def])>>
         TRY (simp[good_dimindex_get_byte_set_byte,
                   get_byte_set_byte_diff]>>
              qpat_x_assum `!r. word_loc_val _ _ (read_reg r _) = SOME _`
                                       (qspec_then`n` assume_tac)>>
              rfs[word_loc_val_def,w2w_w2w,WORD_ALL_BITS]>>
              rfs[word_lsr_n2w,word_bits_w2w]>>
              simp[w2w_w2w,WORD_BITS_COMP_THM]>>NO_TAC)>>
         TRY (qmatch_asmsub_abbrev_tac ‘aligned 2 X’>>
              ‘X ≠ X + 1w ∧ X ≠ X + 2w ∧ X ≠ X + 3w ∧ X + 1w ≠ X + 2w ∧
               X + 1w ≠ X + 3w ∧ X + 2w ≠ X + 3w’ by
                (‘¬aligned 2 (X + 1w) ∧ ¬aligned 2 (X + 2w) ∧
                  ¬aligned 2 (X + 3w)’
                   by (rpt strip_tac>>
                       pop_assum $ assume_tac o SIMP_RULE std_ss [aligned_def]>>
                       rfs[align_add_aligned_gen]>>
                       rfs[align_w2n,dimword_def])>>
                 drule aligned_2_imp>>
                 strip_tac>>rfs[aligned_def,byte_align_def,dimword_def])>>
              TRY (qpat_assum ‘_ = a’ (fn h => rewrite_tac[GSYM h]))>>
              simp[good_dimindex_get_byte_set_byte,
                   get_byte_set_byte_diff]>>
              qpat_x_assum `!r. word_loc_val _ _ (read_reg r _) = SOME _`
                               (qspec_then`n` assume_tac)>>
              rfs[word_loc_val_def,w2w_w2w,WORD_ALL_BITS]>>
              rfs[word_lsr_n2w,word_bits_w2w]>>
              simp[w2w_w2w,WORD_BITS_COMP_THM]>>NO_TAC)>>
         simp[APPLY_UPDATE_THM]>>simp[]>>
         qpat_x_assum `!a. byte_align a IN s1.mem_domain ==> _` imp_res_tac >>
         FULL_CASE_TAC>>fs[]>>gvs[word_loc_val_def]>>
         simp[good_dimindex_get_byte_set_byte,
              get_byte_set_byte_diff])
       >-
         (match_mp_tac (GEN_ALL bytes_in_mem_asm_write_bytearray_lemma|>REWRITE_RULE[AND_IMP_INTRO])>>
         simp[APPLY_UPDATE_THM]>>
         qexists_tac`t1.mem`>>rfs[]>>
         rw[APPLY_UPDATE_THM]>>
         rfs[])
       >-
         (match_mp_tac (GEN_ALL bytes_in_mem_asm_write_bytearray_lemma|>REWRITE_RULE[AND_IMP_INTRO])>>
         simp[APPLY_UPDATE_THM]>>
         qexists_tac`t1.mem`>>rfs[]>>
         rw[APPLY_UPDATE_THM]>>
         rfs[])
       >- rfs[]
       >- (
          fs[read_mem_def,APPLY_UPDATE_THM,share_mem_state_rel_def] >>
          share_mem_state_rel_tac)))

     >> (* store32 - word64 *)
     Cases_on ‘aligned 3 x’>>fs[]
    >-
     (drule aligned_3_imp>>
      disch_then (strip_assume_tac o UNDISCH)>>
       `byte_align (x+1w) ∈ s1.mem_domain ∧
       byte_align (x+2w) ∈ s1.mem_domain ∧
       byte_align (x+3w) ∈ s1.mem_domain ∧
       byte_align x ∈ s1.mem_domain` by fs[]>>
       IF_CASES_TAC>>simp[GSYM word_add_n2w]>>
       (rw[]
       >-
         (simp[APPLY_UPDATE_THM]>>
         qpat_x_assum `!a. byte_align a IN s1.mem_domain ==> _` imp_res_tac >>fs[]>>
         rpt(IF_CASES_TAC>>fs[]))
       >-
         metis_tac[]
       >-
         metis_tac[]
       >-
        (simp[APPLY_UPDATE_THM]>>
         Cases_on ‘s1.be’>>fs[]>>gvs[]>>
         rpt (IF_CASES_TAC>>fs[word_loc_val_def])>>
         TRY (simp[good_dimindex_get_byte_set_byte,
                   get_byte_set_byte_diff]>>
              qpat_x_assum `!r. word_loc_val _ _ (read_reg r _) = SOME _`
                                (qspec_then`n` assume_tac)>>
              rfs[word_loc_val_def]>>
              simp[WORD_w2w_EXTRACT]>>
              simp[word_extract_def]>>
              simp[word_lsr_n2w]>>
              simp[WORD_BITS_COMP_THM]>>
              simp[word_bits_w2w]>>
              simp[WORD_BITS_COMP_THM]>>
              simp[WORD_w2w_EXTRACT]>>
              simp[WORD_BITS_EXTRACT]>>
              simp[WORD_EXTRACT_COMP_THM]>>
              simp[WORD_EXTRACT_MIN_HIGH]>>NO_TAC)>>
         TRY (qmatch_asmsub_abbrev_tac ‘aligned 3 X’>>
              ‘X ≠ X + 1w ∧ X ≠ X + 2w ∧ X ≠ X + 3w ∧ X + 1w ≠ X + 2w ∧
               X + 1w ≠ X + 3w ∧ X + 2w ≠ X + 3w’ by
                (‘¬aligned 3 (X + 1w) ∧ ¬aligned 3 (X + 2w) ∧
                  ¬aligned 3 (X + 3w)’
                   by (rpt strip_tac>>
                       pop_assum $ assume_tac o SIMP_RULE std_ss [aligned_def]>>
                       rfs[align_add_aligned_gen]>>
                       rfs[align_w2n,dimword_def])>>
                 drule aligned_3_imp>>
                 strip_tac>>rfs[aligned_def,byte_align_def,dimword_def])>>
              TRY (qpat_assum ‘_ = a’ (fn h => rewrite_tac[GSYM h]))>>
              simp[good_dimindex_get_byte_set_byte,
                   get_byte_set_byte_diff]>>
              qpat_x_assum `!r. word_loc_val _ _ (read_reg r _) = SOME _`
                                (qspec_then`n` assume_tac)>>
              rfs[word_loc_val_def]>>
              simp[WORD_w2w_EXTRACT]>>
              simp[word_extract_def]>>
              simp[word_lsr_n2w]>>
              simp[WORD_BITS_COMP_THM]>>
              simp[word_bits_w2w]>>
              simp[WORD_BITS_COMP_THM]>>
              simp[WORD_w2w_EXTRACT]>>
              simp[WORD_BITS_EXTRACT]>>
              simp[WORD_EXTRACT_COMP_THM]>>
              simp[WORD_EXTRACT_MIN_HIGH]>>NO_TAC)>>
         simp[APPLY_UPDATE_THM]>>simp[]>>
         qpat_x_assum `!a. byte_align a IN s1.mem_domain ==> _` imp_res_tac >>
         FULL_CASE_TAC>>fs[]>>gvs[word_loc_val_def]>>
         simp[good_dimindex_get_byte_set_byte,
              get_byte_set_byte_diff])
       >-
         (match_mp_tac (GEN_ALL bytes_in_mem_asm_write_bytearray_lemma|>REWRITE_RULE[AND_IMP_INTRO])>>
         simp[APPLY_UPDATE_THM]>>
         qexists_tac`t1.mem`>>rfs[]>>
         rw[APPLY_UPDATE_THM]>>
         rfs[])
       >-
         (match_mp_tac (GEN_ALL bytes_in_mem_asm_write_bytearray_lemma|>REWRITE_RULE[AND_IMP_INTRO])>>
         simp[APPLY_UPDATE_THM]>>
         qexists_tac`t1.mem`>>rfs[]>>
         rw[APPLY_UPDATE_THM]>>
         rfs[])
       >- rfs[]
       >- (
          fs[read_mem_def,APPLY_UPDATE_THM,share_mem_state_rel_def] >>
          share_mem_state_rel_tac)))

       >> (* word64, off by 4w *)
     ‘aligned 3 (byte_align x)’ by fs[byte_align_def,aligned_align]>>
     drule aligned_3_imp>>
     disch_then (strip_assume_tac o UNDISCH)>>
     `byte_align (byte_align x+4w) ∈ s1.mem_domain ∧
     byte_align (byte_align x+5w) ∈ s1.mem_domain ∧
     byte_align (byte_align x+6w) ∈ s1.mem_domain ∧
     byte_align (byte_align x+7w) ∈ s1.mem_domain` by fs[]>>
     drule_all align2_not_align3_4w>>
     strip_tac>>
     IF_CASES_TAC>>simp[GSYM word_add_n2w]>>
       (rw[]
        >-
         (simp[APPLY_UPDATE_THM]>>
          qpat_x_assum `!a. byte_align a IN s1.mem_domain ==> _` imp_res_tac >>fs[]>>
          rpt(IF_CASES_TAC>>fs[]))
        >-
         metis_tac[]
        >-
         metis_tac[]
        >-
         (simp[APPLY_UPDATE_THM]>>
          Cases_on ‘s1.be’>>fs[]>>gvs[]>>
          rpt (IF_CASES_TAC>>fs[word_loc_val_def])>>
          TRY (simp[good_dimindex_get_byte_set_byte,
                    get_byte_set_byte_diff]>>
               qpat_x_assum `!r. word_loc_val _ _ (read_reg r _) = SOME _`                         (qspec_then`n` assume_tac)>>
               rfs[word_loc_val_def]>>
               simp[WORD_w2w_EXTRACT]>>
               simp[word_extract_def]>>
               simp[word_lsr_n2w]>>
               simp[WORD_BITS_COMP_THM]>>
               simp[word_bits_w2w]>>
               simp[WORD_BITS_COMP_THM]>>
               simp[WORD_w2w_EXTRACT]>>
               simp[WORD_BITS_EXTRACT]>>
               simp[WORD_EXTRACT_COMP_THM]>>
               simp[WORD_EXTRACT_MIN_HIGH]>>NO_TAC)>>
          TRY (qmatch_asmsub_abbrev_tac ‘aligned 3 X’>>
               ‘X + 4w ≠ X + 5w ∧ X + 4w ≠ X + 6w ∧ X + 4w ≠ X + 7w ∧
                X + 5w ≠ X + 6w ∧ X + 5w ≠ X + 7w ∧ X + 6w ≠ X + 7w’ by
                 (‘¬aligned 3 (X + 5w) ∧ ¬aligned 3 (X + 6w) ∧
                   ¬aligned 3 (X + 7w)’
                    by (rpt strip_tac>>
                        pop_assum $ assume_tac o SIMP_RULE std_ss [aligned_def]>>
                        rpt (qpat_x_assum ‘_ = a’ kall_tac)>>
                        rfs[align_add_aligned_gen]>>
                        rfs[align_w2n,dimword_def])>>
                  drule aligned_3_imp>>
                  strip_tac>>rfs[aligned_def,byte_align_def,dimword_def])>>
               TRY (qpat_assum ‘_ = a’ (fn h => rewrite_tac[GSYM h]))>>
               simp[good_dimindex_get_byte_set_byte,
                    get_byte_set_byte_diff]>>
               qpat_x_assum `!r. word_loc_val _ _ (read_reg r _) = SOME _`
                               (qspec_then`n` assume_tac)>>
               rfs[word_loc_val_def]>>
               simp[WORD_w2w_EXTRACT]>>
               simp[word_extract_def]>>
               simp[word_lsr_n2w]>>
               simp[WORD_BITS_COMP_THM]>>
               simp[word_bits_w2w]>>
               simp[WORD_BITS_COMP_THM]>>
               simp[WORD_w2w_EXTRACT]>>
               simp[WORD_BITS_EXTRACT]>>
               simp[WORD_EXTRACT_COMP_THM]>>
               simp[WORD_EXTRACT_MIN_HIGH]>>NO_TAC)>>
          simp[APPLY_UPDATE_THM]>>simp[]>>
          IF_CASES_TAC>>fs[]>>
          simp[word_loc_val_def]>>
          gvs[get_byte_set_byte_diff]>>
          qpat_x_assum `!a. byte_align a IN s1.mem_domain ==> _` imp_res_tac >>
          FULL_CASE_TAC>>gvs[word_loc_val_def])
        >-
         (match_mp_tac (GEN_ALL bytes_in_mem_asm_write_bytearray_lemma|>REWRITE_RULE[AND_IMP_INTRO])>>HINT_EXISTS_TAC>>fs[]>>
          rw[APPLY_UPDATE_THM]>>
          rfs[])
        >-
         (match_mp_tac (GEN_ALL bytes_in_mem_asm_write_bytearray_lemma|>REWRITE_RULE[AND_IMP_INTRO])>>
          simp[APPLY_UPDATE_THM]>>
          qexists_tac`t1.mem`>>rfs[]>>
          rw[APPLY_UPDATE_THM]>>
          rfs[])
        >- rfs[]
        >- (
         fs[read_mem_def,APPLY_UPDATE_THM,share_mem_state_rel_def] >>
         share_mem_state_rel_tac))
    ))
  THEN1
  (strip_tac>>CONJ_ASM1_TAC>-
    (Cases_on`f`>>TRY(EVAL_TAC>>fs[state_rel_def]>>NO_TAC)
    >-
      (EVAL_TAC>>rw[]>>fs[state_rel_def])
    >>
      fs[fp_upd_def]>>
      `read_fp_reg n0 s1 = read_fp_reg n0 t1` by
        (EVAL_TAC>>fs[state_rel_def])>>
      TOP_CASE_TAC>>fs[assert_def,labSemTheory.assert_def]>>
      IF_CASES_TAC>-
        fs[state_rel_def,labSemTheory.upd_fp_reg_def,upd_fp_reg_def]>>
      IF_CASES_TAC>>
      fs[state_rel_def,labSemTheory.upd_fp_reg_def,upd_fp_reg_def])
  >>
  strip_tac>>
  simp[inc_pc_dec_clock] >>
  simp[dec_clock_def] >>
  match_mp_tac state_rel_clock >>
  full_simp_tac(srw_ss())[state_rel_def] >>
  simp[GSYM word_add_n2w] >>
  fsrw_tac[ARITH_ss][] >>
  conj_tac >- metis_tac[] >>
  conj_tac >- ( srw_tac[][] >> first_x_assum drule >> simp[] ) >>
  conj_tac >- metis_tac[] >>
  simp[CONJ_ASSOC] >>
  reverse conj_tac >-
    (
    fs[fp_upd_def,upd_pc_def,APPLY_UPDATE_THM,share_mem_state_rel_def] >>
    share_mem_state_rel_tac) >>
  reverse conj_tac >- rfs[] >>
  reverse conj_tac >- metis_tac[] >>
  reverse conj_tac >- (
    rw[] >> fs[] >> fs[GSYM word_add_n2w] ) >>
  match_mp_tac fp_upd_lemma>> fs[])
QED

(* compile correct *)

Theorem line_length_MOD_0[local]:
  encoder_correct mc_conf.target /\
    (~EVEN p ==> (mc_conf.target.config.code_alignment = 0)) /\
    line_ok mc_conf.target.config labs ffi_names p h ==>
    (line_length h MOD 2 ** mc_conf.target.config.code_alignment = 0)
Proof
  Cases_on `h` \\ TRY (Cases_on `a`) \\ full_simp_tac(srw_ss())[line_ok_def,line_length_def]
  \\ srw_tac[][]
  \\ full_simp_tac(srw_ss())[encoder_correct_def,target_ok_def,enc_ok_def]
  \\ fs(bool_case_eq_thms)
  \\ full_simp_tac(srw_ss())[LET_DEF,enc_with_nop_thm] \\ srw_tac[][LENGTH_FLAT,LENGTH_REPLICATE]
  \\ qpat_x_assum `2 ** nn = xx:num` (ASSUME_TAC o GSYM) \\ full_simp_tac(srw_ss())[]
  \\ full_simp_tac(srw_ss())[LET_DEF,map_replicate,SUM_REPLICATE]
QED

Theorem pos_val_MOD_0_lemma[local]:
  (0 MOD 2 ** mc_conf.target.config.code_alignment = 0)
Proof
  full_simp_tac(srw_ss())[]
QED

Theorem pos_val_MOD_0 = Q.prove(
  `!x pos code2.
      encoder_correct mc_conf.target /\
      (has_odd_inst code2 ==> (mc_conf.target.config.code_alignment = 0)) /\
      (~EVEN pos ==> (mc_conf.target.config.code_alignment = 0)) /\
      (pos MOD 2 ** mc_conf.target.config.code_alignment = 0) /\
      all_enc_ok mc_conf.target.config labs ffi_names pos code2 ==>
      (pos_val x pos code2 MOD 2 ** mc_conf.target.config.code_alignment = 0)`,
  reverse (Cases_on `encoder_correct mc_conf.target`)
  \\ asm_simp_tac pure_ss [] THEN1 full_simp_tac(srw_ss())[]
  \\ HO_MATCH_MP_TAC pos_val_ind
  \\ rpt strip_tac \\ full_simp_tac(srw_ss())[pos_val_def] \\ full_simp_tac(srw_ss())[all_enc_ok_def]
  THEN1 (srw_tac[][] \\ full_simp_tac(srw_ss())[PULL_FORALL,AND_IMP_INTRO,has_odd_inst_def])
  \\ Cases_on `is_Label y` \\ full_simp_tac(srw_ss())[]
  \\ Cases_on `x = 0` \\ full_simp_tac(srw_ss())[]
  \\ FIRST_X_ASSUM MATCH_MP_TAC \\ full_simp_tac(srw_ss())[] \\ srw_tac[][]
  \\ full_simp_tac(srw_ss())[has_odd_inst_def]
  \\ Cases_on `EVEN pos` \\ full_simp_tac(srw_ss())[]
  \\ full_simp_tac(srw_ss())[EVEN_ADD]
  \\ `0:num < 2 ** mc_conf.target.config.code_alignment` by full_simp_tac(srw_ss())[]
  \\ once_rewrite_tac [GSYM MOD_PLUS]
  \\ imp_res_tac line_length_MOD_0 \\ full_simp_tac(srw_ss())[])
  |> Q.SPECL [`x`,`0`,`y`] |> SIMP_RULE std_ss [GSYM AND_IMP_INTRO]
  |> SIMP_RULE std_ss [pos_val_MOD_0_lemma]
  |> REWRITE_RULE [AND_IMP_INTRO,GSYM CONJ_ASSOC]

val IMP_IMP2 = METIS_PROVE [] ``a /\ (a /\ b ==> c) ==> ((a ==> b) ==> c)``

Theorem EVEN_add_AND:
   (1w && p) = 0w ∧
  EVEN x ⇒
  (1w && (p + n2w x)) = 0w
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

Theorem word_cmp_lemma:
  state_rel (mc_conf,code2,labs,p) s1 t1 ms1 /\
    (word_cmp cmp (read_reg rr s1) (reg_imm ri s1) = SOME x) ==>
    (x = word_cmp cmp (read_reg rr t1) (reg_imm ri t1))
Proof
  Cases_on `ri` \\ full_simp_tac(srw_ss())[labSemTheory.reg_imm_def,asmSemTheory.reg_imm_def]
  \\ full_simp_tac(srw_ss())[asmSemTheory.read_reg_def]
  \\ Cases_on `s1.regs rr` \\ full_simp_tac(srw_ss())[]
  \\ TRY (Cases_on `s1.regs n`) \\ full_simp_tac(srw_ss())[] \\ Cases_on `cmp`
  \\ full_simp_tac(srw_ss())[wordSemTheory.word_cmp_def,asmTheory.word_cmp_def]
  \\ srw_tac[][] \\ full_simp_tac(srw_ss())[state_rel_def]
  \\ qpat_x_assum `!bn. bn < _ ==> ~(MEM _ _)` kall_tac
  \\ first_x_assum (kall_tac o Q.SPEC `rr:num`)
  \\ first_assum (assume_tac o Q.SPEC `rr:num`)
  \\ first_x_assum (assume_tac o Q.SPEC `n:num`)
  \\ rev_full_simp_tac(srw_ss())[word_loc_val_def] \\ srw_tac[][]
  \\ BasicProvers.EVERY_CASE_TAC \\ full_simp_tac(srw_ss())[]
  \\ rpt (qpat_x_assum `1w = xxx` (fn th => full_simp_tac(srw_ss())[GSYM th]))
  \\ rpt (qpat_x_assum `p + n2w xxx = t1.regs rr` (fn th => full_simp_tac(srw_ss())[GSYM th]))
  \\ res_tac \\ full_simp_tac(srw_ss())[]
  \\ metis_tac[EVEN_add_AND]
QED

Theorem list_add_if_fresh_simp[local]:
  !n s. list_add_if_fresh s l =
    if find_index s l n = NONE then
      APPEND l [s]
    else l
Proof
  Induct_on `l`
  >- fs [list_add_if_fresh_def, find_index_def]
  >-
    (rpt strip_tac
     >> FIRST_X_ASSUM (fn thm => ASSUME_TAC(Q.SPEC `n+1` thm))
     >> FIRST_X_ASSUM (fn thm => ASSUME_TAC(Q.SPEC `s` thm))
     >> fs [list_add_if_fresh_def, find_index_def]
     >> every_case_tac
     >> fs [list_add_if_fresh_def, find_index_def])
QED

Theorem list_add_if_fresh_thm:
   list_add_if_fresh s l =
    if MEM s l then l else l ++ [s]
Proof
   fs[list_add_if_fresh_simp |> Q.SPEC`0`]>>rw[]>>
   metis_tac[find_index_NOT_MEM]
QED

val list_add_if_fresh_simp = Q.SPECL [`n`,`s`] list_add_if_fresh_simp

Theorem find_index_append[local]:
  !n. find_index s (l++l') n =
  (case find_index s l n of NONE => find_index s l' (n + LENGTH l) | SOME i => SOME i)
Proof
  Induct_on `l`
  >- fs [find_index_def]
  >-
  (rpt strip_tac
   >> FIRST_X_ASSUM (fn thm => ASSUME_TAC(Q.SPEC `n+1` thm))
   >> fs [find_index_def]
   >> every_case_tac
   >> fs [find_index_def,ADD1])
QED

Theorem has_io_name_find_index:
  !l s. has_io_name s l
  ==> ?y. find_index (ExtCall s) (find_ffi_names l) 0 = SOME y
Proof
  ho_match_mp_tac find_ffi_names_ind
  >> rpt strip_tac
  >> fs[has_io_name_def,find_index_def, find_ffi_names_def,Q.INST [`n`|->`0`] list_add_if_fresh_simp,find_index_append]
  >> every_case_tac
  >> fs[has_io_name_def,find_index_def, find_ffi_names_def,Q.INST [`n`|->`0`] list_add_if_fresh_simp,find_index_append]
  >> every_case_tac
  >> fs[has_io_name_def,find_index_def, find_ffi_names_def,Q.INST [`n`|->`0`] list_add_if_fresh_simp,find_index_append]
  >- metis_tac [NOT_NONE_SOME]
  >- (Cases_on `find_index (ExtCall s) (find_ffi_names (Section k xs md::rest)) 0`
      >> metis_tac [NOT_NONE_SOME])
QED

Theorem find_index_in_range[local]:
  !n. find_index s l n = SOME x ==> x < n + LENGTH l /\ x >= n
Proof
  Induct_on `l`
  >> fs [find_index_def]
  >> rpt strip_tac
  >> every_case_tac
  >> FIRST_X_ASSUM (fn thm => TRY(ASSUME_TAC(Q.SPEC `n+1` thm)))
  >> rfs [find_index_def]
QED

Theorem find_index_in_range0[local]:
  find_index s l 0 = SOME x ==> x < LENGTH l /\ x >= 0
Proof
  ASSUME_TAC (Q.SPEC `0` find_index_in_range) >> rfs []
QED

Theorem EL_get_ffi_index_MEM:
   MEM s ls ⇒ EL (get_ffi_index ls s) ls = s
Proof
  rw[get_ffi_index_def,find_index_LEAST_EL]
  \\ numLib.LEAST_ELIM_TAC
  \\ fs[MEM_EL,miscTheory.the_def]
  \\ metis_tac[]
QED

Theorem has_io_name_EXISTS:
   ∀name ls. has_io_name name ls ⇔
    EXISTS (λx. case x of LabAsm (CallFFI i) _ _ _ => i = name | _ => F)
    (FLAT (MAP Section_lines ls))
Proof
  recInduct has_io_name_ind
  \\ rw[has_io_name_def]
  \\ CASE_TAC \\ fs[]
  \\ CASE_TAC \\ fs[]
  \\ rename1 ‘s = index ∨ _’
  \\ Cases_on`s = index` \\ fs[]
QED

