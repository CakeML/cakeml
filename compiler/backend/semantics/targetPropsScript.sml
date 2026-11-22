(*
  Properties about the target semantics
*)
Theory targetProps
Ancestors
  ffi targetSem asmSem asmProps
Libs
  preamble

Theorem bytes_in_memory_SUBSET:
  !p.
  dm SUBSET dm2 /\ bytes_in_memory p xs m dm ==>
  bytes_in_memory p xs m dm2
Proof
  Induct_on `xs` >>
  fs[bytes_in_memory_def] >>
  rpt strip_tac >>
  fs[SUBSET_DEF]
QED

Theorem bytes_in_memory_DIFF:
!p.
    (dm = dm2 DIFF pcs /\ bytes_in_memory p xs m dm2 /\
    DISJOINT pcs {p + n2w i | i | i < LENGTH xs}) ==>
    bytes_in_memory p xs m dm
Proof
  Induct_on `xs` >>
  gvs[bytes_in_memory_def,DISJOINT_DEF,INTER_DEF,EMPTY_DEF,EXTENSION,DIFF_DEF] >>
  rpt strip_tac
  >- (
    first_x_assum $ drule >>
    rw[] >>
    qexists `p + 1w` >>
    rw[] >>
    fs[]
    >- (
       first_x_assum $ qspec_then `x` assume_tac >>
       rw[addressTheory.word_arith_lemma1] >>
       fs[] >>
       `!i. x = p + (n2w (i + 1:num)) ==> ~(i < LENGTH xs)` by (
          rpt strip_tac >>
          first_x_assum $ qspec_then `i+1` drule >>
          disch_then assume_tac >>
          imp_res_tac LESS_MONO_ADD >>
          first_x_assum $ qspec_then `1` assume_tac >>
          fs[]) >>
       fs[]
    )
    >- (
      first_x_assum $ qspec_then `p` assume_tac >>
      rw[] >>
      first_x_assum $ qspec_then `0` assume_tac >>
      fs[]
    )
  )
  >- (
    last_x_assum $ qspec_then `p + 1w` irule >>
    rw[] >>
    first_x_assum $ qspec_then `x` assume_tac >>
    fs[] >>
    rw[addressTheory.word_arith_lemma1] >>
    fs[] >>
    `!i. x = p + (n2w (i + 1:num)) ==> ~(i < LENGTH xs)` by (
      rpt strip_tac >>
      first_x_assum $ qspec_then `i+1` drule >>
      disch_then assume_tac >>
      imp_res_tac LESS_MONO_ADD >>
      first_x_assum $ qspec_then `1` assume_tac >>
      fs[]) >>
    fs[]
  )
QED

Definition ffi_entry_pcs_disjoint_def:
  ffi_entry_pcs_disjoint mc s1 len =
    DISJOINT (set mc.ffi_entry_pcs) {s1.pc + n2w a | a < len}
End

(* -- the interference-application trace of a machine run -- *)

Datatype:
  interference_app =
      FfiApp num (word8 list) 'state 'state
    | InstallApp (word8 list) 'state 'state
    | MallocApp 'state 'state
    | FreeApp 'state 'state
End

Definition is_ffi_app_def[simp]:
  (is_ffi_app (FfiApp index new_bytes ms_pre ms_post) = T) ∧
  (is_ffi_app (InstallApp new_bytes ms_pre ms_post) = F) ∧
  (is_ffi_app (MallocApp ms_pre ms_post) = F) ∧
  (is_ffi_app (FreeApp ms_pre ms_post) = F)
End

Definition is_install_app_def[simp]:
  (is_install_app (FfiApp index new_bytes ms_pre ms_post) = F) ∧
  (is_install_app (InstallApp new_bytes ms_pre ms_post) = T) ∧
  (is_install_app (MallocApp ms_pre ms_post) = F) ∧
  (is_install_app (FreeApp ms_pre ms_post) = F)
End

Definition is_mf_app_def[simp]:
  (is_mf_app (FfiApp index new_bytes ms_pre ms_post) = F) ∧
  (is_mf_app (InstallApp new_bytes ms_pre ms_post) = F) ∧
  (is_mf_app (MallocApp ms_pre ms_post) = T) ∧
  (is_mf_app (FreeApp ms_pre ms_post) = T)
End

Definition app_post_def[simp]:
  (app_post (FfiApp index new_bytes ms_pre ms_post) = ms_post) ∧
  (app_post (InstallApp new_bytes ms_pre ms_post) = ms_post) ∧
  (app_post (MallocApp ms_pre ms_post) = ms_post) ∧
  (app_post (FreeApp ms_pre ms_post) = ms_post)
End

(* clocked clone of evaluate that stops at the first interference
   application (FFI, shared-memory or cache-clear) and returns its data
   together with the continuation configuration and ffi state *)
Definition find_next_interference_def:
  find_next_interference (mc:('b,'a,'c) machine_config) (ffi:'ffi ffi_state) k (ms:'a) =
    if k = 0n then NONE
    else
      if (mc.target.get_pc ms) IN (mem_addresses mc DIFF (set mc.ffi_entry_pcs)) then
        if encoded_bytes_in_mem
            mc.target.config (mc.target.get_pc ms)
            (mc.target.get_byte ms) (mem_addresses mc) then
          let ms1 = mc.target.next ms in
            if EVERY mc.target.state_ok [ms;ms1] ∧
               (∀x. x ∉ mem_addresses mc ⇒
                   mc.target.get_byte ms1 x =
                   mc.target.get_byte ms x)
            then
              find_next_interference mc ffi (k - 1) ms1
            else NONE
        else NONE
      else if mc.target.get_pc ms = mc.halt_pc then NONE
      else if mc.target.get_pc ms = mc.install_pc then
         (case read_ffi_bytearray mc mc.ptr_reg mc.len_reg ms of
          | SOME bytes =>
            let (ms1,new_oracle) =
              apply_oracle mc.install_interfer (bytes,ms) in
              SOME (InstallApp bytes ms ms1,
                    mc with install_interfer := new_oracle, ffi)
          | _ => NONE)
      else if mc.target.get_pc ms = mc.malloc_pc then
        (let sz = w2n (mc.target.get_reg ms mc.ptr_reg) in
         let a = FST (mc.malloc_oracle 0) in
         let ok = malloc_ok mc.malloc_arena (malloc_domain mc.malloc_state) a sz in
         let (ms1,new_oracle) =
           apply_oracle mc.malloc_interfer ((if ok then a else 0w),ms) in
           SOME (MallocApp ms ms1,
                 mc with <|
                   malloc_interfer := new_oracle ;
                   malloc_oracle := shift_seq 1 mc.malloc_oracle ;
                   malloc_state := if ok then (a,sz) INSERT mc.malloc_state
                                   else mc.malloc_state |>, ffi))
      else if mc.target.get_pc ms = mc.free_pc then
        (let a = mc.target.get_reg ms mc.ptr_reg in
         case some n. (a,n) ∈ mc.malloc_state of
         | NONE => NONE
         | SOME n =>
           let (ms1,new_oracle) = apply_oracle mc.free_interfer ms in
             SOME (FreeApp ms ms1,
                   mc with <|
                     free_interfer := new_oracle ;
                     malloc_state := mc.malloc_state DELETE (a,n) |>, ffi))
      else
        case find_index (mc.target.get_pc ms) mc.ffi_entry_pcs 0 of
        | NONE => NONE
        | SOME ffi_index =>
            (case EL ffi_index mc.ffi_names of
             | SharedMem op =>
                 (case ALOOKUP mc.mmio_info ffi_index of
                  | NONE => NONE
                  | SOME (nb,a,reg,pc') =>
                      (case op of
                         | MappedRead =>
                             (case a of
                              | Addr r off =>
                                  let ad = mc.target.get_reg ms r + i2w off in
                                    (if (if nb = 0w
                                         then (w2n ad MOD (dimindex (:'b) DIV 8)) = 0 else T) ∧
                                        (ad IN mc.shared_addresses) ∧
                                        is_valid_mapped_read (mc.target.get_pc ms) nb a reg pc'
                                                             mc.target ms mc.prog_addresses
                                     then
                                       (case call_FFI ffi (EL ffi_index mc.ffi_names) [nb]
                                                      (word_to_bytes ad F) of
                                        | FFI_final outcome => NONE
                                        | FFI_return new_ffi new_bytes =>
                                            let (ms1,new_oracle)
                                                = apply_oracle mc.ffi_interfer
                                                               (ffi_index,new_bytes,ms) in
                                              SOME (FfiApp ffi_index new_bytes ms ms1,
                                                    mc with ffi_interfer := new_oracle,
                                                    new_ffi))
                                     else NONE))
                         | MappedWrite =>
                             (case a of
                              | Addr r off =>
                                  let ad = (mc.target.get_reg ms r) + i2w off in
                                    (if (if nb = 0w
                                         then (w2n ad MOD (dimindex (:'b) DIV 8)) = 0 else T) ∧
                                        (ad IN mc.shared_addresses) ∧
                                        is_valid_mapped_write (mc.target.get_pc ms) nb a reg pc'
                                                              mc.target ms mc.prog_addresses
                                     then
                                       (case call_FFI ffi (EL ffi_index mc.ffi_names) [nb]
                                                      ((let w = mc.target.get_reg ms reg in
                                                          if nb = 0w then word_to_bytes w F
                                                          else word_to_bytes_aux (w2n nb) w F)
                                                       ++ (word_to_bytes ad F)) of
                                        | FFI_final outcome => NONE
                                        | FFI_return new_ffi new_bytes =>
                                            let (ms1,new_oracle)
                                                = apply_oracle mc.ffi_interfer
                                                               (ffi_index,new_bytes,ms) in
                                              SOME (FfiApp ffi_index new_bytes ms ms1,
                                                    mc with ffi_interfer := new_oracle,
                                                    new_ffi))
                                     else NONE))))
             | ExtCall _ =>
                 (case ALOOKUP mc.mmio_info ffi_index of
                  | SOME _ => NONE
                  | NONE =>
                      (case read_ffi_bytearrays mc ms of
                       | (SOME bytes, SOME bytes2) =>
                           (case call_FFI ffi (EL ffi_index mc.ffi_names) bytes bytes2 of
                            | FFI_final outcome => NONE
                            | FFI_return new_ffi new_bytes =>
                                let (ms1,new_oracle)
                                    = apply_oracle mc.ffi_interfer
                                                   (ffi_index,new_bytes,ms) in
                                  SOME (FfiApp ffi_index new_bytes ms ms1,
                                        mc with ffi_interfer := new_oracle,
                                        new_ffi))
                       | _ => NONE)))
End

(* the limit of find_next_interference over all clocks *)
Definition next_interference_def:
  next_interference mc ffi ms =
    some res. ∃k. find_next_interference mc ffi k ms = SOME res
End

(* the sequence of interference applications of a run *)
Definition interference_app_seq_def:
  (interference_app_seq mc ffi ms 0 = next_interference mc ffi ms) ∧
  (interference_app_seq mc ffi ms (SUC n) =
     case next_interference mc ffi ms of
     | NONE => NONE
     | SOME (app,mc',ffi') => interference_app_seq mc' ffi' (app_post app) n)
End

(* number of applications satisfying P among the first n applications *)
Definition interference_count_def:
  (interference_count P mc ffi ms 0 = 0n) ∧
  (interference_count P mc ffi ms (SUC n) =
     interference_count P mc ffi ms n +
     case interference_app_seq mc ffi ms n of
     | SOME (app,mc',ffi') => if P app then 1 else 0
     | NONE => 0)
End

(* position in the application sequence of the k-th application
   satisfying P *)
Definition interference_pos_def:
  interference_pos P mc ffi ms k =
    some n. interference_count P mc ffi ms n = k ∧
            ∃app mc' ffi'.
              interference_app_seq mc ffi ms n = SOME (app,mc',ffi') ∧
              P app
End

(* the lab-level oracle sequences, constructed from the machine run:
   caller-saved register and FP-register residues are read off each
   application's post state; callee-saved (and avoid / out-of-range)
   registers are marked NONE, i.e. preserved *)
Definition target_io_regs_def:
  target_io_regs mc ffi ms k (name:ffiname) r =
    case interference_pos is_ffi_app mc ffi ms k of
    | NONE => NONE
    | SOME n =>
      (case interference_app_seq mc ffi ms n of
       | SOME (FfiApp index new_bytes ms_pre ms_post, mc', ffi') =>
           (if MEM r mc.callee_saved_regs ∨
               ¬(r < mc.target.config.reg_count) ∨
               MEM r mc.target.config.avoid_regs
            then NONE
            else SOME (mc.target.get_reg ms_post r))
       | _ => NONE)
End

Definition target_io_fp_regs_def:
  target_io_fp_regs mc ffi ms k (i:num) =
    case interference_pos is_ffi_app mc ffi ms k of
    | NONE => (0w:word64)
    | SOME n =>
      (case interference_app_seq mc ffi ms n of
       | SOME (FfiApp index new_bytes ms_pre ms_post, mc', ffi') =>
           mc.target.get_fp_reg ms_post i
       | _ => 0w)
End

Definition target_cc_regs_def:
  target_cc_regs mc ffi ms k r =
    case interference_pos is_install_app mc ffi ms k of
    | NONE => NONE
    | SOME n =>
      (case interference_app_seq mc ffi ms n of
       | SOME (InstallApp bytes ms_pre ms_post, mc', ffi') =>
           (if MEM r mc.callee_saved_regs ∨ r = mc.ptr_reg ∨
               ¬(r < mc.target.config.reg_count) ∨
               MEM r mc.target.config.avoid_regs
            then NONE
            else SOME (mc.target.get_reg ms_post r))
       | _ => NONE)
End

Definition target_mf_regs_def:
  target_mf_regs mc ffi ms k r =
    case interference_pos is_mf_app mc ffi ms k of
    | NONE => NONE
    | SOME n =>
      (case interference_app_seq mc ffi ms n of
       | SOME (app, mc', ffi') =>
           (if ¬is_mf_app app ∨ MEM r mc.callee_saved_regs ∨
               ¬(r < mc.target.config.reg_count) ∨
               MEM r mc.target.config.avoid_regs
            then NONE
            else SOME (mc.target.get_reg (app_post app) r))
       | _ => NONE)
End

Definition target_mf_fp_regs_def:
  target_mf_fp_regs mc ffi ms k (i:num) =
    case interference_pos is_mf_app mc ffi ms k of
    | NONE => (0w:word64)
    | SOME n =>
      (case interference_app_seq mc ffi ms n of
       | SOME (app, mc', ffi') =>
           if is_mf_app app then mc.target.get_fp_reg (app_post app) i else 0w
       | _ => 0w)
End

Definition target_cc_fp_regs_def:
  target_cc_fp_regs mc ffi ms k (i:num) =
    case interference_pos is_install_app mc ffi ms k of
    | NONE => (0w:word64)
    | SOME n =>
      (case interference_app_seq mc ffi ms n of
       | SOME (InstallApp bytes ms_pre ms_post, mc', ffi') =>
           mc.target.get_fp_reg ms_post i
       | _ => 0w)
End

Theorem find_next_interference_mono:
  ∀k mc ffi ms res i.
    find_next_interference mc ffi k ms = SOME res ⇒
    find_next_interference mc ffi (k + i) ms = SOME res
Proof
  Induct
  >- simp[Once find_next_interference_def]
  \\ rpt gen_tac
  \\ once_rewrite_tac [find_next_interference_def]
  \\ simp[apply_oracle_def]
  \\ rpt (TOP_CASE_TAC \\ simp[])
  \\ rw[] \\ fs[ADD_CLAUSES]
QED

Theorem find_next_interference_unique:
  find_next_interference mc ffi k1 ms = SOME res1 ∧
  find_next_interference mc ffi k2 ms = SOME res2 ⇒
  res1 = res2
Proof
  rw[]
  \\ ‘find_next_interference mc ffi (k1 + k2) ms = SOME res1’
       by simp[find_next_interference_mono]
  \\ ‘find_next_interference mc ffi (k2 + k1) ms = SOME res2’
       by simp[find_next_interference_mono]
  \\ ‘k2 + k1 = k1 + k2’ by decide_tac
  \\ gvs[]
QED

Theorem next_interference_intro:
  find_next_interference mc ffi k ms = SOME res ⇒
  next_interference mc ffi ms = SOME res
Proof
  rw[next_interference_def]
  \\ DEEP_INTRO_TAC some_intro
  \\ rw[]
  \\ metis_tac[find_next_interference_unique]
QED

Theorem next_interference_shift:
  (∀k. find_next_interference mc1 ffi1 (k + l) ms1 =
       find_next_interference mc2 ffi2 k ms2) ⇒
  next_interference mc1 ffi1 ms1 = next_interference mc2 ffi2 ms2
Proof
  rw[next_interference_def]
  \\ AP_TERM_TAC
  \\ simp[FUN_EQ_THM]
  \\ metis_tac[find_next_interference_mono]
QED

Theorem find_next_interference_const:
  ∀k mc ffi ms app mc' ffi'.
    find_next_interference mc ffi k ms = SOME (app,mc',ffi') ⇒
    mc'.target = mc.target ∧
    mc'.callee_saved_regs = mc.callee_saved_regs ∧
    mc'.ptr_reg = mc.ptr_reg
Proof
  Induct
  >- simp[Once find_next_interference_def]
  \\ rpt gen_tac
  \\ once_rewrite_tac [find_next_interference_def]
  \\ simp[apply_oracle_def]
  \\ rpt (TOP_CASE_TAC \\ simp[])
  \\ rw[] \\ gvs[UNCURRY] \\ res_tac \\ simp[]
QED

Theorem next_interference_const:
  next_interference mc ffi ms = SOME (app,mc',ffi') ⇒
  mc'.target = mc.target ∧
  mc'.callee_saved_regs = mc.callee_saved_regs ∧
  mc'.ptr_reg = mc.ptr_reg
Proof
  rw[next_interference_def]
  \\ qpat_x_assum ‘_ = SOME _’ mp_tac
  \\ DEEP_INTRO_TAC some_intro
  \\ rw[]
  \\ metis_tac[find_next_interference_const]
QED

Theorem interference_app_seq_EQ:
  next_interference mc1 ffi1 ms1 = next_interference mc2 ffi2 ms2 ⇒
  ∀n. interference_app_seq mc1 ffi1 ms1 n =
      interference_app_seq mc2 ffi2 ms2 n
Proof
  strip_tac \\ Cases \\ simp[interference_app_seq_def]
QED

Theorem interference_app_seq_tail:
  next_interference mc ffi ms = SOME (app,mc',ffi') ⇒
  ∀n. interference_app_seq mc ffi ms (SUC n) =
      interference_app_seq mc' ffi' (app_post app) n
Proof
  simp[interference_app_seq_def]
QED

Theorem interference_count_mono:
  ∀i m. interference_count P mc ffi ms m ≤
        interference_count P mc ffi ms (m + i)
Proof
  Induct >- simp[]
  \\ gen_tac
  \\ first_x_assum (qspec_then ‘m’ assume_tac)
  \\ fs[ADD_CLAUSES, interference_count_def]
  \\ every_case_tac \\ fs[]
  \\ qpat_x_assum ‘_ ≤ _’ mp_tac \\ decide_tac
QED

Theorem interference_count_lt:
  interference_app_seq mc ffi ms n = SOME (app,mc',ffi') ∧ P app ∧ n < n2 ⇒
  interference_count P mc ffi ms n < interference_count P mc ffi ms n2
Proof
  rw[]
  \\ ‘interference_count P mc ffi ms (SUC n) =
      interference_count P mc ffi ms n + 1’ by simp[interference_count_def]
  \\ ‘∃i. n2 = SUC n + i’ by (qexists_tac ‘n2 - SUC n’ \\ decide_tac)
  \\ ‘interference_count P mc ffi ms (SUC n) ≤
      interference_count P mc ffi ms (SUC n + i)’
        by simp[interference_count_mono]
  \\ gvs[]
QED

Theorem interference_pos_unique:
  interference_app_seq mc ffi ms n1 = SOME (app1,mc1',ffi1') ∧ P app1 ∧
  interference_app_seq mc ffi ms n2 = SOME (app2,mc2',ffi2') ∧ P app2 ∧
  interference_count P mc ffi ms n1 = interference_count P mc ffi ms n2 ⇒
  n1 = n2
Proof
  rpt strip_tac
  \\ CCONTR_TAC
  \\ ‘n1 < n2 ∨ n2 < n1’ by decide_tac
  \\ metis_tac[interference_count_lt, prim_recTheory.LESS_REFL]
QED

Theorem interference_count_tail:
  next_interference mc ffi ms = SOME (app0,mcc,ffic) ⇒
  ∀n. interference_count P mc ffi ms (SUC n) =
      (if P app0 then 1 else 0) +
      interference_count P mcc ffic (app_post app0) n
Proof
  strip_tac \\ Induct
  >- simp[interference_count_def, interference_app_seq_def]
  \\ simp[interference_count_def]
  \\ drule interference_app_seq_tail \\ simp[]
QED

Theorem interference_pos_head:
  next_interference mc ffi ms = SOME (app0,mcc,ffic) ∧ P app0 ⇒
  interference_pos P mc ffi ms 0 = SOME 0
Proof
  rw[interference_pos_def]
  \\ DEEP_INTRO_TAC some_intro
  \\ rw[]
  >- (rename1 ‘interference_count P mc ffi ms n = 0’
      \\ CCONTR_TAC
      \\ ‘interference_app_seq mc ffi ms 0 = SOME (app0,mcc,ffic)’
           by simp[interference_app_seq_def]
      \\ ‘0 < n’ by fs[]
      \\ drule_all interference_count_lt
      \\ simp[interference_count_def])
  \\ qexists_tac ‘0’
  \\ simp[interference_count_def, interference_app_seq_def]
  \\ metis_tac[]
QED

Theorem interference_pos_tail_hit:
  next_interference mc ffi ms = SOME (app0,mcc,ffic) ∧ P app0 ⇒
  interference_pos P mc ffi ms (SUC k) =
  OPTION_MAP SUC (interference_pos P mcc ffic (app_post app0) k)
Proof
  strip_tac
  \\ ‘∀n. interference_app_seq mc ffi ms (SUC n) =
          interference_app_seq mcc ffic (app_post app0) n’
       by simp[interference_app_seq_tail]
  \\ ‘∀n. interference_count P mc ffi ms (SUC n) =
          1 + interference_count P mcc ffic (app_post app0) n’
       by (drule interference_count_tail \\ simp[])
  \\ simp[interference_pos_def]
  \\ DEEP_INTRO_TAC some_intro \\ rw[]
  >- (rename1 ‘interference_app_seq mc ffi ms n = SOME _’
      \\ Cases_on ‘n’
      >- fs[interference_count_def]
      \\ rename1 ‘interference_app_seq mc ffi ms (SUC m) = SOME _’
      \\ gvs[]
      \\ ‘interference_count P mcc ffic (app_post app0) m = k’ by fs[]
      \\ DEEP_INTRO_TAC some_intro \\ rw[]
      >- metis_tac[interference_pos_unique]
      \\ metis_tac[])
  \\ DEEP_INTRO_TAC some_intro \\ rw[]
  \\ rename1 ‘interference_app_seq mcc ffic (app_post app0) m = SOME _’
  \\ first_x_assum (qspec_then ‘SUC m’ mp_tac)
  \\ simp[]
  \\ metis_tac[]
QED

Theorem interference_pos_tail_miss:
  next_interference mc ffi ms = SOME (app0,mcc,ffic) ∧ ¬P app0 ⇒
  interference_pos P mc ffi ms k =
  OPTION_MAP SUC (interference_pos P mcc ffic (app_post app0) k)
Proof
  strip_tac
  \\ ‘∀n. interference_app_seq mc ffi ms (SUC n) =
          interference_app_seq mcc ffic (app_post app0) n’
       by simp[interference_app_seq_tail]
  \\ ‘∀n. interference_count P mc ffi ms (SUC n) =
          interference_count P mcc ffic (app_post app0) n’
       by (drule interference_count_tail \\ simp[])
  \\ simp[interference_pos_def]
  \\ DEEP_INTRO_TAC some_intro \\ rw[]
  >- (rename1 ‘interference_app_seq mc ffi ms n = SOME _’
      \\ Cases_on ‘n’
      >- gvs[interference_app_seq_def]
      \\ rename1 ‘interference_app_seq mc ffi ms (SUC m) = SOME _’
      \\ gvs[]
      \\ DEEP_INTRO_TAC some_intro \\ rw[]
      >- metis_tac[interference_pos_unique]
      \\ metis_tac[])
  \\ DEEP_INTRO_TAC some_intro \\ rw[]
  \\ rename1 ‘interference_app_seq mcc ffic (app_post app0) m = SOME _’
  \\ first_x_assum (qspec_then ‘SUC m’ mp_tac)
  \\ simp[]
  \\ metis_tac[]
QED

Theorem constructed_oracles_ffi_step:
  next_interference mc ffi ms =
    SOME (FfiApp index new_bytes ms_pre ms_post, mc', ffi') ⇒
  target_io_regs mc ffi ms 0 name r =
    (if MEM r mc.callee_saved_regs ∨
        ¬(r < mc.target.config.reg_count) ∨
        MEM r mc.target.config.avoid_regs
     then NONE else SOME (mc.target.get_reg ms_post r)) ∧
  target_io_fp_regs mc ffi ms 0 i = mc.target.get_fp_reg ms_post i ∧
  target_io_regs mc ffi ms (SUC k) name r =
    target_io_regs mc' ffi' ms_post k name r ∧
  target_io_fp_regs mc ffi ms (SUC k) i =
    target_io_fp_regs mc' ffi' ms_post k i ∧
  target_cc_regs mc ffi ms k r = target_cc_regs mc' ffi' ms_post k r ∧
  target_cc_fp_regs mc ffi ms k i = target_cc_fp_regs mc' ffi' ms_post k i ∧
  target_mf_regs mc ffi ms k r = target_mf_regs mc' ffi' ms_post k r ∧
  target_mf_fp_regs mc ffi ms k i = target_mf_fp_regs mc' ffi' ms_post k i
Proof
  strip_tac
  \\ imp_res_tac next_interference_const
  \\ ‘∀k. interference_pos is_mf_app mc ffi ms k =
          OPTION_MAP SUC (interference_pos is_mf_app mc' ffi' ms_post k)’
       by (drule interference_pos_tail_miss \\ simp[])
  \\ ‘interference_pos is_ffi_app mc ffi ms 0 = SOME 0’
       by (drule interference_pos_head \\ simp[])
  \\ ‘∀k. interference_pos is_ffi_app mc ffi ms (SUC k) =
          OPTION_MAP SUC (interference_pos is_ffi_app mc' ffi' ms_post k)’
       by (drule interference_pos_tail_hit \\ simp[])
  \\ ‘∀k. interference_pos is_install_app mc ffi ms k =
          OPTION_MAP SUC
            (interference_pos is_install_app mc' ffi' ms_post k)’
       by (drule interference_pos_tail_miss \\ simp[])
  \\ ‘∀n. interference_app_seq mc ffi ms (SUC n) =
          interference_app_seq mc' ffi' ms_post n’
       by (drule interference_app_seq_tail \\ simp[])
  \\ rw[target_io_regs_def, target_io_fp_regs_def, target_cc_regs_def,
        target_cc_fp_regs_def, target_mf_regs_def, target_mf_fp_regs_def]
  \\ simp[Once interference_app_seq_def]
  \\ rpt (CASE_TAC \\ gvs[])
QED

Theorem constructed_oracles_cc_step:
  next_interference mc ffi ms =
    SOME (InstallApp bytes ms_pre ms_post, mc', ffi') ⇒
  target_cc_regs mc ffi ms 0 r =
    (if MEM r mc.callee_saved_regs ∨ r = mc.ptr_reg ∨
        ¬(r < mc.target.config.reg_count) ∨
        MEM r mc.target.config.avoid_regs
     then NONE else SOME (mc.target.get_reg ms_post r)) ∧
  target_cc_fp_regs mc ffi ms 0 i = mc.target.get_fp_reg ms_post i ∧
  target_cc_regs mc ffi ms (SUC k) r = target_cc_regs mc' ffi' ms_post k r ∧
  target_cc_fp_regs mc ffi ms (SUC k) i =
    target_cc_fp_regs mc' ffi' ms_post k i ∧
  target_io_regs mc ffi ms k name r =
    target_io_regs mc' ffi' ms_post k name r ∧
  target_io_fp_regs mc ffi ms k i = target_io_fp_regs mc' ffi' ms_post k i ∧
  target_mf_regs mc ffi ms k r = target_mf_regs mc' ffi' ms_post k r ∧
  target_mf_fp_regs mc ffi ms k i = target_mf_fp_regs mc' ffi' ms_post k i
Proof
  strip_tac
  \\ imp_res_tac next_interference_const
  \\ ‘∀k. interference_pos is_mf_app mc ffi ms k =
          OPTION_MAP SUC (interference_pos is_mf_app mc' ffi' ms_post k)’
       by (drule interference_pos_tail_miss \\ simp[])
  \\ ‘interference_pos is_install_app mc ffi ms 0 = SOME 0’
       by (drule interference_pos_head \\ simp[])
  \\ ‘∀k. interference_pos is_install_app mc ffi ms (SUC k) =
          OPTION_MAP SUC
            (interference_pos is_install_app mc' ffi' ms_post k)’
       by (drule interference_pos_tail_hit \\ simp[])
  \\ ‘∀k. interference_pos is_ffi_app mc ffi ms k =
          OPTION_MAP SUC (interference_pos is_ffi_app mc' ffi' ms_post k)’
       by (drule interference_pos_tail_miss \\ simp[])
  \\ ‘∀n. interference_app_seq mc ffi ms (SUC n) =
          interference_app_seq mc' ffi' ms_post n’
       by (drule interference_app_seq_tail \\ simp[])
  \\ rw[target_io_regs_def, target_io_fp_regs_def, target_cc_regs_def,
        target_cc_fp_regs_def, target_mf_regs_def, target_mf_fp_regs_def]
  \\ simp[Once interference_app_seq_def]
  \\ rpt (CASE_TAC \\ gvs[])
QED

Theorem constructed_oracles_mf_step:
  next_interference mc ffi ms = SOME (app, mc', ffi') ∧ is_mf_app app ⇒
  target_mf_regs mc ffi ms 0 r =
    (if MEM r mc.callee_saved_regs ∨
        ¬(r < mc.target.config.reg_count) ∨
        MEM r mc.target.config.avoid_regs
     then NONE else SOME (mc.target.get_reg (app_post app) r)) ∧
  target_mf_fp_regs mc ffi ms 0 i = mc.target.get_fp_reg (app_post app) i ∧
  target_mf_regs mc ffi ms (SUC k) r =
    target_mf_regs mc' ffi' (app_post app) k r ∧
  target_mf_fp_regs mc ffi ms (SUC k) i =
    target_mf_fp_regs mc' ffi' (app_post app) k i ∧
  target_io_regs mc ffi ms k name r =
    target_io_regs mc' ffi' (app_post app) k name r ∧
  target_io_fp_regs mc ffi ms k i =
    target_io_fp_regs mc' ffi' (app_post app) k i ∧
  target_cc_regs mc ffi ms k r = target_cc_regs mc' ffi' (app_post app) k r ∧
  target_cc_fp_regs mc ffi ms k i =
    target_cc_fp_regs mc' ffi' (app_post app) k i
Proof
  strip_tac
  \\ imp_res_tac next_interference_const
  \\ ‘interference_pos is_mf_app mc ffi ms 0 = SOME 0’
       by (drule interference_pos_head \\ simp[])
  \\ ‘∀k. interference_pos is_mf_app mc ffi ms (SUC k) =
          OPTION_MAP SUC (interference_pos is_mf_app mc' ffi' (app_post app) k)’
       by (drule interference_pos_tail_hit \\ simp[])
  \\ ‘∀k. interference_pos is_ffi_app mc ffi ms k =
          OPTION_MAP SUC (interference_pos is_ffi_app mc' ffi' (app_post app) k)’
       by (drule interference_pos_tail_miss \\ Cases_on ‘app’ \\ gvs[])
  \\ ‘∀k. interference_pos is_install_app mc ffi ms k =
          OPTION_MAP SUC
            (interference_pos is_install_app mc' ffi' (app_post app) k)’
       by (drule interference_pos_tail_miss \\ Cases_on ‘app’ \\ gvs[])
  \\ ‘∀n. interference_app_seq mc ffi ms (SUC n) =
          interference_app_seq mc' ffi' (app_post app) n’
       by (drule interference_app_seq_tail \\ simp[])
  \\ rw[target_io_regs_def, target_io_fp_regs_def, target_cc_regs_def,
        target_cc_fp_regs_def, target_mf_regs_def, target_mf_fp_regs_def]
  \\ simp[Once interference_app_seq_def]
  \\ rpt (CASE_TAC \\ gvs[])
QED

Theorem interference_count_EQ:
  next_interference mc1 ffi1 ms1 = next_interference mc2 ffi2 ms2 ⇒
  ∀n. interference_count P mc1 ffi1 ms1 n =
      interference_count P mc2 ffi2 ms2 n
Proof
  strip_tac \\ Induct
  \\ simp[interference_count_def]
  \\ drule interference_app_seq_EQ \\ simp[]
QED

Theorem constructed_oracles_EQ:
  next_interference mc1 ffi1 ms1 = next_interference mc2 ffi2 ms2 ∧
  mc1.target = mc2.target ∧
  mc1.callee_saved_regs = mc2.callee_saved_regs ∧
  mc1.ptr_reg = mc2.ptr_reg ⇒
  target_io_regs mc1 ffi1 ms1 = target_io_regs mc2 ffi2 ms2 ∧
  target_io_fp_regs mc1 ffi1 ms1 = target_io_fp_regs mc2 ffi2 ms2 ∧
  target_cc_regs mc1 ffi1 ms1 = target_cc_regs mc2 ffi2 ms2 ∧
  target_cc_fp_regs mc1 ffi1 ms1 = target_cc_fp_regs mc2 ffi2 ms2 ∧
  target_mf_regs mc1 ffi1 ms1 = target_mf_regs mc2 ffi2 ms2 ∧
  target_mf_fp_regs mc1 ffi1 ms1 = target_mf_fp_regs mc2 ffi2 ms2
Proof
  strip_tac
  \\ ‘∀n. interference_app_seq mc1 ffi1 ms1 n =
          interference_app_seq mc2 ffi2 ms2 n’
       by simp[interference_app_seq_EQ]
  \\ ‘∀P n. interference_count P mc1 ffi1 ms1 n =
            interference_count P mc2 ffi2 ms2 n’
       by simp[interference_count_EQ]
  \\ ‘∀P k. interference_pos P mc1 ffi1 ms1 k =
            interference_pos P mc2 ffi2 ms2 k’
       by (rw[interference_pos_def] \\ AP_TERM_TAC \\ simp[FUN_EQ_THM])
  \\ rw[FUN_EQ_THM, target_io_regs_def, target_io_fp_regs_def,
        target_cc_regs_def, target_cc_fp_regs_def, target_mf_regs_def,
        target_mf_fp_regs_def]
  \\ rpt (CASE_TAC \\ gvs[])
QED

Theorem target_io_regs_callee_saved:
  MEM r mc.callee_saved_regs ⇒ target_io_regs mc ffi ms k name r = NONE
Proof
  rw[target_io_regs_def] \\ rpt (CASE_TAC \\ gvs[])
QED

Theorem target_cc_regs_callee_saved:
  MEM r mc.callee_saved_regs ⇒ target_cc_regs mc ffi ms k r = NONE
Proof
  rw[target_cc_regs_def] \\ rpt (CASE_TAC \\ gvs[])
QED

Theorem target_mf_regs_callee_saved:
  MEM r mc.callee_saved_regs ⇒ target_mf_regs mc ffi ms k r = NONE
Proof
  rw[target_mf_regs_def] \\ rpt (CASE_TAC \\ gvs[])
QED

Theorem next_interference_ExtCall:
  mc.target.get_pc ms ∉ mem_addresses mc DIFF set mc.ffi_entry_pcs ∧
  mc.target.get_pc ms ≠ mc.halt_pc ∧
  mc.target.get_pc ms ≠ mc.install_pc ∧
  mc.target.get_pc ms ≠ mc.malloc_pc ∧
  mc.target.get_pc ms ≠ mc.free_pc ∧
  find_index (mc.target.get_pc ms) mc.ffi_entry_pcs 0 = SOME index ∧
  EL index mc.ffi_names = ExtCall name ∧
  ALOOKUP mc.mmio_info index = NONE ∧
  read_ffi_bytearrays mc ms = (SOME bytes, SOME bytes2) ∧
  call_FFI ffi (ExtCall name) bytes bytes2 = FFI_return new_ffi new_bytes ⇒
  next_interference mc ffi ms =
    SOME (FfiApp index new_bytes ms (mc.ffi_interfer 0 (index,new_bytes,ms)),
          mc with ffi_interfer := shift_seq 1 mc.ffi_interfer,
          new_ffi)
Proof
  rw[]
  \\ irule next_interference_intro
  \\ qexists_tac ‘1’
  \\ simp[Once find_next_interference_def, apply_oracle_def]
QED

Theorem next_interference_install:
  mc.target.get_pc ms ∉ mem_addresses mc DIFF set mc.ffi_entry_pcs ∧
  mc.target.get_pc ms ≠ mc.halt_pc ∧
  mc.target.get_pc ms = mc.install_pc ∧
  read_ffi_bytearray mc mc.ptr_reg mc.len_reg ms = SOME bytes ⇒
  next_interference mc ffi ms =
    SOME (InstallApp bytes ms (mc.install_interfer 0 (bytes,ms)),
          mc with install_interfer := shift_seq 1 mc.install_interfer,
          ffi)
Proof
  rw[]
  \\ irule next_interference_intro
  \\ qexists_tac ‘1’
  \\ simp[Once find_next_interference_def, apply_oracle_def]
QED

Theorem next_interference_malloc:
  mc.target.get_pc ms ∉ mem_addresses mc DIFF set mc.ffi_entry_pcs ∧
  mc.target.get_pc ms ≠ mc.halt_pc ∧
  mc.target.get_pc ms ≠ mc.install_pc ∧
  mc.target.get_pc ms = mc.malloc_pc ∧
  mc.malloc_oracle 0 = (a,c) ∧
  sz = w2n (mc.target.get_reg ms mc.ptr_reg) ∧
  ok = malloc_ok mc.malloc_arena (malloc_domain mc.malloc_state) a sz ⇒
  next_interference mc ffi ms =
    SOME (MallocApp ms (mc.malloc_interfer 0 ((if ok then a else 0w),ms)),
          mc with <|
            malloc_interfer := shift_seq 1 mc.malloc_interfer ;
            malloc_oracle := shift_seq 1 mc.malloc_oracle ;
            malloc_state := if ok then (a,sz) INSERT mc.malloc_state
                            else mc.malloc_state |>,
          ffi)
Proof
  rw[]
  \\ irule next_interference_intro
  \\ qexists_tac ‘1’
  \\ simp[Once find_next_interference_def, apply_oracle_def]
QED

Theorem next_interference_free:
  mc.target.get_pc ms ∉ mem_addresses mc DIFF set mc.ffi_entry_pcs ∧
  mc.target.get_pc ms ≠ mc.halt_pc ∧
  mc.target.get_pc ms ≠ mc.install_pc ∧
  mc.target.get_pc ms ≠ mc.malloc_pc ∧
  mc.target.get_pc ms = mc.free_pc ∧
  (some n. (mc.target.get_reg ms mc.ptr_reg,n) ∈ mc.malloc_state) = SOME n ⇒
  next_interference mc ffi ms =
    SOME (FreeApp ms (mc.free_interfer 0 ms),
          mc with <|
            free_interfer := shift_seq 1 mc.free_interfer ;
            malloc_state :=
              mc.malloc_state DELETE (mc.target.get_reg ms mc.ptr_reg,n) |>,
          ffi)
Proof
  rw[]
  \\ irule next_interference_intro
  \\ qexists_tac ‘1’
  \\ simp[Once find_next_interference_def, apply_oracle_def]
QED

Theorem next_interference_MappedRead:
  mc.target.get_pc ms ∉ mem_addresses mc DIFF set mc.ffi_entry_pcs ∧
  mc.target.get_pc ms ≠ mc.halt_pc ∧
  mc.target.get_pc ms ≠ mc.install_pc ∧
  mc.target.get_pc ms ≠ mc.malloc_pc ∧
  mc.target.get_pc ms ≠ mc.free_pc ∧
  find_index (mc.target.get_pc ms) mc.ffi_entry_pcs 0 = SOME index ∧
  EL index mc.ffi_names = SharedMem MappedRead ∧
  ALOOKUP mc.mmio_info index = SOME (nb,Addr r off,reg,pc') ∧
  (nb = 0w ⇒
   w2n (mc.target.get_reg ms r + i2w off) MOD (dimindex (:'b) DIV 8) = 0) ∧
  mc.target.get_reg ms r + i2w off ∈ mc.shared_addresses ∧
  is_valid_mapped_read (mc.target.get_pc ms) nb (Addr r off) reg pc'
    mc.target ms mc.prog_addresses ∧
  call_FFI ffi (EL index mc.ffi_names) [nb]
    (word_to_bytes (mc.target.get_reg ms r + i2w off) F) =
    FFI_return new_ffi new_bytes ⇒
  next_interference (mc:('b,'a,'c) machine_config) ffi ms =
    SOME (FfiApp index new_bytes ms (mc.ffi_interfer 0 (index,new_bytes,ms)),
          mc with ffi_interfer := shift_seq 1 mc.ffi_interfer,
          new_ffi)
Proof
  rpt strip_tac
  \\ irule next_interference_intro
  \\ qexists_tac ‘1’
  \\ simp[Once find_next_interference_def, apply_oracle_def]
  \\ gvs[AC WORD_ADD_COMM WORD_ADD_ASSOC]
QED

Theorem next_interference_MappedWrite:
  mc.target.get_pc ms ∉ mem_addresses mc DIFF set mc.ffi_entry_pcs ∧
  mc.target.get_pc ms ≠ mc.halt_pc ∧
  mc.target.get_pc ms ≠ mc.install_pc ∧
  mc.target.get_pc ms ≠ mc.malloc_pc ∧
  mc.target.get_pc ms ≠ mc.free_pc ∧
  find_index (mc.target.get_pc ms) mc.ffi_entry_pcs 0 = SOME index ∧
  EL index mc.ffi_names = SharedMem MappedWrite ∧
  ALOOKUP mc.mmio_info index = SOME (nb,Addr r off,reg,pc') ∧
  (nb = 0w ⇒
   w2n (mc.target.get_reg ms r + i2w off) MOD (dimindex (:'b) DIV 8) = 0) ∧
  mc.target.get_reg ms r + i2w off ∈ mc.shared_addresses ∧
  is_valid_mapped_write (mc.target.get_pc ms) nb (Addr r off) reg pc'
    mc.target ms mc.prog_addresses ∧
  call_FFI ffi (EL index mc.ffi_names) [nb]
    ((let w = mc.target.get_reg ms reg in
        if nb = 0w then word_to_bytes w F
        else word_to_bytes_aux (w2n nb) w F) ++
     word_to_bytes (mc.target.get_reg ms r + i2w off) F) =
    FFI_return new_ffi new_bytes ⇒
  next_interference (mc:('b,'a,'c) machine_config) ffi ms =
    SOME (FfiApp index new_bytes ms (mc.ffi_interfer 0 (index,new_bytes,ms)),
          mc with ffi_interfer := shift_seq 1 mc.ffi_interfer,
          new_ffi)
Proof
  rpt strip_tac
  \\ irule next_interference_intro
  \\ qexists_tac ‘1’
  \\ simp[Once find_next_interference_def, apply_oracle_def]
  \\ gvs[AC WORD_ADD_COMM WORD_ADD_ASSOC]
QED

Theorem next_interference_SharedMem:
  mc.target.get_pc ms ∉ mem_addresses mc DIFF set mc.ffi_entry_pcs ∧
  mc.target.get_pc ms ≠ mc.halt_pc ∧
  mc.target.get_pc ms ≠ mc.install_pc ∧
  mc.target.get_pc ms ≠ mc.malloc_pc ∧
  mc.target.get_pc ms ≠ mc.free_pc ∧
  find_index (mc.target.get_pc ms) mc.ffi_entry_pcs 0 = SOME index ∧
  EL index mc.ffi_names = SharedMem op ∧
  ALOOKUP mc.mmio_info index = SOME (nb,Addr r off,reg,pc') ∧
  (nb = 0w ⇒
   w2n (mc.target.get_reg ms r + i2w off) MOD (dimindex (:'b) DIV 8) = 0) ∧
  mc.target.get_reg ms r + i2w off ∈ mc.shared_addresses ∧
  (op = MappedRead ⇒
     is_valid_mapped_read (mc.target.get_pc ms) nb (Addr r off) reg pc'
       mc.target ms mc.prog_addresses ∧
     call_FFI ffi (EL index mc.ffi_names) [nb]
       (word_to_bytes (mc.target.get_reg ms r + i2w off) F) =
       FFI_return new_ffi new_bytes) ∧
  (op = MappedWrite ⇒
     is_valid_mapped_write (mc.target.get_pc ms) nb (Addr r off) reg pc'
       mc.target ms mc.prog_addresses ∧
     call_FFI ffi (EL index mc.ffi_names) [nb]
       ((let w = mc.target.get_reg ms reg in
           if nb = 0w then word_to_bytes w F
           else word_to_bytes_aux (w2n nb) w F) ++
        word_to_bytes (mc.target.get_reg ms r + i2w off) F) =
       FFI_return new_ffi new_bytes) ⇒
  next_interference (mc:('b,'a,'c) machine_config) ffi ms =
    SOME (FfiApp index new_bytes ms (mc.ffi_interfer 0 (index,new_bytes,ms)),
          mc with ffi_interfer := shift_seq 1 mc.ffi_interfer,
          new_ffi)
Proof
  Cases_on ‘op’ \\ strip_tac
  >- (gvs[] \\ irule next_interference_MappedRead
      \\ gvs[AC WORD_ADD_COMM WORD_ADD_ASSOC]
      \\ metis_tac[])
  \\ gvs[] \\ irule next_interference_MappedWrite
  \\ gvs[AC WORD_ADD_COMM WORD_ADD_ASSOC]
  \\ metis_tac[]
QED

Theorem evaluate_EQ_evaluate_lemma:
  !n ms1 c.
      c.target.get_pc ms1 IN (mem_addresses c DIFF (set c.ffi_entry_pcs)) /\
      c.target.state_ok ms1 /\
      (mem_addresses c = dm) ∧
      (!s ms. target_state_rel c.target s ms ==> c.target.state_ok ms) /\
      asserts n (\k s. c.target.next s) ms1
        (\ms'. c.target.state_ok ms' /\
               (∀pc. pc ∈ all_pcs (LENGTH (c.target.config.encode i)) init_pc 0 ⇒
                c.target.get_byte ms' pc = c.target.get_byte ms1 pc) /\
               c.target.get_pc ms' ∈
                 all_pcs (LENGTH (c.target.config.encode i)) init_pc c.target.config.code_alignment)
        (\ms'. target_state_rel c.target s2 ms') /\
      asserts2 (n + 1) (λk. I) c.target.next ms1
        (λms1 ms2. ∀x. x ∉ dm ⇒ c.target.get_byte ms1 x = c.target.get_byte ms2 x) ∧
      (∃k.
        c.target.get_pc ms1 = init_pc + n2w (k * (2 ** c.target.config.code_alignment)) /\
        k * (2 ** c.target.config.code_alignment) < LENGTH (c.target.config.encode i) /\
        bytes_in_memory init_pc (c.target.config.encode i)
          (c.target.get_byte ms1) (mem_addresses c DIFF set c.ffi_entry_pcs)) ==>
      ?ms2.
        !k. (evaluate c io (k + (n + 1)) ms1 = evaluate c io k ms2) /\
            (find_next_interference c io (k + (n + 1)) ms1 =
             find_next_interference c io k ms2) /\
            target_state_rel c.target s2 ms2
Proof
  Induct
  \\ rpt strip_tac
  \\ fs[asserts_def, Once asserts2_def]
  \\ `encoded_bytes_in_mem c.target.config (c.target.get_pc ms1)
        (c.target.get_byte ms1) (mem_addresses c)` by (
    simp[encoded_bytes_in_mem_def]
    \\ qexistsl [`i`, `k`] \\ simp[]
    \\ qmatch_goalsub_abbrev_tac `DROP m ls`
    \\ Q.ISPECL_THEN [`TAKE m ls`,`DROP m ls`,`init_pc`] mp_tac
         bytes_in_memory_APPEND
    \\ simp[]
    \\ metis_tac[DIFF_SUBSET,bytes_in_memory_SUBSET])
  >- (
    qexists_tac `c.target.next ms1`
    \\ `c.target.state_ok (c.target.next ms1)` by metis_tac[]
    \\ rw[]
    \\ simp[Once evaluate_def, Once find_next_interference_def])
  \\ first_x_assum (qspecl_then [`c.target.next ms1`,`c`] mp_tac)
  \\ impl_tac
  >- (
    `all_pcs (LENGTH (c.target.config.encode i)) init_pc
       c.target.config.code_alignment ⊆
     mem_addresses c DIFF set c.ffi_entry_pcs`
      by metis_tac[bytes_in_memory_all_pcs]
    \\ conj_tac >- fs[SUBSET_DEF]
    \\ conj_tac >- simp[]
    \\ conj_tac >- simp[]
    \\ conj_tac >- first_assum ACCEPT_TAC
    \\ conj_tac >- (
      qpat_x_assum `asserts n _ _ _ _` mp_tac
      \\ match_mp_tac asserts_WEAKEN
      \\ rw[] \\ fs[])
    \\ conj_tac >- (
      qpat_x_assum `asserts2 _ _ _ _ _` mp_tac
      \\ simp[Once asserts2_def])
    \\ qpat_x_assum `c.target.get_pc (c.target.next ms1) ∈ _`
         (strip_assume_tac o SIMP_RULE (srw_ss()) [all_pcs_thm])
    \\ rename1 `c.target.get_pc (c.target.next ms1) = init_pc + n2w (j * _)`
    \\ qexists_tac `j` \\ simp[]
    \\ irule bytes_in_memory_change_mem
    \\ qexists_tac `c.target.get_byte ms1`
    \\ gvs[all_pcs_thm, PULL_EXISTS])
  \\ strip_tac
  \\ qexists_tac `ms2` \\ gen_tac
  \\ simp[Once evaluate_def, Once find_next_interference_def]
  \\ fs[ADD1]
QED

Theorem enc_ok_not_empty[local]:
  enc_ok c /\ asm_ok w c ==> (c.encode w <> [])
Proof
  METIS_TAC [listTheory.LENGTH_NIL,enc_ok_def]
QED

Theorem asm_step_IMP_evaluate_step_find_next:
  !c s1 ms1 io i.
      encoder_correct c.target /\
      (mem_addresses c = s1.mem_domain) /\
      ffi_entry_pcs_disjoint c s1 (LENGTH $ c.target.config.encode i) /\
      asm_step c.target.config s1 i
        (asm i (s1.pc + n2w (LENGTH (c.target.config.encode i))) s1) /\
      target_state_rel c.target (s1:'a asm_state) (ms1:'state) ==>
      ?l ms2. !k. (evaluate c io (k + l) ms1 =
                   evaluate c io k ms2) /\
                  (find_next_interference c io (k + l) ms1 =
                   find_next_interference c io k ms2) /\
                  target_state_rel c.target
                    (asm i (s1.pc + n2w (LENGTH (c.target.config.encode i))) s1)
                    ms2 /\ l <> 0
Proof
  fs[encoder_correct_def,target_ok_def,LET_DEF,ffi_entry_pcs_disjoint_def]
  \\ rw[]
  \\ first_x_assum drule
  \\ disch_then drule
  \\ strip_tac
  \\ qexists_tac`n+1` \\ fs[]
  \\ MATCH_MP_TAC (GEN_ALL evaluate_EQ_evaluate_lemma)
  \\ qexists_tac`s1.pc`
  \\ qexists_tac`i`
  \\ Q.EXISTS_TAC `s1.mem_domain`
  \\ fs[]
  \\ conj_tac
  >- (
    fs[asm_step_def]
    \\ fs[target_state_rel_def]
    \\ imp_res_tac bytes_in_memory_all_pcs
    \\ fs[SUBSET_DEF,all_pcs_thm,PULL_EXISTS]
    \\ conj_tac >- (
      first_x_assum(qspec_then`1`mp_tac)
      \\ simp[]
      \\ disch_then(qspec_then`0`mp_tac)
      \\ simp[]
      \\ disch_then irule
      \\ Cases_on`c.target.config.encode i` \\ fs[]
      \\ pop_assum mp_tac \\ simp[]
      \\ match_mp_tac enc_ok_not_empty
      \\ fs[] )
    >- (
      fs[DISJOINT_DEF,INTER_DEF,EXTENSION,EMPTY_DEF]
      \\ qpat_x_assum `!x. ~(MEM x c.ffi_entry_pcs) \/ _` $ qspec_then `s1.pc`
        assume_tac
      \\ fs[]
      \\ first_x_assum $ qspec_then `0` assume_tac
      \\ gvs[]
      \\ drule enc_ok_not_empty
      \\ strip_tac
      \\ first_x_assum $ qspec_then `i` drule
      \\ fs[]
    ))
  \\ conj_tac >- fs[target_state_rel_def]
  \\ conj_tac >- fs[target_state_rel_def]
  \\ first_x_assum (qspec_then `K I` mp_tac)
  \\ impl_tac >- fs[interference_ok_def]
  \\ strip_tac
  \\ conj_tac >- (
    qpat_x_assum `asserts _ _ _ _ _` mp_tac
    \\ match_mp_tac asserts_WEAKEN
    \\ simp[] )
  \\ conj_tac >- fs[]
  \\ qexists_tac`0`
  \\ conj_tac >- fs[target_state_rel_def]
  \\ conj_tac >- (
    CCONTR_TAC \\ fs[]
    \\ pop_assum mp_tac
    \\ simp[]
    \\ match_mp_tac enc_ok_not_empty
    \\ fs[asm_step_def] )
  \\ fs[asm_step_def]
  \\ irule bytes_in_memory_change_mem
  \\ qexists `s1.mem`
  \\ conj_tac >- (
    fs[target_state_rel_def]
    \\ rw[]
    \\ first_x_assum (irule o GSYM)
    \\ drule (GEN_ALL bytes_in_memory_all_pcs)
    \\ simp[SUBSET_DEF, all_pcs_thm, PULL_EXISTS]
    \\ disch_then(qspec_then`0`mp_tac) \\ simp[]
  )
  >- (
    irule bytes_in_memory_DIFF
    \\ qexistsl [`s1.mem_domain`, `set c.ffi_entry_pcs`]
    \\ gvs[]
  )
QED

Theorem asm_step_IMP_evaluate_step:
  !c s1 ms1 io i.
      encoder_correct c.target /\
      (mem_addresses c = s1.mem_domain) /\
      ffi_entry_pcs_disjoint c s1 (LENGTH $ c.target.config.encode i) /\
      asm_step c.target.config s1 i
        (asm i (s1.pc + n2w (LENGTH (c.target.config.encode i))) s1) /\
      target_state_rel c.target (s1:'a asm_state) (ms1:'state) ==>
      ?l ms2.
        (!k. evaluate c io (k + l) ms1 =
             evaluate c io k ms2) /\
        target_state_rel c.target
          (asm i (s1.pc + n2w (LENGTH (c.target.config.encode i))) s1) ms2 /\
        l <> 0
Proof
  rpt strip_tac
  \\ drule_all asm_step_IMP_evaluate_step_find_next
  \\ disch_then (qspec_then ‘io’ strip_assume_tac)
  \\ qexistsl_tac [‘l’,‘ms2’]
  \\ metis_tac[]
QED

(* basic properties *)

Theorem evaluate_add_clock:
   ∀mc_conf ffi k ms k1 r ms1 st1.
    evaluate mc_conf ffi k ms = (r,ms1,st1) /\ r <> TimeOut ==>
    evaluate mc_conf ffi (k + k1) ms = (r,ms1,st1)
Proof
  ho_match_mp_tac evaluate_ind >> srw_tac[][] >>
  qhdtm_x_assum`evaluate` mp_tac >>
  simp[Once evaluate_def] >>
  IF_CASES_TAC >> full_simp_tac(srw_ss())[] >>
  simp[Once evaluate_def,SimpR``$==>``] >>
  IF_CASES_TAC >> full_simp_tac(srw_ss())[apply_oracle_def] >- (
    IF_CASES_TAC >> full_simp_tac(srw_ss())[] >>
    IF_CASES_TAC >> full_simp_tac(srw_ss())[] >>
    first_x_assum(qspec_then`k1`mp_tac) >> simp[] ) >>
  IF_CASES_TAC >> full_simp_tac(srw_ss())[] >>
  IF_CASES_TAC >> fs[] \\
  rpt (TOP_CASE_TAC \\ fs[])
QED

Theorem evaluate_io_events_mono:
   ∀mc_conf ffi k ms.
     ffi.io_events ≼ (SND(SND(evaluate mc_conf ffi k ms))).io_events
Proof
  ho_match_mp_tac evaluate_ind >>
  rpt gen_tac >> strip_tac >>
  simp[Once evaluate_def] >>
  IF_CASES_TAC >> full_simp_tac(srw_ss())[] >>
  qabbrev_tac `pc_cond = (mc_conf.target.get_pc ms ∈ mem_addresses mc_conf ∧
                          (¬MEM (mc_conf.target.get_pc ms) mc_conf.ffi_entry_pcs))` >>
  IF_CASES_TAC >> fs[apply_oracle_def] >- (
  IF_CASES_TAC >> fs[] >>
  IF_CASES_TAC >> fs[] >>
  IF_CASES_TAC >> fs[] >>
  IF_CASES_TAC >> fs[] >>
  TOP_CASE_TAC >> fs[] >>
  IF_CASES_TAC >> fs[ELIM_UNCURRY] \\
  Cases_on `(mc_conf.mmio_info x)` \\
  PairCases_on `r` \\
  rpt (TOP_CASE_TAC >> fs[])) \\
  IF_CASES_TAC >> full_simp_tac(srw_ss())[] >>
  IF_CASES_TAC >> full_simp_tac(srw_ss())[ELIM_UNCURRY]
  >- (unabbrev_all_tac >> rpt (TOP_CASE_TAC >> fs[])) >>
  rpt (TOP_CASE_TAC >> fs[]) >>
  gvs[call_FFI_def,bool_case_eq] \\
  rpt (FULL_CASE_TAC >> gvs[]) >>
  irule IS_PREFIX_TRANS>>
  first_assum $ irule_at Any>>fs[IS_PREFIX_APPEND]
QED

Theorem evaluate_add_clock_io_events_mono:
   ∀mc_conf ffi k ms k'.
   k ≤ k' ⇒
   (SND(SND(evaluate mc_conf ffi k ms))).io_events ≼
   (SND(SND(evaluate mc_conf ffi k' ms))).io_events
Proof
  ho_match_mp_tac evaluate_ind >>
  rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  simp_tac(srw_ss())[Once evaluate_def] >>
  IF_CASES_TAC >> full_simp_tac(srw_ss())[]
  >- METIS_TAC[evaluate_io_events_mono] >>
  `k <= k' + 1` by decide_tac >>
  rpt (TOP_CASE_TAC >> fs[apply_oracle_def]) >>
  res_tac >>
  CONV_TAC (RAND_CONV (SIMP_CONV std_ss [Once evaluate_def])) >>
  fs [apply_oracle_def]
  >- (
    TOP_CASE_TAC >> fs[] >>
    METIS_TAC[evaluate_io_events_mono]
  ) >>
  namedCases_on `mc_conf.mmio_info x` ["r0 r1 r2 r3"] >>
  gvs[] >>
  rpt (TOP_CASE_TAC >> fs[])
QED

Theorem machine_sem_total:
   ∃b. machine_sem mc st ms b
Proof
  Cases_on`∃k t. FST (evaluate mc st k ms) = Halt t`
  >- (
    fs[]
    \\ qexists_tac`Terminate t (SND(SND(evaluate mc st k ms))).io_events`
    \\ simp[targetSemTheory.machine_sem_def]
    \\ Cases_on`evaluate mc st k ms`
    \\ qexists_tac`k` \\ fs[]
    \\ Cases_on`r` \\ fs[] )
  \\ Cases_on`∃k. FST (evaluate mc st k ms) = Error`
  >- ( qexists_tac`Fail` \\ simp[targetSemTheory.machine_sem_def] )
  \\ qexists_tac`Diverge (lprefix_lub$build_lprefix_lub (IMAGE (λk. fromList (SND(SND(evaluate mc st k ms))).io_events) UNIV))`
  \\ simp[targetSemTheory.machine_sem_def]
  \\ conj_tac
  >- (
    rw[]
    \\ Cases_on`evaluate mc st k ms`
    \\ fs[GSYM EXISTS_PROD]
    \\ metis_tac[targetSemTheory.machine_result_nchotomy, FST] )
  \\ irule build_lprefix_lub_thm
  \\ simp[IMAGE_COMPOSE, GSYM o_DEF]
  \\ irule prefix_chain_lprefix_chain
  \\ simp[prefix_chain_def, PULL_EXISTS]
  \\ qx_genl_tac[`k1`,`k2`]
  \\ metis_tac[LESS_EQ_CASES,evaluate_add_clock_io_events_mono]
QED

Theorem machine_sem_unique:
  machine_sem mc ffi ms b1 ∧ machine_sem mc ffi ms b2 ⇒ b1 = b2
Proof
  rw[DefnBase.one_line_ify NONE machine_sem_def] >>
  Cases_on `b1` >> gvs[] >> Cases_on `b2` >> gvs[]
  >- imp_res_tac unique_lprefix_lub
  >- (last_x_assum $ qspec_then `k` assume_tac >> gvs[])
  >- (last_x_assum $ qspec_then `k` assume_tac >> gvs[])
  >- (last_x_assum $ qspec_then `k` assume_tac >> gvs[])
  >- (
    Cases_on `k < k'` >> gvs[LESS_OR_EQ, NOT_LESS] >>
    imp_res_tac LESS_ADD >> gvs[] >> imp_res_tac evaluate_add_clock >> gvs[]
    )
  >- (
    qmatch_asmsub_abbrev_tac `FST ev = Error` >> PairCases_on `ev` >> gvs[] >>
    Cases_on `k < k'` >> gvs[LESS_OR_EQ, NOT_LESS] >>
    imp_res_tac LESS_ADD >> gvs[] >> imp_res_tac evaluate_add_clock >> gvs[]
    )
  >- (last_x_assum $ qspec_then `k` assume_tac >> gvs[])
  >- (
    qmatch_asmsub_abbrev_tac `FST ev = Error` >> PairCases_on `ev` >> gvs[] >>
    Cases_on `k < k'` >> gvs[LESS_OR_EQ, NOT_LESS] >>
    imp_res_tac LESS_ADD >> gvs[] >> imp_res_tac evaluate_add_clock >> gvs[]
    )
QED

Theorem machine_sem_sing:
  ∃b. machine_sem mc st ms = {b}
Proof
  qspecl_then [‘st’,‘ms’,‘mc’] strip_assume_tac (GEN_ALL machine_sem_total)
  \\ qexists_tac ‘b’
  \\ rw [EXTENSION, IN_DEF]
  \\ metis_tac [machine_sem_unique]
QED

Theorem read_ffi_bytearray_IMP_SUBSET_mem_addresses:
   (read_ffi_bytearray mc a l ms = SOME bytes) ==>
    all_words (mc.target.get_reg ms a) (LENGTH bytes) SUBSET
      mem_addresses mc
Proof
  fs [targetSemTheory.read_ffi_bytearray_def]
  \\ qspec_tac (`mc.target.get_reg ms a`,`x`)
  \\ qspec_tac (`(w2n (mc.target.get_reg ms l))`,`n`)
  \\ qspec_tac (`bytes`,`res`)
  \\ Induct_on `n` \\ fs [read_bytearray_def,all_words_def]
  \\ rw [] \\ fs[option_case_eq] \\ rveq \\ fs []
  \\ fs [all_words_def]
QED

Theorem encoder_correct_asm_step_target_state_rel:
   encoder_correct t ∧
   target_state_rel t s1 ms ∧
   asm_step t.config s1 i s2
   ⇒
   ∃n.
   target_state_rel t s2 (FUNPOW t.next n ms) ∧
   (∀j. j < n ⇒
     (∀pc. pc ∈ all_pcs (LENGTH (t.config.encode i)) s1.pc 0 ⇒
             (t.get_byte (FUNPOW t.next j ms) pc = t.get_byte ms pc)) ∧
     (t.get_pc (FUNPOW t.next j ms) ∈
       all_pcs (LENGTH (t.config.encode i)) s1.pc t.config.code_alignment) ∧
     (t.state_ok (FUNPOW t.next j ms))) ∧
   (∀j x. j ≤ n ∧ x ∉ s1.mem_domain ⇒ (t.get_byte (FUNPOW t.next j ms) x = t.get_byte ms x))
Proof
  rw[asmPropsTheory.encoder_correct_def]
  \\ first_x_assum drule
  \\ disch_then drule
  \\ strip_tac
  \\ first_x_assum(qspec_then`K I`mp_tac)
  \\ impl_tac >- ( EVAL_TAC \\ rw[] )
  \\ srw_tac[ETA_ss][]
  \\ imp_res_tac asmPropsTheory.asserts_IMP_FOLDR_COUNT_LIST
  \\ fs[FOLDR_FUNPOW, LENGTH_COUNT_LIST]
  \\ qexists_tac`SUC n`
  \\ simp[FUNPOW]
  \\ simp[GSYM FORALL_AND_THM]
  \\ gen_tac
  \\ Cases_on`j` \\ fs[]
  >- (
    fs[asmSemTheory.asm_step_def, asmPropsTheory.target_state_rel_def]
    \\ `t.config.encode i <> []`
    by ( fs[asmPropsTheory.target_ok_def, asmPropsTheory.enc_ok_def] )
    \\ Cases_on`t.config.encode i` \\ fs[bytes_in_memory_def]
    \\ fs[asmPropsTheory.all_pcs_thm]
    \\ qexists_tac`0` \\ fs[])
  \\ conj_tac
  >- (
    strip_tac
    \\ drule asmPropsTheory.asserts_IMP_FOLDR_COUNT_LIST_LESS
    \\ disch_then drule
    \\ simp[FOLDR_FUNPOW] )
  \\ ntac 2 strip_tac
  \\ drule asmPropsTheory.asserts2_every
  \\ strip_tac
  \\ qmatch_goalsub_rename_tac`SUC m`
  \\ qho_match_abbrev_tac`P ms (FUNPOW t.next (SUC m) ms)`
  \\ irule FUNPOW_refl_trans_chain
  \\ fs[ADD1,Abbr`P`]
  \\ simp[reflexive_def,transitive_def]
QED

Theorem encoder_correct_RTC_asm_step_target_state_rel:
   encoder_correct t ∧
   target_state_rel t s1 ms ∧
   RTC (λs1 s2. ∃i. asm_step t.config s1 i s2) s1 s2
   ⇒
   ∃n. target_state_rel t s2 (FUNPOW t.next n ms)
Proof
  strip_tac
  \\ first_assum(mp_then (Pat`RTC`) mp_tac (GEN_ALL RTC_lifts_invariants))
  \\ disch_then ho_match_mp_tac
  \\ reverse conj_tac
  >- ( qexists_tac`0` \\ rw[] )
  \\ rw[]
  \\ drule (GEN_ALL encoder_correct_asm_step_target_state_rel)
  \\ disch_then drule
  \\ disch_then drule
  \\ rw[GSYM FUNPOW_ADD]
  \\ asm_exists_tac \\ rw[]
QED

(* -- interface lemmas for the interference contracts -- *)

Theorem ffi_interfer_ok_post_ffi_asm:
  ffi_interfer_ok pc mc_conf ∧
  index < LENGTH mc_conf.ffi_names ∧
  mmio_pcs_min_index mc_conf.ffi_names = SOME i ∧
  index < i ∧
  mc_conf.prog_addresses ∪ malloc_bytes mst = t1.mem_domain ∧
  malloc_domain mst ⊆ mc_conf.malloc_arena ∧
  read_ffi_bytearrays (mc_conf with malloc_state := mst) ms2 =
    (SOME bytes, SOME bytes2) ∧
  LENGTH new_bytes = LENGTH bytes2 ∧
  (EL index mc_conf.ffi_names = ExtCall «» ⇒ new_bytes = bytes2) ∧
  target_state_rel mc_conf.target
    (t1 with pc := -n2w ((5 + index) * ffi_offset) + pc) ms2 ∧
  aligned mc_conf.target.config.code_alignment
    (t1.regs (case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n))
  ⇒
  target_state_rel mc_conf.target
    (post_ffi_asm mc_conf t1 new_bytes
       (mc_conf.ffi_interfer k (index,new_bytes,ms2)))
    (mc_conf.ffi_interfer k (index,new_bytes,ms2))
Proof
  rw[ffi_interfer_ok_def]
  \\ first_x_assum (qspecl_then
       [‘ms2’,‘k’,‘index’,‘new_bytes’,‘t1’,‘bytes’,‘bytes2’,‘i’,‘mst’] mp_tac)
  \\ simp[]
  \\ strip_tac
  \\ gvs[target_state_rel_def, post_ffi_asm_def]
  \\ rw[] \\ gvs[]
QED

Theorem install_interfer_ok_post_install_asm:
  install_interfer_ok pc cbspace mc_conf ∧
  mc_conf.prog_addresses ∪ malloc_bytes mst = t1.mem_domain ∧
  read_ffi_bytearray (mc_conf with malloc_state := mst)
    mc_conf.ptr_reg mc_conf.len_reg ms2 = SOME bytes ∧
  LENGTH bytes ≤ cbspace ∧
  target_state_rel mc_conf.target
    (t1 with pc := -n2w (2 * ffi_offset) + pc) ms2 ∧
  aligned mc_conf.target.config.code_alignment
    (t1.regs (case mc_conf.target.config.link_reg of NONE => 0 | SOME n => n))
  ⇒
  target_state_rel mc_conf.target
    (post_install_asm mc_conf t1 bytes (mc_conf.install_interfer k (bytes,ms2)))
    (mc_conf.install_interfer k (bytes,ms2))
Proof
  rw[install_interfer_ok_def]
  \\ first_x_assum (qspecl_then [‘ms2’,‘t1’,‘k’,‘bytes’,‘mst’] mp_tac)
  \\ simp[]
  \\ strip_tac
  \\ gvs[target_state_rel_def, post_install_asm_def, post_ffi_asm_def]
  \\ rw[] \\ gvs[APPLY_UPDATE_THM]
  \\ first_x_assum (qspec_then ‘i’ mp_tac)
  \\ Cases_on ‘i = mc_conf.ptr_reg’ \\ gvs[]
  \\ Cases_on ‘MEM i mc_conf.callee_saved_regs’ \\ gvs[]
QED


Theorem good_init_state_DISJOINT_arena:
  good_init_state mc ms bytes cbspace t m dm sdm ⇒
  mc.malloc_state = ∅ ∧ DISJOINT (dm ∩ byte_aligned) mc.malloc_arena
Proof
  strip_tac
  \\ fs[targetSemTheory.good_init_state_def,
        targetSemTheory.target_configured_def]
  \\ rw[IN_DISJOINT] \\ CCONTR_TAC \\ fs[]
  \\ `byte_align x = x` by
       fs[IN_DEF, alignmentTheory.byte_aligned_def,
          alignmentTheory.byte_align_def, alignmentTheory.aligned_def]
  \\ `x ∈ mc.prog_addresses` by metis_tac[SUBSET_DEF]
  \\ metis_tac[]
QED
