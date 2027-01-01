(*
  cv-compute-specific versions of lab_to_target and later passes
  where asm_conf is lifted out. Used for in-logic evaluation by cv_translator.
*)
Theory backend_asm
Ancestors
  backend lab_to_target backend_enc_dec backend_passes
  ml_prog
Libs
  preamble


(*----------------------------------------------------------------*
    Adjustments to lab_to_target: the assembler for the asm instance,
    with the encoders of asm_assembler taken from asm_conf
 *----------------------------------------------------------------*)

(* recursive versions of EVERY instances, for the cv translator *)
Definition asm_asms_ok_def:
  asm_asms_ok (c:asm_config) [] = T ∧
  asm_asms_ok c (a::as) = (asm_ok a c ∧ asm_asms_ok c as)
End

Definition labs_defined_def:
  labs_defined labs [] = T ∧
  labs_defined labs (l::ls) = (lab_defined l labs ∧ labs_defined labs ls)
End

Definition fresh_names_def:
  fresh_names (init_labs : num |-> 'a) [] = T ∧
  fresh_names init_labs (k::ks) =
    case FLOOKUP init_labs k of
    | NONE => fresh_names init_labs ks
    | SOME _ => F
End

Theorem asm_asms_ok_thm[local]:
  ∀as. EVERY (λa. asm_ok a c) as = asm_asms_ok c as
Proof
  Induct \\ simp [asm_asms_ok_def]
QED

Theorem labs_defined_thm[local]:
  ∀ls. EVERY (λl. lab_defined l labs) ls = labs_defined labs ls
Proof
  Induct \\ simp [labs_defined_def]
QED

Theorem fresh_names_thm[local]:
  ∀ks. EVERY (λk. FLOOKUP init_labs k = NONE) ks = fresh_names init_labs ks
Proof
  Induct \\ simp [fresh_names_def] \\ gen_tac \\ CASE_TAC \\ simp []
QED

Definition asm_enc_code_def:
  asm_enc_code (c:asm_config) (Asms as) = enc_asms c as ∧
  asm_enc_code c (IEnc i offs) = c.encode (Inst i) ∧
  asm_enc_code c (CEnc ((cmp,r,ri):asm_cond) off) =
    c.encode (JumpCmp cmp r ri off)
End

Definition asm_code_ok_def:
  asm_code_ok (c:asm_config) (Asms as) = asm_asms_ok c as ∧
  asm_code_ok c (IEnc i offs) = T ∧
  asm_code_ok c (CEnc ((cmp,r,ri):asm_cond) off) =
    asm_ok (JumpCmp cmp r ri off) c
End

Definition asm_upd_bytes_def:
  asm_upd_bytes c nop a1 a bs =
    if a1 = a then bs else
      let new = asm_enc_code c a1 in
        if LENGTH new ≤ LENGTH bs then pad_nops nop (LENGTH bs) new else new
End

Definition asm_upd_instrs_def:
  asm_upd_instrs c nop ffis labs pos [] = ([], pos, F) ∧
  asm_upd_instrs c nop ffis labs pos ((i,a,bs)::xs) =
    let a1 = instr_code c ffis labs pos (LENGTH bs) [] i in
    let bs1 = asm_upd_bytes c nop a1 a bs in
    let (xs1,pos1,ch1) =
      asm_upd_instrs c nop ffis labs (pos + LENGTH bs1) xs in
      ((i,a1,bs1)::xs1, pos1, ch1 ∨ LENGTH bs1 ≠ LENGTH bs)
End

Definition asm_upd_blocks_def:
  asm_upd_blocks c nop ffis labs pos [] = ([], pos, F) ∧
  asm_upd_blocks c nop ffis labs pos (ABlock lo xs (t,ta,tb,pl) cs :: bs) =
    let (xs1,pos1,ch1) = asm_upd_instrs c nop ffis labs pos xs in
    let ta1 = term_code labs pos1 t in
    let tb1 = asm_upd_bytes c nop ta1 ta tb in
    let (bs1,pos2,ch2) =
      asm_upd_blocks c nop ffis labs (pos1 + LENGTH tb1 + LENGTH (FLAT pl))
        bs in
      (ABlock lo xs1 (t,ta1,tb1,pl) cs :: bs1, pos2,
       ch1 ∨ ch2 ∨ LENGTH tb1 ≠ LENGTH tb)
End

Definition asm_upd_secs_def:
  asm_upd_secs c nop ffis labs pos [] = ([], F) ∧
  asm_upd_secs c nop ffis labs pos (ASec k pad bs md :: rest) =
    let pad1 = sec_pad nop pos in
    let (bs1,pos1,ch1) =
      asm_upd_blocks c nop ffis labs (pos + LENGTH pad1) bs in
    let (rest1,ch2) = asm_upd_secs c nop ffis labs pos1 rest in
      (ASec k pad1 bs1 md :: rest1, ch1 ∨ ch2 ∨ LENGTH pad1 ≠ LENGTH pad)
End

Definition asm_remove_labels_loop_def:
  asm_remove_labels_loop clock c nop ffis pos init_labs aprog =
    let labs = compute_labels pos aprog init_labs in
    let (aprog1,changed) = asm_upd_secs c nop ffis labs pos aprog in
      if ¬changed then SOME (aprog1, labs)
      else if clock = 0:num then NONE
      else asm_remove_labels_loop (clock - 1) c nop ffis pos init_labs aprog1
End

(* the asm instance has no literals *)
Definition asm_code_lits_ok_def:
  asm_code_lits_ok a = NULL (icode_offs a)
End

Definition asm_instrs_ok_def:
  asm_instrs_ok c ffis labs pos [] = (pos, T) ∧
  asm_instrs_ok c ffis labs pos ((i,a,bs)::xs) =
    let ok = (instr_code c ffis labs pos (LENGTH bs) (icode_offs a) i = a ∧
              asm_code_ok c a ∧ asm_code_lits_ok a ∧
              labs_defined labs (instr_lab i)) in
    let (pos1,ok1) = asm_instrs_ok c ffis labs (pos + LENGTH bs) xs in
      (pos1, ok ∧ ok1)
End

Definition asm_blocks_ok_def:
  asm_blocks_ok c ffis labs pos [] = (pos, T) ∧
  asm_blocks_ok c ffis labs pos (ABlock lo xs (t,ta,tb,pl) cs :: bs) =
    let (pos1,ok1) = asm_instrs_ok c ffis labs pos xs in
    let ok2 = (term_code labs pos1 t = ta ∧
               asm_code_ok c ta ∧
               labs_defined labs (term_lab t) ∧
               pool_ok c t pl) in
    let (pos2,ok3) =
      asm_blocks_ok c ffis labs (pos1 + LENGTH tb + LENGTH (FLAT pl)) bs in
      (pos2, ok1 ∧ ok2 ∧ ok3)
End

Definition asm_secs_ok_def:
  asm_secs_ok c ffis labs pos [] = T ∧
  asm_secs_ok c ffis labs pos (ASec k pad bs md :: rest) =
    let (pos1,ok) = asm_blocks_ok c ffis labs (pos + LENGTH pad) bs in
      ok ∧ EVEN (lab_pos (Lab k 0) labs) ∧
      ALL_DISTINCT (block_labels bs) ∧
      asm_secs_ok c ffis labs pos1 rest
End

Definition asm_check_aprog_def:
  asm_check_aprog c ffis pos init_labs labs aprog ⇔
    let names = MAP asec_num aprog in
      compute_labels pos aprog init_labs = labs ∧
      asm_secs_ok c ffis labs pos aprog ∧
      first_sec_ok labs pos aprog ∧
      ALL_DISTINCT names ∧
      fresh_names init_labs names
End

Definition asm_first_bad_sec_def:
  asm_first_bad_sec c ffis labs pos [] = NONE ∧
  asm_first_bad_sec c ffis labs pos (ASec k pad bs (Metadata name _) :: rest) =
    let (pos1,ok) = asm_blocks_ok c ffis labs (pos + LENGTH pad) bs in
      if ok ∧ EVEN (lab_pos (Lab k 0) labs) ∧ ALL_DISTINCT (block_labels bs)
      then asm_first_bad_sec c ffis labs pos1 rest
      else SOME name
End

(* without literals, every pool is empty *)
Definition asm_init_blocks_def:
  asm_init_blocks [] = [] ∧
  asm_init_blocks (Block lo xs t cs :: bs) =
    ABlock lo (init_instrs xs) (t,Asms [],[],[]) cs :: asm_init_blocks bs
End

Definition asm_init_sec_def:
  asm_init_sec (Section k bs md) = ASec k [] (asm_init_blocks bs) md
End

Definition asm_remove_labels_def:
  asm_remove_labels init_clock (c:asm_config) pos init_labs ffis
                    (prog:labLang$prog) =
    let nop = c.encode (Inst Skip) in
    case asm_remove_labels_loop init_clock c nop ffis pos init_labs
           (MAP asm_init_sec prog) of
    | NONE => NONE
    | SOME (aprog,labs) =>
        if asm_check_aprog c ffis pos init_labs labs aprog then
          SOME (aprog, labs)
        else NONE
End

Definition lab_to_target_def:
  lab_to_target asm_conf c (prog:labLang$prog) =
    let current_ffis = find_ffi_names prog [] in
    let (ffis,ffis_ok) =
        (case c.ffi_names of
         | SOME ffis => (ffis, list_subset current_ffis ffis)
         | _ => (current_ffis,T))
    in
    if ffis_ok then
      case asm_remove_labels c.init_clock asm_conf c.pos c.labels ffis prog of
      | SOME (aprog,labs) =>
          let nop = asm_conf.encode (Inst Skip) in
          let bytes = append (if EVEN (prog_length aprog) then prog_bytes aprog
                              else Append (prog_bytes aprog) (List nop)) in
          if ¬EVEN (LENGTH bytes) then NONE else
          let (new_ffis,shmem_infos) = get_shmem_info aprog c.pos in
          SOME (bytes,
                c with <| labels := entry_labels labs;
                          pos := LENGTH bytes + c.pos;
                          sec_pos_len := get_symbols c.pos aprog;
                          ffi_names := SOME (ffis ++ new_ffis);
                          shmem_extra := shmem_infos |>)
      | NONE => NONE
    else NONE
End

Theorem asm_enc_code_eq[local]:
  ∀a. enc_code c (asm_assembler c) a = asm_enc_code c a
Proof
  Cases
  >- simp [enc_code_def,asm_enc_code_def]
  >- simp [enc_code_def,asm_enc_code_def,asm_assembler_def]
  \\ rename1 ‘CEnc j off’ \\ PairCases_on ‘j’
  \\ simp [enc_code_def,asm_enc_code_def,asm_assembler_def]
QED

Theorem asm_code_ok_eq[local]:
  ∀a. code_ok c (asm_assembler c) a = asm_code_ok c a
Proof
  Cases
  >- simp [code_ok_def,asm_code_ok_def,asm_asms_ok_thm]
  >- simp [code_ok_def,asm_code_ok_def,asm_assembler_def]
  \\ rename1 ‘CEnc j off’ \\ PairCases_on ‘j’
  \\ simp [code_ok_def,asm_code_ok_def,asm_assembler_def]
QED

Theorem asm_code_lits_ok_eq[local]:
  ∀a. code_lits_ok (asm_assembler c) lits pos a = asm_code_lits_ok a
Proof
  Cases \\ simp [code_lits_ok_def,asm_code_lits_ok_def,icode_offs_def,
                 asm_assembler_def]
  \\ rename1 ‘lits_at _ _ offs’ \\ Cases_on ‘offs’ \\ simp [lits_at_def]
QED

Theorem asm_lit_offsets[local]:
  lit_offsets (asm_assembler c) pos lps i = ([],lps)
Proof
  Cases_on ‘i’ \\ simp [lit_offsets_def,asm_assembler_def]
QED

Theorem asm_upd_bytes_eq[local]:
  upd_bytes c (asm_assembler c) nop a1 a bs = asm_upd_bytes c nop a1 a bs
Proof
  simp [upd_bytes_def,asm_upd_bytes_def,asm_enc_code_eq]
QED

Theorem asm_upd_instrs_eq[local]:
  ∀xs pos.
    upd_instrs c (asm_assembler c) nop ffis labs lps pos xs =
    (λ(xs1,pos1,ch). (xs1,lps,pos1,ch))
      (asm_upd_instrs c nop ffis labs pos xs)
Proof
  Induct \\ simp [upd_instrs_def,asm_upd_instrs_def]
  \\ PairCases
  \\ simp [upd_instrs_def,asm_upd_instrs_def,asm_upd_bytes_eq,
           asm_lit_offsets]
  \\ gen_tac \\ qmatch_goalsub_abbrev_tac ‘asm_upd_instrs _ _ _ _ p1 xs’
  \\ ‘∃a b d. asm_upd_instrs c nop ffis labs p1 xs = (a,b,d)’
       by metis_tac [pairTheory.PAIR]
  \\ simp []
QED

Theorem asm_upd_blocks_eq[local]:
  ∀bs pos lps.
    upd_blocks c (asm_assembler c) nop ffis labs lps pos bs =
    (λ(bs1,pos1,ch). (bs1,lps,pos1,ch))
      (asm_upd_blocks c nop ffis labs pos bs)
Proof
  Induct \\ simp [upd_blocks_def,asm_upd_blocks_def]
  \\ Cases \\ rename1 ‘ABlock lo xs tt’ \\ PairCases_on ‘tt’
  \\ simp [upd_blocks_def,asm_upd_blocks_def,asm_upd_bytes_eq,
           asm_upd_instrs_eq]
  \\ rpt gen_tac
  \\ ‘∃a b d. asm_upd_instrs c nop ffis labs pos xs = (a,b,d)’
       by metis_tac [pairTheory.PAIR]
  \\ simp []
  \\ qmatch_goalsub_abbrev_tac ‘asm_upd_blocks _ _ _ _ p1 bs’
  \\ ‘∃e f g. asm_upd_blocks c nop ffis labs p1 bs = (e,f,g)’
       by metis_tac [pairTheory.PAIR]
  \\ simp []
QED

Theorem asm_upd_secs_eq[local]:
  ∀ss pos lps.
    upd_secs c (asm_assembler c) nop ffis labs lps pos ss =
    asm_upd_secs c nop ffis labs pos ss
Proof
  Induct \\ simp [upd_secs_def,asm_upd_secs_def]
  \\ Cases \\ simp [upd_secs_def,asm_upd_secs_def,asm_upd_blocks_eq]
  \\ rpt gen_tac
  \\ qmatch_goalsub_abbrev_tac ‘asm_upd_blocks _ _ _ _ p1 l0’
  \\ ‘∃a b d. asm_upd_blocks c nop ffis labs p1 l0 = (a,b,d)’
       by metis_tac [pairTheory.PAIR]
  \\ simp []
QED

Theorem asm_remove_labels_loop_eq[local]:
  ∀clock aprog.
    remove_labels_loop clock c (asm_assembler c) nop ffis pos init_labs aprog =
    asm_remove_labels_loop clock c nop ffis pos init_labs aprog
Proof
  Induct
  \\ ONCE_REWRITE_TAC [remove_labels_loop_def,asm_remove_labels_loop_def]
  \\ simp [asm_upd_secs_eq]
QED

Theorem asm_instrs_ok_eq[local]:
  ∀xs pos.
    instrs_ok c (asm_assembler c) ffis labs lits pos xs =
    asm_instrs_ok c ffis labs pos xs
Proof
  Induct \\ simp [instrs_ok_def,asm_instrs_ok_def]
  \\ PairCases
  \\ simp [instrs_ok_def,asm_instrs_ok_def,asm_code_ok_eq,
           asm_code_lits_ok_eq,labs_defined_thm]
QED

Theorem asm_blocks_ok_eq[local]:
  ∀bs pos.
    blocks_ok c (asm_assembler c) ffis labs lits pos bs =
    asm_blocks_ok c ffis labs pos bs
Proof
  Induct \\ simp [blocks_ok_def,asm_blocks_ok_def]
  \\ Cases \\ rename1 ‘ABlock lo xs tt’ \\ PairCases_on ‘tt’
  \\ simp [blocks_ok_def,asm_blocks_ok_def,asm_code_ok_eq,asm_instrs_ok_eq,
           labs_defined_thm]
QED

Theorem asm_secs_ok_eq[local]:
  ∀ss pos.
    secs_ok c (asm_assembler c) ffis labs lits pos ss =
    asm_secs_ok c ffis labs pos ss
Proof
  Induct \\ simp [secs_ok_def,asm_secs_ok_def]
  \\ Cases \\ simp [secs_ok_def,asm_secs_ok_def,asm_blocks_ok_eq]
QED

Theorem asm_instrs_lits[local]:
  ∀xs. instrs_lits (asm_assembler c) xs = []
Proof
  Induct \\ simp [instrs_lits_def]
  \\ Cases \\ simp [instrs_lits_def,asm_assembler_def]
QED

Theorem asm_init_sec_eq[local]:
  init_sec (asm_assembler c) = asm_init_sec
Proof
  simp [FUN_EQ_THM] \\ Cases
  \\ simp [init_sec_def,asm_init_sec_def]
  \\ rename1 ‘init_blocks _ _ bs’
  \\ Induct_on ‘bs’ \\ simp [init_blocks_def,asm_init_blocks_def]
  \\ Cases \\ simp [init_blocks_def,asm_init_blocks_def,asm_instrs_lits]
  \\ rw []
QED

(* remove_labels for the asm instance, with the asm-specific
   initialisation and check; used by the bootstrap translation *)
Theorem remove_labels_asm:
  remove_labels init_clock c (asm_assembler c) pos init_labs ffis prog =
    let nop = c.encode (Inst Skip) in
    case remove_labels_loop init_clock c (asm_assembler c) nop ffis pos
           init_labs (MAP asm_init_sec prog) of
    | NONE => NONE
    | SOME (aprog,labs) =>
        if asm_check_aprog c ffis pos init_labs labs aprog then
          SOME (aprog, labs)
        else NONE
Proof
  simp [remove_labels_def,check_aprog_def,asm_check_aprog_def,
        asm_secs_ok_eq,fresh_names_thm,asm_init_sec_eq]
QED

Theorem asm_first_bad_sec_eq[local]:
  ∀ss pos.
    first_bad_sec c (asm_assembler c) ffis labs lits pos ss =
    asm_first_bad_sec c ffis labs pos ss
Proof
  Induct \\ simp [first_bad_sec_def,asm_first_bad_sec_def]
  \\ Cases \\ rename1 ‘ASec k pad bs md’ \\ Cases_on ‘md’
  \\ simp [first_bad_sec_def,asm_first_bad_sec_def,asm_blocks_ok_eq]
QED

(* assemble_error for the asm instance; used by the bootstrap translation *)
Theorem assemble_error_asm:
  assemble_error (asm_assembler c) c lc prog =
    let current_ffis = find_ffi_names prog [] in
    let ffis = (case lc.ffi_names of SOME ffis => ffis | NONE => current_ffis) in
    let missing = first_missing_ffi ffis current_ffis in
    if IS_SOME missing then assemble_error_msg missing NONE else
      let nop = c.encode (Inst Skip) in
      case remove_labels_loop lc.init_clock c (asm_assembler c) nop ffis lc.pos
             lc.labels (MAP asm_init_sec prog) of
      | NONE => assemble_error_msg NONE NONE
      | SOME (aprog,labs) =>
          assemble_error_msg NONE
            (SOME (asm_check_aprog c ffis lc.pos lc.labels labs aprog,
                   asm_first_bad_sec c ffis labs lc.pos aprog))
Proof
  simp [assemble_error_def,check_aprog_def,asm_check_aprog_def,
        asm_secs_ok_eq,fresh_names_thm,asm_init_sec_eq,asm_first_bad_sec_eq]
QED

Theorem lab_to_target_eq[local]:
  lab_to_target$compile asm_conf c prog = lab_to_target asm_conf c prog
Proof
  simp [lab_to_targetTheory.compile_def,compile_lab_def,assemble_def,
        lab_to_target_def,remove_labels_def,asm_remove_labels_def,
        check_aprog_def,asm_check_aprog_def,asm_remove_labels_loop_eq,
        asm_secs_ok_eq,fresh_names_thm,asm_init_sec_eq]
QED

(* assemble_error for the asm instance, in terms of the functions above *)
Definition asm_assemble_error_def:
  asm_assemble_error c lc prog =
    let current_ffis = find_ffi_names prog [] in
    let ffis = (case lc.ffi_names of SOME ffis => ffis | NONE => current_ffis) in
    let missing = first_missing_ffi ffis current_ffis in
    if IS_SOME missing then assemble_error_msg missing NONE else
      let nop = c.encode (Inst Skip) in
      case asm_remove_labels_loop lc.init_clock c nop ffis lc.pos lc.labels
             (MAP asm_init_sec prog) of
      | NONE => assemble_error_msg NONE NONE
      | SOME (aprog,labs) =>
          assemble_error_msg NONE
            (SOME (asm_check_aprog c ffis lc.pos lc.labels labs aprog,
                   asm_first_bad_sec c ffis labs lc.pos aprog))
End

Theorem asm_assemble_error_eq[local]:
  assemble_error (asm_assembler c) c lc prog = asm_assemble_error c lc prog
Proof
  simp [assemble_error_asm,asm_assemble_error_def,asm_remove_labels_loop_eq]
QED

Definition attach_bitmaps_def:
  attach_bitmaps (c:config) (data:num list) (SOME (code_bytes:word8 list,c')) =
    (let ffi_names = ffinames_to_string_list (the [] c'.ffi_names) in
     let syms = c'.sec_pos_len
     in
       SOME (code_bytes, LENGTH code_bytes,
             data, LENGTH data,
             ffi_names, LENGTH c'.shmem_extra,
             syms, encode_backend_config $ c with
               <| lab_conf := c'; symbols := syms |>)) ∧
  attach_bitmaps c bm NONE = NONE
End

Definition from_lab_def:
  from_lab (asm_conf :asm_config) (c:config) p bm =
    case attach_bitmaps c bm (lab_to_target asm_conf c.lab_conf p) of
    | NONE => INL (asm_assemble_error asm_conf c.lab_conf p)
    | SOME r => INR r
End

(*----------------------------------------------------------------*
    Remaining middle passes
 *----------------------------------------------------------------*)

Definition from_stack_def:
  from_stack (asm_conf :asm_config) (c :config) p (bm:num list) =
    let p = stack_to_lab$compile
      (arch_wordsize asm_conf.ISA) c.stack_conf c.data_conf
      (&(2 * max_heap_limit (isa_bits asm_conf) c.data_conf - 1))
      (asm_conf.reg_count - (LENGTH asm_conf.avoid_regs +3))
      (asm_conf.addr_offset) p in
    from_lab asm_conf c p bm
End

Definition from_word_def:
  from_word (asm_conf :asm_config) (c :config) p =
    let (bm,c',fs,p) = word_to_stack$compile asm_conf c.stack_conf.perf_calls p in
    let c = c with word_conf := c' in
      from_stack asm_conf c p bm
End

Definition word_alloc_inlogic_def:
  word_alloc_inlogic c prog col_opt =
    let tree = get_clash_tree (isa_bits c) prog [] in
    let forced = get_forced c prog [] in
      oracle_colour_ok (c.reg_count − (5 + LENGTH c.avoid_regs))
                       col_opt tree prog forced
End

Definition each_inlogic_def:
  each_inlogic asm_conf [] = SOME [] ∧
  each_inlogic asm_conf (((name_num,arg_count,prog,md),col_opt)::rest) =
   let prog = compile_exp (isa_bits asm_conf) prog;
       maxv = max_var (isa_bits asm_conf) prog + 1;
       inst_prog = inst_select (isa_bits asm_conf) asm_conf maxv prog;
       ssa_prog = full_ssa_cc_trans (isa_bits asm_conf) arg_count inst_prog;
       rm_ssa_prog = remove_dead_prog (isa_bits asm_conf) ssa_prog;
       cse_prog = word_common_subexp_elim rm_ssa_prog;
       cp_prog = copy_prop cse_prog;
       two_prog = three_to_two_reg_prog asm_conf.two_reg_arith cp_prog;
       unreach_prog = remove_unreach two_prog;
       rm_prog = remove_dead_prog (isa_bits asm_conf) unreach_prog;
   in
     case word_alloc_inlogic asm_conf rm_prog col_opt
     of NONE => NONE
      | SOME reg_prog =>
        case each_inlogic asm_conf rest of
          NONE => NONE
        | SOME progs => SOME ((name_num,arg_count,remove_must_terminate reg_prog,md) :: progs)
End

Definition word_to_word_inlogic_def:
  word_to_word_inlogic asm_conf word_conf progs =
    let (n_oracles,col) = next_n_oracle (LENGTH progs) word_conf.col_oracle in
    let progs = ZIP (progs,n_oracles) in
      case each_inlogic asm_conf progs of
      | NONE => NONE
      | SOME res => SOME (col,res)
End

Definition from_word_0_def:
  from_word_0 (asm_conf :asm_config) (c,p) =
    case word_to_word_inlogic asm_conf c.word_to_word_conf p of
    | NONE => INL «internal error: the register allocation oracle was rejected»
    | SOME (col,prog) =>
        let c = c with word_to_word_conf updated_by
                  (λc. c with col_oracle := col) in
          from_word asm_conf c prog
End

(*----------------------------------------------------------------*
   End-to-end compiler
 *----------------------------------------------------------------*)

Definition compile_cake_def:
  compile_cake (asm_conf :asm_config) (c :config) p =
    if ml_prog$prog_syntax_ok p then
      let (c,p) = to_data c p in
      let dc = (c.data_conf with
                  <| has_fp_ops := (1 < asm_conf.fp_reg_count);
                     has_fp_tern := (asm_conf.ISA = ARMv7 /\
                                     2 < asm_conf.fp_reg_count) |>) in
      let (p,err) = compile_parts dc p in
        case err of
        | SOME msg => INL msg
        | NONE => from_word_0 asm_conf (c, stubs_md dc ++ p)
    else INL «the program does not satisfy prog_syntax_ok»
End

(*----------------------------------------------------------------*
   Correspondence proofs
 *----------------------------------------------------------------*)

Theorem from_lab_thm[local]:
  from_lab asm_conf c p bm =
  INR (bytes,bytes_len,bm1,bm1_len,ffi_names,shmem_len,syms,conf_str) ⇒
  ∃c1.
    backend$from_lab asm_conf c p bm = INR (bytes,bm1,c1) ∧
    ffi_names = ffinames_to_string_list (the [] c1.lab_conf.ffi_names) ∧
    syms = c1.symbols ∧
    LENGTH bytes = bytes_len ∧
    LENGTH bm1 = bm1_len ∧
    LENGTH c1.lab_conf.shmem_extra = shmem_len ∧
    conf_str = encode_backend_config c1
Proof
  gvs [from_lab_def,backendTheory.from_lab_def,lab_to_target_eq]
  \\ gvs [attach_bitmaps_def |> DefnBase.one_line_ify NONE, AllCaseEqs()] \\ rw []
  \\ gvs [backendTheory.attach_bitmaps_def]
QED

Theorem from_stack_thm[local]:
  from_stack asm_conf c p bm =
  INR (bytes,bytes_len,bm1,bm1_len,ffi_names,shmem_len,syms,conf_str) ⇒
  ∃c1.
    backend$from_stack asm_conf c p bm = INR (bytes,bm1,c1) ∧
    ffi_names = ffinames_to_string_list (the [] c1.lab_conf.ffi_names) ∧
    syms = c1.symbols ∧
    LENGTH bytes = bytes_len ∧
    LENGTH bm1 = bm1_len ∧
    LENGTH c1.lab_conf.shmem_extra = shmem_len ∧
    conf_str = encode_backend_config c1
Proof
  gvs [from_stack_def,backendTheory.from_stack_def] \\ rw []
  \\ drule from_lab_thm \\ strip_tac \\ gvs []
QED

Theorem word_to_word_inlogic_thm[local]:
  word_to_word_inlogic asm_conf c.word_to_word_conf p = SOME (col,prog) ⇒
  compile c.word_to_word_conf asm_conf p = (col,prog)
Proof
  gvs [word_to_word_inlogic_def,word_to_wordTheory.compile_def]
  \\ pairarg_tac \\ gvs [AllCaseEqs()] \\ rw []
  \\ last_x_assum kall_tac
  \\ pop_assum mp_tac
  \\ qspec_tac (‘ZIP (p,n_oracles)’,‘xs’)
  \\ qid_spec_tac ‘prog’
  \\ Induct_on ‘xs’
  \\ gvs [each_inlogic_def]
  \\ PairCases
  \\ gvs [each_inlogic_def,AllCaseEqs(),word_alloc_inlogic_def]
  \\ rpt strip_tac \\ gvs []
  \\ gvs [word_to_wordTheory.full_compile_single_def]
  \\ gvs [word_to_wordTheory.compile_single_def]
  \\ rw [] \\ gvs [word_allocTheory.word_alloc_def]
QED

Theorem from_word_0_thm[local]:
  from_word_0 asm_conf (c,p) =
  INR (bytes,bytes_len,bm1,bm1_len,ffi_names,shmem_len,syms,conf_str) ⇒
  ∃c1.
    backend$from_word_0 asm_conf c p = INR (bytes,bm1,c1) ∧
    ffi_names = ffinames_to_string_list (the [] c1.lab_conf.ffi_names) ∧
    syms = c1.symbols ∧
    LENGTH bytes = bytes_len ∧
    LENGTH bm1 = bm1_len ∧
    LENGTH c1.lab_conf.shmem_extra = shmem_len ∧
    conf_str = encode_backend_config c1
Proof
  gvs [from_word_0_def,from_word_def,AllCaseEqs()] \\ strip_tac \\ gvs []
  \\ gvs [backendTheory.from_word_0_def,backendTheory.from_word_def]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ imp_res_tac word_to_word_inlogic_thm \\ gvs []
  \\ drule from_stack_thm
  \\ strip_tac
  \\ pop_assum $ irule_at Any
  \\ gvs []
QED

Theorem compile_cake_thm:
  ∀asm_conf:asm_config.
    compile_cake asm_conf c p =
    INR (bytes,bytes_len,bm,bm_len,ffi_names,shmem_len,syms,conf_str) ⇒
    ∃c1.
      backend$compile asm_conf c p = INR (bytes,bm,c1) ∧
      ffi_names = ffinames_to_string_list (the [] c1.lab_conf.ffi_names) ∧
      syms = c1.symbols ∧
      LENGTH bytes = bytes_len ∧
      LENGTH bm = bm_len ∧
      LENGTH c1.lab_conf.shmem_extra = shmem_len ∧
      ml_prog$prog_syntax_ok p ∧
      conf_str = encode_backend_config c1
Proof
  rw [compile_cake_def]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ gvs [AllCaseEqs()]
  \\ drule from_word_0_thm \\ strip_tac
  \\ pop_assum $ irule_at Any
  \\ last_x_assum kall_tac
  \\ gvs [backendTheory.compile_oracle_word_0,backendTheory.data_to_word_err_def,
          backendTheory.to_word_0_def,data_to_wordTheory.compile_0_def,
          GSYM data_to_wordTheory.FST_compile_parts]
QED

(*----------------------------------------------------------------*
   Explorer for in-logic evaluation of it
 *----------------------------------------------------------------*)

Definition to_word_all_def:
  to_word_all asm_conf (c:config) p =
    let (ps,c,p) = to_data_all c p in
    let data_conf = c.data_conf in
    let word_conf = c.word_to_word_conf in
    let data_conf =
            data_conf with
            <|has_fp_ops := (1 < asm_conf.fp_reg_count);
              has_fp_tern :=
                (asm_conf.ISA = ARMv7 ∧ 2 < asm_conf.fp_reg_count)|> in
    let p = stubs_md data_conf ++ MAP (compile_part data_conf) p in
    let ps = ps ++ [(«after data_to_word»,Word p)] in
    let (p,ps) = word_internal_all asm_conf ps p in
    let reg_count = asm_conf.reg_count − (5 + LENGTH asm_conf.avoid_regs) in
    let alg = word_conf.reg_alg in
    let (n_oracles,col) = next_n_oracle (LENGTH p) word_conf.col_oracle in
    let p = MAP (λ((name_num,arg_count,prog,md),col_opt).
              ((name_num,arg_count,
               remove_must_terminate
                 (case word_alloc_inlogic asm_conf prog col_opt of
                  | NONE => FFI «reg alloc fail» 0 0 0 0 (FEMPTY,FEMPTY)
                  | SOME x => x),md))) (ZIP (p,n_oracles)) in
    let ps = ps ++ [(«after word_alloc (and remove_must_terminate)»,Word p)] in
    let c = c with word_to_word_conf updated_by (λc. c with col_oracle := col) in
      ((ps: (mlstring # any_prog) list),c,p)
End

Definition to_stack_all_def:
  to_stack_all asm_conf (c:config) p =
    let (ps,c,p) = to_word_all asm_conf c p in
    let (bm,c',fs,p) = word_to_stack$compile asm_conf c.stack_conf.perf_calls p in
    let ps = ps ++ [(«after word_to_stack»,Stack p)] in
    let c = c with word_conf := c' in
      ((ps: (mlstring # any_prog) list),bm,c,p)
End

Definition to_lab_all_def:
  to_lab_all (asm_conf:asm_config) (c:config) p =
    let (ps,bm,c,p) = to_stack_all asm_conf c p in
    let stack_conf = c.stack_conf in
    let data_conf = c.data_conf in
    let max_heap = &(2 * max_heap_limit (isa_bits asm_conf) c.data_conf - 1) in
    let sp = asm_conf.reg_count - (LENGTH asm_conf.avoid_regs + 3) in
    let offset = asm_conf.addr_offset in
    let prog = stack_rawcall$compile p in
    let ps = ps ++ [(«after stack_rawcall»,Stack prog)] in
    let prog = stack_alloc$compile (arch_wordsize asm_conf.ISA) data_conf prog in
    let ps = ps ++ [(«after stack_alloc»,Stack prog)] in
    let prog = stack_remove$compile (arch_wordsize asm_conf.ISA)
                 stack_conf.jump offset (is_gen_gc data_conf.gc_kind)
                 max_heap (malloc_heap_lim (arch_width_bits (arch_wordsize asm_conf.ISA)) data_conf) sp InitGlobals_location prog in
    let ps = ps ++ [(«after stack_remove»,Stack prog)] in
    let prog = stack_names$compile stack_conf.reg_names prog in
    let ps = ps ++ [(«after stack_names»,Stack prog)] in
    let p = MAP (prog_to_section (find_name stack_conf.reg_names 1)) prog in
    let ps = ps ++ [(«after stack_to_lab»,Lab p)] in
      ((ps: (mlstring # any_prog) list),bm:num list,c,p:labLang$prog)
End

Definition compile_cake_explore_def:
  compile_cake_explore (asm_conf :asm_config) (c :config) p =
    let (ps:(mlstring # any_prog) list,bm:num list,c,p) =
        to_lab_all asm_conf c p in
      concat (append (explore_pp c.tap_conf ps))
End

(*----------------------------------------------------------------*
   Misc
 *----------------------------------------------------------------*)

Theorem exists_oracle:
  P x ⇒ ∃oracle. P oracle
Proof
  metis_tac []
QED
