(*
* A simple instantiation of machine_config for sanity check share memory access
*)
Theory San
Ancestors
  targetSem riscv_target riscv ffi bitstring asmProps
Libs
  preamble

(* the bool is used as indicating whether the pc is accessing shared memory *)
Definition san_prog_asm_def:
  san_prog_asm = [
    F, (Inst (Const 5 0));
    T, (Inst (Mem Load 6 (Addr 5 20000)));
    F, (Inst (Arith (Binop Add 7 6 (Imm 1))));
    T, (Inst (Mem Store 7 (Addr 5 20008)));
    F, (Jump (-32))] (* jump to the halt pc *)
End

Definition asm2ast_def:
  asm2ast = MAP (\(b,asm). (b,riscv_ast asm))
End

Definition asts_encode_def:
  asts_encode = MAP (\(b,ast). (b,FLAT $ MAP riscv_encode ast))
End

Definition add_halt_and_install_def:
  add_halt_and_install = (++) (GENLIST (K (F,GENLIST (K 0w) ffi_offset)) 2)
End

Definition san_flat_def:
  (san_flat [] n = ([],[],[])) /\
  (san_flat ((F,xs)::xss) n =
    let (pcs,pcs',prog) = san_flat xss (n+LENGTH xs) in
    (pcs,pcs',xs++prog)) /\
  (san_flat ((T,xs)::xss) n =
    let (pcs,pcs',prog) = san_flat xss (n+LENGTH xs) in
    (n::pcs,n+LENGTH xs::pcs', xs++prog))
End

Definition san_enc_result_def:
    san_enc_result =
      flip san_flat 0 o add_halt_and_install o asts_encode $
      asm2ast san_prog_asm
End

Definition san_ffi_pcs_def:
  san_ffi_pcs = MAP n2w o FST $ san_enc_result
End

Definition  san_end_ffi_pcs_def:
  san_end_ffi_pcs = MAP n2w o FST o SND $ san_enc_result
End

Definition san_program_def:
  san_program = ((SND o SND $ san_enc_result):word8 list)
End

Definition san_ffi_interfer_def:
  san_ffi_interfer info_func = K (\((n:num),bytes,state).
    if n = 0 then
      let (nb,ad,reg,new_pc) = THE (ALOOKUP info_func n) in
      state with
      <|c_gpr := (\pid r.
          if pid = state.procID /\ r = n2w reg
          then (word_of_bytes F 0w bytes)
          else state.c_gpr pid r);
        c_PC := (state.procID =+ new_pc) state.c_PC |>
    else if n = 1 then
      let (_,_,_,new_pc) = THE (ALOOKUP info_func n) in
        state with
      <|c_PC := (state.procID =+ new_pc) state.c_PC |>
    else state)
End

Definition san_mmio_info_def:
  san_mmio_info =
    [(0:num, (0w:word8,Addr 5 20000,6:num,EL 0 san_end_ffi_pcs));
     (1, (0w,Addr 5 20008,7,EL 1 san_end_ffi_pcs))]
End

val san_ffi_pcs_simp = CONV_RULE (SIMP_CONV (srw_ss()) [san_ffi_pcs_def]) $
  EVAL ``san_ffi_pcs``;
val san_end_pcs_simp = EVAL ``san_end_ffi_pcs``;

Definition san_config_def:
  san_config =
  <| prog_addresses := {x | x < 1000w} DELETE 0w DELETE n2w ffi_offset
                         DELETE -16w DELETE -32w
   ; shared_addresses := {a| 20000w <= a /\ a < 20016w}
   ; ffi_entry_pcs := san_ffi_pcs
   ; ffi_names := [SharedMem MappedRead;SharedMem MappedWrite]
   ; ptr_reg := ARB
   ; len_reg := ARB
   ; ptr2_reg := ARB
   ; len2_reg := ARB
   ; ffi_interfer := san_ffi_interfer
      (san_mmio_info: (num # (word8 # addr # num # word64)) list)
   ; callee_saved_regs := []
   ; halt_pc := n2w ffi_offset
   ; install_pc := 0w
   ; install_interfer :=ARB
   (* malloc and free are never called: their pcs are the slots below the
      code that start_pc_ok requires, wrapped around below address 0 (and
      deleted from prog_addresses, whose signed < includes them) *)
   ; malloc_pc := -16w
   ; free_pc := -32w
   ; malloc_state := {}
   ; malloc_arena := {}
   ; target := riscv_target
   ; mmio_info := san_mmio_info|>
End

Definition san_oracle_def:
  san_oracle s () l1 l2 =
    Oracle_return ()
      (if s = SharedMem MappedRead then PAD_RIGHT 0w (LENGTH l2) [20w]
       else l2)
End

Definition san_init_ffi_state_def:
  san_init_ffi_state =
    <|oracle := san_oracle;
      ffi_state := ();
      io_events := []|>
End

Definition san_init_pc_def:
  san_init_pc = n2w $ ffi_offset * 2
End

Definition word_EL_def:
  word_EL l start w = if w2n (w - start) < LENGTH l
          then EL (w2n (w - start)) l else 0w
End

Definition san_procID_def:
  san_procID = 0w
End

Definition san_MCSR_def:
  san_MCSR = (san_procID =+
      <|mstatus := <| MIE := F; MPRV := F |>;
      misa := <| MXL := 2w |>;
      pmpcfg0 := 0w;
      pmpcfg2 := 0w |>) ARB
End

Definition san_init_machine_state_def:
  san_init_machine_state =
    ARB with
    <|c_PC := (san_procID =+ san_init_pc) (K 0w);
      procID := san_procID;
      MEM8 := word_EL san_program 0w;
      c_MCSR := san_MCSR;
      c_privilege := (san_procID =+ 3w) ARB;
      exception := NoException;
      c_NextFetch := (san_procID =+ NONE) ARB|>
End

Definition san_result_def:
  san_result n =
  evaluate san_config san_init_ffi_state n san_init_machine_state
End

val _ = computeLib.add_funs
  [Encode_def,Itype_def,Stype_def,UJtype_def,opc_def,word_concat_def,v2w_def];

val san_program_simp = EVAL ``san_program``;

fun encoded_bytes_in_mem_tac inst offset =
  qpat_abbrev_tac `_x = encoded_bytes_in_mem _ _ _ _` \\
  `_x` by (
    qunabbrev_tac `_x` \\
    gvs[encoded_bytes_in_mem_def,riscv_config_def] \\
    qexistsl [inst, offset] \\
    simp [EVAL $ Parse.Term inst, EVAL $ Parse.Term offset] \\
    fs[riscv_enc_def,LIST_BIND_def,riscv_ast_def] \\
    EVAL_TAC \\
    simp[DELETE_applied,DIFF_DEF]) \\
  qunabbrev_tac `_x` \\
  simp[];

val riscv_ok_tac = simp[
  EVAL ``ffi_offset``, riscv_ok_def,riscv_stepTheory.pmp_unlocked_def,
  riscv_stepTheory.pmp_off_or_napot_def,aligned_w2n,APPLY_UPDATE_THM];

(* Evaluates riscv_next on a concrete state: reads the four bytes of the
   instruction at the pc, takes the step theorem of that instruction and
   proves its hypotheses of the state by evaluation. *)
fun next_state_conv tm =
  let
    val st = rand tm
    val eval = rhs o concl o EVAL
    val pc = eval ``(^st).c_PC (^st).procID``
    fun byte i =
      let
        val b = eval ``(^st).MEM8 (^pc + n2w ^(numSyntax.term_of_int i))``
        val s = Int.fmt StringCvt.HEX (wordsSyntax.uint_of_word b)
      in
        if String.size s < 2 then "0" ^ s else s
      end
    val th = riscv_stepLib.riscv_step_hex (String.concat (map byte [3,2,1,0]))
    val th = INST [``s:riscv_state`` |-> st] th
    val th = foldl (fn (h, th) => PROVE_HYP (EQT_ELIM (EVAL h)) th) th (hyp th)
  in
    (REWR_CONV riscv_next_def THENC RAND_CONV (REWR_CONV th) THENC
     REWR_CONV optionTheory.THE_DEF THENC
     SIMP_CONV (srw_ss()++bitstringLib.v2w_n2w_ss)
       [Skip_def,APPLY_UPDATE_THM]) tm
  end;

val next_state_tac = qpat_abbrev_tac `_y = riscv_next _` \\
  pop_assum(assume_tac o (CONV_RULE (RAND_CONV (RHS_CONV next_state_conv)))) \\
  qunabbrev_tac `_y`;

val san_prog_addr_simp =
  ``{x | x < 1000w} DELETE 0w DELETE n2w ffi_offset DELETE -16w DELETE -32w DIFF
  flip MEM san_ffi_pcs`` |> (EVAL THENC
  SIMP_CONV (srw_ss()) [DELETE_applied,DIFF_DEF]);

val san_mmio_info_simp = EVAL ``san_mmio_info``;

val valid_mapped_read_tac =
  qpat_abbrev_tac `_r = is_valid_mapped_read _ _ _ _ _ _ _ _` \\
  `_r` by (
    qunabbrev_tac `_r` \\
    simp[is_valid_mapped_read_def] \\
    simp[riscv_config_def, riscv_enc_def,riscv_ast_def,LIST_BIND_def] \\
    EVAL_TAC \\
    simp[EXTENSION,DELETE_DEF]
  ) \\
  qunabbrev_tac `_r`;

val valid_mapped_write_tac =
 qpat_abbrev_tac `_w = is_valid_mapped_write _ _ _ _ _ _ _ _` \\
  `_w` by (
    qunabbrev_tac `_w` \\
    simp[is_valid_mapped_write_def] \\
    simp[riscv_config_def, riscv_enc_def,riscv_ast_def,LIST_BIND_def] \\
    EVAL_TAC \\
    simp[EXTENSION,DELETE_DEF]
  ) \\
  qunabbrev_tac `_w`;

Theorem mem_addresses_EMPTY_state[simp,local]:
  mc.malloc_state = ∅ ⇒ mem_addresses mc = mc.prog_addresses
Proof
  rw[mem_addresses_def, mallocSemTheory.malloc_bytes_def,
     mallocSemTheory.malloc_domain_def, EXTENSION]
QED

Theorem san_io_event_length:
  LENGTH (SND(SND(san_result 10))).io_events = 2
Proof
  simp[san_result_def, Once evaluate_def]\\
  rewrite_tac[san_config_def,san_init_pc_def,san_procID_def,
    san_init_machine_state_def,san_MCSR_def] \\
  simp[PC_def,riscv_target_def,APPLY_UPDATE_THM,san_ffi_pcs_def,
    san_ffi_pcs_simp,EVAL ``n2w (2 * ffi_offset)``,san_prog_addr_simp,
    san_end_pcs_simp, EVAL ``ffi_offset``] \\
  encoded_bytes_in_mem_tac `SND $ EL 0 san_prog_asm` `0` \\
  simp[apply_oracle_def] \\
  next_state_tac \\
  riscv_ok_tac \\
  rewrite_tac[word_EL_def,san_program_simp] \\
  simp[Once evaluate_def,APPLY_UPDATE_THM] \\
  simp[find_index_def, san_ffi_pcs_simp] \\
  simp[san_mmio_info_simp,APPLY_UPDATE_THM] \\
  valid_mapped_read_tac \\
  simp[call_FFI_def,san_init_ffi_state_def,san_oracle_def] \\
  simp[length_pad_right,
    EVAL ``i2w 20000 : word64``,
    EVAL ``LENGTH (word_to_bytes (20000w:word64) F)``] \\
  simp[apply_oracle_def,san_ffi_interfer_def,APPLY_UPDATE_THM] \\
  simp[Once evaluate_def,APPLY_UPDATE_THM] \\
  encoded_bytes_in_mem_tac `SND $ EL 2 san_prog_asm` `0` \\
  simp[apply_oracle_def,shift_seq_def] \\
  next_state_tac \\
  riscv_ok_tac \\
  simp[Once evaluate_def,APPLY_UPDATE_THM] \\
  simp[find_index_def,san_ffi_pcs_simp] \\
  simp[san_mmio_info_simp,APPLY_UPDATE_THM] \\
  valid_mapped_write_tac \\
  simp[call_FFI_def,san_init_ffi_state_def,san_oracle_def] \\
  simp[length_pad_right,
    EVAL ``i2w 20008 : word64``,
    EVAL ``LENGTH (word_to_bytes (20008w:word64) F)``,
    EVAL ``LENGTH (word_to_bytes (21w:word64) F)``] \\
  simp[apply_oracle_def,shift_seq_def] \\
  simp[Once evaluate_def,APPLY_UPDATE_THM] \\
  encoded_bytes_in_mem_tac `SND $ EL 4 san_prog_asm` `0` \\
  simp[apply_oracle_def,shift_seq_def] \\
  next_state_tac \\
  riscv_ok_tac \\
  simp[Once evaluate_def, APPLY_UPDATE_THM] \\
  simp[EVAL ``i2w 20000:word64``, EVAL ``i2w 20008:word64``] \\
  rpt IF_CASES_TAC \\
  simp[]
QED

Theorem leq_2_cases:
  x <= (2:num) <=> x = 1 \/ x = 0 \/ x = 2
Proof
  simp[LE]
QED

Theorem lt_2_cases:
  x < (2:num) ==> x = 1 \/ x = 0
Proof
  simp[LT]
QED

Theorem san_mmio_pcs_min_index_0:
  SOME 0 = mmio_pcs_min_index [SharedMem MappedRead;SharedMem MappedWrite]
Proof
  fs[mmio_pcs_min_index_def] \\
  irule some_intro \\
  rw[] >- (
    qpat_x_assum `!j. j < _ ==> _` (qspec_then `0` mp_tac) \\
    simp[])
  \\ qexists_tac `0`
  \\ rw[]
  \\ qmatch_goalsub_rename_tac `EL shared_index _`
  \\ Cases_on `shared_index < 2` \\ simp[]
  \\ imp_res_tac lt_2_cases
  \\ fs[]
QED

Theorem san_start_pc_ok:
  start_pc_ok san_config 32w
Proof
  rw[start_pc_ok_def] \\
  fs[san_config_def, EVAL ``ffi_offset``] \\
  qexists `0` \\
  fs[san_mmio_pcs_min_index_0] \\
  rw[san_ffi_pcs_def,san_ffi_pcs_simp,san_mmio_info_def,
    san_prog_addr_simp,DISJOINT_DEF] \\
  fs[DELETE_DEF,DIFF_DEF,san_end_pcs_simp,INTER_applied,EXTENSION,
    APPLY_UPDATE_THM] \\
  drule lt_2_cases \\
  rw[DISJ_IMP_THM] \\
  fs[WORD_LE,WORD_LT]
QED

Theorem san_ffi_interfer_ok:
  ffi_interfer_ok (32w: word64) san_config
Proof
  rw[ffi_interfer_ok_def,san_config_def] \\
  gvs[GSYM san_mmio_pcs_min_index_0] \\
  drule lt_2_cases \\
  rw[DISJ_IMP_THM,san_mmio_info_simp,APPLY_UPDATE_THM,san_ffi_interfer_def] \\
  fs[target_state_rel_def,riscv_ok_def, aligned_w2n,
    APPLY_UPDATE_THM,riscv_config_def,riscv_target_def]
QED
