(*
  Reformulates compile definition to expose the result of each internal
  compiler pass
*)
Theory backend_passes
Ancestors
  backend
Libs
  preamble


Datatype:
  any_prog = Source (ast$dec list)
           | Flat (flatLang$exp list)
           | Clos (closLang$exp list) ((num # num # closLang$exp # metadata) list)
           | Bvl ((num # num # bvl$exp # metadata) list)
           | Bvi ((num # num # bvi$exp # metadata) list)
           | Data ((num # num # dataLang$prog # metadata) list)
           | Word ((num # num # wordLang$prog # metadata) list)
           | Stack ((num # stackLang$prog # metadata) list)
           | Lab labLang$prog
End

Definition to_flat_all_def:
  to_flat_all (c:config) p =
    let ps = [] in
    let ps = ps ++ [(«original source code»,Source p)] in
    let p = source_eval_init$compile_decs p in
    let ps = ps ++ [(«after source_eval_init»,Source p)] in
    let p = source_dce$compile_decs p in
    let ps = ps ++ [(«after source_dce»,Source p)] in
    let p = source_let$compile_decs p in
    let ps = ps ++ [(«after source_let»,Source p)] in
    let p = source_lift_consts$compile_decs p in
    let ps = ps ++ [(«after source_lift_consts»,Source p)] in
    let (c',p) = source_to_flat$compile_prog c.source_conf p in
    let ps = ps ++ [(«after source_to_flat»,Flat p)] in
    let p = flat_ticks$remove_ticks_decs p in
    let ps = ps ++ [(«after flat_ticks»,Flat p)] in
    let p = MAP (flat_pattern$compile_dec c'.pattern_cfg) p in
    let ps = ps ++ [(«after flat_pattern»,Flat p)] in
    let c = c with source_conf := c' in
      ((ps: (mlstring # any_prog) list),c,p)
End

Theorem to_flat_thm:
  SND (to_flat_all c p) = to_flat c p
Proof
  fs [to_flat_all_def,to_flat_def,source_to_sourceTheory.compile_def,
      source_to_flatTheory.compile_prog_def,
      source_to_flatTheory.compile_def,
      source_to_flatTheory.compile_flat_def]
  \\ rpt (pairarg_tac \\ gvs [])
QED

Definition to_clos_all_def:
  to_clos_all (c:config) p =
    let (ps,c,p) = to_flat_all c p in
    let p = flat_to_clos$compile_prog p in
    let ps = ps ++ [(«after flat_to_clos»,Clos p [])] in
      ((ps: (mlstring # any_prog) list),c,p)
End

Theorem to_clos_thm:
  SND (to_clos_all c p) = to_clos c p
Proof
  assume_tac to_flat_thm
  \\ fs [to_clos_all_def,to_clos_def]
  \\ rpt (pairarg_tac \\ gvs [])
QED

Definition to_bvl_all_def:
  to_bvl_all (c:config) p =
    let (ps,c,es0) = to_clos_all c p in
    let c0 = c.clos_conf in
    let es = clos_mti$compile c0.do_mti c0.max_app es0 in
    let ps = ps ++ [(«after clos_mti»,Clos es [])] in
    let loc = c0.next_loc + MAX 1 (LENGTH es) in
    let loc = if loc MOD 2 = 0 then loc else loc + 1 in
    let (n,es) = clos_number$renumber_code_locs_list loc es in
    let ps = ps ++ [(«after clos_number»,Clos es [])] in
    let (kc,es) = clos_known$compile c0.known_conf es in
    let ps = ps ++ [(«after clos_known»,Clos es [])] in
    let (es,g,aux) = clos_call$compile c0.do_call es in
    let ps = ps ++ [(«after clos_call»,Clos es (add_metadata empty_metadata aux))] in
    let prog = chain_exps c0.next_loc es ++ add_metadata empty_metadata aux in
    let prog = clos_annotate$compile prog in
    let ps = ps ++ [(«after clos_annotate»,Clos [] prog)] in
    let c1 = c0 with
         <|start := c0.next_loc; next_loc := n; known_conf := kc;
           call_state := (g,aux)|> in
    let init_stubs = MAP (λ(loc,args,x). (loc, args, x,
                            Metadata (implode "bvl_stub") [Stub]))
                        (toAList (init_code c1.max_app)) in
    let init_globs =
            [(num_stubs c1.max_app − 2, 2, force_thunk_code,
              Metadata (implode "bvl_force") [Stub]);
             (num_stubs c1.max_app − 1, 0,
              init_globals c1.max_app (num_stubs c1.max_app + c1.start),
              Metadata (implode "bvl_init") [Stub])] in
    let comp_progs = clos_to_bvl$compile_prog c1.max_app prog in
    let prog' = init_stubs ++ init_globs ++ comp_progs in
    let ps = ps ++ [(«after clos_to_bvl»,Bvl prog')] in
    let c2 = c1 with start := num_stubs c1.max_app − 1 in
    let p = code_sort prog' in
    let c = c with clos_conf := c2 in
      ((ps: (mlstring # any_prog) list),c,p)
End

Theorem to_bvl_thm:
  SND (to_bvl_all c p ) = to_bvl c p
Proof
  assume_tac to_clos_thm
  \\ fs [to_bvl_all_def,to_bvl_def,clos_to_bvlTheory.compile_def,
         clos_to_bvlTheory.compile_common_def]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ rewrite_tac [GSYM APPEND_ASSOC,APPEND]
QED

Definition to_bvi_all_def:
  to_bvi_all (c:config) p =
    let (ps,c,p) = to_bvl_all c p in
    let start = c.clos_conf.start in
    let c0 = c.bvl_conf in
    let limit = c0.inline_size_limit in
    let split_seq = c0.split_main_at_seq in
    let cut_size = c0.exp_cut in
    let (inlines,prog1) = bvl_inline$tick_compile_prog limit FEMPTY p in
    let prog = MAP (λ(name,arity,exp,md). (name,arity, HD (remove_ticks [exp]),md)) prog1 in
    let ps = ps ++ [(«after bvl_inline and remove_ticks»,Bvl prog)] in
    let prog = MAP (λ(name,arity,exp,md). (name,arity, let_op_sing exp,md)) prog in
    let ps = ps ++ [(«after let_op_sing»,Bvl prog)] in
    let prog = MAP (λ(name,arity,exp,md). (name,arity,
                       bvl_handle$compile_any split_seq cut_size arity exp,md)) prog in
    let ps = ps ++ [(«after bvl_handle»,Bvl prog)] in
    let (loc,code,n1) = bvl_to_bvi$compile_prog start 0 prog in
    let (n2,code2) = bvi_tailrec$compile_prog c0.do_tailrec (bvl_num_stubs + 2) code in
    let (n3,code3) = bvi_tmc$compile_prog c0.do_tmc (bvl_num_stubs + 3) code2 in
    let (bvi_inlines,code') = bvi_inline$compile_prog code3 in
    let (s,p,l,bl,n1,n2,n3) =
      (loc,code',inlines,bvi_inlines,n1,n2,n3) in
    let ps = ps ++ [(«after bvl_to_bvi»,Bvi code)] in
    let ps = ps ++ [(«after bvi_tailrec»,Bvi code2)] in
    let ps = ps ++ [(«after bvi_tmc»,Bvi code3)] in
    let ps = ps ++ [(«after bvi_inline»,Bvi code')] in
    let c = c with clos_conf updated_by (λc. c with start := s) in
    let c = c with bvl_conf updated_by
      (λc. c with <| inlines := l; bvi_inlines := bl;
                    next_name1 := n1; next_name2 := n2; next_name3 := n3 |>) in
     ((ps: (mlstring # any_prog) list),c,p)
End

Theorem to_bvi_thm:
  SND (to_bvi_all c p) = to_bvi c p
Proof
  assume_tac to_bvl_thm
  \\ fs [to_bvi_all_def,to_bvi_def,bvl_to_bviTheory.compile_def,
         bvl_inlineTheory.compile_inc_def,bvl_inlineTheory.compile_prog_def]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ gvs [MAP_MAP_o,o_DEF]
  \\ rpt $ pop_assum mp_tac
  \\ qpat_abbrev_tac ‘f1 = MAP _ prog1’
  \\ qpat_abbrev_tac ‘f2 = MAP _ prog1’
  \\ qsuff_tac ‘f1 = f2’ >- (rw [] \\ gvs [])
  \\ unabbrev_all_tac
  \\ fs [FUN_EQ_THM,FORALL_PROD,MAP_EQ_f]
  \\ gvs [bvl_inlineTheory.optimise_def]
QED

Definition to_data_all_def:
  to_data_all (c:config) p =
    let (ps,c,p) = to_bvi_all c p in
    let p = MAP (λ(a,n,e,md). (a,n,FST (compile n (COUNT_LIST n) T [] [e]),md)) p in
    let ps = ps ++ [(«after bvi_to_data»,Data p)] in
    let p = MAP (λ(a,n,e,md). (a,n,FST (data_live$compile e FEMPTY),md)) p in
    let ps = ps ++ [(«after data_live»,Data p)] in
    let p = MAP (λ(a,n,e,md). (a,n,data_simp$simp e Skip,md)) p in
    let ps = ps ++ [(«after data_simp»,Data p)] in
    let p = MAP (λ(a,n,e,md). (a,n,data_space$compile e,md)) p in
    let ps = ps ++ [(«after data_space»,Data p)] in
      ((ps: (mlstring # any_prog) list),c,p)
End

Theorem to_data_thm:
  SND (to_data_all (c:config) p) = to_data c p
Proof
  assume_tac to_bvi_thm
  \\ fs [to_data_all_def,to_data_def,bvi_to_dataTheory.compile_prog_def]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ gvs [MAP_MAP_o,o_DEF,LAMBDA_PROD]
  \\ gvs [MAP_EQ_f,FORALL_PROD,bvi_to_dataTheory.compile_part_def,
          bvi_to_dataTheory.compile_exp_def,bvi_to_dataTheory.optimise_def]
QED

(* NOTE: this definition is meant to minimize code duplication
  in the explorer pretty printing. *)
Definition word_internal_all_def:
  word_internal_all asm_conf ps p =
    let two_reg_arith = asm_conf.two_reg_arith in
    let p = MAP (λ((name_num,arg_count,prog,md)).
                  ((name_num,arg_count,word_simp$compile_exp (isa_bits asm_conf) prog,md))) p in
    let ps = ps ++ [(«after word_simp»,Word p)] in
    let p = MAP (λ((name_num,arg_count,prog,md)).
                  ((name_num,arg_count,
                     inst_select (isa_bits asm_conf) asm_conf (max_var (isa_bits asm_conf) prog + 1) prog,md))) p in
    let ps = ps ++ [(«after word_inst»,Word p)] in
    let p = MAP (λ((name_num,arg_count,prog,md)).
                  ((name_num,arg_count,full_ssa_cc_trans (isa_bits asm_conf) arg_count prog,md))) p in
    let ps = ps ++ [(«after word_ssa»,Word p)] in
    let p = MAP (λ((name_num,arg_count,prog,md)).
                  ((name_num,arg_count,remove_dead_prog (isa_bits asm_conf) prog,md))) p in
    let ps = ps ++ [(«after remove_dead in word_ssa»,Word p)] in
    let p = MAP (λ((name_num,arg_count,prog,md)).
                  ((name_num,arg_count,word_common_subexp_elim prog,md))) p in
    let ps = ps ++ [(«after word_cse»,Word p)] in
    let p = MAP (λ((name_num,arg_count,prog,md)).
                  ((name_num,arg_count,copy_prop prog,md))) p in
    let ps = ps ++ [(«after word_copy»,Word p)] in
    let p = MAP (λ((name_num,arg_count,prog,md)).
                  ((name_num,arg_count,
                   three_to_two_reg_prog two_reg_arith prog,md))) p in
    let ps = ps ++ [(«after three_to_two_reg from word_inst»,Word p)] in
    let p = MAP (λ((name_num,arg_count,prog,md)).
                  ((name_num,arg_count,remove_unreach prog,md))) p in
    let ps = ps ++ [(«after word_unreach»,Word p)] in
    let p = MAP (λ((name_num,arg_count,prog,md)).
                  ((name_num,arg_count,remove_dead_prog (isa_bits asm_conf) prog,md))) p in
    let ps = ps ++ [(«after remove_dead in word_alloc»,Word p)] in
    (p,ps)
End

Definition to_word_all_def:
  to_word_all asm_conf (c:config) p =
    let (ps,c,p) = to_data_all c p in
    let word_conf = c.word_to_word_conf in
    let data_conf = c.data_conf in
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
                     (word_alloc (isa_bits asm_conf) name_num asm_conf alg reg_count prog col_opt),md))) (ZIP (p,n_oracles)) in
    let ps = ps ++ [(«after word_alloc (and remove_must_terminate)»,Word p)] in
    let c = c with word_to_word_conf updated_by (λc. c with col_oracle := col) in
      ((ps: (mlstring # any_prog) list),c,p)
End

Theorem LENGTH_next_n_oracle:
  next_n_oracle n col = (a,b) ⇒ LENGTH a = n
Proof
  rw[word_to_wordTheory.next_n_oracle_def]>>fs[LENGTH_TAKE]
QED

Theorem ZIP_MAP_1[local]:
  ∀l1 l2 f1 f2.
    LENGTH l1 = LENGTH l2 ⇒
    ZIP (MAP f1 l1,l2) = MAP (λp. (f1 (FST p),SND p)) (ZIP (l1,l2))
Proof
  metis_tac[ZIP_MAP]
QED

Theorem to_word_thm:
  SND (to_word_all asm_conf (c:config) p) = to_word asm_conf c p
Proof
  assume_tac to_data_thm
  \\ fs [to_word_all_def,
         to_word_def,data_to_wordTheory.compile_def,
         word_to_wordTheory.compile_def]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ gvs[word_internal_all_def, Excl "MAP_APPEND", MAP_MAP_o, o_DEF,LAMBDA_PROD]
  \\ DEP_REWRITE_TAC[ZIP_MAP_1]
  \\ imp_res_tac LENGTH_next_n_oracle
  \\ CONJ_TAC >- (
    simp[])
  \\ simp[MAP_MAP_o,MAP_EQ_f,MEM_ZIP]
  \\ gvs [MAP_EQ_f,FORALL_PROD,word_to_wordTheory.full_compile_single_def,
          word_to_wordTheory.compile_single_def]
QED

Definition to_stack_all_def:
  to_stack_all asm_conf (c:config) p =
    let (ps,c,p) = to_word_all asm_conf c p in
    let (bm,c',fs,p) = word_to_stack$compile asm_conf c.stack_conf.perf_calls p in
    let ps = ps ++ [(«after word_to_stack»,Stack p)] in
    let c = c with word_conf := c' in
      ((ps: (mlstring # any_prog) list),bm,c,p)
End

Theorem to_stack_thm:
  SND (to_stack_all asm_conf (c:config) p) = to_stack asm_conf c p
Proof
  assume_tac to_word_thm
  \\ fs [to_stack_all_def,to_stack_def]
  \\ rpt (pairarg_tac \\ gvs [])
QED

Definition to_lab_all_def:
  to_lab_all asm_conf (c:config) p =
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
    let prog = stack_remove$compile (arch_wordsize asm_conf.ISA) stack_conf.jump offset
                 (is_gen_gc data_conf.gc_kind)
                 max_heap (malloc_heap_lim (arch_width_bits (arch_wordsize asm_conf.ISA)) data_conf) sp InitGlobals_location prog in
    let ps = ps ++ [(«after stack_remove»,Stack prog)] in
    let prog = stack_names$compile stack_conf.reg_names prog in
    let ps = ps ++ [(«after stack_names»,Stack prog)] in
    let p = MAP (prog_to_section (find_name stack_conf.reg_names 1)) prog in
    let ps = ps ++ [(«after stack_to_lab»,Lab p)] in
      ((ps: (mlstring # any_prog) list),bm:num list,c,p:labLang$prog)
End

Theorem to_lab_thm:
  SND (to_lab_all asm_conf (c:config) p) = to_lab asm_conf c p
Proof
  assume_tac to_stack_thm
  \\ fs [to_lab_all_def,to_lab_def,stack_to_labTheory.compile_def]
  \\ rpt (pairarg_tac \\ gvs [])
QED

Definition to_target_all_def:
  to_target_all asm_conf (c:config) p =
    let err = data_to_word_err asm_conf c p in
    let (ps,bm,c,p) = to_lab_all asm_conf c p in
      ((ps: (mlstring # any_prog) list),
       case err of
       | SOME msg => INL msg
       | NONE => from_lab asm_conf c p bm)
End

Theorem to_target_thm:
  SND (to_target_all asm_conf c p) = to_target asm_conf c p
Proof
  assume_tac to_lab_thm
  \\ fs [to_target_all_def,to_target_def]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ CASE_TAC \\ gvs []
QED

Definition from_lab_all_def:
  from_lab_all ps asm_conf (c:config) p (bm:num list) =
      ((ps: (mlstring # any_prog) list), from_lab asm_conf c p bm)
End

Theorem from_lab_thm:
  SND (from_lab_all ps asm_conf c p bm) = from_lab asm_conf c p bm
Proof
  gvs [from_lab_all_def,from_lab_def]
QED

Definition from_stack_all_def:
  from_stack_all ps (asm_conf:asm_config) (c:config) p (bm:num list) =
    let stack_conf = c.stack_conf in
    let data_conf = c.data_conf in
    let max_heap = &(2 * max_heap_limit (isa_bits asm_conf) c.data_conf - 1) in
    let sp = asm_conf.reg_count - (LENGTH asm_conf.avoid_regs + 3) in
    let offset = asm_conf.addr_offset in
    let prog = stack_rawcall$compile p in
    let ps = ps ++ [(«after stack_rawcall»,Stack prog)] in
    let prog = stack_alloc$compile (arch_wordsize asm_conf.ISA) data_conf prog in
    let ps = ps ++ [(«after stack_alloc»,Stack prog)] in
    let prog = stack_remove$compile (arch_wordsize asm_conf.ISA) stack_conf.jump offset
                 (is_gen_gc data_conf.gc_kind)
                 max_heap (malloc_heap_lim (arch_width_bits (arch_wordsize asm_conf.ISA)) data_conf) sp InitGlobals_location prog in
    let ps = ps ++ [(«after stack_remove»,Stack prog)] in
    let prog = stack_names$compile stack_conf.reg_names prog in
    let ps = ps ++ [(«after stack_names»,Stack prog)] in
    let p = MAP (prog_to_section (find_name stack_conf.reg_names 1)) prog in
    let ps = ps ++ [(«after stack_to_lab»,Lab p)] in
      from_lab_all ps asm_conf c p bm
End

Theorem from_stack_thm:
  SND (from_stack_all ps asm_conf c p bm) = from_stack asm_conf c p bm
Proof
  gvs [from_stack_all_def,from_stack_def,stack_to_labTheory.compile_def,
       from_lab_thm]
QED

Definition from_word_all_def:
  from_word_all ps asm_conf (c:config) p =
    let (bm,c',fs,p) = word_to_stack$compile asm_conf c.stack_conf.perf_calls p in
    let ps = ps ++ [(«after word_to_stack»,Stack p)] in
    let c = c with word_conf := c' in
      from_stack_all ps asm_conf c p bm
End

Theorem from_word_thm:
  SND (from_word_all ps asm_conf c p) = from_word asm_conf c p
Proof
  gvs [from_word_all_def,from_word_def,word_to_stackTheory.compile_def]
  \\ pairarg_tac \\ gvs [from_stack_thm]
QED

Definition from_word_0_all_def:
  from_word_0_all ps asm_conf (c:config) p =
    let word_conf = c.word_to_word_conf in
    let (p,ps) = word_internal_all asm_conf ps p in
    let reg_count = asm_conf.reg_count − (5 + LENGTH asm_conf.avoid_regs) in
    let alg = word_conf.reg_alg in
    let (n_oracles,col) = next_n_oracle (LENGTH p) word_conf.col_oracle in
    let p = MAP (λ((name_num,arg_count,prog,md),col_opt).
                  ((name_num,arg_count,
                   remove_must_terminate
                     (word_alloc (isa_bits asm_conf) name_num asm_conf alg reg_count prog col_opt),md))) (ZIP (p,n_oracles)) in
    let ps = ps ++ [(«after word_alloc (and remove_must_terminate)»,Word p)] in
    let c = c with word_to_word_conf updated_by (λc. c with col_oracle := col) in
      from_word_all ps asm_conf c p
End

Theorem from_word_0_thm:
  SND (from_word_0_all ps asm_conf c p) = from_word_0 asm_conf c p
Proof
  gvs [from_word_0_all_def,from_word_0_def]
  \\ fs [data_to_wordTheory.compile_def,
         word_to_wordTheory.compile_def]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ gvs[word_internal_all_def, Excl "MAP_APPEND", MAP_MAP_o, o_DEF,LAMBDA_PROD]
  \\ DEP_REWRITE_TAC[ZIP_MAP_1]
  \\ imp_res_tac LENGTH_next_n_oracle
  \\ CONJ_TAC >- simp[]
  \\ simp[from_word_thm]
  \\ AP_TERM_TAC
  \\ gvs [MAP_MAP_o,o_DEF,LAMBDA_PROD]
  \\ gvs [MAP_EQ_f,FORALL_PROD,word_to_wordTheory.full_compile_single_def,
          word_to_wordTheory.compile_single_def,from_word_thm]
QED

Definition from_data_all_def:
  from_data_all ps asm_conf c p =
    let data_conf = c.data_conf in
    let word_conf = c.word_to_word_conf in
    let data_conf =
            data_conf with
            <|has_fp_ops := (1 < asm_conf.fp_reg_count);
              has_fp_tern :=
                (asm_conf.ISA = ARMv7 ∧ 2 < asm_conf.fp_reg_count)|> in
    let (p,err) = compile_parts data_conf p in
    let p = stubs_md data_conf ++ p in
    let ps = ps ++ [(«after data_to_word»,Word p)] in
    let (ps,out) = from_word_0_all ps asm_conf c p in
      (ps, case err of SOME msg => INL msg | NONE => out)
End

Theorem from_data_thm:
  SND (from_data_all ps asm_conf c p) = from_data asm_conf c p
Proof
  gvs [from_data_all_def,backendTheory.from_data_thm,from_word_0_thm,
       data_to_wordTheory.compile_0_def,GSYM data_to_wordTheory.FST_compile_parts]
  \\ qmatch_goalsub_abbrev_tac `compile_parts dc dp`
  \\ Cases_on `compile_parts dc dp` \\ gvs []
  \\ pairarg_tac \\ gvs []
  \\ qpat_x_assum `from_word_0_all _ _ _ _ = _` (mp_tac o Q.AP_TERM `SND`)
  \\ CASE_TAC \\ simp [from_word_0_thm]
QED

Theorem to_data_all_from_data_all_correctness:
  to_target_all asm_conf c p =
    let (ps,c',p) = to_data_all c p in
      from_data_all ps asm_conf c' p
Proof
  gvs [to_target_all_def,to_lab_all_def,to_stack_all_def,to_word_all_def,
       data_to_word_err_def,GSYM to_data_thm]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ gvs [from_data_all_def,from_word_0_all_def,from_word_all_def,
          from_stack_all_def,from_lab_all_def,
          GSYM data_to_wordTheory.FST_compile_parts]
  \\ qmatch_goalsub_abbrev_tac `compile_parts dc dp`
  \\ Cases_on `compile_parts dc dp` \\ gvs []
  \\ CASE_TAC \\ gvs []
  \\ rpt (pairarg_tac \\ gvs [])
QED

Theorem compile_eq_to_target_all:
  compile asm_conf c p = SND (to_target_all asm_conf c p)
Proof
  rewrite_tac [compile_eq_to_target,GSYM to_target_thm]
QED

Theorem number_of_passes:
  LENGTH (FST (to_target_all asm_conf c p)) = 43
Proof
  fs [to_target_all_def] \\ rpt (pairarg_tac \\ gvs [])
  \\ fs [to_lab_all_def] \\ rpt (pairarg_tac \\ gvs [])
  \\ fs [to_stack_all_def] \\ rpt (pairarg_tac \\ gvs [])
  \\ fs [word_internal_all_def,to_word_all_def] \\ rpt (pairarg_tac \\ gvs [])
  \\ fs [to_data_all_def] \\ rpt (pairarg_tac \\ gvs [])
  \\ fs [to_bvi_all_def] \\ rpt (pairarg_tac \\ gvs [])
  \\ fs [to_bvl_all_def] \\ rpt (pairarg_tac \\ gvs [])
  \\ fs [to_clos_all_def] \\ rpt (pairarg_tac \\ gvs [])
  \\ fs [to_flat_all_def] \\ rpt (pairarg_tac \\ gvs [])
QED

Definition any_prog_pp_def:
  any_prog_pp fs p = case p of
    | Source p => source_to_strs p
    | Flat p => flat_to_strs p
    | Clos decs funs => clos_to_strs fs (decs,funs)
    | Bvl p => bvl_to_strs fs p
    | Bvi p => bvi_to_strs fs p
    | Data p => data_to_strs fs p
    | Word p => word_to_strs fs p
    | Stack p => stack_to_strs fs p
    | Lab p => lab_to_strs fs p
End

Definition any_prog_lang_def:
  any_prog_lang p = case p of
    | Source _ => «source»
    | Flat _ => «flat»
    | Clos _ _ => «clos»
    | Bvl _ => «bvl»
    | Bvi _ => «bvi»
    | Data _ => «data»
    | Word _ => «word»
    | Stack _ => «stack»
    | Lab _ => «lab»
End

(* intermediate forms that have functions with names *)
Definition any_prog_has_funs_def:
  any_prog_has_funs p = case p of
    | Source _ => F
    | Flat _ => F
    | Clos _ funs => ¬NULL funs
    | _ => T
End

Definition keep_pass_def:
  keep_pass (tc:tap_config) title p =
    ((NULL tc.explore_langs ∨ MEM (any_prog_lang p) tc.explore_langs) ∧
     (NULL tc.explore_passes ∨ any_substring tc.explore_passes title) ∧
     (NULL tc.explore_funs ∨ any_prog_has_funs p))
End

(* pretty prints the intermediate forms selected by the tap_config *)
Definition explore_pp_def:
  explore_pp tc [] = Nil ∧
  explore_pp tc ((title,p)::ps) =
    if keep_pass tc title p then
      Append (List [«# »; title; «\n\n»]) $
      Append (any_prog_pp tc.explore_funs p) (explore_pp tc ps)
    else explore_pp tc ps
End

Definition compile_tap_def:
  compile_tap asm_conf (c:config) p =
    if c.tap_conf.explore_flag then
      let (ps,out) = to_target_all asm_conf c p in
        (out, explore_pp c.tap_conf ps)
    else (compile asm_conf c p, Nil)
End

Theorem compile_alt:
  compile asm_conf c p = FST (compile_tap asm_conf c p)
Proof
  rw [compile_tap_def]
  \\ mp_tac compile_eq_to_target_all
  \\ pairarg_tac \\ gvs []
QED
