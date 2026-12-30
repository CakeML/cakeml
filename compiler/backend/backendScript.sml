(*
  Composes all of the compiler phases within the compiler backend into
  a single compile function which is connected (in ../compilerScript.sml)
  to the front-end, i.e. parsing and type inference.
*)
Theory backend
Ancestors
  source_eval_init source_to_source source_to_flat flat_to_clos clos_to_bvl
  bvl_to_bvi bvi_to_data data_to_word word_to_stack stack_to_lab
  lab_to_target word_to_word presLang
  primTypes[qualified]
Libs
  preamble

Datatype:
  config =
  <| source_conf : source_to_flat$config
   ; clos_conf : clos_to_bvl$config
   ; bvl_conf : bvl_to_bvi$config
   ; data_conf : data_to_word$config
   ; word_to_word_conf : word_to_word$config
   ; word_conf : word_to_stack$config
   ; stack_conf : stack_to_lab$config
   ; lab_conf : lab_to_target$config
   ; symbols : (mlstring # num # num) list
   ; tap_conf : tap_config
   ; exported : mlstring list
     (* field for Pancake entry points - empty for CakeML *)
   |>
End

val config_component_equality = theorem"config_component_equality";

Definition attach_bitmaps_def:
  (attach_bitmaps c (bm:num list) (SOME (bytes:word8 list, c')) =
    SOME (bytes, bm,
          c with <| lab_conf := c'
                  ; symbols := c'.sec_pos_len
                  |>) ) /\
  (attach_bitmaps c bm NONE = NONE)
End

(* lab_to_target$compile returns NONE when the assembler fails;
   assemble_error explains why *)
Definition from_lab_def:
  from_lab asm_conf c p bm =
    case attach_bitmaps c bm (lab_to_target$compile asm_conf c.lab_conf p) of
    | NONE => INL (lab_to_target$assemble_error (asm_assembler asm_conf)
                     asm_conf c.lab_conf p)
    | SOME r => INR r
End

Definition compile_def:
  compile asm_conf c p =
    let p = source_eval_init$compile_decs p in
    let p = source_to_source$compile p in
    let _ = empty_ffi «finished: source_to_source» in
    let (c',p) = source_to_flat$compile c.source_conf p in
    let _ = empty_ffi «finished: source_to_flat» in
    let c = c with source_conf := c' in
    let p = flat_to_clos$compile_prog p in
    let _ = empty_ffi «finished: flat_to_clos» in
    let (c',p) = clos_to_bvl$compile c.clos_conf p in
    let c = c with clos_conf := c' in
    let _ = empty_ffi «finished: clos_to_bvl» in
    let (s,p,l,bl,n1,n2,n3) = bvl_to_bvi$compile c.clos_conf.start c.bvl_conf p in
    let c = c with clos_conf updated_by (λc. c with start:=s) in
    let c = c with bvl_conf updated_by (λc. c with
      <| inlines := l; bvi_inlines := bl;
         next_name1 := n1; next_name2 := n2; next_name3 := n3 |>) in
    let _ = empty_ffi «finished: bvl_to_bvi» in
    let p = bvi_to_data$compile_prog p in
    let _ = empty_ffi «finished: bvi_to_data» in
    case data_to_word$compile_err c.data_conf c.word_to_word_conf asm_conf p of
    | INL msg => INL msg
    | INR (col,p) =>
    let c = c with word_to_word_conf updated_by (λc. c with col_oracle := col) in
    let _ = empty_ffi «finished: data_to_word» in
    let (bm,c',fs,p) = word_to_stack$compile asm_conf c.stack_conf.perf_calls p in
    let c = c with word_conf := c' in
    let _ = empty_ffi «finished: word_to_stack» in
    let p = stack_to_lab$compile (arch_wordsize asm_conf.ISA)
      c.stack_conf c.data_conf (&(2 * max_heap_limit (isa_bits asm_conf) c.data_conf - 1))
      (asm_conf.reg_count - (LENGTH asm_conf.avoid_regs +3))
      (asm_conf.addr_offset) p in
    let _ = empty_ffi «finished: stack_to_lab» in
    let res = from_lab asm_conf c (p:labLang$prog) (bm:num list) in
    let _ = empty_ffi «finished: lab_to_target» in
      res
End

Definition to_flat_def:
  to_flat c p =
    let p = source_eval_init$compile_decs p in
    let p = source_to_source$compile p in
    let (c',p) = source_to_flat$compile c.source_conf p in
    let c = c with source_conf := c' in
    (c,p)
End

Definition to_clos_def:
  to_clos c p =
  let (c,p) = to_flat c p in
  let p = flat_to_clos$compile_prog p in
  (c,p)
End

Definition to_bvl_def:
  to_bvl c p =
  let (c,p) = to_clos c p in
  let (c',p) = clos_to_bvl$compile c.clos_conf p in
  let c = c with clos_conf := c' in
  (c,p)
End

Definition to_bvi_def:
  to_bvi c p =
  let (c,p) = to_bvl c p in
  let (s,p,l,bl,n1,n2,n3) = bvl_to_bvi$compile c.clos_conf.start c.bvl_conf p in
  let c = c with clos_conf updated_by (λc. c with start := s) in
  let c = c with bvl_conf updated_by (λc. c with
    <| inlines := l; bvi_inlines := bl;
       next_name1 := n1; next_name2 := n2; next_name3 := n3 |>) in
  (c,p)
End

Definition to_data_def:
  to_data c p =
  let (c,p) = to_bvi c p in
  let p = bvi_to_data$compile_prog p in
  (c,p)
End

Definition to_word_0_def:
  to_word_0 asm_conf c p =
    let (c,p) = to_data c p in
    let p = data_to_word$compile_0 c.data_conf asm_conf p in
      (c,p)
End

(* to_word and the passes after it are those of compile when data_to_word
   reports no error, see to_target *)
Definition to_word_def:
  to_word asm_conf c p =
  let (c,p) = to_data c p in
  let (col,p) = data_to_word$compile c.data_conf c.word_to_word_conf asm_conf p in
  let c = c with word_to_word_conf updated_by (λc. c with col_oracle := col) in
  (c,p)
End

Theorem to_word_thm:
  to_word asm_conf c p =
  let (c,p) = to_word_0 asm_conf c p in
  let (col,p) = compile c.word_to_word_conf asm_conf p in
  let c = c with word_to_word_conf updated_by (λc. c with col_oracle := col) in
  (c,p)
Proof
  fs [to_word_def,to_word_0_def,compile_0_def,data_to_wordTheory.compile_def]
  \\ pairarg_tac \\ fs []
QED

(* the error data_to_word reports, if any *)
Definition data_to_word_err_def:
  data_to_word_err asm_conf c p =
    let (c,p) = to_data c p in
    let dc = (c.data_conf with
                <| has_fp_ops := (1 < asm_conf.fp_reg_count);
                   has_fp_tern := (asm_conf.ISA = ARMv7 /\
                                   2 < asm_conf.fp_reg_count) |>) in
      SND (compile_parts dc p)
End

(* compile succeeds iff data_to_word reports no error and the passes,
   as they were before data_to_word could report errors, succeed *)
Theorem compile_eq_SOME:
  compile asm_conf c p = INR r <=>
  data_to_word_err asm_conf c p = NONE /\
  (let p = source_eval_init$compile_decs p in
      let p = source_to_source$compile p in
      let _ = empty_ffi «finished: source_to_source» in
      let (c',p) = source_to_flat$compile c.source_conf p in
      let _ = empty_ffi «finished: source_to_flat» in
      let c = c with source_conf := c' in
      let p = flat_to_clos$compile_prog p in
      let _ = empty_ffi «finished: flat_to_clos» in
      let (c',p) = clos_to_bvl$compile c.clos_conf p in
      let c = c with clos_conf := c' in
      let _ = empty_ffi «finished: clos_to_bvl» in
      let (s,p,l,bl,n1,n2,n3) = bvl_to_bvi$compile c.clos_conf.start c.bvl_conf p in
      let c = c with clos_conf updated_by (λc. c with start:=s) in
      let c = c with bvl_conf updated_by (λc. c with
        <| inlines := l; bvi_inlines := bl;
           next_name1 := n1; next_name2 := n2; next_name3 := n3 |>) in
      let _ = empty_ffi «finished: bvl_to_bvi» in
      let p = bvi_to_data$compile_prog p in
      let _ = empty_ffi «finished: bvi_to_data» in
      let (col,p) = data_to_word$compile c.data_conf c.word_to_word_conf asm_conf p in
      let c = c with word_to_word_conf updated_by (λc. c with col_oracle := col) in
      let _ = empty_ffi «finished: data_to_word» in
      let (bm,c',fs,p) = word_to_stack$compile asm_conf c.stack_conf.perf_calls p in
      let c = c with word_conf := c' in
      let _ = empty_ffi «finished: word_to_stack» in
      let p = stack_to_lab$compile (arch_wordsize asm_conf.ISA)
        c.stack_conf c.data_conf (&(2 * max_heap_limit (isa_bits asm_conf) c.data_conf - 1))
        (asm_conf.reg_count - (LENGTH asm_conf.avoid_regs +3))
        (asm_conf.addr_offset) p in
      let _ = empty_ffi «finished: stack_to_lab» in
      let res = attach_bitmaps c (bm:num list)
        (lab_to_target$compile asm_conf c.lab_conf (p:labLang$prog)) in
      let _ = empty_ffi «finished: lab_to_target» in
        res) = SOME r
Proof
  simp [compile_def,data_to_word_err_def,to_data_def,to_bvi_def,to_bvl_def,
        to_clos_def,to_flat_def,data_to_wordTheory.compile_err_thm,from_lab_def]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ CASE_TAC \\ gvs []
  \\ CASE_TAC \\ gvs []
QED

Definition to_stack_def:
  to_stack asm_conf c p =
  let (c,p) = to_word asm_conf c p in
  let (bm,c',fs,p) = word_to_stack$compile asm_conf c.stack_conf.perf_calls p in
  let c = c with word_conf := c' in
  (bm,c,p)
End

Definition to_lab_def:
  to_lab asm_conf c p =
  let (bm,c,p) = to_stack asm_conf c p in
  let p = stack_to_lab$compile (arch_wordsize asm_conf.ISA)
    c.stack_conf c.data_conf (&(2 * max_heap_limit (isa_bits asm_conf) c.data_conf - 1))
    (asm_conf.reg_count - (LENGTH asm_conf.avoid_regs +3))
    (asm_conf.addr_offset) p in
  (bm:num list,c,p:labLang$prog)
End

Definition to_target_def:
  to_target asm_conf c p =
  case data_to_word_err asm_conf c p of
  | SOME msg => INL msg
  | NONE =>
  let (bm,c,p) = to_lab asm_conf c p in
    from_lab asm_conf c p bm
End

Theorem compile_eq_to_target:
   compile = to_target
Proof
  simp [FUN_EQ_THM] \\ rpt gen_tac
  \\ simp [compile_def,to_target_def,data_to_word_err_def,to_lab_def,
           to_stack_def,to_word_def,to_word_0_def,to_data_def,to_bvi_def,
           to_bvl_def,to_clos_def,to_flat_def,data_to_wordTheory.compile_err_thm,
           data_to_wordTheory.compile_0_def]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ CASE_TAC \\ gvs []
QED

Definition prim_src_config_def:
  prim_src_config =
    let (_, next, env, _, _) = compile_decs [] 1n empty_config.next empty_env
        ARB prim_types_program in
    (empty_config with <| next := next; mod_env := env |>)
End

Theorem prim_src_config_eq = EVAL ``prim_src_config``

Definition prim_config_def:
  prim_config =
    FST (to_flat <| source_conf := empty_config |> (prim_types_program))
End

Theorem prim_config_eq =
  EVAL ``prim_config`` |> SIMP_RULE std_ss [FUNION_FUPDATE_1,FUNION_FEMPTY_1]

Definition from_stack_def:
  from_stack asm_conf c p (bm:num list) =
  let p = stack_to_lab$compile (arch_wordsize asm_conf.ISA)
    c.stack_conf c.data_conf (&(2 * max_heap_limit (isa_bits asm_conf) c.data_conf - 1))
    (asm_conf.reg_count - (LENGTH asm_conf.avoid_regs +3))
    (asm_conf.addr_offset) p in
  from_lab asm_conf c (p:labLang$prog) bm
End

Definition from_word_def:
  from_word asm_conf c p =
  let (bm,c',fs,p) = word_to_stack$compile asm_conf c.stack_conf.perf_calls p in
  let c = c with word_conf := c' in
  from_stack asm_conf c p bm
End

Definition from_word_0_def:
  from_word_0 asm_conf c p =
  let (col,prog) = word_to_word$compile c.word_to_word_conf asm_conf p in
  let c = c with word_to_word_conf updated_by (λc. c with col_oracle := col) in
  from_word asm_conf c prog
End

Definition from_data_def:
  from_data asm_conf c p =
  case data_to_word$compile_err c.data_conf c.word_to_word_conf asm_conf p of
  | INL msg => INL msg
  | INR (col,p) =>
  let c = c with word_to_word_conf updated_by (λc. c with col_oracle := col) in
  from_word asm_conf c p
End

Theorem from_data_thm:
  from_data asm_conf c p =
  let dc = (c.data_conf with
              <| has_fp_ops := (1 < asm_conf.fp_reg_count);
                 has_fp_tern := (asm_conf.ISA = ARMv7 /\
                                 2 < asm_conf.fp_reg_count) |>) in
  case SND (compile_parts dc p) of
  | SOME msg => INL msg
  | NONE => from_word_0 asm_conf c (data_to_word$compile_0 c.data_conf asm_conf p)
Proof
  simp [from_data_def,data_to_wordTheory.compile_err_thm,data_to_wordTheory.compile_def,data_to_wordTheory.compile_0_def,
        from_word_0_def]
  \\ CASE_TAC \\ simp [] \\ CASE_TAC \\ simp []
QED

Definition from_bvi_def:
  from_bvi asm_conf c p =
  let p = bvi_to_data$compile_prog p in
    from_data asm_conf c p
End

Definition from_bvl_def:
  from_bvl asm_conf c p =
  let (s,p,l,bl,n1,n2,n3) = bvl_to_bvi$compile c.clos_conf.start c.bvl_conf p in
  let c = c with clos_conf updated_by (λc. c with start:=s) in
  let c = c with bvl_conf updated_by (λc. c with
    <| inlines := l; bvi_inlines := bl;
       next_name1 := n1; next_name2 := n2; next_name3 := n3 |>) in
  from_bvi asm_conf c p
End

Definition from_clos_def:
  from_clos asm_conf c e =
  let (c',p) = clos_to_bvl$compile c.clos_conf e in
  let c = c with clos_conf := c' in
  from_bvl asm_conf c p
End

Definition from_flat_def:
  from_flat asm_conf c p =
  let p = flat_to_clos$compile_prog p in
  from_clos asm_conf c p
End

Definition from_source_def:
  from_source asm_conf c p =
  let p = source_eval_init$compile_decs p in
  let p = source_to_source$compile p in
  let (c',p) = source_to_flat$compile c.source_conf p in
  let c = c with source_conf := c' in
  from_flat asm_conf c p
End

Theorem compile_eq_from_source:
   compile = from_source
Proof
  srw_tac[][FUN_EQ_THM,compile_def,
     from_source_def,
     from_lab_def,
     from_stack_def,
     from_word_def,
     from_data_def,
     from_bvi_def,
     from_bvl_def,
     from_clos_def,
     from_flat_def] >>
  unabbrev_all_tac >>
  rpt (CHANGED_TAC (srw_tac[][] >> full_simp_tac(srw_ss())[] >> srw_tac[][] >> rev_full_simp_tac(srw_ss())[])) >>
  CASE_TAC >> simp [] >> CASE_TAC >> simp [] >>
  rpt (pairarg_tac >> gvs [])
QED

Definition to_livesets_0_def:
  to_livesets_0 asm_conf (c:config,p) =
  let word_conf = c.word_to_word_conf in
  let alg = word_conf.reg_alg in
  let p =
    MAP (λ(name_num,arg_count,prog,md).
    let prog = word_simp$compile_exp (isa_bits asm_conf) prog in
    let maxv = max_var (isa_bits asm_conf) prog + 1 in
    let inst_prog = inst_select (isa_bits asm_conf) asm_conf maxv prog in
    let ssa_prog = full_ssa_cc_trans (isa_bits asm_conf) arg_count inst_prog in
    let rm_ssa_prog = remove_dead_prog (isa_bits asm_conf) ssa_prog in
    let cse_prog = word_common_subexp_elim rm_ssa_prog in
    let cp_prog = copy_prop cse_prog in
    let two_prog = three_to_two_reg_prog asm_conf.two_reg_arith cp_prog in
    let unreach_prog = remove_unreach two_prog in
    let rm_prog = remove_dead_prog (isa_bits asm_conf) unreach_prog in
        (name_num,arg_count,rm_prog,md))
      p in
    let data = MAP (\(name_num,arg_count,prog,md).
    let (heu_moves,spillcosts) = get_heuristics alg name_num prog in
    (get_clash_tree (isa_bits asm_conf) prog [],heu_moves,spillcosts,
      get_forced asm_conf prog [],get_stack_only (isa_bits asm_conf) prog)) p
  in
    ((asm_conf.reg_count - (5+LENGTH asm_conf.avoid_regs),data),c,p)
End

Definition to_livesets_def:
  to_livesets asm_conf c p =
    to_livesets_0 asm_conf (to_word_0 asm_conf c p)
End

Theorem to_data_conf_inv:
  to_data c p = (c',p') ⇒
  c'.data_conf = c.data_conf ∧
  c'.word_conf = c.word_conf ∧
  c'.word_to_word_conf = c.word_to_word_conf ∧
  c'.stack_conf = c.stack_conf ∧
  c'.lab_conf = c.lab_conf
Proof
  strip_tac
  \\ fs [to_data_def] \\ rpt (pairarg_tac \\ gvs [])
  \\ fs [to_bvi_def] \\ rpt (pairarg_tac \\ gvs [])
  \\ fs [to_bvl_def] \\ rpt (pairarg_tac \\ gvs [])
  \\ fs [to_clos_def] \\ rpt (pairarg_tac \\ gvs [])
  \\ fs [to_flat_def] \\ rpt (pairarg_tac \\ gvs [])
QED

Definition from_livesets_def:
  from_livesets asm_conf ((k,data),c,p) =
  let word_conf = c.word_to_word_conf in
  let (n_oracles,col) = next_n_oracle (LENGTH p) word_conf.col_oracle in
  let alg = word_conf.reg_alg in
  let prog_with_oracles = ZIP (n_oracles,ZIP(data,p)) in
  let p =
    MAP (λ(col_opt,((tree,heu_moves,spillcosts,forced,fs),name_num,arg_count,prog,md)).
      case oracle_colour_ok k col_opt tree prog forced of
        NONE =>
          let cp =
            (case select_reg_alloc alg spillcosts k heu_moves tree forced fs of
              M_success col =>
                (apply_colour (total_colour col) prog)
            | M_failure _ => prog (*cannot happen*)) in
          (name_num,arg_count,remove_must_terminate cp,md)
      | SOME col_prog => (name_num,arg_count,remove_must_terminate col_prog,md)) prog_with_oracles in
  let c = c with word_to_word_conf updated_by (λc. c with col_oracle := col) in
  from_word asm_conf c p
End

Theorem ZIP_MAP_MAP[local]:
  ∀xs. ZIP (MAP f xs, MAP g xs) = MAP (λx. (f x, g x)) xs
Proof
  Induct \\ fs []
QED

Theorem EL_ZIP_MAP[local]:
  ∀p q x.
    x < LENGTH q ∧ x < LENGTH p ⇒
    (EL x (ZIP (q, MAP f p))) = (λ(y,x). (x,f y)) (EL x (ZIP (p,q)))
Proof
  Induct \\ Cases_on ‘q’ \\ fs [] \\ Cases_on ‘x’ \\ fs []
QED

Theorem from_word_0_to_livesets_0:
  from_word_0 asm_conf c p =
  from_livesets asm_conf (to_livesets_0 asm_conf (c,p))
Proof
  simp[to_livesets_0_def,from_word_0_def,from_livesets_def] >>
  simp[word_to_wordTheory.compile_def] >>
  Cases_on ‘next_n_oracle (LENGTH p) c.word_to_word_conf.col_oracle’ >> fs [] >>
  AP_TERM_TAC >>
  match_mp_tac LIST_EQ >>
  conj_tac THEN1 fs [Once MIN_COMM] >>
  fs [] \\ rpt strip_tac >>
  simp[MAP_MAP_o]>>
  simp[EL_MAP,EL_ZIP]>>
  fs [ZIP_MAP_MAP,EL_ZIP_MAP] >>
  rpt(pairarg_tac>>fs[])>>
  fs[full_compile_single_def]>>
  fs [compile_single_def,word_allocTheory.word_alloc_def] >>
  gvs [] >> BasicProvers.EVERY_CASE_TAC>>fs[]
QED

Theorem compile_data_to_word_err:
  data_to_word_err asm_conf c p = SOME msg ⇒
  compile asm_conf c p = INL msg
Proof
  simp [compile_eq_to_target,to_target_def]
QED

Theorem compile_oracle:
  data_to_word_err asm_conf c p = NONE ⇒
  from_livesets asm_conf (to_livesets asm_conf c p) = compile asm_conf c p
Proof
  srw_tac[][FUN_EQ_THM,data_to_word_err_def,
     to_data_def,
     to_bvi_def,
     to_bvl_def,
     to_clos_def,
     to_flat_def,to_livesets_def,to_word_0_def] >>
  fs[compile_def, compile_0_def, to_livesets_0_def]>>
  fs[data_to_wordTheory.compile_err_thm,data_to_wordTheory.compile_def]>>
  qmatch_goalsub_abbrev_tac`word_to_word$compile wconf asm_conf wprog`>>
  `?col p. word_to_word$compile wconf asm_conf wprog = (col,p)`
    by metis_tac[pairTheory.PAIR]>>
  fs[word_to_wordTheory.compile_def]>>
  fs[from_livesets_def,from_word_def,from_stack_def,from_lab_def]>>
  unabbrev_all_tac>>fs[]>>
  rpt (pairarg_tac >> fs []) >>
  rveq>>fs[]>>
  ntac 2 (pop_assum mp_tac)>>
  qpat_abbrev_tac`progs = MAP A B`>>
  qpat_abbrev_tac`progs' = MAP A B`>>
  qsuff_tac `progs = progs'`>>rw[]>>
  unabbrev_all_tac>>
  fs[next_n_oracle_def]>>
  pop_assum mp_tac >>
  IF_CASES_TAC>>
  strip_tac>>rveq>>fs[]>>
  match_mp_tac LIST_EQ>>
  qmatch_goalsub_abbrev_tac`data_to_word$stubs_md _ ++ p2`
  \\ qmatch_goalsub_abbrev_tac`MAP f (data_to_word$stubs_md _)`
  \\ REWRITE_TAC[GSYM MAP_APPEND]
  \\ qpat_abbrev_tac`pp = _ ++ p2`
  \\ simp[MAP_MAP_o]
  \\ rw[]>>
  simp[EL_MAP,MIN_DEF,EL_ZIP,full_compile_single_def,EL_ZIP,LENGTH_TAKE]
  \\ qpat_abbrev_tac`len = _ + LENGTH (data_to_word$stubs_md _)`
  \\ `len = LENGTH pp` by simp[Abbr`pp`,Abbr`p2`]
  \\ qunabbrev_tac`len` \\ fs[] >>
  rw[]>>fs[EL_MAP,EL_ZIP,full_compile_single_def,compile_single_def,Abbr`f`]>>
  rpt(pairarg_tac>>fs[])>>
  fs[word_to_wordTheory.compile_single_def,word_allocTheory.word_alloc_def]>>
  rveq>>fs[]>>
  BasicProvers.EVERY_CASE_TAC>>fs[]
QED

Theorem compile_oracle_word_0:
  compile asm_conf c p =
  case data_to_word_err asm_conf c p of
  | SOME msg => INL msg
  | NONE =>
  let (c,p) = to_word_0 asm_conf c p in
  from_word_0 asm_conf c p
Proof
  CASE_TAC >- (
    simp[GSYM compile_oracle,from_word_0_to_livesets_0,to_livesets_def]>>
    pairarg_tac>>simp[])
  \\ simp [compile_data_to_word_err]
QED

(* TODO delete?
Theorem to_livesets_invariant:
  wc.reg_alg = c.word_to_word_conf.reg_alg ⇒
  to_livesets asm_conf (c with word_to_word_conf:=wc) p =
  let (rcm,c,p) = to_livesets asm_conf c p in
    (rcm,c with word_to_word_conf:=wc,p)
Proof
  srw_tac[][FUN_EQ_THM,
     to_data_def,
     to_bvi_def,
     to_bvl_def,
     to_clos_def,
     to_flat_def,to_livesets_def] >>
  unabbrev_all_tac>>fs[]>>
  rpt(rfs[]>>fs[])
QED

Theorem to_livesets_0_invariant:
  (wc.reg_alg = c.word_to_word_conf.reg_alg) ⇒
  (to_livesets_0 (c with word_to_word_conf:=wc,p) =
  let (rcm,c,p) = to_livesets_0 (c,p) in
    (rcm,c with word_to_word_conf:=wc,p))
Proof
  rw[FUN_EQ_THM,to_livesets_0_def]
QED
*)

Theorem to_data_change_config:
   to_data c1 prog = (c1',prog') ⇒
   c2.source_conf = c1.source_conf ∧
   c2.clos_conf = c1.clos_conf ∧
   c2.bvl_conf = c1.bvl_conf
   ⇒
   to_data c2 prog =
     (c2 with <| source_conf := c1'.source_conf;
                 clos_conf := c1'.clos_conf;
                 bvl_conf := c1'.bvl_conf |>,
      prog')
Proof
  rw[to_data_def,to_bvi_def,to_bvl_def,to_clos_def,to_flat_def]
  \\ rpt (pairarg_tac \\ fs[]) \\ rw[] \\ fs[] \\ rfs[] \\ rveq \\ fs[] \\ rfs[] \\ rveq \\ fs[]
  \\ simp[config_component_equality]
QED

Definition ensure_fp_conf_ok_def:
  ensure_fp_conf_ok asm_c c =
  c with <|has_fp_ops := (1 < asm_c.fp_reg_count);
          has_fp_tern := (asm_c.ISA = ARMv7 ∧ 2 < asm_c.fp_reg_count)|>
End

Overload bvl_inline_compile_prog[local] = ``bvl_inline$compile_prog``
Overload bvi_tailrec_compile_prog[local] = ``bvi_tailrec$compile_prog``
Overload bvi_to_data_compile_prog[local] = ``bvi_to_data$compile_prog``
Overload bvl_to_bvi_compile_prog[local] = ``bvl_to_bvi$compile_prog``
Overload bvl_to_bvi_compile_inc[local] = ``bvl_to_bvi$compile_inc``
Overload bvl_to_bvi_compile[local] = ``bvl_to_bvi$compile``
Overload bvi_to_data_compile[local] = ``bvi_to_data$compile``
Overload bvi_let_compile[local] = ``bvi_let$compile``
Overload bvl_const_compile[local] = ``bvl_const$compile``
Overload bvl_handle_compile[local] = ``bvl_handle$compile``
Overload bvl_inline_compile_inc[local] = ``bvl_inline$compile_inc``
Overload bvl_to_bvi_compile_exps[local] = ``bvl_to_bvi$compile_exps``
Overload flat_to_clos_inc_compile[local] = ``flat_to_clos$inc_compile_decs``
Overload stack_remove_prog_comp[local] = ``stack_remove$prog_comp``
Overload stack_alloc_prog_comp[local] = ``stack_alloc$prog_comp``
Overload stack_names_prog_comp[local] = ``stack_names$prog_comp``

Datatype:
  backend_progs =
  <| env_id : num # num
   ; source_prog : ast$dec list
   ; flat_prog : flatLang$exp list
   ; clos_prog : closLang$exp list # (num # num # closLang$exp # metadata) list
   ; bvl_prog : (num # num # bvl$exp # metadata) list
   ; bvi_prog : (num # num # bvi$exp # metadata) list
   ; data_prog : (num # num # dataLang$prog # metadata) list
   ; word_prog : (num # num # wordLang$prog # metadata) list
   ; stack_prog : (num # stackLang$prog # metadata) list
   ; cur_bm : num list
   ; lab_prog : labLang$prog
   ; target_prog : (mlstring # num list) option
   |>
End

Definition empty_progs_def:
  empty_progs = <| env_id := (0, 0); source_prog := []; flat_prog := [];
    clos_prog := ([], []); bvl_prog := []; bvi_prog := [];
    data_prog := []; word_prog := []; stack_prog := []; cur_bm := [];
    lab_prog := []; target_prog := SOME («», []) |>
End

Definition keep_progs_def:
  keep_progs k ps = (case k of T => ps | _ => [])
End

Definition compile_inc_progs_def:
  compile_inc_progs k asm_conf c p_tup =
    let (env_id,p) = p_tup in
    let ps = empty_progs with <| env_id := env_id; source_prog := p |> in
    let p = source_eval_init$inc_compile_decs p in
    let p = source_to_source$inc_compile p in
    let (c',p) = source_to_flat$inc_compile env_id c.source_conf p in
    let ps = ps with <| flat_prog := keep_progs k p |> in
    let c = c with source_conf := c' in
    let p = flat_to_clos_inc_compile p in
    let ps = ps with
      <| clos_prog := (keep_progs k ## keep_progs k) p |> in
    let (c',p) = clos_to_bvl_compile_inc c.clos_conf p in
    let c = c with clos_conf := c' in
    let ps = ps with <| bvl_prog := keep_progs k p |> in
    let (c', p) = bvl_to_bvi_compile_inc_all c.bvl_conf p in
    let c = c with <| bvl_conf := c' |> in
    let ps = ps with <| bvi_prog := keep_progs k p |> in
    let p = bvi_to_data_compile_prog p in
    let ps = ps with <| data_prog := keep_progs k p |> in
    let dc = ensure_fp_conf_ok asm_conf c.data_conf in
    let err = SND (compile_parts dc p) in
    let p = MAP (compile_part dc) p in
    let reg_count1 = asm_conf.reg_count - (5 + LENGTH asm_conf.avoid_regs) in
    let p = MAP (\p. full_compile_single (isa_bits asm_conf) asm_conf.two_reg_arith reg_count1
        c.word_to_word_conf.reg_alg asm_conf (p, NONE)) p in
    let ps = ps with <| word_prog := keep_progs k p |> in
    let bm0 = c.word_conf.bitmaps_length in
    let (p, fs, bm) = compile_word_to_stack asm_conf c.stack_conf.perf_calls reg_count1 p (Nil, bm0) in
    let cur_bm = append (FST bm) in
    let c = c with word_conf := (c.word_conf with bitmaps_length := SND bm) in
    let ps = ps with <| stack_prog := keep_progs k p ; cur_bm := cur_bm |> in
    let reg_count2 = asm_conf.reg_count - (3 + LENGTH asm_conf.avoid_regs) in
    let p = stack_to_lab$compile_no_stubs (arch_wordsize asm_conf.ISA)
        c.stack_conf.reg_names c.stack_conf.jump asm_conf.addr_offset
        reg_count2 p in
    let ps = ps with <| lab_prog := keep_progs k p |> in
    let target = lab_to_target$compile asm_conf c.lab_conf (p:labLang$prog) in
    let ps = ps with <| target_prog :=
        (case err of
         | SOME _ => NONE
         | NONE => OPTION_MAP
             (\(bytes, _). (implode (ws_to_chars bytes), cur_bm)) target) |> in
    let c = c with lab_conf updated_by (case target of NONE => I
        | SOME (_, c') => K c') in
    (c, ps)
End

(* the incremental compiler used by Eval: INR of the new config and the
   code and data, or INL of an error message; the message comes from
   data_to_word, or else from the assembler *)
Definition compile_inc_progs_for_eval_def:
  compile_inc_progs_for_eval asm_conf x =
  let (env_id, c', decs) = x in
  let (c'', ps) = compile_inc_progs T asm_conf c' (env_id, decs) in
    case ps.target_prog of
    | SOME (bs, ws) =>
        INR (c'', bs, MAP (upper_n2w (arch_wordsize asm_conf.ISA)) (ws:num list))
    | NONE =>
        INL (case SND (compile_parts (ensure_fp_conf_ok asm_conf c'.data_conf)
                         ps.data_prog) of
             | SOME msg => msg
             | NONE => lab_to_target$assemble_error (asm_assembler asm_conf)
                         asm_conf c'.lab_conf ps.lab_prog)
End

Theorem to_word_0_invariant:
  (wc.reg_alg = c.word_to_word_conf.reg_alg) ⇒
  ((to_word_0 asm_conf (c with word_to_word_conf:=wc) p) =
  let (c,p) = to_word_0 asm_conf c p in
    (c with word_to_word_conf:=wc,p))
Proof
  srw_tac[][FUN_EQ_THM,
     to_data_def,
     to_bvi_def,
     to_bvl_def,
     to_clos_def,
     to_flat_def,to_livesets_def,to_word_0_def] >>
  unabbrev_all_tac>>fs[]>>
  rpt(rfs[]>>fs[])
QED

Theorem compile_inc_progs_for_eval_eq:
  compile_inc_progs_for_eval asm_conf (env_id,c,p) =
    let p = source_eval_init$inc_compile_decs p in
    let p = source_to_source$inc_compile p in
    let (c',p) = source_to_flat$inc_compile env_id c.source_conf p in
    let _ = empty_ffi «finished: source_to_flat» in
    let c = c with source_conf := c' in
    let p = flat_to_clos_inc_compile p in
    let _ = empty_ffi «finished: flat_to_clos» in
    let (c',p) = clos_to_bvl_compile_inc c.clos_conf p in
    let _ = empty_ffi «finished: clos_to_bvl» in
    let c = c with clos_conf := c' in
    let (c', p) = bvl_to_bvi_compile_inc_all c.bvl_conf p in
    let _ = empty_ffi «finished: bvl_to_bvi» in
    let c = c with <| bvl_conf := c' |> in
    let p = bvi_to_data_compile_prog p in
    let _ = empty_ffi «finished: bvi_to_data» in
    let dc = ensure_fp_conf_ok asm_conf c.data_conf in
    let (p,err) = compile_parts dc p in
    case err of SOME msg => INL msg | NONE =>
    let reg_count1 = asm_conf.reg_count - (5 + LENGTH asm_conf.avoid_regs) in
    let p = MAP (\p. full_compile_single_for_eval (isa_bits asm_conf) asm_conf.two_reg_arith reg_count1
        c.word_to_word_conf.reg_alg asm_conf (p, NONE)) p in
    let _ = empty_ffi «finished: data_to_word» in
    let bm0 = c.word_conf.bitmaps_length in
    let (p, fs, bm) = compile_word_to_stack asm_conf c.stack_conf.perf_calls reg_count1 p (Nil, bm0) in
    let _ = empty_ffi «finished: word_to_stack» in
    let cur_bm = append (FST bm) in
    let c = c with word_conf := (c.word_conf with bitmaps_length := SND bm) in
    let reg_count2 = asm_conf.reg_count - (3 + LENGTH asm_conf.avoid_regs) in
    let p = stack_to_lab$compile_no_stubs (arch_wordsize asm_conf.ISA)
        c.stack_conf.reg_names c.stack_conf.jump asm_conf.addr_offset
        reg_count2 p in
    let _ = empty_ffi «finished: stack_to_lab» in
    let target = lab_to_target$compile asm_conf c.lab_conf (p:labLang$prog) in
    let _ = empty_ffi «finished: lab_to_target» in
      case target of
      | NONE => INL (lab_to_target$assemble_error (asm_assembler asm_conf)
                       asm_conf c.lab_conf p)
      | SOME (bytes,c') =>
          INR (c with lab_conf := c',implode (ws_to_chars bytes),
               MAP (upper_n2w (arch_wordsize asm_conf.ISA)) (cur_bm:num list))
Proof
  fs [compile_inc_progs_for_eval_def,compile_inc_progs_def, full_compile_single_for_eval_eq,
      GSYM data_to_wordTheory.FST_compile_parts]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ Cases_on ‘err’ \\ gvs [keep_progs_def]
  \\ qmatch_goalsub_abbrev_tac ‘lab_to_target$compile asm_conf c.lab_conf lp’
  \\ Cases_on ‘lab_to_target$compile asm_conf c.lab_conf lp’ \\ simp []
  \\ rename1 ‘_ = SOME y’ \\ PairCases_on ‘y’ \\ simp []
QED

Definition ffinames_to_string_list_def:
  (ffinames_to_string_list [] = []) ∧
  (ffinames_to_string_list ((ExtCall s)::rest) =
    s::(ffinames_to_string_list rest)) ∧
  (ffinames_to_string_list ((SharedMem _)::rest) =
    ffinames_to_string_list rest)
End

Definition set_oracle_def:
  set_oracle c oracle =
    c with
    word_to_word_conf := c.word_to_word_conf with col_oracle := oracle
End
