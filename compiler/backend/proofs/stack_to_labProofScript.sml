(*
  Correctness proof for stack_to_lab
*)
Theory stack_to_labProof
Libs
  preamble
Ancestors
  wordSem
  data_to_word_gcProof[qualified] word_to_stackProof[qualified]
  wordSem[qualified] wordProps
  stack_namesProof stack_rawcallProof[qualified]
  stack_allocProof stack_removeProof stack_to_lab
  stackSem stackProps stack_alloc  labSem labProps semanticsProps

val _ = temp_delsimps ["NORMEQ_CONV"]
val _ = temp_delsimps ["lift_disj_eq", "lift_imp_disj"]
val _ = temp_delsimps ["fromAList_def", "domain_union",
                       "domain_inter", "domain_difference",
                       "domain_map", "sptree.map_def", "sptree.lookup_rwts",
                       "sptree.insert_notEmpty", "sptree.isEmpty_union"]
val _ = diminish_srw_ss ["ABBREV"]

val get_labels_def = stackSemTheory.get_labels_def;
val get_reg_value_def = targetSemTheory.get_reg_value_def;

(* val _ = set_prover (fn (tm,_) => mk_thm([],tm)); remove *)

Overload Loc = “wordSem$Loc”

(* -- labels -- *)

Theorem MAP_prog_to_section_FST[local]:
  MAP (λs. case s of Section n v _ => n) (MAP (prog_to_section hr) prog) =
  MAP FST prog
Proof
  simp [MAP_MAP_o,o_DEF,MAP_EQ_f,FORALL_PROD,prog_to_section_def]
  \\ rpt strip_tac \\ pairarg_tac \\ fs []
QED

Theorem MAP_prog_to_section_Section_num:
    MAP Section_num (MAP (prog_to_section hr) prog) =
  MAP FST prog
Proof
  simp [MAP_MAP_o,o_DEF,MAP_EQ_f,FORALL_PROD,prog_to_section_def]
  \\ rpt strip_tac \\ pairarg_tac \\ fs []
QED

Definition labels_ok_def:
  labels_ok (code:labLang$prog) ⇔
  (*Section names are distinct*)
  ALL_DISTINCT (MAP (λs. case s of Section n _ _ => n) code) ∧
  EVERY (λs. case s of Section n bs _ =>
    sec_labels_ok s ∧ ALL_DISTINCT (extract_labels bs)) code
End

Theorem labels_ok_imp:
   ∀code.
   labels_ok code ⇒
   EVERY sec_labels_ok code ∧
   ALL_DISTINCT (MAP Section_num code) ∧
   EVERY (ALL_DISTINCT o extract_labels o Section_blocks) code
Proof
  rw[labels_ok_def, EVERY_MEM]
  >- (first_x_assum drule \\ Cases_on `e` \\ simp[])
  >- (
    qmatch_asmsub_abbrev_tac `ALL_DISTINCT (MAP ff _)`
    \\ `ff = Section_num` by (simp[Abbr`ff`, FUN_EQ_THM] \\ Cases \\ simp[])
    \\ fs[])
  \\ first_x_assum drule \\ Cases_on `e` \\ simp[]
QED

(* the labels that items define *)
Definition item_labels_def:
  item_labels [] = [] ∧
  item_labels (Lbl m :: xs) = m :: item_labels xs ∧
  item_labels (Ins i :: xs) = item_labels xs ∧
  item_labels (Trm t c :: xs) = item_labels xs
End

Theorem item_labels_append[simp]:
  ∀xs ys. item_labels (xs ++ ys) = item_labels xs ++ item_labels ys
Proof
  Induct \\ simp[item_labels_def] \\ Cases \\ simp[item_labels_def]
QED

Theorem item_labels_compile_jump[simp]:
  item_labels (compile_jump d c :: xs) = item_labels xs
Proof
  Cases_on `d` \\ simp[compile_jump_def, item_labels_def]
QED

Theorem extract_labels_blocks_aux:
  ∀xs lo acc.
    extract_labels (blocks_aux lo acc xs) =
    (case lo of NONE => [] | SOME l => [l]) ++ item_labels xs
Proof
  Induct \\ simp[blocks_aux_def, item_labels_def]
  >- (Cases_on `lo` \\ simp[])
  \\ Cases \\ rw[blocks_aux_def, item_labels_def] \\ Cases_on `lo` \\ gvs[]
QED

Theorem blocks_aux_SOME:
  ∀xs l acc. ∃b t c rest. blocks_aux (SOME l) acc xs = Block (SOME l) b t c :: rest
Proof
  Induct \\ simp[blocks_aux_def] \\ Cases \\ fs[blocks_aux_def]
QED

Theorem flatten_labels:
  ∀hr t p n nl cs bs.
    EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels p) ∧
    ALL_DISTINCT (extract_labels p) ∧ ¬t ∧ next_lab p 2 ≤ nl ⇒
    let (cp,nr,nl') = flatten hr t p n nl cs bs in
      ALL_DISTINCT (item_labels (append cp)) ∧
      (∀l. MEM l (item_labels (append cp)) ⇒
           MEM (n,l) (extract_labels p) ∨ nl ≤ l ∧ l < nl') ∧
      nl ≤ nl'
Proof
  recInduct flatten_ind \\ rpt gen_tac \\ strip_tac \\ rpt gen_tac
  \\ Cases_on `p`
  >~ [`Seq p1 p2`]
  >- (
    strip_tac \\ gvs[]
    \\ qpat_x_assum `next_lab _ 2 ≤ _` mp_tac \\ simp[Once next_lab_thm] \\ strip_tac
    \\ fs[stackPropsTheory.extract_labels_def, ALL_DISTINCT_APPEND]
    \\ simp[Once flatten_def]
    \\ `∃xs nr1 m1. flatten hr F p1 n m conts breaks = (xs,nr1,m1)` by metis_tac[PAIR]
    \\ `∃ys nr2 m2. flatten hr F p2 n m1 conts breaks = (ys,nr2,m2)` by metis_tac[PAIR]
    \\ fs[ALL_DISTINCT_APPEND]
    \\ rpt conj_tac \\ rpt strip_tac \\ res_tac
    \\ rpt (qpat_x_assum `_ ∨ _` mp_tac) \\ rw[]
    \\ imp_res_tac extract_labels_next_lab \\ fs[]
    \\ metis_tac[])
  >~ [`If c r ri p1 p2`]
  >- (
    strip_tac \\ gvs[]
    \\ qpat_x_assum `next_lab _ 2 ≤ _` mp_tac \\ simp[Once next_lab_thm] \\ strip_tac
    \\ fs[stackPropsTheory.extract_labels_def, ALL_DISTINCT_APPEND]
    \\ simp[Once flatten_def]
    \\ `∃xs nr1 m1. flatten hr F p1 n m conts breaks = (xs,nr1,m1)` by metis_tac[PAIR]
    \\ `∃ys nr2 m2. flatten hr F p2 n m1 conts breaks = (ys,nr2,m2)` by metis_tac[PAIR]
    \\ fs[]
    \\ rw[] \\ fs[item_labels_def, ALL_DISTINCT_APPEND]
    \\ rpt conj_tac \\ rpt strip_tac \\ res_tac
    \\ rpt (qpat_x_assum `_ ∨ _` mp_tac) \\ rw[]
    \\ imp_res_tac extract_labels_next_lab \\ fs[]
    \\ metis_tac[])
  >~ [`Loop p1`]
  >- (
    strip_tac \\ gvs[]
    \\ qpat_x_assum `next_lab _ 2 ≤ _` mp_tac \\ simp[Once next_lab_thm] \\ strip_tac
    \\ fs[stackPropsTheory.extract_labels_def]
    \\ simp[Once flatten_def]
    \\ `∃xs nr1 m1. flatten hr F p1 n (m+2) (m::conts) ((m+1)::breaks) = (xs,nr1,m1)`
         by metis_tac[PAIR]
    \\ fs[]
    \\ rw[] \\ fs[item_labels_def, ALL_DISTINCT_APPEND]
    \\ rpt conj_tac \\ rpt strip_tac \\ res_tac
    \\ rpt (qpat_x_assum `_ ∨ _` mp_tac) \\ rw[]
    \\ imp_res_tac extract_labels_next_lab \\ fs[])
  >~ [`Call ret dest handler live`]
  >- (
    strip_tac \\ gvs[]
    \\ qpat_x_assum `next_lab _ 2 ≤ _` mp_tac \\ simp[Once next_lab_thm] \\ strip_tac
    \\ Cases_on `ret`
    >- (
      once_rewrite_tac [flatten_def]
      \\ Cases_on `dest` \\ simp[compile_jump_def, item_labels_def])
    \\ rename1 `SOME rr` \\ PairCases_on `rr` \\ fs[stackPropsTheory.extract_labels_def]
    \\ `∃xs nr1 m1. flatten hr F rr0 n m conts breaks = (xs,nr1,m1)` by metis_tac[PAIR]
    \\ Cases_on `handler` \\ fs[]
    >- (
      once_rewrite_tac [flatten_def] \\ simp[]
      \\ Cases_on `dest` \\ fs[compile_jump_def, item_labels_def]
      \\ rpt conj_tac \\ rpt strip_tac \\ res_tac \\ gvs[])
    \\ rename1 `stackLang$Call _ _ (SOME hh)` \\ PairCases_on `hh` \\ gvs[]
    \\ `∃ys nr2 m2. flatten hr F hh0 hh1 m1 conts breaks = (ys,nr2,m2)` by metis_tac[PAIR]
    \\ once_rewrite_tac [flatten_def] \\ simp[] \\ Cases_on `nr1`
    \\ Cases_on `dest` \\ fs[compile_jump_def, item_labels_def, ALL_DISTINCT_APPEND]
    \\ rpt conj_tac \\ rpt strip_tac \\ res_tac
    \\ rpt (qpat_x_assum `_ ∨ _` mp_tac) \\ rw[]
    \\ imp_res_tac extract_labels_next_lab \\ fs[MAX_DEF]
    \\ metis_tac[])
  \\ simp[Once flatten_def] \\ every_case_tac \\ simp[item_labels_def]
QED

Theorem flatten_T_F:
  ¬is_Seq p ⇒ flatten hr T p n m cs bs = flatten hr F p n m cs bs
Proof
  Cases_on `p` \\ simp[is_Seq_def] \\ once_rewrite_tac [flatten_def] \\ simp[]
QED

Theorem prog_to_section_labels_ok:
  EVERY (λ(n,p,md).
           let labs = extract_labels p in
             EVERY (λ(l1,l2).l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) labs ∧
             ALL_DISTINCT labs) prog ∧
  ALL_DISTINCT (MAP FST prog) ⇒
  labels_ok (MAP (prog_to_section hr) prog)
Proof
  strip_tac
  \\ fs[labels_ok_def, MAP_prog_to_section_FST, Once EVERY_MEM, FORALL_PROD,
        MEM_MAP, PULL_EXISTS]
  \\ rw[] \\ rename1 `MEM (name,body,md) prog`
  \\ first_x_assum drule \\ simp[] \\ strip_tac
  \\ simp[prog_to_section_def] \\ pairarg_tac \\ simp[]
  \\ qmatch_goalsub_abbrev_tac `blocks_aux (SOME 0) [] its`
  \\ qspecl_then [`its`, `0`, `[]`] strip_assume_tac blocks_aux_SOME
  \\ qspecl_then [`its`, `SOME 0`, `[]`] mp_tac extract_labels_blocks_aux
  \\ simp[] \\ strip_tac \\ simp[Abbr`its`, item_labels_def]
  \\ `2 ≤ next_lab body 2` by simp[Once next_lab_EQ_MAX, MAX_DEF]
  \\ Cases_on `is_Seq body`
  >- (
    Cases_on `body` \\ fs[is_Seq_def]
    \\ rename1 `Seq p1 p2`
    \\ qpat_x_assum `flatten hr T _ _ _ _ _ = _` (mp_tac o ONCE_REWRITE_RULE [flatten_def])
    \\ simp[]
    \\ `∃xs nr1 m1. flatten hr F p1 name (next_lab (Seq p1 p2) 2) [] [] = (xs,nr1,m1)`
         by metis_tac[PAIR]
    \\ `∃ys nr2 m2. flatten hr F p2 name m1 [] [] = (ys,nr2,m2)` by metis_tac[PAIR]
    \\ simp[] \\ strip_tac \\ gvs[]
    \\ fs[stackPropsTheory.extract_labels_def, ALL_DISTINCT_APPEND]
    \\ `next_lab p1 2 ≤ next_lab (Seq p1 p2) 2 ∧ next_lab p2 2 ≤ next_lab (Seq p1 p2) 2`
         by (qspec_then `Seq p1 p2` mp_tac next_lab_thm \\ simp[MAX_DEF])
    \\ qspecl_then [`hr`,`F`,`p1`,`name`,`next_lab (Seq p1 p2) 2`,`[]`,`[]`] mp_tac flatten_labels
    \\ fs[] \\ strip_tac
    \\ `next_lab p2 2 ≤ m1` by fs[]
    \\ qspecl_then [`hr`,`F`,`p2`,`name`,`m1`,`[]`,`[]`] mp_tac flatten_labels
    \\ fs[] \\ strip_tac
    \\ fs[item_labels_def, ALL_DISTINCT_APPEND, EVERY_MEM, FORALL_PROD]
    \\ rpt strip_tac \\ res_tac
    \\ rpt (qpat_x_assum `_ ∨ _` mp_tac) \\ rw[]
    \\ res_tac \\ imp_res_tac extract_labels_next_lab \\ fs[])
  \\ fs[flatten_T_F]
  \\ qspecl_then [`hr`,`F`,`body`,`name`,`next_lab body 2`,`[]`,`[]`] mp_tac flatten_labels
  \\ fs[] \\ strip_tac
  \\ fs[ALL_DISTINCT_APPEND, EVERY_MEM, FORALL_PROD]
  \\ rpt strip_tac \\ res_tac
  \\ rpt (qpat_x_assum `_ ∨ _` mp_tac) \\ rw[]
  \\ res_tac \\ fs[]
QED

(* -- running labLang code from a position --

   A position (b,t,c,bs) is the rest of the current block's body, its
   terminator, its cutset, and the blocks after it. lab_cont runs from a position
   and then continues at the top level. The target-neutral instance
   never sets a flag, so entering a block (which forgets the flags) is
   the identity in the states of this proof. *)

Definition lab_cont_def:
  lab_cont p s =
    case run_from asm_instance p s of
    | (NextBlock l, s1) => asm_evaluate (s1 with pc := l)
    | (Stop r, s1) => (r, s1)
End

Theorem clear_flags_id:
  (s:('a,'c,'ffi,inst,asm_cond) labSem$state).ds.flags = FEMPTY ⇒ clear_flags s = s
Proof
  simp[clear_flags_def, labSemTheory.state_component_equality,
       labSemTheory.dstate_component_equality]
QED

Theorem lab_cont_Ins:
  lab_cont (i::b,t,c,bs) (s:('a,'c,'ffi,inst,asm_cond) labSem$state) =
    case exec_instr asm_instance i s of
    | (NONE, s1) => lab_cont (b,t,c,bs) s1
    | (SOME r, s1) => (r, s1)
Proof
  simp[lab_cont_def, run_from_def, run_body_def]
  \\ Cases_on `exec_instr asm_instance i s` \\ rename1 `_ = (r0,s0)`
  \\ Cases_on `r0` \\ simp[]
QED

Theorem lab_cont_enter:
  (s:('a,'c,'ffi,inst,asm_cond) labSem$state).ds.flags = FEMPTY ⇒
  lab_cont ([],FallThrough,c0,Block lo b t c :: bs) s = lab_cont (b,t,c,bs) s
Proof
  simp[lab_cont_def, run_from_def, run_body_def, step_term_def,
       run_blocks_Block, clear_flags_id]
QED

Theorem lab_cont_Trm:
  lab_cont ([],tm,c,bs) (s:('a,'c,'ffi,inst,asm_cond) labSem$state) =
    case step_term asm_instance tm c s of
    | (NONE, s2) => lab_cont ([],FallThrough,NONE,bs) s2
    | (SOME (NextBlock l), s2) => asm_evaluate (s2 with pc := l)
    | (SOME (Stop r), s2) => (r, s2)
Proof
  simp[lab_cont_def, run_from_def, run_body_def]
  \\ Cases_on `step_term asm_instance tm c s` \\ rename1 `_ = (r0,s0)`
  \\ Cases_on `r0` \\ simp[step_term_def]
  \\ rename1 `SOME nx` \\ Cases_on `nx` \\ simp[]
QED

Theorem asm_evaluate_fetch:
  fetch l code = SOME (Block lo b t c :: bs) ∧
  (s:('a,'c,'ffi,inst,asm_cond) labSem$state).code = code ∧ s.pc = l ∧
  s.ds.flags = FEMPTY ⇒
  asm_evaluate s = lab_cont (b,t,c,bs) s
Proof
  rw[Once evaluate_def, run_blocks_Block, lab_cont_def, clear_flags_id]
QED

(* "the items xs are installed from position p to position q in
   section n": this mirrors blocks_aux. After a terminator, or before
   the first item of an unlabelled block, a position may sit between
   two blocks. *)
Definition installed_def:
  (installed n [] p q code ⇔ p = q) ∧
  (installed n (Ins i :: xs) (b,t,c,bs) q code ⇔
     (∃b'. b = i :: b' ∧ installed n xs (b',t,c,bs) q code) ∨
     (b = [] ∧ t = FallThrough ∧
      ∃b1 t1 c1 bs1. bs = Block NONE (i::b1) t1 c1 :: bs1 ∧
                     installed n xs (b1,t1,c1,bs1) q code)) ∧
  (installed n (Lbl m :: xs) (b,t,c,bs) q code ⇔
     b = [] ∧ t = FallThrough ∧
     ∃b1 t1 c1 bs1. bs = Block (SOME m) b1 t1 c1 :: bs1 ∧
                    fetch (Lab n m) code = SOME bs ∧
                    installed n xs (b1,t1,c1,bs1) q code) ∧
  (installed n (Trm tm tc :: xs) (b,t,c,bs) q code ⇔
     b = [] ∧
     ((t = tm ∧ c = tc ∧ installed n xs ([],FallThrough,NONE,bs) q code) ∨
      (t = FallThrough ∧
       ∃bs1. bs = Block NONE [] tm tc :: bs1 ∧
             installed n xs ([],FallThrough,NONE,bs1) q code)))
End

Theorem installed_append:
  ∀xs p r. installed n (xs ++ ys) p r code ⇔
           ∃q. installed n xs p q code ∧ installed n ys q r code
Proof
  Induct \\ simp[installed_def]
  \\ Cases \\ rpt gen_tac \\ PairCases_on `p` \\ simp[installed_def]
  \\ metis_tac[]
QED

Theorem installed_CONS:
  installed n (x::y::ys) p r code ⇔
  ∃q. installed n [x] p q code ∧ installed n (y::ys) q r code
Proof
  simp[Once (GSYM installed_append)]
QED

Theorem installed_CONS_imp:
  installed n (x::xs) p r code ⇒
  ∃q. installed n [x] p q code ∧ installed n xs q r code
Proof
  `x::xs = [x] ++ xs` by simp[] \\ pop_assum SUBST1_TAC
  \\ rewrite_tac[installed_append]
QED

Theorem find_section_append:
  ∀code. find_section n code = SOME x ⇒ find_section n (code ++ more) = SOME x
Proof
  Induct \\ simp[find_section_def] \\ Cases \\ rw[find_section_def]
QED

Theorem fetch_append:
  fetch (Lab n m) code = SOME bs ⇒ fetch (Lab n m) (code ++ more) = SOME bs
Proof
  simp[fetch_def, AllCaseEqs()] \\ metis_tac[find_section_append]
QED

Theorem installed_mono:
  ∀xs p q. installed n xs p q code ⇒ installed n xs p q (code ++ more)
Proof
  Induct \\ simp[installed_def]
  \\ Cases \\ rpt gen_tac \\ PairCases_on `p` \\ simp[installed_def]
  \\ metis_tac[fetch_append]
QED

(* running across one installed item *)
Theorem installed_Ins_run:
  installed n [Ins i] p q code ∧ (s:('a,'c,'ffi,inst,asm_cond) labSem$state).ds.flags = FEMPTY ⇒
  lab_cont p s =
    case exec_instr asm_instance i s of
    | (NONE, s1) => lab_cont q s1
    | (SOME r, s1) => (r, s1)
Proof
  PairCases_on `p` \\ rw[installed_def]
  \\ simp[lab_cont_enter, lab_cont_Ins]
QED

Theorem installed_Lbl_run:
  installed n [Lbl m] p q code ∧ (s:('a,'c,'ffi,inst,asm_cond) labSem$state).ds.flags = FEMPTY ⇒
  lab_cont p s = lab_cont q s ∧
  ∃b t c bs. fetch (Lab n m) code = SOME (Block (SOME m) b t c :: bs) ∧ q = (b,t,c,bs)
Proof
  PairCases_on `p` \\ rw[installed_def] \\ simp[lab_cont_enter]
QED

(* a label is entered by a jump to it *)
Theorem installed_Lbl_CONS:
  installed n (Lbl m :: xs) p q code ⇒
  ∃b t c bs. fetch (Lab n m) code = SOME (Block (SOME m) b t c :: bs) ∧
             installed n xs (b,t,c,bs) q code
Proof
  PairCases_on `p` \\ rw[installed_def] \\ simp[]
QED

Theorem installed_Trm_run:
  installed n [Trm tm c] p q code ∧ (s:('a,'c,'ffi,inst,asm_cond) labSem$state).ds.flags = FEMPTY ⇒
  lab_cont p s =
    case step_term asm_instance tm c s of
    | (NONE, s2) => lab_cont q s2
    | (SOME (NextBlock l), s2) => asm_evaluate (s2 with pc := l)
    | (SOME (Stop r), s2) => (r, s2)
Proof
  PairCases_on `p` \\ rw[installed_def] \\ simp[lab_cont_enter]
  \\ CONV_TAC (LHS_CONV (REWR_CONV lab_cont_Trm)) \\ simp[]
QED

(* the jump of a call reaches the first block of the callee *)
Theorem installed_compile_jump:
  installed n [compile_jump dest c] p q code ∧
  find_code dest regs scode = SOME prog ⇒
  ∃d md. lookup d scode = SOME (prog,md) ∧
    ∀s:('a,'c,'ffi,inst,asm_cond) labSem$state.
      s.ds.flags = FEMPTY ∧
      (∀r v. FLOOKUP regs r = SOME v ⇒ FLOOKUP s.ds.regs r = SOME v) ⇒
      lab_cont p s = if s.clock = 0 then (TimeOut,s)
                     else asm_evaluate (cut_regs c (dec_clock s) with pc := Lab d 0)
Proof
  Cases_on `dest`
  \\ simp[compile_jump_def, stackSemTheory.find_code_def, AllCaseEqs(),
          PULL_EXISTS, FORALL_PROD]
  \\ rpt strip_tac \\ gvs[]
  \\ first_assum (irule_at Any) \\ rpt strip_tac \\ res_tac
  \\ drule_then (simp o single) installed_Trm_run
  \\ simp[step_term_def, goto_def, get_reg_def]
  \\ Cases_on `s.clock = 0` \\ simp[]
QED

(* the position reached by blocks_aux after the instructions acc *)
Definition blocks_pos_def:
  blocks_pos lo acc zs =
    if lo = NONE ∧ acc = [] then ([], FallThrough, NONE, blocks_aux NONE [] zs)
    else case blocks_aux lo acc zs of
         | Block _ body t c :: rest => (DROP (LENGTH acc) body, t, c, rest)
         | [] => ([], FallThrough, NONE, [])
End

Theorem blocks_aux_shape:
  ∀zs lo acc. ¬(lo = NONE ∧ acc = []) ⇒
    ∃b t c rest. blocks_aux lo acc zs = Block lo (REVERSE acc ++ b) t c :: rest
Proof
  Induct \\ simp[blocks_aux_def] \\ Cases \\ rw[blocks_aux_def, NULL_EQ]
  \\ first_x_assum (qspecl_then [`lo`,`i::acc`] mp_tac) \\ simp[]
  \\ strip_tac \\ simp[] \\ metis_tac[APPEND_ASSOC, APPEND]
QED

Theorem blocks_aux_split:
  ∀pre lo acc. ∃bpre.
    blocks_aux lo acc (pre ++ Lbl m :: post) = bpre ++ blocks_aux (SOME m) [] post ∧
    extract_labels bpre = (case lo of NONE => [] | SOME l => [l]) ++ item_labels pre
Proof
  Induct
  >- (
    rpt gen_tac \\ Cases_on `lo = NONE ∧ acc = []`
    >- (qexists_tac `[]` \\ fs[blocks_aux_def, item_labels_def])
    \\ qexists_tac `[Block lo (REVERSE acc) FallThrough NONE]`
    \\ Cases_on `lo` \\ fs[blocks_aux_def, NULL_EQ, item_labels_def])
  \\ Cases
  >- (
    rpt gen_tac
    \\ first_x_assum (qspecl_then [`lo`,`i::acc`] strip_assume_tac)
    \\ qexists_tac `bpre` \\ fs[blocks_aux_def, item_labels_def])
  >- (
    rpt gen_tac
    \\ first_x_assum (qspecl_then [`SOME n`,`[]`] strip_assume_tac)
    \\ rw[blocks_aux_def, NULL_EQ, item_labels_def]
    >- (qexists_tac `bpre` \\ fs[])
    \\ qexists_tac `Block lo (REVERSE acc) FallThrough NONE :: bpre` \\ Cases_on `lo` \\ fs[])
  \\ rpt gen_tac
  \\ first_x_assum (qspecl_then [`NONE`,`[]`] strip_assume_tac)
  \\ rw[blocks_aux_def, item_labels_def]
  \\ rename1 `Block lo (REVERSE acc) t c`
  \\ qexists_tac `Block lo (REVERSE acc) t c :: bpre` \\ Cases_on `lo` \\ fs[]
QED

Theorem find_block_append:
  ∀bpre. ¬MEM m (extract_labels bpre) ⇒
         find_block m (bpre ++ rest) = find_block m rest
Proof
  Induct \\ simp[] \\ Cases \\ rename1 `Block lo b t c`
  \\ Cases_on `lo` \\ rw[find_block_def]
QED

Theorem installed_blocks_pos:
  ∀xs lo acc ys.
    (∀pre m post. xs = pre ++ Lbl m :: post ⇒
       fetch (Lab n m) code = SOME (blocks_aux (SOME m) [] (post ++ ys))) ⇒
    ∃q. installed n xs (blocks_pos lo acc (xs ++ ys)) q code
Proof
  Induct >- simp[installed_def]
  \\ Cases \\ rpt strip_tac
  \\ `∀pre m post. xs = pre ++ Lbl m :: post ⇒
        fetch (Lab n m) code = SOME (blocks_aux (SOME m) [] (post ++ ys))`
       by (rw[] \\ first_x_assum (qspec_then `_ :: pre` mp_tac) \\ simp[])
  \\ Cases_on `lo = NONE ∧ acc = []`
  >~ [`Ins i`]
  >- (
    fs[] \\ rveq
    \\ qspecl_then [`xs ++ ys`,`NONE`,`[i]`] mp_tac blocks_aux_shape \\ simp[] \\ strip_tac
    \\ first_x_assum (qspecl_then [`NONE`,`[i]`,`ys`] mp_tac) \\ impl_tac >- fs[]
    \\ strip_tac
    \\ qpat_x_assum `installed _ _ _ _ _` mp_tac
    \\ simp[Once blocks_pos_def] \\ strip_tac
    \\ simp[Once blocks_pos_def, Once blocks_aux_def]
    \\ simp[Once installed_def] \\ qexists_tac `q` \\ simp[])
  >~ [`Ins i`]
  >- (
    qspecl_then [`xs ++ ys`,`lo`,`i::acc`] mp_tac blocks_aux_shape \\ simp[] \\ strip_tac
    \\ first_x_assum (qspecl_then [`lo`,`i::acc`,`ys`] mp_tac) \\ impl_tac >- fs[]
    \\ strip_tac \\ qpat_x_assum `installed _ _ _ _ _` mp_tac \\ simp[Once blocks_pos_def]
    \\ qpat_assum `blocks_aux _ _ _ = _`
         (fn th => simp[th, DROP_APPEND, DROP_LENGTH_TOO_LONG, ADD1])
    \\ strip_tac
    \\ qpat_assum `¬(_ ∧ _)` (fn th => simp[Once blocks_pos_def, th])
    \\ simp[Once blocks_aux_def, DROP_APPEND, DROP_LENGTH_TOO_LONG]
    \\ `LENGTH acc − (LENGTH acc + 1) = 0` by decide_tac
    \\ simp[Once installed_def] \\ qexists_tac `q` \\ simp[])
  >~ [`Lbl m`]
  >- (
    fs[] \\ rveq
    \\ `fetch (Lab n m) code = SOME (blocks_aux (SOME m) [] (xs ++ ys))`
         by (last_x_assum (qspecl_then [`[]`,`m`,`xs`] mp_tac) \\ simp[])
    \\ qspecl_then [`xs ++ ys`,`SOME m`,`[]`] mp_tac blocks_aux_shape \\ simp[] \\ strip_tac
    \\ first_x_assum (qspecl_then [`SOME m`,`[]`,`ys`] mp_tac) \\ impl_tac >- fs[]
    \\ strip_tac
    \\ qpat_x_assum `installed _ _ _ _ _` mp_tac
    \\ simp[Once blocks_pos_def] \\ strip_tac
    \\ simp[Once blocks_pos_def, Once blocks_aux_def]
    \\ qpat_assum `blocks_aux _ _ _ = _` (fn th => fs[th])
    \\ simp[Once installed_def] \\ qexists_tac `q` \\ simp[])
  >~ [`Lbl m`]
  >- (
    `fetch (Lab n m) code = SOME (blocks_aux (SOME m) [] (xs ++ ys))`
      by (last_x_assum (qspecl_then [`[]`,`m`,`xs`] mp_tac) \\ simp[])
    \\ qspecl_then [`xs ++ ys`,`SOME m`,`[]`] mp_tac blocks_aux_shape \\ simp[] \\ strip_tac
    \\ first_x_assum (qspecl_then [`SOME m`,`[]`,`ys`] mp_tac) \\ impl_tac >- fs[]
    \\ strip_tac
    \\ qpat_x_assum `installed _ _ _ _ _` mp_tac
    \\ simp[Once blocks_pos_def] \\ strip_tac
    \\ simp[Once blocks_pos_def]
    \\ simp[Once blocks_aux_def, NULL_EQ]
    \\ simp[DROP_LENGTH_TOO_LONG]
    \\ qpat_assum `blocks_aux _ _ _ = _` (fn th => fs[th])
    \\ simp[Once installed_def] \\ qexists_tac `q` \\ simp[])
  >- (
    fs[] \\ rveq
    \\ first_x_assum (qspecl_then [`NONE`,`[]`,`ys`] mp_tac) \\ impl_tac >- fs[]
    \\ strip_tac
    \\ qpat_x_assum `installed _ _ _ _ _` mp_tac
    \\ simp[Once blocks_pos_def] \\ strip_tac
    \\ simp[Once blocks_pos_def, Once blocks_aux_def]
    \\ simp[Once installed_def] \\ qexists_tac `q` \\ simp[])
  \\ first_x_assum (qspecl_then [`NONE`,`[]`,`ys`] mp_tac) \\ impl_tac >- fs[]
  \\ strip_tac
  \\ qpat_x_assum `installed _ _ _ _ _` mp_tac
  \\ simp[Once blocks_pos_def] \\ strip_tac
  \\ simp[Once blocks_pos_def]
  \\ simp[Once blocks_aux_def, DROP_LENGTH_TOO_LONG]
  \\ simp[Once installed_def] \\ qexists_tac `q` \\ simp[]
QED

Theorem installed_prog_to_section:
  find_section n code = SOME bs ∧
  Section n bs md = prog_to_section hr (n,prog,md) ∧
  ALL_DISTINCT (extract_labels bs) ⇒
  ∃b t c bs1 q.
    fetch (Lab n 0) code = SOME (Block (SOME 0) b t c :: bs1) ∧
    installed n (append (FST (flatten hr T prog n (next_lab prog 2) [] [])))
      (b,t,c,bs1) q code
Proof
  rw[prog_to_section_def] \\ pairarg_tac \\ fs[]
  \\ qmatch_asmsub_abbrev_tac `blocks_aux (SOME 0) [] (append items ++ [fl])`
  \\ qspecl_then [`append items ++ [fl]`,`SOME 0`,`[]`] mp_tac blocks_aux_shape
  \\ simp[] \\ strip_tac
  \\ `∀m bs. fetch (Lab n m) code = SOME bs ⇔ find_block m (blocks_aux (SOME 0) [] (append items ++ [fl])) = SOME bs`
       by simp[fetch_def]
  \\ qspecl_then [`append items`,`SOME 0`,`[]`,`[fl]`] mp_tac installed_blocks_pos
  \\ impl_tac
  >- (
    qx_genl_tac [`pre`,`lab`,`post`] \\ strip_tac
    \\ qpat_x_assum `blocks_aux (SOME 0) [] _ = Block _ _ _ _ :: _` kall_tac
    \\ qspecl_then [`lab`,`post ++ [fl]`,`pre`,`SOME 0`,`[]`] strip_assume_tac
         (Q.GENL [`m`,`post`] blocks_aux_split)
    \\ `append items ++ [fl] = pre ++ Lbl lab :: (post ++ [fl])` by simp[]
    \\ `bs = bpre ++ blocks_aux (SOME lab) [] (post ++ [fl])` by (
      qpat_x_assum `bs = _` SUBST1_TAC
      \\ qpat_x_assum `append items ++ _ = _` SUBST1_TAC
      \\ first_assum ACCEPT_TAC)
    \\ qspecl_then [`post ++ [fl]`,`lab`,`[]`] strip_assume_tac blocks_aux_SOME
    \\ qpat_x_assum `ALL_DISTINCT _` mp_tac \\ qpat_assum `bs = bpre ++ _` SUBST1_TAC
    \\ simp[extract_labels_append, ALL_DISTINCT_APPEND]
    \\ strip_tac \\ `¬MEM lab (extract_labels bpre)` by (simp[] \\ metis_tac[])
    \\ simp[find_block_append, find_block_def])
  \\ rw[blocks_pos_def] \\ fs[find_block_def]
  \\ metis_tac[]
QED

Theorem find_section_append_NOT_MEM:
  ∀code. ¬MEM n (MAP Section_num code) ⇒
         find_section n (code ++ more) = find_section n more
Proof
  Induct \\ simp[] \\ Cases \\ rw[find_section_def]
QED

Theorem find_section_MAP_prog_to_section:
  ∀ps. ALOOKUP ps n = SOME (prog,md) ⇒
       ∃bs. find_section n (MAP (prog_to_section hr) ps) = SOME bs ∧
            prog_to_section hr (n,prog,md) = Section n bs md
Proof
  Induct \\ simp[] \\ PairCases \\ rw[]
  \\ simp[find_section_def, prog_to_section_def] \\ pairarg_tac \\ simp[]
  \\ rw[] \\ fs[find_section_def, prog_to_section_def]
  \\ pairarg_tac \\ fs[]
QED

(* the functions ps are installed when appended to the code *)
Theorem installed_MAP_prog_to_section:
  ALL_DISTINCT (MAP FST ps) ∧
  EVERY (λ(n,p,md). EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels p) ∧
                    ALL_DISTINCT (extract_labels p)) ps ∧
  ALOOKUP ps n = SOME (prog,md) ∧ ¬MEM n (MAP Section_num code) ⇒
  ∃b t c bs q.
    fetch (Lab n 0) (code ++ MAP (prog_to_section hr) ps) =
      SOME (Block (SOME 0) b t c :: bs) ∧
    installed n (append (FST (flatten hr T prog n (next_lab prog 2) [] [])))
      (b,t,c,bs) q (code ++ MAP (prog_to_section hr) ps)
Proof
  strip_tac \\ irule installed_prog_to_section
  \\ drule_then (qspec_then `hr` strip_assume_tac)
       find_section_MAP_prog_to_section
  \\ qexists_tac `bs` \\ qexists_tac `md` \\ simp[find_section_append_NOT_MEM]
  \\ `labels_ok (MAP (prog_to_section hr) ps)` by (
    irule prog_to_section_labels_ok \\ fs[EVERY_MEM, FORALL_PROD] \\ metis_tac[])
  \\ drule labels_ok_imp \\ simp[EVERY_MEM, MEM_MAP, PULL_EXISTS] \\ strip_tac
  \\ imp_res_tac ALOOKUP_MEM \\ first_x_assum drule \\ simp[]
QED

(* -- the state relation -- *)

Definition state_rel_def:
  state_rel (s:('a,'c,'ffi)stackSem$state)
            (t:('a,'c,'ffi,inst,asm_cond)labSem$state) ⇔
    (∀n v. FLOOKUP s.regs n = SOME v ⇒ FLOOKUP t.ds.regs n = SOME v) ∧
    (∀n v. FLOOKUP s.fp_regs n = SOME v ⇒ FLOOKUP t.ds.fp_regs n = SOME v) ∧
    t.ds.flags = FEMPTY ∧
    t.ds.mem = s.memory ∧ t.ds.mem_domain = s.mdomain ∧ t.ds.be = s.be ∧
    t.shared_mem_domain = s.sh_mdomain ∧ t.ffi = s.ffi ∧ t.clock = s.clock ∧
    (∀n prog md. lookup n s.code = SOME (prog,md) ⇒
       call_args prog t.ptr_reg t.len_reg t.ptr2_reg t.len2_reg t.link_reg ∧
       EVERY (λ(l1,l2). l1 = n) (extract_labels prog) ∧ no_ticks prog ∧
       ∃b tm c bs q. fetch (Lab n 0) t.code = SOME (Block (SOME 0) b tm c :: bs) ∧
         installed n (append (FST (flatten t.ptr_reg T prog n (next_lab prog 2) [] [])))
           (b,tm,c,bs) q t.code) ∧
    domain s.code = set (MAP Section_num t.code) ∧
    t.link_reg ≠ t.len_reg ∧ t.link_reg ≠ t.ptr_reg ∧
    t.link_reg ≠ t.len2_reg ∧ t.link_reg ≠ t.ptr2_reg ∧
    t.link_reg ∉ s.ffi_save_regs ∧ t.ffi_save_regs = s.ffi_save_regs ∧
    t.malloc_oracle = s.malloc_oracle ∧ t.malloc_state = s.malloc_state ∧
    t.malloc_arena = s.malloc_arena ∧
    (∀x. x ∈ s.mdomain ⇒ w2n x MOD (dimindex (:'a) DIV 8) = 0) ∧
    (∀x. x ∈ s.sh_mdomain ⇒ w2n x MOD (dimindex (:'a) DIV 8) = 0) ∧
    s.code_buffer = t.code_buffer ∧
    s.compile = (λc p. t.compile c (MAP (prog_to_section t.ptr_reg) p)) ∧
    t.compile_oracle = (λn. let (c,p,_) = s.compile_oracle n in
                              (c, MAP (prog_to_section t.ptr_reg) p)) ∧
    (∀k. let (c,ps,_) = s.compile_oracle k in
      EVERY (λ(n,p,md).
        call_args p t.ptr_reg t.len_reg t.ptr2_reg t.len2_reg t.link_reg ∧
        EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels p) ∧
        ALL_DISTINCT (extract_labels p) ∧ no_ticks p) ps ∧
      ALL_DISTINCT (MAP FST ps)) ∧
    ¬s.use_stack ∧ ¬s.use_store ∧ ¬s.use_alloc ∧ good_dimindex (:'a)
End

Theorem state_rel_with_pc[simp]:
  state_rel s (t with pc := l) ⇔ state_rel s t
Proof
  simp[state_rel_def]
QED

Theorem state_rel_with_clock:
  state_rel s t ⇒ state_rel (s with clock := k) (t with clock := k)
Proof
  rw[state_rel_def] \\ res_tac \\ fs[]
QED

Theorem state_rel_cut_regs:
  state_rel s t ⇒ state_rel (s with regs := DRESTRICT s.regs X) t
Proof
  rw[state_rel_def,FLOOKUP_DRESTRICT] \\ res_tac \\ fs[]
QED

Theorem state_rel_cut_both:
  state_rel s t ⇒
  state_rel (s with regs := DRESTRICT s.regs (domain live))
            (cut_regs (SOME live) t)
Proof
  rw[state_rel_def,FLOOKUP_DRESTRICT,cut_regs_def] \\ res_tac \\ fs[]
QED

Theorem state_rel_cut_set_var:
  state_rel s t ⇒
  state_rel (set_var r v (s with regs := DRESTRICT s.regs (domain live)))
            (cut_regs (SOME (insert r () live)) (t with ds := set_reg r v t.ds))
Proof
  rw[state_rel_def, stackSemTheory.set_var_def, set_reg_def, cut_regs_def,
     FLOOKUP_DRESTRICT, FLOOKUP_UPDATE]
  \\ rw[] \\ res_tac \\ fs[]
QED

Theorem cut_regs_dec_clock:
  cut_regs c (labSem$dec_clock t) = labSem$dec_clock (cut_regs c t)
Proof
  Cases_on `c` \\ simp[cut_regs_def, labSemTheory.dec_clock_def]
QED

Theorem state_rel_dec_clock:
  state_rel s t ⇒
  state_rel (stackSem$dec_clock s) (labSem$dec_clock t)
Proof
  rw[state_rel_def, stackSemTheory.dec_clock_def, labSemTheory.dec_clock_def]
  \\ res_tac \\ fs[]
QED

Theorem state_rel_set_var:
  state_rel s t ⇒
  state_rel (set_var r v s) (t with ds := set_reg r v t.ds)
Proof
  rw[state_rel_def, stackSemTheory.set_var_def, set_reg_def, FLOOKUP_UPDATE]
  \\ rw[] \\ res_tac \\ fs[]
QED

Theorem state_rel_get_var:
  state_rel s t ∧ get_var r s = SOME v ⇒ get_reg r t.ds = SOME v
Proof
  rw[state_rel_def, stackSemTheory.get_var_def, get_reg_def]
QED

Theorem state_rel_code:
  state_rel s t ∧ lookup n s.code = SOME (prog,md) ⇒
  call_args prog t.ptr_reg t.len_reg t.ptr2_reg t.len2_reg t.link_reg ∧
  EVERY (λ(l1,l2). l1 = n) (extract_labels prog) ∧ no_ticks prog ∧
  ∃b tm c bs q. fetch (Lab n 0) t.code = SOME (Block (SOME 0) b tm c :: bs) ∧
    installed n (append (FST (flatten t.ptr_reg T prog n (next_lab prog 2) [] [])))
      (b,tm,c,bs) q t.code
Proof
  rw[state_rel_def] \\ first_x_assum drule \\ simp[]
QED

Theorem asm_instance_fields:
  asm_instance.inst = asm_isem ∧ asm_instance.cond = asm_cond
Proof
  simp[asm_instance_def]
QED

Theorem state_rel_asm_cond:
  state_rel s t ∧ get_var r s = SOME x ∧ get_var_imm ri s = SOME y ⇒
  asm_cond (c,r,ri) t.ds = wordSem$word_cmp c x y
Proof
  Cases_on `ri`
  \\ rw[asm_cond_def, ri_val_def, stackSemTheory.get_var_imm_def]
  \\ imp_res_tac state_rel_get_var \\ fs[get_reg_def]
QED

(* -- instructions -- *)

Theorem word_sh_word_shift:
  word_sh a (b: α word) c = SOME z ⇒ c < dimindex (:α) ∧ z = word_shift a b c
Proof
  rw [wordSemTheory.word_sh_def |> oneline, AllCaseEqs()]
  \\ simp [asmSemTheory.word_shift_def]
QED

Theorem aligned_byte_aligned:
  good_dimindex (:'a) ∧ w2n (w:'a word) MOD (dimindex (:'a) DIV 8) = 0 ⇒
  byte_aligned w
Proof
  strip_tac
  \\ `LOG2 4 = 2 ∧ LOG2 8 = 3` by EVAL_TAC
  \\ fs[good_dimindex_def, alignmentTheory.byte_aligned_def,
        alignmentTheory.aligned_w2n]
  \\ rfs[]
QED

Theorem state_rel_get_word:
  state_rel s t ∧ get_var r s = SOME (Word w) ⇒ get_word r t.ds = SOME w
Proof
  rw[state_rel_def, stackSemTheory.get_var_def, get_word_def] \\ res_tac \\ simp[]
QED

Theorem state_rel_set_fp_var:
  state_rel s t ⇒
  state_rel (set_fp_var d f s) (t with ds := set_fp d f t.ds)
Proof
  rw[state_rel_def, stackSemTheory.set_fp_var_def, set_fp_def, FLOOKUP_UPDATE]
  \\ rw[] \\ res_tac \\ fs[]
QED

Theorem state_rel_with_memory:
  state_rel s t ⇒
  state_rel (s with memory := m) (t with ds := t.ds with mem := m)
Proof
  rw[state_rel_def] \\ res_tac \\ fs[]
QED

Theorem state_with_ds_id[simp]:
  (t:('a,'c,'ffi,inst,asm_cond)labSem$state) with ds := t.ds = t
Proof
  simp[labSemTheory.state_component_equality]
QED

Theorem state_rel_set_var_ds:
  state_rel s (t with ds := ds0) ⇒
  state_rel (set_var r v s) (t with ds := set_reg r v ds0)
Proof
  strip_tac \\ drule state_rel_set_var \\ simp[]
QED

Theorem state_rel_set_fp_var_ds:
  state_rel s (t with ds := ds0) ⇒
  state_rel (set_fp_var d f s) (t with ds := set_fp d f ds0)
Proof
  strip_tac \\ drule state_rel_set_fp_var \\ simp[]
QED

Theorem word_op_binop_word:
  word_op b [w1;w2] = SOME (binop_word b w1 w2)
Proof
  Cases_on `b` \\ simp[wordSemTheory.word_op_def, binop_word_def]
QED

(* the registers that survive a call *)
Theorem inst_rel:
  inst i s = SOME s' ∧ state_rel s t ⇒
  ∃ds'. asm_isem i t.ds = SOME ds' ∧ state_rel s' (t with ds := ds')
Proof
  rpt strip_tac \\ Cases_on `i`
  >~ [`Arith a`]
  >- (
    `∀r v. FLOOKUP s.regs r = SOME v ⇒ FLOOKUP t.ds.regs r = SOME v`
      by fs[state_rel_def]
    \\ Cases_on `a`
    >~ [`Binop b r1 r2 ri`]
    >- (
      qpat_x_assum `inst _ _ = _` mp_tac
      \\ simp[stackSemTheory.inst_def, asm_isem_def, arith_sem_def]
      \\ IF_CASES_TAC
      >- (
        simp[get_reg_def] \\ strip_tac \\ gvs[AllCaseEqs()] \\ res_tac \\ simp[]
        \\ irule state_rel_set_var_ds \\ simp[])
      \\ Cases_on `ri`
      \\ simp[stackSemTheory.assign_def, stackSemTheory.word_exp_def, ri_val_def,
              get_word_def, AllCaseEqs()]
      \\ strip_tac \\ gvs[word_op_binop_word]
      \\ rpt (qpat_x_assum `IS_SOME _` mp_tac) \\ every_case_tac \\ simp[]
      \\ rpt strip_tac \\ res_tac \\ simp[]
      \\ irule state_rel_set_var_ds \\ simp[])
    >~ [`Shift sh r1 r2 ri`]
    >- (
      qpat_x_assum `inst _ _ = _` mp_tac
      \\ simp[stackSemTheory.inst_def, asm_isem_def, arith_sem_def,
              stackSemTheory.assign_def, stackSemTheory.word_exp_def]
      \\ Cases_on `ri` \\ simp[ri_val_def, get_word_def, AllCaseEqs()]
      \\ strip_tac \\ gvs[]
      \\ imp_res_tac word_sh_word_shift \\ gvs[stackSemTheory.word_exp_def, AllCaseEqs()]
      \\ res_tac \\ simp[]
      \\ irule state_rel_set_var_ds \\ simp[])
    \\ gvs[stackSemTheory.inst_def, asm_isem_def, arith_sem_def,
           stackSemTheory.assign_def, stackSemTheory.word_exp_def,
           stackSemTheory.get_vars_def, stackSemTheory.get_var_def,
           AllCaseEqs(), get_word_def, get_reg_def]
    \\ res_tac \\ fs[]
    \\ rpt (irule state_rel_set_var_ds) \\ simp[])
  >~ [`Mem m r a`]
  >- (
    `(∀r v. FLOOKUP s.regs r = SOME v ⇒ FLOOKUP t.ds.regs r = SOME v) ∧
     t.ds.mem = s.memory ∧ t.ds.mem_domain = s.mdomain ∧ t.ds.be = s.be ∧
     good_dimindex(:'a) ∧ (∀x. x ∈ s.mdomain ⇒ w2n x MOD (dimindex (:'a) DIV 8) = 0)`
      by fs[state_rel_def]
    \\ Cases_on `a` \\ Cases_on `m`
    \\ gvs[stackSemTheory.inst_def, asm_isem_def, mem_sem_def, eff_addr_def,
           stackSemTheory.word_exp_def, stackSemTheory.mem_load_def,
           stackSemTheory.mem_store_def, stackSemTheory.get_var_def,
           get_word_def, get_reg_def, AllCaseEqs(), word_op_binop_word, binop_word_def]
    \\ rpt (qpat_x_assum `IS_SOME _` mp_tac) \\ every_case_tac \\ simp[]
    \\ rpt strip_tac \\ gvs[]
    \\ imp_res_tac aligned_byte_aligned \\ res_tac
    \\ simp[PULL_EXISTS, state_rel_set_var, state_rel_with_memory])
  >~ [`FP f`]
  >- (
    `∀r v. FLOOKUP s.regs r = SOME v ⇒ FLOOKUP t.ds.regs r = SOME v`
      by fs[state_rel_def]
    \\ `∀d v. FLOOKUP s.fp_regs d = SOME v ⇒ FLOOKUP t.ds.fp_regs d = SOME v`
      by fs[state_rel_def]
    \\ Cases_on `f`
    \\ gvs[stackSemTheory.inst_def, asm_isem_def, fp_sem_def,
           stackSemTheory.get_fp_var_def, stackSemTheory.get_var_def,
           get_fp_def, get_word_def, get_reg_def, AllCaseEqs()]
    \\ res_tac \\ simp[PULL_EXISTS]
    \\ rpt (irule state_rel_set_var_ds) \\ rpt (irule state_rel_set_fp_var_ds)
    \\ simp[]
    \\ Cases_on `ODD n` \\ gvs[] \\ irule state_rel_set_fp_var_ds \\ simp[])
  >~ [`Const r i`]
  >- (
    gvs[stackSemTheory.inst_def, asm_isem_def, stackSemTheory.assign_def,
        stackSemTheory.word_exp_def]
    \\ drule state_rel_set_var \\ simp[])
  \\ gvs[stackSemTheory.inst_def, asm_isem_def]
  \\ `t with ds := t.ds = t` by simp[labSemTheory.state_component_equality]
  \\ simp[]
QED

(* -- flatten_correct -- *)

Theorem no_ret_correct:
  ∀hr t p y z cs bs.
    FST (SND (flatten hr t p y z cs bs)) ⇒
    ∀s:('a,'c,'ffi) stackSem$state. IS_SOME (FST (stackSem$evaluate (p,s)))
Proof
  ho_match_mp_tac flatten_ind \\ rpt gen_tac \\ strip_tac
  \\ Cases_on `p` \\ fs[] \\ simp[Once flatten_def]
  >~ [`evaluate (Inst i,_)`] >- (Cases_on `i` \\ simp[])
  >~ [`evaluate (Loop _,_)`] >- (pairarg_tac \\ simp[])
  >~ [`evaluate (Seq _ _,_)`]
  >- (
    `∃xs nr1 m1. flatten hr F p' y z cs bs = (xs,nr1,m1)` by metis_tac[PAIR]
    \\ `∃ys nr2 m2. flatten hr F p0 y m1 cs bs = (ys,nr2,m2)` by metis_tac[PAIR]
    \\ Cases_on `t` \\ fs[] \\ rpt strip_tac
    \\ simp[stackSemTheory.evaluate_def, stackSemTheory.fix_clock_evaluate]
    \\ Cases_on `evaluate (p',s)` \\ rename1 `evaluate (p',s) = (res,s1)`
    \\ Cases_on `res` \\ simp[]
    \\ `¬nr1` by (strip_tac \\ fs[] \\ first_x_assum (qspec_then `s` mp_tac) \\ simp[])
    \\ fs[])
  >~ [`evaluate (If _ _ _ _ _,_)`]
  >- (
    `∀q s':('a,'c,'ffi) stackSem$state.
       is_loop_jump q ⇒ IS_SOME (FST (stackSem$evaluate (q,s')))` by (
      Cases \\ simp[is_loop_jump_def, stackSemTheory.evaluate_def])
    \\ `∃xs nr1 m1. flatten hr F p' y z cs bs = (xs,nr1,m1)` by metis_tac[PAIR]
    \\ `∃ys nr2 m2. flatten hr F p0 y m1 cs bs = (ys,nr2,m2)` by metis_tac[PAIR]
    \\ fs[] \\ strip_tac
    \\ `(nr1 ∨ is_loop_jump p') ∧ (nr2 ∨ is_loop_jump p0)` by (every_case_tac \\ fs[])
    \\ rpt strip_tac \\ simp[stackSemTheory.evaluate_def]
    \\ every_case_tac \\ fs[])
  >~ [`evaluate (Call _ _ _ _,_)`]
  >- (
    Cases_on `o'` \\ fs[]
    >- (
      rw[stackSemTheory.evaluate_def] \\ every_case_tac
      \\ fs[stackSemTheory.fix_clock_evaluate]
      \\ rename1 `¬bad_fun_return res` \\ Cases_on `res` \\ fs[])
    \\ PairCases_on `x` \\ fs[] \\ pairarg_tac \\ fs[]
    \\ Cases_on `o0` \\ fs[]
    >- (
      rw[] \\ simp[stackSemTheory.evaluate_def, stackSemTheory.fix_clock_evaluate]
      \\ every_case_tac \\ fs[])
    \\ PairCases_on `x` \\ fs[] \\ pairarg_tac \\ fs[] \\ rw[]
    \\ simp[stackSemTheory.evaluate_def, stackSemTheory.fix_clock_evaluate]
    \\ every_case_tac \\ fs[])
  \\ rw[stackSemTheory.evaluate_def] \\ every_case_tac \\ fs[]
  \\ rename1 `¬bad_fun_return res` \\ Cases_on `res` \\ fs[]
QED

Datatype:
  result_view = Vloc num num | Vcont num num | Vtimeout | Verr
End

Definition result_view_def[simp]:
  (result_view (Result (Loc n1 n2)) _ _ _    = Vloc n1 n2) ∧
  (result_view (Exception (Loc n1 n2)) _ _ _ = Vloc n1 n2) ∧
  (result_view TimeOut _ _ _                 = Vtimeout) ∧
  (result_view (Continue k) l cs _           = Vcont l (find_lab k cs)) ∧
  (result_view (Break k) l _ bs              = Vloc l (find_lab k bs)) ∧
  (result_view _ _ _ _                       = Verr)
End

Definition halt_view_def[simp]:
  (halt_view (SOME (stackSem$Halt w)) =
     SOME (Halt (if w = 0w then Success else Resource_limit_hit))) ∧
  (halt_view (SOME (FinalFFI outcome)) = SOME (Halt (FFI_outcome outcome))) ∧
  (halt_view _ = NONE)
End

(* the code only grows, and the call registers stay the same *)
Definition lab_ext_def:
  lab_ext (t1:('a,'c,'ffi,inst,asm_cond)labSem$state)
          (t2:('a,'c,'ffi,inst,asm_cond)labSem$state) ⇔
    (∃more. t2.code = t1.code ++ more) ∧
    t2.ptr_reg = t1.ptr_reg ∧ t2.len_reg = t1.len_reg ∧
    t2.ptr2_reg = t1.ptr2_reg ∧ t2.len2_reg = t1.len2_reg ∧
    t2.link_reg = t1.link_reg
End

(* what running the items of a stackLang program from P achieves, for
   each kind of stackLang result r *)
Definition view_def:
  view P Q n cs bs r s2 (t1:('a,'c,'ffi,inst,asm_cond)labSem$state) ck t2 ⇔
    case halt_view r of
    | SOME res =>
        lab_cont P (t1 with clock := t1.clock + ck) = (res,t2) ∧
        t2.ffi = (s2:('a,'c,'ffi)stackSem$state).ffi
    | NONE =>
      case OPTION_MAP (λw. result_view w n cs bs) r of
      | NONE =>
          (∀ck1. lab_cont P (t1 with clock := t1.clock + ck + ck1) =
                 lab_cont Q (t2 with clock := t2.clock + ck1)) ∧
          state_rel s2 t2 ∧ lab_ext t1 t2
      | SOME (Vloc n1 n2) =>
          (∀ck1. lab_cont P (t1 with clock := t1.clock + ck + ck1) =
                 asm_evaluate (t2 with <| pc := Lab n1 n2;
                                          clock := t2.clock + ck1 |>)) ∧
          state_rel s2 t2 ∧ lab_ext t1 t2
      | SOME (Vcont n1 n2) =>
          (∃bs'. ∀ck1. lab_cont P (t1 with clock := t1.clock + ck + ck1) =
                       lab_cont ([],Goto (Lab n1 n2),NONE,bs')
                         (t2 with clock := t2.clock + ck1)) ∧
          state_rel s2 t2 ∧ lab_ext t1 t2
      | SOME Vtimeout =>
          lab_cont P (t1 with clock := t1.clock + ck) = (TimeOut,t2) ∧
          t2.ffi = s2.ffi
      | SOME Verr => F
End

Theorem lab_ext_refl[simp]:
  lab_ext t t
Proof
  simp[lab_ext_def]
QED

Theorem lab_ext_trans:
  lab_ext t1 t2 ∧ lab_ext t2 t3 ⇒ lab_ext t1 t3
Proof
  rw[lab_ext_def] \\ simp[]
QED

(* a run from P that reaches P' composes with a view from P' *)
Theorem view_prefix:
  (∀x. lab_cont P (t1 with clock := t1.clock + k1 + x) =
       lab_cont P' (t1' with clock := t1'.clock + x)) ∧
  lab_ext t1 t1' ∧ view P' Q n cs bs r s2 t1' k2 t2 ⇒
  view P Q n cs bs r s2 t1 (k1 + k2) t2
Proof
  rw[view_def] \\ Cases_on `halt_view r` \\ fs[]
  \\ Cases_on `r` \\ fs[]
  >- (
    conj_tac
    >- (gen_tac \\ last_x_assum (qspec_then `ck1 + k2` mp_tac) \\ simp[])
    \\ metis_tac[lab_ext_trans])
  \\ rename1 `result_view w n cs bs` \\ Cases_on `result_view w n cs bs` \\ fs[]
  >- (
    conj_tac
    >- (gen_tac \\ last_x_assum (qspec_then `ck1 + k2` mp_tac) \\ simp[])
    \\ metis_tac[lab_ext_trans])
  \\ conj_tac
  >- (
    qexists_tac `bs'` \\ gen_tac
    \\ last_x_assum (qspec_then `ck1 + k2` mp_tac) \\ simp[])
  \\ metis_tac[lab_ext_trans]
QED

(* the end position matters only when the program falls through *)
Theorem view_SOME:
  view P Q n cs bs (SOME x) s2 t1 ck t2 ⇔ view P Q' n cs bs (SOME x) s2 t1 ck t2
Proof
  simp[view_def]
QED

Theorem word_cmp_negate:
  wordSem$word_cmp (negate c) w1 w2 = OPTION_MAP $~ (wordSem$word_cmp c w1 w2)
Proof
  Cases_on `w1` \\ Cases_on `w2` \\ Cases_on `c`
  \\ rw[wordSemTheory.word_cmp_def, asmTheory.word_cmp_def]
QED

(* a conditional jump either falls through or jumps *)
Theorem installed_CondGoto_run:
  installed n [Trm (CondGoto (c,r,ri) l) NONE] p q code ∧
  state_rel (s:('a,'c,'ffi) stackSem$state)
            (t:('a,'c,'ffi,inst,asm_cond) labSem$state) ∧
  get_var r s = SOME x ∧ get_var_imm ri s = SOME y ∧
  wordSem$word_cmp c x y = SOME b ⇒
  ∀k. lab_cont p (t with clock := k) =
      if b then
        (if k = 0 then (TimeOut, t with clock := 0)
         else asm_evaluate (t with <| clock := k - 1; pc := l |>))
      else lab_cont q (t with clock := k)
Proof
  strip_tac \\ `t.ds.flags = FEMPTY` by fs[state_rel_def]
  \\ drule_all state_rel_asm_cond \\ strip_tac \\ gen_tac
  \\ drule_then (simp o single) installed_Trm_run
  \\ simp[step_term_def, asm_instance_fields, goto_def, cut_regs_def,
          labSemTheory.dec_clock_def]
  \\ rw[]
QED

(* a run that jumps to label L of the section, composed with a view from
   the block of L *)
Theorem view_jump:
  fetch (Lab n L) (t:('a,'c,'ffi,inst,asm_cond) labSem$state).code =
    SOME (Block (SOME L) b tm c :: bs1) ∧
  t.ds.flags = FEMPTY ∧
  (∀x. lab_cont P (t with clock := t.clock + k + x) =
       asm_evaluate (t with <| clock := t.clock + x; pc := Lab n L |>)) ∧
  view (b,tm,c,bs1) Q n cs bs r s2 (t with pc := Lab n L) ck t2 ⇒
  view P Q n cs bs r s2 t (k + ck) t2
Proof
  strip_tac \\ irule view_prefix
  \\ qexists_tac `(b,tm,c,bs1)` \\ qexists_tac `t with pc := Lab n L`
  \\ simp[lab_ext_def] \\ gen_tac
  \\ drule_then (simp o single) asm_evaluate_fetch
QED

(* a run from Q' to Q after a program that falls through *)
Theorem view_suffix:
  view P Q' n cs bs r s2 t1 ck t2 ⇒
  (r = NONE ⇒
   ∃k t3. (∀x. lab_cont Q' (t2 with clock := t2.clock + k + x) =
               lab_cont Q (t3 with clock := t3.clock + x)) ∧
          state_rel s2 t3 ∧ lab_ext t1 t3) ⇒
  ∃ck' t3. view P Q n cs bs r s2 t1 ck' t3
Proof
  Cases_on `r` \\ rw[]
  >- (
    qexists_tac `ck + k` \\ qexists_tac `t3` \\ fs[view_def] \\ gen_tac
    \\ qpat_x_assum `∀ck1. lab_cont P _ = _` (qspec_then `k + ck1` mp_tac)
    \\ qpat_x_assum `∀x. lab_cont Q' _ = _` (qspec_then `ck1` mp_tac)
    \\ simp[])
  \\ metis_tac[view_SOME]
QED

(* leaving a loop: a view of the loop body gives a view of the loop *)
Theorem view_exit_loop:
  view P Q' n (l::cs) (l+1::bs) res s2
    (t1:('a,'c,'ffi,inst,asm_cond) labSem$state) ck t2 ∧
  ¬cont_loop res ∧
  (∀s:('a,'c,'ffi,inst,asm_cond) labSem$state. s.ds.flags = FEMPTY ⇒
     lab_cont Q' s = lab_cont (b,tm,c,bs1) s) ∧
  fetch (Lab n (l+1)) t1.code = SOME (Block (SOME (l+1)) b tm c :: bs1) ⇒
  ∃t3. view P (b,tm,c,bs1) n cs bs (exit_loop res) s2 t1 ck t3
Proof
  strip_tac
  \\ Cases_on `res = NONE`
  >- (
    gvs[view_def] \\ qexists_tac `t2`
    \\ `t2.ds.flags = FEMPTY` by fs[state_rel_def]
    \\ simp[])
  \\ Cases_on `res = SOME (Break 0)`
  >- (
    gvs[view_def, find_lab_def, oEL_def]
    \\ qexists_tac `t2 with pc := Lab n (l+1)`
    \\ `t2.ds.flags = FEMPTY` by fs[state_rel_def]
    \\ `fetch (Lab n (l+1)) t2.code = SOME (Block (SOME (l+1)) b tm c :: bs1)` by (
      fs[lab_ext_def] \\ simp[fetch_append])
    \\ fs[lab_ext_def] \\ gen_tac
    \\ drule_then (simp o single) asm_evaluate_fetch)
  \\ qexists_tac `t2`
  \\ Cases_on `res` \\ fs[] \\ rename1 `SOME x`
  \\ `result_view (THE (exit_loop (SOME x))) n cs bs =
      result_view x n (l::cs) (l+1::bs)` by (
    Cases_on `x` \\ fs[] \\ rw[find_lab_def, oEL_def]
    \\ rename1 `result_view (_ w)` \\ Cases_on `w` \\ simp[])
  \\ `∃y. exit_loop (SOME x) = SOME y` by (Cases_on `x` \\ rw[])
  \\ `halt_view (SOME y) = halt_view (SOME x)` by (Cases_on `x` \\ gvs[AllCaseEqs()])
  \\ fs[view_def]
QED

(* a function's result does not depend on the enclosing code *)
Theorem view_fun_return:
  view P Q n cs bs r s2 t1 ck t2 ∧ ¬bad_fun_return r ⇒
  view P Q' n' cs' bs' r s2 t1 ck t2
Proof
  Cases_on `r` \\ simp[] \\ rename1 `SOME x` \\ strip_tac
  \\ `result_view x n cs bs = result_view x n' cs' bs'` by (
    Cases_on `x` \\ fs[] \\ rename1 `result_view (_ w)` \\ Cases_on `w` \\ simp[])
  \\ fs[view_def]
QED

Theorem w2w_word8_eq_0[local]:
  good_dimindex (:'a) ⇒ ((w2w (w:word8) : 'a word) = 0w ⇔ w = 0w)
Proof
  rw[] >> Cases_on `w` >> gvs[w2w_n2w, good_dimindex_def] >>
  gvs[dimword_def, bitTheory.BITS_ZERO3]
QED

Theorem flatten_correct:
  ∀prog s1 r s2 t n l cs bs (t1:('a,'c,'ffi,inst,asm_cond)labSem$state) P Q.
    stackSem$evaluate (prog,s1) = (r,s2) ∧ r ≠ SOME Error ∧
    state_rel s1 t1 ∧
    call_args prog t1.ptr_reg t1.len_reg t1.ptr2_reg t1.len2_reg t1.link_reg ∧
    EVERY (λ(l1,l2). l1 = n) (extract_labels prog) ∧ no_ticks prog ∧
    installed n (append (FST (flatten t1.ptr_reg t prog n l cs bs))) P Q t1.code
    ⇒
    ∃ck t2. view P Q n cs bs r s2 t1 ck t2
Proof
  recInduct stackSemTheory.evaluate_ind >>
  conj_tac >- suspend "Skip" >>
  conj_tac >- suspend "Halt" >>
  conj_tac >- suspend "Alloc" >>
  conj_tac >- suspend "StoreConsts" >>
  conj_tac >- suspend "Inst" >>
  conj_tac >- suspend "Get" >>
  conj_tac >- suspend "Set" >>
  conj_tac >- suspend "OpCurrHeap" >>
  conj_tac >- suspend "Tick" >>
  conj_tac >- suspend "Seq" >>
  conj_tac >- suspend "Return" >>
  conj_tac >- suspend "Raise" >>
  conj_tac >- suspend "Break" >>
  conj_tac >- suspend "Continue" >>
  conj_tac >- suspend "If" >>
  conj_tac >- suspend "Loop" >>
  conj_tac >- suspend "JumpLower" >>
  conj_tac >- suspend "RawCall" >>
  conj_tac >- suspend "Call" >>
  conj_tac >- suspend "Install" >>
  conj_tac >- suspend "ShMemOp" >>
  conj_tac >- suspend "DataBufferWrite" >>
  conj_tac >- suspend "FFI" >>
  conj_tac >- suspend "Malloc" >>
  conj_tac >- suspend "Free" >>
  conj_tac >- suspend "LocValue" >>
  rw[stackSemTheory.evaluate_def] \\ fs[state_rel_def]
QED

Resume flatten_correct[Skip]:
  rpt gen_tac \\ simp[view_def, stackSemTheory.evaluate_def] \\ strip_tac \\ rveq
  \\ qpat_x_assum `installed _ _ _ _ _` mp_tac
  \\ simp[Once flatten_def, installed_def] \\ strip_tac \\ rveq
  \\ qexists_tac `0` \\ qexists_tac `t1` \\ simp[lab_ext_def]
QED

Resume flatten_correct[Halt]:
  rpt gen_tac \\ simp[view_def, stackSemTheory.evaluate_def] \\ strip_tac \\ gvs[]
  \\ qpat_x_assum `installed _ _ _ _ _` mp_tac \\ simp[Once flatten_def]
  \\ strip_tac \\ drule installed_CONS_imp \\ strip_tac
  \\ `t1.ds.flags = FEMPTY ∧ good_dimindex (:'a) ∧ t1.ffi = s.ffi` by
    fs[state_rel_def]
  \\ qexists_tac `0` \\ simp[]
  \\ drule_then (simp o single) installed_Ins_run
  \\ simp[exec_instr_def, asm_instance_def, asm_isem_def, set_reg_def]
  \\ drule_then (simp o single) installed_Trm_run
  \\ simp[step_term_def, get_word_def, FLOOKUP_UPDATE,
          w2w_word8_eq_0, stackSemTheory.empty_env_def]
QED

Resume flatten_correct[Alloc]:
  rpt gen_tac \\ simp[view_def, stackSemTheory.evaluate_def] \\ strip_tac
  \\ fs[state_rel_def]
QED

Resume flatten_correct[StoreConsts]:
  rpt gen_tac \\ simp[view_def, stackSemTheory.evaluate_def] \\ strip_tac
  \\ fs[state_rel_def]
QED

Resume flatten_correct[Inst]:
  rpt gen_tac \\ simp[view_def, stackSemTheory.evaluate_def]
  \\ Cases_on `inst i s` \\ simp[] \\ strip_tac \\ gvs[]
  \\ `t1.ds.flags = FEMPTY` by fs[state_rel_def]
  \\ drule_all inst_rel \\ strip_tac
  \\ qexists_tac `0` \\ qexists_tac `t1 with ds := ds'` \\ simp[lab_ext_def]
  \\ qpat_x_assum `installed _ _ _ _ _` mp_tac
  \\ once_rewrite_tac [flatten_def] \\ simp[]
  \\ Cases_on `i` \\ simp[]
  >- (
    gvs[asm_isem_def, installed_def] \\ rw[] \\ AP_TERM_TAC
    \\ simp[labSemTheory.state_component_equality])
  \\ strip_tac \\ drule_then (simp o single) installed_Ins_run
  \\ simp[exec_instr_def, asm_instance_def]
QED

Resume flatten_correct[Get]:
  rpt gen_tac \\ simp[view_def, stackSemTheory.evaluate_def] \\ strip_tac
  \\ fs[state_rel_def]
QED

Resume flatten_correct[Set]:
  rpt gen_tac \\ simp[view_def, stackSemTheory.evaluate_def] \\ strip_tac
  \\ fs[state_rel_def]
QED

Resume flatten_correct[OpCurrHeap]:
  rpt gen_tac \\ simp[view_def, stackSemTheory.evaluate_def] \\ strip_tac
  \\ fs[state_rel_def]
QED

Resume flatten_correct[Tick]:
  rpt gen_tac \\ simp[no_ticks_def]
QED

Resume flatten_correct[Seq]:
  rpt gen_tac \\ strip_tac \\ rpt gen_tac
  \\ simp[Once stackSemTheory.evaluate_def, stackSemTheory.fix_clock_evaluate]
  \\ Cases_on `evaluate (c1,s)` \\ rename1 `evaluate (c1,s) = (res1,s1)` \\ simp[]
  \\ strip_tac
  \\ fs[call_args_def, no_ticks_def, stackPropsTheory.extract_labels_def]
  \\ `∃xs nr1 m1. flatten t1.ptr_reg F c1 n l cs bs = (xs,nr1,m1)` by metis_tac[PAIR]
  \\ `∃ys nr2 m2. flatten t1.ptr_reg F c2 n m1 cs bs = (ys,nr2,m2)` by metis_tac[PAIR]
  \\ `t1.ds.flags = FEMPTY` by fs[state_rel_def]
  \\ `∃P1 P2. installed n (append xs) P P1 t1.code ∧
              installed n (append ys) P2 Q t1.code ∧
              ∀(x:('a,'c,'ffi,inst,asm_cond)labSem$state).
                x.ds.flags = FEMPTY ⇒ lab_cont P1 x = lab_cont P2 x` by (
    qpat_x_assum `installed _ _ _ _ _` mp_tac
    \\ once_rewrite_tac [flatten_def] \\ Cases_on `t` \\ simp[installed_append]
    \\ rw[] \\ metis_tac[installed_Lbl_run])
  \\ qpat_x_assum `installed _ (append (FST _)) _ _ _` kall_tac
  \\ Cases_on `res1` \\ gvs[]
  >- (
    first_x_assum (qspecl_then [`F`,`n`,`l`,`cs`,`bs`,`t1`,`P`,`P1`] mp_tac)
    \\ simp[] \\ strip_tac
    \\ qpat_x_assum `view _ _ _ _ _ NONE _ _ _ _`
         (strip_assume_tac o SIMP_RULE (srw_ss()) [view_def])
    \\ first_x_assum (qspecl_then [`F`,`n`,`m1`,`cs`,`bs`,`t2`,`P2`,`Q`] mp_tac)
    \\ impl_tac >- (fs[lab_ext_def] \\ irule installed_mono \\ fs[])
    \\ strip_tac
    \\ qexists_tac `ck + ck'` \\ qexists_tac `t2'`
    \\ irule view_prefix \\ qexists_tac `P2` \\ qexists_tac `t2` \\ simp[]
    \\ `t2.ds.flags = FEMPTY` by fs[state_rel_def]
    \\ gen_tac \\ simp[])
  \\ first_x_assum (qspecl_then [`F`,`n`,`l`,`cs`,`bs`,`t1`,`P`,`P1`] mp_tac)
  \\ simp[] \\ metis_tac[view_SOME]
QED

Resume flatten_correct[Return]:
  rpt gen_tac \\ simp[view_def, stackSemTheory.evaluate_def]
  \\ Cases_on `get_var n s` \\ simp[] >- (strip_tac \\ gvs[])
  \\ rename1 `get_var n s = SOME v` \\ Cases_on `v` \\ simp[] >- (strip_tac \\ gvs[])
  \\ strip_tac \\ gvs[]
  \\ qpat_x_assum `installed _ _ _ _ _` mp_tac \\ simp[Once flatten_def] \\ strip_tac
  \\ `t1.ds.flags = FEMPTY` by fs[state_rel_def]
  \\ imp_res_tac state_rel_get_var
  \\ qexists_tac `1` \\ qexists_tac `cut_regs (SOME live) t1`
  \\ simp[state_rel_cut_both] \\ simp[lab_ext_def, cut_regs_def]
  \\ drule_then (simp o single) installed_Trm_run
  \\ simp[step_term_def, goto_def, labSemTheory.dec_clock_def, cut_regs_def]
QED

Resume flatten_correct[Raise]:
  rpt gen_tac \\ simp[view_def, stackSemTheory.evaluate_def]
  \\ Cases_on `get_var n s` \\ simp[] >- (strip_tac \\ gvs[])
  \\ rename1 `get_var n s = SOME v` \\ Cases_on `v` \\ simp[] >- (strip_tac \\ gvs[])
  \\ strip_tac \\ gvs[]
  \\ qpat_x_assum `installed _ _ _ _ _` mp_tac \\ simp[Once flatten_def] \\ strip_tac
  \\ `t1.ds.flags = FEMPTY` by fs[state_rel_def]
  \\ imp_res_tac state_rel_get_var
  \\ qexists_tac `1` \\ qexists_tac `cut_regs (SOME live) t1`
  \\ simp[state_rel_cut_both] \\ simp[lab_ext_def, cut_regs_def]
  \\ drule_then (simp o single) installed_Trm_run
  \\ simp[step_term_def, goto_def, labSemTheory.dec_clock_def, cut_regs_def]
QED

Resume flatten_correct[Break]:
  rpt gen_tac \\ simp[view_def, stackSemTheory.evaluate_def] \\ strip_tac \\ rveq
  \\ qpat_x_assum `installed _ _ _ _ _` mp_tac \\ simp[Once flatten_def] \\ strip_tac
  \\ `t1.ds.flags = FEMPTY` by fs[state_rel_def]
  \\ qexists_tac `1` \\ qexists_tac `t1` \\ simp[lab_ext_def]
  \\ drule_then (simp o single) installed_Trm_run
  \\ simp[step_term_def, goto_def, labSemTheory.dec_clock_def]
QED

Resume flatten_correct[Continue]:
  rpt gen_tac \\ simp[view_def, stackSemTheory.evaluate_def] \\ strip_tac \\ rveq
  \\ qpat_x_assum `installed _ _ _ _ _` mp_tac \\ simp[Once flatten_def]
  \\ PairCases_on `P` \\ simp[installed_def] \\ strip_tac \\ rveq
  \\ qexists_tac `0` \\ qexists_tac `t1` \\ simp[lab_ext_def]
  >- metis_tac[]
  \\ `t1.ds.flags = FEMPTY` by fs[state_rel_def]
  \\ simp[lab_cont_enter] \\ metis_tac[]
QED

Resume flatten_correct[If]:
  rpt gen_tac \\ strip_tac \\ rpt gen_tac \\ strip_tac
  \\ fs[call_args_def, no_ticks_def, stackPropsTheory.extract_labels_def]
  \\ `t1.ds.flags = FEMPTY` by fs[state_rel_def]
  \\ `∃x y v. get_var r1 s = SOME x ∧ get_var_imm ri s = SOME y ∧
              word_cmp cmp x y = SOME v ∧
              stackSem$evaluate (if v then c1 else c2,s) = (r,s2)` by (
    qpat_x_assum `stackSem$evaluate _ = _` mp_tac
    \\ simp[Once stackSemTheory.evaluate_def, AllCaseEqs()] \\ rw[] \\ simp[])
  \\ gvs[]
  \\ `∃xs nr1 m1. flatten t1.ptr_reg F c1 n l cs bs = (xs,nr1,m1)` by metis_tac[PAIR]
  \\ `∃ys nr2 m2. flatten t1.ptr_reg F c2 n m1 cs bs = (ys,nr2,m2)` by metis_tac[PAIR]
  \\ qpat_x_assum `installed _ _ _ _ _` (mp_tac o ONCE_REWRITE_RULE [flatten_def])
  \\ simp[]
  \\ Cases_on `c1 = Skip ∧ c2 = Skip`
  >- (
    simp[installed_def] \\ strip_tac
    \\ `evaluate (Skip,s) = (NONE,s)` by simp[stackSemTheory.evaluate_def]
    \\ Cases_on `v` \\ gvs[]
    \\ simp[view_def] \\ qexists_tac `0` \\ qexists_tac `t1` \\ simp[])
  \\ Cases_on `is_loop_jump c2`
  >- (
    qpat_x_assum `¬(c1 = Skip ∧ c2 = Skip)` (fn th => simp[th]) \\ strip_tac
    \\ dxrule installed_CONS_imp \\ strip_tac
    \\ `wordSem$word_cmp (negate cmp) x y = SOME (¬v)` by simp[word_cmp_negate]
    \\ drule_all installed_CondGoto_run \\ strip_tac
    \\ Cases_on `v` \\ gvs[]
    >- (
      first_x_assum (qspecl_then [`F`,`n`,`l`,`cs`,`bs`,`t1`,`q`,`Q`] mp_tac)
      \\ simp[] \\ strip_tac
      \\ qexists_tac `0 + ck` \\ qexists_tac `t2`
      \\ irule view_prefix \\ qexists_tac `q` \\ qexists_tac `t1` \\ simp[])
    \\ `(∃k. c2 = Break k) ∨ (∃k. c2 = Continue k)`
         by (Cases_on `c2` \\ fs[is_loop_jump_def])
    \\ gvs[stackSemTheory.evaluate_def, loop_jump_target_def] \\ simp[view_def]
    >- (qexists_tac `1` \\ qexists_tac `t1` \\ simp[])
    \\ qexists_tac `0` \\ qexists_tac `t1` \\ simp[] \\ qexists_tac `[]`
    \\ simp[Once lab_cont_Trm, step_term_def, goto_def, labSemTheory.dec_clock_def]
    \\ rw[])
  \\ Cases_on `is_loop_jump c1`
  >- (
    qpat_x_assum `¬(c1 = Skip ∧ c2 = Skip)` (fn th => simp[th]) \\ strip_tac
    \\ dxrule installed_CONS_imp \\ strip_tac
    \\ drule_all installed_CondGoto_run \\ strip_tac
    \\ Cases_on `v` \\ gvs[]
    >- (
      `(∃k. c1 = Break k) ∨ (∃k. c1 = Continue k)`
        by (Cases_on `c1` \\ fs[is_loop_jump_def])
      \\ gvs[stackSemTheory.evaluate_def, loop_jump_target_def] \\ simp[view_def]
      >- (qexists_tac `1` \\ qexists_tac `t1` \\ simp[])
      \\ qexists_tac `0` \\ qexists_tac `t1` \\ simp[] \\ qexists_tac `[]`
      \\ simp[Once lab_cont_Trm, step_term_def, goto_def, labSemTheory.dec_clock_def]
      \\ rw[])
    \\ first_x_assum (qspecl_then [`F`,`n`,`m1`,`cs`,`bs`,`t1`,`q`,`Q`] mp_tac)
    \\ simp[] \\ strip_tac
    \\ qexists_tac `0 + ck` \\ qexists_tac `t2`
    \\ irule view_prefix \\ qexists_tac `q` \\ qexists_tac `t1` \\ simp[])
  \\ Cases_on `c1 = Skip`
  >- (
    qpat_x_assum `¬(c1 = Skip ∧ c2 = Skip)` (fn th => simp[th]) \\ strip_tac
    \\ dxrule installed_CONS_imp \\ strip_tac
    \\ fs[installed_append]
    \\ drule_all installed_CondGoto_run \\ strip_tac
    \\ Cases_on `v` \\ gvs[]
    >- (
      gvs[stackSemTheory.evaluate_def]
      \\ drule_all installed_Lbl_run \\ strip_tac \\ gvs[]
      \\ simp[view_def] \\ qexists_tac `1` \\ qexists_tac `t1 with pc := Lab n m2`
      \\ simp[lab_ext_def]
      \\ drule_then (simp o single) asm_evaluate_fetch)
    \\ first_x_assum (qspecl_then [`F`,`n`,`m1`,`cs`,`bs`,`t1`,`q`,`q'`] mp_tac)
    \\ simp[] \\ strip_tac
    \\ `view P q' n cs bs r s2 t1 (0 + ck) t2` by (
      irule view_prefix \\ qexists_tac `q` \\ qexists_tac `t1` \\ simp[])
    \\ qpat_assum `view P q' _ _ _ _ _ _ _ _` (mp_tac o MATCH_MP view_suffix)
    \\ impl_tac
    >- (
      rw[]
      \\ qpat_x_assum `view P q' _ _ _ NONE _ _ _ _`
           (strip_assume_tac o SIMP_RULE (srw_ss()) [view_def])
      \\ `t2.ds.flags = FEMPTY` by fs[state_rel_def]
      \\ qexists_tac `0` \\ qexists_tac `t2` \\ simp[]
      \\ gen_tac \\ drule installed_Lbl_run \\ simp[])
    \\ strip_tac \\ first_assum (irule_at Any))
  \\ Cases_on `c2 = Skip`
  >- (
    qpat_x_assum `¬(c1 = Skip ∧ c2 = Skip)` (fn th => simp[th]) \\ strip_tac
    \\ dxrule installed_CONS_imp \\ strip_tac
    \\ fs[installed_append]
    \\ `wordSem$word_cmp (negate cmp) x y = SOME (¬v)` by simp[word_cmp_negate]
    \\ drule_all installed_CondGoto_run \\ strip_tac
    \\ Cases_on `v` \\ gvs[]
    >- (
      first_x_assum (qspecl_then [`F`,`n`,`l`,`cs`,`bs`,`t1`,`q`,`q'`] mp_tac)
      \\ simp[] \\ strip_tac
      \\ `view P q' n cs bs r s2 t1 (0 + ck) t2` by (
        irule view_prefix \\ qexists_tac `q` \\ qexists_tac `t1` \\ simp[])
      \\ qpat_assum `view P q' _ _ _ _ _ _ _ _` (mp_tac o MATCH_MP view_suffix)
      \\ impl_tac
      >- (
        rw[]
        \\ qpat_x_assum `view P q' _ _ _ NONE _ _ _ _`
             (strip_assume_tac o SIMP_RULE (srw_ss()) [view_def])
        \\ `t2.ds.flags = FEMPTY` by fs[state_rel_def]
        \\ qexists_tac `0` \\ qexists_tac `t2` \\ simp[]
        \\ gen_tac \\ drule installed_Lbl_run \\ simp[])
      \\ strip_tac \\ first_assum (irule_at Any))
    \\ gvs[stackSemTheory.evaluate_def]
    \\ drule_all installed_Lbl_run \\ strip_tac \\ gvs[]
    \\ simp[view_def] \\ qexists_tac `1` \\ qexists_tac `t1 with pc := Lab n m2`
    \\ simp[lab_ext_def]
    \\ drule_then (simp o single) asm_evaluate_fetch)
  \\ Cases_on `nr1`
  >- (
    qpat_x_assum `¬(c1 = Skip ∧ c2 = Skip)` (fn th => simp[th]) \\ strip_tac
    \\ dxrule installed_CONS_imp \\ strip_tac
    \\ fs[installed_append]
    \\ dxrule installed_Lbl_CONS \\ strip_tac
    \\ rename1 `fetch (Lab n m2) t1.code = SOME (Block (SOME m2) bm tm cm :: bsm)`
    \\ qpat_x_assum `installed n [] _ _ _` (assume_tac o REWRITE_RULE [installed_def])
    \\ rveq
    \\ rename1 `installed n (append xs) q qx t1.code`
    \\ `wordSem$word_cmp (negate cmp) x y = SOME (¬v)` by simp[word_cmp_negate]
    \\ drule_all installed_CondGoto_run \\ strip_tac
    \\ Cases_on `v` \\ gvs[]
    >- (
      first_x_assum (qspecl_then [`F`,`n`,`l`,`cs`,`bs`,`t1`,`q`,`qx`] mp_tac)
      \\ simp[] \\ strip_tac
      \\ qspecl_then [`t1.ptr_reg`,`F`,`c1`,`n`,`l`,`cs`,`bs`] mp_tac no_ret_correct
      \\ simp[] \\ disch_then (qspec_then `s` mp_tac) \\ simp[] \\ strip_tac
      \\ `view q Q n cs bs r s2 t1 ck t2` by (
        Cases_on `r` \\ fs[] \\ metis_tac[view_SOME])
      \\ qexists_tac `0 + ck` \\ qexists_tac `t2`
      \\ irule view_prefix \\ qexists_tac `q` \\ qexists_tac `t1` \\ simp[])
    \\ first_x_assum (qspecl_then [`F`,`n`,`m1`,`cs`,`bs`,`t1 with pc := Lab n m2`,
         `(bm,tm,cm,bsm)`,`Q`] mp_tac)
    \\ simp[] \\ strip_tac
    \\ qexists_tac `1 + ck` \\ qexists_tac `t2`
    \\ irule view_jump \\ simp[]
    \\ qexistsl_tac [`m2`,`bm`,`bsm`,`cm`,`tm`]
    \\ simp[])
  \\ Cases_on `nr2`
  >- (
    qpat_x_assum `¬(c1 = Skip ∧ c2 = Skip)` (fn th => simp[th]) \\ strip_tac
    \\ dxrule installed_CONS_imp \\ strip_tac
    \\ fs[installed_append]
    \\ dxrule installed_Lbl_CONS \\ strip_tac
    \\ rename1 `fetch (Lab n m2) t1.code = SOME (Block (SOME m2) bm tm cm :: bsm)`
    \\ qpat_x_assum `installed n [] _ _ _` (assume_tac o REWRITE_RULE [installed_def])
    \\ rveq
    \\ rename1 `installed n (append ys) q qy t1.code`
    \\ drule_all installed_CondGoto_run \\ strip_tac
    \\ Cases_on `v` \\ gvs[]
    >- (
      first_x_assum (qspecl_then [`F`,`n`,`l`,`cs`,`bs`,`t1 with pc := Lab n m2`,
           `(bm,tm,cm,bsm)`,`Q`] mp_tac)
      \\ simp[] \\ strip_tac
      \\ qexists_tac `1 + ck` \\ qexists_tac `t2`
      \\ irule view_jump \\ simp[]
      \\ qexistsl_tac [`m2`,`bm`,`bsm`,`cm`,`tm`]
      \\ simp[])
    \\ first_x_assum (qspecl_then [`F`,`n`,`m1`,`cs`,`bs`,`t1`,`q`,`qy`] mp_tac)
    \\ simp[] \\ strip_tac
    \\ qspecl_then [`t1.ptr_reg`,`F`,`c2`,`n`,`m1`,`cs`,`bs`] mp_tac no_ret_correct
    \\ simp[] \\ disch_then (qspec_then `s` mp_tac) \\ simp[] \\ strip_tac
    \\ `view q Q n cs bs r s2 t1 ck t2` by (
      Cases_on `r` \\ fs[] \\ metis_tac[view_SOME])
    \\ qexists_tac `0 + ck` \\ qexists_tac `t2`
    \\ irule view_prefix \\ qexists_tac `q` \\ qexists_tac `t1` \\ simp[])
  \\ qpat_x_assum `¬(c1 = Skip ∧ c2 = Skip)` (fn th => simp[th]) \\ strip_tac
  \\ dxrule installed_CONS_imp \\ strip_tac
  \\ fs[installed_append, installed_CONS]
  \\ rename1 `installed n (append ys) q qy t1.code`
  \\ rename1 `installed n (append xs) qx0 qx t1.code`
  \\ qpat_x_assum `installed n [Lbl m2] _ _ _`
       (strip_assume_tac o MATCH_MP installed_Lbl_CONS)
  \\ qpat_x_assum `installed n [] _ _ _` (assume_tac o REWRITE_RULE [installed_def])
  \\ rveq
  \\ rename1 `fetch (Lab n m2) t1.code = SOME (Block (SOME m2) bm tm cm :: bsm)`
  \\ drule_all installed_CondGoto_run \\ strip_tac
  \\ qpat_x_assum `installed n [Trm (CondGoto _ _) _] _ _ _` kall_tac
  \\ Cases_on `v` \\ gvs[]
  >- (
    first_x_assum (qspecl_then [`F`,`n`,`l`,`cs`,`bs`,`t1 with pc := Lab n m2`,
         `(bm,tm,cm,bsm)`,`qx`] mp_tac)
    \\ simp[] \\ strip_tac
    \\ `view P qx n cs bs r s2 t1 (1 + ck) t2` by (
      irule view_jump \\ simp[]
      \\ qexistsl_tac [`m2`,`bm`,`bsm`,`cm`,`tm`]
      \\ simp[])
    \\ qpat_assum `view P qx _ _ _ _ _ _ _ _` (mp_tac o MATCH_MP view_suffix)
    \\ impl_tac
    >- (
      rw[]
      \\ qpat_x_assum `view P qx _ _ _ NONE _ _ _ _`
           (strip_assume_tac o SIMP_RULE (srw_ss()) [view_def])
      \\ `t2.ds.flags = FEMPTY` by fs[state_rel_def]
      \\ qexists_tac `0` \\ qexists_tac `t2` \\ simp[]
      \\ gen_tac \\ drule installed_Lbl_run \\ simp[])
    \\ strip_tac \\ first_assum (irule_at Any))
  \\ first_x_assum (qspecl_then [`F`,`n`,`m1`,`cs`,`bs`,`t1`,`q`,`qy`] mp_tac)
  \\ simp[] \\ strip_tac
  \\ `view P qy n cs bs r s2 t1 (0 + ck) t2` by (
    irule view_prefix \\ qexists_tac `q` \\ qexists_tac `t1` \\ simp[])
  \\ qpat_assum `view P qy _ _ _ _ _ _ _ _` (mp_tac o MATCH_MP view_suffix)
  \\ impl_tac
  >- (
    rw[]
    \\ qpat_x_assum `view P qy _ _ _ NONE _ _ _ _`
         (strip_assume_tac o SIMP_RULE (srw_ss()) [view_def])
    \\ `t2.ds.flags = FEMPTY` by fs[state_rel_def]
    \\ qpat_x_assum `installed n [Lbl (m2 + 1)] _ _ _`
         (strip_assume_tac o MATCH_MP installed_Lbl_CONS)
    \\ qpat_x_assum `installed n [] _ _ _` (assume_tac o REWRITE_RULE [installed_def])
    \\ rveq
    \\ rename1 `fetch (Lab n (m2 + 1)) t1.code = SOME (Block (SOME (m2 + 1)) bq tq cq :: bsq)`
    \\ `fetch (Lab n (m2 + 1)) t2.code = SOME (Block (SOME (m2 + 1)) bq tq cq :: bsq)` by (
      fs[lab_ext_def] \\ simp[fetch_append])
    \\ qexists_tac `1` \\ qexists_tac `t2 with pc := Lab n (m2 + 1)` \\ simp[]
    \\ reverse conj_tac >- fs[lab_ext_def]
    \\ gen_tac \\ drule_then (simp o single) installed_Trm_run
    \\ simp[step_term_def, goto_def, labSemTheory.dec_clock_def]
    \\ drule_then (simp o single) asm_evaluate_fetch)
  \\ strip_tac \\ first_assum (irule_at Any)
QED

Resume flatten_correct[Loop]:
  rpt gen_tac \\ strip_tac \\ rpt gen_tac \\ strip_tac
  \\ fs[call_args_def, no_ticks_def, stackPropsTheory.extract_labels_def]
  \\ `t1.ds.flags = FEMPTY` by fs[state_rel_def]
  \\ `∃xs nr m'. flatten t1.ptr_reg F c1 n (l+2) (l::cs) (l+1::bs) = (xs,nr,m')`
       by metis_tac[PAIR]
  \\ qpat_assum `installed _ _ _ _ _` (mp_tac o ONCE_REWRITE_RULE [flatten_def])
  \\ simp[] \\ PairCases_on `P` \\ simp[Once installed_def] \\ strip_tac \\ rveq
  \\ rename1 `fetch (Lab n l) t1.code = SOME (Block (SOME l) b0 tm0 c0 :: bs0)`
  \\ fs[installed_append]
  \\ rename1 `installed n (append xs) (b0,tm0,c0,bs0) qx t1.code`
  \\ `∃bq tq cq bsq. Q = (bq,tq,cq,bsq) ∧
        fetch (Lab n (l+1)) t1.code = SOME (Block (SOME (l+1)) bq tq cq :: bsq) ∧
        ∀s:('a,'c,'ffi,inst,asm_cond) labSem$state. s.ds.flags = FEMPTY ⇒
          lab_cont qx s = lab_cont (bq,tq,cq,bsq) s` by (
    PairCases_on `qx` \\ PairCases_on `Q`
    \\ qpat_x_assum `installed n [Lbl (l+1)] _ _ _` mp_tac
    \\ simp[installed_def] \\ rw[] \\ simp[lab_cont_enter])
  \\ qpat_x_assum `installed n [Lbl (l+1)] _ _ _` kall_tac
  \\ `∀s':('a,'c,'ffi,inst,asm_cond) labSem$state. s'.ds.flags = FEMPTY ⇒
        lab_cont ([],FallThrough,P2,Block (SOME l) b0 tm0 c0::bs0) s' =
        lab_cont (b0,tm0,c0,bs0) s'` by simp[lab_cont_enter]
  \\ qpat_x_assum `stackSem$evaluate (Loop c1,s) = _` mp_tac
  \\ simp[Once stackSemTheory.evaluate_def, stackSemTheory.fix_clock_evaluate]
  \\ Cases_on `evaluate (c1,s)` \\ rename1 `evaluate (c1,s) = (res,s1)` \\ simp[]
  \\ strip_tac
  \\ `res ≠ SOME Error` by (strip_tac \\ gvs[])
  \\ first_x_assum (qspecl_then [`res`,`s1`,`F`,`n`,`l+2`,`l::cs`,`l+1::bs`,`t1`,
       `(b0,tm0,c0,bs0)`,`qx`] mp_tac)
  \\ impl_tac >- simp[]
  \\ strip_tac
  \\ Cases_on `cont_loop res`
  >- (
    `∃G. (∀ck1. lab_cont (b0,tm0,c0,bs0) (t1 with clock := t1.clock + ck + ck1) =
                lab_cont G (t2 with clock := t2.clock + ck1)) ∧
         (∀s':('a,'c,'ffi,inst,asm_cond) labSem$state. s'.ds.flags = FEMPTY ⇒
            lab_cont G s' = if s'.clock = 0 then (TimeOut,s')
                            else asm_evaluate (dec_clock s' with pc := Lab n l)) ∧
         state_rel s1 t2 ∧ lab_ext t1 t2` by (
      Cases_on `res` \\ fs[]
      \\ rename1 `cont_loop (SOME x)` \\ Cases_on `x` \\ fs[]
      \\ fs[view_def, find_lab_def, oEL_def]
      \\ qexists_tac `([],Goto (Lab n l),NONE,bs')` \\ simp[]
      \\ rw[] \\ simp[Once lab_cont_Trm, step_term_def, goto_def])
    \\ gvs[]
    \\ `t2.clock = s1.clock ∧ t2.ds.flags = FEMPTY ∧ t2.ffi = s1.ffi`
         by fs[state_rel_def]
    \\ Cases_on `s1.clock = 0` \\ gvs[]
    >- (
      simp[view_def, stackSemTheory.empty_env_def] \\ qexists_tac `ck`
      \\ qpat_x_assum `∀ck1. lab_cont (b0,tm0,c0,bs0) _ = _` (qspec_then `0` mp_tac)
      \\ simp[])
    \\ first_x_assum (qspecl_then [`t`,`n`,`l`,`cs`,`bs`,
         `dec_clock t2 with pc := Lab n l`,
         `([],FallThrough,P2,Block (SOME l) b0 tm0 c0::bs0)`,`(bq,tq,cq,bsq)`] mp_tac)
    \\ impl_tac
    >- (
      fs[stackSemTheory.STOP_def, call_args_def, no_ticks_def,
         stackPropsTheory.extract_labels_def]
      \\ simp[state_rel_dec_clock] \\ simp[labSemTheory.dec_clock_def]
      \\ fs[lab_ext_def] \\ irule installed_mono \\ simp[])
    \\ strip_tac
    \\ rename1 `view _ (bq,tq,cq,bsq) n cs bs r s2 _ ck2 t3`
    \\ `lab_ext t1 (dec_clock t2 with pc := Lab n l)` by
         fs[lab_ext_def, labSemTheory.dec_clock_def]
    \\ `∀x. lab_cont ([],FallThrough,P2,Block (SOME l) b0 tm0 c0::bs0)
              (t1 with clock := t1.clock + ck + x) =
            lab_cont ([],FallThrough,P2,Block (SOME l) b0 tm0 c0::bs0)
              ((dec_clock t2 with pc := Lab n l) with
                 clock := (dec_clock t2 with pc := Lab n l).clock + x)` by (
      gen_tac
      \\ qpat_x_assum `∀ck1. lab_cont (b0,tm0,c0,bs0) _ = _` (qspec_then `x` mp_tac)
      \\ `fetch (Lab n l) t2.code = SOME (Block (SOME l) b0 tm0 c0::bs0)` by (
        fs[lab_ext_def] \\ simp[fetch_append])
      \\ simp[labSemTheory.dec_clock_def]
      \\ drule_then (simp o single) asm_evaluate_fetch)
    \\ qexists_tac `ck + ck2` \\ qexists_tac `t3`
    \\ irule view_prefix
    \\ qexists_tac `([],FallThrough,P2,Block (SOME l) b0 tm0 c0::bs0)`
    \\ qexists_tac `dec_clock t2 with pc := Lab n l`
    \\ rpt conj_tac \\ first_assum ACCEPT_TAC)
  \\ gvs[]
  \\ drule_all view_exit_loop \\ strip_tac
  \\ qexists_tac `0 + ck` \\ qexists_tac `t3`
  \\ irule view_prefix \\ qexists_tac `(b0,tm0,c0,bs0)` \\ qexists_tac `t1` \\ simp[]
QED

Resume flatten_correct[JumpLower]:
  rpt gen_tac \\ strip_tac \\ rpt gen_tac
  \\ simp[Once stackSemTheory.evaluate_def]
  \\ strip_tac
  \\ qpat_x_assum `installed _ _ _ _ _` mp_tac
  \\ once_rewrite_tac [flatten_def] \\ simp[] \\ strip_tac
  \\ `t1.ds.flags = FEMPTY ∧ t1.clock = s.clock ∧ t1.ffi = s.ffi` by fs[state_rel_def]
  \\ gvs[AllCaseEqs(), stackSemTheory.find_code_def, asmTheory.word_cmp_def]
  \\ imp_res_tac state_rel_get_var \\ fs[get_reg_def]
  >~ [`empty_env`] >- (
    simp[view_def] \\ qexists_tac `0`
    \\ drule_then (simp o single) installed_Trm_run
    \\ simp[step_term_def, asm_instance_fields, asm_cond_def, get_reg_def, ri_val_def,
            wordSemTheory.word_cmp_def, goto_def, stackSemTheory.empty_env_def])
  >~ [`view _ _ _ _ _ NONE`] >- (
    simp[view_def] \\ qexists_tac `0` \\ qexists_tac `t1`
    \\ drule_then (simp o single) installed_Trm_run
    \\ simp[step_term_def, asm_instance_fields, asm_cond_def, get_reg_def, ri_val_def,
            wordSemTheory.word_cmp_def])
  \\ PairCases_on `z` \\ gvs[]
  \\ drule_all state_rel_code \\ strip_tac
  \\ rename1 `installed dest _ (b0,tm0,c0,bs0) q0 _`
  \\ first_x_assum (qspecl_then [`T`,`dest`,`next_lab z0 2`,`[]`,`[]`,
       `dec_clock t1 with pc := Lab dest 0`,`(b0,tm0,c0,bs0)`,`q0`] mp_tac)
  \\ impl_tac >- (simp[state_rel_dec_clock,state_rel_cut_regs] \\ simp[labSemTheory.dec_clock_def])
  \\ strip_tac
  \\ `view (b0,tm0,c0,bs0) Q n cs bs r s2 (dec_clock t1 with pc := Lab dest 0) ck t2`
       by metis_tac[view_fun_return]
  \\ qexists_tac `0 + ck` \\ qexists_tac `t2`
  \\ irule view_prefix
  \\ qexists_tac `(b0,tm0,c0,bs0)` \\ qexists_tac `dec_clock t1 with pc := Lab dest 0`
  \\ simp[] \\ simp[lab_ext_def, labSemTheory.dec_clock_def]
  \\ gen_tac \\ drule_then (simp o single) installed_Trm_run
  \\ simp[step_term_def, asm_instance_fields, asm_cond_def, get_reg_def, ri_val_def,
          wordSemTheory.word_cmp_def, goto_def, labSemTheory.dec_clock_def]
  \\ drule_then (simp o single) asm_evaluate_fetch
QED

Resume flatten_correct[RawCall]:
  rpt gen_tac \\ strip_tac \\ rpt gen_tac
  \\ simp[Once stackSemTheory.evaluate_def]
  \\ strip_tac
  \\ qpat_x_assum `installed _ _ _ _ _` mp_tac
  \\ once_rewrite_tac [flatten_def] \\ simp[] \\ strip_tac
  \\ `t1.ds.flags = FEMPTY ∧ t1.clock = s.clock ∧ t1.ffi = s.ffi` by fs[state_rel_def]
  \\ gvs[AllCaseEqs()]
  >~ [`empty_env`] >- (
    simp[view_def] \\ qexists_tac `0`
    \\ drule_then (simp o single) installed_Trm_run
    \\ simp[step_term_def, goto_def, stackSemTheory.empty_env_def])
  \\ drule_all state_rel_code \\ strip_tac
  \\ Cases_on `prog` \\ gvs[stackSemTheory.dest_Seq_def]
  \\ fs[call_args_def, no_ticks_def, stackPropsTheory.extract_labels_def]
  \\ `∃xs nr1 m1. flatten t1.ptr_reg F p dest (next_lab (Seq p body) 2) [] [] = (xs,nr1,m1)`
       by metis_tac[PAIR]
  \\ `∃ys nr2 m2. flatten t1.ptr_reg F body dest m1 [] [] = (ys,nr2,m2)` by metis_tac[PAIR]
  \\ qpat_x_assum `installed dest _ _ _ _` mp_tac
  \\ once_rewrite_tac [flatten_def] \\ simp[installed_append] \\ strip_tac
  \\ drule_all installed_Lbl_run \\ strip_tac \\ rveq
  \\ rename1 `fetch (Lab dest 1) _ = SOME (Block (SOME 1) b1 tm1 c1 :: bs1)`
  \\ first_x_assum (qspecl_then [`F`,`dest`,`m1`,`[]`,`[]`,
       `cut_regs (SOME live) (dec_clock t1) with pc := Lab dest 1`,`(b1,tm1,c1,bs1)`,`q`] mp_tac)
  \\ impl_tac >- (
    conj_tac >- (
      `dec_clock (s with regs := DRESTRICT s.regs (domain live)) =
       dec_clock s with regs := DRESTRICT (dec_clock s).regs (domain live)`
        by simp[stackSemTheory.dec_clock_def]
      \\ pop_assum SUBST1_TAC \\ rewrite_tac[state_rel_with_pc]
      \\ irule state_rel_cut_both \\ irule state_rel_dec_clock \\ simp[])
    \\ simp[cut_regs_def, labSemTheory.dec_clock_def])
  \\ strip_tac
  \\ `view (b1,tm1,c1,bs1) Q n cs bs r s2
        (cut_regs (SOME live) (dec_clock t1) with pc := Lab dest 1) ck t2`
       by metis_tac[view_fun_return]
  \\ qexists_tac `0 + ck` \\ qexists_tac `t2`
  \\ irule view_prefix
  \\ qexistsl_tac [`(b1,tm1,c1,bs1)`,
    `cut_regs (SOME live) (dec_clock t1) with pc := Lab dest 1`]
  \\ simp[] \\ simp[lab_ext_def, cut_regs_def, labSemTheory.dec_clock_def]
  \\ gen_tac \\ drule_then (simp o single) installed_Trm_run
  \\ simp[step_term_def, goto_def, cut_regs_def, labSemTheory.dec_clock_def]
  \\ drule_then (simp o single) asm_evaluate_fetch
QED

Resume flatten_correct[Call]:
  rpt gen_tac \\ strip_tac \\ rpt gen_tac \\ strip_tac
  \\ `t1.ds.flags = FEMPTY ∧ t1.clock = s.clock ∧ t1.ffi = s.ffi ∧
      (∀r v. FLOOKUP s.regs r = SOME v ⇒ FLOOKUP t1.ds.regs r = SOME v)`
       by fs[state_rel_def]
  \\ Cases_on `ret`
  >- (
    qpat_x_assum `installed _ _ _ _ _` mp_tac
    \\ once_rewrite_tac [flatten_def] \\ simp[] \\ strip_tac
    \\ qpat_x_assum `stackSem$evaluate _ = _` mp_tac
    \\ simp[Once stackSemTheory.evaluate_def, stackSemTheory.fix_clock_evaluate]
    \\ strip_tac \\ gvs[AllCaseEqs()]
    \\ drule_all installed_compile_jump \\ strip_tac
    >~ [`empty_env`] >- (
      simp[view_def] \\ qexists_tac `0`
      \\ simp[stackSemTheory.empty_env_def])
    \\ drule_all state_rel_code \\ strip_tac
    \\ rename1 `installed d _ (b0,tm0,c0,bs0) q0 _`
    \\ qabbrev_tac `tc = cut_regs (SOME live) (dec_clock t1) with pc := Lab d 0`
    \\ first_x_assum (qspecl_then [`T`,`d`,`next_lab prog 2`,`[]`,`[]`,
         `tc`,`(b0,tm0,c0,bs0)`,`q0`] mp_tac)
    \\ impl_tac >- (
      conj_tac >- (
        simp[Abbr`tc`]
        \\ `dec_clock (s with regs := DRESTRICT s.regs (domain live)) =
            dec_clock s with regs := DRESTRICT (dec_clock s).regs (domain live)`
             by simp[stackSemTheory.dec_clock_def]
        \\ pop_assum SUBST1_TAC \\ irule state_rel_cut_both
        \\ irule state_rel_dec_clock \\ simp[])
      \\ simp[Abbr`tc`, cut_regs_def, labSemTheory.dec_clock_def])
    \\ strip_tac
    \\ `view (b0,tm0,c0,bs0) Q n cs bs r s2 tc ck t2`
         by metis_tac[view_fun_return]
    \\ qexists_tac `0 + ck` \\ qexists_tac `t2`
    \\ irule view_prefix
    \\ qexists_tac `(b0,tm0,c0,bs0)` \\ qexists_tac `tc`
    \\ simp[] \\ simp[Abbr`tc`, lab_ext_def, cut_regs_def, labSemTheory.dec_clock_def]
    \\ drule_then (simp o single) asm_evaluate_fetch)
  \\ PairCases_on `x`
  \\ rename1 `Call (SOME (rp,lr,l1,l2)) dest handler`
  \\ fs[call_args_def, no_ticks_def, stackPropsTheory.extract_labels_def]
  \\ `l1 = n` by (Cases_on `handler` \\ fs[] \\ PairCases_on `x` \\ fs[])
  \\ pop_assum SUBST_ALL_TAC
  \\ `∃xs nr1 m1. flatten t1.ptr_reg F rp n l cs bs = (xs,nr1,m1)` by metis_tac[PAIR]
  \\ qpat_x_assum `stackSem$evaluate _ = _` mp_tac
  \\ simp[Once stackSemTheory.evaluate_def, stackSemTheory.fix_clock_evaluate]
  \\ strip_tac
  \\ `∃P1 P2 Qx b3 t3 c3 bs3.
        installed n [Ins (LocValue t1.link_reg (Lab n l2))] P P1 t1.code ∧
        installed n [compile_jump dest (SOME (insert t1.link_reg () live))]
          P1 P2 t1.code ∧
        fetch (Lab n l2) t1.code = SOME (Block (SOME l2) b3 t3 c3 :: bs3) ∧
        installed n (append xs) (b3,t3,c3,bs3) Qx t1.code ∧
        (handler = NONE ⇒ Qx = Q) ∧
        (∀p2 k1 k2. handler = SOME (p2,k1,k2) ⇒
           ∃ys nr2 m2 bk tk kc bsk Qy. flatten t1.ptr_reg F p2 n m1 cs bs = (ys,nr2,m2) ∧
             fetch (Lab n k2) t1.code = SOME (Block (SOME k2) bk tk kc :: bsk) ∧
             installed n (append ys) (bk,tk,kc,bsk) Qy t1.code ∧
             (nr1 ⇒ Qy = Q) ∧
             (¬nr1 ⇒ ∃Q1. installed n [Trm (Goto (Lab n m2)) NONE] Qx Q1 t1.code ∧
                          installed n [Lbl m2] Qy Q t1.code))` by (
    qpat_x_assum `installed _ _ _ _ _` (mp_tac o ONCE_REWRITE_RULE [flatten_def])
    \\ simp[] \\ Cases_on `handler` \\ simp[installed_append, installed_CONS]
    >- (
      rw[] \\ dxrule installed_Lbl_CONS \\ strip_tac
      \\ simp[PULL_EXISTS] \\ rpt (first_assum (irule_at Any)))
    \\ PairCases_on `x`
    \\ `∃ys nr2 m2. flatten t1.ptr_reg F x0 n m1 cs bs = (ys,nr2,m2)` by metis_tac[PAIR]
    \\ Cases_on `nr1` \\ simp[installed_append, installed_CONS] \\ rw[]
    \\ dxrule installed_Lbl_CONS \\ rw[]
    \\ fs[installed_append, installed_CONS]
    \\ dxrule installed_Lbl_CONS \\ rw[]
    \\ fs[installed_append]
    \\ simp[PULL_EXISTS] \\ rpt (first_assum (irule_at Any)))
  \\ qpat_x_assum `installed n (append _) P Q _` kall_tac
  \\ qpat_x_assum `_ = (r,s2)` mp_tac
  \\ Cases_on `find_code dest (s.regs \\ t1.link_reg) s.code` \\ simp[]
  \\ rename1 `find_code _ _ _ = SOME prog`
  \\ drule_all installed_compile_jump \\ strip_tac
  \\ `∀c. lab_cont P (t1 with clock := c) =
          if c = 0 then
            (TimeOut, t1 with <| ds := set_reg t1.link_reg (Loc n l2) t1.ds;
                                 clock := 0 |>)
          else asm_evaluate (cut_regs (SOME (insert t1.link_reg () live))
                   (t1 with <| ds := set_reg t1.link_reg (Loc n l2) t1.ds;
                               clock := c - 1 |>) with pc := Lab d 0)` by (
    gen_tac \\ drule_then (simp o single) installed_Ins_run
    \\ simp[exec_instr_def, clear_flags_id, set_reg_def]
    \\ first_x_assum (qspec_then
         `t1 with <| ds := set_reg t1.link_reg (Loc n l2) t1.ds; clock := c |>` mp_tac)
    \\ simp[set_reg_def, FLOOKUP_UPDATE, labSemTheory.dec_clock_def])
  \\ Cases_on `s.clock = 0` \\ simp[]
  >- (
    strip_tac \\ gvs[view_def] \\ qexists_tac `0`
    \\ simp[stackSemTheory.empty_env_def])
  \\ drule_all state_rel_code \\ strip_tac
  \\ rename1 `installed d _ (b0,tm0,c0,bs0) q0 _`
  \\ qabbrev_tac `tc = cut_regs (SOME (insert t1.link_reg () live))
                         (dec_clock (t1 with ds := set_reg t1.link_reg (Loc n l2) t1.ds))
                         with pc := Lab d 0`
  \\ `∀x. lab_cont P (t1 with clock := t1.clock + x) =
          lab_cont (b0,tm0,c0,bs0) (tc with clock := tc.clock + x)` by (
    simp[Abbr`tc`, labSemTheory.dec_clock_def, set_reg_def, cut_regs_def]
    \\ drule_then (simp o single) asm_evaluate_fetch)
  \\ qpat_x_assum `∀c. lab_cont P (t1 with clock := c) = _` kall_tac
  \\ Cases_on `evaluate (prog,dec_clock (set_var t1.link_reg (Loc n l2)
                 (s with regs := DRESTRICT s.regs (domain live))))`
  \\ rename1 `_ = (r1,s1)`
  \\ simp[] \\ strip_tac
  \\ `r1 ≠ SOME Error` by (strip_tac \\ gvs[])
  \\ gvs[]
  \\ first_x_assum (qspecl_then [`T`,`d`,`next_lab prog 2`,`[]`,`[]`,`tc`,
       `(b0,tm0,c0,bs0)`,`q0`] mp_tac)
  \\ impl_tac >- (
    conj_tac >- (
      simp[Abbr`tc`, cut_regs_dec_clock] \\ irule state_rel_dec_clock
      \\ irule state_rel_cut_set_var \\ simp[])
    \\ simp[Abbr`tc`, cut_regs_def, labSemTheory.dec_clock_def])
  \\ strip_tac
  \\ `EVERY (λ(l1,l2). l1 = n) (extract_labels rp)` by (
    Cases_on `handler` \\ fs[] \\ PairCases_on `x` \\ fs[])
  \\ Cases_on `r1` \\ gvs[]
  \\ rename1 `view _ _ _ _ _ (SOME res1) _ _ _ _`
  \\ `¬bad_fun_return (SOME res1)` by (Cases_on `res1` \\ gvs[])
  \\ Cases_on `res1` \\ gvs[AllCaseEqs()]
  >~ [`evaluate (rp,_)`]
  >- (
    qpat_x_assum `view (b0,tm0,c0,bs0) _ _ _ _ _ _ _ _ _`
      (strip_assume_tac o SIMP_RULE (srw_ss()) [view_def])
    \\ `lab_ext t1 t2` by (
      irule lab_ext_trans \\ qexists_tac `tc` \\ simp[]
      \\ simp[Abbr`tc`, lab_ext_def, cut_regs_def, labSemTheory.dec_clock_def])
    \\ `t2.ds.flags = FEMPTY` by fs[state_rel_def]
    \\ `fetch (Lab n l2) t2.code = SOME (Block (SOME l2) b3 t3 c3::bs3)` by (
      fs[lab_ext_def] \\ simp[fetch_append])
    \\ first_x_assum (qspecl_then [`F`,`n`,`l`,`cs`,`bs`,`t2 with pc := Lab n l2`,
         `(b3,t3,c3,bs3)`,`Qx`] mp_tac)
    \\ impl_tac >- (fs[lab_ext_def] \\ irule installed_mono \\ simp[])
    \\ strip_tac
    \\ rename1 `view (b3,t3,c3,bs3) Qx n cs bs r s2 _ ck2 t4`
    \\ `view P Qx n cs bs r s2 t1 (ck + ck2) t4` by (
      irule view_prefix \\ qexists_tac `(b3,t3,c3,bs3)`
      \\ qexists_tac `t2 with pc := Lab n l2`
      \\ rpt conj_tac
      >- (
        gen_tac
        \\ qpat_x_assum `∀x. lab_cont P _ = _` (qspec_then `ck + x` mp_tac)
        \\ qpat_x_assum `∀ck1. lab_cont (b0,tm0,c0,bs0) _ = _` (qspec_then `x` mp_tac)
        \\ drule_then (simp o single) asm_evaluate_fetch)
      >- fs[lab_ext_def]
      \\ simp[])
    \\ Cases_on `handler` \\ gvs[]
    >- (
      first_assum (irule_at Any))
    \\ PairCases_on `x` \\ gvs[]
    \\ qpat_assum `view P Qx _ _ _ _ _ _ _ _` (mp_tac o MATCH_MP view_suffix)
    \\ impl_tac
    >- (
      rw[] \\ Cases_on `nr1` \\ gvs[]
      >- (
        qspecl_then [`t1.ptr_reg`,`F`,`rp`,`n`,`l`,`cs`,`bs`] mp_tac no_ret_correct
        \\ simp[] \\ disch_then (qspec_then `s1` mp_tac) \\ simp[])
      \\ qpat_x_assum `view P Qx _ _ _ NONE _ _ _ _`
           (strip_assume_tac o SIMP_RULE (srw_ss()) [view_def])
      \\ `t4.ds.flags = FEMPTY` by fs[state_rel_def]
      \\ dxrule installed_Lbl_CONS \\ strip_tac \\ gvs[installed_def]
      \\ rename1 `fetch (Lab n m2) t1.code = SOME (Block (SOME m2) bm tm cm :: bsm)`
      \\ `fetch (Lab n m2) t4.code = SOME (Block (SOME m2) bm tm cm :: bsm)` by (
        fs[lab_ext_def] \\ simp[fetch_append])
      \\ qexists_tac `1` \\ qexists_tac `t4 with pc := Lab n m2` \\ simp[]
      \\ reverse conj_tac >- fs[lab_ext_def]
      \\ gen_tac \\ drule_then (simp o single) installed_Trm_run
      \\ simp[step_term_def, goto_def, labSemTheory.dec_clock_def]
      \\ drule_then (simp o single) asm_evaluate_fetch)
    \\ strip_tac \\ first_assum (irule_at Any))
  >~ [`Exception (Loc _ _)`]
  >- (
    qpat_x_assum `view (b0,tm0,c0,bs0) _ _ _ _ _ _ _ _ _`
      (strip_assume_tac o SIMP_RULE (srw_ss()) [view_def])
    \\ `lab_ext t1 t2` by (
      irule lab_ext_trans \\ qexists_tac `tc` \\ simp[]
      \\ simp[Abbr`tc`, lab_ext_def, cut_regs_def, labSemTheory.dec_clock_def])
    \\ `t2.ds.flags = FEMPTY` by fs[state_rel_def]
    \\ `fetch (Lab l1' l2') t2.code = SOME (Block (SOME l2') bk tk kc::bsk)` by (
      fs[lab_ext_def] \\ simp[fetch_append])
    \\ first_x_assum (qspecl_then [`F`,`l1'`,`m1`,`cs`,`bs`,
         `t2 with pc := Lab l1' l2'`,`(bk,tk,kc,bsk)`,`Qy`] mp_tac)
    \\ impl_tac >- (fs[lab_ext_def] \\ irule installed_mono \\ simp[])
    \\ strip_tac
    \\ rename1 `view (bk,tk,kc,bsk) Qy _ cs bs r s2 _ ck2 t4`
    \\ `view P Qy l1' cs bs r s2 t1 (ck + ck2) t4` by (
      irule view_prefix \\ qexists_tac `(bk,tk,kc,bsk)`
      \\ qexists_tac `t2 with pc := Lab l1' l2'`
      \\ rpt conj_tac
      >- (
        gen_tac
        \\ qpat_x_assum `∀x. lab_cont P _ = _` (qspec_then `ck + x` mp_tac)
        \\ qpat_x_assum `∀ck1. lab_cont (b0,tm0,c0,bs0) _ = _` (qspec_then `x` mp_tac)
        \\ drule_then (simp o single) asm_evaluate_fetch)
      >- fs[lab_ext_def]
      \\ simp[])
    \\ qpat_assum `view P Qy _ _ _ _ _ _ _ _` (mp_tac o MATCH_MP view_suffix)
    \\ impl_tac
    >- (
      rw[]
      \\ qpat_x_assum `view P Qy _ _ _ NONE _ _ _ _`
           (strip_assume_tac o SIMP_RULE (srw_ss()) [view_def])
      \\ `t4.ds.flags = FEMPTY` by fs[state_rel_def]
      \\ qexists_tac `0` \\ qexists_tac `t4` \\ simp[]
      \\ Cases_on `nr1` \\ gvs[]
      \\ gen_tac \\ drule installed_Lbl_run \\ simp[])
    \\ strip_tac \\ first_assum (irule_at Any))
  \\ drule view_fun_return \\ simp[] \\ strip_tac
  \\ qexists_tac `0 + ck` \\ qexists_tac `t2`
  \\ irule view_prefix \\ qexists_tac `(b0,tm0,c0,bs0)` \\ qexists_tac `tc`
  \\ simp[] \\ simp[Abbr`tc`, lab_ext_def, cut_regs_def, labSemTheory.dec_clock_def]
QED

Resume flatten_correct[Install]:
  rpt gen_tac \\ simp[stackSemTheory.evaluate_def] \\ strip_tac
  \\ qpat_x_assum `installed _ _ _ _ _` mp_tac
  \\ once_rewrite_tac [flatten_def] \\ simp[] \\ strip_tac
  \\ `t1.ds.flags = FEMPTY` by fs[state_rel_def]
  \\ gvs[AllCaseEqs(), call_args_def]
  \\ `∃cfg progs bm. s.compile_oracle 0 = (cfg,progs,bm)` by metis_tac[PAIR]
  \\ `¬s.use_stack` by fs[state_rel_def]
  \\ gvs[AllCaseEqs()]
  \\ `t1.compile_oracle =
        (λn. (λ(c,p,_). (c,MAP (prog_to_section t1.ptr_reg) p)) (s.compile_oracle n)) ∧
      s.compile = (λc p. t1.compile c (MAP (prog_to_section t1.ptr_reg) p)) ∧
      s.code_buffer = t1.code_buffer ∧ t1.ds.mem = s.memory ∧
      t1.ds.mem_domain = s.mdomain ∧ t1.ds.be = s.be ∧
      (∀r v. FLOOKUP s.regs r = SOME v ⇒ FLOOKUP t1.ds.regs r = SOME v)`
       by fs[state_rel_def]
  \\ `code_buffer_install (FLOOKUP t1.ds.regs t1.ptr_reg)
        (FLOOKUP t1.ds.regs t1.len_reg) (FLOOKUP t1.ds.regs t1.ptr2_reg)
        (mem_load_byte_aux s.memory s.mdomain s.be)
        t1.code_buffer = SOME (bytes,cb)` by (
    qpat_x_assum `code_buffer_install _ _ _ _ _ = _` mp_tac
    \\ simp[stackSemTheory.get_var_def, wordSemTheory.code_buffer_install_def,
            AllCaseEqs(), PULL_EXISTS]
    \\ rw[] \\ res_tac \\ simp[])
  \\ qexists_tac `0` \\ qexists_tac `SND (install t1)` \\ simp[view_def]
  \\ drule_then (simp o single) installed_Ins_run
  \\ PairCases_on `v17`
  \\ `∃kbs. prog_to_section t1.ptr_reg (k,v170,v171) = Section k kbs v171` by (
    simp[prog_to_section_def] \\ pairarg_tac \\ simp[])
  \\ `∃c1 p1 b1. s.compile_oracle 1 = (c1,p1,b1)` by metis_tac[PAIR]
  \\ gvs[exec_instr_def, clear_flags_id, install_def, shift_seq_def, call_regs_def,
         lab_ext_def]
  \\ `Section k kbs v171::MAP (prog_to_section t1.ptr_reg) v7 =
      MAP (prog_to_section t1.ptr_reg) ((k,v170,v171)::v7)` by simp[]
  \\ pop_assum SUBST1_TAC
  \\ qabbrev_tac `ps = (k,v170,v171)::v7`
  \\ `EVERY (λ(n,p,md).
        call_args p t1.ptr_reg t1.len_reg t1.ptr2_reg t1.len2_reg t1.link_reg ∧
        EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels p) ∧
        ALL_DISTINCT (extract_labels p) ∧ no_ticks p) ps ∧
      ALL_DISTINCT (MAP FST ps)` by (
    qpat_x_assum `state_rel s t1` (strip_assume_tac o REWRITE_RULE [state_rel_def])
    \\ qpat_x_assum `∀k. _ (s.compile_oracle k)` (qspec_then `0` mp_tac)
    \\ simp[])
  \\ qpat_x_assum `state_rel s t1` mp_tac
  \\ simp[state_rel_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, DOMSUB_FLOOKUP_THM]
  \\ strip_tac \\ rpt conj_tac
  >- (
    rw[] \\ gvs[AllCaseEqs()] \\ strip_tac \\ gvs[])
  >- (
    rpt gen_tac \\ simp[lookup_union, AllCaseEqs()] \\ strip_tac
    >- (
      gvs[lookup_fromAList] \\ imp_res_tac ALOOKUP_MEM
      \\ `¬MEM n' (MAP Section_num t1.code)` by (
        `n' ∉ domain s.code` by fs[domain_lookup]
        \\ qpat_x_assum `domain s.code = _` (fn th => fs[th]))
      \\ `call_args prog t1.ptr_reg t1.len_reg t1.ptr2_reg t1.len2_reg t1.link_reg ∧
          EVERY (λ(l1,l2). l1 = n' ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels prog) ∧
          no_ticks prog` by (
        qpat_x_assum `EVERY _ ps` (mp_tac o ONCE_REWRITE_RULE [EVERY_MEM])
        \\ disch_then drule \\ simp[])
      \\ simp[] \\ conj_tac
      >- (
        qpat_x_assum `EVERY _ (extract_labels prog)` mp_tac
        \\ match_mp_tac EVERY_MONOTONIC \\ simp[FORALL_PROD])
      \\ irule installed_MAP_prog_to_section \\ simp[]
      \\ qpat_x_assum `EVERY _ ps` mp_tac
      \\ match_mp_tac EVERY_MONOTONIC \\ simp[FORALL_PROD])
    \\ first_x_assum drule \\ strip_tac \\ simp[]
    \\ rename1 `installed n' _ (b0,tm0,c0,bs0) q0 t1.code`
    \\ qexistsl_tac [`b0`,`tm0`,`c0`,`bs0`,`q0`]
    \\ conj_tac >- (irule fetch_append \\ simp[])
    \\ irule installed_mono \\ simp[])
  \\ simp[domain_union, domain_fromAList, MAP_prog_to_section_Section_num]
QED

Resume flatten_correct[ShMemOp]:
  rpt gen_tac \\ simp[stackSemTheory.evaluate_def] \\ strip_tac
  \\ qpat_x_assum `installed _ _ _ _ _` mp_tac
  \\ once_rewrite_tac [flatten_def] \\ simp[] \\ strip_tac
  \\ `t1.ds.flags = FEMPTY ∧ t1.clock = s.clock ∧ t1.ffi = s.ffi ∧
      t1.shared_mem_domain = s.sh_mdomain ∧ good_dimindex (:'a) ∧
      (∀x. x ∈ s.sh_mdomain ⇒ w2n x MOD (dimindex (:'a) DIV 8) = 0) ∧
      (∀r v. FLOOKUP s.regs r = SOME v ⇒ FLOOKUP t1.ds.regs r = SOME v)`
       by fs[state_rel_def]
  \\ gvs[AllCaseEqs(), stackSemTheory.word_exp_def, wordSemTheory.word_op_def,
         IS_SOME_EXISTS]
  \\ res_tac
  \\ qexists_tac `0` \\ simp[view_def]
  \\ drule_then (simp o single) installed_Ins_run
  \\ simp[exec_instr_def, stackSemTheory.empty_env_def]
  \\ `∀v. v ∈ s.sh_mdomain ⇒ byte_aligned v` by (
    rw[] \\ irule aligned_byte_aligned \\ simp[])
  \\ `∀w:'a word. TAKE 1 (word_to_bytes w F) = [get_byte 0w w F]` by (
    fs[good_dimindex_def, word_to_bytes_def,
       CONV_RULE numLib.SUC_TO_NUMERAL_DEFN_CONV word_to_bytes_aux_def])
  \\ qexists_tac `SND (share_mem_op op r (Addr a w) (dec_clock t1))`
  \\ Cases_on `op`
  \\ gvs[stackSemTheory.sh_mem_op_def, stackSemTheory.sh_mem_load_def,
         stackSemTheory.sh_mem_store_def, stackSemTheory.sh_mem_load_byte_def,
         stackSemTheory.sh_mem_store_byte_def, stackSemTheory.sh_mem_load16_def,
         stackSemTheory.sh_mem_store16_def, stackSemTheory.sh_mem_load32_def,
         stackSemTheory.sh_mem_store32_def, stackSemTheory.get_var_def,
         stackSemTheory.dec_clock_def, AllCaseEqs()]
  \\ res_tac
  \\ simp[share_mem_op_def, share_mem_load_def, share_mem_store_def, eff_addr_def,
          get_word_def, sh_mem_ok_def, labSemTheory.dec_clock_def, clear_flags_id,
          lab_ext_def]
  \\ qpat_x_assum `state_rel s t1` mp_tac
  \\ simp[state_rel_def, set_reg_def, FLOOKUP_UPDATE] \\ rw[] \\ res_tac \\ fs[]
  \\ gvs[AllCaseEqs()] \\ res_tac \\ simp[]
QED

Resume flatten_correct[DataBufferWrite]:
  rpt gen_tac \\ simp[view_def, stackSemTheory.evaluate_def] \\ strip_tac
  \\ fs[state_rel_def]
QED

Resume flatten_correct[FFI]:
  rpt gen_tac \\ simp[view_def, stackSemTheory.evaluate_def]
  \\ strip_tac \\ gvs[AllCaseEqs(), call_args_def]
  \\ qpat_x_assum `installed _ _ _ _ _` mp_tac
  \\ once_rewrite_tac [flatten_def] \\ simp[] \\ strip_tac
  \\ `t1.ds.flags = FEMPTY ∧ t1.ds.mem = s.memory ∧ t1.ds.mem_domain = s.mdomain ∧
      t1.ds.be = s.be ∧ t1.ffi = s.ffi` by fs[state_rel_def]
  \\ imp_res_tac state_rel_get_word
  \\ qexists_tac `0`
  >~ [`FFI_final`] >- (
    qexists_tac `t1`
    \\ drule_then (simp o single) installed_Ins_run
    \\ simp[exec_instr_def, call_ffi_def, clear_flags_id])
  \\ qexists_tac `t1 with <| ffi := new_ffi;
                          ds := t1.ds with <|
                            mem := write_bytearray w4 new_bytes s.memory s.mdomain s.be;
                            regs := call_regs t1; fp_regs := FEMPTY |> |>`
  \\ drule_then (simp o single) installed_Ins_run
  \\ simp[exec_instr_def, call_ffi_def, clear_flags_id, lab_ext_def]
  \\ simp[call_regs_def]
  \\ qpat_x_assum `state_rel s t1` mp_tac
  \\ simp[state_rel_def, FLOOKUP_DRESTRICT, DOMSUB_FLOOKUP_THM]
  \\ rw[] \\ res_tac \\ fs[] \\ CCONTR_TAC \\ fs[]
QED

Resume flatten_correct[Malloc]:
  rpt gen_tac \\ simp[view_def, stackSemTheory.evaluate_def]
  \\ strip_tac \\ gvs[AllCaseEqs(), call_args_def]
  \\ qpat_x_assum `installed _ _ _ _ _` mp_tac
  \\ once_rewrite_tac [flatten_def] \\ simp[] \\ strip_tac
  \\ `t1.ds.flags = FEMPTY ∧ t1.malloc_oracle = s.malloc_oracle ∧
      t1.malloc_arena = s.malloc_arena ∧ t1.ds.mem_domain = s.mdomain ∧
      t1.ds.mem = s.memory ∧ t1.malloc_state = s.malloc_state` by fs[state_rel_def]
  \\ imp_res_tac state_rel_get_word
  \\ qexists_tac `0` \\ qexists_tac `SND (malloc t1)`
  \\ drule_then (simp o single) installed_Ins_run
  \\ simp[exec_instr_def, clear_flags_id, malloc_def]
  \\ Cases_on `s.malloc_oracle 0`
  \\ Cases_on `malloc_ok s.malloc_arena s.mdomain q (w2n sz)`
  \\ gvs[call_regs_def, lab_ext_def]
  \\ qpat_x_assum `state_rel s t1` mp_tac
  \\ simp[state_rel_def, FLOOKUP_DRESTRICT, DOMSUB_FLOOKUP_THM, FLOOKUP_UPDATE]
  \\ rw[] \\ res_tac \\ fs[]
  >~ [`w2n x MOD _ = 0`] >- (
    drule_at (Pos last) mallocSemTheory.malloc_span_byte_aligned
    \\ impl_tac >- fs[mallocSemTheory.malloc_ok_def]
    \\ `LOG2 4 = 2 ∧ LOG2 8 = 3` by EVAL_TAC
    \\ fs[good_dimindex_def, alignmentTheory.byte_aligned_def,
          alignmentTheory.aligned_w2n]
    \\ rfs[])
  \\ gvs[AllCaseEqs()] \\ strip_tac \\ gvs[]
QED

Resume flatten_correct[Free]:
  rpt gen_tac \\ simp[view_def, stackSemTheory.evaluate_def]
  \\ strip_tac \\ gvs[AllCaseEqs(), call_args_def]
  \\ qpat_x_assum `installed _ _ _ _ _` mp_tac
  \\ once_rewrite_tac [flatten_def] \\ simp[] \\ strip_tac
  \\ `t1.ds.flags = FEMPTY ∧ t1.ds.mem_domain = s.mdomain ∧
      t1.malloc_state = s.malloc_state` by fs[state_rel_def]
  \\ imp_res_tac state_rel_get_word
  \\ qexists_tac `0` \\ qexists_tac `SND (free t1)`
  \\ drule_then (simp o single) installed_Ins_run
  \\ simp[exec_instr_def, clear_flags_id, free_def]
  \\ gvs[call_regs_def, lab_ext_def]
  \\ qpat_x_assum `state_rel s t1` mp_tac
  \\ simp[state_rel_def, FLOOKUP_DRESTRICT, DOMSUB_FLOOKUP_THM]
  \\ rw[] \\ res_tac \\ fs[]
QED

Resume flatten_correct[LocValue]:
  rpt gen_tac \\ simp[view_def, stackSemTheory.evaluate_def] \\ rw[]
  \\ qpat_x_assum `installed _ _ _ _ _` mp_tac \\ simp[Once flatten_def] \\ strip_tac
  \\ `t1.ds.flags = FEMPTY` by fs[state_rel_def]
  \\ qexists_tac `0` \\ qexists_tac `t1 with ds := set_reg r (Loc l1 l2) t1.ds`
  \\ drule_then (simp o single) installed_Ins_run
  \\ simp[exec_instr_def, clear_flags_id, set_reg_def, lab_ext_def]
  \\ drule state_rel_set_var \\ simp[set_reg_def]
QED

Finalise flatten_correct;

(* -- calling a function from the top -- *)

(* the run from the label 0 of section start is a run of its body *)
Theorem call_view:
  stackSem$evaluate (Call NONE (INL start) NONE live,s1) = (res,s2) ∧
  res ≠ SOME Error ∧
  state_rel s1 (t1:('a,'c,'ffi,inst,asm_cond) labSem$state) ∧
  t1.pc = Lab start 0 ∧ s1.clock ≠ 0 ⇒
  ∃P Q ck t2.
    (∀c. asm_evaluate (t1 with clock := c) = lab_cont P (t1 with clock := c)) ∧
    ¬bad_fun_return res ∧
    view P Q start [] [] res s2 (t1 with clock := t1.clock - 1) ck t2
Proof
  simp[stackSemTheory.evaluate_def, stackSemTheory.find_code_def,
       stackSemTheory.fix_clock_evaluate]
  \\ strip_tac \\ gvs[AllCaseEqs()]
  \\ rename1 `lookup start s1.code = SOME z` \\ PairCases_on `z` \\ fs[]
  \\ drule_all state_rel_code \\ strip_tac
  \\ rename1 `Block (SOME 0) b tm cc :: bs`
  \\ `t1.ds.flags = FEMPTY` by fs[state_rel_def]
  \\ qexists_tac `(b,tm,cc,bs)` \\ qexists_tac `q`
  \\ `∀c. asm_evaluate (t1 with clock := c) = lab_cont (b,tm,cc,bs) (t1 with clock := c)`
       by (gen_tac \\ drule_then (simp o single) asm_evaluate_fetch)
  \\ simp[]
  \\ drule flatten_correct
  \\ disch_then (qspecl_then [`T`,`start`,`next_lab z0 2`,`[]`,`[]`,
       `t1 with clock := t1.clock - 1`,`(b,tm,cc,bs)`,`q`] mp_tac)
  \\ impl_tac >- (
    drule_then (qspec_then `domain live` assume_tac) state_rel_cut_regs
    \\ drule state_rel_dec_clock
    \\ simp[stackSemTheory.dec_clock_def, labSemTheory.dec_clock_def])
  \\ simp[]
QED

(* the halting stub: label 1 halts the program *)
Definition halt_assum_def:
  halt_assum (:(α#'ffi#'c)) code <=>
   !(s:(α,'c,'ffi)stackSem$state).
     subspt code s.code /\ s.clock <> 0 ==>
     ∃t. evaluate (Call NONE (INL 1) NONE LN,s) = (SOME (Halt 0w),t) /\
         t.ffi = s.ffi /\ t.clock = s.clock - 1
End

Theorem flatten_call_correct:
  stackSem$evaluate (Call NONE (INL start) NONE live,s1) = (res,s2) ∧
  state_rel s1 (t1:('a,'c,'ffi,inst,asm_cond) labSem$state) ∧
  t1.pc = Lab start 0 ∧ s1.clock ≠ 0 ∧
  halt_assum (:'a#'ffi#'c) s1.code ∧
  (res = SOME TimeOut ∨ res = SOME (Result (Loc 1 0)) ∨
   (∃w. res = SOME (Halt w)) ∨ (∃f. res = SOME (FinalFFI f))) ⇒
  ∃ck r2 t2.
    asm_evaluate (t1 with clock := t1.clock - 1 + ck) = (r2,t2) ∧
    t2.ffi = s2.ffi ∧
    (res = SOME TimeOut ⇒ r2 = TimeOut) ∧
    (res = SOME (Result (Loc 1 0)) ⇒ r2 = Halt Success) ∧
    (∀w. res = SOME (Halt w) ⇒
         r2 = Halt (if w = 0w then Success else Resource_limit_hit)) ∧
    (∀f. res = SOME (FinalFFI f) ⇒ r2 = Halt (FFI_outcome f))
Proof
  strip_tac
  \\ `res ≠ SOME Error` by (strip_tac \\ fs[])
  \\ drule_all call_view \\ strip_tac
  \\ `t1.clock = s1.clock` by fs[state_rel_def]
  \\ gvs[]
  >~ [`Result (Loc 1 0)`]
  >- (
    fs[view_def]
    \\ imp_res_tac stackPropsTheory.evaluate_mono
    \\ qpat_x_assum `evaluate (Call NONE (INL start) NONE live,_) = _` kall_tac
    \\ qpat_x_assum `halt_assum _ _` (mp_tac o REWRITE_RULE [halt_assum_def])
    \\ disch_then (qspec_then `s2 with clock := s2.clock + 1` mp_tac) \\ simp[]
    \\ strip_tac
    \\ drule call_view
    \\ disch_then (qspec_then `t2 with <| pc := Lab 1 0; clock := t2.clock + 1 |>` mp_tac)
    \\ `t2.clock = s2.clock` by fs[state_rel_def]
    \\ impl_tac >- (
      simp[] \\ qpat_assum `state_rel s2 t2`
        (mp_tac o GEN_ALL o MATCH_MP state_rel_with_clock)
      \\ simp[])
    \\ strip_tac \\ fs[view_def]
    \\ qexists_tac `ck + ck'` \\ qexists_tac `t2'`
    \\ qpat_x_assum `∀ck1. lab_cont P _ = _` (qspec_then `ck'` mp_tac)
    \\ qpat_x_assum `lab_cont P' _ = _` mp_tac
    \\ simp[])
  \\ fs[view_def] \\ qexists_tac `ck`
  \\ qpat_x_assum `lab_cont P _ = _` mp_tac \\ simp[] \\ rw[]
QED

Theorem stack_semantics_not_fail:
  ∀live start (s:('a,'c,'ffi) stackSem$state) k.
    stackSem$semantics live start s ≠ Fail ⇒
    FST (stackSem$evaluate (Call NONE (INL start) NONE live,s with clock := k)) =
      SOME TimeOut ∨
    FST (stackSem$evaluate (Call NONE (INL start) NONE live,s with clock := k)) =
      SOME (Result (Loc 1 0)) ∨
    (∃w. FST (stackSem$evaluate (Call NONE (INL start) NONE live,s with clock := k)) =
           SOME (Halt w)) ∨
    (∃f. FST (stackSem$evaluate (Call NONE (INL start) NONE live,s with clock := k)) =
           SOME (FinalFFI f))
Proof
  rpt gen_tac \\ simp[stackSemTheory.semantics_def] \\ IF_CASES_TAC \\ fs[]
  \\ first_x_assum (qspec_then `k` mp_tac) \\ rw[] \\ fs[]
QED

Theorem lprefix_chain_mono[local]:
  (∀k p. f k ≼ f (k + p)) ⇒
  lprefix_chain (IMAGE (λk:num. fromList (f k)) UNIV)
Proof
  strip_tac
  \\ simp[Once (GSYM o_DEF), IMAGE_COMPOSE]
  \\ irule prefix_chain_lprefix_chain
  \\ simp[prefix_chain_def, PULL_EXISTS]
  \\ metis_tac[LESS_EQ_CASES, LESS_EQ_EXISTS]
QED

Theorem flatten_semantics:
  halt_assum (:'a#'ffi#'c) (s1:('a,'c,'ffi) stackSem$state).code ∧
  state_rel s1 (t1:('a,'c,'ffi,inst,asm_cond) labSem$state) ∧
  t1.pc = Lab start 0 ∧
  stackSem$semantics live start s1 ≠ Fail ⇒
  asm_semantics t1 = stackSem$semantics live start s1
Proof
  strip_tac
  \\ `∀k. FST (asm_evaluate (t1 with clock := k)) ≠ Error` by (
    rpt strip_tac
    \\ rename1 `FST (asm_evaluate (t1 with clock := k1)) = Error`
    \\ Cases_on `stackSem$evaluate (Call NONE (INL start) NONE live,
                                   s1 with clock := k1 + 1)`
    \\ drule flatten_call_correct
    \\ disch_then (qspec_then `t1 with clock := k1 + 1` mp_tac)
    \\ impl_tac >- (
      simp[state_rel_with_clock]
      \\ qspecl_then [`live`,`start`,`s1`,`k1 + 1`] mp_tac stack_semantics_not_fail
      \\ simp[])
    \\ strip_tac
    \\ qpat_x_assum `asm_evaluate _ = (r2,t2)` mp_tac
    \\ Cases_on `asm_evaluate (t1 with clock := k1)` \\ fs[]
    \\ drule (GEN_ALL labPropsTheory.evaluate_add_clock) \\ simp[]
    \\ disch_then (qspec_then `ck` mp_tac) \\ simp[]
    \\ rpt strip_tac \\ gvs[]
    \\ qspecl_then [`live`,`start`,`s1`,`k1 + 1`] mp_tac stack_semantics_not_fail
    \\ simp[] \\ strip_tac \\ gvs[])
  \\ simp[stackSemTheory.semantics_def]
  \\ IF_CASES_TAC
  >- (gvs[] \\ qspecl_then [`live`,`start`,`s1`,`k`] mp_tac stack_semantics_not_fail \\ simp[])
  \\ DEEP_INTRO_TAC some_intro \\ simp[]
  \\ conj_tac
  >- (
    rpt strip_tac \\ simp[labSemTheory.semantics_def]
    \\ DEEP_INTRO_TAC some_intro \\ simp[]
    \\ conj_tac
    >- (
      rpt strip_tac \\ rveq
      \\ rename1 `asm_evaluate (t1 with clock := k2) = (Halt out2,t3)`
      \\ `k ≠ 0` by (strip_tac \\ gvs[stackSemTheory.evaluate_def, AllCaseEqs()])
      \\ qspecl_then [`live`,`start`,`s1`,`k`] mp_tac stack_semantics_not_fail
      \\ simp[] \\ strip_tac \\ gvs[]
      \\ (
        drule flatten_call_correct
        \\ disch_then (qspec_then `t1 with clock := k` mp_tac)
        \\ impl_tac >- simp[state_rel_with_clock]
        \\ strip_tac \\ gvs[]
        \\ drule lab_evaluate_det
        \\ disch_then (qspecl_then [`t3`,`Halt out2`,`k2`] mp_tac) \\ gvs[]))
    \\ `k ≠ 0` by (strip_tac \\ gvs[stackSemTheory.evaluate_def, AllCaseEqs()])
    \\ qspecl_then [`live`,`start`,`s1`,`k`] mp_tac stack_semantics_not_fail
    \\ simp[] \\ strip_tac \\ gvs[]
    \\ (
      drule flatten_call_correct
      \\ disch_then (qspec_then `t1 with clock := k` mp_tac)
      \\ impl_tac >- simp[state_rel_with_clock]
      \\ strip_tac \\ gvs[] \\ metis_tac[]))
  \\ strip_tac
  \\ `∀k. FST (stackSem$evaluate (Call NONE (INL start) NONE live,
                                 s1 with clock := k)) = SOME TimeOut` by (
    gen_tac
    \\ Cases_on `stackSem$evaluate (Call NONE (INL start) NONE live,
                                   s1 with clock := k)`
    \\ qspecl_then [`live`,`start`,`s1`,`k`] mp_tac stack_semantics_not_fail
    \\ qpat_x_assum `∀k t r outcome. _` (qspecl_then [`k`,`r`] mp_tac)
    \\ rw[] \\ gvs[])
  \\ simp[labSemTheory.semantics_def]
  \\ DEEP_INTRO_TAC some_intro \\ simp[]
  \\ conj_tac
  >- (
    rpt strip_tac
    \\ rename1 `asm_evaluate (t1 with clock := k1) = (Halt out1,t3)`
    \\ qpat_assum `∀k. FST (stackSem$evaluate _) = SOME TimeOut`
         (qspec_then `k1 + 1` mp_tac)
    \\ Cases_on `stackSem$evaluate (Call NONE (INL start) NONE live,
                                   s1 with clock := k1 + 1)`
    \\ simp[] \\ strip_tac
    \\ drule flatten_call_correct
    \\ disch_then (qspec_then `t1 with clock := k1 + 1` mp_tac)
    \\ impl_tac >- simp[state_rel_with_clock]
    \\ strip_tac \\ gvs[]
    \\ qpat_x_assum `asm_evaluate _ = (TimeOut,_)` mp_tac
    \\ drule (GEN_ALL labPropsTheory.evaluate_add_clock) \\ simp[])
  \\ strip_tac
  \\ `∀k. ∃ck. (SND (asm_evaluate (t1 with clock := k + ck))).ffi =
               (SND (stackSem$evaluate (Call NONE (INL start) NONE live,
                                       s1 with clock := k + 1))).ffi` by (
    gen_tac
    \\ qpat_assum `∀k. FST (stackSem$evaluate _) = SOME TimeOut`
         (qspec_then `k + 1` mp_tac)
    \\ Cases_on `stackSem$evaluate (Call NONE (INL start) NONE live,
                                   s1 with clock := k + 1)`
    \\ simp[] \\ strip_tac
    \\ drule flatten_call_correct
    \\ disch_then (qspec_then `t1 with clock := k + 1` mp_tac)
    \\ impl_tac >- simp[state_rel_with_clock]
    \\ strip_tac \\ gvs[] \\ qexists_tac `ck` \\ simp[])
  \\ irule IMP_build_lprefix_lub_EQ
  \\ rpt conj_tac
  >- (ho_match_mp_tac lprefix_chain_mono \\ simp[lab_evaluate_io_events_mono])
  >- (
    ho_match_mp_tac lprefix_chain_mono
    \\ qx_genl_tac [`k`,`p`]
    \\ qspecl_then [`Call NONE (INL start) NONE live`,`s1 with clock := k`] mp_tac
         (Q.INST [`extra` |-> `p`] stackPropsTheory.evaluate_add_clock_io_events_mono)
    \\ simp[])
  \\ simp[lprefix_rel_def, PULL_EXISTS, LPREFIX_fromList, from_toList]
  \\ gen_tac
  \\ qpat_x_assum `∀k. ∃ck. _` (qspec_then `k` strip_assume_tac)
  >- (
    qexists_tac `k + 1`
    \\ pop_assum (fn th => rewrite_tac [GSYM th])
    \\ simp[lab_evaluate_io_events_mono])
  \\ qexists_tac `k + ck`
  \\ pop_assum SUBST1_TAC
  \\ qspecl_then [`Call NONE (INL start) NONE live`,`s1 with clock := k`] mp_tac
       (Q.INST [`extra` |-> `1`] stackPropsTheory.evaluate_add_clock_io_events_mono)
  \\ simp[]
QED


(* -- initial states -- *)

Definition make_init_def:
  make_init hg code coracle regs save_regs
      (s:('a,'c,'ffi,inst,asm_cond) labSem$state) =
    <| regs    := DRESTRICT s.ds.regs (set regs)
     ; fp_regs    := FEMPTY
     ; memory  := s.ds.mem
     ; mdomain := s.ds.mem_domain
     ; sh_mdomain := s.shared_mem_domain
     ; use_stack := F
     ; use_store := F
     ; use_alloc := F
     ; compile := (λc p. s.compile c (MAP (prog_to_section s.ptr_reg) p))
     ; compile_oracle := coracle
     ; code_buffer := s.code_buffer
     ; clock   := s.clock
     ; code    := code
     ; ffi     := s.ffi
     ; ffi_save_regs := save_regs
     ; malloc_oracle := s.malloc_oracle
     ; malloc_state := s.malloc_state
     ; malloc_arena := s.malloc_arena
     ; heap_grow := hg
     ; be      := s.ds.be |> :(α,'c,'ffi)stackSem$state
End

Overload stack_to_lab_compile[local] = ``stack_to_lab$compile``
Overload stack_names_compile[local] = ``stack_names$compile``
Overload stack_alloc_compile[local] = ``stack_alloc$compile``
Overload stack_remove_compile[local] = ``stack_remove$compile``

Definition full_make_init_def:
  full_make_init aw stack_conf data_conf max_heap sp offset (bitmaps:'a word list) code s4 save_regs data_sp coracle =
  let ggc = is_gen_gc data_conf.gc_kind in
  let jump = stack_conf.jump in
  let code1 = stack_alloc$compile aw data_conf (stack_rawcall$compile code) in
  let code2 = compile aw jump offset ggc max_heap (malloc_heap_lim (arch_width_bits aw) data_conf) sp InitGlobals_location code1 in
  let code3 = fromAList (stack_names$compile stack_conf.reg_names code2) in
  let coracle1 = (I ## MAP prog_comp ## I) o coracle in
  let coracle2 = (I ## MAP (prog_comp aw jump offset sp) ## I) o coracle1 in
  let coracle3 = (I ## stack_names$compile stack_conf.reg_names ## I) o coracle2 in
  let hg = data_conf.malloc_heap in
  let s3 = make_init hg code3 coracle3 (MAP (find_name stack_conf.reg_names) [2;3;4]) save_regs s4 in
  let s2 = make_init stack_conf.reg_names (fromAList code2) coracle2 s3 in
  let lim = heap_grow_limit (arch_width_bits aw) data_conf in
  let s1 = (if data_conf.malloc_heap
            then make_init_malloc_any aw ggc max_heap lim bitmaps data_sp coracle1 jump offset sp (fromAList code1) s2
            else make_init_any aw ggc max_heap bitmaps data_sp coracle1 jump offset sp (fromAList code1) s2) in
    (make_init data_conf (fromAList code) coracle s1,
     if data_conf.malloc_heap
     then make_init_malloc_opt aw ggc lim bitmaps data_sp coracle1 jump offset sp (fromAList code1) s2
     else make_init_opt aw ggc max_heap bitmaps data_sp coracle1 jump offset sp (fromAList code1) s2)
End

Theorem full_make_init_compile_oracle:
   FST (full_make_init aw stack_conf data_conf max_heap sp offset bitmaps code s4
          save_regs data_sp coracle) =
   FST (full_make_init aw stack_conf data_conf max_heap sp offset bitmaps code s4
          save_regs data_sp coracle') with compile_oracle := coracle
Proof
  simp [full_make_init_def,stack_allocProofTheory.make_init_def]
  \\ reverse CASE_TAC
  >- (
    qmatch_goalsub_abbrev_tac `make_init_any aw GGC MH BM DSP CO1 JP OFF SP CD S2`
    \\ qabbrev_tac `CO1' = (I ## MAP prog_comp ## I) o coracle'`
    \\ qmatch_goalsub_abbrev_tac `make_init_any aw GGC MH BM DSP CO1' JP OFF SP CD S2'`
    \\ `make_init_any aw GGC MH BM DSP CO1 JP OFF SP CD S2 =
        make_init_any aw GGC MH BM DSP CO1' JP OFF SP CD S2' with
          compile_oracle := CO1`
         by (irule make_init_any_oracle_cong
             \\ qexists_tac `(I ## MAP (prog_comp aw JP OFF SP) ## I) o CO1`
             \\ simp [Abbr `S2`,Abbr `S2'`,stack_namesProofTheory.make_init_def,
                      make_init_def])
    \\ simp [])
  \\ qmatch_goalsub_abbrev_tac `make_init_malloc_any aw GGC MH N BM DSP CO1 JP OFF SP CD S2`
  \\ qabbrev_tac `CO1' = (I ## MAP prog_comp ## I) o coracle'`
  \\ qmatch_goalsub_abbrev_tac `make_init_malloc_any aw GGC MH N BM DSP CO1' JP OFF SP CD S2'`
  \\ `make_init_malloc_any aw GGC MH N BM DSP CO1 JP OFF SP CD S2 =
      make_init_malloc_any aw GGC MH N BM DSP CO1' JP OFF SP CD S2' with
        compile_oracle := CO1`
       by (irule make_init_malloc_any_oracle_cong
           \\ qexists_tac `(I ## MAP (prog_comp aw JP OFF SP) ## I) o CO1`
           \\ simp [Abbr `S2`,Abbr `S2'`,stack_namesProofTheory.make_init_def,
                    make_init_def])
  \\ simp []
QED

Theorem full_make_init_lab_oracle:
   full_make_init aw stack_conf data_conf max_heap sp offset bitmaps code
     (s4 with compile_oracle := co) save_regs data_sp coracle =
   full_make_init aw stack_conf data_conf max_heap sp offset bitmaps code s4
     save_regs data_sp coracle
Proof
  simp [full_make_init_def, make_init_def]
QED

Theorem full_make_init_buffer:
    (FST(full_make_init aw a b c d e f g h i j k)).code_buffer.buffer = [] ∧
  (FST(full_make_init aw a b c d e f g h i j k)).data_buffer.buffer = []
Proof
  fs [full_make_init_def,stack_allocProofTheory.make_init_def] >>
  CASE_TAC >>
  fs [make_init_any_buffers,make_init_malloc_any_buffers]
QED

Theorem full_make_init_ffi:
    (FST(full_make_init aw a b c d e f g h i j k)).ffi = h.ffi
Proof
  fs [full_make_init_def,stack_allocProofTheory.make_init_def] >>
  CASE_TAC >>
  fs [stack_removeProofTheory.make_init_any_ffi,make_init_malloc_any_ffi] \\
  EVAL_TAC
QED

Theorem full_make_init_compile:
   (FST(full_make_init aw a b c d e f g h i j k)).compile =
   (λc. (λp. h.compile c (MAP (prog_to_section h.ptr_reg) (MAP (prog_comp a.reg_names) (MAP (prog_comp aw a.jump e d) p)))) o MAP prog_comp)
Proof
  fs [full_make_init_def,stack_allocProofTheory.make_init_def]
  \\ CASE_TAC
  \\ simp [make_init_any_compile,make_init_malloc_any_compile]
  \\ EVAL_TAC \\ fs[]
QED

Definition memory_assumption_def:
  memory_assumption rnames (bitmaps:'a word list) data_sp
      (t:('a,'c,'ffi,inst,asm_cond) labSem$state) =
    ∃ptr2 ptr3 ptr4 bitmap_ptr.
      FLOOKUP t.ds.regs (find_name rnames 2) = SOME (Word ptr2) ∧
      FLOOKUP t.ds.regs (find_name rnames 3) = SOME (Word ptr3) ∧
      FLOOKUP t.ds.regs (find_name rnames 4) = SOME (Word ptr4) ∧
      t.ds.mem ptr2 = Word bitmap_ptr ∧
      t.ds.mem (ptr2 + bytes_in_word) =
          Word (bitmap_ptr + bytes_in_word * n2w (LENGTH bitmaps)) ∧
      t.ds.mem (ptr2 + 2w * bytes_in_word) =
          Word (bitmap_ptr + bytes_in_word * n2w data_sp +
                bytes_in_word * n2w (LENGTH bitmaps)) ∧
      t.ds.mem (ptr2 + 3w * bytes_in_word) = Word t.code_buffer.position ∧
      t.ds.mem (ptr2 + 4w * bytes_in_word) =
          Word (t.code_buffer.position + n2w t.code_buffer.space_left) ∧
      t.code_buffer.buffer = [] /\
      t.malloc_state = {} /\ DISJOINT t.ds.mem_domain t.malloc_arena /\
      ptr2 ≤₊ ptr4 ∧ byte_aligned ptr2 /\
      byte_aligned ptr4 /\ byte_aligned bitmap_ptr /\
      1024w * bytes_in_word ≤₊ ptr4 - ptr2 /\
     (word_list bitmap_ptr (MAP Word bitmaps) *
      word_list_exists (bitmap_ptr + bytes_in_word * n2w (LENGTH bitmaps)) data_sp *
      word_list_exists ptr2
        (w2n (-1w * ptr2 + ptr4) DIV w2n (bytes_in_word:'a word)))
       (fun2set (t.ds.mem,t.ds.mem_domain))
End

(* A version of memory_assumption without assumptions about the contents of the
   first five words of the heap. It is for code that does not use the bitmaps
   and the code and data buffers (outside of one unreachable stub). *)
Definition memory_assumption_words_def:
  memory_assumption_words rnames (bitmaps:'a word list) data_sp start code
      (t:('a,'c,'ffi,inst,asm_cond) labSem$state) <=>
    LENGTH bitmaps + data_sp + 1 < dimword (:'a) /\
    (?stub. no_bitmaps_code stub (fromAList code) /\ start <> stub /\ stub <> 1) /\
    (!r x. FLOOKUP t.ds.regs r = SOME x ==> ?w. x = Word w) /\
    (!a. ?w. t.ds.mem a = Word w) /\
    ∃ptr2 ptr3 ptr4.
      FLOOKUP t.ds.regs (find_name rnames 2) = SOME (Word ptr2) ∧
      FLOOKUP t.ds.regs (find_name rnames 3) = SOME (Word ptr3) ∧
      FLOOKUP t.ds.regs (find_name rnames 4) = SOME (Word ptr4) ∧
      t.code_buffer.buffer = [] /\
      t.malloc_state = {} /\ DISJOINT t.ds.mem_domain t.malloc_arena /\
      ptr2 ≤₊ ptr4 ∧ byte_aligned ptr2 /\ byte_aligned ptr4 /\
      1024w * bytes_in_word ≤₊ ptr4 + -1w * ptr2 /\
      word_list_exists ptr2
        (w2n (ptr4 + -1w * ptr2) DIV w2n (bytes_in_word:'a word))
        (fun2set (t.ds.mem,t.ds.mem_domain))
End

(* the two ways to establish the assumption about the initial memory *)
Definition memory_assumption_either_def:
  memory_assumption_either rnames (bitmaps:'a word list) data_sp start code mh
      (t:('a,'c,'ffi,inst,asm_cond) labSem$state) <=>
    memory_assumption rnames bitmaps data_sp t \/
    ~mh /\ memory_assumption_words rnames bitmaps data_sp start code t
End

Theorem halt_assum_lemma[local]:
  halt_assum (:α#'ffi#'c)
     (fromAList (stack_names$compile f
       (compile aw jump off gen max_heap mhp k l code)))
Proof
  fs [halt_assum_def] \\ rw []
  \\ fs [stackSemTheory.evaluate_def,
         stackSemTheory.find_code_def]
  \\ fs [stack_namesTheory.compile_def,
         stack_namesTheory.prog_comp_def,
         stack_removeTheory.compile_def,
         stack_removeTheory.init_stubs_def,
         subspt_def,
         lookup_fromAList,domain_fromAList]
  \\ first_x_assum(qspec_then`1`mp_tac) \\ simp[]
  \\ simp [stack_namesTheory.comp_def, stackSemTheory.evaluate_def,
          stackSemTheory.empty_env_def, stackSemTheory.dec_clock_def]
QED

Theorem state_rel_make_init:
  state_rel (make_init hg code coracle regs save_regs t)
            (t:('a,'c,'ffi,inst,asm_cond) labSem$state) ⇔
    (∀n prog md. lookup n code = SOME (prog,md) ⇒
       call_args prog t.ptr_reg t.len_reg t.ptr2_reg t.len2_reg t.link_reg ∧
       EVERY (λ(l1,l2). l1 = n) (extract_labels prog) ∧ no_ticks prog ∧
       ∃b tm c bs q. fetch (Lab n 0) t.code = SOME (Block (SOME 0) b tm c :: bs) ∧
         installed n (append (FST (flatten t.ptr_reg T prog n (next_lab prog 2) [] [])))
           (b,tm,c,bs) q t.code) ∧
    t.ds.flags = FEMPTY ∧
    domain code = set (MAP Section_num t.code) ∧
    t.link_reg ≠ t.len_reg ∧ t.link_reg ≠ t.ptr_reg ∧
    t.link_reg ≠ t.len2_reg ∧ t.link_reg ≠ t.ptr2_reg ∧
    t.link_reg ∉ save_regs ∧ t.ffi_save_regs = save_regs ∧
    (∀x. x ∈ t.ds.mem_domain ⇒ w2n x MOD (dimindex (:'a) DIV 8) = 0) ∧
    (∀x. x ∈ t.shared_mem_domain ⇒ w2n x MOD (dimindex (:'a) DIV 8) = 0) ∧
    t.compile_oracle = (λn. let (c,p,_) = coracle n in
                              (c, MAP (prog_to_section t.ptr_reg) p)) ∧
    (∀k. let (c,ps,_) = coracle k in
      EVERY (λ(n,p,md).
        call_args p t.ptr_reg t.len_reg t.ptr2_reg t.len2_reg t.link_reg ∧
        EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels p) ∧
        ALL_DISTINCT (extract_labels p) ∧ no_ticks p) ps ∧
      ALL_DISTINCT (MAP FST ps)) ∧
    good_dimindex (:'a)
Proof
  simp[state_rel_def, make_init_def, FLOOKUP_DRESTRICT]
  \\ eq_tac \\ strip_tac \\ fs[] \\ rpt strip_tac \\ res_tac
QED

Theorem MAP_FST_compile_compile[local]:
  MAP FST (compile aw jump off gen max_heap mhp k InitGlobals_location
              (stack_alloc$compile aw c
                 (stack_rawcall$compile code))) =
    0::1::2::gc_stub_location::MAP FST code
Proof
  fs [stack_removeTheory.compile_def,stack_removeTheory.init_stubs_def,
      stack_allocTheory.compile_def,stack_rawcallTheory.compile_def,
      stack_allocTheory.stubs_def,stack_removeTheory.prog_comp_def]
  \\ rename [`comp_top ii`]
  \\ Induct_on `code` \\ fs []
  \\ fs [stack_removeTheory.prog_comp_def,FORALL_PROD,
         stack_allocTheory.prog_comp_def]
QED

val sextract_labels_def = stackPropsTheory.extract_labels_def

Theorem next_lab_non_zero[allow_rebind]:
    ∀p. 1 ≤ next_lab p 1 /\
        2 ≤ next_lab p 2
Proof
  once_rewrite_tac [next_lab_EQ_MAX] \\ fs [MAX_DEF]
QED

Theorem extract_label_store_list_code[local]:
  ∀aw a t ls.
  extract_labels (store_list_code aw a t ls) = []
Proof
  ho_match_mp_tac stack_removeTheory.store_list_code_ind>>
  EVAL_TAC>>fs[]
QED


Theorem stack_compile_lab_pres:
  EVERY (λn. n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ gc_stub_location) (MAP FST prog) ∧
  EVERY (λ(n,p,md).
           EVERY (λ(l1,l2).l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels p) ∧
           ALL_DISTINCT (extract_labels p)) prog ∧
  ALL_DISTINCT (MAP FST prog) ⇒
  ALL_DISTINCT (MAP FST (stack_names$compile f
    (stack_remove$compile aw jump offset gen max_heap mhp sp InitGlobals_location
       (stack_alloc$compile aw c (stack_rawcall$compile prog))))) ∧
  EVERY (λ(n,p,md).
           EVERY (λ(l1,l2).l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels p) ∧
           ALL_DISTINCT (extract_labels p))
    (stack_names$compile f
      (stack_remove$compile aw jump offset gen max_heap mhp sp InitGlobals_location
         (stack_alloc$compile aw c (stack_rawcall$compile prog))))
Proof
  rw [] >-
   (fs [MAP_FST_compile_compile] >>
    fs [EVERY_MEM] >> CCONTR_TAC >> fs [] >> res_tac >> fs [] >>
    pop_assum mp_tac >> EVAL_TAC) >>
  fs [EVERY_MEM,FORALL_PROD] >> rpt gen_tac >> strip_tac >>
  fs [stack_namesTheory.compile_def,MEM_MAP] >>
  PairCases_on `y` >>
  fs [stack_namesTheory.prog_comp_def,GSYM stack_names_lab_pres] >> rveq >>
  fs [GSYM stack_names_lab_pres] >>
  fs [stack_removeTheory.compile_def,stack_removeTheory.init_stubs_def,MEM_MAP] >>
  rveq >> EVAL_TAC >> BasicProvers.EVERY_CASE_TAC >>
  EVAL_TAC >> fs [extract_label_store_list_code] >>
  PairCases_on `y` >>
  fs [stack_removeTheory.prog_comp_def,GSYM stack_remove_lab_pres] >> rveq >>
  fs [GSYM stack_remove_lab_pres] >>
  fs [stack_allocTheory.compile_def,stack_allocTheory.stubs_def,MEM_MAP] >>
  EVAL_TAC >> TRY TOP_CASE_TAC >>
  EVAL_TAC >> TRY TOP_CASE_TAC >>
  EVAL_TAC >> fs [] >> TRY (rw [] \\ EVAL_TAC \\ NO_TAC) >>
  PairCases_on `y` >>
  fs [stack_allocTheory.prog_comp_def] >>
  rename1 `stack_alloc$comp name (next_lab body 2) body` >>
  Q.SPECL_THEN [`name`,`next_lab body 2`,`body`] mp_tac stack_alloc_lab_pres >>
  fs [] >> impl_tac >-
   (fs [stack_rawcallTheory.compile_def] >>
    rename [`comp_top ii`] >>
    fs [MEM_MAP,EXISTS_PROD] >>
    rveq >> fs [stack_rawcallProofTheory.extract_labels_comp] >>
    res_tac >> fs [EVERY_MEM,FORALL_PROD] >>
    metis_tac []) >>
  rw [] >> pairarg_tac >> fs [EVERY_MEM] >> res_tac >> fs []
QED

Theorem stack_to_lab_compile_lab_pres:
  EVERY (λn. n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ gc_stub_location) (MAP FST prog) ∧
  EVERY (λ(n,p,md).
           let labs = extract_labels p in
             EVERY (λ(l1,l2).l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) labs ∧
             ALL_DISTINCT labs) prog ∧
  ALL_DISTINCT (MAP FST prog) ⇒
  labels_ok (compile aw c c2 c3 sp offset prog)
Proof
  rw [stack_to_labTheory.compile_def] >>
  irule prog_to_section_labels_ok >>
  drule_all stack_compile_lab_pres >> simp []
QED

Definition good_code_def:
  good_code sp code ⇔
   ALL_DISTINCT (MAP FST code) ∧
   EVERY (λ(k,prog,md). stack_num_stubs ≤ k ∧ alloc_arg prog) code ∧
   EVERY (λp. call_args p 1 2 3 4 0) (MAP (FST o SND) code) ∧
   EVERY (λp. reg_bound p sp) (MAP (FST o SND) code) ∧
   EVERY
   (λ(n,p,md).
      EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels p) ∧
      ALL_DISTINCT (extract_labels p)) code
End

Definition contain_def:
  contain b = Abbrev b
End

Theorem memory_assumption_propagate[local]:
  memory_assumption rn (bitmaps:'a word list) data_sp t /\
  BIJ (find_name rn) UNIV UNIV /\ good_dimindex (:'a) ==>
  propagate_these
    (stack_namesProof$make_init rn code2 coracle2
       (stack_to_labProof$make_init hg code3 coracle3
          [find_name rn 2; find_name rn 3; find_name rn 4] save_regs t))
    bitmaps data_sp
Proof
  rw [propagate_these_def,stack_namesProofTheory.make_init_def,
      make_init_def,BIJ_FLOOKUP_MAP_KEYS]
  \\ fs [memory_assumption_def,FLOOKUP_DRESTRICT]
QED

Theorem memory_assumption_words_propagate[local]:
  memory_assumption_words rn (bitmaps:'a word list) data_sp start code1 t /\
  BIJ (find_name rn) UNIV UNIV /\ good_dimindex (:'a) ==>
  propagate_either
    (stack_namesProof$make_init rn code2 coracle2
       (stack_to_labProof$make_init hg code3 coracle3
          [find_name rn 2; find_name rn 3; find_name rn 4] save_regs t))
    bitmaps data_sp start code1
Proof
  rewrite_tac [memory_assumption_words_def,propagate_either_def] \\ strip_tac
  \\ disj2_tac \\ reverse conj_tac
  >- (conj_tac >- first_assum ACCEPT_TAC
      \\ qexists_tac `stub` \\ asm_rewrite_tac [])
  \\ simp [propagate_words_def,stack_namesProofTheory.make_init_def,
           make_init_def,BIJ_FLOOKUP_MAP_KEYS]
  \\ simp [FLOOKUP_DRESTRICT]
  \\ rw [] \\ res_tac \\ fs []
QED

Theorem full_make_init_semantics_either:
   full_make_init aw stack_conf data_conf max_heap sp offset
    (bitmaps:'a word list) code t save_regs data_sp coracle = (s,opt) ∧
   good_dimindex(:'a) ∧ arch_width_bits aw = dimindex (:'a) ∧
   (data_conf.malloc_heap ⇒
        data_conf.gc_kind = Simple ∧
        dimindex (:'a) DIV 8 ≤ heap_grow_limit (dimindex (:'a)) data_conf ∧
        ∀a. a ∈ t.ds.mem_domain ⇒ ∃w. t.ds.mem a = Word w) ∧
   t.code = stack_to_lab$compile aw stack_conf data_conf max_heap sp offset code ∧
   t.compile_oracle = (λn.
     let (c,p,b) = coracle n in
       (c,compile_no_stubs aw stack_conf.reg_names stack_conf.jump offset sp p)) ∧
   memory_assumption_either stack_conf.reg_names bitmaps data_sp InitGlobals_location
     (stack_alloc$compile aw data_conf (stack_rawcall$compile code))
     data_conf.malloc_heap t ∧
   max_stack_alloc ≤ max_heap ∧
   t.link_reg ∉ save_regs ∧ t.ffi_save_regs = save_regs ∧
   t.pc = start_pc t.code ∧ t.ds.flags = FEMPTY ∧
   (∀x. x ∈ t.ds.mem_domain ⇒ w2n x MOD (dimindex(:'a) DIV 8) = 0) ∧
   (∀x. x ∈ t.shared_mem_domain ⇒ w2n x MOD (dimindex(:'a) DIV 8) = 0) ∧
   good_code sp code ∧
   (∀n. good_code sp (FST(SND(coracle n)))) ∧
   10 <= sp ∧
   EVERY (λr. (find_name stack_conf.reg_names (r+sp-2)) ∈ save_regs) [2;3;4] ∧
   find_name stack_conf.reg_names 4 = t.len2_reg ∧
   find_name stack_conf.reg_names 3 = t.ptr2_reg ∧
   find_name stack_conf.reg_names 2 = t.len_reg ∧
   find_name stack_conf.reg_names 1 = t.ptr_reg ∧
   find_name stack_conf.reg_names 0 = t.link_reg ∧
   BIJ (find_name stack_conf.reg_names) UNIV UNIV
   ⇒
   Abbrev ((data_conf.malloc_heap /\
            semantics asm_instance t = Terminate Resource_limit_hit t.ffi.io_events) \/
           (opt <> NONE /\ (semantics (insert 0 () LN) InitGlobals_location s ≠ Fail ⇒
            semantics asm_instance t = semantics (insert 0 () LN) InitGlobals_location s)))
Proof
  srw_tac[][full_make_init_def,GSYM contain_def]
  \\ last_x_assum mp_tac \\ LET_ELIM_TAC
  \\ rewrite_tac [contain_def]
  \\ `stackSem$semantics (insert 2 () (insert 3 () (insert 4 () LN))) 0 s2 ≠ Fail ⇒
         labSem$semantics asm_instance t = stackSem$semantics (insert 2 () (insert 3 () (insert 4 () LN))) 0 s2` by (
    strip_tac
    \\ `stackSem$semantics (live_find_name stack_conf.reg_names (insert 2 () (insert 3 () (insert 4 () LN)))) 0 s3 =
        stackSem$semantics (insert 2 () (insert 3 () (insert 4 () LN))) 0 s2` by (
      simp[Abbr`s2`]
      \\ irule stack_namesProofTheory.make_init_semantics
      \\ simp[Abbr`s3`, make_init_def, Abbr`code3`, Abbr`coracle3`]
      \\ simp[Abbr`code2`, Abbr`code1`, MAP_FST_compile_compile]
      \\ fs[good_code_def, EVERY_MEM, MEM_MAP, FORALL_PROD, EXISTS_PROD]
      \\ simp[stackLangTheory.gc_stub_location_eq] \\ rpt strip_tac \\ res_tac
      \\ fs[backend_commonTheory.stack_num_stubs_def])
    \\ pop_assum (fn th => fs[GSYM th])
    \\ irule flatten_semantics
    \\ simp[] \\ conj_tac
    >- (
      simp[stack_to_labTheory.compile_def, stack_namesTheory.compile_def,
           stack_removeTheory.compile_def, stack_removeTheory.init_stubs_def,
           stack_namesTheory.prog_comp_def, prog_to_section_def]
      \\ pairarg_tac \\ simp[start_pc_def])
    \\ conj_tac
    >- simp[Abbr`s3`, make_init_def, Abbr`code3`, Abbr`code2`, halt_assum_lemma]
    \\ simp[Abbr`s3`, state_rel_make_init]
    \\ `t.link_reg ≠ t.len_reg ∧ t.link_reg ≠ t.ptr_reg ∧
        t.link_reg ≠ t.len2_reg ∧ t.link_reg ≠ t.ptr2_reg` by (
      rpt (qpat_x_assum `find_name _ _ = _` (SUBST1_TAC o SYM))
      \\ fs[BIJ_DEF, INJ_DEF] \\ rpt strip_tac \\ res_tac \\ fs[])
    \\ simp[] \\ rpt conj_tac
    >- (
      simp[Abbr`code3`, Abbr`code2`, Abbr`code1`, Abbr`jump`, Abbr`ggc`,
           lookup_fromAList, stack_to_labTheory.compile_def]
      \\ qmatch_goalsub_abbrev_tac `ALOOKUP code4`
      \\ `ALL_DISTINCT (MAP FST code4) ∧
          EVERY (λ(n,p,md).
                   EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels p) ∧
                   ALL_DISTINCT (extract_labels p)) code4` by (
        qunabbrev_tac `code4`
        \\ irule stack_compile_lab_pres
        \\ `∀n. stack_num_stubs ≤ n ⇒ n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ gc_stub_location`
             by (EVAL_TAC \\ fs[])
        \\ fs[good_code_def, EVERY_MEM, MEM_MAP, PULL_EXISTS, FORALL_PROD]
        \\ metis_tac[])
      \\ `EVERY (λp. call_args p t.ptr_reg t.len_reg t.ptr2_reg t.len2_reg t.link_reg)
            (MAP (FST o SND) code4)` by (
        rpt (qpat_x_assum `find_name _ _ = _` (SUBST1_TAC o SYM))
        \\ qunabbrev_tac `code4`
        \\ irule (stack_namesProofTheory.stack_names_call_args
                  |> Q.INST [`p'` |-> `stack_names$compile f p`]
                  |> SIMP_RULE std_ss [])
        \\ irule (GEN_ALL stack_removeProofTheory.stack_remove_call_args)
        \\ irule_at (Pos hd) EQ_REFL
        \\ irule stack_allocProofTheory.stack_alloc_call_args
        \\ fs[stack_rawcallProofTheory.stack_alloc_call_args, good_code_def])
      \\ `EVERY (λ(n,p,md). no_ticks p) code4`
           by simp[Abbr`code4`, stack_names_compile_no_ticks]
      \\ rpt gen_tac \\ strip_tac
      \\ imp_res_tac ALOOKUP_MEM
      \\ rpt conj_tac
      >- (fs[EVERY_MAP, EVERY_MEM, FORALL_PROD] \\ res_tac)
      >- (fs[EVERY_MEM, FORALL_PROD] \\ metis_tac[])
      >- (fs[EVERY_MEM, FORALL_PROD] \\ res_tac)
      \\ irule (Q.SPEC `[]` (Q.GEN `code` installed_MAP_prog_to_section)
                |> SIMP_RULE std_ss [APPEND, MAP, MEM])
      \\ simp[])
    >- simp[Abbr`code3`, domain_fromAList, stack_to_labTheory.compile_def,
            MAP_prog_to_section_Section_num, Abbr`code2`, Abbr`code1`,
            Abbr`jump`, Abbr`ggc`]
    >- (
      simp[FUN_EQ_THM, Abbr`coracle3`, Abbr`coracle2`, Abbr`coracle1`,
           compile_no_stubs_def]
      \\ simp[UNCURRY])
    \\ gen_tac
    \\ qpat_x_assum `∀n. good_code _ _` (qspec_then `k` mp_tac)
    \\ simp[Abbr`coracle3`, Abbr`coracle2`, Abbr`coracle1`]
    \\ Cases_on `coracle k` \\ rename1 `_ = (c0,pr)` \\ PairCases_on `pr`
    \\ simp[]
    \\ strip_tac
    \\ fs[good_code_def]
    \\ drule_then (qspecl_then [`ARB`,`aw`] assume_tac) stack_alloc_call_args
    \\ fs[stack_allocTheory.compile_def,PAIR_MAP]
    \\ drule (stack_remove_call_args
              |> SIMP_RULE (srw_ss()) [EQ_SYM_EQ,Once CONJ_COMM] |> GEN_ALL)
    \\ simp[]
    \\ fs[stack_removeTheory.compile_def,FORALL_AND_THM,GSYM AND_IMP_INTRO]
    \\ disch_then kall_tac
    \\ disch_then (qspecl_then [`offset`,`sp`,`jump`,`aw`] assume_tac)
    \\ drule (stack_names_call_args
              |> SIMP_RULE (srw_ss()) [EQ_SYM_EQ,Once CONJ_COMM] |> GEN_ALL)
    \\ simp[]
    \\ disch_then (qspec_then `stack_conf.reg_names` assume_tac) \\ rfs[]
    \\ fs[Once EVERY_MEM,stack_namesTheory.compile_def,MEM_MAP,PULL_EXISTS,UNCURRY]
    \\ reverse conj_tac
    >- fs[MAP_MAP_o,o_DEF,ETA_AX,prog_comp_eta,
          stack_allocProofTheory.prog_comp_lambda,UNCURRY]
    \\ simp[FORALL_PROD,PULL_FORALL,prog_comp_eta,
            stack_allocProofTheory.prog_comp_lambda,stack_namesTheory.prog_comp_def,
            stack_names_no_ticks]
    \\ ntac 4 strip_tac
    \\ rpt (first_x_assum metadata_drule \\ strip_tac)
    \\ fs[]
    \\ rename1 `stack_alloc$comp name (next_lab body 2) body`
    \\ imp_res_tac stack_alloc_lab_pres
    \\ ntac 2 (pop_assum kall_tac)
    \\ pop_assum (qspec_then `next_lab body 2` assume_tac) \\ fs[]
    \\ pairarg_tac \\ fs[]
    \\ metis_tac[stack_names_lab_pres,stack_remove_lab_pres])
  \\ `discharge_these aw stack_conf.jump offset ggc max_heap (malloc_heap_lim (arch_width_bits aw) data_conf) sp InitGlobals_location coracle1 code1 s2` by (
    simp[discharge_these_def] \\ fs[good_code_def]
    \\ simp[Abbr`s2`]
    \\ conj_tac
    >- (
      imp_res_tac stack_rawcallProofTheory.stack_rawcall_reg_bound \\
      imp_res_tac stack_alloc_reg_bound \\
      rfs[EVERY_MEM,MEM_MAP,FORALL_PROD,PULL_EXISTS,Abbr`code1`] \\
      first_x_assum(qspecl_then[`data_conf`,`aw`]mp_tac) \\ simp[] \\
      ntac 5 strip_tac \\
      conj_tac >- metis_tac[] \\
      fs[stack_allocTheory.compile_def,stack_allocTheory.stubs_def]
      >- EVAL_TAC
      \\ fs[stack_allocProofTheory.prog_comp_lambda,MEM_MAP,EXISTS_PROD,
            stack_rawcallTheory.compile_def]
      \\ res_tac \\ fs[] )
    \\ simp[stack_namesProofTheory.make_init_def,Abbr`code2`,Abbr`s3`,make_init_def]
    \\ simp[domain_fromAList]
    \\ conj_tac >-(
      ntac 5 strip_tac>>
      first_x_assum(qspec_then`n` assume_tac)>>
      Cases_on`coracle n`>>Cases_on`r`>>fs[]>>
      fs[Abbr`coracle1`]>>
      drule (GEN_ALL stack_alloc_reg_bound)>>
      disch_then drule>>
      disch_then(qspecl_then [`ARB`,`aw`] assume_tac)>>
      fs[stack_allocTheory.compile_def]>>
      fs[Once EVERY_MAP,LAMBDA_PROD,EVERY_MEM,FORALL_PROD]>>
      conj_tac>-
        metis_tac[]>>
      fs[stack_allocProofTheory.prog_comp_lambda,MEM_MAP,UNCURRY]>>
      PairCases_on`y`>>fs[]>>
      rpt(first_x_assum metadata_drule)>>
      fs[])
    \\ conj_tac >- EVAL_TAC
    \\ fs[]
    \\ metis_tac[LINV_DEF,IN_UNIV,BIJ_DEF] )
  \\ `(data_conf.malloc_heap ⇒ propagate_these s2 bitmaps data_sp) ∧
      propagate_either s2 bitmaps data_sp InitGlobals_location code1` by (
    qpat_x_assum `memory_assumption_either _ _ _ _ _ _ _` mp_tac
    \\ rewrite_tac [memory_assumption_either_def]
    \\ qunabbrev_tac `s2` \\ qunabbrev_tac `s3` \\ qunabbrev_tac `code1`
    \\ strip_tac
    >- metis_tac [memory_assumption_propagate,propagate_either_def]
    \\ metis_tac [memory_assumption_words_propagate])
  \\ `t.ffi = s2.ffi` by (unabbrev_all_tac >> EVAL_TAC)
  \\ `FDOM s2.regs ⊆ domain (insert 2 () (insert 3 () (insert 4 () LN)))` by (
    `INJ (find_name stack_conf.reg_names) UNIV UNIV` by
      (qpat_x_assum `BIJ (find_name _) _ _` mp_tac \\ simp[BIJ_DEF])
    \\ drule_then assume_tac LINV_DEF
    \\ qunabbrev_tac `s2` \\ qunabbrev_tac `s3`
    \\ simp_tac (srw_ss()) [stack_namesProofTheory.make_init_def,make_init_def,
         MAP_KEYS_def,FDOM_DRESTRICT,SUBSET_DEF,PULL_EXISTS]
    \\ qpat_x_assum `∀x. _ ⇒ LINV _ _ _ = _`
         (fn th => rpt strip_tac \\ rveq \\ simp_tac (srw_ss()) [th]))
  \\ qunabbrev_tac `hg`
  \\ reverse (Cases_on `data_conf.malloc_heap`)
  >- (
    qpat_x_assum `~data_conf.malloc_heap` (fn th =>
      RULE_ASSUM_TAC (REWRITE_RULE [th,COND_CLAUSES,data_to_wordTheory.malloc_heap_lim_def])
      \\ assume_tac th)
    \\ (stack_allocProofTheory.make_init_semantics
        |> Q.GENL[`live`,`start`,`c`,`s`,`oracle`,`code`]
        |> Q.ISPECL_THEN[`insert 0 () LN`,`InitGlobals_location`,`data_conf`,`s1`,
                 `coracle`,`stack_rawcall$compile code`]mp_tac)
    \\ `¬(stack_num_stubs ≤ gc_stub_location)` by EVAL_TAC
    \\ rewrite_tac [CONJ_ASSOC]
    \\ once_rewrite_tac [GSYM AND_IMP_INTRO]
    \\ rewrite_tac [GSYM CONJ_ASSOC]
    \\ impl_tac
    >- (
      fs[good_code_def] \\
      conj_tac >- (
        simp [stack_rawcallTheory.compile_def,ALOOKUP_MAP,PULL_EXISTS]
        \\ ntac 3 strip_tac \\ imp_res_tac ALOOKUP_MEM
        \\ fs[EVERY_MEM,FORALL_PROD,MEM_MAP,EXISTS_PROD,
              stack_rawcallProofTheory.call_arg_comp]
        \\ metis_tac[]) \\
      conj_tac >- (
        `!k. stack_num_stubs ≤ k ⇒ k ≠ gc_stub_location` by
          (EVAL_TAC>>fs[])>>
        fs[EVERY_MEM,UNCURRY]>>
        metis_tac[FST,SND])
      \\ simp[Abbr`s1`,make_init_any_use_stack,make_init_any_use_store,
              make_init_any_use_alloc,make_init_any_code,make_init_any_bitmaps,
              make_init_any_stack_limit,make_init_any_compile_oracle]
      \\ simp[make_init_any_def,stack_rawcallProofTheory.MAP_FST_compile]
      \\ fs[make_init_opt_def,case_eq_thms,init_prop_def,init_reduce_def]
      \\ rw[] \\ fs [good_dimindex_def,dimword_def]
      \\ imp_res_tac stackPropsTheory.evaluate_consts
      \\ fs[Abbr`s2`,Abbr`s3`,stack_namesProofTheory.make_init_def,make_init_def])
    \\ disch_then(assume_tac o GSYM)
    \\ drule_at (Pat `discharge_these _ _ _ _ _ _ _ _ _ _ _`)
         stack_removeProofTheory.make_init_semantics_either
    \\ disch_then (qspecl_then [`insert 2 () (insert 3 () (insert 4 () LN))`,
         `data_sp`,`bitmaps`] mp_tac)
    \\ simp [] \\ strip_tac \\ simp []
    \\ fs [] \\ rveq \\ fs []
    \\ rewrite_tac [markerTheory.Abbrev_def] \\ rw []
    \\ fs[make_init_any_def]
    \\ first_assum (mp_then (Pos last) mp_tac stack_rawcallProofTheory.compile_semantics)
    \\ disch_then (qspec_then `code` mp_tac)
    \\ impl_tac THEN1 fs [stack_allocProofTheory.make_init_def,good_code_def]
    \\ qmatch_goalsub_abbrev_tac `stackSem$semantics _ _ m1`
    \\ rename [`(make_init data_conf (fromAList code) coracle s0)`]
    \\ `m1 = make_init data_conf (fromAList (stack_rawcall$compile code)) coracle s0` by
      simp [Abbr`m1`,stack_allocProofTheory.make_init_def]
    \\ rveq \\ fs []
    \\ metis_tac [])
  \\ `data_conf.gc_kind = Simple ∧
      dimindex (:'a) DIV 8 ≤ heap_grow_limit (dimindex (:'a)) data_conf ∧
      heap_grow_limit (dimindex (:'a)) data_conf < dimword (:'a)` by
    (fs [data_to_word_heap_growProofTheory.heap_grow_limit_LT])
  \\ qpat_x_assum `data_conf.malloc_heap` (fn th =>
       RULE_ASSUM_TAC (REWRITE_RULE [th,COND_CLAUSES,data_to_wordTheory.malloc_heap_lim_def])
       \\ assume_tac th)
  \\ drule_at (Pat `discharge_these _ _ _ _ _ _ _ _ _ _ _`)
       stack_removeProofTheory.make_init_semantics_malloc
  \\ disch_then drule \\ disch_then drule
  \\ impl_tac
  >- (fs [Abbr`lim`,Abbr`s2`,Abbr`s3`,stack_namesProofTheory.make_init_def,make_init_def])
  \\ strip_tac
  >- (
    rewrite_tac [markerTheory.Abbrev_def] \\ disj1_tac
    \\ gvs [])
  \\ rename1 `make_init_malloc_opt _ _ _ _ _ _ _ _ _ _ _ = SOME s1m`
  \\ `s1.use_stack ∧ s1.use_store ∧ ¬s1.use_alloc ∧ s1.code = fromAList code1 ∧
      s1.compile_oracle = coracle1 ∧ s1.heap_grow = s2.heap_grow ∧
      LENGTH s1.stack * (dimindex (:'a) DIV 8) < dimword (:'a)` by
    simp [Abbr`s1`,make_init_malloc_any_use_stack,make_init_malloc_any_use_store,
          make_init_malloc_any_use_alloc,make_init_malloc_any_code,
          make_init_malloc_any_compile_oracle,make_init_malloc_any_heap_grow,
          make_init_malloc_any_stack_limit]
  \\ `s1 = s1m` by (
    qpat_x_assum `Abbrev (s1 = _)`
      (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def])
    \\ qpat_x_assum `Abbrev (jump <=> _)`
      (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def])
    \\ qpat_x_assum `Abbrev (lim = _)`
      (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def])
    \\ qpat_x_assum `make_init_malloc_opt _ _ _ _ _ _ _ _ _ _ _ = _`
      (fn th => simp [th,make_init_malloc_any_def]))
  \\ qpat_x_assum `Abbrev (s1 = _)` kall_tac
  \\ qpat_x_assum `s1 = s1m` SUBST_ALL_TAC
  \\ `s1m.bitmaps = bitmaps ∧ s1m.data_buffer.buffer = [] ∧
      s1m.data_buffer.space_left = data_sp ∧
      LENGTH bitmaps + data_sp + 1 < dimword (:'a)` by
    (imp_res_tac make_init_malloc_opt_data_buffer
     \\ fs [init_prop_malloc_def])
  \\ (stack_allocProofTheory.make_init_semantics
      |> Q.GENL[`live`,`start`,`c`,`s`,`oracle`,`code`]
      |> Q.ISPECL_THEN[`insert 0 () LN`,`InitGlobals_location`,`data_conf`,`s1m`,
               `coracle`,`stack_rawcall$compile code`]mp_tac)
  \\ `¬(stack_num_stubs ≤ gc_stub_location)` by EVAL_TAC
  \\ rewrite_tac [CONJ_ASSOC]
  \\ once_rewrite_tac [GSYM AND_IMP_INTRO]
  \\ rewrite_tac [GSYM CONJ_ASSOC]
  \\ impl_tac
  >- (
    fs[good_code_def] \\
    conj_tac >- (
      simp [stack_rawcallTheory.compile_def,ALOOKUP_MAP,PULL_EXISTS]
      \\ ntac 3 strip_tac \\ imp_res_tac ALOOKUP_MEM
      \\ fs[EVERY_MEM,FORALL_PROD,MEM_MAP,EXISTS_PROD,
            stack_rawcallProofTheory.call_arg_comp]
      \\ metis_tac[]) \\
    conj_tac >- (
      `!k. stack_num_stubs ≤ k ⇒ k ≠ gc_stub_location` by
        (EVAL_TAC>>fs[])>>
      fs[EVERY_MEM,UNCURRY]>>
      metis_tac[FST,SND])
    \\ fs [Abbr`s2`,Abbr`s3`,Abbr`code1`,Abbr`coracle1`,
           stack_namesProofTheory.make_init_def,make_init_def,
           stack_rawcallProofTheory.MAP_FST_compile])
  \\ disch_then(assume_tac o GSYM)
  \\ qpat_x_assum `(_,_) = (s,opt)`
       (strip_assume_tac o SIMP_RULE std_ss [pairTheory.PAIR_EQ])
  \\ `opt = SOME s1m` by (
    qpat_x_assum `_ = opt` (SUBST1_TAC o SYM)
    \\ qpat_x_assum `Abbrev (jump <=> _)`
         (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def])
    \\ qpat_x_assum `Abbrev (lim = _)`
         (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def])
    \\ first_assum ACCEPT_TAC)
  \\ qpat_x_assum `_ = s` (SUBST_ALL_TAC o SYM)
  \\ rewrite_tac [markerTheory.Abbrev_def] \\ disj2_tac
  \\ conj_tac >- simp []
  \\ strip_tac
  \\ first_assum (mp_then (Pos last) mp_tac stack_rawcallProofTheory.compile_semantics)
  \\ disch_then (qspec_then `code` mp_tac)
  \\ impl_tac THEN1 fs [stack_allocProofTheory.make_init_def,good_code_def]
  \\ qmatch_goalsub_abbrev_tac `stackSem$semantics _ _ m1`
  \\ `m1 = make_init data_conf (fromAList (stack_rawcall$compile code)) coracle s1m` by
    simp [Abbr`m1`,stack_allocProofTheory.make_init_def]
  \\ rveq \\ fs []
  \\ metis_tac []
QED

Theorem full_make_init_semantics_gen:
   full_make_init aw stack_conf data_conf max_heap sp offset
    (bitmaps:'a word list) code t save_regs data_sp coracle = (s,opt) ∧
   good_dimindex(:'a) ∧ arch_width_bits aw = dimindex (:'a) ∧
   (data_conf.malloc_heap ⇒
        data_conf.gc_kind = Simple ∧
        dimindex (:'a) DIV 8 ≤ heap_grow_limit (dimindex (:'a)) data_conf ∧
        ∀a. a ∈ t.ds.mem_domain ⇒ ∃w. t.ds.mem a = Word w) ∧
   t.code = stack_to_lab$compile aw stack_conf data_conf max_heap sp offset code ∧
   t.compile_oracle = (λn.
     let (c,p,b) = coracle n in
       (c,compile_no_stubs aw stack_conf.reg_names stack_conf.jump offset sp p)) ∧
   memory_assumption stack_conf.reg_names bitmaps data_sp t ∧
   max_stack_alloc ≤ max_heap ∧
   t.link_reg ∉ save_regs ∧ t.ffi_save_regs = save_regs ∧
   t.pc = start_pc t.code ∧ t.ds.flags = FEMPTY ∧
   (∀x. x ∈ t.ds.mem_domain ⇒ w2n x MOD (dimindex(:'a) DIV 8) = 0) ∧
   (∀x. x ∈ t.shared_mem_domain ⇒ w2n x MOD (dimindex(:'a) DIV 8) = 0) ∧
   good_code sp code ∧
   (∀n. good_code sp (FST(SND(coracle n)))) ∧
   10 <= sp ∧
   EVERY (λr. (find_name stack_conf.reg_names (r+sp-2)) ∈ save_regs) [2;3;4] ∧
   find_name stack_conf.reg_names 4 = t.len2_reg ∧
   find_name stack_conf.reg_names 3 = t.ptr2_reg ∧
   find_name stack_conf.reg_names 2 = t.len_reg ∧
   find_name stack_conf.reg_names 1 = t.ptr_reg ∧
   find_name stack_conf.reg_names 0 = t.link_reg ∧
   BIJ (find_name stack_conf.reg_names) UNIV UNIV
   ⇒
   Abbrev ((data_conf.malloc_heap /\
            semantics asm_instance t = Terminate Resource_limit_hit t.ffi.io_events) \/
           (opt <> NONE /\ (semantics (insert 0 () LN) InitGlobals_location s ≠ Fail ⇒
            semantics asm_instance t = semantics (insert 0 () LN) InitGlobals_location s)))
Proof
  rpt strip_tac
  \\ drule_then irule full_make_init_semantics_either
  \\ asm_rewrite_tac [memory_assumption_either_def]
QED

Theorem full_make_init_semantics:
   full_make_init aw stack_conf data_conf max_heap sp offset
    (bitmaps:'a word list) code t save_regs data_sp coracle = (s,opt) ∧
   good_dimindex(:'a) ∧ arch_width_bits aw = dimindex (:'a) ∧
   ~data_conf.malloc_heap ∧
   t.code = stack_to_lab$compile aw stack_conf data_conf max_heap sp offset code ∧
   t.compile_oracle = (λn.
     let (c,p,b) = coracle n in
       (c,compile_no_stubs aw stack_conf.reg_names stack_conf.jump offset sp p)) ∧
   memory_assumption stack_conf.reg_names bitmaps data_sp t ∧
   max_stack_alloc ≤ max_heap ∧
   t.link_reg ∉ save_regs ∧ t.ffi_save_regs = save_regs ∧
   t.pc = start_pc t.code ∧ t.ds.flags = FEMPTY ∧
   (∀x. x ∈ t.ds.mem_domain ⇒ w2n x MOD (dimindex(:'a) DIV 8) = 0) ∧
   (∀x. x ∈ t.shared_mem_domain ⇒ w2n x MOD (dimindex(:'a) DIV 8) = 0) ∧
   good_code sp code ∧
   (∀n. good_code sp (FST(SND(coracle n)))) ∧
   10 <= sp ∧
   EVERY (λr. (find_name stack_conf.reg_names (r+sp-2)) ∈ save_regs) [2;3;4] ∧
   find_name stack_conf.reg_names 4 = t.len2_reg ∧
   find_name stack_conf.reg_names 3 = t.ptr2_reg ∧
   find_name stack_conf.reg_names 2 = t.len_reg ∧
   find_name stack_conf.reg_names 1 = t.ptr_reg ∧
   find_name stack_conf.reg_names 0 = t.link_reg ∧
   BIJ (find_name stack_conf.reg_names) UNIV UNIV
   ⇒
   Abbrev (opt <> NONE /\ (semantics (insert 0 () LN) InitGlobals_location s ≠ Fail ⇒
   semantics asm_instance t = semantics (insert 0 () LN) InitGlobals_location s))
Proof
  rpt strip_tac
  \\ drule full_make_init_semantics_gen
  \\ fs [markerTheory.Abbrev_def]
QED

Theorem full_make_init_semantics[allow_rebind] =
  full_make_init_semantics |> REWRITE_RULE [markerTheory.Abbrev_def]

(* a version for a heap that starts with arbitrary words *)
Theorem full_make_init_semantics_words:
   full_make_init aw stack_conf data_conf max_heap sp offset
    (bitmaps:'a word list) code t save_regs data_sp coracle = (s,opt) ∧
   good_dimindex(:'a) ∧ arch_width_bits aw = dimindex (:'a) ∧
   ~data_conf.malloc_heap ∧
   t.code = stack_to_lab$compile aw stack_conf data_conf max_heap sp offset code ∧
   t.compile_oracle = (λn.
     let (c,p,b) = coracle n in
       (c,compile_no_stubs aw stack_conf.reg_names stack_conf.jump offset sp p)) ∧
   memory_assumption_words stack_conf.reg_names bitmaps data_sp InitGlobals_location
     (stack_alloc$compile aw data_conf (stack_rawcall$compile code)) t ∧
   max_stack_alloc ≤ max_heap ∧
   t.link_reg ∉ save_regs ∧ t.ffi_save_regs = save_regs ∧
   t.pc = start_pc t.code ∧ t.ds.flags = FEMPTY ∧
   (∀x. x ∈ t.ds.mem_domain ⇒ w2n x MOD (dimindex(:'a) DIV 8) = 0) ∧
   (∀x. x ∈ t.shared_mem_domain ⇒ w2n x MOD (dimindex(:'a) DIV 8) = 0) ∧
   good_code sp code ∧
   (∀n. good_code sp (FST(SND(coracle n)))) ∧
   10 <= sp ∧
   EVERY (λr. (find_name stack_conf.reg_names (r+sp-2)) ∈ save_regs) [2;3;4] ∧
   find_name stack_conf.reg_names 4 = t.len2_reg ∧
   find_name stack_conf.reg_names 3 = t.ptr2_reg ∧
   find_name stack_conf.reg_names 2 = t.len_reg ∧
   find_name stack_conf.reg_names 1 = t.ptr_reg ∧
   find_name stack_conf.reg_names 0 = t.link_reg ∧
   BIJ (find_name stack_conf.reg_names) UNIV UNIV
   ⇒
   Abbrev (opt <> NONE /\ (semantics (insert 0 () LN) InitGlobals_location s ≠ Fail ⇒
   semantics asm_instance t = semantics (insert 0 () LN) InitGlobals_location s))
Proof
  rpt strip_tac
  \\ drule full_make_init_semantics_either
  \\ fs [memory_assumption_either_def,markerTheory.Abbrev_def]
QED

Theorem full_make_init_semantics_words[allow_rebind] =
  full_make_init_semantics_words |> REWRITE_RULE [markerTheory.Abbrev_def]

Theorem IMP_init_store_ok:
   max_heap = 2 * max_heap_limit (dimindex (:'a)) c1 -1 /\ ~c1.malloc_heap /\
  (fmis,xxx) = full_make_init aw stack_conf c1 max_heap sp offset (bitmaps:'a word list) code s save_regs data_sp coracle
  ==>
    init_store_ok c1
      (fmis.store \\ Handler)
       fmis.memory
       fmis.mdomain
      fmis.code_buffer
      fmis.data_buffer
Proof
  strip_tac \\ rveq \\
  fs [full_make_init_def,stack_allocProofTheory.make_init_def,
      stack_removeProofTheory.make_init_any_def]
  \\ CASE_TAC \\ fs [] THEN1
   (fs [data_to_word_gcProofTheory.init_store_ok_def,FUPDATE_LIST,
        stack_removeTheory.store_list_def,
        FLOOKUP_DEF,DOMSUB_FAPPLY_THM,FAPPLY_FUPDATE_THM]
    \\ rw [] \\ qexists_tac `0` \\ fs [word_list_exists_def]
    \\ conj_tac THEN1 (CASE_TAC \\ fs [])
    \\ fs [set_sepTheory.SEP_EXISTS_THM,set_sepTheory.cond_STAR,LENGTH_NIL]
    \\ fs [word_list_def,set_sepTheory.emp_def,set_sepTheory.fun2set_def]
    \\ EVAL_TAC \\ fs [n2w_mod])
  \\ fs [stack_removeProofTheory.make_init_opt_def]
  \\ every_case_tac \\ fs [] \\ NTAC 2 (pop_assum kall_tac) \\ rw []
  \\ fs [data_to_word_gcProofTheory.init_store_ok_def,
         stack_removeProofTheory.init_prop_def]
  \\ rewrite_tac [DECIDE ``2 * n = n + n:num``,
       stack_removeProofTheory.word_list_exists_ADD]
  \\ qexists_tac`len`
  \\ fs [FLOOKUP_DEF,DOMSUB_FAPPLY_THM,FAPPLY_FUPDATE_THM]
  \\ Cases_on `c1.gc_kind` \\ fs [is_gen_gc_def]
QED

Theorem IMP_init_store_malloc_ok:
  c1.malloc_heap /\ good_dimindex (:'a) /\ arch_width_bits aw = dimindex (:'a) /\
  full_make_init aw stack_conf c1 max_heap sp offset (bitmaps:'a word list)
    code s save_regs data_sp coracle = (fmis,SOME xxx)
  ==>
  ?n. init_store_malloc_ok c1 n
      (fmis.store \\ Handler)
       fmis.memory
       fmis.mdomain
       fmis.malloc_arena
       fmis.malloc_state
      fmis.code_buffer
      fmis.data_buffer
Proof
  strip_tac
  \\ gvs [full_make_init_def,stack_allocProofTheory.make_init_def,
         stack_removeProofTheory.make_init_malloc_any_def]
  \\ drule (GEN_ALL stack_removeProofTheory.make_init_malloc_opt_init_prop)
  \\ simp [stack_removeProofTheory.init_prop_malloc_def] \\ strip_tac
  \\ qexists_tac `n`
  \\ simp [data_to_word_gcProofTheory.init_store_malloc_ok_def,
           data_to_word_heap_growProofTheory.heap_halves_inv_def,
           data_to_word_heap_growProofTheory.heap_lims_ok_def,
           DOMSUB_FLOOKUP_THM]
  \\ `n * (dimindex (:'a) DIV 8) < dimword (:'a) /\
      n <= max_heap_limit (dimindex (:'a)) c1` by (
    drule data_to_word_heap_growProofTheory.heap_grow_limit_LT
    \\ disch_then (qspec_then `c1` assume_tac)
    \\ fs [data_to_wordTheory.heap_grow_limit_def]
    \\ qabbrev_tac `D = dimindex (:'a) DIV 8`
    \\ qabbrev_tac `MM = max_heap_limit (dimindex (:'a)) c1`
    \\ `0 < D` by fs [Abbr`D`,good_dimindex_def]
    \\ `D * MM DIV 2 <= D * MM` by simp [DIV_LESS_EQ]
    \\ `n * D <= mxw * D` by fs []
    \\ `mxw <= MM` by (`mxw * D <= MM * D` by decide_tac \\ fs [])
    \\ decide_tac)
  \\ `w2n (bytes_in_word * n2w n :'a word) = n * (dimindex (:'a) DIV 8)` by
    simp [bytes_in_word_def,word_mul_n2w]
  \\ fs []
  \\ conj_tac >- first_assum ACCEPT_TAC
  \\ qexistsl_tac [`n`,`mxw`] \\ fs []
QED

Theorem IMP_init_state_ok:
  4 < kkk /\
  (bitmaps:'a word list) = 4w::t ∧
  good_dimindex (:α) /\ isa_bits ac = dimindex (:'a) /\
  (∀n.
    (λ((bm0,cfg),progs).
     EVERY
       (post_alloc_conventions (isa_bits ac) kkk ∘ FST ∘ SND ∘ SND) progs ∧
     EVERY (flat_exp_conventions ∘ FST ∘ SND ∘ SND) progs ∧
     EVERY ((λy. raise_stub_location ≠ y) ∘ FST) progs ∧
     EVERY ((λy. store_consts_stub_location ≠ y) ∘ FST) progs ∧
     (n = 0 ⇒ bm0 = LENGTH bitmaps)) (word_oracle n)) ∧
  stack_oracle =
  (λn.
   (λ((bm0,cfg),progs).
      (λ(progs,fs,bm). (cfg,progs,MAP n2w (append (FST bm))))
        (compile_word_to_stack
           ac F kkk progs
           (Nil, bm0))) (word_oracle n)) ∧
    ~dc.malloc_heap /\
    (full_make_init aw scc dc max_heap stk stoff bitmaps p6 lab_st save_regs data_sp stack_oracle = (fmis,SOME xxx))
    ==>
    init_state_ok ac kkk fmis word_oracle
Proof
  fs [full_make_init_def,stack_allocProofTheory.make_init_def,
      stack_removeProofTheory.make_init_any_def] \\ strip_tac
  \\ every_case_tac \\ fs []
  \\ fs [word_to_stackProofTheory.init_state_ok_def,data_to_word_gcProofTheory.gc_fun_ok_word_gc_fun]
  \\ conj_tac THEN1 fs [good_dimindex_def]
  \\ qpat_x_assum`_ = fmis` sym_sub_tac \\ rveq\\ fs[]
  \\ qpat_assum `_` mp_tac
  \\ rewrite_tac [stack_removeProofTheory.make_init_opt_def]
  \\ qpat_abbrev_tac `read_ptrs = read_pointers _`
  \\ disch_then kall_tac
  \\ `init_prop (is_gen_gc dc.gc_kind) max_heap data_sp
        (get_stack_heap_limit max_heap read_ptrs) x /\
      x.bitmaps = 4w::t` by
        (fs [stack_removeProofTheory.make_init_opt_def,
             stack_removeProofTheory.make_init_opt_def]
         \\ every_case_tac \\ fs [stack_removeProofTheory.init_reduce_def] \\ rw [])
  \\ fs [stack_removeProofTheory.init_prop_def]
  \\ `x.stack <> []` by (rpt strip_tac \\ fs [])
  \\ `?t1 t2. x.stack = SNOC t1 t2` by metis_tac [SNOC_CASES]
  \\ fs [] \\ rpt var_eq_tac \\ fs[ADD1,SNOC_APPEND]
  \\ qpat_x_assum `LENGTH t2 = x.stack_space` (assume_tac o GSYM)
  \\ fs [DROP_LENGTH_APPEND] \\ fs [FLOOKUP_DEF] >>
  fs[data_to_word_gcProofTheory.gc_fun_ok_word_gc_fun] >>
  qhdtm_x_assum `make_init_opt` mp_tac>>
  simp[stack_removeProofTheory.make_init_opt_def]>>
  every_case_tac>>fs[stack_removeProofTheory.init_reduce_def]>>rw[]>>fs[] >>
  first_x_assum (qspec_then `n` mp_tac) >> pairarg_tac >> gvs []
QED

Theorem IMP_init_state_malloc_ok:
  4 < kkk /\
  (bitmaps:'a word list) = 4w::t ∧
  good_dimindex (:α) /\ isa_bits ac = dimindex (:'a) /\
  (∀n.
    (λ((bm0,cfg),progs).
     EVERY
       (post_alloc_conventions (isa_bits ac) kkk ∘ FST ∘ SND ∘ SND) progs ∧
     EVERY (flat_exp_conventions ∘ FST ∘ SND ∘ SND) progs ∧
     EVERY ((λy. raise_stub_location ≠ y) ∘ FST) progs ∧
     EVERY ((λy. store_consts_stub_location ≠ y) ∘ FST) progs ∧
     (n = 0 ⇒ bm0 = LENGTH bitmaps)) (word_oracle n)) ∧
  stack_oracle =
  (λn.
   (λ((bm0,cfg),progs).
      (λ(progs,fs,bm). (cfg,progs,MAP n2w (append (FST bm))))
        (compile_word_to_stack
           ac F kkk progs
           (Nil, bm0))) (word_oracle n)) ∧
    dc.malloc_heap /\
    (full_make_init aw scc dc max_heap stk stoff bitmaps p6 lab_st save_regs data_sp stack_oracle = (fmis,SOME xxx))
    ==>
    init_state_ok ac kkk fmis word_oracle
Proof
  strip_tac
  \\ gvs [full_make_init_def,stack_allocProofTheory.make_init_def,
          stack_removeProofTheory.make_init_malloc_any_def]
  \\ drule (GEN_ALL stack_removeProofTheory.make_init_malloc_opt_init_prop)
  \\ drule (GEN_ALL stack_removeProofTheory.make_init_malloc_opt_data_buffer)
  \\ simp [stack_removeProofTheory.init_prop_malloc_def] \\ rpt strip_tac
  \\ fs [word_to_stackProofTheory.init_state_ok_def,
         data_to_word_gcProofTheory.gc_fun_ok_word_gc_fun]
  \\ conj_tac >- fs [good_dimindex_def]
  \\ reverse conj_tac >- fs [FLOOKUP_DEF]
  \\ `xxx.stack <> []` by (strip_tac \\ fs [])
  \\ `?t1 t2. xxx.stack = SNOC t1 t2` by metis_tac [SNOC_CASES]
  \\ gvs [SNOC_APPEND,ADD1]
  \\ qpat_x_assum `LENGTH t2 = xxx.stack_space` (assume_tac o GSYM)
  \\ fs [DROP_LENGTH_APPEND]
QED

Theorem full_make_init_has_fp_ops[simp]:
  full_make_init aw stack_conf
      (dconf with <| has_fp_ops := b1; has_fp_tern := b2 |>)
      mheap sp offset bitmaps code s save_regs dsp cor =
    full_make_init aw stack_conf dconf
      mheap sp offset bitmaps code s save_regs dsp cor
Proof
  rewrite_tac [full_make_init_def] \\ fs []
  \\ fs [stack_allocProofTheory.make_init_def,
         data_to_wordTheory.malloc_heap_lim_def,
         data_to_wordTheory.heap_grow_limit_def,
         data_to_wordTheory.max_heap_limit_def,
         data_to_wordTheory.shift_length_def]
QED

(* -- syntactic properties of the generated code -- *)

(* the labels that items refer to *)
Definition item_get_labels_def[simp]:
  item_get_labels (Ins i) = instr_labels i ∧
  item_get_labels (Lbl m) = {} ∧
  item_get_labels (Trm t c) = term_labels t
End

Theorem get_labels_blocks_aux:
  ∀xs lo acc.
    BIGUNION (IMAGE block_get_labels (set (blocks_aux lo acc xs))) =
    BIGUNION (IMAGE instr_labels (set acc)) ∪
    BIGUNION (IMAGE item_get_labels (set xs))
Proof
  Induct \\ simp[blocks_aux_def] \\ Cases \\ rw[blocks_aux_def, NULL_EQ]
  \\ fs[AC UNION_COMM UNION_ASSOC]
QED

Theorem find_lab_cases:
  ∀k ls. find_lab k ls = 0 ∨ MEM (find_lab k ls) ls
Proof
  rw[find_lab_def] \\ Cases_on `oEL k ls` \\ fs[oEL_THM] \\ metis_tac[MEM_EL]
QED

Theorem is_loop_jump_eq:
  is_loop_jump p ⇔ (∃k. p = Break k) ∨ (∃k. p = Continue k)
Proof
  Cases_on `p` \\ simp[is_loop_jump_def]
QED

Theorem flatten_get_labels:
  ∀hr t p n m cs bs.
    BIGUNION (IMAGE item_get_labels (set (append (FST (flatten hr t p n m cs bs))))) ⊆
    (n,0) INSERT set (MAP (λl. (n,l)) (cs ++ bs)) ∪
    IMAGE (λl. (n,l)) (set (item_labels (append (FST (flatten hr t p n m cs bs))))) ∪
    get_code_labels p
Proof
  recInduct flatten_ind \\ rpt gen_tac \\ strip_tac
  \\ Cases_on `p`
  >~ [`Break k`]
  >- (
    once_rewrite_tac [flatten_def]
    \\ qspecl_then [`k`,`breaks`] strip_assume_tac find_lab_cases
    \\ fs[SUBSET_DEF, MEM_MAP])
  >~ [`Continue k`]
  >- (
    once_rewrite_tac [flatten_def]
    \\ qspecl_then [`k`,`conts`] strip_assume_tac find_lab_cases
    \\ fs[SUBSET_DEF, MEM_MAP])
  >~ [`Seq p1 p2`]
  >- (
    once_rewrite_tac [flatten_def] \\ simp[]
    \\ `∃xs nr1 m1. flatten hr F p1 n m conts breaks = (xs,nr1,m1)` by metis_tac[PAIR]
    \\ `∃ys nr2 m2. flatten hr F p2 n m1 conts breaks = (ys,nr2,m2)` by metis_tac[PAIR]
    \\ fs[] \\ rw[]
    \\ fs[SUBSET_DEF, PULL_EXISTS, MEM_MAP, item_labels_def]
    \\ rw[] \\ res_tac \\ fs[] \\ metis_tac[])
  >~ [`If c r ri p1 p2`]
  >- (
    once_rewrite_tac [flatten_def] \\ simp[]
    \\ `∃xs nr1 m1. flatten hr F p1 n m conts breaks = (xs,nr1,m1)` by metis_tac[PAIR]
    \\ `∃ys nr2 m2. flatten hr F p2 n m1 conts breaks = (ys,nr2,m2)` by metis_tac[PAIR]
    \\ fs[] \\ rw[] \\ gvs[is_loop_jump_eq, loop_jump_target_def]
    \\ fs[SUBSET_DEF, PULL_EXISTS, MEM_MAP, item_labels_def]
    \\ rw[] \\ res_tac \\ fs[] \\ metis_tac[find_lab_cases])
  >~ [`Loop p1`]
  >- (
    once_rewrite_tac [flatten_def] \\ simp[]
    \\ `∃xs nr1 m1. flatten hr F p1 n (m+2) (m::conts) ((m+1)::breaks) = (xs,nr1,m1)`
         by metis_tac[PAIR]
    \\ fs[] \\ rw[]
    \\ fs[SUBSET_DEF, PULL_EXISTS, MEM_MAP, item_labels_def]
    \\ rw[] \\ res_tac \\ fs[] \\ metis_tac[])
  >~ [`Call ret dest handler live`]
  >- (
    Cases_on `ret`
    >- (
      Cases_on `dest` \\ once_rewrite_tac [flatten_def]
      \\ simp[compile_jump_def, SUBSET_DEF])
    \\ rename1 `stackLang$Call (SOME rr) _ _` \\ PairCases_on `rr`
    \\ Cases_on `handler`
    >- (
      once_rewrite_tac [flatten_def] \\ simp[]
      \\ `∃xs nr1 m1. flatten hr F rr0 n m conts breaks = (xs,nr1,m1)` by metis_tac[PAIR]
      \\ Cases_on `dest`
      \\ fs[compile_jump_def, SUBSET_DEF, PULL_EXISTS, MEM_MAP, item_labels_def]
      \\ rw[] \\ res_tac \\ fs[] \\ metis_tac[])
    \\ rename1 `stackLang$Call _ _ (SOME hh)` \\ PairCases_on `hh`
    \\ once_rewrite_tac [flatten_def] \\ simp[]
    \\ `∃xs nr1 m1. flatten hr F rr0 n m conts breaks = (xs,nr1,m1)` by metis_tac[PAIR]
    \\ `∃ys nr2 m2. flatten hr F hh0 n m1 conts breaks = (ys,nr2,m2)` by metis_tac[PAIR]
    \\ Cases_on `nr1` \\ Cases_on `dest`
    \\ fs[compile_jump_def, SUBSET_DEF, PULL_EXISTS, MEM_MAP, item_labels_def]
    \\ rw[] \\ res_tac \\ fs[] \\ metis_tac[])
  \\ once_rewrite_tac [flatten_def] \\ simp[]
  \\ every_case_tac \\ fs[SUBSET_DEF]
QED

Theorem flatten_handler_labels:
  ∀hr t p n m cs bs.
    stack_get_handler_labels n p ⊆
    IMAGE (λl. (n,l)) (set (item_labels (append (FST (flatten hr t p n m cs bs)))))
Proof
  recInduct flatten_ind \\ rpt gen_tac \\ strip_tac
  \\ Cases_on `p`
  >~ [`Seq p1 p2`]
  >- (
    once_rewrite_tac [flatten_def] \\ simp[]
    \\ `∃xs nr1 m1. flatten hr F p1 n m conts breaks = (xs,nr1,m1)` by metis_tac[PAIR]
    \\ `∃ys nr2 m2. flatten hr F p2 n m1 conts breaks = (ys,nr2,m2)` by metis_tac[PAIR]
    \\ fs[] \\ rw[] \\ fs[SUBSET_DEF, PULL_EXISTS, item_labels_def]
    \\ rw[] \\ res_tac \\ fs[])
  >~ [`If c r ri p1 p2`]
  >- (
    once_rewrite_tac [flatten_def] \\ simp[]
    \\ `∃xs nr1 m1. flatten hr F p1 n m conts breaks = (xs,nr1,m1)` by metis_tac[PAIR]
    \\ `∃ys nr2 m2. flatten hr F p2 n m1 conts breaks = (ys,nr2,m2)` by metis_tac[PAIR]
    \\ fs[] \\ rw[] \\ gvs[is_loop_jump_eq]
    \\ fs[SUBSET_DEF, PULL_EXISTS, item_labels_def]
    \\ rw[] \\ res_tac \\ fs[])
  >~ [`Loop p1`]
  >- (
    once_rewrite_tac [flatten_def] \\ simp[]
    \\ `∃xs nr1 m1. flatten hr F p1 n (m+2) (m::conts) ((m+1)::breaks) = (xs,nr1,m1)`
         by metis_tac[PAIR]
    \\ fs[] \\ rw[] \\ fs[SUBSET_DEF, PULL_EXISTS, item_labels_def]
    \\ rw[] \\ res_tac \\ fs[])
  >~ [`Call ret dest handler live`]
  >- (
    Cases_on `ret` >- simp[]
    \\ rename1 `stackLang$Call (SOME rr) _ _` \\ PairCases_on `rr`
    \\ Cases_on `handler`
    >- (
      once_rewrite_tac [flatten_def] \\ simp[]
      \\ `∃xs nr1 m1. flatten hr F rr0 n m conts breaks = (xs,nr1,m1)` by metis_tac[PAIR]
      \\ fs[SUBSET_DEF, PULL_EXISTS, item_labels_def] \\ rw[] \\ res_tac \\ fs[])
    \\ rename1 `stackLang$Call _ _ (SOME hh)` \\ PairCases_on `hh`
    \\ once_rewrite_tac [flatten_def] \\ simp[]
    \\ `∃xs nr1 m1. flatten hr F rr0 n m conts breaks = (xs,nr1,m1)` by metis_tac[PAIR]
    \\ `∃ys nr2 m2. flatten hr F hh0 n m1 conts breaks = (ys,nr2,m2)` by metis_tac[PAIR]
    \\ Cases_on `nr1` \\ fs[SUBSET_DEF, PULL_EXISTS, item_labels_def]
    \\ rw[] \\ res_tac \\ fs[])
  \\ simp[]
QED

Theorem get_labels_MAP_prog_to_section_SUBSET_code_labels_lemma:
  ∀p. get_labels (MAP (prog_to_section hr) p) ⊆
      get_code_labels (MAP (prog_to_section hr) p) ∪
      BIGUNION (IMAGE get_code_labels (set (MAP (FST o SND) p)))
Proof
  Induct \\ simp[FORALL_PROD, labPropsTheory.get_labels_def]
  \\ rpt gen_tac
  \\ fs[GSYM labPropsTheory.get_labels_def, get_labels_cons, get_code_labels_cons,
        prog_to_section_def]
  \\ pairarg_tac \\ fs[get_labels_blocks_aux, extract_labels_blocks_aux, item_labels_def]
  \\ rename1 `flatten hr T prog name nl [] [] = (items,_,_)`
  \\ qspecl_then [`hr`,`T`,`prog`,`name`,`nl`,`[]`,`[]`] mp_tac flatten_get_labels
  \\ fs[SUBSET_DEF, PULL_EXISTS] \\ metis_tac[]
QED

Theorem MAP_prog_to_section_preserves_handler_labels:
  ∀p. BIGUNION (set (MAP (λ(n,pp,md). stack_get_handler_labels n pp) p)) ⊆
      get_code_labels (MAP (prog_to_section hr) p)
Proof
  Induct \\ simp[FORALL_PROD, get_code_labels_cons, prog_to_section_def]
  \\ rpt gen_tac \\ pairarg_tac \\ simp[extract_labels_blocks_aux, item_labels_def]
  \\ rename1 `flatten hr T prog name nl [] [] = (items,_,_)`
  \\ qspecl_then [`hr`,`T`,`prog`,`name`,`nl`,`[]`,`[]`] mp_tac flatten_handler_labels
  \\ fs[SUBSET_DEF, PULL_EXISTS] \\ metis_tac[]
QED

Theorem one_prog_section:
  IMAGE (λn. (n,1)) (set (MAP FST p)) ⊆ get_code_labels (MAP (prog_to_section hr) p)
Proof
  rw[SUBSET_DEF, MEM_MAP, labPropsTheory.get_code_labels_def, PULL_EXISTS]
  \\ PairCases_on `y` \\ qexists_tac `(y0,y1,y2)` \\ simp[prog_to_section_def]
  \\ pairarg_tac \\ simp[extract_labels_blocks_aux, item_labels_def]
  \\ IF_CASES_TAC \\ simp[]
  \\ Cases_on `y1` \\ fs[is_Seq_def]
  \\ qpat_x_assum `flatten _ _ _ _ _ _ _ = _` mp_tac
  \\ once_rewrite_tac [flatten_def] \\ simp[]
  \\ rpt (pairarg_tac \\ simp[]) \\ rw[] \\ simp[item_labels_def]
QED

Theorem nonzero_get_labels_MAP_prog_to_section_SUBSET_code_labels:
  ∀p. stack_good_handler_labels p ⇒
      restrict_nonzero (get_labels (MAP (prog_to_section hr) p)) ⊆
      get_code_labels (MAP (prog_to_section hr) p)
Proof
  rw[]>>
  assume_tac (Q.SPEC `p` get_labels_MAP_prog_to_section_SUBSET_code_labels_lemma) >>
  fs[stack_good_handler_labels_def]>>
  drule backendPropsTheory.restrict_nonzero_SUBSET_left>>
  strip_tac>>
  drule backendPropsTheory.restrict_nonzero_right_union>>
  qmatch_goalsub_abbrev_tac`a ⊆ b ∪ c`>>
  qsuff_tac` c ⊆ b`
  >- (simp[SUBSET_DEF]>> metis_tac[]) >>
  unabbrev_all_tac>>
  match_mp_tac SUBSET_TRANS>> asm_exists_tac>>simp[]>>
  metis_tac[MAP_prog_to_section_preserves_handler_labels,one_prog_section,
      SUBSET_UNION,SUBSET_TRANS]
QED

Theorem stack_names_get_code_labels_comp[local]:
  !f p. get_code_labels (stack_names$comp f p) = get_code_labels p
Proof
  HO_MATCH_MP_TAC stack_namesTheory.comp_ind \\ rw []
  \\ Cases_on `p` \\ once_rewrite_tac [stack_namesTheory.comp_def] \\ fs [get_code_labels_def]
  \\ every_case_tac \\ fs [] \\
  fs[stack_namesTheory.dest_find_name_def]
QED

Theorem stack_names_stack_get_handler_labels_comp[local]:
  !f p n.
  stack_get_handler_labels n (stack_names$comp f p) =
  stack_get_handler_labels n p
Proof
  HO_MATCH_MP_TAC stack_namesTheory.comp_ind \\ rw []
  \\ Cases_on `p` \\ once_rewrite_tac [stack_namesTheory.comp_def] \\ fs [stack_get_handler_labels_def]
  \\ every_case_tac \\ fs [] \\
  fs[stack_namesTheory.dest_find_name_def]
QED

Theorem stack_names_stack_good_handler_labels:
  ∀prog f. stack_good_handler_labels prog ⇒
  stack_good_handler_labels (stack_names$compile f prog)
Proof
  simp[stack_namesTheory.compile_def,stack_good_handler_labels_def,MAP_MAP_o,o_DEF]>>
  simp[LAMBDA_PROD,stack_namesTheory.prog_comp_def]>>
  rw[]>>
  fs[GSYM LIST_TO_SET_MAP,MAP_MAP_o,o_DEF,LAMBDA_PROD,stack_names_get_code_labels_comp]>>
  fs[stack_names_stack_get_handler_labels_comp]
QED

Theorem restrict_nonzero_union:
  restrict_nonzero (A ∪ B) = restrict_nonzero A ∪ restrict_nonzero B
Proof
  rw[backendPropsTheory.restrict_nonzero_def,EXTENSION]>>
  metis_tac[]
QED

Theorem restrict_nonzero_IN:
  x ∈ restrict_nonzero s ⇔ x ∈ s ∧ SND x ≠ 0
Proof
  EVAL_TAC>>simp[]
QED

Theorem stack_good_handler_labels_append:
  stack_good_handler_labels xs ∧
  stack_good_handler_labels ys ⇒
  stack_good_handler_labels (xs ++ ys)
Proof
  simp[stack_good_handler_labels_def,restrict_nonzero_union]>>
  rw[]>>
  fs [SUBSET_DEF] >>
  metis_tac []
QED

Theorem stack_remove_get_code_labels_comp[local]:
  !aw a b c p.
  get_code_labels (comp aw a b c p) SUBSET (stack_err_lab,0) INSERT get_code_labels p
Proof
  HO_MATCH_MP_TAC stack_removeTheory.comp_ind \\ rw []
  \\ Cases_on `p` \\ once_rewrite_tac [stack_removeTheory.comp_def]
  \\ rw[] \\ fs [get_code_labels_def,stackLangTheory.list_Seq_def,
                 stack_removeTheory.copy_loop_def,stack_removeTheory.copy_each_def]
  \\ every_case_tac \\ fs [] \\
  TRY(rw[]>>match_mp_tac SUBSET_TRANS>> asm_exists_tac>>fs[]>>
  metis_tac[SUBSET_UNION,SUBSET_OF_INSERT,SUBSET_TRANS])
  >- (
    completeInduct_on`n`>>
    ONCE_REWRITE_TAC [stack_removeTheory.stack_alloc_def]>>
    rw[]>>fs[stack_removeTheory.single_stack_alloc_def]>>rw[]>>
    fs[get_code_labels_def]>>rw[]>>
    first_x_assum(qspec_then`n-max_stack_alloc` mp_tac)>>
    fs[stack_removeTheory.max_stack_alloc_def]>>
    rw[]>>EVAL_TAC)
  >- (
    match_mp_tac SUBSET_TRANS >> qexists_tac`{}` >>fs[] >>
    completeInduct_on`n`>>simp[Once stack_removeTheory.stack_free_def]>>
    rw[]>>fs[stack_removeTheory.single_stack_free_def,get_code_labels_def]>>
    first_x_assum(qspec_then`n-max_stack_alloc` mp_tac)>>
    fs[stack_removeTheory.max_stack_alloc_def])
  >- (
    match_mp_tac SUBSET_TRANS >> qexists_tac`{}` >>fs[] >>
    pop_assum kall_tac>>
    simp[Once stack_removeTheory.stack_store_def]>>
    rw[get_code_labels_def]>>
    completeInduct_on`n0`>>simp[Once stack_removeTheory.upshift_def,Once stack_removeTheory.downshift_def]>>
    rw[]>>fs[get_code_labels_def]>>
    first_x_assum(qspec_then`n0-max_stack_alloc` mp_tac)>>
    fs[stack_removeTheory.max_stack_alloc_def])
  >- (
    match_mp_tac SUBSET_TRANS >> qexists_tac`{}` >>fs[] >>
    pop_assum kall_tac>>
    simp[Once stack_removeTheory.stack_load_def]>>
    rw[get_code_labels_def]>>
    completeInduct_on`n0`>>simp[Once stack_removeTheory.upshift_def,Once stack_removeTheory.downshift_def]>>
    rw[]>>fs[get_code_labels_def]>>
    first_x_assum(qspec_then`n0-max_stack_alloc` mp_tac)>>
    fs[stack_removeTheory.max_stack_alloc_def])
QED

Theorem stack_remove_stack_get_handler_labels_comp[local]:
  !aw a b c p m.
  stack_get_handler_labels m (comp aw a b c p) =
  stack_get_handler_labels m p
Proof
  HO_MATCH_MP_TAC stack_removeTheory.comp_ind \\ rw []
  \\ Cases_on `p` \\ once_rewrite_tac [stack_removeTheory.comp_def]
  \\ rw[] \\ fs [stack_get_handler_labels_def,stackLangTheory.list_Seq_def,
                 stack_removeTheory.copy_loop_def,stack_removeTheory.copy_each_def]
  \\ every_case_tac \\ fs []
  >- (
    completeInduct_on`n`>>
    ONCE_REWRITE_TAC [stack_removeTheory.stack_alloc_def]>>
    rw[]>>fs[stack_removeTheory.single_stack_alloc_def]>>rw[]>>
    fs[stack_get_handler_labels_def]>>rw[]>>
    first_x_assum(qspec_then`n-max_stack_alloc` mp_tac)>>
    fs[stack_removeTheory.max_stack_alloc_def]>>
    rw[]>>EVAL_TAC)
  >- (
    completeInduct_on`n`>>simp[Once stack_removeTheory.stack_free_def]>>
    rw[]>>fs[stack_removeTheory.single_stack_free_def,stack_get_handler_labels_def]>>
    first_x_assum(qspec_then`n-max_stack_alloc` mp_tac)>>
    fs[stack_removeTheory.max_stack_alloc_def])
  >- (
    pop_assum kall_tac>>
    simp[Once stack_removeTheory.stack_store_def]>>
    rw[stack_get_handler_labels_def]>>
    completeInduct_on`n0`>>simp[Once stack_removeTheory.upshift_def,Once stack_removeTheory.downshift_def]>>
    rw[]>>fs[stack_get_handler_labels_def]>>
    first_x_assum(qspec_then`n0-max_stack_alloc` mp_tac)>>
    fs[stack_removeTheory.max_stack_alloc_def])
  >- (
    pop_assum kall_tac>>
    simp[Once stack_removeTheory.stack_load_def]>>
    rw[stack_get_handler_labels_def]>>
    completeInduct_on`n0`>>simp[Once stack_removeTheory.upshift_def,Once stack_removeTheory.downshift_def]>>
    rw[]>>fs[stack_get_handler_labels_def]>>
    first_x_assum(qspec_then`n0-max_stack_alloc` mp_tac)>>
    fs[stack_removeTheory.max_stack_alloc_def])
QED

Theorem stack_remove_init_code_labels[local]:
  x ∈ get_code_labels (init_prog aw jump off ggc mh mhp sp) ⇒ x = (1n,0n)
Proof
  Cases_on `mhp` >> rpt(EVAL_TAC>>rw[]>>fs[])
QED

Theorem stack_remove_stack_good_handler_labels_incr:
  ∀prog.
  stack_good_handler_labels prog ⇒
  stack_good_handler_labels (MAP (prog_comp aw jump offset sp) prog)
Proof
  simp[stack_good_handler_labels_def]>>
  rw[]>>
  simp[MAP_MAP_o,o_DEF,stack_removeTheory.prog_comp_def,LAMBDA_PROD]>>
  simp[stack_remove_stack_get_handler_labels_comp]>>
  fs[GSYM LIST_TO_SET_MAP,MAP_MAP_o,o_DEF,LAMBDA_PROD]>>
  qmatch_asmsub_abbrev_tac`A ⊆ B`>>
  qmatch_goalsub_abbrev_tac`C ⊆ D`>>
  qsuff_tac`C ⊆ A`
  >-
    (unabbrev_all_tac>>metis_tac[SUBSET_UNION,SUBSET_TRANS])
  >>
  unabbrev_all_tac>>
  simp[backendPropsTheory.restrict_nonzero_BIGUNION]>>
  simp[BIGUNION_IMAGE_set_SUBSET,MEM_MAP,SUBSET_DEF]>>
  simp[PULL_FORALL,PULL_EXISTS]>>rw[]>>
  qexists_tac`y`>>simp[]>>
  fs[restrict_nonzero_IN]>>
  pairarg_tac>>fs[]>>
  drule(stack_remove_get_code_labels_comp |> SIMP_RULE std_ss [SUBSET_DEF])>>
  Cases_on`x'`>>simp[]>>
  rw[]>>fs[]
QED

Theorem stack_remove_stack_good_handler_labels:
  ∀prog.
  stack_good_handler_labels prog ⇒
  stack_good_handler_labels (stack_remove$compile aw jump off ggc mh mhp sp loc prog)
Proof
  rw[]>>
  simp[stack_removeTheory.compile_def]>>
  match_mp_tac stack_good_handler_labels_append>>rw[]
  >-
    (simp[stack_good_handler_labels_def]>>
    simp[stack_removeTheory.init_stubs_def,get_code_labels_def,restrict_nonzero_union]>>
    qmatch_goalsub_abbrev_tac` A ⊆ _`>>
    qsuff_tac`A = {}`
    >-
      simp[backendPropsTheory.restrict_nonzero_def,SUBSET_DEF]
    >>
    simp[Abbr`A`,EXTENSION,backendPropsTheory.restrict_nonzero_def]>>
    rw[]>>
    CCONTR_TAC>>fs[]>>
    drule stack_remove_init_code_labels>>
    metis_tac[SND])
  >>
    metis_tac[stack_remove_stack_good_handler_labels_incr]
QED

Theorem stack_alloc_get_code_labels_comp[local]:
  !n m p pp mm.
  get_code_labels (FST (comp n m p)) ⊆ (gc_stub_location,0) INSERT get_code_labels p
Proof
  HO_MATCH_MP_TAC stack_allocTheory.comp_ind \\ rw []
  \\ Cases_on `p` \\ once_rewrite_tac [stack_allocTheory.comp_def]
  \\ rw[] \\ fs [stack_get_handler_labels_def,stackLangTheory.list_Seq_def]
  \\ every_case_tac \\ fs []
  \\ rpt(pairarg_tac \\ fs[])
  \\ fs[SUBSET_DEF]>>metis_tac[]
QED

Theorem stack_alloc_stack_get_handler_labels_comp[local]:
  !n m p pp mm.
  stack_get_handler_labels i (FST (comp n m p)) = stack_get_handler_labels i p
Proof
  HO_MATCH_MP_TAC stack_allocTheory.comp_ind \\ rw []
  \\ Cases_on `p` \\ once_rewrite_tac [stack_allocTheory.comp_def]
  \\ rw[] \\ fs [stack_get_handler_labels_def,stackLangTheory.list_Seq_def]
  \\ every_case_tac \\ fs []
  \\ rpt(pairarg_tac \\ fs[stack_get_handler_labels_def])
  \\ fs[stack_get_handler_labels_def]
QED

Theorem stack_alloc_init_code_labels[local]:
  get_code_labels (word_gc_code aw c) = {}
Proof
  simp[stack_allocTheory.word_gc_code_def]>>
  EVAL_TAC>>
  EVERY_CASE_TAC>>fs[]>>
  rpt(EVAL_TAC>>rw[]>>fs[])
QED

Theorem stack_alloc_stack_good_handler_labels_incr:
  ∀prog.
  stack_good_handler_labels prog ⇒
  stack_good_handler_labels (MAP prog_comp prog)
Proof
  fs[stack_good_handler_labels_def]>>rw[]>>
  fs[backendPropsTheory.restrict_nonzero_BIGUNION]>>
  fs[GSYM LIST_TO_SET_MAP,MAP_MAP_o,o_DEF,stack_allocTheory.prog_comp_def,UNCURRY,LAMBDA_PROD]>>
  simp[stack_alloc_stack_get_handler_labels_comp]>>
  fs[SUBSET_DEF,MEM_MAP,PULL_EXISTS,UNCURRY]>> rw[]>>
  first_x_assum match_mp_tac>>
  qexists_tac`y`>>simp[]>>
  drule (MATCH_MP backendPropsTheory.restrict_nonzero_mono (stack_alloc_get_code_labels_comp |> SPEC_ALL) |> SIMP_RULE std_ss [SUBSET_DEF])>>
  simp[backendPropsTheory.restrict_nonzero_def]>>
  Cases_on`x`>>simp[]>>
  metis_tac[]
QED

Theorem stack_alloc_stack_good_handler_labels:
  ∀prog c.
  stack_good_handler_labels prog ⇒
  stack_good_handler_labels (stack_alloc$compile aw c prog)
Proof
  rw[stack_allocTheory.compile_def]>>
  match_mp_tac stack_good_handler_labels_append>>rw[]
  >-
    (simp[stack_good_handler_labels_def,GSYM LIST_TO_SET_MAP,MAP_MAP_o,o_DEF]>>
    simp[SUBSET_DEF,stack_allocTheory.stubs_def,PULL_EXISTS]>>
    simp[stack_alloc_init_code_labels]>>
    simp[backendPropsTheory.restrict_nonzero_def])
  >>
    metis_tac[stack_alloc_stack_good_handler_labels_incr]
QED

Theorem IN_get_code_labels_comp_top_lemma:
  !i q p_1 p_2.
    ((p_1,p_2) ∈ get_code_labels (stack_rawcall$comp i q) ==>
     ?k. (p_1,k) ∈ get_code_labels q /\
         (p_2 <> k ==> p_2 = 1 /\ k = 0 /\ p_1 IN domain i)) /\
    ((p_1,p_2) ∈ get_code_labels (comp_top i q) ==>
     ?k. (p_1,k) ∈ get_code_labels q /\
         (p_2 <> k ==> p_2 = 1 /\ k = 0 /\ p_1 IN domain i))
Proof
  recInduct stack_rawcallTheory.comp_ind
  \\ rpt gen_tac \\ strip_tac
  \\ Cases_on `p` \\ fs []
  \\ once_rewrite_tac [stack_rawcallTheory.comp_top_def] \\ fs []
  \\ simp [Once stack_rawcallTheory.comp_def] \\ fs []
  THEN1 (every_case_tac \\ fs [] \\ metis_tac [])
  THENL [all_tac,metis_tac [],metis_tac []]
  \\ rename [`comp_seq p1 p2`]
  \\ Cases_on `comp_seq p1 p2 i (Seq (comp i p1) (comp i p2)) =
               (Seq (comp i p1) (comp i p2))`
  \\ fs [] THEN1 metis_tac []
  \\ drule stack_rawcallProofTheory.comp_seq_neq_IMP
  \\ strip_tac \\ rveq
  \\ pop_assum mp_tac
  \\ rpt (pop_assum kall_tac)
  \\ simp [stack_rawcallTheory.comp_seq_def]
  \\ fs [CaseEq"option",pair_case_eq]
  \\ Cases_on `dest_case (StackFree k) (Call NONE (INL dest) NONE live)` \\ fs []
  \\ PairCases_on `x` \\ fs []
  \\ Cases_on `lookup x1 i` \\ fs []
  \\ fs [stack_rawcallTheory.dest_case_def] \\ rveq
  \\ disch_then kall_tac
  \\ rw[] \\ fs [domain_lookup]
  \\ rpt (pop_assum mp_tac)
  \\ simp [Once stack_rawcallTheory.comp_def]
QED

Theorem IN_domain_collect_info:
  !prog f p_1.
    p_1 ∈ domain (collect_info prog f) ==>
    MEM p_1 (MAP FST prog) \/ p_1 IN domain f
Proof
  Induct \\ fs [stack_rawcallTheory.collect_info_def,FORALL_PROD]
  \\ rw [] \\ every_case_tac \\ fs []
  \\ first_x_assum drule \\ rw [] \\ fs []
QED

Theorem IN_get_code_labels_comp_top:
  (p_1,p_2) ∈ get_code_labels (comp_top (collect_info prog LN) q) ==>
  ?k. (p_1,k) ∈ get_code_labels q /\
      (p_2 <> k ==> p_2 = 1 /\ k = 0 /\ MEM p_1 (MAP FST prog))
Proof
  strip_tac
  \\ imp_res_tac IN_get_code_labels_comp_top_lemma
  \\ asm_exists_tac \\ fs []
  \\ rw [] \\ fs [] \\ rveq \\ fs []
  \\ drule IN_domain_collect_info \\ fs []
QED

Theorem stack_rawcall_stack_good_handler_labels:
  stack_good_handler_labels prog ==>
  stack_good_handler_labels (stack_rawcall$compile prog)
Proof
  rw[stack_rawcallTheory.compile_def]
  \\ fs[stack_good_handler_labels_def,GSYM LIST_TO_SET_MAP,MAP_MAP_o,o_DEF]
  \\ CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) \\ fs []
  \\ fs [stack_rawcallProofTheory.stack_get_handler_labels_comp]
  \\ fs [SUBSET_DEF,MEM_MAP,EXISTS_PROD]
  \\ fs [restrict_nonzero_IN,MEM_MAP,PULL_EXISTS]
  \\ fs [FORALL_PROD] \\ rw []
  \\ drule IN_get_code_labels_comp_top \\ strip_tac
  \\ Cases_on `p_2 ≠ k` \\ fs [] \\ rveq \\ fs []
  \\ fs [MEM_MAP,EXISTS_PROD]
  \\ metis_tac []
QED

Theorem stack_to_lab_stack_good_handler_labels:
  compile aw stack_conf data_conf max_heap sp offset prog = prog' ∧
  stack_good_handler_labels prog ∧
  EVERY sec_labels_ok prog' ⇒
  restrict_nonzero (get_labels prog') ⊆ get_code_labels prog'
Proof
  rw[stack_to_labTheory.compile_def]>>
  match_mp_tac nonzero_get_labels_MAP_prog_to_section_SUBSET_code_labels >>
  match_mp_tac stack_names_stack_good_handler_labels>>
  match_mp_tac stack_remove_stack_good_handler_labels>>
  match_mp_tac stack_alloc_stack_good_handler_labels>>
  match_mp_tac stack_rawcall_stack_good_handler_labels>>
  fs[]
QED

Theorem stack_to_lab_stack_good_handler_labels_incr:
  compile_no_stubs aw f jump offset sp prog = prog' ∧
  stack_good_handler_labels prog ∧
  EVERY sec_labels_ok prog' ⇒
  restrict_nonzero (get_labels prog') ⊆ get_code_labels prog'
Proof
  rw[compile_no_stubs_def]>>
  match_mp_tac nonzero_get_labels_MAP_prog_to_section_SUBSET_code_labels >>
  match_mp_tac stack_names_stack_good_handler_labels>>
  match_mp_tac stack_remove_stack_good_handler_labels_incr>>
  match_mp_tac stack_alloc_stack_good_handler_labels_incr>>
  simp[]
QED

(* a property of all instructions survives the grouping into blocks *)
Theorem blocks_aux_EVERY:
  ∀xs lo acc.
    (∀lo ys t c. EVERY P ys ⇒ Q (Block lo ys t c)) ∧
    EVERY P acc ∧ EVERY (λx. ∀i. x = Ins i ⇒ P i) xs ⇒
    EVERY Q (blocks_aux lo acc xs)
Proof
  Induct \\ fs[blocks_aux_def] \\ Cases \\ rw[blocks_aux_def] \\ fs[]
QED

Theorem compile_jump_not_Ins[simp]:
  compile_jump d c ≠ Ins i
Proof
  Cases_on `d` \\ simp[compile_jump_def]
QED

Theorem stack_rawcall_comp_no_shmemop:
  ∀i p. no_shmemop p ⇒ no_shmemop (comp i p)
Proof
  recInduct stack_rawcallTheory.comp_ind>>rw[]
  \\ Cases_on `p` \\ fs []
  \\ once_rewrite_tac [stack_rawcallTheory.comp_def]
  \\ fs [stack_rawcallTheory.comp_seq_def]
  \\ every_case_tac \\ fs []
  \\ rpt (pairarg_tac \\ fs [no_shmemop_def])
  >>fs[no_shmemop_def]
QED

Theorem stack_rawcall_comp_top_no_shmemop:
  ∀p. no_shmemop p ⇒ no_shmemop (comp_top i p)
Proof
  Induct>>
  rw[stack_rawcallTheory.comp_top_def,no_shmemop_def]>>
  irule stack_rawcall_comp_no_shmemop>>fs[no_shmemop_def]
QED

Theorem stack_rawcall_compile_no_shmemop:
  ∀prog. EVERY (\(a,p,md). no_shmemop p) prog ⇒
      EVERY (\(a,p,md). no_shmemop p) (compile prog)
Proof
  rw [stack_rawcallTheory.compile_def,EVERY_MEM,FORALL_PROD] >>
  fs [MEM_MAP,EXISTS_PROD] >> gvs [] >>
  irule stack_rawcall_comp_top_no_shmemop >> res_tac >> fs []
QED

Theorem stack_alloc_comp_no_shmemop:
  ∀n m p. no_shmemop p ⇒ no_shmemop (FST (comp n m p))
Proof
  recInduct comp_ind \\ rw []
  \\ Cases_on `p` \\ fs []
  \\ once_rewrite_tac [comp_def] \\ fs []
  \\ every_case_tac \\ fs []
  \\ rpt (pairarg_tac \\ fs [no_shmemop_def])
  >>fs[no_shmemop_def]
QED

Theorem stack_alloc_prog_comp_no_shmemop:
  ∀prog.
  EVERY (\(a,p,md). no_shmemop p) prog ⇒
  EVERY (\(a,p,md). no_shmemop p) (MAP prog_comp prog)
Proof
  Induct>>fs[prog_comp_def]>>rpt strip_tac>>
  pairarg_tac>>fs[]>>
  pairarg_tac>>fs[prog_comp_def]>>gvs[]>>
  irule stack_alloc_comp_no_shmemop>>fs[]
QED

Theorem stack_alloc_compile_no_shmemop:
  EVERY (λ(a,p,md). no_shmemop p) prog ⇒
  EVERY (λ(a,p,md). no_shmemop p) (stack_alloc_compile aw data prog)
Proof
  rw[stack_allocTheory.compile_def]>-
   (EVAL_TAC>>every_case_tac>>fs[no_shmemop_def]>>EVAL_TAC)>>
  irule stack_alloc_prog_comp_no_shmemop>>fs[]
QED

Theorem upshift_no_shmemop[simp]:
  ∀aw k n. no_shmemop (upshift aw k n)
Proof
  recInduct stack_removeTheory.upshift_ind \\ rw []
  \\ once_rewrite_tac [stack_removeTheory.upshift_def] \\ rw []
  \\ fs [no_shmemop_def]
QED

Theorem downshift_no_shmemop[simp]:
  ∀aw k n. no_shmemop (downshift aw k n)
Proof
  recInduct stack_removeTheory.downshift_ind \\ rw []
  \\ once_rewrite_tac [stack_removeTheory.downshift_def] \\ rw []
  \\ fs [no_shmemop_def]
QED

Theorem stack_free_no_shmemop[simp]:
  ∀aw k n. no_shmemop (stack_free aw k n)
Proof
  recInduct stack_removeTheory.stack_free_ind \\ rw []
  \\ once_rewrite_tac [stack_removeTheory.stack_free_def] \\ rw []
  \\ fs [no_shmemop_def,stack_removeTheory.single_stack_free_def]
QED

Theorem stack_alloc_no_shmemop[simp]:
  ∀aw jump k n. no_shmemop (stack_alloc aw jump k n)
Proof
  recInduct stack_removeTheory.stack_alloc_ind \\ rw []
  \\ once_rewrite_tac [stack_removeTheory.stack_alloc_def] \\ rw []>>
  fs [no_shmemop_def,stack_removeTheory.single_stack_alloc_def]>>
  IF_CASES_TAC >> fs [no_shmemop_def]
QED

Theorem stack_remove_comp_no_shmemop:
  ∀aw jump off k p. no_shmemop p ⇒ no_shmemop (comp aw jump off k p)
Proof
  recInduct stack_removeTheory.comp_ind \\ rw []
  \\ Cases_on `p` \\ fs []
  \\ once_rewrite_tac [stack_removeTheory.comp_def] \\ fs []
  \\ every_case_tac \\ fs []
  \\ rpt (pairarg_tac \\ fs [no_shmemop_def])>>
  fs[no_shmemop_def,stackLangTheory.list_Seq_def]
  >- fs[no_shmemop_def,stackLangTheory.list_Seq_def,
        stack_removeTheory.copy_loop_def,
        stack_removeTheory.copy_each_def]
  >- fs[stack_removeTheory.stack_store_def,no_shmemop_def]
  >- fs[stack_removeTheory.stack_load_def,no_shmemop_def]
QED

Theorem stack_remove_prog_comp_no_shmemop:
  ∀p. no_shmemop p ⇒ no_shmemop (FST (SND (prog_comp aw jump off k (n,p,md))))
Proof
  Induct>>fs[stack_removeTheory.prog_comp_def]>>rpt strip_tac>>
  irule stack_remove_comp_no_shmemop>>fs[]
QED

Theorem stack_remove_compile_no_shmemop:
  EVERY (λ(a,p,md). no_shmemop p) prog ⇒
  EVERY (λ(a,p,md). no_shmemop p) (stack_remove_compile aw jump offset gckind mh mhp sp loc prog)
Proof
  rw[stack_removeTheory.compile_def]>-
   (EVAL_TAC>>every_case_tac>>fs[no_shmemop_def])>>
  fs[EVERY_MEM]>>rpt strip_tac>>
  pairarg_tac>>fs[MEM_MAP]>>
  rpt (pairarg_tac>>fs[])>>
  last_x_assum $ qspec_then ‘y’ assume_tac>>gvs[]>>
  rpt (pairarg_tac>>fs[])>>
  ‘p = FST (SND (prog_comp aw jump offset sp y))’ by gvs[]>>
  gvs[]>>
  irule stack_remove_prog_comp_no_shmemop>>fs[]
QED

Theorem stack_names_comp_no_shmemop:
  ∀f p. no_shmemop p ⇒ no_shmemop (stack_names$comp f p)
Proof
  recInduct stack_namesTheory.comp_ind \\ rw []
  \\ Cases_on `p` \\ fs []
  \\ once_rewrite_tac [stack_namesTheory.comp_def] \\ fs []
  \\ every_case_tac \\ fs []
  \\ rpt (pairarg_tac \\ fs [no_shmemop_def])
  >>fs[no_shmemop_def]
QED

Theorem stack_names_prog_comp_no_shmemop:
  ∀prog.
  EVERY (\(a,p,md). no_shmemop p) prog ⇒
  EVERY (\(a,p,md). no_shmemop p) (MAP (prog_comp f) prog)
Proof
  Induct>>fs[stack_namesTheory.prog_comp_def]>>rpt strip_tac>>
  pairarg_tac>>fs[]>>
  pairarg_tac>>fs[stack_namesTheory.prog_comp_def]>>gvs[]>>
  irule stack_names_comp_no_shmemop>>fs[]
QED

Theorem stack_names_compile_no_shmemop:
  EVERY (λ(a,p,md). no_shmemop p) prog ⇒
  EVERY (λ(a,p,md). no_shmemop p) (stack_names_compile names prog)
Proof
  rw[stack_namesTheory.compile_def]>>
  irule stack_names_prog_comp_no_shmemop>>fs[]
QED

Theorem flatten_no_share_mem_inst:
  ∀hr t p n m cs bs.
    no_shmemop p ⇒
    EVERY (λx. ∀i. x = Ins i ⇒ ∀op r a. i ≠ ShareMem op r a)
          (append (FST (flatten hr t p n m cs bs)))
Proof
  recInduct flatten_ind \\ rpt gen_tac \\ strip_tac \\ strip_tac
  \\ Cases_on `p` \\ once_rewrite_tac [flatten_def] \\ fs[no_shmemop_def]
  \\ every_case_tac \\ fs[]
  \\ rpt (pairarg_tac \\ fs[]) \\ rw[] \\ fs[]
QED

Theorem prog_to_section_no_share_mem_inst:
  ∀prog. EVERY (λ(a,p,md). no_shmemop p) prog ⇒
         no_share_mem_inst (MAP (prog_to_section hr) prog)
Proof
  Induct \\ simp[no_share_mem_inst_def, FORALL_PROD]
  \\ rpt strip_tac \\ fs[no_share_mem_inst_def]
  \\ simp[prog_to_section_def] \\ pairarg_tac \\ simp[]
  \\ irule blocks_aux_EVERY
  \\ qexists_tac `λi. ∀op r a. i ≠ ShareMem op r a` \\ simp[]
  \\ drule flatten_no_share_mem_inst
  \\ disch_then (qspecl_then [`hr`,`T`,`p_1`,`next_lab p_1' 2`,`[]`,`[]`] mp_tac)
  \\ simp[]
QED

Theorem compile_no_share_mem_inst:
  ∀prog prog'.
  EVERY (\(a,p,md). no_shmemop p) prog ∧
  compile aw stack_conf data_conf max_heap sp offset prog = prog' ==>
  labProps$no_share_mem_inst prog'
Proof
  rw[stack_to_labTheory.compile_def]>>
  irule prog_to_section_no_share_mem_inst>>
  irule stack_names_compile_no_shmemop>>
  irule stack_remove_compile_no_shmemop>>
  irule stack_alloc_compile_no_shmemop>>
  irule stack_rawcall_compile_no_shmemop>>fs[]
QED

Theorem stack_remove_prog_comp_no_shmemop_MAP:
  EVERY (\(a,p,md). no_shmemop p) prog ⇒
  EVERY (\(a,p,md). no_shmemop p) (MAP (prog_comp aw jump offset sp) prog)
Proof
  rw [EVERY_MEM,FORALL_PROD] >>
  fs [MEM_MAP,EXISTS_PROD,stack_removeTheory.prog_comp_def] >> gvs [] >>
  irule stack_remove_comp_no_shmemop >> res_tac >> fs []
QED

Theorem compile_no_stubs_no_share_mem_inst:
  EVERY (\(a,p,md). no_shmemop p) prog ∧
  compile_no_stubs aw f jump offset sp prog = prog' ==>
  labProps$no_share_mem_inst prog'
Proof
  rw[compile_no_stubs_def]>>
  irule prog_to_section_no_share_mem_inst>>
  irule stack_names_compile_no_shmemop>>
  irule stack_remove_prog_comp_no_shmemop_MAP>>
  irule stack_alloc_prog_comp_no_shmemop>>fs[]
QED

(*** asm_insts_ok ***)

Theorem flatten_asm_insts_ok:
  ∀hr t p n m cs bs.
    stack_asm_ok c p ∧ reg_ok hr c ⇒
    EVERY (λx. ∀i. x = Ins i ⇒ ∀j. i = Asm j ⇒ inst_ok j c)
          (append (FST (flatten hr t p n m cs bs)))
Proof
  recInduct flatten_ind \\ rpt gen_tac \\ strip_tac \\ strip_tac
  \\ Cases_on `p` \\ once_rewrite_tac [flatten_def]
  \\ fs[stackPropsTheory.stack_asm_ok_def]
  \\ every_case_tac \\ fs[]
  \\ rpt (pairarg_tac \\ fs[]) \\ rw[] \\ fs[asmTheory.inst_ok_def]
QED

Theorem prog_to_section_asm_insts_ok:
  ∀prog. EVERY (λ(n,p,md). stack_asm_ok c p) prog ∧ reg_ok hr c ⇒
         asm_insts_ok c (MAP (prog_to_section hr) prog)
Proof
  Induct \\ simp[asm_insts_ok_def, FORALL_PROD]
  \\ rpt strip_tac \\ fs[asm_insts_ok_def]
  \\ simp[prog_to_section_def] \\ pairarg_tac \\ simp[]
  \\ irule blocks_aux_EVERY
  \\ qexists_tac `λi. ∀j. i = Asm j ⇒ inst_ok j c` \\ simp[]
  \\ drule_all flatten_asm_insts_ok
  \\ disch_then (qspecl_then [`T`,`p_1`,`next_lab p_1' 2`,`[]`,`[]`] mp_tac)
  \\ simp[]
QED

(* stack_names renames registers to obey non-clashing names. It should be
   sufficient that the incoming registers are < reg_count - avoid_regs, and
   that the mapping target for these avoids bad registers. *)
Theorem stack_to_lab_compile_asm_insts_ok:
  EVERY (λ(n,p,md). stack_asm_name c p) prog ∧
  EVERY (λ(n,p,md). stack_asm_remove c p) prog ∧
  names_ok c1.reg_names (c:asm_config).reg_count c.avoid_regs ∧
  fixed_names c1.reg_names c ∧
  addr_offset_ok c 0 ∧ good_dimindex (:α) ∧
  arch_width_bits aw = dimindex (:α) ∧ isa_bits c = dimindex (:α) ∧
  (∀n. n ≤ max_stack_alloc ⇒
  c.valid_imm (INL Sub) (&(n * arch_bytes aw)) ∧
  c.valid_imm (INL Add) (&(n * arch_bytes aw))) ∧
  c.valid_imm (INL Add) 1 ∧ c.valid_imm (INL Sub) 1 ∧
  c.valid_imm (INL Add) 4 ∧ c.valid_imm (INL Add) 8 ∧
  (∀s. addr_offset_ok c (store_offset aw s)) ∧ reg_name 10 c ∧
  reg_name (sp + 2) c ∧ reg_name (sp + 1) c ∧ reg_name sp c  ∧
  conf_ok (arch_width_bits aw) c2 ∧ sp ≠ 0 ⇒
  asm_insts_ok c (compile aw c1 c2 c3 sp c.addr_offset prog)
Proof
  rw[stack_to_labTheory.compile_def]>>
  match_mp_tac prog_to_section_asm_insts_ok>>fs[]>>
  reverse conj_tac >- (
    fs [stack_namesTheory.names_ok_def,EVERY_GENLIST,
        stackPropsTheory.reg_name_def,asmTheory.reg_ok_def]
    \\ first_x_assum (qspec_then `1` mp_tac) \\ simp []) >>
  match_mp_tac stack_names_stack_asm_ok>>fs[]>>
  match_mp_tac stack_remove_stack_asm_name>>gvs[stackPropsTheory.reg_name_def]>>
  match_mp_tac stack_alloc_stack_asm_convs>>fs[stackPropsTheory.reg_name_def]>>
  fs [stack_rawcallProofTheory.stack_alloc_stack_asm_convs]
QED

(*** no_install ***)

Theorem stack_rawcall_comp_no_install:
  ∀i p. no_install p ⇒ no_install (comp i p)
Proof
  recInduct stack_rawcallTheory.comp_ind>>rw[]
  \\ Cases_on `p` \\ fs []
  \\ once_rewrite_tac [stack_rawcallTheory.comp_def]
  \\ fs [stack_rawcallTheory.comp_seq_def]
  \\ every_case_tac \\ fs []
  \\ rpt (pairarg_tac \\ fs [stackPropsTheory.no_install_def])
  >>fs[stackPropsTheory.no_install_def]
QED

Theorem stack_rawcall_comp_top_no_install:
  ∀p. no_install p ⇒ no_install (comp_top i p)
Proof
  Induct>>
  rw[stack_rawcallTheory.comp_top_def,stackPropsTheory.no_install_def]>>
  irule stack_rawcall_comp_no_install>>
  fs[stackPropsTheory.no_install_def]
QED

Theorem stack_rawcall_compile_no_install:
  ∀prog. EVERY (\(a,p,md). no_install p) prog ⇒
      EVERY (\(a,p,md). no_install p) (compile prog)
Proof
  rw [stack_rawcallTheory.compile_def,EVERY_MEM,FORALL_PROD] >>
  fs [MEM_MAP,EXISTS_PROD] >> gvs [] >>
  irule stack_rawcall_comp_top_no_install >> res_tac >> fs []
QED

Theorem stack_alloc_comp_no_install:
  ∀n m p. no_install p ⇒ no_install (FST (comp n m p))
Proof
  recInduct comp_ind \\ rw []
  \\ Cases_on `p` \\ fs []
  \\ once_rewrite_tac [comp_def] \\ fs []
  \\ every_case_tac \\ fs []
  \\ rpt (pairarg_tac \\ fs [stackPropsTheory.no_install_def])
  >>fs[stackPropsTheory.no_install_def]
QED

Theorem stack_alloc_prog_comp_no_install:
  ∀prog.
  EVERY (\(a,p,md). no_install p) prog ⇒
  EVERY (\(a,p,md). no_install p) (MAP prog_comp prog)
Proof
  Induct>>fs[prog_comp_def]>>rpt strip_tac>>
  pairarg_tac>>fs[]>>
  pairarg_tac>>fs[prog_comp_def]>>gvs[]>>
  irule stack_alloc_comp_no_install>>fs[]
QED

Theorem stack_alloc_compile_no_install:
  EVERY (λ(a,p,md). no_install p) prog ⇒
  EVERY (λ(a,p,md). no_install p) (stack_alloc_compile aw data prog)
Proof
  rw[stack_allocTheory.compile_def]>-
   (EVAL_TAC>>every_case_tac>>fs[stackPropsTheory.no_install_def]>>EVAL_TAC)>>
  irule stack_alloc_prog_comp_no_install>>fs[]
QED

Theorem upshift_no_install[simp]:
  ∀aw k n. no_install (upshift aw k n)
Proof
  recInduct stack_removeTheory.upshift_ind \\ rw []
  \\ once_rewrite_tac [stack_removeTheory.upshift_def] \\ rw []
  \\ fs [stackPropsTheory.no_install_def]
QED

Theorem downshift_no_install[simp]:
  ∀aw k n. no_install (downshift aw k n)
Proof
  recInduct stack_removeTheory.downshift_ind \\ rw []
  \\ once_rewrite_tac [stack_removeTheory.downshift_def] \\ rw []
  \\ fs [stackPropsTheory.no_install_def]
QED

Theorem stack_free_no_install[simp]:
  ∀aw k n. no_install (stack_free aw k n)
Proof
  recInduct stack_removeTheory.stack_free_ind \\ rw []
  \\ once_rewrite_tac [stack_removeTheory.stack_free_def] \\ rw []
  \\ fs [stackPropsTheory.no_install_def,
         stack_removeTheory.single_stack_free_def]
QED

Theorem stack_alloc_no_install[simp]:
  ∀aw jump k n. no_install (stack_alloc aw jump k n)
Proof
  recInduct stack_removeTheory.stack_alloc_ind \\ rw []
  \\ once_rewrite_tac [stack_removeTheory.stack_alloc_def] \\ rw []>>
  fs [stackPropsTheory.no_install_def,
      stack_removeTheory.single_stack_alloc_def]>>
  IF_CASES_TAC >>
  fs [stackPropsTheory.no_install_def]
QED

Theorem stack_remove_comp_no_install:
  ∀aw jump off k p. no_install p ⇒ no_install (comp aw jump off k p)
Proof
  recInduct stack_removeTheory.comp_ind \\ rw []
  \\ Cases_on `p` \\ fs []
  \\ once_rewrite_tac [stack_removeTheory.comp_def] \\ fs []
  \\ every_case_tac \\ fs []
  \\ rpt (pairarg_tac \\ fs [stackPropsTheory.no_install_def])>>
  fs[stackPropsTheory.no_install_def,
     stackLangTheory.list_Seq_def]
  >- fs[stackPropsTheory.no_install_def,
        stackLangTheory.list_Seq_def,
        stack_removeTheory.copy_loop_def,
        stack_removeTheory.copy_each_def]
  >- fs[stack_removeTheory.stack_store_def,stackPropsTheory.no_install_def]
  >- fs[stack_removeTheory.stack_load_def,stackPropsTheory.no_install_def]
QED

Theorem stack_remove_prog_comp_no_install:
  ∀p. no_install p ⇒ no_install (FST (SND (prog_comp aw jump off k (n,p,md))))
Proof
  Induct>>fs[stack_removeTheory.prog_comp_def]>>rpt strip_tac>>
  irule stack_remove_comp_no_install>>fs[]
QED

Theorem stack_remove_compile_no_install:
  EVERY (λ(a,p,md). no_install p) prog ⇒
  EVERY (λ(a,p,md). no_install p) (stack_remove_compile aw jump offset gckind mh mhp sp loc prog)
Proof
  rw[stack_removeTheory.compile_def]>-
   (EVAL_TAC>>every_case_tac>>fs[stackPropsTheory.no_install_def])>>
  fs[EVERY_MEM]>>rpt strip_tac>>
  pairarg_tac>>fs[MEM_MAP]>>
  rpt (pairarg_tac>>fs[])>>
  last_x_assum $ qspec_then ‘y’ assume_tac>>gvs[]>>
  rpt (pairarg_tac>>fs[])>>
  ‘p = FST (SND (prog_comp aw jump offset sp y))’ by gvs[]>>
  gvs[]>>
  irule stack_remove_prog_comp_no_install>>fs[]
QED

Theorem stack_names_comp_no_install:
  ∀f p. no_install p ⇒ no_install (stack_names$comp f p)
Proof
  recInduct stack_namesTheory.comp_ind \\ rw []
  \\ Cases_on `p` \\ fs []
  \\ once_rewrite_tac [stack_namesTheory.comp_def] \\ fs []
  \\ every_case_tac \\ fs []
  \\ rpt (pairarg_tac \\ fs [stackPropsTheory.no_install_def])
  >>fs[stackPropsTheory.no_install_def]
QED

Theorem stack_names_prog_comp_no_install:
  ∀prog.
  EVERY (\(a,p,md). no_install p) prog ⇒
  EVERY (\(a,p,md). no_install p) (MAP (prog_comp f) prog)
Proof
  Induct>>fs[stack_namesTheory.prog_comp_def]>>rpt strip_tac>>
  pairarg_tac>>fs[]>>
  pairarg_tac>>fs[stack_namesTheory.prog_comp_def]>>gvs[]>>
  irule stack_names_comp_no_install>>fs[]
QED

Theorem stack_names_compile_no_install:
  EVERY (λ(a,p,md). no_install p) prog ⇒
  EVERY (λ(a,p,md). no_install p) (stack_names_compile names prog)
Proof
  rw[stack_namesTheory.compile_def]>>
  irule stack_names_prog_comp_no_install>>fs[]
QED

Theorem flatten_no_install:
  ∀hr t p n m cs bs.
    no_install p ⇒
    EVERY (λx. ∀i. x = Ins i ⇒ i ≠ Install)
          (append (FST (flatten hr t p n m cs bs)))
Proof
  recInduct flatten_ind \\ rpt gen_tac \\ strip_tac \\ strip_tac
  \\ Cases_on `p` \\ once_rewrite_tac [flatten_def]
  \\ fs[stackPropsTheory.no_install_def]
  \\ every_case_tac \\ fs[]
  \\ rpt (pairarg_tac \\ fs[]) \\ rw[] \\ fs[]
QED

Theorem prog_to_section_no_install:
  ∀prog. EVERY (λ(a,p,md). no_install p) prog ⇒
         no_install (MAP (prog_to_section hr) prog)
Proof
  Induct \\ simp[labPropsTheory.no_install_def, FORALL_PROD]
  \\ rpt strip_tac \\ fs[labPropsTheory.no_install_def]
  \\ simp[prog_to_section_def] \\ pairarg_tac \\ simp[]
  \\ irule blocks_aux_EVERY
  \\ qexists_tac `λi. i ≠ Install` \\ simp[]
  \\ conj_tac >- (simp[EVERY_MEM] \\ metis_tac[])
  \\ drule flatten_no_install
  \\ disch_then (qspecl_then [`hr`,`T`,`p_1`,`next_lab p_1' 2`,`[]`,`[]`] mp_tac)
  \\ simp[]
QED

Theorem stack_to_lab_compile_no_install:
  ∀prog prog'.
  EVERY (\(a,p,md). no_install p) prog ∧
  compile aw stack_conf data_conf max_heap sp offset prog = prog' ==>
  labProps$no_install prog'
Proof
  rw[stack_to_labTheory.compile_def]>>
  irule prog_to_section_no_install>>
  irule stack_names_compile_no_install>>
  irule stack_remove_compile_no_install>>
  irule stack_alloc_compile_no_install>>
  irule stack_rawcall_compile_no_install>>fs[]
QED
