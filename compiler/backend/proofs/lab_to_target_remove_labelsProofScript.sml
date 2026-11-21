(*
  Correctness proof for lab_to_target: syntactic properties of
  remove_labels and the encoder
*)
Theory lab_to_target_remove_labelsProof
Ancestors
  ffi wordSem labSem labProps lab_to_target lab_filterProof asm
  asmSem asmProps targetSem targetProps backendProps mallocSem
  lab_to_target_stateProof
Libs
  preamble BasicProvers

val _ = temp_delsimps ["NORMEQ_CONV"]
val _ = diminish_srw_ss ["ABBREV"]
val _ = temp_remove_rules_for_term"step";

val case_eq_thms0 = map TypeBase.case_eq_of [``:lab``, ``:'a option``]
val bool_case_eq_thms = map (fn th =>
  let val v = th |> concl |> lhs |> rhs
  in th |> GEN v |> Q.ISPEC`T` |> SIMP_RULE bool_ss [] end) case_eq_thms0

(* -- syntactic properties of remove_labels -- *)

(* annotated line length *)

Definition line_len_def[simp]:
  (line_len (Label _ _ l) = l) ∧
  (line_len (Asm _ _ l) = l) ∧
  (line_len (LabAsm _ _ _ l) = l)
End

(* annotated section length *)

Theorem sec_length_add:
   ∀ls n m. sec_length ls (n+m) = sec_length ls n + m
Proof
  ho_match_mp_tac sec_length_ind >>
  simp[sec_length_def]
QED

Theorem sec_length_sum_line_len:
   ∀ls n.
    sec_length ls n = SUM (MAP line_len ls) + n
Proof
  ho_match_mp_tac sec_length_ind \\ rw[sec_length_def]
QED

(* simple syntactic properties of compiler functions *)

Definition enc_lines_again_simp_def:
  (enc_lines_again_simp labs ffis pos enc [] = ([],T)) ∧
  (enc_lines_again_simp labs ffis pos enc (LabAsm a w bytes l::xs) =
    let w1 = get_jump_offset a ffis labs pos
    in
      if w = w1 then
        let (rest,ok) = enc_lines_again_simp labs ffis (pos + l) enc xs in
          (LabAsm a w bytes l::rest,ok)
      else
        let bs = enc (lab_inst w1 a) in
        let l1 = MAX (LENGTH bs) l in
        let (rest,ok) = enc_lines_again_simp labs ffis (pos + l1) enc xs in
          (LabAsm a w1 bs l1::rest,l1 = l ∧ ok)) ∧
  (enc_lines_again_simp labs ffis pos enc (Label k1 k2 l::xs) =
    let (rest,ok) = enc_lines_again_simp labs ffis (pos + l) enc xs in
    (Label k1 k2 l::rest,ok)) ∧
  (enc_lines_again_simp labs ffis pos enc (Asm x1 x2 l::xs) =
    let (rest,ok) = enc_lines_again_simp labs ffis (pos + l) enc xs in
    (Asm x1 x2 l::rest,ok))
End

val enc_lines_again_simp_ind = theorem"enc_lines_again_simp_ind";

Theorem enc_lines_again_simp_EQ[local]:
  ∀labs ffis pos enc ls acc b.
  let (ls',flag) = enc_lines_again_simp labs ffis pos enc ls in
  enc_lines_again labs ffis pos enc ls (acc,b) = (REVERSE acc ++ ls',sec_length ls' pos,b ∧ flag)
Proof
  ho_match_mp_tac enc_lines_again_simp_ind >>
  fs[enc_lines_again_simp_def,enc_lines_again_def]>>rw[sec_length_def]>>
  rpt(pairarg_tac>>fs[])>>
  rw[EQ_IMP_THM,sec_length_def]
QED

Theorem enc_lines_again_simp_len:
   ∀labs ffis pos enc lines res.
    enc_lines_again_simp labs ffis pos enc lines = (res,T) ⇒
    MAP line_len res = MAP line_len lines
Proof
  recInduct enc_lines_again_simp_ind
  \\ rw[enc_lines_again_simp_def]
  \\ pairarg_tac \\ fs[] \\ rveq \\ fs[]
QED

Theorem LENGTH_pad_bytes:
   0 < LENGTH nop ∧ LENGTH bytes ≤ l ⇒
    LENGTH (pad_bytes bytes l nop) = l
Proof
  srw_tac[][pad_bytes_def] >> srw_tac[][] >> fsrw_tac[ARITH_ss][]
  \\ match_mp_tac LENGTH_TAKE
  \\ simp[LENGTH_FLAT,SUM_MAP_LENGTH_REPLICATE]
  \\ Cases_on`LENGTH nop`>>full_simp_tac(srw_ss())[]>>simp[MULT,Once MULT_COMM]
QED

Theorem section_labels_sec_length:
   ∀pos lines acc.
    FST (section_labels pos lines acc) = sec_length lines pos
Proof
  ho_match_mp_tac section_labels_ind
  \\ rw[section_labels_def,sec_length_def]
QED

Theorem section_labels_append:
   ∀pos l1 labs l2.
    section_labels pos (l1 ++ l2) labs =
    section_labels (pos + (SUM (MAP line_len l1))) l2 (SND (section_labels pos l1 labs))
Proof
  recInduct section_labels_ind
  \\ rw[section_labels_def]
QED

Theorem line_length_add_nop1:
   ∀nop ls.
   ¬EVERY is_Label ls ⇒
   SUM (MAP line_length (add_nop nop ls)) =
   SUM (MAP line_length ls) + LENGTH nop
Proof
  ho_match_mp_tac add_nop_ind
  \\ rw[add_nop_def,line_length_def]
QED

Theorem line_length_add_nop:
   ∀nop ls.
   EVERY is_Label ls ⇒
   SUM (MAP line_length (add_nop nop ls)) =
   SUM (MAP line_length ls)
Proof
  ho_match_mp_tac add_nop_ind
  \\ rw[add_nop_def,line_length_def]
QED

Theorem line_len_add_nop1:
   ∀nop ls. ¬(EVERY is_Label ls) ⇒
    SUM (MAP line_len (add_nop nop ls)) =
    SUM (MAP line_len ls) + 1
Proof
  recInduct add_nop_ind \\ rw[add_nop_def]
QED

Theorem line_len_add_nop:
   ∀nop ls. EVERY is_Label ls ⇒
    SUM (MAP line_len (add_nop nop ls)) =
    SUM (MAP line_len ls)
Proof
  recInduct add_nop_ind \\ rw[add_nop_def]
QED

Theorem add_nop_append:
   ∀nop l1 l2.
    add_nop nop (l1++l2) = if EVERY is_Label l1 then l1 ++ add_nop nop l2 else add_nop nop l1 ++ l2
Proof
  ho_match_mp_tac add_nop_ind
  \\ rw[add_nop_def] \\ rw[] \\ fs[add_nop_def]
QED

Theorem EXISTS_not_Label_add_nop[simp]:
   ∀nop acc.
     EXISTS ($~ o is_Label) (add_nop nop acc) ⇔ EXISTS ($~ o is_Label) acc
Proof
  ho_match_mp_tac add_nop_ind \\ rw[add_nop_def]
QED

Theorem EVERY_is_Label_add_nop_preserved[simp]:
   ∀nop acc.
     EVERY is_Label (add_nop nop acc) ⇔ EVERY is_Label acc
Proof
  ho_match_mp_tac add_nop_ind \\ rw[add_nop_def]
QED

Theorem EVERY_is_Label_add_nop:
   ∀nop ls. EVERY is_Label ls ⇒ add_nop nop ls = ls
Proof
  recInduct add_nop_ind \\ rw[add_nop_def]
QED

Theorem SND_lines_upd_lab_len:
   ∀pos lines acc.
     SND (lines_upd_lab_len pos lines acc) =
     pos + SUM (MAP line_len (FST (lines_upd_lab_len pos lines acc))) - SUM (MAP line_len acc)
Proof
  recInduct lines_upd_lab_len_ind
  \\ rw[lines_upd_lab_len_def]
  \\ rw[MAP_REVERSE,SUM_REVERSE]
QED

(* code_similar preservation *)

Theorem line_similar_add_nop[local]:
  ∀ls ls' h.
  LIST_REL line_similar ls ls' ⇒
  LIST_REL line_similar ls (add_nop h ls')
Proof
  Induct_on`ls`>>rw[add_nop_def]>>
  Cases_on`y`>>Cases_on`h`>>fs[add_nop_def,line_similar_def]
QED

Theorem line_similar_pad_section:
   ∀nop l2 aux l1.
     LIST_REL line_similar l1 (REVERSE aux ++ l2) ⇒
     LIST_REL line_similar l1 (pad_section nop l2 aux)
Proof
   ho_match_mp_tac pad_section_ind >>
   srw_tac[][pad_section_def] >>
   first_x_assum match_mp_tac>>
   imp_res_tac LIST_REL_LENGTH >> full_simp_tac(srw_ss())[] >>
   qmatch_assum_rename_tac`LIST_REL _ ls (_ ++ _)` >>
   qmatch_assum_abbrev_tac`LENGTH ls = m + _` >>
   qispl_then[`m`,`ls`]strip_assume_tac TAKE_DROP >>
   ONCE_REWRITE_TAC[GSYM APPEND_ASSOC] >>
   `m < LENGTH ls` by DECIDE_TAC>>
   qpat_x_assum`LIST_REL _ _ _` mp_tac>>
   first_x_assum (SUBST1_TAC o SYM) >>
   strip_tac>>
   match_mp_tac EVERY2_APPEND_suff >>
   drule LIST_REL_APPEND_IMP >>
   rw[]
   >-
     (`LIST_REL line_similar aux (add_nop nop aux)` by
       (match_mp_tac line_similar_add_nop>>
       match_mp_tac EVERY2_refl>>
       fs[line_similar_refl])>>
      ho_match_mp_tac LIST_REL_trans>>HINT_EXISTS_TAC>>
      metis_tac[line_similar_trans,LIST_REL_REVERSE_EQ])
   >>
     TRY(Cases_on`x`)>>TRY(Cases_on`x'`)>>fs[line_similar_def]
QED

Theorem code_similar_pad_code:
   ∀code1 code2.
   code_similar code1 code2 ⇒
   code_similar code1 (pad_code nop code2)
Proof
  Induct
  >- ( Cases >> simp[code_similar_def,pad_code_def] )
  >> Cases_on`code2` >- simp[code_similar_def]
  >> Cases >> simp[code_similar_def]
  >> Cases_on`h` >> simp[code_similar_def,pad_code_def]
  >> strip_tac >> rveq >>
  match_mp_tac line_similar_pad_section>>
  simp[]
QED

Theorem LIST_REL_enc_line[local]:
  ∀ls ls'.
  LIST_REL line_similar ls ls' ⇔
  LIST_REL line_similar (MAP (enc_line enc len) ls) ls'
Proof
  Induct>>rw[]>>Cases_on`h`>>rw[enc_line_def,EQ_IMP_THM]>>Cases_on`y`>>
  fs[line_similar_def]
QED

Theorem code_similar_enc_sec_list[simp]:
   ∀code1 code2 n.
     code_similar (enc_sec_list n code1) code2 ⇔
     code_similar code1 code2
Proof
   simp[enc_sec_list_def]
   >> Induct >> simp[]
   >> Cases_on`code2`>>simp[code_similar_def]
   >> Cases_on`h`>>simp[code_similar_def]
   >> Cases>>simp[code_similar_def,enc_sec_def]>>
   rw[EQ_IMP_THM]>>
   metis_tac[LIST_REL_enc_line]
QED

Theorem enc_lines_again_IMP_similar[local]:
  ∀labs ffis pos enc lines acc ok lines' ok' curr.
  enc_lines_again labs ffis pos enc lines (acc,ok) = (lines',ok') ⇒
  LIST_REL line_similar curr (REVERSE acc) ⇒
  LIST_REL line_similar (curr++lines) lines'
Proof
  Induct_on`lines`>>fs[enc_lines_again_def]>>rw[]>>
  fs[AND_IMP_INTRO]>>
  `curr ++ h ::lines = SNOC h curr ++ lines` by fs[]>>
  pop_assum SUBST1_TAC>>
  first_assum match_mp_tac>>
  Cases_on`h`>>fs[enc_lines_again_def]>>EVERY_CASE_TAC>>
  asm_exists_tac>>fs[SNOC_APPEND,line_similar_def]
QED

Theorem enc_secs_again_IMP_similar:
   ∀pos labs ffis enc code code1 ok.
  enc_secs_again pos labs ffis enc code = (code1,ok) ==> code_similar code code1
Proof
  ho_match_mp_tac enc_secs_again_ind>>fs[enc_secs_again_def]>>rw[]>>
  ntac 2 (pairarg_tac>>fs[])>>
  rveq>>fs[code_similar_def]>>
  imp_res_tac enc_lines_again_IMP_similar>>
  fs[]
QED

val lines_upd_lab_len_AUX = Q.prove(
  `!l aux pos.
      REVERSE aux ++ FST (lines_upd_lab_len pos l []) =
      FST (lines_upd_lab_len pos l aux)`,
  Induct \\ fs [lines_upd_lab_len_def]
  \\ Cases \\ simp_tac std_ss [lines_upd_lab_len_def,LET_DEF]
  \\ pop_assum (fn th => once_rewrite_tac [GSYM th]) \\ fs []) |> GSYM

Theorem line_similar_lines_upd_lab_len[local]:
  !l aux pos l1.
      LIST_REL line_similar (FST (lines_upd_lab_len pos l [])) l1 =
      LIST_REL line_similar l l1
Proof
  Induct \\ fs [lines_upd_lab_len_def]
  \\ Cases \\ fs [lines_upd_lab_len_def]
  \\ once_rewrite_tac [lines_upd_lab_len_AUX]
  \\ fs [] \\ rw [] \\ eq_tac \\ rw []
  \\ Cases_on `y` \\ fs [line_similar_def]
QED

Theorem code_similar_upd_lab_len:
   !code pos code1.
      code_similar (upd_lab_len pos code) code1 = code_similar code code1
Proof
  Induct \\ fs [code_similar_def] \\ Cases
  \\ Cases_on `code1` \\ fs [upd_lab_len_def,code_similar_def,UNCURRY]
  \\ Cases_on `h` \\ fs [upd_lab_len_def,code_similar_def]
  \\ rw [] \\ fs [line_similar_lines_upd_lab_len]
QED

Theorem lines_upd_lab_len_similar:
   ∀pos lines aux.
    LIST_REL line_similar (FST (lines_upd_lab_len pos lines aux)) (REVERSE aux ++ lines)
Proof
  recInduct lines_upd_lab_len_ind
  \\ rw[lines_upd_lab_len_def] \\ fs[]
  \\ TRY ( simp[LIST_REL_EL_EQN,line_similar_refl] \\ NO_TAC )
  \\ match_mp_tac LIST_REL_trans
  \\ first_assum(part_match_exists_tac (el 2 o strip_conj) o concl) \\ simp[]
  \\ (conj_tac >- metis_tac[line_similar_trans])
  \\ once_rewrite_tac[GSYM APPEND_ASSOC]
  \\ match_mp_tac EVERY2_APPEND_suff
  \\ simp[line_similar_def]
  \\ simp[LIST_REL_EL_EQN,line_similar_refl]
QED

(* implications of code_similar *)

Theorem code_similar_MAP_Section_num:
   ∀c1 c2.
   code_similar c1 c2 ⇒
   MAP Section_num c1 = MAP Section_num c2
Proof
  recInduct code_similar_ind
  \\ rw[code_similar_def]
QED

Theorem code_similar_extract_labels:
   ∀code1 code2. code_similar code1 code2 ⇒
   MAP (extract_labels o Section_lines) code1 =
   MAP (extract_labels o Section_lines) code2
Proof
  recInduct code_similar_ind
  \\ rw[code_similar_def]
  \\ pop_assum mp_tac
  \\ rpt (pop_assum kall_tac)
  \\ qid_spec_tac`lines2`
  \\ qid_spec_tac`lines1`
  \\ Induct \\ simp[]
  \\ Cases \\ simp[extract_labels_def,PULL_EXISTS]
  \\ Cases \\ simp[line_similar_def]
QED

Theorem code_similar_loc_to_pc:
   ∀l1 l2 c1 c2. code_similar c1 c2 ⇒
     loc_to_pc l1 l2 c1 = loc_to_pc l1 l2 c2
Proof
  ho_match_mp_tac loc_to_pc_ind
  >> simp[code_similar_nil]
  >> srw_tac[][]
  >> Cases_on`c2`>>full_simp_tac(srw_ss())[code_similar_def]
  >> Cases_on`h`>>full_simp_tac(srw_ss())[code_similar_def]
  >> Cases_on`xs`>>full_simp_tac(srw_ss())[]
  >- (
    srw_tac[][Once loc_to_pc_def]
    >> srw_tac[][Once loc_to_pc_def,SimpRHS]
    >> first_x_assum (match_mp_tac o MP_CANON)
    >> full_simp_tac(srw_ss())[] )
  \\ rveq
  \\ simp[Once loc_to_pc_def]
  \\ simp[Once loc_to_pc_def,SimpRHS]
  \\ match_mp_tac COND_CONG \\ simp[]
  \\ disch_then assume_tac
  \\ match_mp_tac COND_CONG \\ simp[]
  \\ conj_asm1_tac >- (
    Cases_on`h`>>Cases_on`y`>>full_simp_tac(srw_ss())[line_similar_def] )
  \\ disch_then assume_tac
  \\ match_mp_tac COND_CONG
  \\ conj_asm1_tac >- (
    Cases_on`h`>>Cases_on`y`>>full_simp_tac(srw_ss())[line_similar_def] )
  \\ srw_tac[][] >> full_simp_tac(srw_ss())[] >>
  rveq >> rev_full_simp_tac(srw_ss())[]
  \\ TRY (ntac 2 AP_THM_TAC >> AP_TERM_TAC)
  \\ first_x_assum (match_mp_tac o MP_CANON)
  \\ srw_tac[][code_similar_def]
QED

(* sec_label_ok preservation *)

Theorem enc_sec_list_sec_labels_ok:
   ∀enc code.
   EVERY sec_labels_ok code
   ⇒ EVERY sec_labels_ok (enc_sec_list enc code)
Proof
  rw[enc_sec_list_def,EVERY_MAP]
  \\ Induct_on`code` \\ fs[]
  \\ Cases \\ fs[sec_labels_ok_def,enc_sec_def,EVERY_MAP]
  \\ rw[] \\ fs[EVERY_MEM]
  \\ Cases \\ fs[enc_line_def]
  \\ strip_tac \\ res_tac \\ fs[]
QED

Theorem enc_lines_again_sec_labels_ok[local]:
  ∀labs ffis pos enc lines acc ok res ok' k.
    enc_lines_again labs ffis pos enc lines (acc,ok) = (res,ok') ∧
    EVERY (sec_label_ok k) acc ∧
    EVERY (sec_label_ok k) lines ⇒
    EVERY (sec_label_ok k) res
Proof
  recInduct enc_lines_again_ind \\ rw[enc_lines_again_def]
  \\ rw[EVERY_REVERSE]
QED

Theorem enc_secs_again_sec_labels_ok:
   ∀pos ffis labs enc ls res ok k.
    enc_secs_again pos ffis labs enc ls = (res,ok) ∧ EVERY sec_labels_ok ls ⇒
    EVERY sec_labels_ok res
Proof
  recInduct enc_secs_again_ind
  \\ rw[enc_secs_again_def] \\ rw[]
  \\ rpt(pairarg_tac \\ fs[]) \\ rw[]
  \\ match_mp_tac enc_lines_again_sec_labels_ok
  \\ asm_exists_tac \\ fs[]
QED

Theorem lines_upd_lab_len_sec_label_ok[local]:
  ∀pos lines acc k.
     EVERY (sec_label_ok k) lines ∧
     EVERY (sec_label_ok k) acc ⇒
     EVERY (sec_label_ok k) (FST (lines_upd_lab_len pos lines acc))
Proof
  recInduct lines_upd_lab_len_ind
  \\ rw[lines_upd_lab_len_def]
  \\ rw[EVERY_REVERSE]
QED

Theorem upd_lab_len_sec_labels_ok:
   ∀n ls. EVERY sec_labels_ok ls ⇒ EVERY sec_labels_ok (upd_lab_len n ls)
Proof
  recInduct upd_lab_len_ind
  \\ rw[upd_lab_len_def]
  \\ pairarg_tac \\ fs[]
  \\ qspecl_then[`pos`,`lines`,`[]`]mp_tac lines_upd_lab_len_sec_label_ok
  \\ rw[]
QED

Theorem add_nop_sec_label_ok[local]:
  ∀nop aux.
    EVERY (sec_label_ok k) aux ⇒
    EVERY (sec_label_ok k) (add_nop nop aux)
Proof
  recInduct add_nop_ind
  \\ rw[add_nop_def]
QED

Theorem pad_section_sec_label_ok[local]:
  ∀nop xs acc k.
    EVERY (sec_label_ok k) xs ∧
    EVERY (sec_label_ok k) acc ⇒
    EVERY (sec_label_ok k) (pad_section nop xs acc)
Proof
  recInduct pad_section_ind
  \\ rw[pad_section_def]
  \\ rw[EVERY_REVERSE] \\ fs[]
  \\ first_x_assum match_mp_tac
  \\ metis_tac[add_nop_sec_label_ok]
QED

Theorem pad_code_sec_labels_ok:
   ∀nop code.
    EVERY sec_labels_ok code ⇒
    EVERY sec_labels_ok (pad_code nop code)
Proof
  recInduct pad_code_ind
  \\ rw[pad_code_def]
  \\ match_mp_tac pad_section_sec_label_ok
  \\ rw[]
QED

Theorem sec_labels_ok_filter_skip[simp]:
   ∀code. EVERY sec_labels_ok (filter_skip code) ⇔ EVERY sec_labels_ok code
Proof
  Induct \\ simp[lab_filterTheory.filter_skip_def]
  \\ Cases \\ fs[lab_filterTheory.filter_skip_def,EVERY_FILTER]
  \\ rw[EQ_IMP_THM,EVERY_MEM]
  \\ Cases_on`e` \\ fs[]
  \\ res_tac \\ fs[]
  \\ first_x_assum match_mp_tac
  \\ EVAL_TAC
QED

(* invariant: lines are encoded and non-label lengths annotated *)

Definition line_encd0_def:
  (line_encd0 enc (Asm b bytes len) ⇔
    enc (compile_shmem b) = bytes ∧ len = LENGTH bytes) ∧
  (line_encd0 enc (LabAsm l w bytes len) ⇔
     enc (lab_inst w l) = bytes ∧ LENGTH bytes ≤ len ∧
     (∃w'. len = LENGTH (enc (lab_inst w' l)))) ∧
  (line_encd0 enc _ ⇔ T)
End

Definition sec_encd0_def[simp]:
  sec_encd0 enc (Section _ ls _) = EVERY (line_encd0 enc) ls
End

Overload all_encd0 = ``λenc l. EVERY (sec_encd0 enc) l``

(* establishing encd0 *)

Theorem enc_sec_list_encd0:
   ∀ls. all_encd0 enc (enc_sec_list enc ls)
Proof
  Induct \\ fs[enc_sec_list_def]
  \\ Cases \\ simp[enc_sec_def,EVERY_MAP]
  \\ simp[EVERY_MEM]
  \\ Cases \\ simp[enc_line_def,line_encd0_def]
  \\ metis_tac[]
QED

(* encd0 preservation *)

Theorem enc_lines_again_encd0:
   ∀labs ffis pos enc lines acc ok res ok'.
    enc_lines_again labs ffis pos enc lines (acc,ok) = (res,ok') ∧
    EVERY (line_encd0 enc) lines ∧
    EVERY (line_encd0 enc) acc ⇒
    EVERY (line_encd0 enc) res
Proof
  recInduct enc_lines_again_ind
  \\ rw[enc_lines_again_def]
  \\ rw[EVERY_REVERSE] \\ fs[]
  \\ fs[line_encd0_def]
  \\ first_x_assum match_mp_tac
  \\ rw[MAX_DEF] \\ metis_tac[]
QED

Theorem enc_secs_again_encd0:
   ∀pos labs ffis enc ls res ok.
    enc_secs_again pos labs ffis enc ls = (res,ok) ∧
    all_encd0 enc ls ⇒
    all_encd0 enc res
Proof
  ho_match_mp_tac enc_secs_again_ind
  \\ rw[enc_secs_again_def] \\ rw[]
  \\ pairarg_tac \\ fs[]
  \\ pairarg_tac \\ fs[]
  \\ fs[] \\ rw[]
  \\ match_mp_tac enc_lines_again_encd0
  \\ asm_exists_tac \\ fs[]
QED

Theorem lines_upd_lab_len_encd0:
   ∀pos ls acc.
    EVERY (line_encd0 enc) ls ∧
    EVERY (line_encd0 enc) acc ⇒
    EVERY (line_encd0 enc) (FST (lines_upd_lab_len pos ls acc))
Proof
  recInduct lines_upd_lab_len_ind
  \\ rw[lines_upd_lab_len_def]
  \\ fs[EVERY_REVERSE,line_encd0_def]
QED

Theorem upd_lab_len_encd0:
   ∀pos ss. all_encd0 enc ss ⇒ all_encd0 enc (upd_lab_len pos ss)
Proof
  recInduct upd_lab_len_ind
  \\ rw[upd_lab_len_def] \\ fs[]
  \\ rw[UNCURRY]
  >- (
    match_mp_tac lines_upd_lab_len_encd0
    \\ fs[])
  \\ first_x_assum match_mp_tac
  \\ metis_tac[PAIR]
QED

(* invariant: annotated lengths are not too small *)
(* this is a consequence of encd (below) and not treated separately much *)

Definition line_length_leq_def[simp]:
  (line_length_leq (LabAsm _ _ bytes l) ⇔
    LENGTH bytes ≤ l) ∧
  (line_length_leq (Asm _ bytes l) ⇔
    LENGTH bytes ≤ l) ∧
  (line_length_leq _ ⇔ T)
End

Definition sec_length_leq_def[simp]:
  sec_length_leq (Section _ ls _) = EVERY line_length_leq ls
End

Overload all_length_leq = ``λl. EVERY sec_length_leq l``

(* invariant: label annotated lengths are 0 or 1 *)

Definition label_one_def[simp]:
  (label_one (Label _ _ n) ⇔ n ≤ 1) ∧
  (label_one _ ⇔ T)
End

Definition sec_label_one_def[simp]:
  sec_label_one (Section _ ls _) = EVERY label_one ls
End

(* establishing label_one *)

Theorem lines_upd_lab_len_label_one:
   ∀pos ls acc.
    EVERY label_one acc ⇒
    EVERY label_one (FST (lines_upd_lab_len pos ls acc))
Proof
  recInduct lines_upd_lab_len_ind
  \\ rw[lines_upd_lab_len_def] \\ fs[EVERY_REVERSE]
QED

Theorem upd_lab_len_label_one:
   ∀pos ss. EVERY sec_label_one (upd_lab_len pos ss)
Proof
  ho_match_mp_tac upd_lab_len_ind
  \\ rw[upd_lab_len_def]
  \\ pairarg_tac \\ fs[]
  \\ metis_tac[lines_upd_lab_len_label_one,FST,EVERY_DEF]
QED

(* label_one preservation *)

Theorem enc_lines_again_simp_label_one:
   ∀labs ffis pos enc ls res ok.
    enc_lines_again_simp labs ffis pos enc ls = (res,ok) ∧
    EVERY label_one ls ⇒
    EVERY label_one res
Proof
  recInduct enc_lines_again_simp_ind
  \\ rw[enc_lines_again_simp_def] \\ fs[]
  \\ pairarg_tac \\ fs[] \\ rveq \\ fs[]
QED

Theorem enc_secs_again_label_one:
   ∀pos labs ffis enc lines res ok.
    enc_secs_again pos labs ffis enc lines = (res,ok) ∧
    EVERY sec_label_one lines ⇒
    EVERY sec_label_one res
Proof
  recInduct enc_secs_again_ind
  \\ rw[enc_secs_again_def] \\ fs[]
  \\ rpt(pairarg_tac \\ fs[])
  \\ rveq \\ fs[]
  \\ match_mp_tac enc_lines_again_simp_label_one
  \\ qspecl_then[`labs`,`ffis`,`pos`,`enc`,`lines`,`[]`,`T`]mp_tac enc_lines_again_simp_EQ
  \\ simp[] \\ pairarg_tac \\ rw[]
  \\ metis_tac[]
QED

(* simple consequences of label_one *)

Theorem line_length_pad_section1:
   ∀nop ls acc.
   LENGTH nop = 1 ∧
   EVERY label_one ls ∧
   EVERY line_length_leq ls ∧
   ¬EVERY is_Label acc ∧
   SUM (MAP line_length acc) = SUM (MAP line_len acc)
   ⇒
   SUM (MAP line_length (pad_section nop ls acc)) =
   SUM (MAP line_len ls) + SUM (MAP line_len acc)
Proof
  recInduct pad_section_ind
  \\ rw[pad_section_def]
  \\ fs[MAP_REVERSE,SUM_REVERSE,line_length_def,LENGTH_pad_bytes]
  \\ fs[line_length_add_nop1,line_len_add_nop1]
QED

Theorem line_len_pad_section1:
   ∀nop xs aux.
   LENGTH nop = 1 ∧
   EVERY label_one xs ∧
   ¬EVERY is_Label aux
   ⇒
   SUM (MAP line_len (pad_section nop xs aux)) =
   SUM (MAP line_len xs) + SUM (MAP line_len aux)
Proof
  recInduct pad_section_ind
  \\ rw[pad_section_def,MAP_REVERSE,SUM_REVERSE,line_len_add_nop1]
QED

(* invariant: lines are encoded and annotated lengths are correct *)

Definition line_encd_def:
  (line_encd enc labs ffis pos (Asm b bytes len) ⇔
    enc (compile_shmem b) = bytes ∧ len = LENGTH bytes) ∧
  (line_encd enc labs ffis pos (LabAsm Halt _ bytes len) ⇔
    enc (Jump (-& (pos + ffi_offset))) = bytes ∧
    LENGTH bytes ≤ len) ∧
  (line_encd enc labs ffis pos (LabAsm Install _ bytes len) ⇔
    enc (Jump (-& (pos + 2 * ffi_offset))) = bytes ∧
    LENGTH bytes ≤ len) ∧
  (line_encd enc labs ffis pos (LabAsm Malloc _ bytes len) ⇔
    enc (Jump (-& (pos + 3 * ffi_offset))) = bytes ∧
    LENGTH bytes ≤ len) ∧
  (line_encd enc labs ffis pos (LabAsm Free _ bytes len) ⇔
    enc (Jump (-& (pos + 4 * ffi_offset))) = bytes ∧
    LENGTH bytes ≤ len) ∧
  (line_encd enc labs ffis pos (LabAsm (CallFFI s) _ bytes len) ⇔
    enc (Jump (-& (pos + (get_ffi_index ffis (ExtCall s) + 5) * ffi_offset))) = bytes ∧
    LENGTH bytes ≤ len) ∧
  (line_encd enc labs ffis pos (LabAsm (Jump l) _ bytes len) ⇔
    enc (Jump (&(find_pos l labs) - &pos)) = bytes ∧
    LENGTH bytes ≤ len) ∧
  (line_encd enc labs ffis pos (LabAsm (JumpCmp a b c l) _ bytes len) ⇔
    enc (JumpCmp a b c (&(find_pos l labs) - &pos)) = bytes ∧
    LENGTH bytes ≤ len) ∧
  (line_encd enc labs ffis pos (LabAsm (LocValue k l) _ bytes len) ⇔
    enc (Loc k (&(find_pos l labs) - &pos)) = bytes ∧
    LENGTH bytes ≤ len) ∧
  (line_encd enc labs ffis pos (LabAsm (Call l) _ bytes len) ⇔
    enc (Call (&(find_pos l labs) - &pos)) = bytes ∧
    LENGTH bytes ≤ len) ∧
  (line_encd enc labs ffis pos _ ⇔ T)
End

val line_encd_ind = theorem"line_encd_ind";

Definition lines_encd_def:
  (lines_encd enc labs ffis pos [] ⇔ T) ∧
  (lines_encd enc labs ffis pos (l::ls) ⇔
   line_encd enc labs ffis pos l ∧
   lines_encd enc labs ffis (pos+line_len l) ls)
End

Definition all_encd_def:
  (all_encd enc labs ffis pos [] ⇔ T) ∧
  (all_encd enc labs ffis pos (Section k ls md::ss) ⇔
   lines_encd enc labs ffis pos ls ∧
   all_encd enc labs ffis (pos + SUM (MAP line_len ls)) ss)
End

(* length_leq follows from encd *)

Theorem line_encd_length_leq:
   ∀enc labs ffis pos l. line_encd enc labs ffis pos l ⇒ line_length_leq l
Proof
  recInduct line_encd_ind \\ rw[line_encd_def,line_length_leq_def]
QED

Theorem lines_encd_length_leq:
   ∀enc labs ffis pos ls. lines_encd enc labs ffis pos ls ⇒ EVERY line_length_leq ls
Proof
  Induct_on`ls` \\ rw[lines_encd_def]
  \\ metis_tac[line_encd_length_leq]
QED

Theorem all_encd_length_leq:
   ∀enc labs ffis pos ls. all_encd enc labs ffis pos ls ⇒ all_length_leq ls
Proof
  Induct_on`ls` \\ simp[]
  \\ Cases \\ simp[all_encd_def]
  \\ metis_tac[lines_encd_length_leq]
QED

(* establishing encd *)

Theorem enc_lines_again_simp_encd:
   ∀labs ffis pos enc lines res.
    enc_lines_again_simp labs ffis pos enc lines = (res,T) ∧
    EVERY label_one lines ∧
    EVERY (line_encd0 enc) lines
    ⇒
    lines_encd enc labs ffis pos res
Proof
  ho_match_mp_tac enc_lines_again_simp_ind
  \\ rw[enc_lines_again_simp_def]
  \\ fs[lines_encd_def]
  \\ pairarg_tac \\ fs[]
  \\ rveq \\ simp[lines_encd_def]
  \\ fs[line_encd0_def,line_encd_def,line_length_def]
  \\ TRY (
    qmatch_assum_abbrev_tac`MAX l1 l = l`
    \\ `l1 ≤ l` by fs[MAX_DEF])
  \\ Cases_on`a` \\ fs[line_encd_def,get_jump_offset_def,lab_inst_def,get_label_def]
QED

Theorem enc_secs_again_encd:
   ∀pos labs ffis enc ls res.
    enc_secs_again pos labs ffis enc ls = (res,T) ∧
    EVERY sec_label_one ls ∧
    EVERY (sec_encd0 enc) ls
    ⇒
    all_encd enc labs ffis pos res
Proof
  recInduct enc_secs_again_ind
  \\ rw[enc_secs_again_def]
  \\ fs[all_encd_def]
  \\ rpt(pairarg_tac \\ fs[])
  \\ rveq \\ fs[all_encd_def]
  \\ qspecl_then[`labs`,`ffis`,`pos`,`enc`,`lines`,`[]`,`T`]mp_tac enc_lines_again_simp_EQ
  \\ simp[] \\ pairarg_tac \\ fs[] \\ strip_tac \\ rveq
  \\ fs[sec_length_sum_line_len]
  \\ imp_res_tac enc_lines_again_simp_len \\ fs[]
  \\ imp_res_tac enc_lines_again_simp_encd
QED

(* invariant: annotated lengths are correct *)

Definition line_length_ok_def:
  line_length_ok l ⇔ LENGTH (line_bytes l) = line_len l
End

Definition sec_length_ok_def:
  sec_length_ok (Section _ ls _) = EVERY line_length_ok ls
End

(* simple consequences of length_ok *)

Theorem sec_length_sum_line_length:
   ∀ls n.
    EVERY line_length_ok ls ⇒
    (sec_length ls n = SUM (MAP line_length ls) + n)
Proof
  ho_match_mp_tac sec_length_ind
  \\ rw[sec_length_def,line_length_def]
  \\ fs[line_length_ok_def,line_bytes_def,line_length_def]
QED

(* invariant: all labels annotated with length 0 *)

Definition label_zero_def[simp]:
  (label_zero (Label _ _ n) ⇔ n = 0) ∧
  (label_zero _ ⇔ T)
End

Definition sec_label_zero_def:
  sec_label_zero (Section _ ls _) = EVERY label_zero ls
End

(* label_zero preservation *)

Theorem EVERY_label_zero_add_nop[local]:
  !xs. EVERY label_zero (add_nop nop xs) = EVERY label_zero xs
Proof
  Induct \\ fs [add_nop_def,EVERY_REVERSE]
  \\ Cases \\ fs [add_nop_def,EVERY_REVERSE]
QED

Theorem EVERY_label_zero_pad_section[simp]:
   ∀nop xs aux.
     EVERY label_zero aux ⇒
     EVERY label_zero (pad_section nop xs aux)
Proof
  ho_match_mp_tac pad_section_ind
  >> srw_tac[][pad_section_def]
  >> srw_tac[][EVERY_REVERSE]>>
  first_assum match_mp_tac>>fs[EVERY_label_zero_add_nop]
QED

Theorem EVERY_sec_label_zero_pad_code[simp]:
   ∀nop ls. EVERY sec_label_zero (pad_code nop ls)
Proof
  ho_match_mp_tac pad_code_ind
  \\ srw_tac[][pad_code_def] \\ fs []
  \\ srw_tac[][sec_label_zero_def]
  \\ unabbrev_all_tac \\ fs []
  \\ fs [EVERY_REVERSE,EVERY_label_zero_add_nop]
QED

Theorem enc_lines_again_simp_label_zero:
   ∀labs ffis pos enc ls res ok.
    enc_lines_again_simp labs ffis pos enc ls = (res,ok) ∧
    EVERY label_zero ls ⇒
    EVERY label_zero res
Proof
  recInduct enc_lines_again_simp_ind
  \\ rw[enc_lines_again_simp_def] \\ fs[]
  \\ pairarg_tac \\ fs[] \\ rveq \\ fs[]
QED

Theorem enc_secs_again_label_zero:
   ∀pos labs ffis enc lines res ok.
    enc_secs_again pos labs ffis enc lines = (res,ok) ∧
    EVERY sec_label_zero lines ⇒
    EVERY sec_label_zero res
Proof
  recInduct enc_secs_again_ind
  \\ rw[enc_secs_again_def] \\ fs[]
  \\ rpt(pairarg_tac \\ fs[])
  \\ rveq \\ fs[sec_label_zero_def]
  \\ match_mp_tac enc_lines_again_simp_label_zero
  \\ qspecl_then[`labs`,`ffis`,`pos`,`enc`,`lines`,`[]`,`T`]mp_tac enc_lines_again_simp_EQ
  \\ simp[] \\ pairarg_tac \\ rw[]
  \\ metis_tac[]
QED

Theorem lines_upd_lab_len_encd0_label_zero:
   ∀pos lines aux.
    enc_ok c ∧ enc = c.encode ∧ c.code_alignment ≠ 0 ∧
    EVERY (line_encd0 enc) lines ∧ EVEN pos ∧
    EVERY label_zero aux ⇒
    EVERY label_zero (FST (lines_upd_lab_len pos lines aux))
Proof
  recInduct lines_upd_lab_len_ind
  \\ rw[lines_upd_lab_len_def,EVERY_REVERSE]
  \\ first_x_assum match_mp_tac
  \\ fs[EVEN_ADD,line_encd0_def]
  \\ fs[enc_ok_def]
  \\ rfs[GSYM bitTheory.MOD_2EXP_def]
  \\ metis_tac[MOD_2EXP_0_EVEN,NOT_ZERO_LT_ZERO]
QED

Theorem EVEN_sec_length_lines_upd_lab_len:
   ∀pos lines acc.
    (if NULL lines then
     EVEN pos ∧ EVEN (SUM (MAP line_len acc))
    else is_Label (LAST lines) ∧
         EVEN (pos + (SUM (MAP line_len acc))))
    ⇒
    EVEN (SUM (MAP line_len (FST (lines_upd_lab_len pos lines acc))))
Proof
  recInduct lines_upd_lab_len_ind
  \\ rw[lines_upd_lab_len_def,MAP_REVERSE,SUM_REVERSE]
  \\ Cases_on`xs` \\ fs[]
  \\ first_x_assum match_mp_tac
  \\ fs[EVEN_ADD,EVEN_MULT]
QED

Theorem upd_lab_len_encd0_label_zero:
   ∀pos code.
    enc_ok c ∧ enc = c.encode ∧ c.code_alignment ≠ 0 ∧
    all_encd0 enc code ∧ EVEN pos ∧ EVERY sec_ends_with_label code ⇒
    EVERY sec_label_zero (upd_lab_len pos code)
Proof
  recInduct upd_lab_len_ind
  \\ rw[upd_lab_len_def,sec_label_zero_def]
  \\ pairarg_tac \\ fs[]
  \\ fs[sec_label_zero_def]
  \\ conj_tac
  >- (
    qspecl_then[`c.encode`,`pos`,`lines`,`[]`]mp_tac (Q.GEN`enc` lines_upd_lab_len_encd0_label_zero)
    \\ simp[] )
  \\ first_x_assum match_mp_tac \\ fs[]
  \\ qspecl_then[`pos`,`lines`,`[]`]mp_tac  SND_lines_upd_lab_len
  \\ qspecl_then[`pos`,`lines`,`[]`]mp_tac  EVEN_sec_length_lines_upd_lab_len
  \\ fs[sec_ends_with_label_def,EVEN_ADD]
QED

(* simple consequences of label_zero *)

Theorem sec_pos_val_0:
   ∀pos lines. ¬EVERY is_Label lines ∧ EVERY label_zero lines ⇒ sec_pos_val 0 pos lines = SOME pos
Proof
  Induct_on`lines` \\ rw[sec_pos_val_def]
  \\ Cases_on`h` \\ fs[line_length_def]
QED

Theorem line_len_pad_section0:
   ∀nop ls aux.
   EVERY label_zero ls ⇒
   SUM (MAP line_len (pad_section nop ls aux)) =
   SUM (MAP line_len ls) + SUM (MAP line_len aux)
Proof
  recInduct pad_section_ind
  \\ rw[pad_section_def,MAP_REVERSE,SUM_REVERSE]
QED

Theorem sec_label_zero_pos_val_0:
    ∀xs pos.
  EVERY sec_label_zero xs ⇒
  pos_val 0 pos xs = pos
Proof
  Induct_on`xs`>>srw_tac[][pos_val_def]>>full_simp_tac(srw_ss())[]
  >> Cases_on`h`>>srw_tac[][pos_val_def]
  >> Induct_on`l`
  >> srw_tac[][pos_val_def]
  >> full_simp_tac(srw_ss())[sec_label_zero_def]
  >> Cases_on`h`>>full_simp_tac(srw_ss())[]
  >> srw_tac[][line_length_def]
QED

Theorem all_enc_ok_imp_sec_label_zero:
    !conf labs ffis n code.
  all_enc_ok conf labs ffis n code ⇒
  EVERY sec_label_zero code
Proof
  ho_match_mp_tac all_enc_ok_ind>>
  rw[]>>fs[sec_label_zero_def,all_enc_ok_def]>>
  Cases_on`y`>>fs[line_ok_def]
QED

(* invariant: lines aligned *)

Definition line_aligned_def:
  line_aligned m l ⇔
    line_len l MOD m = 0 ∧
    line_length l MOD m = 0
End

Definition sec_aligned_def[simp]:
  sec_aligned noplen (Section _ ls _) = EVERY (line_aligned noplen) ls
End

(* establishing aligned *)

Theorem all_encd0_aligned:
   ∀c enc code.
   enc_ok c ∧ enc = c.encode ∧
   all_encd0 enc code ∧
   EVERY sec_label_zero code ⇒
   EVERY (sec_aligned (LENGTH (enc (Inst Skip)))) code
Proof
  ntac 2 gen_tac
  \\ Induct \\ simp[]
  \\ Cases \\ simp[sec_label_zero_def]
  \\ strip_tac \\ fs[]
  \\ Induct_on`l` \\ fs[]
  \\ Cases
  \\ fs[line_encd0_def,line_aligned_def,line_length_def,enc_ok_def]
  \\ strip_tac \\ rfs[] \\ rveq \\ fs[] \\ rw[]
  \\ match_mp_tac ZERO_MOD
  \\ simp[]
  \\ metis_tac[bitTheory.ZERO_LT_TWOEXP]
QED

(* aligned preservation *)

Theorem enc_lines_again_simp_aligned:
   ∀labs ffis pos enc ls res ok.
    (∀a. LENGTH (enc a) MOD len = 0) ∧
    enc_lines_again_simp labs ffis pos enc ls = (res,ok) ∧
    EVERY (line_aligned len) ls ⇒
    EVERY (line_aligned len) res
Proof
  recInduct enc_lines_again_simp_ind
  \\ rw[enc_lines_again_simp_def] \\ fs[]
  \\ pairarg_tac \\ fs[] \\ rveq \\ fs[]
  \\ fs[line_aligned_def,line_length_def,MAX_DEF]
  \\ IF_CASES_TAC \\ fs[]
QED

Theorem enc_secs_again_aligned:
   ∀pos labs ffis enc lines res ok.
    (∀a. LENGTH (enc a) MOD len = 0) ∧
    enc_secs_again pos labs ffis enc lines = (res,ok) ∧
    EVERY (sec_aligned len) lines ⇒
    EVERY (sec_aligned len) res
Proof
  recInduct enc_secs_again_ind
  \\ rw[enc_secs_again_def] \\ fs[]
  \\ rpt(pairarg_tac \\ fs[])
  \\ rveq \\ fs[]
  \\ match_mp_tac enc_lines_again_simp_aligned
  \\ qspecl_then[`labs`,`ffis`,`pos`,`enc`,`lines`,`[]`,`T`]mp_tac enc_lines_again_simp_EQ
  \\ simp[] \\ pairarg_tac \\ rw[]
  \\ metis_tac[]
QED

(* invariant: all initial labels have annotated length 0 *)

Definition label_prefix_zero_def:
  label_prefix_zero ls ⇔
     (∀n. n < LENGTH ls ∧ (∀m. m ≤ n ⇒ is_Label (EL m ls)) ⇒
        ∀m. m ≤ n ⇒ line_len (EL m ls) = 0)
End

Definition sec_label_prefix_zero_def[simp]:
  sec_label_prefix_zero (Section k ls _) ⇔ label_prefix_zero ls
End

Theorem label_prefix_zero_cons:
   (label_prefix_zero (Label l1 l2 len::ls) ⇔ ((len = 0) ∧ label_prefix_zero ls)) ∧
   (label_prefix_zero (Asm a b c::ls) ⇔ T) ∧
   (label_prefix_zero (LabAsm d e f g::ls) ⇔ T)
Proof
  rw[label_prefix_zero_def]
  \\ TRY (
    Cases_on`n` \\ fs[]
    \\ first_x_assum(qspec_then`0`mp_tac)
    \\ simp[] \\ NO_TAC)
  \\ rw[EQ_IMP_THM]
  >- ( first_x_assum(qspec_then`0`mp_tac) \\ simp[] )
  >- (
    last_x_assum(qspec_then`SUC m`mp_tac) \\ simp[]
    \\ impl_tac >- (Cases \\ simp[])
    \\ disch_then(qspec_then`SUC m`mp_tac) \\ simp[] )
  \\ Cases_on`m` \\ fs[]
  \\ Cases_on`n` \\ fs[]
  \\ first_x_assum(match_mp_tac o MP_CANON)
  \\ first_assum(part_match_exists_tac (last o strip_conj) o concl)
  \\ simp[]
  \\ qx_gen_tac`z` \\ strip_tac
  \\ first_x_assum(qspec_then`SUC z`mp_tac)
  \\ simp[]
QED

(* establishing label_prefix_zero *)

Theorem label_prefix_zero_append_suff:
   ∀l1 l2.
   label_prefix_zero l1 ∧ label_prefix_zero l2 ⇒
   label_prefix_zero (l1 ++ l2)
Proof
  Induct
  >- simp[label_prefix_zero_def]
  \\ Cases \\ simp[label_prefix_zero_cons]
QED

Theorem label_prefix_zero_append_suff2:
   ∀l1 l2.
   label_prefix_zero l1 ∧ EXISTS ($~ o is_Label) l1 ⇒
   label_prefix_zero (l1 ++ l2)
Proof
  Induct
  >- simp[label_prefix_zero_def]
  \\ Cases \\ simp[label_prefix_zero_cons]
QED

Theorem lines_upd_lab_len_label_prefix_zero:
   ∀pos ls acc.
    (EVERY is_Label acc ⇒ EVEN pos) ∧ label_prefix_zero (REVERSE acc) ⇒
    label_prefix_zero (FST (lines_upd_lab_len pos ls acc))
Proof
  recInduct lines_upd_lab_len_ind
  \\ rw[lines_upd_lab_len_def]
  \\ first_x_assum match_mp_tac \\ fs[EVEN_ADD]
  \\ TRY (
    match_mp_tac label_prefix_zero_append_suff \\ fs[]
    \\ fs[label_prefix_zero_def] \\ NO_TAC)
  \\ match_mp_tac label_prefix_zero_append_suff2
  \\ simp[EXISTS_REVERSE]
QED

Theorem upd_lab_len_label_prefix_zero:
   ∀pos ss.
    EVEN pos ∧ EVERY sec_ends_with_label ss ⇒
    EVERY sec_label_prefix_zero (upd_lab_len pos ss)
Proof
  recInduct upd_lab_len_ind
  \\ rw[upd_lab_len_def]
  \\ pairarg_tac \\ fs[]
  \\ conj_tac
  >- (
    `label_prefix_zero (REVERSE [])` by simp[label_prefix_zero_def]
    \\ metis_tac[lines_upd_lab_len_label_prefix_zero,FST])
  \\ first_x_assum match_mp_tac
  \\ qspecl_then[`pos`,`lines`,`[]`]mp_tac SND_lines_upd_lab_len
  \\ simp[EVEN_ADD]
  \\ qspecl_then[`pos`,`lines`,`[]`]mp_tac EVEN_sec_length_lines_upd_lab_len
  \\ fs[sec_ends_with_label_def]
QED

(* label_prefix_zero preservation *)

Theorem enc_lines_again_simp_label_prefix_zero:
   ∀labs ffis pos enc ls res ok.
    enc_lines_again_simp labs ffis pos enc ls = (res,ok) ∧
    label_prefix_zero ls ⇒
    label_prefix_zero res
Proof
  recInduct enc_lines_again_simp_ind
  \\ rw[enc_lines_again_simp_def]
  \\ rpt(pairarg_tac \\ fs[]) \\ fs[]
  \\ rveq \\ fs[label_prefix_zero_cons]
QED

Theorem enc_secs_again_label_prefix_zero:
   ∀pos labs ffis enc lines res ok.
    enc_secs_again pos labs ffis enc lines = (res,ok) ∧
    EVERY sec_label_prefix_zero lines ⇒
    EVERY sec_label_prefix_zero res
Proof
  recInduct enc_secs_again_ind
  \\ rw[enc_secs_again_def] \\ fs[]
  \\ rpt(pairarg_tac \\ fs[]) \\ rveq \\ fs[]
  \\ match_mp_tac enc_lines_again_simp_label_prefix_zero
  \\ qspecl_then[`labs`,`ffis`,`pos`,`enc`,`lines`,`[]`,`T`]mp_tac enc_lines_again_simp_EQ
  \\ simp[] \\ pairarg_tac \\ rw[]
  \\ metis_tac[]
QED

(* simple consequences of label_prefix_zero *)

Theorem line_length_pad_section:
   ∀nop ls acc.
   LENGTH nop = 1 ∧
   EVERY label_one ls ∧
   EVERY line_length_leq ls ∧
   SUM (MAP line_length acc) = SUM (MAP line_len acc) ∧
   EVERY is_Label acc ∧ label_prefix_zero ls
   ⇒
   SUM (MAP line_length (pad_section nop ls acc)) =
   SUM (MAP line_len ls) + SUM (MAP line_len acc)
Proof
  recInduct pad_section_ind
  \\ rw[pad_section_def]
  \\ fs[MAP_REVERSE,SUM_REVERSE,line_length_def,LENGTH_pad_bytes,label_prefix_zero_cons]
  \\ fs[line_length_add_nop,line_len_add_nop]
  \\ qmatch_goalsub_abbrev_tac`pad_section nop xs acc'`
  \\ qspecl_then[`nop`,`xs`,`acc'`]mp_tac line_length_pad_section1
  \\ simp[Abbr`acc'`,line_length_def,LENGTH_pad_bytes]
QED

Theorem label_zero_line_length_pad_section:
   ∀nop ls acc.
   0 < LENGTH nop ∧
   EVERY label_zero ls ∧
   MAP line_length acc = MAP line_len acc ∧
   EVERY line_length_leq ls
   ⇒
   MAP line_length (pad_section nop ls acc) =
   MAP line_len (REVERSE acc ++ ls)
Proof
  recInduct pad_section_ind
  \\ rw[pad_section_def,line_length_def,MAP_REVERSE]
  \\ fs[pad_section_def]
  \\ fs[LENGTH_pad_bytes]
QED

(* invariant: lines encd with nops *)

Definition line_enc_with_nop_def:
  (line_enc_with_nop enc labs ffis pos (Asm b bytes len) ⇔
    enc_with_nop enc (compile_shmem b) bytes ∧ LENGTH bytes = len) ∧
  (line_enc_with_nop enc labs ffis pos (LabAsm Halt _ bytes len) ⇔
    enc_with_nop enc (Jump (-& (pos + ffi_offset))) bytes ∧
    LENGTH bytes = len) ∧
  (line_enc_with_nop enc labs ffis pos (LabAsm Install _ bytes len) ⇔
    enc_with_nop enc (Jump (-& (pos + 2 * ffi_offset))) bytes ∧
    LENGTH bytes = len) ∧
  (line_enc_with_nop enc labs ffis pos (LabAsm Malloc _ bytes len) ⇔
    enc_with_nop enc (Jump (-& (pos + 3 * ffi_offset))) bytes ∧
    LENGTH bytes = len) ∧
  (line_enc_with_nop enc labs ffis pos (LabAsm Free _ bytes len) ⇔
    enc_with_nop enc (Jump (-& (pos + 4 * ffi_offset))) bytes ∧
    LENGTH bytes = len) ∧
  (line_enc_with_nop enc labs ffis pos (LabAsm (CallFFI s) _ bytes len) ⇔
    enc_with_nop enc (Jump (-& (pos + (get_ffi_index ffis (ExtCall s) + 5) * ffi_offset))) bytes ∧
    LENGTH bytes = len) ∧
  (line_enc_with_nop enc labs ffis pos (LabAsm (Jump l) _ bytes len) ⇔
    enc_with_nop enc (Jump (&(find_pos l labs) - &pos)) bytes ∧
    LENGTH bytes = len) ∧
  (line_enc_with_nop enc labs ffis pos (LabAsm (JumpCmp a b c l) _ bytes len) ⇔
    enc_with_nop enc (JumpCmp a b c (&(find_pos l labs) - &pos)) bytes ∧
    LENGTH bytes = len) ∧
  (line_enc_with_nop enc labs ffis pos (LabAsm (LocValue k l) _ bytes len) ⇔
    enc_with_nop enc (Loc k (&(find_pos l labs) - &pos)) bytes ∧
    LENGTH bytes = len) ∧
  (line_enc_with_nop enc labs ffis pos (LabAsm _ _ bytes len) ⇔ LENGTH bytes = len) ∧
  (line_enc_with_nop enc labs ffis pos (Label _ _ len) ⇔ len = 0)
End

val line_enc_with_nop_ind = theorem"line_enc_with_nop_ind";

Definition lines_enc_with_nop_def:
  (lines_enc_with_nop enc labs ffis pos [] ⇔ T) ∧
  (lines_enc_with_nop enc labs ffis pos (l::ls) ⇔
   line_enc_with_nop enc labs ffis pos l ∧
   lines_enc_with_nop enc labs ffis (pos+line_length l) ls)
End

Theorem lines_enc_with_nop_append:
   ∀enc labs ffis pos l1 l2.
   lines_enc_with_nop enc labs ffis pos (l1 ++ l2) ⇔
   lines_enc_with_nop enc labs ffis pos l1 ∧
   lines_enc_with_nop enc labs ffis (pos + SUM (MAP line_length l1)) l2
Proof
  Induct_on`l1` \\ rw[lines_enc_with_nop_def,EQ_IMP_THM]
QED

Definition all_enc_with_nop_def:
  (all_enc_with_nop enc labs ffis pos [] ⇔ T) ∧
  (all_enc_with_nop enc labs ffis pos (Section k [] md::xs) ⇔
   all_enc_with_nop enc labs ffis pos xs) ∧
  (all_enc_with_nop enc labs ffis pos (Section k (y::ys) md::xs) ⇔
   line_enc_with_nop enc labs ffis pos y ∧
   all_enc_with_nop enc labs ffis (pos + line_length y) (Section k ys md::xs))
End

val all_enc_with_nop_ind = theorem"all_enc_with_nop_ind";

Theorem all_enc_with_nop_alt:
   (all_enc_with_nop enc labs ffis pos [] ⇔ T) ∧
   (all_enc_with_nop enc labs ffis pos (Section k ls md::ss) ⇔
    lines_enc_with_nop enc labs ffis pos ls ∧
    all_enc_with_nop enc labs ffis (pos + SUM (MAP line_length ls)) ss)
Proof
  rw[all_enc_with_nop_def]
  \\ map_every qid_spec_tac[`pos`,`ls`]
  \\ Induct \\ rw[all_enc_with_nop_def,lines_enc_with_nop_def]
  \\ rw[EQ_IMP_THM]
QED

(* enc_with_nop implies length_ok *)

Theorem line_enc_with_nop_length_ok:
   ∀enc labs ffis pos line.
    line_enc_with_nop enc labs ffis pos line ⇒ line_length_ok line
Proof
  recInduct line_enc_with_nop_ind
  \\ rw[line_enc_with_nop_def,line_length_ok_def,line_length_def,line_bytes_def]
QED

Theorem lines_enc_with_nop_length_ok:
   ∀enc labs ffis pos ls. lines_enc_with_nop enc labs ffis pos ls ⇒ EVERY line_length_ok ls
Proof
  Induct_on`ls` \\ simp[lines_enc_with_nop_def]
  \\ Cases \\ simp[line_length_ok_def,line_bytes_def,line_enc_with_nop_def,line_length_def]
  \\ rw[]
  \\ TRY(first_x_assum match_mp_tac \\ metis_tac[])
  \\ Cases_on`a` \\ fs[line_enc_with_nop_def]
QED

(* enc_with_nop implies label_zero *)

Theorem line_enc_with_nop_label_zero:
   ∀enc labs ffis pos line.
    line_enc_with_nop enc labs ffis pos line ⇒ label_zero line
Proof
  recInduct line_enc_with_nop_ind
  \\ rw[line_enc_with_nop_def]
QED

Theorem lines_enc_with_nop_label_zero:
   ∀enc labs ffis pos lines.
     lines_enc_with_nop enc labs ffis pos lines ⇒ EVERY label_zero lines
Proof
  Induct_on`lines`
  \\ rw[lines_enc_with_nop_def]
  \\ metis_tac[line_enc_with_nop_label_zero]
QED

Theorem all_enc_with_nop_label_zero:
   ∀enc labs ffis pos ls.
    all_enc_with_nop enc labs ffis pos ls ⇒
    EVERY sec_label_zero ls
Proof
  recInduct all_enc_with_nop_ind
  \\ rw[all_enc_with_nop_def,sec_label_zero_def]
  \\ metis_tac[line_enc_with_nop_label_zero]
QED

(* line_ok implies enc_with_nop *)

Theorem line_ok_line_enc_with_nop:
   ∀c labs ffis pos line.
    line_ok c labs ffis pos line ⇒
    line_enc_with_nop c.encode labs ffis pos line
Proof
  recInduct line_ok_ind
  \\ rw[line_ok_def,line_enc_with_nop_def,get_label_def,lab_inst_def]
  \\ fs(bool_case_eq_thms) \\ imp_res_tac lab_lookup_IMP
  \\ rw[line_ok_def,line_enc_with_nop_def,get_label_def,lab_inst_def]
QED

Theorem lines_ok_lines_enc_with_nop:
   ∀c labs ffis pos lines.
    lines_ok c labs ffis pos lines ⇒
    lines_enc_with_nop c.encode labs ffis pos lines
Proof
  Induct_on`lines` \\ rw[lines_ok_def,lines_enc_with_nop_def]
  \\ metis_tac[line_ok_line_enc_with_nop]
QED

(* establishing enc_with_nop *)

Theorem enc_with_nop_pad_bytes_length:
   enc_with_nop enc x (pad_bytes (enc x) (LENGTH (enc x)) (enc (Inst Skip)))
Proof
  rw[enc_with_nop_thm,pad_bytes_def]
  \\ qexists_tac`0` \\ simp[REPLICATE]
QED

Theorem enc_with_nop_pad_bytes:
   nop = enc (Inst Skip) ∧ LENGTH (enc x) ≤ len ∧
   LENGTH (enc x) MOD (LENGTH nop) = 0 ∧
   len MOD (LENGTH nop) = 0 ∧
   0 < LENGTH nop
   ⇒ enc_with_nop enc x (pad_bytes (enc x) len nop)
Proof
  rw[enc_with_nop_thm,pad_bytes_def]
  >- (qexists_tac`0` \\ simp[REPLICATE])
  \\ simp[TAKE_APPEND2]
  \\ drule (GEN_ALL MOD_EQ_0_DIVISOR)
  \\ disch_then (drule o #1 o EQ_IMP_RULE o SPEC_ALL)
  \\ qpat_x_assum`LENGTH _ MOD _ = _`assume_tac
  \\ drule (GEN_ALL MOD_EQ_0_DIVISOR)
  \\ disch_then (drule o #1 o EQ_IMP_RULE o SPEC_ALL)
  \\ rw[] \\ rw[] \\ fs[]
  \\ fs[NOT_LESS_EQUAL]
  \\ fs[GSYM RIGHT_SUB_DISTRIB]
  \\ qmatch_goalsub_rename_tac`a:num - b`
  \\ qexists_tac`a-b`
  \\ once_rewrite_tac[MULT_COMM]
  \\ match_mp_tac TAKE_FLAT_REPLICATE_LEQ \\ simp[]
  \\ match_mp_tac LESS_EQ_TRANS
  \\ qexists_tac`a * LENGTH (enc (Inst Skip))`
  \\ simp[]
QED

Theorem lines_enc_with_nop_add_nop:
   ∀enc labs ffis pos ls.
    LENGTH (enc (Inst Skip)) = 1 ∧
    lines_enc_with_nop enc labs ffis pos (REVERSE ls) ⇒
    lines_enc_with_nop enc labs ffis pos
      (REVERSE (add_nop (enc (Inst Skip)) ls))
Proof
  Induct_on`ls`
  \\ rw[lines_enc_with_nop_def,add_nop_def]
  \\ simp[add_nop_append,REVERSE_APPEND,lines_enc_with_nop_append,lines_enc_with_nop_def]
  \\ Cases_on`h`\\fs[add_nop_def,line_enc_with_nop_def,EVERY_REVERSE]
  \\ rw[] \\ fs[lines_enc_with_nop_append,REVERSE_APPEND,lines_enc_with_nop_def,line_enc_with_nop_def]
  \\ fs[line_length_def]
  >- (
    fs[enc_with_nop_thm,LENGTH_EQ_NUM_compute]
    \\ qmatch_goalsub_rename_tac`REPLICATE z`
    \\ qexists_tac`SUC z`
    \\ rewrite_tac[REPLICATE_GENLIST]
    \\ simp[GENLIST,SNOC_APPEND] )
  \\ Cases_on`a` \\ fs[line_enc_with_nop_def]
  \\ fs[enc_with_nop_thm,LENGTH_EQ_NUM_compute]
  \\ qmatch_goalsub_rename_tac`REPLICATE z`
  \\ qexists_tac`SUC z`
  \\ rewrite_tac[REPLICATE_GENLIST]
  \\ simp[GENLIST,SNOC_APPEND]
QED

Theorem lines_enc_with_nop_pad_section1:
   ∀nop code aux pos.
    nop = enc (Inst Skip) ∧ LENGTH nop = 1 ∧
    lines_encd enc labs ffis (pos + (SUM (MAP line_len aux))) code ∧
    lines_enc_with_nop enc labs ffis pos (REVERSE aux) ∧
    ¬EVERY is_Label aux ∧
    EVERY label_one code
    ⇒
    lines_enc_with_nop enc labs ffis pos (pad_section nop code aux)
Proof
  recInduct pad_section_ind
  \\ rw[pad_section_def,lines_enc_with_nop_append]
  \\ fs[lines_enc_with_nop_def,line_enc_with_nop_def]
  \\ first_x_assum match_mp_tac
  \\ fs[lines_encd_def]
  \\ fs[line_encd_def]
  \\ fs[line_len_add_nop1,LENGTH_pad_bytes]
  >- (
    `len=1` by simp[] \\ fs[]
    \\ match_mp_tac lines_enc_with_nop_add_nop
    \\ fs[])
  >- (
    rveq
    \\ MATCH_ACCEPT_TAC enc_with_nop_pad_bytes_length )
  >- (
    imp_res_tac lines_enc_with_nop_length_ok
    \\ imp_res_tac sec_length_sum_line_length
    \\ first_x_assum(qspec_then`0`mp_tac)
    \\ rw[sec_length_sum_line_len]
    \\ Cases_on`y` \\ fs[line_encd_def,line_enc_with_nop_def]
    \\ rveq \\ fs[MAP_REVERSE,SUM_REVERSE,LENGTH_pad_bytes]
    \\ qmatch_abbrev_tac`enc_with_nop enc x (pad_bytes (enc x) len nop)`
    \\ match_mp_tac enc_with_nop_pad_bytes \\ fs[])
QED

Theorem lines_enc_with_nop_pad_section01:
   ∀nop code aux pos.
    nop = enc (Inst Skip) ∧ 0 < LENGTH nop ∧
    EVERY (line_aligned (LENGTH nop)) code ∧
    lines_encd enc labs ffis (pos + SUM (MAP line_len aux)) code ∧
    lines_enc_with_nop enc labs ffis pos (REVERSE aux) ∧
    ¬EVERY is_Label aux ∧ EVERY label_zero code ⇒
    lines_enc_with_nop enc labs ffis pos (pad_section nop code aux)
Proof
  recInduct pad_section_ind
  \\ rw[pad_section_def,lines_enc_with_nop_def]
  \\ first_x_assum match_mp_tac
  \\ fs[lines_enc_with_nop_append,lines_enc_with_nop_def,line_enc_with_nop_def]
  \\ fs[lines_encd_def,line_encd_def,LENGTH_pad_bytes]
  \\ rveq
  \\ TRY (MATCH_ACCEPT_TAC enc_with_nop_pad_bytes_length)
  \\ fs[line_aligned_def,line_length_def]
  \\ Cases_on`y`
  \\ fs[lines_encd_def,line_encd_def,LENGTH_pad_bytes,line_enc_with_nop_def]
  \\ rveq
  \\ imp_res_tac lines_enc_with_nop_length_ok
  \\ imp_res_tac sec_length_sum_line_length
  \\ first_x_assum(qspec_then`0`mp_tac)
  \\ rw[sec_length_sum_line_len]
  \\ fs[MAP_REVERSE,SUM_REVERSE]
  \\ match_mp_tac enc_with_nop_pad_bytes \\ fs[]
QED

Theorem lines_enc_with_nop_pad_section0:
   ∀nop code aux pos.
    nop = enc (Inst Skip) ∧ 0 < LENGTH nop ∧
    EVERY (line_aligned (LENGTH nop)) code ∧
    lines_encd enc labs ffis (pos + SUM (MAP line_len aux)) code ∧
    lines_enc_with_nop enc labs ffis pos (REVERSE aux) ∧
    EVERY is_Label aux ∧ EVERY label_zero code ⇒
    lines_enc_with_nop enc labs ffis pos (pad_section nop code aux)
Proof
  recInduct pad_section_ind
  \\ rw[pad_section_def,lines_enc_with_nop_def]
  \\ TRY (
    first_x_assum match_mp_tac
    \\ fs[lines_enc_with_nop_append,lines_enc_with_nop_def,line_enc_with_nop_def,lines_encd_def])
  \\ match_mp_tac lines_enc_with_nop_pad_section01
  \\ fs[lines_enc_with_nop_append,lines_encd_def,
        lines_enc_with_nop_def,line_enc_with_nop_def,line_encd_def]
  \\ rveq \\ fs[LENGTH_pad_bytes]
  \\ TRY (MATCH_ACCEPT_TAC enc_with_nop_pad_bytes_length)
  \\ fs[line_aligned_def,line_length_def]
  \\ Cases_on`y`
  \\ fs[line_enc_with_nop_def,line_encd_def,LENGTH_pad_bytes]
  \\ rveq
  \\ imp_res_tac lines_enc_with_nop_length_ok
  \\ imp_res_tac sec_length_sum_line_length
  \\ first_x_assum(qspec_then`0`mp_tac)
  \\ rw[sec_length_sum_line_len]
  \\ fs[MAP_REVERSE,SUM_REVERSE]
  \\ match_mp_tac enc_with_nop_pad_bytes \\ fs[]
QED

Theorem lines_enc_with_nop_pad_section:
   ∀nop code aux pos.
    nop = enc (Inst Skip) ∧ LENGTH nop = 1 ∧
    lines_encd enc labs ffis (pos + SUM (MAP line_len aux)) code ∧
    lines_enc_with_nop enc labs ffis pos (REVERSE aux) ∧
    EVERY is_Label aux ∧ EVERY label_one code ∧ label_prefix_zero code ⇒
    lines_enc_with_nop enc labs ffis pos (pad_section nop code aux)
Proof
  recInduct pad_section_ind
  \\ rw[pad_section_def,lines_enc_with_nop_append]
  \\ rfs[EVERY_is_Label_add_nop,label_prefix_zero_cons]
  \\ TRY (
    first_x_assum match_mp_tac
    \\ fs[lines_encd_def,line_encd_def,lines_enc_with_nop_def,line_enc_with_nop_def] )
  \\ match_mp_tac lines_enc_with_nop_pad_section1
  \\ simp[lines_enc_with_nop_append]
  \\ TRY (qmatch_goalsub_rename_tac`LabAsm y` \\ Cases_on`y`)
  \\ fs[lines_encd_def,lines_enc_with_nop_def,line_enc_with_nop_def,LENGTH_pad_bytes,line_encd_def]
  \\ rveq \\ TRY (MATCH_ACCEPT_TAC enc_with_nop_pad_bytes_length)
  \\ imp_res_tac lines_enc_with_nop_length_ok
  \\ imp_res_tac sec_length_sum_line_length
  \\ first_x_assum(qspec_then`0`mp_tac)
  \\ rw[sec_length_sum_line_len]
  \\ fs[MAP_REVERSE,SUM_REVERSE]
  \\ match_mp_tac enc_with_nop_pad_bytes \\ fs[]
QED

Theorem all_enc_with_nop_pad_code:
   ∀nop code pos.
   0 < LENGTH nop ∧ nop = enc (Inst Skip) ∧
   (LENGTH nop ≠ 1 ⇒ EVERY (sec_aligned (LENGTH nop)) code ∧ EVERY sec_label_zero code) ∧
   EVERY sec_label_one code ∧
   EVERY sec_length_leq code ∧
   EVERY sec_label_prefix_zero code ∧
   all_encd enc labs ffis pos code ⇒
   all_enc_with_nop enc labs ffis pos (pad_code nop code)
Proof
  recInduct pad_code_ind
  \\ reverse(rw[pad_code_def,all_enc_with_nop_alt,all_encd_def])
  \\ fs[]
  >- (
    first_x_assum match_mp_tac
    \\ fs[sec_label_zero_def]
    \\ Cases_on`LENGTH (enc (Inst Skip)) = 1`
    >- (
      qspecl_then[`enc (Inst Skip)`,`xs`,`[]`]mp_tac line_length_pad_section
      \\ simp[] )
    \\ fs[label_zero_line_length_pad_section])
  \\ Cases_on`LENGTH (enc (Inst Skip)) = 1`
  >- (
    match_mp_tac lines_enc_with_nop_pad_section
    \\ fs[lines_enc_with_nop_def] )
  \\ match_mp_tac lines_enc_with_nop_pad_section0
  \\ fs[sec_label_zero_def,lines_enc_with_nop_def]
QED

(* invariant: label annotation correctly records alignment *)

Definition line_lab_len_pos_ok_def:
  (line_lab_len_pos_ok pos (Label _ _ l) ⇔
     if EVEN pos then l = 0 else l = 1) ∧
  (line_lab_len_pos_ok _ _ ⇔ T)
End

Definition lab_len_pos_ok_def:
  (lab_len_pos_ok pos [] ⇔ T) ∧
  (lab_len_pos_ok pos (l::ls) ⇔
     line_lab_len_pos_ok pos l ∧
     lab_len_pos_ok (pos + line_len l) ls)
End

Theorem lab_len_pos_ok_append:
   ∀l1 pos l2.
   lab_len_pos_ok pos (l1 ++ l2) ⇔
   lab_len_pos_ok pos l1 ∧
   lab_len_pos_ok (pos + SUM (MAP line_len l1)) l2
Proof
  Induct \\ simp[lab_len_pos_ok_def]
  \\ metis_tac[]
QED

Definition all_lab_len_pos_ok_def:
  (all_lab_len_pos_ok _ [] ⇔ T) ∧
  (all_lab_len_pos_ok pos (Section k ls md::ss) ⇔
   lab_len_pos_ok pos ls ∧
   all_lab_len_pos_ok (pos + sec_length ls 0) ss)
End

val all_lab_len_pos_ok_ind = theorem"all_lab_len_pos_ok_ind";

(* establishing pos_ok *)

Theorem lines_upd_lab_len_pos_ok:
   ∀pos lines.
    lab_len_pos_ok pos (FST (lines_upd_lab_len pos lines []))
Proof
  Induct_on`lines`
  \\ simp[lines_upd_lab_len_def,lab_len_pos_ok_def]
  \\ reverse Cases \\ simp[lines_upd_lab_len_def]
  \\ simp[Once lines_upd_lab_len_AUX,lab_len_pos_ok_def]
  \\ simp[line_lab_len_pos_ok_def]
QED

Theorem upd_lab_len_pos_ok:
   ∀pos code.
    all_lab_len_pos_ok pos (upd_lab_len pos code)
Proof
  recInduct upd_lab_len_ind
  \\ rw[all_lab_len_pos_ok_def,upd_lab_len_def]
  \\ pairarg_tac \\ fs[all_lab_len_pos_ok_def]
  \\ qspecl_then[`pos`,`lines`,`[]`]mp_tac SND_lines_upd_lab_len
  \\ qspecl_then[`pos`,`lines`]mp_tac lines_upd_lab_len_pos_ok
  \\ rw[sec_length_sum_line_len] \\ fs[]
QED

(* pos_ok preservation *)

Theorem enc_lines_again_simp_pos_ok:
   ∀labs ffis pos enc lines res.
    enc_lines_again_simp labs ffis pos enc lines = (res,T) ∧
    lab_len_pos_ok pos lines ⇒
    lab_len_pos_ok pos res
Proof
  recInduct enc_lines_again_simp_ind
  \\ rw[enc_lines_again_simp_def] \\ fs[]
  \\ pairarg_tac \\ fs[] \\ rveq
  \\ fs[lab_len_pos_ok_def]
  \\ fs[line_lab_len_pos_ok_def]
QED

Theorem enc_secs_again_pos_ok:
   ∀pos labs ffis enc code res.
    enc_secs_again pos labs ffis enc code = (res,T) ∧
    all_lab_len_pos_ok pos code ⇒
    all_lab_len_pos_ok pos res
Proof
  recInduct enc_secs_again_ind
  \\ rw[enc_secs_again_def] \\ fs[]
  \\ rpt(pairarg_tac \\ fs[]) \\ rveq
  \\ qspecl_then[`labs`,`ffis`,`pos`,`enc`,`lines`,`[]`,`T`]mp_tac enc_lines_again_simp_EQ
  \\ rw[] \\ pairarg_tac \\ fs[] \\ rveq
  \\ imp_res_tac enc_lines_again_simp_len
  \\ fs[sec_length_sum_line_len,all_lab_len_pos_ok_def]
  \\ imp_res_tac enc_lines_again_simp_pos_ok
QED

Theorem lab_len_pos_ok_even_prefix_zero:
   ∀pos ls.
    EVEN pos ∧
    lab_len_pos_ok pos ls ⇒
    label_prefix_zero ls
Proof
  Induct_on`ls`
  >- rw[lab_len_pos_ok_def,label_prefix_zero_def]
  \\ Cases
  \\ rw[lab_len_pos_ok_def,label_prefix_zero_cons,line_lab_len_pos_ok_def]
  \\ fs[] \\ metis_tac[]
QED

Theorem pad_section_pos_ok:
   ∀nop lines aux pos.
    lab_len_pos_ok (pos + SUM (MAP line_len aux)) lines  ∧
    lab_len_pos_ok pos (REVERSE aux) ∧
    EVERY label_zero aux ∧
    ((NULL aux ∨ is_Label (HD aux)) ⇒ label_prefix_zero lines)
    ⇒
    lab_len_pos_ok pos (pad_section nop lines aux)
Proof
  recInduct pad_section_ind
  \\ rw[pad_section_def,lab_len_pos_ok_def]
  \\ fs[pad_section_def]
  \\ first_x_assum match_mp_tac
  \\ fs[lab_len_pos_ok_append,SUM_REVERSE,MAP_REVERSE]
  \\ fs[lab_len_pos_ok_def,line_lab_len_pos_ok_def,label_prefix_zero_cons]
  \\ rfs[]
  >- (
    match_mp_tac lab_len_pos_ok_even_prefix_zero
    \\ metis_tac[] )
  \\ fs[EVEN_ADD]
  \\ `¬EVERY is_Label aux`
  by ( Cases_on`aux` \\ fs[])
  \\ fs[line_len_add_nop1,EVEN_ADD,EVERY_label_zero_add_nop]
  \\ reverse conj_tac
  >- (
    match_mp_tac lab_len_pos_ok_even_prefix_zero
    \\ first_assum(part_match_exists_tac(last o strip_conj) o concl)
    \\ fs[EVEN_ADD]
    \\ metis_tac[] )
  \\ reverse conj_tac >- metis_tac[]
  \\ pop_assum kall_tac
  \\ Cases_on`aux`\\fs[]
  \\ Cases_on`h` \\ fs[add_nop_def,lab_len_pos_ok_append]
  \\ fs[lab_len_pos_ok_def,line_lab_len_pos_ok_def]
QED

Theorem line_len_pad_section:
   ∀nop xs aux.
    LENGTH nop = 1 ∧
    EVERY label_one xs ∧
    (EVERY is_Label aux ⇒ label_prefix_zero xs)
    ⇒
    SUM (MAP line_len (pad_section nop xs aux)) =
    SUM (MAP line_len xs) + SUM (MAP line_len aux)
Proof
  recInduct pad_section_ind
  \\ rw[pad_section_def,SUM_REVERSE,MAP_REVERSE,label_prefix_zero_cons]
  \\ fs[line_len_add_nop1]
  \\ `len=1` by decide_tac \\ fs[]
  \\ first_x_assum match_mp_tac
  \\ metis_tac[NOT_EVERY]
QED

Theorem all_lab_len_pos_ok_pad_code:
   ∀nop code pos.
    all_lab_len_pos_ok pos code ∧
    (LENGTH nop ≠ 1 ⇒ EVERY sec_label_zero code) ∧
    EVERY sec_label_one code ∧
    EVERY sec_label_prefix_zero code
    ⇒
    all_lab_len_pos_ok pos (pad_code nop code)
Proof
  recInduct pad_code_ind
  \\ rw[all_lab_len_pos_ok_def,pad_code_def]
  >- (
    match_mp_tac pad_section_pos_ok
    \\ simp[lab_len_pos_ok_def] )
  \\ first_x_assum match_mp_tac \\ fs[]
  \\ reverse(Cases_on`LENGTH nop = 1`) \\ fs[]
  >- (
    fs[sec_length_sum_line_len,sec_label_zero_def,line_len_pad_section0] )
  \\ fs[sec_length_sum_line_len]
  \\ qspecl_then[`nop`,`xs`,`[]`]mp_tac line_len_pad_section
  \\ simp[]
QED

(* invariant: jump offsets ok *)

Definition line_offset_ok_def:
  (line_offset_ok labs ffis pos (LabAsm a w bytes _) ⇔
    w = get_jump_offset a ffis labs pos) ∧
  (line_offset_ok _ _ _ _ ⇔ T)
End

Definition lines_offset_ok_def:
  (lines_offset_ok labs ffis pos [] ⇔ T) ∧
  (lines_offset_ok labs ffis pos (l::ls) ⇔
   line_offset_ok labs ffis pos l ∧
   lines_offset_ok labs ffis (pos + line_len l) ls)
End

Theorem lines_offset_ok_append:
   ∀labs ffis pos l1 l2.
    lines_offset_ok labs ffis pos (l1 ++ l2) ⇔
    lines_offset_ok labs ffis pos l1 ∧
    lines_offset_ok labs ffis (pos + SUM (MAP line_len l1)) l2
Proof
  Induct_on`l1` \\ rw[lines_offset_ok_def,EQ_IMP_THM]
QED

Definition offset_ok_def:
  (offset_ok labs ffis pos [] ⇔ T) ∧
  (offset_ok labs ffis pos (Section k ls md::ss) ⇔
   lines_offset_ok labs ffis pos ls ∧
   offset_ok labs ffis (pos + SUM (MAP line_len ls)) ss)
End

val offset_ok_ind = theorem"offset_ok_ind";

(* establishing offset_ok *)

Theorem enc_lines_again_simp_offset_ok:
   ∀labs ffis pos enc lines res ok.
    enc_lines_again_simp labs ffis pos enc lines = (res,ok)
    ⇒
    lines_offset_ok labs ffis pos res
Proof
  ho_match_mp_tac enc_lines_again_simp_ind
  \\ rw[enc_lines_again_simp_def]
  \\ fs[lines_offset_ok_def]
  \\ pairarg_tac \\ fs[]
  \\ rveq \\ fs[lines_offset_ok_def]
  \\ fs[line_offset_ok_def]
QED

Theorem enc_secs_again_offset_ok:
   ∀pos labs ffis enc ls res ok.
    enc_secs_again pos labs ffis enc ls = (res,ok) ⇒
    offset_ok labs ffis pos res
Proof
  ho_match_mp_tac enc_secs_again_ind
  \\ rw[enc_secs_again_def]
  \\ fs[offset_ok_def]
  \\ pairarg_tac \\ fs[]
  \\ pairarg_tac \\ fs[]
  \\ rveq \\ fs[offset_ok_def]
  \\ qspecl_then[`labs`,`ffis`,`pos`,`enc`,`lines`,`[]`,`T`]mp_tac enc_lines_again_simp_EQ
  \\ simp[] \\ pairarg_tac \\ fs[] \\ strip_tac \\ rveq
  \\ fs[sec_length_sum_line_len]
  \\ match_mp_tac enc_lines_again_simp_offset_ok
  \\ metis_tac[]
QED

(* offset_ok preservation *)

Theorem lines_offset_ok_pad_section:
   ∀nop lines aux labs ffis pos.
    lab_len_pos_ok (pos + SUM (MAP line_len aux)) lines ∧
    lab_len_pos_ok pos (REVERSE aux) ∧ EVERY label_zero aux ∧
    (¬NULL lines ∧ is_Label (HD lines) ∧ line_len (HD lines) = 1 ⇒
     ¬NULL aux ∧ ¬is_Label (HD aux)) ∧
    lines_offset_ok labs ffis pos (REVERSE aux ++ lines) ⇒
    lines_offset_ok labs ffis pos (pad_section nop lines aux)
Proof
  recInduct pad_section_ind
  \\ rw[pad_section_def,lines_offset_ok_append,lines_offset_ok_def,
        lab_len_pos_ok_append,lab_len_pos_ok_def,line_lab_len_pos_ok_def]
  \\ fs[MAP_REVERSE,SUM_REVERSE,SUM_APPEND]
  \\ TRY (
    first_x_assum match_mp_tac \\ fs[line_offset_ok_def]
    \\ spose_not_then strip_assume_tac
    \\ Cases_on`xs` \\ fs[lab_len_pos_ok_def]
    \\ Cases_on`h` \\ fs[line_lab_len_pos_ok_def]
    \\ NO_TAC)
  \\ Cases_on`aux` \\ fs[]
  \\ Cases_on`h`
  \\ fs[lines_offset_ok_append,MAP_REVERSE,SUM_REVERSE,add_nop_def,
        lines_offset_ok_def,line_offset_ok_def]
  \\ first_x_assum match_mp_tac
  \\ fs[lab_len_pos_ok_append,lab_len_pos_ok_def,line_lab_len_pos_ok_def,EVEN_ADD]
  \\ (conj_tac >- metis_tac[])
  \\ spose_not_then strip_assume_tac
  \\ Cases_on`xs` \\ fs[lab_len_pos_ok_def]
  \\ Cases_on`h` \\ fs[line_lab_len_pos_ok_def]
  \\ fs[EVEN_ADD]
  \\ metis_tac[]
QED

Theorem offset_ok_pad_code:
   ∀labs ffis pos code.
    (LENGTH nop ≠ 1 ⇒ EVERY sec_label_zero code) ∧
    EVERY sec_label_one code ∧
    EVERY sec_label_prefix_zero code ∧
    all_lab_len_pos_ok pos code ∧
    offset_ok labs ffis pos code ⇒
    offset_ok labs ffis pos (pad_code nop code)
Proof
  recInduct offset_ok_ind
  \\ rw[offset_ok_def,pad_code_def,sec_label_zero_def]
  \\ fs[]
  \\ `SUM (MAP line_len (pad_section nop ls [])) =
      SUM (MAP line_len ls)`
  by (
    Cases_on`LENGTH nop = 1` \\ fs[]
    >- simp[line_len_pad_section]
    \\ simp[line_len_pad_section0] )
  \\ fs[all_lab_len_pos_ok_def,sec_length_sum_line_len]
  \\ qspecl_then[`nop`,`ls`,`[]`,`labs`,`ffis`,`pos`]mp_tac lines_offset_ok_pad_section
  \\ fs[lab_len_pos_ok_def]
  \\ disch_then match_mp_tac
  \\ spose_not_then strip_assume_tac
  \\ Cases_on`ls` \\ fs[]
  \\ Cases_on`h` \\ fs[label_prefix_zero_cons]
QED

(* invariant: referenced labels exist *)

Definition line_labs_exist_def[simp]:
  (line_labs_exist labs (LabAsm a _ _ _) ⇔
    ∀n1 n2. (n1,n2) ∈ labs_of a ⇒ lab_lookup n1 n2 labs ≠ NONE) ∧
  (line_labs_exist _ _ ⇔ T)
End

val line_labs_exist_ind = theorem "line_labs_exist_ind";

Definition sec_labs_exist_def[simp]:
  sec_labs_exist labs (Section _ ls _) ⇔ EVERY (line_labs_exist labs) ls
End

Overload all_labs_exist = ``λlabs code. EVERY (sec_labs_exist labs) code``

(* Remove tail recursion from zero_labs_acc_exist *)
Theorem zero_labs_acc_of_eq_zero_labs_of[local]:
  domain (zero_labs_acc_of l acc) =
  IMAGE FST (restrict_zero (labs_of l)) ∪ domain acc
Proof
  Cases_on`l`>> (TRY (Cases_on`l'`))>>
  simp[backendPropsTheory.restrict_zero_def]>>
  rw[]>>
  simp[EXTENSION]
QED

Theorem line_get_zero_labs_acc_eq_line_get_zero_labels[local]:
  domain (line_get_zero_labs_acc l acc) =
  IMAGE FST (restrict_zero (line_get_labels l)) ∪ domain acc
Proof
  Cases_on`l`>>fs[line_get_zero_labs_acc_def,line_get_labels_def]>>
  simp[backendPropsTheory.restrict_zero_def]>>
  fs[zero_labs_acc_of_eq_zero_labs_of,backendPropsTheory.restrict_zero_def]
QED

Theorem sec_get_zero_labs_acc_eq_sec_get_zero_labels[local]:
  domain (sec_get_zero_labs_acc sec acc) =
  IMAGE FST (restrict_zero (sec_get_labels sec)) ∪ domain acc
Proof
  Cases_on`sec`>>Induct_on`l`>>
  fs[sec_get_zero_labs_acc_def,sec_get_labels_def]>>
  simp[line_get_zero_labs_acc_eq_line_get_zero_labels]>>
  simp[EXTENSION,backendPropsTheory.restrict_zero_def]>>
  metis_tac[]
QED

Theorem get_zero_labs_acc_eq_get_zero_labels[local]:
  domain (FOLDR sec_get_zero_labs_acc acc code) =
  IMAGE FST (restrict_zero (get_labels code)) ∪ domain acc
Proof
  Induct_on`code`>>fs[get_labels_def]>>
  simp[sec_get_zero_labs_acc_eq_sec_get_zero_labels]>>
  simp[EXTENSION,backendPropsTheory.restrict_zero_def]>>
  metis_tac[]
QED

Theorem zero_labs_acc_exist_eq:
  zero_labs_acc_exist labs code ⇔
  restrict_zero (get_labels code) ⊆ labs_domain labs
Proof
  simp[zero_labs_acc_exist_def,EVERY_MEM,MEM_toAList,FORALL_PROD]>>
  `∀p. lookup p (get_zero_labs_acc code) = SOME () ⇔
    p ∈ domain (get_zero_labs_acc code)`
    by
    simp[domain_lookup]>>
  simp[get_zero_labs_acc_def,get_zero_labs_acc_eq_get_zero_labels]>>
  simp[labs_domain_def,lab_lookup_def]>>
  simp[SUBSET_DEF,EXISTS_PROD,FORALL_PROD]>>
  rw[EQ_IMP_THM]>>fs[backendPropsTheory.restrict_zero_def]>>
  rw[]>>
  first_x_assum drule>>fs[]>>
  every_case_tac>>fs[]
QED

(* labs_exist preservation *)
Theorem line_similar_line_labs_exist:
   ∀l1 l2. line_similar l1 l2 ⇒ (line_labs_exist labs l1 ⇔ line_labs_exist labs l2)
Proof
  recInduct line_similar_ind
  \\ rw[line_similar_def]
QED

Theorem code_similar_all_labs_exist:
   ∀c1 c2. code_similar c1 c2 ⇒ (all_labs_exist labs c1 ⇔ all_labs_exist labs c2)
Proof
  recInduct code_similar_ind
  \\ rw[code_similar_def]
  \\ fs[LIST_REL_EL_EQN, EVERY_MEM, MEM_EL]
  \\ metis_tac[line_similar_line_labs_exist]
QED

Theorem all_labs_exist_pad_code[simp]:
   ∀nop code. all_labs_exist labs (pad_code nop code) ⇔ all_labs_exist labs code
Proof
  metis_tac[code_similar_pad_code, code_similar_all_labs_exist, code_similar_refl]
QED

Theorem enc_lines_again_line_labs_exist:
   ∀labs ffis pos enc lines acc ok res ok' k.
   enc_lines_again labs ffis pos enc lines (acc,ok) = (res,ok') ∧
   EVERY (line_labs_exist labs') acc ∧
   EVERY (line_labs_exist labs') lines ⇒
   EVERY (line_labs_exist labs') res
Proof
  recInduct enc_lines_again_ind
  \\ rw[enc_lines_again_def]
  \\ rw[EVERY_REVERSE]
QED

Theorem enc_secs_again_all_labs_exist:
   ∀pos ffis labs enc ls res ok k.
    enc_secs_again pos ffis labs enc ls = (res,ok) ∧ all_labs_exist labs' ls ⇒
    all_labs_exist labs' res
Proof
  recInduct enc_secs_again_ind
  \\ rw[enc_secs_again_def] \\ rw[]
  \\ rpt(pairarg_tac \\ fs[]) \\ rw[]
  \\ match_mp_tac enc_lines_again_line_labs_exist
  \\ asm_exists_tac \\ fs[]
QED

Theorem upd_lab_len_all_labs_exist:
   ∀pos code. all_labs_exist labs (upd_lab_len pos code) ⇔ all_labs_exist labs code
Proof
  metis_tac[code_similar_upd_lab_len, code_similar_all_labs_exist, code_similar_refl]
QED

(* establishing labs_exist *)

Theorem line_similar_line_get_code_labels:
   ∀l1 l2. line_similar l1 l2 ⇒ line_get_code_labels l1 = line_get_code_labels l2
Proof
  recInduct line_similar_ind
  \\ rw[line_similar_def]
QED

Theorem code_similar_get_code_labels:
   ∀c1 c2. code_similar c1 c2 ⇒ get_code_labels c1 = get_code_labels c2
Proof
  recInduct code_similar_ind
  \\ rw[code_similar_def, get_code_labels_cons]
  \\ AP_THM_TAC \\ AP_TERM_TAC
  \\ rw[sec_get_code_labels_def]
  \\ AP_TERM_TAC \\ AP_TERM_TAC \\ AP_TERM_TAC
  \\ fs[Once EXTENSION,MEM_EL,LIST_REL_EL_EQN,PULL_EXISTS]
  \\ metis_tac[line_similar_line_get_code_labels]
QED

Theorem line_labs_exist_get_labels:
   ∀labs line. line_labs_exist labs line ⇔ line_get_labels line ⊆ labs_domain labs
Proof
  recInduct line_labs_exist_ind
  \\ rw[line_labs_exist_def, line_get_labels_def, labs_domain_def, SUBSET_DEF, FORALL_PROD]
QED

Theorem sec_labs_exist_get_labels:
   ∀labs sec. sec_labs_exist labs sec ⇔ sec_get_labels sec ⊆ labs_domain labs
Proof
  Cases_on`sec`
  \\ rw[sec_labs_exist_def, sec_get_labels_def, line_labs_exist_get_labels,
        EVERY_MEM, SUBSET_DEF, PULL_EXISTS]
  \\ metis_tac[]
QED

Theorem all_labs_exist_get_labels:
   all_labs_exist labs code ⇔ get_labels code ⊆ labs_domain labs
Proof
  rw[EVERY_MEM, sec_labs_exist_get_labels, get_labels_def,
     SUBSET_DEF, PULL_EXISTS]
  \\ metis_tac[]
QED

Theorem line_similar_line_get_labels:
   ∀l1 l2. line_similar l1 l2 ⇒ (line_get_labels l1 = line_get_labels l2)
Proof
  recInduct line_similar_ind
  \\ rw[line_similar_def, line_get_labels_def]
QED

Theorem code_similar_get_labels:
   ∀c1 c2. code_similar c1 c2 ⇒ get_labels c1 = get_labels c2
Proof
  recInduct code_similar_ind
  \\ rw[code_similar_def, get_labels_def, sec_get_labels_def]
  \\ AP_THM_TAC \\ AP_TERM_TAC \\ AP_TERM_TAC
  \\ simp[Once EXTENSION, PULL_EXISTS]
  \\ fs[LIST_REL_EL_EQN, MEM_EL]
  \\ metis_tac[line_similar_line_get_labels]
QED

Theorem get_labels_upd_lab_len[simp]:
   get_labels (upd_lab_len pos code) = get_labels code
Proof
  metis_tac[code_similar_get_labels, code_similar_upd_lab_len, code_similar_refl]
QED

Theorem section_labels_line_get_code_labels:
   ∀pos lines aux new_pos labs. section_labels pos lines aux = (new_pos, labs) ⇒
   0 INSERT set (MAP FST labs) = 0 INSERT set (MAP FST aux) ∪ BIGUNION (IMAGE line_get_code_labels (set lines))
Proof
  recInduct section_labels_ind
  \\ rw[section_labels_def]
  \\ rw[EXTENSION]
  \\ metis_tac[]
QED

Theorem labs_domain_compute_labels_alt:
   ∀pos code labs.
     ALL_DISTINCT (MAP Section_num code) ∧
     DISJOINT (domain labs) (set (MAP Section_num code)) ⇒
     labs_domain (compute_labels_alt pos code labs) =
     get_code_labels code ∪ labs_domain labs
Proof
  recInduct compute_labels_alt_ind
  \\ rw[compute_labels_alt_def]
  \\ pairarg_tac \\ fs[]
  \\ fs[labs_domain_insert, domain_fromAList]
  \\ simp[get_code_labels_cons]
  \\ fs[sec_get_code_labels_def]
  \\ imp_res_tac section_labels_line_get_code_labels
  \\ fs[UNION_ASSOC]
  \\ AP_THM_TAC \\ AP_TERM_TAC
  \\ simp[UNION_COMM]
  \\ AP_TERM_TAC
  \\ fs[Once EXTENSION,PULL_EXISTS, FORALL_PROD]
  \\ metis_tac[]
QED

(* invariant: labels aligned at even positions *)

Definition even_labels_def:
  (even_labels pos [] ⇔ T) ∧
  (even_labels pos (Section _ [] md::ls) ⇔ even_labels pos ls) ∧
  (even_labels pos (Section k (y::ys) md::ls) ⇔
   (is_Label y ⇒ EVEN pos) ∧
   even_labels (pos + line_len y) (Section k ys md::ls))
End

val even_labels_ind = theorem"even_labels_ind";

Definition lines_even_labels_def:
  (lines_even_labels pos [] ⇔ T) ∧
  (lines_even_labels pos (y::ys) ⇔
   (is_Label y ⇒ EVEN pos) ∧
   lines_even_labels (pos + line_len y) ys)
End

Theorem even_labels_alt:
   (even_labels pos [] ⇔ T) ∧
   (even_labels pos (Section _ ls md::ss) ⇔
    lines_even_labels pos ls ∧
    even_labels (pos + SUM (MAP line_len ls)) ss)
Proof
  rw[even_labels_def]
  \\ qid_spec_tac `pos`
  \\ Induct_on`ls`
  \\ rw[even_labels_def,lines_even_labels_def]
  \\ Cases_on`h` \\ fs[line_length_def]
  \\ metis_tac[]
QED

Definition even_labels_strong_def:
  (even_labels_strong pos [] ⇔ T) ∧
  (even_labels_strong pos (Section _ [] md::ls) ⇔
    EVEN pos ∧ even_labels_strong pos ls) ∧
  (even_labels_strong pos (Section k (y::ys) md::ls) ⇔
   (is_Label y ⇒ EVEN pos) ∧
   even_labels_strong (pos + line_len y) (Section k ys md::ls))
End

Theorem even_labels_ends_imp_strong:
   ∀pos code.
    even_labels pos code ∧
    EVERY sec_ends_with_label code ∧
    EVERY sec_label_zero code
    ⇒
    even_labels_strong pos code
Proof
  Induct_on`code`
  \\ simp[even_labels_def,even_labels_strong_def,sec_ends_with_label_def]
  \\ Cases \\ simp[sec_ends_with_label_def,sec_label_zero_def]
  \\ Induct_on`l` \\ fs[]
  \\ fs[even_labels_def,even_labels_strong_def]
  \\ Cases_on`l` \\ fs[even_labels_def,even_labels_strong_def]
  \\ Cases \\ fs[EVEN_ADD] \\ rw[] \\ fs[]
QED

Theorem ALOOKUP_section_labels_ignore:
   ∀pos lines acc.
   ¬MEM n2 (MAP SND (extract_labels lines)) ⇒
   ALOOKUP (SND (section_labels pos lines acc)) n2 =
   ALOOKUP acc n2
Proof
  recInduct section_labels_ind
  \\ rw[section_labels_def] \\ fs[]
QED

Theorem lines_ok_section_lab_lookup_even:
   ∀pos lines acc.
   lines_ok c labs ffis pos lines ∧
   (∀l2 x. ALOOKUP acc l2 = SOME x ⇒ EVEN x) ∧
   ALOOKUP (SND (section_labels pos lines acc)) l2 = SOME x
   ⇒
   EVEN x
Proof
  ho_match_mp_tac section_labels_ind
  \\ rw[lines_ok_def,section_labels_def,line_ok_def,line_length_def] \\ fs[]
  \\ TRY ( last_x_assum match_mp_tac \\ asm_exists_tac \\ fs[] \\ NO_TAC)
  \\ TRY ( last_x_assum match_mp_tac \\ rw[] \\ fs[]
        \\ last_x_assum match_mp_tac \\ asm_exists_tac \\ fs[] \\ NO_TAC)
  \\ rename1`LabAsm xxx`
  \\ Cases_on`xxx` \\ fs[line_ok_def] \\ rw[]
  \\ fs(bool_case_eq_thms) \\ imp_res_tac lab_lookup_IMP \\ rw[]
  \\ last_x_assum match_mp_tac \\ fs[]
  \\ asm_exists_tac \\ fs[]
QED

Theorem all_enc_ok_split[local]:
  ∀c labs ffis pos k lines md xs.
  all_enc_ok c labs ffis pos (Section k lines md::xs) ⇒
  all_enc_ok c labs ffis pos [Section k lines md] ∧
  all_enc_ok c labs ffis (pos + sec_length lines 0) xs
Proof
  Induct_on`lines`>>rw[all_enc_ok_def,sec_length_def,all_enc_ok_def]>>
  Cases_on`h`>>TRY(Cases_on`a`)>>
  fs[sec_length_def,sec_length_add,line_length_def,line_ok_def]>>rveq>>
  fs(bool_case_eq_thms) \\ imp_res_tac lab_lookup_IMP \\ rw[] >>
  rfs[]>>
  metis_tac[ADD_ASSOC]
QED

Theorem all_enc_ok_even[local]:
  ∀lines pos.
  all_enc_ok c labs ffis pos [Section k lines md] ⇒
  EVEN (sec_length lines pos)
Proof
  Induct>>fs[all_enc_ok_def,sec_length_def]>>Cases>>
  TRY(Cases_on`a`)>>
  rw[]>>fs[line_ok_def,line_length_def,sec_length_add,sec_length_def]>>
  rfs[]>>
  `n + sec_length lines pos = sec_length lines (n + pos)` by
    metis_tac[sec_length_add,ADD_COMM]>>
  fs[]>>
  fs(bool_case_eq_thms) \\ imp_res_tac lab_lookup_IMP \\ rw[]
QED

Theorem all_enc_ok_lab_lookup_even[local]:
  ∀c labs ffis pos sec_list l1 l2 acc x.
      all_enc_ok c labs ffis pos sec_list ∧
      lab_lookup l1 l2 (compute_labels_alt pos sec_list acc) = SOME x ∧
      (∀x. lab_lookup l1 l2 acc = SOME x ==> EVEN x) ∧
      EVEN pos ⇒
      EVEN x
Proof
  Induct_on`sec_list`>>
  fs[all_enc_ok_def,compute_labels_alt_def]>>
  Cases \\ fs[compute_labels_alt_def] \\
  rw[] \\
  imp_res_tac all_enc_ok_split
  \\ pairarg_tac \\ fs[]
  \\ last_x_assum(match_mp_tac o MP_CANON)
  \\ fs[]
  \\ asm_exists_tac \\ fs[]
  \\ imp_res_tac all_enc_ok_even
  \\ qspecl_then[`pos`,`l`,`[]`]mp_tac section_labels_sec_length \\ rw[]
  \\ qspecl_then[`l`,`0`,`pos`]mp_tac sec_length_add \\ rw[] \\ fs[]
  \\ asm_exists_tac \\ fs[EVEN_ADD]
  \\ rw[lab_lookup_def,lookup_insert]
  \\ fs[lookup_fromAList]
  \\ pop_assum mp_tac \\ rw[] \\ fs[]
  \\ fs[all_enc_ok_cons]
  \\ match_mp_tac lines_ok_section_lab_lookup_even
  \\ asm_exists_tac \\ fs[]
  \\ qexists_tac`[]` \\ simp[]
QED

Theorem line_ok_pre_light_imp_line_ok:
   ∀c labs ffis pos line.
     line_ok_pre c line ∧
     line_enc_with_nop c.encode labs ffis pos line ∧
     line_offset_ok labs ffis pos line ∧
     line_labs_exist labs line ∧
     line_ok_light c line ∧ (is_Label line ⇒ EVEN pos) ⇒
     line_ok c labs ffis pos line
Proof
  ho_match_mp_tac line_ok_ind
  \\ rw[line_ok_def,line_ok_light_def,get_label_def,lab_inst_def,line_enc_with_nop_def,
        line_ok_pre_def,line_offset_ok_def,get_jump_offset_def]
  \\ fs[] \\ CASE_TAC
  \\ CASE_TAC \\ imp_res_tac lab_lookup_IMP \\ rveq \\ fs[]
QED

Theorem all_enc_ok_pre_light_imp_all_enc_ok:
   ∀c labs ffis pos code.
    all_enc_with_nop c.encode labs ffis pos code ∧
    all_enc_ok_pre c code ∧
    all_enc_ok_light c code ∧
    even_labels_strong pos code ∧
    all_labs_exist labs code ∧
    offset_ok labs ffis pos code
    ⇒
    all_enc_ok c labs ffis pos code
Proof
  ho_match_mp_tac all_enc_ok_ind
  \\ rw[all_enc_ok_def,all_enc_with_nop_def,
        even_labels_strong_def,line_ok_pre_light_imp_line_ok,
        offset_ok_def,lines_offset_ok_def]
  \\ imp_res_tac line_enc_with_nop_length_ok
  \\ imp_res_tac line_enc_with_nop_label_zero
  \\ fs[line_length_ok_def,line_length_def,sec_ends_with_label_def]
  \\ first_x_assum match_mp_tac
  \\ Cases_on`y` \\ fs[even_labels_alt,line_length_def]
QED

(*
val tm = ``[Label 0 1 0; Label 0 2 1; Label 0 3 0; Label 0 4 1]``;
val tm = ``[Label 0 1 0; Label 0 2 1; Label 0 3 0; Label 0 4 1; Asm a [b] 1]``;
val tm = ``[Asm a [b] 1; Label 0 1 0; Label 0 2 1; Label 0 3 0; Label 0 4 1]``;
val th = EVAL ``pad_section nop ^tm  []``
val tm2 = th |> concl |> rhs
EVAL ``SUM (MAP line_length ^tm)``
EVAL ``SUM (MAP line_length ^tm2)``
*)

Theorem upd_lab_len_ends_with_label:
   ∀pos ss.
    EVERY sec_ends_with_label ss ⇒
    EVERY sec_ends_with_label (upd_lab_len pos ss)
Proof
  recInduct upd_lab_len_ind
  \\ rw[upd_lab_len_def]
  \\ fs[sec_ends_with_label_def]
  \\ qspecl_then[`pos`,`lines`,`[]`]mp_tac lines_upd_lab_len_similar
  \\ pairarg_tac \\ fs[]
  \\ Q.ISPEC_THEN`lines`FULL_STRUCT_CASES_TAC SNOC_CASES \\ fs[]
  \\ fs[LIST_REL_SNOC]
  \\ strip_tac \\ fs[SNOC_APPEND]
  \\ Cases_on`x` \\ Cases_on`x'`
  \\ fs[line_similar_def,sec_ends_with_label_def]
QED

Theorem lab_lookup_compute_labels_alt_ignore:
   ∀pos secs acc.
   ¬MEM n1 (MAP Section_num secs) ⇒
   lab_lookup n1 n2 (compute_labels_alt pos secs acc) = lab_lookup n1 n2 acc
Proof
  recInduct compute_labels_alt_ind
  \\ rw[compute_labels_alt_def]
  \\ pairarg_tac \\ fs[]
  \\ rw[lab_lookup_def,lookup_insert]
QED

Theorem ALOOKUP_section_labels:
   ∀pos lines acc pc.
   EVERY (sec_label_ok n1) lines ∧
   EVERY line_length_ok lines ∧
   EVERY label_zero lines ∧
   ALL_DISTINCT (extract_labels lines) ∧
   sec_loc_to_pc n2 lines = SOME pc ∧
   n2 ≠ 0 ==>
   ∃i.
     ALOOKUP (SND (section_labels pos lines acc)) n2 = SOME i ∧
     ((sec_pos_val pc pos lines = NONE ∧
       i = pos + SUM (MAP line_length lines) ∧
       pc = LENGTH (FILTER ($~ o is_Label) lines)) ∨
      sec_pos_val pc pos lines = SOME i)
Proof
  ho_match_mp_tac section_labels_ind
  \\ rw[sec_pos_val_def]
  \\ fs[sec_loc_to_pc_cons]
  >- ( fs[sec_loc_to_pc_def] )
  >- ( fs[sec_loc_to_pc_def] )
  >- (
    fs[section_labels_def]
    \\ fs[line_length_ok_def,line_bytes_def,line_length_def]
    \\ Cases_on`l2=n2`\\fs[]
    \\ qspecl_then[`pos`,`lines`,`(n2,pos)::acc`]mp_tac ALOOKUP_section_labels_ignore
    \\ simp[MEM_MAP,EXISTS_PROD]
    \\ impl_tac
    >- (
      spose_not_then strip_assume_tac \\
      imp_res_tac sec_label_ok_extract_labels \\
      fs[] )
    \\ simp[] \\ disch_then kall_tac \\ rw[]
    \\ reverse(Cases_on`EVERY is_Label lines`)
    >- metis_tac[sec_pos_val_0]
    \\ simp[EVERY_is_Label_sec_pos_val]
    \\ `FILTER ($~ o is_Label) lines = []` by srw_tac[ETA_ss][FILTER_EQ_NIL]
    \\ `SUM (MAP line_length lines) = 0` suffices_by rw[]
    \\ simp[SUM_eq_0,MEM_MAP]
    \\ fs[EVERY_MEM,PULL_EXISTS]
    \\ Cases \\  strip_tac \\ res_tac \\ fs[]
    \\ simp[line_length_def])
  \\ fs[section_labels_def,line_length_def,line_length_ok_def]
  \\ rveq \\ fs[]
QED

Theorem lab_lookup_compute_labels_test[local]:
  ∀pos sec_list acc l1 l2 x2 c labs ffis nop.
      EVERY sec_labels_ok sec_list /\
      ALL_DISTINCT (MAP Section_num sec_list) ∧
      EVERY (ALL_DISTINCT o extract_labels o Section_lines) sec_list ∧
      EVERY sec_label_zero sec_list /\
      all_enc_ok c labs ffis pos sec_list /\
      loc_to_pc l1 l2 sec_list = SOME x2 ==>
      lab_lookup l1 l2 (compute_labels_alt pos sec_list acc) =
      SOME (pos_val x2 pos sec_list)
Proof
  ho_match_mp_tac compute_labels_alt_ind>>fs[]>>
  CONJ_TAC >- (rw[]>> fs[compute_labels_alt_def,loc_to_pc_def])
  \\ rw[compute_labels_alt_def,pos_val_thm]
  \\ pop_assum mp_tac
  \\ simp[Once loc_to_pc_thm]
  \\ pairarg_tac \\ fs[]
  \\ fs[all_enc_ok_cons]
  \\ drule lines_ok_lines_enc_with_nop \\ strip_tac
  \\ drule lines_enc_with_nop_length_ok \\ strip_tac
  \\ IF_CASES_TAC \\ fs[]
  >- (
    rveq
    \\ TOP_CASE_TAC
    >- (
      Cases_on`loc_to_pc k l2 sec_list` \\ fs[]
      \\ strip_tac \\ rveq
      \\ qmatch_goalsub_abbrev_tac`sec_pos_val i pos lines`
      \\ qspecl_then[`i`,`pos`,`lines`]mp_tac sec_pos_val_too_big
      \\ impl_tac >- simp[Abbr`i`]
      \\ simp[] \\ strip_tac
      \\ qspecl_then[`pos`,`lines`,`[]`]mp_tac section_labels_sec_length \\ rw[]
      \\ qspecl_then[`lines`,`pos`]mp_tac sec_length_sum_line_length \\ rw[] \\ fs[]
      \\ first_x_assum match_mp_tac \\ asm_exists_tac \\ fs[])
    \\ strip_tac \\ rveq
    \\ simp[lab_lookup_compute_labels_alt_ignore]
    \\ simp[lab_lookup_def]
    \\ Cases_on`l2=0`
    >- (
      simp[lookup_fromAList]
      \\ fs[Once sec_loc_to_pc_def]
      \\ rveq
      \\ imp_res_tac lines_enc_with_nop_label_zero
      \\ Cases_on`EVERY is_Label lines`
      >- (
        `FILTER ($~ o is_Label) lines = []`
        by srw_tac[ETA_ss][FILTER_EQ_NIL] \\ simp[]
        \\ simp[EVERY_is_Label_sec_pos_val]
        \\ imp_res_tac pos_val_0 \\ simp[]
        \\ `SUM (MAP line_length lines) = 0` suffices_by simp[]
        \\ rw[SUM_eq_0,MEM_MAP] \\ fs[EVERY_MEM]
        \\ res_tac
        \\ Cases_on`y` \\ fs[line_length_def] )
      \\ imp_res_tac sec_pos_val_0
      \\ simp[] )
    \\ simp[lookup_fromAList]
    \\ drule (GEN_ALL ALOOKUP_section_labels)
    \\ fs[sec_label_zero_def]
    \\ disch_then drule \\ simp[]
    \\ disch_then(qspecl_then[`pos`,`[]`]strip_assume_tac) \\ rfs[]
    \\ match_mp_tac EQ_SYM
    \\ simp[lookup_insert, lookup_fromAList]
    \\ match_mp_tac pos_val_0
    \\ asm_exists_tac \\ fs[])
  \\ strip_tac
  \\ rveq
  \\ simp[]
  \\ qmatch_goalsub_abbrev_tac`sec_pos_val i pos lines`
  \\ qspecl_then[`i`,`pos`,`lines`]mp_tac sec_pos_val_too_big
  \\ impl_tac >- simp[Abbr`i`]
  \\ simp[] \\ strip_tac
  \\ qspecl_then[`pos`,`lines`,`[]`]mp_tac section_labels_sec_length \\ rw[]
  \\ qspecl_then[`lines`,`pos`]mp_tac sec_length_sum_line_length \\ rw[] \\ fs[]
  \\ first_x_assum match_mp_tac \\ asm_exists_tac \\ fs[]
QED

Theorem enc_lines_again_simp_ends_with_label:
   ∀labs ffis pos enc ls res ok.
    enc_lines_again_simp labs ffis pos enc ls = (res,ok) ∧
    ¬NULL ls ∧ is_Label (LAST ls) ⇒
    ¬NULL res ∧ is_Label (LAST res)
Proof
  recInduct enc_lines_again_simp_ind
  \\ rw[enc_lines_again_simp_def]
  \\ rpt(pairarg_tac \\ fs[]) \\ fs[]
  \\ rveq \\ fs[LAST_CONS_cond]
  \\ rw[] \\ fs[NULL_EQ] \\ rw[] \\ fs[]
  \\ every_case_tac \\ fs[]
  \\ fs[enc_lines_again_simp_def]
QED

Theorem enc_secs_again_ends_with_label:
   ∀pos labs ffis enc lines res ok.
    enc_secs_again pos labs ffis enc lines = (res,ok) ∧
    EVERY sec_ends_with_label lines ⇒
    EVERY sec_ends_with_label res
Proof
  recInduct enc_secs_again_ind
  \\ rw[enc_secs_again_def] \\ fs[]
  \\ rpt(pairarg_tac \\ fs[]) \\ rveq \\ fs[]
  \\ fs[sec_ends_with_label_def]
  \\ match_mp_tac enc_lines_again_simp_ends_with_label
  \\ qspecl_then[`labs`,`ffis`,`pos`,`enc`,`lines`,`[]`,`T`]mp_tac enc_lines_again_simp_EQ
  \\ simp[] \\ pairarg_tac \\ rw[]
  \\ metis_tac[]
QED

Theorem enc_sec_list_ends_with_label:
   ∀enc code.
   EVERY sec_ends_with_label code ⇒
   EVERY sec_ends_with_label (enc_sec_list enc code)
Proof
  Induct_on`code` \\ fs[enc_sec_list_def]
  \\ Cases \\ fs[enc_sec_def,sec_ends_with_label_def]
  \\ Induct_on`l` \\ fs[LAST_CONS_cond]
  \\ Cases \\ gen_tac \\ IF_CASES_TAC \\ fs[enc_line_def,NULL_EQ]
QED

Theorem lines_even_labels_append:
   ∀l1 l2 pos.
    lines_even_labels pos (l1 ++ l2) ⇔
    lines_even_labels pos l1 ∧
    lines_even_labels (pos + SUM (MAP line_len l1)) l2
Proof
  Induct \\ simp[lines_even_labels_def]
  \\ fsrw_tac[DNF_ss][EQ_IMP_THM] \\ rw[]
  \\ full_simp_tac std_ss [ADD_COMM]
  \\ full_simp_tac std_ss [ADD_ASSOC]
  \\ metis_tac[]
QED

Theorem label_zero_pos_ok_lines_even_labels:
   ∀pos ls.
    EVERY label_zero ls ∧
    lab_len_pos_ok pos ls
    ⇒
    lines_even_labels pos ls
Proof
  Induct_on`ls` \\ simp[lines_even_labels_def,lab_len_pos_ok_def]
  \\ Cases \\ simp[line_lab_len_pos_ok_def]
  \\ rpt strip_tac \\ rfs[]
QED

Theorem label_zero_pos_ok_even_labels:
   ∀pos code.
   EVERY sec_label_zero code ∧
   all_lab_len_pos_ok pos code
   ⇒
   even_labels pos code
Proof
  recInduct all_lab_len_pos_ok_ind
  \\ rw[all_lab_len_pos_ok_def,even_labels_alt,
        sec_length_sum_line_len,sec_label_zero_def]
  \\ match_mp_tac label_zero_pos_ok_lines_even_labels
  \\ fs[]
QED

(*
  val code = ``[Label a1 b1 0; Label a2 b2 0; Asm x3 [b3] 1; Label a4 b4 1; Label a5 b5 0]``
  EVAL ``lab_len_pos_ok 0 ^code``
  EVAL ``(pad_section nop ^code [])``
  EVAL ``lab_len_pos_ok 0 (pad_section nop ^code [])``

  [Label a1 b1 0; Label a2 b2 0; Asm x3 [b3] 1; Label a4 b4 1; Label a5 b5 0]
  []

  [Label a2 b2 0; Asm x3 [b3] 1; Label a4 b4 1; Label a5 b5 0]
  [Label a1 b1 0]

  [Asm x3 [b3] 1; Label a4 b4 1; Label a5 b5 0]
  [Label a2 b2 0; Label a1 b1 0]

  [Label a4 b4 1; Label a5 b5 0]
  [Asm x3 [b3] 1; Label a2 b2 0; Label a1 b1 0]

  [Label a5 b5 0]
  [Label a4 b4 0; Asm x3 [b3;nop] 2; Label a2 b2 0; Label a1 b1 0]
*)

Theorem pad_code_ends_with_label:
   ∀nop ls.
    EVERY sec_ends_with_label ls ⇒
    EVERY sec_ends_with_label (pad_code nop ls)
Proof
  recInduct pad_code_ind
  \\ simp[pad_code_def,sec_ends_with_label_def]
  \\ rpt gen_tac \\ ntac 2 strip_tac
  \\ qspecl_then[`nop`,`xs`,`[]`,`xs`]mp_tac line_similar_pad_section
  \\ simp[]
  \\ impl_tac >- ( metis_tac[EVERY2_refl,line_similar_refl] )
  \\ Q.ISPEC_THEN`xs`FULL_STRUCT_CASES_TAC SNOC_CASES \\ fs[]
  \\ rw[LIST_REL_SNOC,SNOC_APPEND] \\ fs[]
  \\ Cases_on`x`
  \\ Cases_on`y` \\ fs[line_similar_def]
QED

Theorem enc_lines_again_section_labels:
   ∀labs ffis pos enc lines res acc.
    enc_lines_again_simp labs ffis pos enc lines = (res,T) ⇒
    section_labels pos lines acc = section_labels pos res acc
Proof
  recInduct enc_lines_again_simp_ind
  \\ rw[enc_lines_again_simp_def,section_labels_def]
  \\ rpt(pairarg_tac \\ fs[])
  \\ rw[section_labels_def]
QED

Theorem enc_secs_again_compute_labels:
   ∀pos labs ffis enc secs res acc.
   enc_secs_again pos labs ffis enc secs = (res,T)
   ⇒
   compute_labels_alt pos res acc =
   compute_labels_alt pos secs acc
Proof
  recInduct enc_secs_again_ind
  \\ rw[enc_secs_again_def]
  \\ rpt(pairarg_tac \\ fs[])
  \\ rw[compute_labels_alt_def]
  \\ rpt(pairarg_tac \\ fs[])
  \\ qspecl_then[`labs`,`ffis`,`pos`,`enc`,`lines`,`[]`,`T`]mp_tac enc_lines_again_simp_EQ
  \\ simp[] \\ pairarg_tac \\ fs[] \\ strip_tac \\ rveq
  \\ imp_res_tac enc_lines_again_section_labels \\ fs[] \\ rveq
  \\ AP_THM_TAC
  \\ qspecl_then[`pos`,`lines1`,`[]`]mp_tac section_labels_sec_length \\ rw[]
  \\ rw[FUN_EQ_THM]
QED

(*
  val code = ``[Label 1 1 0; Label 1 2 0; Asm x3 [b3] 1; Label 1 3 1; Label 1 4 0]``
  EVAL ``section_labels 0 ^code LN``
  EVAL ``(pad_section nop ^code [])``
  EVAL ``section_labels 0 (pad_section nop ^code []) LN``

  [Label 1 1 0; Label 1 2 0; Asm x3 [b3] 1; Label 1 3 1; Label 1 4 0]
  []

  [Label 1 2 0; Asm x3 [b3] 1; Label 1 3 1; Label 1 4 0]
  [Label 1 1 0]

  [Asm x3 [b3] 1; Label 1 3 1; Label 1 4 0]
  [Label 1 2 0; Label 1 1 0]

  [Label 1 3 1; Label 1 4 0]
  [Asm x3 [b3] 1; Label 1 2 0; Label 1 1 0]

  [Label 1 4 0]
  [Label 1 3 0; Asm x3 [b3;nop] 2; Label 1 2 0; Label 1 1 0]
*)

Theorem pad_section_labels:
   ∀nop lines aux pos labs.
    lab_len_pos_ok (pos + SUM (MAP line_len aux)) lines ∧
    lab_len_pos_ok pos (REVERSE aux) ∧ EVERY label_zero aux ∧
    (¬NULL lines ∧ is_Label (HD lines) ∧ line_len (HD lines) = 1 ⇒
     ¬NULL aux ∧ ¬is_Label (HD aux))
    ⇒
    section_labels pos (pad_section nop lines aux) labs =
    section_labels pos (REVERSE aux ++ lines) labs
Proof
  recInduct pad_section_ind
  \\ rw[section_labels_def,pad_section_def,section_labels_append,
        lab_len_pos_ok_append,lab_len_pos_ok_def,line_lab_len_pos_ok_def,
        label_prefix_zero_cons]
  \\ fs[MAP_REVERSE,SUM_REVERSE,line_len_add_nop1,SUM_APPEND]
  \\ rw[] \\ fs[]
  \\ TRY (
    CONV_TAC(LAND_CONV(REWR_CONV(GSYM PAIR)))
    \\ rw[section_labels_sec_length,sec_length_sum_line_len,MAP_REVERSE,SUM_REVERSE]
    \\ NO_TAC)
  \\ TRY (
    first_x_assum match_mp_tac \\ fs[]
    \\ spose_not_then strip_assume_tac
    \\ Cases_on`xs` \\ fs[lab_len_pos_ok_def]
    \\ Cases_on`h` \\ fs[line_lab_len_pos_ok_def] )
  \\ Cases_on`aux` \\ fs[]
  \\ Cases_on`h` \\ fs[section_labels_append,MAP_REVERSE,SUM_REVERSE,add_nop_def,section_labels_def]
  \\ first_x_assum match_mp_tac
  \\ fs[lab_len_pos_ok_append,lab_len_pos_ok_def,line_lab_len_pos_ok_def,EVEN_ADD]
  \\ (conj_tac >- metis_tac[])
  \\ spose_not_then strip_assume_tac
  \\ Cases_on`xs` \\ fs[lab_len_pos_ok_def]
  \\ Cases_on`h` \\ fs[line_lab_len_pos_ok_def]
  \\ fs[EVEN_ADD]
  \\ metis_tac[]
QED

Theorem pad_code_compute_labels:
   ∀pos code acc.
    EVERY sec_label_one code ∧
    (LENGTH nop ≠ 1 ⇒ EVERY sec_label_zero code) ∧
    EVERY sec_label_prefix_zero code ∧
    all_lab_len_pos_ok pos code
    ⇒
    compute_labels_alt pos (pad_code nop code) acc =
    compute_labels_alt pos code acc
Proof
  recInduct compute_labels_alt_ind
  \\ rw[compute_labels_alt_def,pad_code_def,all_lab_len_pos_ok_def]
  \\ fs[sec_length_sum_line_len,sec_label_zero_def]
  \\ rpt(pairarg_tac \\ fs[])
  \\ qspecl_then[`pos`,`lines`,`[]`]mp_tac section_labels_sec_length \\ rw[]
  \\ `SUM (MAP line_len (pad_section nop lines [])) =
      SUM (MAP line_len lines)`
  by (
    Cases_on`LENGTH nop = 1` \\ fs[]
    >- simp[line_len_pad_section]
    \\ simp[line_len_pad_section0] )
  \\ qspecl_then[`pos`,`pad_section nop lines []`,`[]`]mp_tac section_labels_sec_length \\ rw[]
  \\ fs[sec_length_sum_line_len]
  \\ qspecl_then[`nop`,`lines`,`[]`,`pos`,`[]`]mp_tac pad_section_labels
  \\ fs[lab_len_pos_ok_def]
  \\ impl_tac
  >- (
    spose_not_then strip_assume_tac
    \\ Cases_on`lines` \\ fs[]
    \\ Cases_on`h` \\ fs[label_prefix_zero_cons] )
  \\ simp[]
QED

Theorem enc_lines_again_all_enc_ok_pre[local]:
  ∀labs ffis pos enc lines acc ok res ok' c.
  enc_lines_again labs ffis pos enc lines (acc,ok) = (res,ok') ∧
  EVERY (line_ok_pre c) lines ∧ EVERY (line_ok_pre c) acc ⇒
  EVERY (line_ok_pre c) res
Proof
  recInduct enc_lines_again_ind>>rw[enc_lines_again_def]>>
  rw[EVERY_REVERSE]>>fs[line_ok_pre_def]
QED

Theorem enc_secs_again_all_enc_ok_pre[local]:
  ∀pos labs ffis enc ls res ok c.
  enc_secs_again pos labs ffis enc ls = (res,ok) ∧ all_enc_ok_pre c ls ⇒
  all_enc_ok_pre c res
Proof
  ho_match_mp_tac enc_secs_again_ind>>rw[enc_secs_again_def]>>
  rw[]>>
  rpt (pairarg_tac>>fs[])>>
  rw[]>>
  match_mp_tac enc_lines_again_all_enc_ok_pre>>asm_exists_tac>>fs[]
QED

Theorem line_ok_pre_add_nop[local]:
  EVERY (line_ok_pre c) xs ⇒
  EVERY (line_ok_pre c) (add_nop nop xs)
Proof
  Induct_on`xs`>>EVAL_TAC>>Cases>>fs[]>>rw[]>>EVAL_TAC>>fs[line_ok_pre_def]
QED

Theorem line_ok_pre_pad_section[local]:
  ∀nop xs acc c.
  EVERY (line_ok_pre c) xs ∧ EVERY (line_ok_pre c) acc ⇒
  EVERY (line_ok_pre c) (pad_section nop xs acc)
Proof
  ho_match_mp_tac pad_section_ind>>rw[pad_section_def]>>
  fs[EVERY_REVERSE]>>
  first_x_assum match_mp_tac>>fs[line_ok_pre_def]>>
  metis_tac[line_ok_pre_add_nop]
QED

Theorem all_enc_ok_pre_pad_code[local]:
  ∀nop code c.
  all_enc_ok_pre c code ⇒
  all_enc_ok_pre c (pad_code nop code)
Proof
  ho_match_mp_tac pad_code_ind>>rw[]>>EVAL_TAC>>rw[]>>
  rfs[]>>
  match_mp_tac line_ok_pre_pad_section>>fs[]
QED

Theorem all_enc_ok_pre_lines_upd_lab_len[local]:
  ∀n lines acc.
  EVERY (line_ok_pre c) lines ∧
  EVERY (line_ok_pre c) acc ⇒
  EVERY (line_ok_pre c) (FST (lines_upd_lab_len n lines acc))
Proof
  ho_match_mp_tac lines_upd_lab_len_ind>>rw[lines_upd_lab_len_def]>>
  fs[EVERY_REVERSE,line_ok_pre_def]
QED

Theorem all_enc_ok_pre_upd_lab_len[local]:
  ∀n code.
  all_enc_ok_pre c code ⇒
  all_enc_ok_pre c (upd_lab_len n code)
Proof
  ho_match_mp_tac upd_lab_len_ind>>rw[]>> EVAL_TAC>>fs[]>>
  pairarg_tac \\ fs[] \\
  qspecl_then[`n`,`lines`,`[]`]mp_tac all_enc_ok_pre_lines_upd_lab_len
  \\ rw[]
QED

Theorem EXP_IMP_ZERO_LT[local]:
  (2n ** y = x) ⇒ 0 < x
Proof
  metis_tac[bitTheory.TWOEXP_NOT_ZERO,NOT_ZERO_LT_ZERO]
QED

Theorem line_ok_alignment:
   ∀c labs ffis pos line.
   enc_ok c
   ∧ line_ok c labs ffis pos line
   ∧ ODD (line_length line)
   ⇒ c.code_alignment = 0
Proof
  ho_match_mp_tac line_ok_ind
  \\ srw_tac[][line_ok_def,line_length_def,LET_THM]
  \\ full_simp_tac(srw_ss())[enc_ok_def]
  \\ TRY(Cases_on`b`)
  \\ fs(bool_case_eq_thms) \\ imp_res_tac lab_lookup_IMP \\ rw[]
  \\ rename1 `asm_ok b c`
  \\ qpat_x_assum `!w. xxx /\ yyy` (qspec_then `b` mp_tac)
  \\ full_simp_tac(srw_ss())[enc_with_nop_thm]
  \\ rveq >> full_simp_tac(srw_ss())[]
  \\ srw_tac[][]
  \\ spose_not_then (assume_tac o MATCH_MP (#2(EQ_IMP_RULE (SPEC_ALL EXP2_EVEN))))
  \\ rev_full_simp_tac(srw_ss())[LENGTH_FLAT_REPLICATE]
  \\ full_simp_tac(srw_ss())[ODD_ADD,ODD_EVEN,EVEN_MULT]
  \\ imp_res_tac EXP_IMP_ZERO_LT
  \\ imp_res_tac MOD_EQ_0_DIVISOR
  \\ full_simp_tac(srw_ss())[EVEN_MULT]
QED

Theorem has_odd_inst_alignment:
   ∀c labs ffis pos code.
   enc_ok c
   ∧ all_enc_ok c labs ffis pos code
   ∧ has_odd_inst code
   ⇒ c.code_alignment = 0
Proof
  ho_match_mp_tac all_enc_ok_ind
  \\ simp[all_enc_ok_def,has_odd_inst_def]
  \\ srw_tac[][] \\ full_simp_tac(srw_ss())[]
  \\ metis_tac[line_ok_alignment,ODD_EVEN]
QED

Theorem remove_labels_loop_thm[local]:
  ∀n c init_pos init_labs ffis code code2 labs.
    remove_labels_loop n c init_pos init_labs ffis code = SOME (code2,labs) ∧
    EVERY sec_ends_with_label code ∧
    EVERY sec_labels_ok code ∧
    ALL_DISTINCT (MAP Section_num code) ∧
    EVERY (ALL_DISTINCT o extract_labels o Section_lines) code ∧
    DISJOINT (domain init_labs) (set (MAP Section_num code)) ∧
    (* TODO this is stronger:
      get_labels code ⊆ get_code_labels code ∪ labs_domain init_labs ∧
    *)
    restrict_nonzero (get_labels code) ⊆ get_code_labels code ∪ labs_domain init_labs ∧
    all_enc_ok_pre c code ∧ (* new loop invariant *)
    all_encd0 c.encode code ∧
    enc_ok c ∧
    EVEN init_pos ∧
    (!l1 l2. OPTION_ALL EVEN (lab_lookup l1 l2 init_labs))
    ⇒
    all_enc_ok_pre c code2 ∧
    EVERY sec_labels_ok code2 ∧
    all_enc_ok c labs ffis init_pos code2 /\
    code_similar code code2 /\
    (has_odd_inst code2 ⇒ c.code_alignment = 0) /\
    (!l1 l2 x. lab_lookup l1 l2 labs = SOME x ==> EVEN x) /\
    (!l1 l2 x. lab_lookup l1 l2 init_labs = SOME x ==>
               lab_lookup l1 l2 labs = SOME x) /\
    !l1 l2 x2.
      loc_to_pc l1 l2 code = SOME x2 ==>
      lab_lookup l1 l2 labs = SOME (pos_val x2 init_pos code2)
Proof
  HO_MATCH_MP_TAC remove_labels_loop_ind  >> rpt gen_tac >> strip_tac
  >> simp[Once remove_labels_loop_def]
  >> rpt gen_tac
  >> pairarg_tac \\ fs []
  >> reverse IF_CASES_TAC >> full_simp_tac(srw_ss())[]
  >> strip_tac >> rveq THEN1
   (   fs[]
    >> last_x_assum mp_tac
    >> impl_tac >- (
      srw_tac[][]
      >- (
        match_mp_tac enc_secs_again_ends_with_label
        \\ metis_tac[] )
      >- (match_mp_tac enc_secs_again_sec_labels_ok>>metis_tac[])
      >- (metis_tac[code_similar_MAP_Section_num,enc_secs_again_IMP_similar])
      >- (fs[GSYM ALL_EL_MAP]
          \\ metis_tac[enc_secs_again_IMP_similar,code_similar_extract_labels])
      >- (metis_tac[code_similar_MAP_Section_num,enc_secs_again_IMP_similar])
      >- (metis_tac[code_similar_get_labels, code_similar_get_code_labels, enc_secs_again_IMP_similar])
      >- (match_mp_tac enc_secs_again_all_enc_ok_pre>>metis_tac[])
      >- (match_mp_tac enc_secs_again_encd0 \\ metis_tac[] ))
    >> simp[] >> strip_tac >> fs []
    >> drule enc_secs_again_IMP_similar
    >> metis_tac [code_similar_trans,code_similar_loc_to_pc])
  \\ pairarg_tac \\ fs []
  \\ rpt var_eq_tac \\ fs []
  \\ qmatch_goalsub_abbrev_tac`_ ∧ all_enc_ok c labs ffis _ (pad_code nop sec_list) ∧ _`
  \\ qmatch_assum_abbrev_tac`enc_secs_again _ labs0 ffis enc code = (code1,T)`
  \\ qpat_x_assum`Abbrev(code1 = _)`kall_tac
  \\ `all_encd0 enc code1` by imp_res_tac enc_secs_again_encd0
  \\ qmatch_assum_abbrev_tac`enc_secs_again _ labs ffis enc code2 = (sec_list,T)`
  \\ `EVERY sec_label_one code2` by metis_tac[upd_lab_len_label_one]
  \\ `all_encd0 enc code2` by metis_tac[upd_lab_len_encd0,enc_secs_again_encd0]
  \\ `all_encd enc labs ffis init_pos sec_list` by metis_tac[enc_secs_again_encd]
  \\ `LENGTH nop ≠ 1 ⇒
      EVERY (sec_aligned (LENGTH nop)) sec_list ∧
      EVERY sec_label_zero sec_list`
  by (
    strip_tac
    \\ qmatch_assum_abbrev_tac`enc_ok c`
    \\ `c.code_alignment ≠ 0`
    by ( strip_tac \\ fs[enc_ok_def] )
    \\ `EVERY sec_ends_with_label code1`
    by metis_tac[enc_secs_again_ends_with_label]
    \\ `EVERY sec_label_zero code2`
    by (
      simp[Abbr`code2`]
      \\ match_mp_tac (GEN_ALL upd_lab_len_encd0_label_zero)
      \\ asm_exists_tac \\ fs[] )
    \\ reverse conj_tac
    >- metis_tac[enc_secs_again_label_zero]
    \\ match_mp_tac enc_secs_again_aligned
    \\ fs[enc_ok_def] \\ rfs[]
    \\ CONV_TAC(RESORT_EXISTS_CONV(sort_vars["enc"]))
    \\ qexists_tac`enc` \\ simp[]
    \\ asm_exists_tac \\ simp[]
    \\ simp[Abbr`nop`]
    \\ match_mp_tac all_encd0_aligned
    \\ fs[enc_ok_def]
    \\ metis_tac[])
  \\ `EVERY sec_label_one sec_list` by metis_tac[enc_secs_again_label_one]
  \\ `all_length_leq sec_list` by metis_tac[all_encd_length_leq]
  \\ `EVERY sec_label_prefix_zero code2`
  by (
    simp[Abbr`code2`]
    \\ match_mp_tac upd_lab_len_label_prefix_zero
    \\ simp[]
    \\ match_mp_tac enc_secs_again_ends_with_label
    \\ asm_exists_tac \\ fs[])
  \\ `EVERY sec_label_prefix_zero sec_list`
  by metis_tac[enc_secs_again_label_prefix_zero]
  \\ `all_lab_len_pos_ok init_pos sec_list`
  by metis_tac[enc_secs_again_pos_ok,upd_lab_len_pos_ok]
  (* all_enc_ok_pre *)
  \\ conj_asm1_tac
  >-
    (match_mp_tac all_enc_ok_pre_pad_code>>
    match_mp_tac enc_secs_again_all_enc_ok_pre>>asm_exists_tac>>
    fs[Abbr`code2`]>>
    match_mp_tac all_enc_ok_pre_upd_lab_len>>
    match_mp_tac enc_secs_again_all_enc_ok_pre>>asm_exists_tac>>fs[])
  (* sec_labels_ok *)
  \\ conj_asm1_tac >-
     metis_tac[enc_secs_again_sec_labels_ok,upd_lab_len_sec_labels_ok,pad_code_sec_labels_ok]
  (* all_enc_ok *)
  \\ conj_asm1_tac
  >- (
    match_mp_tac all_enc_ok_pre_light_imp_all_enc_ok \\ fs[]
    \\ conj_asm1_tac
    >- (
      match_mp_tac all_enc_with_nop_pad_code
      \\ fs[enc_ok_def]
      \\ first_x_assum(CHANGED_TAC o SUBST1_TAC o SYM)
      \\ simp[] )
    \\ conj_tac
    >- (
      match_mp_tac even_labels_ends_imp_strong
      \\ reverse conj_asm2_tac
      >- metis_tac[enc_secs_again_ends_with_label,upd_lab_len_ends_with_label,
                   pad_code_ends_with_label,all_enc_with_nop_label_zero]
      \\ match_mp_tac label_zero_pos_ok_even_labels \\ fs[]
      \\ match_mp_tac all_lab_len_pos_ok_pad_code \\ fs[])
    \\ conj_tac >- (
      (* TODO: this is slightly weird: zero_labs_acc_exist is moved upwards *)
      fs[zero_labs_acc_exist_eq]>>
      `get_labels (pad_code nop sec_list) = get_labels code` by
        metis_tac[code_similar_pad_code, code_similar_get_labels,
          code_similar_refl, code_similar_upd_lab_len,enc_secs_again_IMP_similar]>>
      fs[]>>
      match_mp_tac enc_secs_again_all_labs_exist
      \\ asm_exists_tac \\ simp[]
      \\ rw[all_labs_exist_get_labels]
      \\ `MAP Section_num code2 = MAP Section_num code`
      by metis_tac[code_similar_MAP_Section_num,
                   enc_secs_again_IMP_similar,
                   code_similar_upd_lab_len]
      \\ qspecl_then[`init_pos`,`code2`,`init_labs`]mp_tac labs_domain_compute_labels_alt
      \\ impl_tac >- metis_tac[]
      \\ simp[] \\ strip_tac \\
      `get_labels code2 = get_labels code ∧ get_code_labels code2 = get_code_labels code`
      by
        (qspecl_then[`code2`,`code1`]mp_tac code_similar_get_code_labels
        \\ impl_tac >- metis_tac[code_similar_upd_lab_len,code_similar_refl]
        \\ rw[] \\ simp[Abbr`code2`]
        \\ metis_tac [enc_secs_again_IMP_similar, code_similar_get_code_labels, code_similar_get_labels])>>
      simp[]>>
      `get_labels code = restrict_zero (get_labels code) ∪ restrict_nonzero (get_labels code)` by
      (fs[EXTENSION,FORALL_PROD,backendPropsTheory.restrict_zero_def,backendPropsTheory.restrict_nonzero_def]>>
      metis_tac[])>>
      pop_assum SUBST1_TAC>>fs[]>>
      metis_tac[SUBSET_TRANS,SUBSET_UNION])
    \\ match_mp_tac offset_ok_pad_code \\ fs[]
    \\ metis_tac[enc_secs_again_offset_ok])
  \\ conj_asm1_tac
  THEN1 (imp_res_tac enc_secs_again_IMP_similar \\
         metis_tac [code_similar_trans,code_similar_sym,code_similar_upd_lab_len,code_similar_pad_code])
  \\ conj_tac THEN1
   (strip_tac
    \\ match_mp_tac has_odd_inst_alignment
    \\ asm_exists_tac \\ srw_tac[][]
    \\ asm_exists_tac \\ srw_tac[][])
  \\ drule pad_code_compute_labels
  \\ disch_then(qspecl_then[`nop`,`init_pos`,`init_labs`]mp_tac)
  \\ impl_tac >- fs[]
  \\ drule enc_secs_again_compute_labels \\ fs[]
  \\ rw [Abbr`labs`]
  \\ qhdtm_assum`compute_labels_alt`sym_sub_tac
  THEN1 (
    match_mp_tac all_enc_ok_lab_lookup_even>>
    first_assum (match_exists_tac o concl)>>fs[]>>
    CONV_TAC(RESORT_EXISTS_CONV List.rev)
    \\ qexists_tac`init_labs`
    \\ asm_exists_tac \\ fs[]
    \\ fs[lab_lookup_def]
    \\ metis_tac[OPTION_ALL_def])
  THEN1 (
    fs[IN_DISJOINT]>>
    first_assum (fn th => mp_tac (SIMP_RULE std_ss [lab_lookup_def] th))>>
    CASE_TAC>> rw[]>>
    fs[domain_lookup]>>
    metis_tac[lab_lookup_compute_labels_alt_ignore,code_similar_MAP_Section_num]
  )
  \\ fs [] \\ match_mp_tac (lab_lookup_compute_labels_test |> GEN_ALL)
  \\ fs[GSYM PULL_EXISTS]
  \\ conj_tac
    >- metis_tac[code_similar_MAP_Section_num,code_similar_pad_code]
  \\ conj_tac >- (
    fs[GSYM ALL_EL_MAP]
    \\ metis_tac[code_similar_extract_labels,code_similar_pad_code] )
  \\ CONJ_TAC >- metis_tac[]
  \\ qpat_x_assum `_ = SOME x2` (fn th => fs [GSYM th])
  \\ match_mp_tac code_similar_loc_to_pc
  \\ match_mp_tac code_similar_sym
  \\ match_mp_tac code_similar_pad_code
  \\ imp_res_tac enc_secs_again_IMP_similar
  \\ fs [code_similar_upd_lab_len,Abbr`code2`]
  \\ metis_tac [code_similar_trans]
QED

Theorem loc_to_pc_enc_sec_list[simp]:
   ∀l1 l2 code.
     loc_to_pc l1 l2 (enc_sec_list e code) = loc_to_pc l1 l2 code
Proof
  simp[enc_sec_list_def]
  >> (ho_match_mp_tac loc_to_pc_ind
  >> srw_tac[][]
  >> srw_tac[][Once loc_to_pc_def,enc_sec_def]
  >> srw_tac[][Once loc_to_pc_def,SimpRHS]
  >> match_mp_tac EQ_SYM
  >> BasicProvers.TOP_CASE_TAC
  >- full_simp_tac(srw_ss())[]
  >> simp[]
  >> IF_CASES_TAC
  >- full_simp_tac(srw_ss())[enc_line_def]
  >> IF_CASES_TAC
  >- (
    Cases_on`h`>>full_simp_tac(srw_ss())[enc_line_def]
    >> rev_full_simp_tac(srw_ss())[enc_sec_def] >> full_simp_tac(srw_ss())[]
    >> metis_tac [])
  >> IF_CASES_TAC
  >- ( Cases_on`h`>>full_simp_tac(srw_ss())[enc_line_def,LET_THM] )
  >> IF_CASES_TAC
  >- ( Cases_on`h`>>full_simp_tac(srw_ss())[enc_line_def,LET_THM] )
  >> full_simp_tac(srw_ss())[] >> rev_full_simp_tac(srw_ss())[enc_sec_def]
  >> BasicProvers.TOP_CASE_TAC >> full_simp_tac(srw_ss())[])
QED

Theorem all_enc_ok_pre_enc_sec_list[local]:
  ∀code enc c.
  all_enc_ok_pre c code ⇒
  all_enc_ok_pre c (enc_sec_list enc code)
Proof
  fs[enc_sec_list_def]>>Induct>>fs[]>>
  Cases>>fs[enc_sec_def]>>rw[]>>
  Induct_on`l`>>fs[]>>Cases>>fs[enc_line_def,line_ok_pre_def]
QED

Theorem remove_labels_thm:
   remove_labels clock conf init_pos init_labs ffi_names code = SOME (code2,labs) /\
   enc_ok conf /\
   EVERY sec_ends_with_label code /\
   EVERY sec_labels_ok code /\
   ALL_DISTINCT (MAP Section_num code) /\
   EVERY (ALL_DISTINCT o extract_labels o Section_lines) code /\
   DISJOINT (domain init_labs) (set (MAP Section_num code)) ∧
   restrict_nonzero (get_labels code) ⊆ get_code_labels code ∪ labs_domain init_labs ∧
   all_enc_ok_pre conf code /\
   EVEN init_pos ∧
   (!l1 l2. OPTION_ALL EVEN (lab_lookup l1 l2 init_labs)) ==>
   all_enc_ok conf labs ffi_names init_pos code2 /\
   code_similar code code2 /\
   (has_odd_inst code2 ⇒ conf.code_alignment = 0) /\
   (!l1 l2 x. lab_lookup l1 l2 labs = SOME x ==> EVEN x) /\
   (!l1 l2 x. lab_lookup l1 l2 init_labs = SOME x ==>
              lab_lookup l1 l2 labs = SOME x) /\
   !l1 l2 x2.
     loc_to_pc l1 l2 code = SOME x2 ==>
     lab_lookup l1 l2 labs = SOME (pos_val x2 init_pos code2)
Proof
  simp[remove_labels_def]
  >> strip_tac
  >> drule (GEN_ALL remove_labels_loop_thm)
  >> impl_tac
  >- (
    simp[enc_sec_list_encd0,all_enc_ok_pre_enc_sec_list]
    \\ conj_tac
    >- ( match_mp_tac enc_sec_list_ends_with_label \\ fs[])
    \\ conj_tac
    >- ( match_mp_tac enc_sec_list_sec_labels_ok \\ fs[])
    \\ conj_tac
    >- ( metis_tac[code_similar_enc_sec_list,code_similar_refl,
                   code_similar_MAP_Section_num] )
    \\ conj_tac
    >- (
      fs[GSYM ALL_EL_MAP]
      \\ metis_tac[code_similar_enc_sec_list,code_similar_refl,
                   code_similar_extract_labels])
    >>
       metis_tac[code_similar_enc_sec_list,code_similar_MAP_Section_num,
                 code_similar_get_code_labels, code_similar_get_labels,
                 code_similar_refl])
  >> strip_tac >> simp[] >> full_simp_tac(srw_ss())[]
  >> rw [] >> res_tac
QED

Theorem compute_labels_alt_domain_labs:
   ∀pos code labs.
     domain (compute_labels_alt pos code labs) =
     IMAGE FST (get_code_labels code) ∪ domain labs
Proof
  recInduct lab_to_targetTheory.compute_labels_alt_ind
  \\ rw[lab_to_targetTheory.compute_labels_alt_def]
  \\ pairarg_tac \\ fs[]
  \\ simp[labPropsTheory.get_code_labels_cons]
  \\ fs[labPropsTheory.sec_get_code_labels_def]
  \\ simp[GSYM IMAGE_COMPOSE, o_DEF]
  \\ simp[Once EXTENSION, PULL_EXISTS]
  \\ metis_tac[]
QED

Theorem remove_labels_loop_domain_labs:
   ∀a b c d e f g h. remove_labels_loop a b c d e f = SOME (g,h) ⇒
   domain h = IMAGE FST (get_code_labels f) ∪ domain d
Proof
   recInduct lab_to_targetTheory.remove_labels_loop_ind
   \\ rw[]
   \\ pop_assum mp_tac
   \\ simp[Once lab_to_targetTheory.remove_labels_loop_def]
   \\ pairarg_tac \\ fs[]
   \\ pairarg_tac \\ fs[]
   \\ reverse IF_CASES_TAC \\ fs[]
   >- (
     strip_tac \\ fs[]
     \\ imp_res_tac enc_secs_again_IMP_similar
     \\ metis_tac[code_similar_get_code_labels])
   \\ strip_tac
   \\ rveq
   \\ simp[compute_labels_alt_domain_labs]
   \\ metis_tac[
     code_similar_upd_lab_len,
     code_similar_get_code_labels,
     enc_secs_again_IMP_similar]
QED

Theorem remove_labels_domain_labs:
   remove_labels c t k init_labs f p = SOME (q,labs) ⇒
   domain labs = IMAGE FST (get_code_labels p) ∪ domain init_labs
Proof
  rw[lab_to_targetTheory.remove_labels_def]
  \\ imp_res_tac remove_labels_loop_domain_labs
  \\ simp[]
  \\ metis_tac[code_similar_enc_sec_list,
               code_similar_refl,
               code_similar_get_code_labels]
QED

