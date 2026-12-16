(*
  Layout facts about the assembler (lab_to_target): the bytes of every
  item of the annotated program encode its code, padded with nops, and
  the final check fixes the code of every item at its position and the
  positions of all labels.
*)
Theory lab_to_target_layoutProof
Ancestors
  labLang labSem labProps lab_to_target asm asmProps
Libs
  preamble

(* -- the bytes of every item encode its code, followed by nops -- *)

Definition bytes_ok_def:
  bytes_ok c A code bs ⇔
    ∃n. bs = enc_code c A code ++ FLAT (REPLICATE n (c.encode (Inst Skip)))
End

Definition ablock_wf_def:
  ablock_wf c A (ABlock lo xs (t,ta,tb,pl) cs) ⇔
    EVERY (λ(i,a,bs). bytes_ok c A a bs) xs ∧ bytes_ok c A ta tb
End

Definition asec_wf_def:
  asec_wf c A (ASec k pad bs md) ⇔
    (pad = [] ∨ pad = c.encode (Inst Skip)) ∧ EVERY (ablock_wf c A) bs
End

Theorem bytes_ok_enc[local]:
  bytes_ok c A a (enc_code c A a)
Proof
  simp[bytes_ok_def] \\ qexists_tac `0` \\ simp[]
QED

Theorem pad_nops_bytes_ok[local]:
  bytes_ok c A a (pad_nops (c.encode (Inst Skip)) len (enc_code c A a))
Proof
  rw[pad_nops_def, bytes_ok_enc] \\ simp[bytes_ok_def] \\ metis_tac[]
QED

Theorem upd_bytes_ok[local]:
  bytes_ok c A a bs ⇒
  bytes_ok c A a1 (upd_bytes c A (c.encode (Inst Skip)) a1 a bs)
Proof
  rw[upd_bytes_def] \\ simp[pad_nops_bytes_ok, bytes_ok_enc]
QED

Theorem upd_instrs_wf[local]:
  ∀c A nop ffis labs lps pos xs xs1 lps1 pos1 ch.
    upd_instrs c A nop ffis labs lps pos xs = (xs1,lps1,pos1,ch) ∧
    nop = c.encode (Inst Skip) ∧
    EVERY (λ(i,a,bs). bytes_ok c A a bs) xs ⇒
    EVERY (λ(i,a,bs). bytes_ok c A a bs) xs1
Proof
  ho_match_mp_tac upd_instrs_ind \\ rw[upd_instrs_def]
  \\ rpt (pairarg_tac \\ gvs[]) \\ simp[upd_bytes_ok]
QED

Theorem upd_blocks_wf[local]:
  ∀c A nop ffis labs lps pos bs bs1 lps1 pos1 ch.
    upd_blocks c A nop ffis labs lps pos bs = (bs1,lps1,pos1,ch) ∧
    nop = c.encode (Inst Skip) ∧ EVERY (ablock_wf c A) bs ⇒
    EVERY (ablock_wf c A) bs1
Proof
  ho_match_mp_tac upd_blocks_ind \\ rw[upd_blocks_def]
  \\ rpt (pairarg_tac \\ gvs[]) \\ gvs[ablock_wf_def, upd_bytes_ok]
  \\ drule upd_instrs_wf \\ simp[]
QED

Theorem upd_secs_wf[local]:
  ∀c A nop ffis labs lps pos ss ss1 ch.
    upd_secs c A nop ffis labs lps pos ss = (ss1,ch) ∧
    nop = c.encode (Inst Skip) ∧ EVERY (asec_wf c A) ss ⇒
    EVERY (asec_wf c A) ss1
Proof
  ho_match_mp_tac upd_secs_ind \\ rw[upd_secs_def]
  \\ rpt (pairarg_tac \\ gvs[]) \\ gvs[asec_wf_def, sec_pad_def]
  \\ drule upd_blocks_wf \\ rw[]
QED

Theorem remove_labels_loop_wf[local]:
  ∀clock c A nop ffis pos init_labs aprog aprog1 labs.
    remove_labels_loop clock c A nop ffis pos init_labs aprog =
      SOME (aprog1, labs) ∧
    nop = c.encode (Inst Skip) ∧ EVERY (asec_wf c A) aprog ⇒
    EVERY (asec_wf c A) aprog1
Proof
  ho_match_mp_tac remove_labels_loop_ind \\ rpt gen_tac \\ strip_tac
  \\ rpt gen_tac
  \\ once_rewrite_tac [remove_labels_loop_def] \\ simp[]
  \\ Cases_on `upd_secs c A nop ffis (compute_labels pos aprog init_labs)
                 (MAP FST (prog_lits pos aprog)) pos aprog`
  \\ rename1 `_ = (aprog2, ch)`
  \\ strip_tac \\ drule upd_secs_wf \\ simp[]
  \\ strip_tac \\ gvs[AllCaseEqs()]
QED

Theorem bytes_ok_nil[local]:
  bytes_ok c A (Asms []) []
Proof
  simp[bytes_ok_def, enc_code_def, enc_asms_def] \\ qexists_tac `0` \\ simp[]
QED

Theorem init_instrs_wf[local]:
  ∀xs. EVERY (λ(i,a,bs). bytes_ok c A a bs) (init_instrs xs)
Proof
  Induct \\ simp[init_instrs_def, bytes_ok_nil]
QED

Theorem init_blocks_wf[local]:
  ∀ls bs. EVERY (ablock_wf c A) (init_blocks A ls bs)
Proof
  Induct_on `bs` \\ simp[init_blocks_def]
  \\ Cases \\ rw[init_blocks_def, ablock_wf_def, init_instrs_wf, bytes_ok_nil]
QED

Theorem init_sec_wf[local]:
  asec_wf c A (init_sec A s)
Proof
  Cases_on `s` \\ simp[init_sec_def, asec_wf_def, init_blocks_wf]
QED

Theorem remove_labels_wf:
  remove_labels clock c A pos labs ffis prog = SOME (aprog,labs') ⇒
  EVERY (asec_wf c A) aprog
Proof
  rw[remove_labels_def, AllCaseEqs()]
  \\ drule remove_labels_loop_wf
  \\ simp[EVERY_MAP, init_sec_wf]
QED

(* -- erasing the bytes gives back the program -- *)

Definition erase_ablock_def:
  erase_ablock (ABlock lo xs (t,ta,tb,pl) cs) = Block lo (MAP FST xs) t cs
End

Definition erase_asec_def:
  erase_asec (ASec k pad bs md) = Section k (MAP erase_ablock bs) md
End

Theorem erase_asec_num[simp]:
  Section_num (erase_asec s) = asec_num s
Proof
  Cases_on `s` \\ simp[erase_asec_def]
QED

Theorem upd_instrs_erase[local]:
  ∀c A nop ffis labs lps pos xs xs1 lps1 pos1 ch.
    upd_instrs c A nop ffis labs lps pos xs = (xs1,lps1,pos1,ch) ⇒
    MAP FST xs1 = MAP FST xs
Proof
  ho_match_mp_tac upd_instrs_ind \\ rw[upd_instrs_def]
  \\ rpt (pairarg_tac \\ gvs[])
QED

Theorem upd_blocks_erase[local]:
  ∀c A nop ffis labs lps pos bs bs1 lps1 pos1 ch.
    upd_blocks c A nop ffis labs lps pos bs = (bs1,lps1,pos1,ch) ⇒
    MAP erase_ablock bs1 = MAP erase_ablock bs
Proof
  ho_match_mp_tac upd_blocks_ind \\ rw[upd_blocks_def]
  \\ rpt (pairarg_tac \\ gvs[])
  \\ imp_res_tac upd_instrs_erase \\ gvs[erase_ablock_def]
QED

Theorem upd_secs_erase[local]:
  ∀c A nop ffis labs lps pos ss ss1 ch.
    upd_secs c A nop ffis labs lps pos ss = (ss1,ch) ⇒
    MAP erase_asec ss1 = MAP erase_asec ss
Proof
  ho_match_mp_tac upd_secs_ind \\ rw[upd_secs_def]
  \\ rpt (pairarg_tac \\ gvs[])
  \\ imp_res_tac upd_blocks_erase \\ gvs[erase_asec_def]
QED

Theorem remove_labels_loop_erase[local]:
  ∀clock c A nop ffis pos init_labs aprog aprog1 labs.
    remove_labels_loop clock c A nop ffis pos init_labs aprog =
      SOME (aprog1, labs) ⇒
    MAP erase_asec aprog1 = MAP erase_asec aprog
Proof
  ho_match_mp_tac remove_labels_loop_ind \\ rpt gen_tac \\ strip_tac
  \\ rpt gen_tac
  \\ once_rewrite_tac [remove_labels_loop_def] \\ simp[]
  \\ Cases_on `upd_secs c A nop ffis (compute_labels pos aprog init_labs)
                 (MAP FST (prog_lits pos aprog)) pos aprog`
  \\ rename1 `_ = (aprog2, ch)`
  \\ imp_res_tac upd_secs_erase
  \\ rw[] \\ gvs[]
QED

Theorem MAP_FST_init_instrs[local]:
  ∀xs. MAP FST (init_instrs xs) = xs
Proof
  Induct \\ simp[init_instrs_def]
QED

Theorem erase_init_blocks[local]:
  ∀ls bs. MAP erase_ablock (init_blocks A ls bs) = bs
Proof
  Induct_on `bs` \\ simp[init_blocks_def]
  \\ Cases \\ rw[init_blocks_def, erase_ablock_def, MAP_FST_init_instrs]
QED

Theorem erase_init_sec[local,simp]:
  erase_asec (init_sec A s) = s
Proof
  Cases_on `s` \\ simp[init_sec_def, erase_asec_def, erase_init_blocks]
QED

Theorem remove_labels_erase:
  remove_labels clock c A pos labs ffis prog = SOME (aprog,labs') ⇒
  MAP erase_asec aprog = prog ∧ labs' = compute_labels pos aprog labs
Proof
  rw[remove_labels_def, AllCaseEqs(), check_aprog_def]
  \\ imp_res_tac remove_labels_loop_erase
  \\ gvs[MAP_MAP_o, o_DEF]
QED

Theorem compute_labels_domain:
  ∀pos aprog labs.
    domain (compute_labels pos aprog labs) =
    set (MAP asec_num aprog) ∪ domain labs
Proof
  ho_match_mp_tac compute_labels_ind \\ rw[compute_labels_def]
  \\ pairarg_tac \\ gvs[] \\ rw[EXTENSION] \\ metis_tac[]
QED

(* -- layouts: a predicate on every item, given its position --

   The predicate on a terminator item also sees the pool after it. *)

Definition instrs_lay_def:
  (instrs_lay P q [] ⇔ T) ∧
  (instrs_lay P q ((i,a,bs)::xs) ⇔
     P q (i,a,bs) ∧ instrs_lay P (q + LENGTH bs) xs)
End

Definition blocks_lay_def:
  (blocks_lay P Q q [] ⇔ T) ∧
  (blocks_lay P Q q (ABlock lo xs (t,ta,tb,pl) cs :: bs) ⇔
     instrs_lay P q xs ∧ Q (q + instrs_length xs) (t,ta,tb,pl) ∧
     blocks_lay P Q (q + instrs_length xs + LENGTH tb + LENGTH (FLAT pl)) bs)
End

Definition secs_lay_def:
  (secs_lay R pos [] ⇔ T) ∧
  (secs_lay R pos (ASec k pad bs md :: rest) ⇔
     R (pos + LENGTH pad) (ASec k pad bs md) ∧
     secs_lay R (pos + LENGTH pad + blocks_length bs) rest)
End

Theorem instrs_lay_mono:
  ∀P q xs. instrs_lay P q xs ∧ (∀q x. P q x ⇒ P' q x) ⇒ instrs_lay P' q xs
Proof
  Induct_on `xs` \\ simp[instrs_lay_def] \\ rpt gen_tac \\ PairCases_on `h`
  \\ simp[instrs_lay_def] \\ metis_tac[]
QED

Theorem blocks_lay_mono:
  ∀P Q q bs.
    blocks_lay P Q q bs ∧ (∀q x. P q x ⇒ P' q x) ∧ (∀q x. Q q x ⇒ Q' q x) ⇒
    blocks_lay P' Q' q bs
Proof
  Induct_on `bs` \\ simp[blocks_lay_def] \\ Cases \\ PairCases_on `p`
  \\ simp[blocks_lay_def] \\ metis_tac[instrs_lay_mono]
QED

Theorem secs_lay_mono:
  ∀R pos ss. secs_lay R pos ss ∧ (∀q s. R q s ⇒ R' q s) ⇒ secs_lay R' pos ss
Proof
  Induct_on `ss` \\ simp[secs_lay_def] \\ Cases \\ simp[secs_lay_def]
  \\ metis_tac[]
QED

Theorem instrs_lay_conj:
  ∀q xs. instrs_lay (λq x. P q x ∧ P' q x) q xs ⇔
         instrs_lay P q xs ∧ instrs_lay P' q xs
Proof
  Induct_on `xs` \\ simp[FORALL_PROD, instrs_lay_def] \\ metis_tac[]
QED

Theorem blocks_lay_conj:
  ∀q bs. blocks_lay (λq x. P q x ∧ P' q x) (λq x. Q q x ∧ Q' q x) q bs ⇔
         blocks_lay P Q q bs ∧ blocks_lay P' Q' q bs
Proof
  Induct_on `bs` \\ simp[blocks_lay_def] \\ Cases \\ PairCases_on `p`
  \\ simp[blocks_lay_def, instrs_lay_conj] \\ metis_tac[]
QED

Theorem secs_lay_conj:
  ∀pos ss. secs_lay (λq s. R q s ∧ R' q s) pos ss ⇔
           secs_lay R pos ss ∧ secs_lay R' pos ss
Proof
  Induct_on `ss` \\ simp[secs_lay_def] \\ Cases \\ simp[secs_lay_def]
  \\ metis_tac[]
QED

Theorem ablock_length_ABlock[simp]:
  ablock_length (ABlock lo xs (t,ta,tb,pl) cs) =
  instrs_length xs + LENGTH tb + LENGTH (FLAT pl)
Proof
  simp[ablock_length_def]
QED

Theorem blocks_lay_DROP:
  ∀j P Q q abs.
    blocks_lay P Q q abs ⇒
    blocks_lay P Q (q + blocks_length (TAKE j abs)) (DROP j abs)
Proof
  Induct \\ simp[] \\ rpt gen_tac \\ Cases_on `abs` \\ simp[blocks_length_def]
  \\ rename1 `blocks_lay P Q q (b::bs)`
  \\ Cases_on `b` \\ rename1 `ABlock lo xs tt` \\ PairCases_on `tt`
  \\ simp[blocks_lay_def] \\ strip_tac
  \\ first_x_assum drule \\ simp[]
QED

(* -- what the check establishes -- *)

Definition instr_chk_def:
  instr_chk c A ffis labs q (i,a,bs) ⇔
    instr_code c ffis labs q (LENGTH bs) (icode_offs a) i = a ∧ code_ok c A a ∧
    EVERY (λl. lab_defined l labs) (instr_lab i)
End

(* the literals of an instruction, checked against the literal map *)
Definition instr_lits_chk_def:
  instr_lits_chk A lits q (i:'i instr,a,bs:word8 list) ⇔
    code_lits_ok A lits q (a:('i,'j) icode)
End

Definition term_chk_def:
  term_chk c A labs q (t,a,bs,pl) ⇔
    term_code labs q t = a ∧ code_ok c A a ∧
    EVERY (λl. lab_defined l labs) (term_lab t) ∧ pool_ok c t pl
End

Theorem instrs_ok_lay[local]:
  ∀c A ffis labs lits pos xs pos1 ok.
    instrs_ok c A ffis labs lits pos xs = (pos1, ok) ⇒
    pos1 = pos + instrs_length xs ∧
    (ok ⇔ instrs_lay (λq x. instr_chk c A ffis labs q x ∧
                            instr_lits_chk A lits q x) pos xs)
Proof
  ho_match_mp_tac instrs_ok_ind
  \\ rw[instrs_ok_def, instrs_lay_def, instrs_length_def]
  \\ rpt (pairarg_tac \\ gvs[]) \\ gvs[instr_chk_def, instr_lits_chk_def]
  \\ metis_tac[]
QED

Theorem blocks_ok_lay[local]:
  ∀c A ffis labs lits pos bs pos1 ok.
    blocks_ok c A ffis labs lits pos bs = (pos1, ok) ⇒
    pos1 = pos + blocks_length bs ∧
    (ok ⇔ blocks_lay (λq x. instr_chk c A ffis labs q x ∧
                            instr_lits_chk A lits q x)
                     (term_chk c A labs) pos bs)
Proof
  ho_match_mp_tac blocks_ok_ind
  \\ rw[blocks_ok_def, blocks_lay_def, blocks_length_def]
  \\ rpt (pairarg_tac \\ gvs[]) \\ imp_res_tac instrs_ok_lay
  \\ gvs[term_chk_def] \\ metis_tac[]
QED

Theorem secs_ok_lay:
  ∀c A ffis labs lits pos ss.
    secs_ok c A ffis labs lits pos ss ⇔
    secs_lay (λq s. case s of ASec k pad bs md =>
                blocks_lay (λq x. instr_chk c A ffis labs q x ∧
                                  instr_lits_chk A lits q x)
                           (term_chk c A labs) q bs ∧
                EVEN (lab_pos (Lab k 0) labs) ∧
                ALL_DISTINCT (block_labels bs)) pos ss
Proof
  ho_match_mp_tac secs_ok_ind \\ rw[secs_ok_def, secs_lay_def]
  \\ pairarg_tac \\ gvs[] \\ imp_res_tac blocks_ok_lay \\ gvs[]
  \\ metis_tac[]
QED

(* -- the bytes of the items -- *)

Definition code_at_def:
  code_at allb q bs ⇔
    q + LENGTH bs ≤ LENGTH allb ∧ ∀k. k < LENGTH bs ⇒ EL (q + k) allb = EL k bs
End

Theorem code_at_APPEND:
  code_at allb q (xs ++ ys) ⇔
  code_at allb q xs ∧ code_at allb (q + LENGTH xs) ys
Proof
  rw[code_at_def, EL_APPEND_EQN] \\ eq_tac \\ rw[]
  >- (first_x_assum (qspec_then `LENGTH xs + k` mp_tac) \\ simp[])
  \\ Cases_on `k < LENGTH xs` \\ simp[]
  \\ first_x_assum (qspec_then `k - LENGTH xs` mp_tac) \\ simp[]
QED

Theorem code_at_nil[simp]:
  code_at allb q [] ⇔ q ≤ LENGTH allb
Proof
  simp[code_at_def]
QED

Theorem code_at_mono:
  code_at allb q bs ⇒ code_at (allb ++ ext) q bs
Proof
  rw[code_at_def, EL_APPEND_EQN]
QED

Theorem LENGTH_instrs_bytes:
  ∀xs. LENGTH (append (instrs_bytes xs)) = instrs_length xs
Proof
  Induct \\ simp[instrs_bytes_def, instrs_length_def, FORALL_PROD]
QED

Theorem LENGTH_blocks_bytes:
  ∀bs. LENGTH (append (blocks_bytes bs)) = blocks_length bs
Proof
  Induct \\ simp[blocks_bytes_def, blocks_length_def]
  \\ Cases \\ PairCases_on `p` \\ simp[blocks_bytes_def, LENGTH_instrs_bytes]
  \\ simp[ablock_length_def]
QED

Theorem LENGTH_prog_bytes:
  ∀ss. LENGTH (append (prog_bytes ss)) = prog_length ss
Proof
  Induct \\ simp[prog_bytes_def, prog_length_def]
  \\ Cases \\ simp[prog_bytes_def, asec_length_def, LENGTH_blocks_bytes]
QED

Theorem instrs_bytes_code_at[local]:
  ∀xs q. code_at allb q (append (instrs_bytes xs)) ⇒
         instrs_lay (λq (i,a,bs). code_at allb q bs) q xs
Proof
  Induct \\ simp[instrs_bytes_def, instrs_lay_def, FORALL_PROD]
  \\ simp[code_at_APPEND]
QED

Theorem blocks_bytes_code_at[local]:
  ∀bs q. code_at allb q (append (blocks_bytes bs)) ⇒
         blocks_lay (λq (i,a,bs). code_at allb q bs)
                    (λq (t,a,bs,pl). code_at allb q bs) q bs
Proof
  Induct \\ simp[blocks_bytes_def, blocks_lay_def]
  \\ Cases \\ PairCases_on `p`
  \\ simp[blocks_bytes_def, blocks_lay_def, code_at_APPEND,
          LENGTH_instrs_bytes, instrs_bytes_code_at]
QED

Theorem prog_bytes_code_at:
  ∀ss q. code_at allb q (append (prog_bytes ss)) ⇒
         secs_lay (λq s. case s of ASec k pad bs md =>
                     blocks_lay (λq (i,a,bs). code_at allb q bs)
                                (λq (t,a,bs,pl). code_at allb q bs) q bs) q ss
Proof
  Induct \\ simp[prog_bytes_def, secs_lay_def]
  \\ Cases \\ simp[prog_bytes_def, secs_lay_def, code_at_APPEND,
                   LENGTH_blocks_bytes, blocks_bytes_code_at]
QED

(* -- literals: every literal of the pools is in the bytes -- *)

Theorem pool_lits_code_at[local]:
  ∀ls q. code_at allb q (FLAT ls) ⇒
         EVERY (λ(q,l). code_at allb q l) (pool_lits q ls)
Proof
  Induct \\ simp[pool_lits_def, code_at_APPEND]
QED

Theorem blocks_lits_code_at[local]:
  ∀bs q. code_at allb q (append (blocks_bytes bs)) ⇒
         EVERY (λ(q,l). code_at allb q l) (blocks_lits q bs)
Proof
  Induct \\ simp[blocks_lits_def, blocks_bytes_def]
  \\ Cases \\ PairCases_on `p`
  \\ simp[blocks_lits_def, blocks_bytes_def, code_at_APPEND,
          LENGTH_instrs_bytes, pool_lits_code_at]
QED

Theorem prog_lits_code_at:
  ∀ss q. code_at allb q (append (prog_bytes ss)) ∧
         lookup x (fromAList (prog_lits q ss)) = SOME l ⇒
         code_at allb x l
Proof
  `∀ss q. code_at allb q (append (prog_bytes ss)) ⇒
          EVERY (λ(q,l). code_at allb q l) (prog_lits q ss)`
    by (Induct \\ simp[prog_lits_def, prog_bytes_def]
        \\ Cases \\ simp[prog_lits_def, prog_bytes_def, code_at_APPEND,
                         LENGTH_blocks_bytes, blocks_lits_code_at])
  \\ rw[lookup_fromAList] \\ imp_res_tac ALOOKUP_MEM
  \\ first_x_assum drule \\ simp[EVERY_MEM] \\ disch_then drule \\ simp[]
QED

(* -- labels -- *)

Definition blocks_labs_def:
  blocks_labs q [] = [] ∧
  blocks_labs q (b::bs) =
    (case b of ABlock NONE _ _ _ => [] | ABlock (SOME l) _ _ _ => [(l,q)]) ++
    blocks_labs (q + ablock_length b) bs
End

Theorem blocks_labels_thm:
  ∀pos bs acc.
    blocks_labels pos bs acc =
    (pos + blocks_length bs, REVERSE (blocks_labs pos bs) ++ acc)
Proof
  Induct_on `bs` \\ simp[blocks_labels_def, blocks_labs_def, blocks_length_def]
  \\ Cases \\ Cases_on `o'` \\ simp[blocks_labels_def, blocks_labs_def]
QED

Theorem MAP_FST_blocks_labs:
  ∀q bs. MAP FST (blocks_labs q bs) = block_labels bs
Proof
  Induct_on `bs` \\ simp[blocks_labs_def, block_labels_def]
  \\ Cases \\ Cases_on `o'` \\ simp[blocks_labs_def, block_labels_def]
QED

Theorem find_block_blocks_labs:
  ∀abs q m bs.
    find_block m (MAP erase_ablock abs) = SOME bs ⇒
    ∃j. bs = DROP j (MAP erase_ablock abs) ∧
        ALOOKUP (blocks_labs q abs) m = SOME (q + blocks_length (TAKE j abs))
Proof
  Induct \\ simp[find_block_def]
  \\ Cases \\ rename1 `ABlock lo xs tt` \\ PairCases_on `tt`
  \\ simp[erase_ablock_def, find_block_def, blocks_labs_def]
  \\ rpt gen_tac \\ IF_CASES_TAC \\ strip_tac \\ gvs[]
  >- (qexists_tac `0` \\ simp[blocks_length_def])
  \\ first_x_assum drule
  \\ disch_then (qspec_then `q + (instrs_length xs + LENGTH tt2 + LENGTH (FLAT tt3))`
                  strip_assume_tac)
  \\ qexists_tac `SUC j` \\ simp[blocks_length_def]
  \\ Cases_on `lo` \\ gvs[]
QED

Theorem compute_labels_thm:
  ∀aprog pos labs.
    ALL_DISTINCT (MAP asec_num aprog) ⇒
    (∀k. ¬MEM k (MAP asec_num aprog) ⇒
         lookup k (compute_labels pos aprog labs) = lookup k labs) ∧
    secs_lay (λq s. case s of ASec k pad bs md =>
                lookup k (compute_labels pos aprog labs) =
                SOME (fromAList (REVERSE (blocks_labs q bs)))) pos aprog
Proof
  Induct \\ simp[compute_labels_def, secs_lay_def]
  \\ Cases \\ rename1 `ASec k pad bs md`
  \\ simp[compute_labels_def, secs_lay_def, blocks_labels_thm]
  \\ rpt gen_tac \\ strip_tac
  \\ first_x_assum (qspecl_then [`pos + LENGTH pad + blocks_length bs`,
       `insert k (fromAList (REVERSE (blocks_labs (pos + LENGTH pad) bs))) labs`]
       mp_tac)
  \\ simp[lookup_insert] \\ strip_tac
  \\ rw[] \\ simp[]
QED

Theorem find_section_secs_lay:
  ∀ss pos n sbs.
    find_section n (MAP erase_asec ss) = SOME sbs ∧ secs_lay R pos ss ⇒
    ∃q pad abs md. R q (ASec n pad abs md) ∧ sbs = MAP erase_ablock abs
Proof
  Induct \\ simp[find_section_def]
  \\ Cases \\ rename1 `ASec k pad bs md`
  \\ simp[erase_asec_def, find_section_def, secs_lay_def] \\ rw[]
  \\ metis_tac[]
QED

Theorem lookup_fromAList_REVERSE_blocks_labs:
  ALL_DISTINCT (block_labels bs) ⇒
  lookup m (fromAList (REVERSE (blocks_labs q bs))) =
  ALOOKUP (blocks_labs q bs) m
Proof
  rw[lookup_fromAList]
  \\ irule alookup_distinct_reverse
  \\ simp[MAP_FST_blocks_labs]
QED

(* -- alignment of positions -- *)

Theorem MOD_0_ADD[local]:
  0 < d ∧ a MOD d = 0 ∧ b MOD d = 0 ⇒ (a + b) MOD d = 0
Proof
  metis_tac[MOD_PLUS, ADD, ZERO_MOD]
QED

Theorem enc_asms_LENGTH_aligned[local]:
  enc_ok c ⇒ ∀as. LENGTH (enc_asms c as) MOD 2 ** c.code_alignment = 0
Proof
  strip_tac
  \\ `∀w. LENGTH (c.encode w) MOD 2 ** c.code_alignment = 0` by fs[enc_ok_def]
  \\ Induct \\ simp[enc_asms_def]
  \\ Cases_on `as` \\ fs[enc_asms_def]
  \\ rpt strip_tac \\ irule MOD_0_ADD \\ simp[ZERO_LT_EXP]
QED

Definition assembler_ok_def:
  assembler_ok c A ⇔
    (∀i offs. A.iok i offs ⇒ LENGTH (A.ienc i offs) MOD 2 ** c.code_alignment = 0) ∧
    (∀j off. A.cok j off ⇒ LENGTH (A.cenc j off) MOD 2 ** c.code_alignment = 0)
End

Theorem bytes_ok_LENGTH_aligned:
  bytes_ok c A a bs ∧ code_ok c A a ∧ enc_ok c ∧ assembler_ok c A ⇒
  LENGTH bs MOD 2 ** c.code_alignment = 0
Proof
  rw[bytes_ok_def] \\ simp[LENGTH_FLAT_REPLICATE]
  \\ `LENGTH (enc_code c A a) MOD 2 ** c.code_alignment = 0`
       by (Cases_on `a` \\ gvs[enc_code_def, code_ok_def, assembler_ok_def,
                               enc_asms_LENGTH_aligned])
  \\ `LENGTH (c.encode (Inst Skip)) = 2 ** c.code_alignment` by gvs[enc_ok_def]
  \\ irule MOD_0_ADD \\ simp[ZERO_LT_EXP, MOD_EQ_0]
QED

Theorem instrs_lay_aligned[local]:
  ∀xs q. instrs_lay (λq (i,a,bs). LENGTH bs MOD d = 0) q xs ∧
         q MOD d = 0 ∧ 0 < d ⇒
         instrs_lay (λq x. q MOD d = 0) q xs ∧
         instrs_length xs MOD d = 0
Proof
  Induct \\ simp[instrs_lay_def, instrs_length_def]
  \\ rpt gen_tac \\ PairCases_on `h`
  \\ simp[instrs_lay_def, instrs_length_def] \\ strip_tac
  \\ first_x_assum (qspec_then `q + LENGTH h2` mp_tac)
  \\ impl_tac >- simp[MOD_0_ADD]
  \\ simp[MOD_0_ADD]
QED

Theorem blocks_lay_aligned[local]:
  ∀bs q. blocks_lay (λq (i,a,bs). LENGTH bs MOD d = 0)
                    (λq (t,a,bs,pl). LENGTH bs MOD d = 0 ∧
                                     LENGTH (FLAT pl) MOD d = 0) q bs ∧
         q MOD d = 0 ∧ 0 < d ⇒
         blocks_lay (λq x. q MOD d = 0) (λq x. q MOD d = 0) q bs ∧
         blocks_length bs MOD d = 0
Proof
  Induct \\ simp[blocks_lay_def, blocks_length_def]
  \\ Cases \\ rename1 `ABlock lo xs tt` \\ PairCases_on `tt`
  \\ simp[blocks_lay_def] \\ rpt gen_tac \\ strip_tac
  \\ drule_all instrs_lay_aligned \\ strip_tac
  \\ `(q + instrs_length xs) MOD d = 0` by simp[MOD_0_ADD]
  \\ first_x_assum (qspec_then `q + instrs_length xs + LENGTH tt2 + LENGTH (FLAT tt3)`
                    mp_tac)
  \\ impl_tac >- simp[MOD_0_ADD]
  \\ simp[MOD_0_ADD]
QED

Theorem instrs_lay_wf[local]:
  ∀xs q. EVERY (λ(i,a,bs). bytes_ok c A a bs) xs ⇔
         instrs_lay (λq (i,a,bs). bytes_ok c A a bs) q xs
Proof
  Induct \\ simp[instrs_lay_def] \\ rpt gen_tac \\ PairCases_on `h`
  \\ simp[instrs_lay_def] \\ metis_tac[]
QED

Theorem blocks_lay_wf[local]:
  ∀bs q. EVERY (ablock_wf c A) bs ⇔
         blocks_lay (λq (i,a,bs). bytes_ok c A a bs)
                    (λq (t,a,bs,pl). bytes_ok c A a bs) q bs
Proof
  Induct \\ simp[blocks_lay_def]
  \\ Cases \\ rename1 `ABlock lo xs tt` \\ PairCases_on `tt`
  \\ simp[blocks_lay_def, ablock_wf_def, GSYM instrs_lay_wf]
  \\ metis_tac[]
QED

Theorem secs_lay_EVERY[local]:
  ∀ss pos. secs_lay (λq s. P s) pos ss ⇔ EVERY P ss
Proof
  Induct \\ simp[secs_lay_def] \\ Cases \\ simp[secs_lay_def]
QED

(* the literals of an instance instruction at q are in allb *)
Definition code_lits_at_def:
  code_lits_at A allb q a ⇔
    ∀i offs. a = IEnc i offs ⇒
      LIST_REL (λoff l. 0 ≤ &q + off ∧ code_at allb (Num (&q + off)) l)
        offs (A.ilits i)
End

(* every item is checked, its bytes encode its code, the bytes are at
   its position in allb, and the position is aligned *)
Definition instr_good_def:
  instr_good c A ffis labs allb q (i,a,bs) ⇔
    instr_chk c A ffis labs q (i,a,bs) ∧ code_lits_at A allb q a ∧
    bytes_ok c A a bs ∧ code_at allb q bs ∧ q MOD 2 ** c.code_alignment = 0
End

Definition term_good_def:
  term_good c A labs allb q (t,a,bs,pl) ⇔
    term_chk c A labs q (t,a,bs,pl) ∧ bytes_ok c A a bs ∧
    code_at allb q bs ∧ q MOD 2 ** c.code_alignment = 0
End

Theorem lits_at_code_lits_at:
  ∀offs ls. lits_at (fromAList (prog_lits pos aprog)) q offs ls ∧
            code_at allb pos (append (prog_bytes aprog)) ⇒
            LIST_REL (λoff l. 0 ≤ &q + off ∧ code_at allb (Num (&q + off)) l)
              offs ls
Proof
  Induct \\ Cases_on `ls` \\ simp[lits_at_def]
  \\ rpt strip_tac \\ metis_tac[prog_lits_code_at]
QED

Definition lab_lookup_def:
  lab_lookup k1 k2 labs =
    case lookup k1 labs of
    | NONE => NONE
    | SOME f => lookup k2 f
End

Theorem lab_defined_lab_lookup:
  lab_defined (Lab n m) labs ⇔ ∃q. lab_lookup n m labs = SOME q
Proof
  simp[lab_defined_def, lab_lookup_def] \\ CASE_TAC \\ simp[]
  \\ Cases_on `lookup m x` \\ simp[]
QED

Theorem lab_lookup_lab_pos:
  lab_lookup n m labs = SOME q ⇒ lab_pos (Lab n m) labs = q
Proof
  simp[lab_lookup_def, lab_pos_def, lookup_any_def, AllCaseEqs()]
  \\ rw[] \\ simp[]
QED

(* -- layouts as lists of positioned items -- *)

Definition instrs_items_def:
  instrs_items q [] = [] ∧
  instrs_items q ((i,a,bs)::xs) =
    (q, INL (i,a,bs)) :: instrs_items (q + LENGTH bs) xs
End

Definition blocks_items_def:
  blocks_items q [] = [] ∧
  blocks_items q (ABlock lo xs (t,ta,tb,pl) cs :: bs) =
    instrs_items q xs ++ [(q + instrs_length xs, INR (t,ta,tb,pl))] ++
    blocks_items (q + instrs_length xs + LENGTH tb + LENGTH (FLAT pl)) bs
End

Definition item_pred_def:
  item_pred P Q (q, INL x) = P q x ∧
  item_pred P Q (q, INR y) = Q q y
End

Definition sec_positions_def:
  sec_positions pos [] = [] ∧
  sec_positions pos (ASec k pad bs md :: rest) =
    (pos + LENGTH pad, k, pad, bs, md) ::
    sec_positions (pos + LENGTH pad + blocks_length bs) rest
End

Theorem instrs_lay_EVERY:
  ∀xs q. instrs_lay P q xs ⇔ EVERY (item_pred P Q) (instrs_items q xs)
Proof
  Induct \\ simp[instrs_lay_def, instrs_items_def]
  \\ rpt gen_tac \\ PairCases_on `h`
  \\ simp[instrs_lay_def, instrs_items_def, item_pred_def]
QED

Theorem blocks_lay_EVERY:
  ∀bs q. blocks_lay P Q q bs ⇔ EVERY (item_pred P Q) (blocks_items q bs)
Proof
  Induct \\ simp[blocks_lay_def, blocks_items_def]
  \\ Cases \\ rename1 `ABlock lo xs tt` \\ PairCases_on `tt`
  \\ simp[blocks_lay_def, blocks_items_def, item_pred_def,
          GSYM instrs_lay_EVERY]
  \\ metis_tac[]
QED

Theorem MEM_sec_positions:
  ∀ss pos. MEM (q,k,pad,bs,md) (sec_positions pos ss) ⇒
           MEM (ASec k pad bs md) ss
Proof
  Induct \\ simp[sec_positions_def] \\ Cases
  \\ simp[sec_positions_def] \\ metis_tac[]
QED

Theorem secs_lay_EVERY_pos:
  ∀ss pos. secs_lay R pos ss ⇔
           EVERY (λ(q,k,pad,bs,md). R q (ASec k pad bs md)) (sec_positions pos ss)
Proof
  Induct \\ simp[secs_lay_def, sec_positions_def]
  \\ Cases \\ simp[secs_lay_def, sec_positions_def]
QED

Theorem blocks_lay_chk_wf_aligned[local]:
  blocks_lay (λq x. instr_chk c A ffis labs q x ∧ R q x) (term_chk c A labs) q bs ∧
  EVERY (ablock_wf c A) bs ∧ enc_ok c ∧ assembler_ok c A ⇒
  blocks_lay (λq (i,a,bs). LENGTH bs MOD 2 ** c.code_alignment = 0)
             (λq (t,a,bs,pl). LENGTH bs MOD 2 ** c.code_alignment = 0 ∧
                              LENGTH (FLAT pl) MOD 2 ** c.code_alignment = 0) q bs
Proof
  rw[]
  \\ `blocks_lay (λq (i,a,bs). bytes_ok c A a bs)
                 (λq (t,a,bs,pl). bytes_ok c A a bs) q bs`
       by metis_tac[blocks_lay_wf]
  \\ gvs[blocks_lay_EVERY, EVERY_MEM, FORALL_PROD, sumTheory.FORALL_SUM,
         item_pred_def, instr_chk_def, term_chk_def, pool_ok_def]
  \\ rw[] \\ res_tac \\ metis_tac[bytes_ok_LENGTH_aligned]
QED

Theorem secs_lay_aligned[local]:
  ∀ss pos.
    EVERY (asec_wf c A) ss ∧
    secs_lay (λq s. case s of ASec k pad bs md =>
       blocks_lay (λq x. instr_chk c A ffis labs q x ∧ instr_lits_chk A lits q x)
                  (term_chk c A labs) q bs ∧
       EVEN (lab_pos (Lab k 0) labs) ∧ ALL_DISTINCT (block_labels bs)) pos ss ∧
    pos MOD 2 ** c.code_alignment = 0 ∧ enc_ok c ∧ assembler_ok c A ⇒
    secs_lay (λq s. case s of ASec k pad bs md =>
       blocks_lay (λq x. q MOD 2 ** c.code_alignment = 0)
                  (λq x. q MOD 2 ** c.code_alignment = 0) q bs) pos ss
Proof
  Induct \\ simp[secs_lay_def] \\ Cases \\ rename1 `ASec k pad bs md`
  \\ simp[secs_lay_def] \\ rpt gen_tac \\ strip_tac
  \\ `LENGTH pad MOD 2 ** c.code_alignment = 0`
       by gvs[asec_wf_def, enc_ok_def, ZERO_LT_EXP]
  \\ `(pos + LENGTH pad) MOD 2 ** c.code_alignment = 0`
       by simp[MOD_0_ADD, ZERO_LT_EXP]
  \\ `blocks_lay (λq (i,a,bs). LENGTH bs MOD 2 ** c.code_alignment = 0)
                 (λq (t,a,bs,pl). LENGTH bs MOD 2 ** c.code_alignment = 0 ∧
                                  LENGTH (FLAT pl) MOD 2 ** c.code_alignment = 0)
                 (pos + LENGTH pad) bs`
       by (irule blocks_lay_chk_wf_aligned \\ simp[]
           \\ qexistsl_tac [`A`,`instr_lits_chk A lits`,`ffis`,`labs`]
           \\ gvs[asec_wf_def])
  \\ drule blocks_lay_aligned \\ simp[ZERO_LT_EXP] \\ strip_tac
  \\ first_x_assum irule \\ simp[MOD_0_ADD, ZERO_LT_EXP]
QED

Theorem check_aprog_secs_lay:
  check_aprog c A ffis pos init_labs labs aprog ∧
  EVERY (asec_wf c A) aprog ∧
  code_at allb pos (append (prog_bytes aprog)) ∧
  enc_ok c ∧ assembler_ok c A ∧ pos MOD 2 ** c.code_alignment = 0 ⇒
  secs_lay (λq s. case s of ASec k pad bs md =>
     blocks_lay (instr_good c A ffis labs allb) (term_good c A labs allb) q bs ∧
     EVEN (lab_pos (Lab k 0) labs) ∧ ALL_DISTINCT (block_labels bs) ∧
     lookup k labs = SOME (fromAList (REVERSE (blocks_labs q bs)))) pos aprog
Proof
  rw[check_aprog_def]
  \\ drule_then (qspecl_then [`pos`,`init_labs`] strip_assume_tac)
       compute_labels_thm
  \\ drule prog_bytes_code_at \\ strip_tac
  \\ gvs[secs_ok_lay]
  \\ drule_all secs_lay_aligned \\ strip_tac
  \\ gvs[secs_lay_EVERY_pos, EVERY_MEM, FORALL_PROD]
  \\ rpt gen_tac \\ strip_tac
  \\ rename1 `MEM (q,k,pad,bs,md) (sec_positions pos aprog)`
  \\ `asec_wf c A (ASec k pad bs md)` by metis_tac[MEM_sec_positions]
  \\ rpt (first_x_assum drule) \\ rpt strip_tac \\ simp[]
  \\ `blocks_lay (λq (i,a,bs). bytes_ok c A a bs)
                 (λq (t,a,bs,pl). bytes_ok c A a bs) q bs`
       by metis_tac[blocks_lay_wf, asec_wf_def]
  \\ gvs[blocks_lay_EVERY, EVERY_MEM, FORALL_PROD, sumTheory.FORALL_SUM,
         item_pred_def, instr_good_def, term_good_def]
  \\ rw[] \\ res_tac
  \\ gvs[code_lits_at_def, instr_lits_chk_def] \\ rpt strip_tac
  \\ gvs[code_lits_ok_def] \\ drule_all lits_at_code_lits_at \\ simp[]
QED

Theorem check_aprog_fetch:
  check_aprog c A ffis pos init_labs labs aprog ∧
  EVERY (asec_wf c A) aprog ∧
  code_at allb pos (append (prog_bytes aprog)) ∧
  enc_ok c ∧ assembler_ok c A ∧ pos MOD 2 ** c.code_alignment = 0 ⇒
  ∀n m bs. fetch (Lab n m) (MAP erase_asec aprog) = SOME bs ⇒
    ∃abs q. lab_lookup n m labs = SOME q ∧ MAP erase_ablock abs = bs ∧
      blocks_lay (instr_good c A ffis labs allb) (term_good c A labs allb) q abs
Proof
  rpt strip_tac \\ drule_all check_aprog_secs_lay \\ strip_tac
  \\ gvs[fetch_def, AllCaseEqs()]
  \\ drule_all find_section_secs_lay \\ simp[] \\ strip_tac \\ gvs[]
  \\ drule find_block_blocks_labs
  \\ disch_then (qspec_then `q` strip_assume_tac) \\ gvs[]
  \\ qexists_tac `DROP j abs` \\ simp[GSYM MAP_DROP]
  \\ simp[lab_lookup_def, lookup_fromAList_REVERSE_blocks_labs]
  \\ drule blocks_lay_DROP \\ simp[]
QED
