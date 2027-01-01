(*
  Proofs about the pattern-match compiler in flat_pattern. This file is only
  about the tests, i.e. it relates pmatch to formulas and decision trees.
*)
Theory flat_matchProof
Libs
  preamble
Ancestors
  flat_pattern misc[qualified] flatLang flatProps semanticPrimitives
  semanticPrimitivesProps backendProps backend_common[qualified] flatSem
  mlstring

val _ = temp_delsimps ["lift_disj_eq", "lift_imp_disj"]

val s = “s:('c, 'ffi) flatSem$state”;

(* --- semantics of positions, tests and formulas --- *)

(* the argument r is NONE if references may not be read *)

Definition at_def:
  at r v [] = SOME v ∧
  at r v (n::pos) =
    case at r v pos of
    | SOME (Conv _ vs) => oEL n vs
    | SOME (Loc _ l) =>
        (if n ≠ 0 then NONE else
         case r of
         | NONE => NONE
         | SOME refs => case store_lookup l refs of
                        | SOME (Refv w) => SOME w
                        | _ => NONE)
    | _ => NONE
End

Definition teval_def:
  teval (LitT l) v =
    (case v of
     | Litv l1 => if lit_same_type l l1 then SOME (l = l1) else NONE
     | _ => NONE) ∧
  teval (TagT tag ty len sibs) v =
    (case v of
     | Conv (SOME (tag1,ty1)) vs =>
         if ty = ty1 ∧ (∀xs. sibs = SOME xs ⇒ MEM (tag1,LENGTH vs) xs)
         then SOME (tag = tag1 ∧ len = LENGTH vs) else NONE
     | _ => NONE)
End

Definition feval_def:
  feval r v fTT = SOME T ∧
  feval r v fFF = SOME F ∧
  feval r v (fAt pos test) =
    (case at r v pos of NONE => NONE | SOME y => teval test y) ∧
  feval r v (fAnd a b) =
    (case feval r v a of
     | SOME T => feval r v b
     | res => res) ∧
  feval r v (fOr a b) =
    (case feval r v a of
     | SOME F => feval r v b
     | res => res)
End

(* --- smart constructors --- *)

Theorem is_TT_FF[simp]:
  (is_TT f ⇔ f = fTT) ∧ (is_FF f ⇔ f = fFF)
Proof
  Cases_on ‘f’ \\ simp [is_TT_def, is_FF_def]
QED

Theorem feval_mk_and:
  feval r v (fAnd a b) = SOME x ⇒ feval r v (mk_and a b) = SOME x
Proof
  rw [mk_and_def] \\ gvs [feval_def, AllCaseEqs()]
QED

Theorem feval_mk_or:
  feval r v (fOr a b) = SOME x ⇒ feval r v (mk_or a b) = SOME x
Proof
  rw [mk_or_def] \\ gvs [feval_def, AllCaseEqs()]
QED

Theorem all_same_MEM[local]:
  ∀xs x y. all_same x xs ∧ MEM y xs ⇒ x = y
Proof
  Induct \\ rw [all_same_def] \\ res_tac
QED

Theorem feval_mk_tag:
  feval r v (fAt pos (TagT tag ty len sibs)) = SOME x ⇒
  feval r v (mk_tag pos tag ty len sibs) = SOME x
Proof
  rw [mk_tag_def] \\ CASE_TAC \\ rw []
  \\ gvs [feval_def, teval_def, AllCaseEqs()]
  \\ drule_all all_same_MEM \\ simp []
QED

(* --- simplification of formulas --- *)

Theorem MEM_remove_pair[simp]:
  ∀xs x y. MEM y (remove_pair x xs) ⇔ MEM y xs ∧ y ≠ x
Proof
  Induct \\ rw [remove_pair_def] \\ metis_tac []
QED

Theorem feval_assume_test[local]:
  feval r v (fAt pos test) = SOME b ∧
  feval r v (fAt pos test2) = SOME x ⇒
  feval r v (assume_test b pos test test2) = SOME x
Proof
  Cases_on ‘test’ \\ Cases_on ‘test2’ \\ rw [assume_test_def]
  \\ gvs [feval_def, teval_def, AllCaseEqs()]
  \\ CASE_TAC \\ gvs [feval_def, teval_def]
  \\ irule feval_mk_tag \\ gvs [feval_def, teval_def]
QED

Theorem feval_assume:
  ∀f x.
    feval r v (fAt pos test) = SOME b ∧ feval r v f = SOME x ⇒
    feval r v (assume b pos test f) = SOME x
Proof
  Induct \\ rw [assume_def] \\ gvs []
  >- (irule feval_assume_test \\ simp [])
  >- (
    irule feval_mk_and
    \\ gvs [feval_def, AllCaseEqs()] \\ res_tac \\ gvs [])
  >- (
    irule feval_mk_or
    \\ gvs [feval_def, AllCaseEqs()] \\ res_tac \\ gvs [])
QED

Theorem teval_cheap_test[local]:
  teval test v = SOME b ⇒ ∃b1. teval (cheap_test test) v = SOME b1
Proof
  simp [oneline cheap_test_def] \\ rpt CASE_TAC
  \\ rw [teval_def, AllCaseEqs()] \\ gvs []
QED

Theorem feval_first_test:
  ∀f x.
    feval r v f = SOME x ∧ first_test f = SOME (pos,test) ⇒
    ∃b. feval r v (fAt pos test) = SOME b
Proof
  Induct \\ rw [first_test_def] \\ gvs [feval_def, AllCaseEqs()]
  \\ irule teval_cheap_test \\ simp []
QED

(* --- decision trees --- *)

(* The outcome is a list of candidates; each one has a flag that tells
   whether it has a guard. The next one is used if the guard is false. *)

Definition cands_def:
  cands r v [] = SOME [] ∧
  cands r v ((f,g,n,p)::rows) =
    case feval r v f of
    | NONE => NONE
    | SOME F => cands r v rows
    | SOME T => if g then OPTION_MAP (CONS (T,n,p)) (cands r v (drop_row n rows))
                else SOME [(F,n,p)]
Termination
  WF_REL_TAC ‘measure (λ(r,v,rows). LENGTH rows)’
  \\ rw [] \\ irule LESS_EQ_LESS_TRANS
  \\ irule_at Any LENGTH_drop_row \\ simp []
End

Definition dt_eval_def:
  dt_eval r v (dLeaf n p) = SOME [(F,n,p)] ∧
  dt_eval r v dFail = SOME [] ∧
  dt_eval r v (dTry n p d) = OPTION_MAP (CONS (T,n,p)) (dt_eval r v d) ∧
  dt_eval r v (dTest f d1 d2) =
    case feval r v f of
    | NONE => NONE
    | SOME b => if b then dt_eval r v d1 else dt_eval r v d2
End

Theorem drop_row_assume_rows[local]:
  ∀rows n.
    drop_row n (assume_rows b pos test rows) =
    assume_rows b pos test (drop_row n rows)
Proof
  Induct \\ simp [assume_rows_def, drop_row_def, FORALL_PROD] \\ rw []
  \\ simp [assume_rows_def, drop_row_def]
QED

Theorem cands_assume_rows:
  ∀r v rows ids.
    cands r v rows = SOME ids ∧ feval r v (fAt pos test) = SOME b ⇒
    cands r v (assume_rows b pos test rows) = SOME ids
Proof
  ho_match_mp_tac cands_ind \\ rw [assume_rows_def]
  \\ gvs [cands_def, AllCaseEqs()]
  \\ imp_res_tac feval_assume \\ rw []
  \\ simp [drop_row_assume_rows]
QED

Theorem comp_correct:
  ∀fuel rows d k ids.
    comp fuel rows = SOME (d,k) ∧ cands r v rows = SOME ids ⇒
    dt_eval r v d = SOME ids
Proof
  ho_match_mp_tac comp_ind \\ rpt conj_tac
  >- (rw [comp_def, cands_def] \\ gvs [dt_eval_def])
  \\ rpt gen_tac \\ strip_tac \\ rpt gen_tac
  \\ simp [Once comp_def]
  \\ Cases_on ‘fuel = 0’ \\ gvs []
  \\ Cases_on ‘f = fFF’
  >- (gvs [cands_def, feval_def])
  \\ Cases_on ‘f = fTT’
  >- (
    gvs [cands_def, feval_def] \\ rw []
    \\ gvs [dt_eval_def, AllCaseEqs()])
  \\ gvs []
  \\ strip_tac \\ gvs [AllCaseEqs()]
  \\ ‘∃x. feval r v f = SOME x’ by gvs [cands_def, AllCaseEqs()]
  \\ drule_all feval_first_test \\ strip_tac
  \\ drule_all cands_assume_rows \\ strip_tac
  \\ simp [dt_eval_def]
  \\ Cases_on ‘b’ \\ gvs []
QED

Theorem seq_correct:
  ∀rows ids.
    cands r v rows = SOME ids ∧ EVERY (λ(f,g,n,p). ¬g) rows ⇒
    dt_eval r v (seq rows) = SOME ids
Proof
  Induct \\ simp [seq_def, cands_def, dt_eval_def, FORALL_PROD]
  \\ rw [] \\ gvs [feval_def, dt_eval_def]
  \\ gvs [AllCaseEqs(), dt_eval_def]
QED

(* --- the formula of a pattern --- *)

Theorem no_ref_list_EVERY[simp]:
  ∀ps. no_ref_list ps = EVERY no_ref ps
Proof
  Induct \\ simp [no_ref_def]
QED

Theorem lit_same_type_refl[local,simp]:
  lit_same_type l l
Proof
  Cases_on ‘l’ \\ simp [lit_same_type_def]
QED

Theorem CONS_eq_DROP[local]:
  ∀n xs y ys. y::ys = DROP n xs ⇒ oEL n xs = SOME y ∧ ys = DROP (n + 1) xs
Proof
  Induct \\ Cases_on ‘xs’ \\ simp [oEL_def] \\ rw []
  \\ res_tac \\ simp [ADD1]
QED

Theorem form_correct:
  (∀^s p v env r w pos.
     pmatch s p v env ≠ Match_type_error ∧ at r w pos = SOME v ∧
     (r = NONE ⇒ no_ref p) ∧ (∀refs. r = SOME refs ⇒ refs = s.refs) ⇒
     feval r w (form pos p) = SOME (∃b. pmatch s p v env = Match b)) ∧
  (∀^s ps vs env r w pos tag ws n.
     pmatch_list s ps vs env ≠ Match_type_error ∧
     at r w pos = SOME (Conv tag ws) ∧ vs = DROP n ws ∧
     (r = NONE ⇒ no_ref_list ps) ∧ (∀refs. r = SOME refs ⇒ refs = s.refs) ⇒
     feval r w (form_list pos n ps) =
       SOME (∃b. pmatch_list s ps vs env = Match b))
Proof
  ho_match_mp_tac pmatch_ind \\ rpt strip_tac
  >~ [‘pmatch _ (Pcon _ _) (Conv _ _)’]
  >- suspend "Pcon"
  >~ [‘Por _ _’]
  >- suspend "Por"
  >~ [‘pmatch _ (Pref _) (Loc _ _)’]
  >- suspend "Pref"
  >~ [‘pmatch_list _ (_::_) (_::_)’]
  >- suspend "list"
  \\ gvs [pmatch_def, form_def, feval_def, no_ref_def]
  \\ rw [] \\ gvs [teval_def] \\ gvs []
QED

Resume form_correct[Pcon]:
  gvs [pmatch_def, form_def, no_ref_def]
  \\ Cases_on ‘pmatch_stamps_ok stmp stmp' (LENGTH ps) (LENGTH vs)’ \\ gvs []
  \\ ‘OPTION_MAP FST stmp = OPTION_MAP FST stmp' ∧ LENGTH ps = LENGTH vs ⇒
      feval r w (form_list pos 0 ps) =
      SOME (∃b. pmatch_list s ps vs env = Match b)’ by
    (strip_tac \\ gvs []
     \\ first_x_assum $ qspecl_then [‘r’,‘w’,‘pos’,‘stmp'’,‘vs’,‘0’] mp_tac
     \\ simp [])
  \\ gvs [pmatch_stamps_ok_cases]
  \\ irule feval_mk_and \\ simp [feval_def]
  \\ qmatch_goalsub_abbrev_tac ‘mk_tag pos cn ty len sibs’
  \\ ‘feval r w (mk_tag pos cn ty len sibs) =
      SOME (cn = cn' ∧ LENGTH ps = LENGTH vs)’ by
    (irule feval_mk_tag \\ simp [feval_def, teval_def, Abbr‘ty’, Abbr‘sibs’]
     \\ simp [Abbr‘len’])
  \\ simp [] \\ Cases_on ‘cn = cn' ∧ LENGTH ps = LENGTH vs’ \\ gvs []
QED

Resume form_correct[Por]:
  gvs [pmatch_def, form_def, no_ref_def]
  \\ irule feval_mk_or \\ simp [feval_def]
  \\ Cases_on ‘PERM (pat_bindings p) (pat_bindings p')’ \\ gvs []
  \\ Cases_on ‘pmatch s p v env’ \\ gvs []
  \\ Cases_on ‘pmatch s p' v []’ \\ gvs []
QED

Resume form_correct[Pref]:
  gvs [pmatch_def, form_def, no_ref_def]
  \\ Cases_on ‘store_lookup lnum s.refs’ \\ gvs []
  \\ rename1 ‘store_lookup _ _ = SOME y’ \\ Cases_on ‘y’ \\ gvs []
  \\ first_x_assum $ qspecl_then [‘r’,‘w’,‘0::pos’] mp_tac
  \\ Cases_on ‘r’ \\ gvs [at_def]
QED

Resume form_correct[list]:
  imp_res_tac CONS_eq_DROP
  \\ gvs [pmatch_def, form_def, no_ref_def]
  \\ irule feval_mk_and \\ simp [feval_def]
  \\ ‘at r w (n::pos) = SOME v’ by simp [at_def]
  \\ Cases_on ‘pmatch s p v env’ \\ gvs []
  \\ last_x_assum drule \\ simp []
  \\ Cases_on ‘pmatch_list s ps (DROP (n + 1) ws) env’ \\ gvs []
QED

Finalise form_correct;

(* --- alternatives of or-patterns --- *)

(* f gives the result of matching each of the alternatives qs, and these
   results together correspond to the match result res *)
Definition picks_def:
  picks f qs res ⇔
    EVERY (λq. f q ≠ Match_type_error) qs ∧
    case res of
    | Match_type_error => F
    | No_match => EVERY (λq. f q = No_match) qs
    | Match bs =>
        ∃qs1 q qs2 cs.
          qs = qs1 ++ [q] ++ qs2 ∧ EVERY (λq. f q = No_match) qs1 ∧
          f q = Match cs ∧
          (ALL_DISTINCT (MAP FST bs) ⇒ PERM cs (bs: (mlstring # v) list))
End

Theorem picks_sing[local]:
  f q = res ∧ res ≠ Match_type_error ⇒ picks f [q] res
Proof
  rw [picks_def] \\ TOP_CASE_TAC \\ gvs []
  \\ qexists_tac ‘[]’ \\ simp []
QED

Theorem picks_MAP[local]:
  picks (λq. f (g q)) qs res ⇒ picks f (MAP g qs) res
Proof
  rw [picks_def, EVERY_MAP] \\ TOP_CASE_TAC \\ gvs [EVERY_MAP]
  \\ qexistsl [‘MAP g qs1’,‘g q’,‘MAP g qs2’] \\ simp [EVERY_MAP]
QED

Theorem picks_cong[local]:
  picks f qs res ∧ (∀q. MEM q qs ⇒ f q = g q) ⇒ picks g qs res
Proof
  Cases_on ‘res’ \\ rw [picks_def] \\ gvs [EVERY_MEM]
  \\ qexistsl [‘qs1’,‘q’,‘qs2’] \\ simp []
QED

Theorem picks_append_1[local]:
  picks f xs (Match bs) ∧ picks f ys res ⇒ picks f (xs ++ ys) (Match bs)
Proof
  rw [picks_def] \\ qexistsl [‘qs1’,‘q’,‘qs2 ++ ys’] \\ simp []
QED

Theorem picks_append_2[local]:
  picks f xs No_match ∧ picks f ys res ⇒ picks f (xs ++ ys) res
Proof
  rw [picks_def] \\ TOP_CASE_TAC \\ gvs []
  \\ qexistsl [‘xs ++ qs1’,‘q’,‘qs2’] \\ simp []
QED

Theorem map_match_eq[local,simp]:
  (map_match f r = Match_type_error ⇔ r = Match_type_error) ∧
  (map_match f r = No_match ⇔ r = No_match) ∧
  (map_match f r = Match b ⇔ ∃a. r = Match a ∧ b = f a)
Proof
  Cases_on ‘r’ \\ simp [] \\ metis_tac []
QED

Theorem picks_map_match[local]:
  picks f qs res ⇒
  picks (λq. map_match (combin$C APPEND t) (f q)) qs
        (map_match (combin$C APPEND t) res)
Proof
  Cases_on ‘res’ \\ rw [picks_def] \\ gvs []
  \\ qexistsl [‘qs1’,‘q’,‘qs2’] \\ simp []
  \\ gvs [ALL_DISTINCT_APPEND, PERM_APPEND_IFF]
QED

Definition comb_match_def:
  comb_match r1 r2 =
    case r1 of
    | Match_type_error => Match_type_error
    | Match b => map_match (combin$C APPEND b) r2
    | No_match => case r2 of
                  | Match_type_error => Match_type_error
                  | _ => No_match
End

Theorem pmatch_list_comb[local]:
  pmatch_list s (p::ps) (v::vs) [] =
  comb_match (pmatch s p v []) (pmatch_list s ps vs [])
Proof
  simp [pmatch_def, comb_match_def] \\ TOP_CASE_TAC \\ simp []
  \\ simp [Once pmatch_nil]
QED

Theorem cons_all_append[local]:
  ∀xs ys yss. cons_all (xs ++ ys) yss = cons_all xs yss ++ cons_all ys yss
Proof
  Induct \\ simp [cons_all_def]
QED

Theorem EVERY_cons_all[local]:
  ∀xs yss P. EVERY P (cons_all xs yss) ⇔ EVERY (λx. EVERY (λys. P (x::ys)) yss) xs
Proof
  Induct \\ simp [cons_all_def, EVERY_MAP]
QED

Theorem picks_cons_all[local]:
  picks f xs r1 ∧ picks g yss r2 ∧
  (∀x ys. h (x::ys) = comb_match (f x) (g ys)) ⇒
  picks h (cons_all xs yss) (comb_match r1 r2)
Proof
  strip_tac
  \\ ‘EVERY (λq. h q ≠ Match_type_error) (cons_all xs yss)’ by
    (gvs [EVERY_cons_all, picks_def, EVERY_MEM] \\ rw []
     \\ res_tac \\ simp [comb_match_def]
     \\ rpt CASE_TAC \\ gvs [])
  \\ Cases_on ‘r1’ \\ gvs [picks_def]
  >- (
    Cases_on ‘r2’ \\ gvs [comb_match_def, EVERY_cons_all]
    \\ gvs [EVERY_MEM] \\ rw [] \\ CASE_TAC \\ gvs []
    \\ metis_tac [MEM_APPEND, MEM])
  \\ Cases_on ‘r2’ \\ gvs [comb_match_def]
  >- (
    gvs [EVERY_cons_all] \\ gvs [EVERY_MEM] \\ rw []
    \\ rpt CASE_TAC \\ gvs [])
  \\ gvs [cons_all_append, cons_all_def]
  \\ qexistsl [‘cons_all qs1 (qs1' ++ [q'] ++ qs2') ++ MAP (CONS q) qs1'’,
               ‘q::q'’,‘MAP (CONS q) qs2' ++ cons_all qs2 (qs1' ++ [q'] ++ qs2')’]
  \\ simp [EVERY_cons_all, EVERY_MAP]
  \\ gvs [EVERY_MEM] \\ rw [] \\ res_tac \\ gvs [ALL_DISTINCT_APPEND]
  >- (Cases_on ‘g ys’ \\ gvs [] \\ res_tac \\ gvs [])
  \\ irule PERM_CONG \\ simp []
QED

Theorem PERM_reorder_bindings[local]:
  ALL_DISTINCT names ∧ PERM names (MAP FST binds) ⇒
  PERM binds (reorder_bindings names binds)
Proof
  rw [reorder_bindings_def]
  \\ qabbrev_tac ‘f = λn. (n, THE (ALOOKUP binds n))’
  \\ ‘MAP f (MAP FST binds) = binds’ by
    (‘ALL_DISTINCT (MAP FST binds)’ by metis_tac [ALL_DISTINCT_PERM]
     \\ simp [MAP_MAP_o] \\ irule EQ_TRANS
     \\ qexists_tac ‘MAP I binds’ \\ conj_tac
     >- (
       simp [MAP_EQ_f, FORALL_PROD, Abbr‘f’] \\ rw []
       \\ drule_all ALOOKUP_ALL_DISTINCT_MEM \\ simp [])
     \\ simp [])
  \\ metis_tac [PERM_MAP, PERM_SYM]
QED

Theorem LENGTH_alts_list[local]:
  ∀ps qs. MEM qs (alts_list ps) ⇒ LENGTH qs = LENGTH ps
Proof
  Induct \\ simp [alts_def]
  \\ rpt gen_tac \\ qspec_tac (‘alts h’,‘xs’)
  \\ Induct \\ simp [cons_all_def, MEM_MAP] \\ rw [] \\ res_tac \\ simp []
QED

Theorem alts_picks:
  (∀p ^s v.
     pmatch s p v [] ≠ Match_type_error ⇒
     picks (λq. pmatch s q v []) (alts p) (pmatch s p v [])) ∧
  (∀ps ^s vs.
     pmatch_list s ps vs [] ≠ Match_type_error ⇒
     picks (λqs. pmatch_list s qs vs []) (alts_list ps)
       (pmatch_list s ps vs []))
Proof
  ho_match_mp_tac alts_ind \\ rpt strip_tac \\ simp [alts_def]
  >~ [‘Por’] >- suspend "Por"
  >~ [‘Pcon’] >- suspend "Pcon"
  >~ [‘Pas’] >- suspend "Pas"
  >~ [‘Pref’] >- suspend "Pref"
  >~ [‘cons_all’] >- suspend "cons"
  \\ irule picks_sing \\ simp []
QED

Resume alts_picks[Por]:
  IF_CASES_TAC \\ simp []
  >- (irule picks_sing \\ simp [])
  \\ gvs [pmatch_def]
  \\ Cases_on ‘PERM (pat_bindings p) (pat_bindings p')’ \\ gvs []
  \\ ‘picks (λq. pmatch s q v []) (alts p) (pmatch s p v []) ∧
      picks (λq. pmatch s q v []) (alts p') (pmatch s p' v [])’ by
    (conj_tac \\ first_x_assum irule \\ strip_tac \\ gvs []
     \\ Cases_on ‘pmatch s p v []’ \\ gvs [])
  \\ Cases_on ‘pmatch s p v []’ \\ gvs []
  \\ Cases_on ‘pmatch s p' v []’ \\ gvs []
  >~ [‘reorder_bindings _ _’]
  >- (
    irule picks_append_2 \\ simp []
    \\ imp_res_tac pmatch_bindings \\ gvs []
    \\ qpat_x_assum ‘picks _ (alts p') _’ mp_tac \\ simp [picks_def] \\ rw []
    \\ qexistsl [‘qs1’,‘q’,‘qs2’] \\ simp [] \\ rw []
    \\ ‘ALL_DISTINCT (pat_bindings p')’ by metis_tac [ALL_DISTINCT_PERM]
    \\ gvs [] \\ irule PERM_TRANS \\ first_x_assum $ irule_at Any
    \\ irule PERM_reorder_bindings \\ simp [])
  >~ [‘picks _ _ No_match’]
  >- (irule picks_append_2 \\ simp [])
  \\ irule picks_append_1 \\ simp [SF SFY_ss]
QED

Resume alts_picks[Pcon]:
  Cases_on ‘v’ \\ gvs [pmatch_def]
  \\ rename1 ‘Conv stmp1 vs’
  \\ irule picks_MAP \\ simp []
  \\ qmatch_goalsub_abbrev_tac ‘picks _ _ res’
  \\ irule picks_cong
  \\ Cases_on ‘pmatch_stamps_ok stmp stmp1 (LENGTH ps) (LENGTH vs)’ \\ gvs []
  \\ Cases_on ‘OPTION_MAP FST stmp = OPTION_MAP FST stmp1 ∧
               LENGTH ps = LENGTH vs’
  >- (
    qexists_tac ‘λqs. pmatch_list s qs vs []’ \\ gvs [Abbr‘res’]
    \\ rw [] \\ imp_res_tac LENGTH_alts_list \\ gvs [pmatch_def])
  \\ qexists_tac ‘λq. No_match’ \\ conj_tac
  >- (rw [] \\ imp_res_tac LENGTH_alts_list \\ simp [pmatch_def])
  \\ gvs [picks_def, Abbr‘res’]
QED

Resume alts_picks[Pas]:
  gvs [pmatch_def]
  \\ irule picks_MAP \\ gvs [pmatch_def]
  \\ ‘∀q. pmatch s q v' [(v,v')] =
          map_match (combin$C APPEND [(v,v')]) (pmatch s q v' [])’ by
    (gen_tac \\ MATCH_ACCEPT_TAC (cj 1 pmatch_nil))
  \\ ‘picks (λq. pmatch s q v' []) (alts p) (pmatch s p v' [])’ by
    (first_x_assum irule \\ strip_tac \\ gvs [])
  \\ drule picks_map_match
  \\ disch_then $ qspec_then ‘[(v,v')]’ mp_tac
  \\ asm_rewrite_tac [] \\ simp []
QED

Resume alts_picks[Pref]:
  Cases_on ‘v’ \\ gvs [pmatch_def]
  \\ irule picks_MAP \\ gvs [pmatch_def]
  \\ Cases_on ‘store_lookup n s.refs’ \\ gvs []
  \\ rename1 ‘store_lookup _ _ = SOME y’ \\ Cases_on ‘y’ \\ gvs []
QED

Resume alts_picks[cons]:
  Cases_on ‘vs’ \\ gvs []
  >- gvs [pmatch_def]
  \\ gvs [pmatch_list_comb]
  \\ ‘pmatch s p h [] ≠ Match_type_error ∧
      pmatch_list s ps t [] ≠ Match_type_error’ by
    (gvs [comb_match_def] \\ rpt strip_tac \\ gvs []
     \\ Cases_on ‘pmatch s p h []’ \\ gvs [])
  \\ res_tac
  \\ drule_then drule picks_cons_all
  \\ disch_then irule \\ simp [pmatch_list_comb]
QED

Finalise alts_picks;

(* or-patterns that bind variables have been expanded *)
Definition or_ok_def:
  or_ok Pany = T ∧
  or_ok (Pvar v) = T ∧
  or_ok (Plit l) = T ∧
  or_ok (Pcon stmp ps) = or_ok_list ps ∧
  or_ok (Pas p v) = or_ok p ∧
  or_ok (Pref p) = or_ok p ∧
  or_ok (Por p1 p2) = NULL (pat_bindings p1) ∧
  or_ok_list [] = T ∧
  or_ok_list (p::ps) = (or_ok p ∧ or_ok_list ps)
End

Theorem or_ok_list_EVERY[simp]:
  ∀ps. or_ok_list ps = EVERY or_ok ps
Proof
  Induct \\ simp [or_ok_def]
QED

Theorem alts_ok:
  (∀p. EVERY (λq. or_ok q ∧ (no_ref p ⇒ no_ref q)) (alts p)) ∧
  (∀ps. EVERY (λqs. EVERY or_ok qs ∧ (EVERY no_ref ps ⇒ EVERY no_ref qs))
          (alts_list ps))
Proof
  ho_match_mp_tac alts_ind
  \\ rw [alts_def, or_ok_def, no_ref_def, EVERY_MAP, EVERY_cons_all]
  \\ gvs [EVERY_MEM] \\ rw [] \\ res_tac \\ gvs []
QED

Theorem pmatch_no_ref:
  (∀^s p v env.
     no_ref p ⇒
     pmatch s p v env = pmatch (s1:('c,'ffi) flatSem$state) p v env) ∧
  (∀^s ps vs env.
     no_ref_list ps ⇒
     pmatch_list s ps vs env =
     pmatch_list (s1:('c,'ffi) flatSem$state) ps vs env)
Proof
  ho_match_mp_tac pmatch_ind \\ rpt strip_tac
  \\ gvs [pmatch_def, no_ref_def]
  \\ rw [] \\ gvs []
  \\ TOP_CASE_TAC \\ gvs []
QED

(* describes the outcome of cands for the rows of a match *)
Definition row_ids_def:
  row_ids late ^s v n [] ids = (ids = []) ∧
  row_ids late s v n ((p,g:exp option,e:exp)::rows) ids =
    case pmatch s p v [] of
    | Match_type_error => F
    | No_match => row_ids late s v (n+1:num) rows ids
    | Match bs =>
        ∃q cs.
          pmatch s q v [] = Match cs ∧ or_ok q ∧ (no_ref p ⇒ no_ref q) ∧
          (ALL_DISTINCT (MAP FST bs) ⇒ PERM cs bs) ∧
          if IS_SOME g ∧ ~late then
            ∃ids1. ids = (T,n,q)::ids1 ∧ row_ids late s v (n+1) rows ids1
          else ids = [(F,n,q)]
End

Theorem add_alts_eq[local]:
  ∀ps rows.
    add_alts g n ps rows = MAP (λp. (form [] p,g,n,p)) ps ++ rows
Proof
  Induct \\ simp [add_alts_def]
QED

Theorem drop_row_append[local]:
  ∀xs ys. drop_row n (xs ++ ys) = drop_row n xs ++ drop_row n ys
Proof
  Induct \\ simp [drop_row_def, FORALL_PROD] \\ rw []
QED

Theorem drop_row_expand_rows[local]:
  ∀rows n k. n < k ⇒ drop_row n (expand_rows late k rows) = expand_rows late k rows
Proof
  Induct \\ simp [expand_rows_def, drop_row_def, FORALL_PROD, add_alts_eq]
  \\ rw [drop_row_append]
  \\ qspec_tac (‘alts p_1’,‘qs’) \\ Induct \\ simp [drop_row_def]
QED

Theorem drop_row_MAP[local]:
  ∀qs. drop_row n (MAP (λp. (f p,g,n,p)) qs) = []
Proof
  Induct \\ simp [drop_row_def]
QED

Theorem cands_append[local]:
  ∀xs ys.
    EVERY (λ(f,g,n,p). feval r v f = SOME F) xs ⇒
    cands r v (xs ++ ys) = cands r v ys
Proof
  Induct \\ simp [cands_def, FORALL_PROD]
QED

Theorem expand_rows_correct:
  ∀rows n.
    can_pmatch_all ^s (MAP FST rows) v ∧
    (r = NONE ⇒ no_ref_rows rows) ∧ (∀refs. r = SOME refs ⇒ refs = s.refs) ⇒
    ∃ids. cands r v (expand_rows late n rows) = SOME ids ∧
          row_ids late s v n rows ids
Proof
  Induct
  >- simp [expand_rows_def, cands_def, row_ids_def]
  \\ simp [FORALL_PROD] \\ qx_genl_tac [‘p’,‘g’,‘e’] \\ rpt gen_tac \\ strip_tac
  \\ first_x_assum $ qspec_then ‘n+1’ mp_tac
  \\ impl_tac >- gvs [can_pmatch_all_def, no_ref_rows_def]
  \\ strip_tac
  \\ gvs [can_pmatch_all_def]
  \\ drule (cj 1 alts_picks)
  \\ simp [expand_rows_def, add_alts_eq, row_ids_def]
  \\ ‘∀q. MEM q (alts p) ∧ pmatch s q v [] ≠ Match_type_error ⇒
          or_ok q ∧ (no_ref p ⇒ no_ref q) ∧
          feval r v (form [] q) = SOME (∃b. pmatch s q v [] = Match b)’ by
    (qspec_then ‘p’ assume_tac (cj 1 alts_ok)
     \\ gen_tac \\ strip_tac \\ gvs [EVERY_MEM] \\ res_tac \\ simp []
     \\ irule (cj 1 form_correct) \\ simp [at_def]
     \\ gvs [no_ref_rows_def])
  \\ Cases_on ‘pmatch s p v []’ \\ gvs [picks_def]
  >- (
    strip_tac \\ DEP_ONCE_REWRITE_TAC [cands_append] \\ simp []
    \\ gvs [EVERY_MAP, EVERY_MEM])
  \\ strip_tac \\ gvs []
  \\ rewrite_tac [GSYM APPEND_ASSOC, MAP_APPEND, MAP]
  \\ DEP_ONCE_REWRITE_TAC [cands_append]
  \\ conj_tac >- gvs [EVERY_MAP, EVERY_MEM]
  \\ simp [cands_def]
  \\ simp [drop_row_append, drop_row_expand_rows, drop_row_MAP]
  \\ rw [PULL_EXISTS] \\ gvs []
QED

(* decoding the encoded names *)

Theorem sum_string_ords_eq:
  sum_string_ords i s = SUM (MAP (\c. ORD c - 35) (DROP i (explode s)))
Proof
  measureInduct_on `(\i. strlen s - i) i`
  \\ Cases_on ‘s’
  \\ simp [Once sum_string_ords_def, strlen_def, strsub_def]
  \\ rw [rich_listTheory.DROP_EL_CONS, listTheory.DROP_LENGTH_TOO_LONG]
QED

Theorem dec_enc_aux:
  !xs. dec_name_to_num (implode (enc_num_to_name_aux i xs)) =
  i + SUM (MAP (\c. ORD c - 35) xs)
Proof
  measureInduct_on `I i`
  \\ simp [Once enc_num_to_name_aux_def]
  \\ CASE_TAC \\ simp [dec_name_to_num_def, sum_string_ords_eq]
QED

Theorem dec_enc:
  dec_name_to_num (enc_num_to_name i) = i
Proof
  simp [enc_num_to_name_def, dec_enc_aux]
QED

Theorem enc_num_to_name_inj:
  (enc_num_to_name i = enc_num_to_name j) = (i = j)
Proof
  metis_tac [dec_enc]
QED

(* lists and lookups *)

Theorem COND_false:
  ~ P ==> ((if P then x else y) = y)
Proof
  simp []
QED

Theorem MEM_enumerate_EL:
  !xs i x. MEM x (enumerate i xs) = (?j. j < LENGTH xs /\ x = (i + j, EL j xs))
Proof
  Induct \\ rw [miscTheory.enumerate_def]
  \\ simp [arithmeticTheory.LT_SUC]
  \\ EQ_TAC \\ rw []
  \\ simp [EL_CONS, ADD1]
  \\ simp [GSYM ADD1]
  \\ qexists_tac `0` \\ simp []
QED

Theorem ALL_DISTINCT_enumerate:
  !xs i. ALL_DISTINCT (enumerate i xs)
Proof
  Induct \\ rw [miscTheory.enumerate_def, MEM_enumerate_EL]
QED

Definition pure_eval_to_def:
  pure_eval_to s env exp v = (evaluate env s [exp] = (s, Rval [v]))
End

Theorem pmatch_list_Match_IMP_LENGTH:
  !xs ys env env' s. pmatch_list s xs ys env = Match env' ==>
  LENGTH xs = LENGTH ys
Proof
  Induct
  >- (
    Cases \\ simp [flatSemTheory.pmatch_def]
  )
  >- (
    gen_tac \\ Cases \\ simp [flatSemTheory.pmatch_def]
    \\ simp [CaseEq "match_result"]
    \\ metis_tac []
  )
QED

Theorem pmatch_list_append_Match_exists:
  (pmatch_list s (xs ++ ys) vs pre_bindings = Match bindings) =
  (?vs1 vs2 bindings1. vs = vs1 ++ vs2 /\
  pmatch_list s xs vs1 pre_bindings = Match bindings1 /\
  pmatch_list s ys vs2 bindings1 = Match bindings)
Proof
  Cases_on `LENGTH vs <> LENGTH xs + LENGTH ys`
  >- (
    EQ_TAC \\ rw []
    \\ imp_res_tac pmatch_list_Match_IMP_LENGTH
    \\ fs []
  )
  \\ fs [listTheory.LENGTH_EQ_SUM]
  \\ simp [flatPropsTheory.pmatch_list_append]
  \\ simp [CaseEq "match_result"]
  \\ EQ_TAC \\ rw []
  \\ imp_res_tac pmatch_list_Match_IMP_LENGTH
  \\ fs []
  \\ rfs [listTheory.APPEND_LENGTH_EQ]
  \\ metis_tac []
QED

Definition ALOOKUP_rel_def:
  ALOOKUP_rel P R env1 env2 =
  (!x. P x ==> OPTREL R (ALOOKUP env1 x) (ALOOKUP env2 x))
End

Theorem ALOOKUP_rel_empty:
  ALOOKUP_rel P R [] []
Proof
  simp [ALOOKUP_rel_def, OPTREL_def]
QED

Theorem ALOOKUP_rel_cons_false:
  (~ P x ==> ALOOKUP_rel P R ((x, y) :: env1) env2 = ALOOKUP_rel P R env1 env2)
  /\
  (~ P x ==> ALOOKUP_rel P R env1 ((x, y) :: env2) = ALOOKUP_rel P R env1 env2)
Proof
  simp [ALOOKUP_rel_def]
  \\ metis_tac [COND_CLAUSES]
QED

Theorem ALOOKUP_rel_APPEND_L_false:
  EVERY ((~) o P o FST) xs ==>
  ALOOKUP_rel P R (xs ++ ys) zs =
  ALOOKUP_rel P R ys zs
Proof
  rw [ALOOKUP_rel_def, ALOOKUP_APPEND]
  \\ EQ_TAC \\ rw []
  \\ first_x_assum drule
  \\ CASE_TAC \\ simp []
  \\ drule ALOOKUP_MEM
  \\ fs [EVERY_MEM, FORALL_PROD]
  \\ metis_tac []
QED

Theorem ALOOKUP_rel_refl:
  (!x y. P x /\ MEM (x, y) xs ==> R y y) ==> ALOOKUP_rel P R xs xs
Proof
  rw [ALOOKUP_rel_def]
  \\ Cases_on `ALOOKUP xs x`
  \\ simp [OPTREL_def]
  \\ metis_tac [ALOOKUP_MEM]
QED

Theorem ALOOKUP_rel_cons:
  (P x ==> R y z) /\ ALOOKUP_rel P R ys zs ==>
  ALOOKUP_rel P R ((x, y) :: ys) ((x, z) :: zs)
Proof
  rw [ALOOKUP_rel_def] \\ rw [] \\ simp [OPTREL_def]
QED

Theorem ALOOKUP_rel_mono:
  ALOOKUP_rel P R xs ys /\
  (!x y z. P' x ==> P x) /\
  (!x y z. P' x /\ R y z ==> R' y z) ==>
  ALOOKUP_rel P' R' xs ys
Proof
  rw [ALOOKUP_rel_def]
  \\ fs [OPTREL_def]
  \\ metis_tac []
QED

Theorem ALOOKUP_rel_mono_rel:
  (!y z. R y z ==> R' y z) ==>
  ALOOKUP_rel P R xs ys ==>
  ALOOKUP_rel P R' xs ys
Proof
  metis_tac [ALOOKUP_rel_mono]
QED

Theorem ALOOKUP_rel_append_suff:
  ALOOKUP_rel P R xs1 xs3 /\ ALOOKUP_rel P R xs2 xs4 ==>
  ALOOKUP_rel P R (xs1 ++ xs2) (xs3 ++ xs4)
Proof
  rw [ALOOKUP_rel_def, ALOOKUP_APPEND]
  \\ res_tac
  \\ EVERY_CASE_TAC
  \\ fs [OPTREL_def]
QED

Theorem ALOOKUP_rel_EQ_ALOOKUP:
  ALOOKUP_rel P (=) xs ys /\ P x ==>
  ALOOKUP xs x = ALOOKUP ys x
Proof
  simp [ALOOKUP_rel_def]
QED

Theorem ALOOKUP_rel_eq_fst:
  !xs ys.
  LIST_REL (\x y. FST x = FST y /\ (P (FST x) ==> R (SND x) (SND y))) xs ys ==>
  ALOOKUP_rel P R xs ys
Proof
  Induct_on `LIST_REL`
  \\ simp [ALOOKUP_rel_def, OPTREL_THM, FORALL_PROD]
  \\ rpt strip_tac \\ IF_CASES_TAC \\ gvs [OPTREL_THM]
QED

Theorem env_set_v_noop:
  an_env with <| v := env.v |> = env
Proof
  simp [environment_component_equality]
QED

Theorem pat_bindings_evaluate_FOLDR_lemma:
  !h xs.
  (!x. MEM x xs ==> IS_SOME (f x)) /\
  (!x. IMAGE (THE o f) (set xs) ⊆ new_names) /\
  (!x. MEM x xs ==> (!env2.
    ALOOKUP_rel (\x. x ∉ new_names) (=) env2.v env.v ==>
    evaluate env2 s [g x] = (s, Rval [h x])))
  ==>
  !env2.
  ALOOKUP_rel (\x. x ∉ new_names) (=) env2.v env.v ==>
  evaluate env2 s
    [FOLDR (λx exp. flatLang$Let t (f x) (g x) exp) exp xs] =
  evaluate (env2 with v := MAP (λx. (THE (f x), h x)) (REVERSE xs) ++ env2.v)
        s [exp]
Proof
  gen_tac \\ Induct \\ simp [env_set_v_noop]
  \\ rw []
  \\ simp [evaluate_def]
  \\ fs [DISJ_IMP_THM, FORALL_AND_THM, IMP_CONJ_THM, IS_SOME_EXISTS]
  \\ rfs []
  \\ simp [miscTheory.opt_bind_def, ALOOKUP_rel_cons_false]
  \\ simp_tac bool_ss [GSYM APPEND_ASSOC, APPEND]
QED

(* a note on 'naming' below. the existing (encoded) names in the program
   (in the original x and exp)
   are < j for starting val j. during the recursion, j increases to i, with
   new names i < nm < j appearing in the new env, and in *expressions* in
   n_bindings. note *names* in n_bindings/pre_bindings come from the original
   program. also new/old names mix in env, thus the many filters. *)

Theorem pmatch_no_bindings[local]:
  pmatch s p v env = Match env1 ∧ NULL (pat_bindings p) ⇒ env1 = env
Proof
  rw [] \\ imp_res_tac flatPropsTheory.pmatch_extend \\ gvs [NULL_EQ]
QED

Theorem compile_pat_bindings_simulation:
  ! t i n_bindings exp exp2 spt s vs pre_bindings bindings env s2 res vset.
  compile_pat_bindings t i n_bindings exp = (spt, exp2) /\
  pmatch_list s (MAP FST n_bindings) vs pre_bindings = Match bindings /\
  evaluate env s [exp2] = (s2, res) /\
  LIST_REL (\(_, k, v_exp) v. !env2. k ∈ domain spt /\
        ALOOKUP_rel ((\k. j <= k /\ k < i) o dec_name_to_num) (=) env2.v env.v
        ==>
        pure_eval_to s env2 v_exp v)
    n_bindings vs /\
  EVERY ((\k. k < j) o dec_name_to_num o FST) pre_bindings /\
  j < i /\
  ALOOKUP_rel ((\k. k <= j) o dec_name_to_num) (=) env.v
    (pre_bindings ++ base_vs) /\
  EVERY (\(p, k, _). EVERY (\nm. dec_name_to_num nm < j) (pat_bindings p) /\
        j < k /\ k < i) n_bindings /\
  EVERY (or_ok o FST) n_bindings
  ==>
  ?env2. evaluate env2 s [exp] = (s2, res) /\
  ALOOKUP_rel ((\k. k <= j) o dec_name_to_num) (=) env2.v (bindings ++ base_vs)
Proof
  ho_match_mp_tac compile_pat_bindings_ind
  \\ rpt conj_tac
  \\ simp_tac bool_ss [compile_pat_bindings_def, flatSemTheory.pmatch_def,
        PULL_EXISTS, EVERY_DEF, PAIR_EQ, MAP, LIST_REL_NIL, LIST_REL_CONS1,
        LIST_REL_CONS2, FORALL_PROD]
  \\ rpt strip_tac
  >~ [‘Por’]
  >- suspend "Por"
  \\ fs [] \\ rveq \\ fs []
  \\ fs [flatSemTheory.pmatch_def, or_ok_def]
  >~ [‘Pvar’] >- suspend "Pvar"
  >~ [‘Plit’] >- suspend "Plit"
  >~ [‘Pcon’] >- suspend "Pcon"
  >~ [‘Pas’] >- suspend "Pas"
  >~ [‘Pref’] >- suspend "Pref"
  \\ metis_tac []
QED

Resume compile_pat_bindings_simulation[Pvar]:
  rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ fs [evaluate_def]
  \\ qpat_x_assum `!env. _ ==> pure_eval_to _ _ x _` mp_tac
  \\ disch_then (qspec_then `env` mp_tac)
  \\ simp [pure_eval_to_def, ALOOKUP_rel_refl]
  \\ strip_tac
  \\ gvs [pat_bindings_def]
  \\ last_x_assum (drule_then drule)
  \\ simp [miscTheory.opt_bind_def]
  \\ disch_then irule
  \\ simp [miscTheory.opt_bind_def]
  \\ simp [ALOOKUP_rel_cons]
  \\ first_x_assum (fn t => mp_tac t \\ match_mp_tac LIST_REL_mono)
  \\ simp [FORALL_PROD, ALOOKUP_rel_cons_false]
QED

Resume compile_pat_bindings_simulation[Plit]:
  qmatch_asmsub_abbrev_tac `pmatch _ (Plit l) lv`
  \\ Cases_on `lv` \\ fs [flatSemTheory.pmatch_def]
  \\ qpat_x_assum `_ = Match _` mp_tac
  \\ simp [CaseEq "match_result", bool_case_eq]
  \\ rw []
  \\ metis_tac []
QED

Resume compile_pat_bindings_simulation[Pas]:
  gs [pat_bindings_def, EVERY_APPEND]
  \\ gvs [CaseEq "match_result"]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ qpat_x_assum `!env. _ ==> pure_eval_to _ _ x _` mp_tac
  \\ disch_then (qspec_then `env` mp_tac)
  \\ rw [evaluate_def, pure_eval_to_def, ALOOKUP_rel_refl]
  \\ gs [evaluate_def, PULL_EXISTS, miscTheory.opt_bind_def]
  \\ last_x_assum (first_assum o mp_then (Pat `evaluate _ _ _ = _`) mp_tac)
  \\ simp []
  \\ disch_then irule
  \\ conj_tac
  >- (
    irule EVERY_MONOTONIC
    \\ qpat_assum ‘EVERY (λ(p,k,_). _) m’ $ irule_at Any
    \\ simp [FORALL_PROD])
  \\ qpat_assum ‘pmatch s p _ _ = Match _’ (irule_at Any) \\ simp []
  \\ first_assum (irule_at Any)
  \\ gs [miscTheory.opt_bind_def]
  \\ ‘¬((λk. k ≤ j) o dec_name_to_num) (enc_num_to_name (i + 1))’
    by simp [dec_enc]
  \\ simp [ALOOKUP_rel_cons_false]
  \\ irule_at Any ALOOKUP_rel_cons \\ simp []
  \\ rw []
  >- (
    simp [pure_eval_to_def, evaluate_def, CaseEq "option"]
    \\ drule_then (fn t => DEP_REWRITE_TAC [t]) ALOOKUP_rel_EQ_ALOOKUP
    \\ simp [dec_enc])
  \\ irule_at Any LIST_REL_mono
  \\ first_x_assum (irule_at Any)
  \\ simp [FORALL_PROD, SF DNF_ss]
  \\ rw [] \\ gs[]
  \\ first_x_assum irule
  \\ pop_assum mp_tac
  \\ rw [ALOOKUP_rel_def]
  \\ rw [] \\ gs [dec_enc]
QED

Resume compile_pat_bindings_simulation[Pref]:
  (* Pref *)
  qpat_x_assum `_ = Match _` mp_tac
  \\ qmatch_goalsub_abbrev_tac `pmatch _ (Pref _) ref_v`
  \\ Cases_on `ref_v` \\ simp [flatSemTheory.pmatch_def]
  \\ rw [CaseEq "match_result", option_case_eq, CaseEq "store_v"]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ qpat_x_assum `!env. _ ==> pure_eval_to _ _ x _` mp_tac
  \\ disch_then (qspec_then `env` mp_tac)
  \\ simp [evaluate_def, pure_eval_to_def, ALOOKUP_rel_refl]
  \\ strip_tac
  \\ gvs [evaluate_def, do_app_def]
  \\ last_x_assum (first_assum o mp_then (Pat `evaluate _ _ _ = _`) mp_tac)
  \\ simp []
  \\ disch_then match_mp_tac
  \\ simp [CaseEq "match_result", PULL_EXISTS]
  \\ rpt (CHANGED_TAC (asm_exists_tac \\ simp []))
  \\ fs [miscTheory.opt_bind_def, pat_bindings_def]
  \\ simp [ALOOKUP_rel_cons_false, dec_enc]
  \\ fs [store_lookup_def]
  \\ rw []
  >- (
    rw [pure_eval_to_def, evaluate_def, option_case_eq]
    \\ drule_then (fn t => DEP_REWRITE_TAC [t]) ALOOKUP_rel_EQ_ALOOKUP
    \\ simp [dec_enc]
  )
  >- (
    first_x_assum (fn t => mp_tac t \\ match_mp_tac LIST_REL_mono)
    \\ simp [FORALL_PROD]
    \\ rw []
    \\ first_x_assum irule
    \\ rw [ALOOKUP_rel_def]
    \\ drule_then (fn t => DEP_REWRITE_TAC [t]) ALOOKUP_rel_EQ_ALOOKUP
    \\ simp [dec_enc, FILTER_FILTER]
    \\ IF_CASES_TAC \\ gvs [dec_enc]
  )
  >- (
    fs [EVERY_MEM, FORALL_PROD]
    \\ rw [] \\ res_tac \\ simp []
  )
QED

Resume compile_pat_bindings_simulation[Pcon]:
  (* Pcon *)
  qmatch_asmsub_abbrev_tac `pmatch _ (Pcon stmp _) con_v`
  \\ qpat_x_assum `_ = Match _` mp_tac
  \\ simp [CaseEq "match_result"]
  \\ rw []
  \\ Cases_on `con_v` \\ fs [flatSemTheory.pmatch_def]
  \\ rename [`Conv stmp' con_vs`]
  \\ fs [bool_case_eq]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ fs [MAP_MAP_o |> REWRITE_RULE [o_DEF], UNCURRY, Q.ISPEC `SND` ETA_THM]
  \\ fs [LENGTH_enumerate, MAP_enumerate_MAPi, MAPi_eq_MAP]
  \\ qpat_x_assum `evaluate _ _ [FOLDR _ _ _] = _` mp_tac
  \\ simp [ELIM_UNCURRY]
  \\ DEP_REWRITE_TAC [Q.ISPEC
      `\ (x : (num # 'y) # 'z). EL (FST (FST x)) (con_vs : v list)`
      pat_bindings_evaluate_FOLDR_lemma |> Q.GEN `new_names`]
  \\ simp []
  \\ conj_tac >- (
    qexists_tac `{x | ~ (dec_name_to_num x < i)}`
    \\ simp [SUBSET_DEF, MEM_FILTER, MEM_MAPi, PULL_EXISTS]
    \\ simp [dec_enc, ALOOKUP_rel_refl]
    \\ rw [IS_SOME_EXISTS]
    \\ qpat_x_assum `!env. _ ==> pure_eval_to _ _ x _`
      (qspec_then `env2` mp_tac)
    \\ DEP_REWRITE_TAC [COND_false]
    \\ simp [PULL_EXISTS, NULL_FILTER, MEM_MAPi]
    \\ asm_exists_tac \\ simp []
    \\ impl_tac \\ simp [pure_eval_to_def, evaluate_def, do_app_def]
    \\ drule_then irule ALOOKUP_rel_mono
    \\ simp []
  )
  \\ rpt strip_tac
  \\ gvs [Q.ISPEC `Match m` EQ_SYM_EQ]
  \\ fs [PULL_EXISTS, pmatch_list_append_Match_exists]
  \\ last_x_assum (drule_then (drule_then drule))
  \\ simp []
  \\ disch_then irule
  \\ DEP_REWRITE_TAC [ALOOKUP_rel_APPEND_L_false]
  \\ simp [MAP_APPEND, REVERSE_APPEND, MEM_MAP, MEM_FILTER,
    EVERY_MEM, MEM_MAPi, PULL_EXISTS, dec_enc, FORALL_PROD]
  \\ simp []
  \\ rpt strip_tac
  >~ [‘LIST_REL _ (MAPi _ _ ++ _) _’]
  >- (
    irule LIST_REL_APPEND_suff
    \\ conj_tac
    >- (
      (* new elements *)
      simp [LIST_REL_EL_EQN, LENGTH_enumerate, EL_enumerate, EL_MAP]
      \\ simp [pure_eval_to_def, evaluate_def, option_case_eq]
      \\ rw []
      \\ drule_then (fn t => DEP_REWRITE_TAC [t]) ALOOKUP_rel_EQ_ALOOKUP
      \\ simp [dec_enc]
      \\ fs [sptreeTheory.domain_lookup]
      \\ simp [ALOOKUP_APPEND, option_case_eq]
      \\ DEP_REWRITE_TAC [GSYM MEM_ALOOKUP |> Q.SPEC `MAP f zs`]
      \\ simp [MEM_MAP, EXISTS_PROD, MEM_FILTER, MEM_MAPi, enc_num_to_name_inj]
      \\ simp [MAP_MAP_o, o_DEF, MAP_REVERSE]
      \\ irule ALL_DISTINCT_MAP_INJ
      \\ simp [MEM_FILTER, FORALL_PROD, MEM_MAPi, enc_num_to_name_inj]
      \\ irule FILTER_ALL_DISTINCT
      \\ simp [MAPi_enumerate_MAP]
      \\ irule ALL_DISTINCT_MAP_INJ
      \\ simp [FORALL_PROD, ALL_DISTINCT_enumerate]
    )
    (* prior env *)
    \\ first_x_assum (fn t => mp_tac t \\ match_mp_tac LIST_REL_mono)
    \\ simp [FORALL_PROD]
    \\ rpt strip_tac
    \\ first_x_assum irule
    \\ simp []
    \\ conj_tac >- (IF_CASES_TAC \\ simp [])
    \\ rw [ALOOKUP_rel_def]
    \\ drule_then (fn t => DEP_REWRITE_TAC [t]) ALOOKUP_rel_EQ_ALOOKUP
    \\ simp [ALOOKUP_APPEND, option_case_eq, ALOOKUP_NONE, MEM_MAP, FORALL_PROD,
        MEM_FILTER, MEM_MAPi]
    \\ CCONTR_TAC \\ fs []
    \\ fs [dec_enc]
  )
  >>~- ([‘MEM (_,_,_) _’],
        fs [EVERY_MEM, FORALL_PROD] \\ res_tac \\ simp [])
  \\ fs [pat_bindings_def, pats_bindings_FLAT_MAP, EVERY_FLAT, EVERY_REVERSE]
  \\ fs [EVERY_EL, FORALL_PROD, UNCURRY, EL_MAP, MEM_EL]
QED

Resume compile_pat_bindings_simulation[Por]:
  gvs [or_ok_def]
  \\ rename1 ‘pmatch s (Por p1 p2) v pre_bindings’
  \\ Cases_on ‘pmatch s (Por p1 p2) v pre_bindings’ \\ gvs [AllCaseEqs()]
  \\ drule pmatch_no_bindings
  \\ rw [flatLangTheory.pat_bindings_def]
  \\ last_x_assum irule \\ simp [SF SFY_ss]
QED

Finalise compile_pat_bindings_simulation;

Theorem do_if_Boolv:
  do_if (Boolv x) y z = SOME (if x then y else z)
Proof
  EVAL_TAC \\ EVERY_CASE_TAC \\ fs []
QED

Theorem evaluate_Bool:
  evaluate env s [Bool t b] = (s, Rval [Boolv b])
Proof
  rw [evaluate_def, Boolv_def, Bool_def,
      backend_commonTheory.bool_to_tag_def,
      backend_commonTheory.true_tag_def,
      backend_commonTheory.false_tag_def]
  \\ gs []
QED

Theorem SmartIf_thm:
  SmartIf t e p q =
    if ?t. e = Bool t T then p else
    if ?t. e = Bool t F then q else
    If t e p q
Proof
  simp [SmartIf_def, Bool_def, backend_commonTheory.bool_to_tag_def]
  \\ rw [] \\ gs []
  \\ rpt CASE_TAC \\ gs []
QED

Theorem evaluate_SmartIf:
  evaluate env s [SmartIf t x y z] = evaluate env s [If t x y z]
Proof
   rw [pure_eval_to_def]
   \\ simp [evaluate_def, SmartIf_thm] \\ rw []
   \\ rw [evaluate_def, evaluate_Bool, do_if_Boolv]
QED

(* --- code for tests --- *)

Theorem evaluate_path_exp[local]:
  ∀pos y.
    evaluate env s [v] = (s, Rval [w]) ∧ at r w pos = SOME y ∧
    (∀refs. r = SOME refs ⇒ refs = s.refs) ⇒
    evaluate env s [path_exp t v pos] = (s, Rval [y])
Proof
  Induct \\ rw [at_def, path_exp_def]
  \\ gvs [AllCaseEqs(), evaluate_def, do_app_def, oEL_THM]
QED

Theorem do_app_Equality_Litv[local]:
  do_app s (Src Equality) [Litv l1; Litv l2] =
    if lit_same_type l1 l2 then SOME (s, Rval (Boolv (l1 = l2))) else NONE
Proof
  mp_tac (Q.SPECL [`semanticPrimitives$Litv l1`, `semanticPrimitives$Litv l2`]
    (CONJUNCT1 semanticPrimitivesTheory.do_compare_eq)) >>
  simp [semanticPrimitivesTheory.do_compare_def, semanticPrimitivesTheory.do_eq_def] >>
  Cases_on `compare_lit l1 l2` >>
  simp [do_app_def, do_cmp_def] >>
  IF_CASES_TAC >> simp []
QED

Theorem evaluate_test_exp[local]:
  evaluate env s [x] = (s, Rval [w]) ∧ teval test w = SOME b ⇒
  evaluate env s [test_exp t test x] = (s, Rval [Boolv b])
Proof
  Cases_on ‘test’
  \\ rw [teval_def, test_exp_def]
  \\ gvs [AllCaseEqs(), evaluate_def, do_app_Equality_Litv]
  \\ gvs [do_app_def, encode_ctor_tag_eq, lit_same_type_sym]
  \\ AP_TERM_TAC \\ simp [EQ_IMP_THM]
QED

Theorem evaluate_form_exp:
  ∀f b.
    evaluate env s [v] = (s, Rval [w]) ∧ feval r w f = SOME b ∧
    (∀refs. r = SOME refs ⇒ refs = s.refs) ⇒
    evaluate env s [form_exp t v f] = (s, Rval [Boolv b])
Proof
  Induct \\ rw [feval_def, form_exp_def]
  \\ gvs [evaluate_Bool, evaluate_SmartIf, AllCaseEqs()]
  >- (
    irule evaluate_test_exp
    \\ qpat_x_assum ‘teval _ _ = _’ $ irule_at Any
    \\ irule evaluate_path_exp
    \\ qpat_x_assum ‘at _ _ _ = _’ $ irule_at Any \\ simp [])
  \\ simp [evaluate_def, do_if_Boolv, evaluate_Bool]
QED

(* --- code for the bindings of a pattern --- *)

Definition agree_def:
  agree j env2 l = ALOOKUP_rel ((\k. k ≤ j) ∘ dec_name_to_num) (=) env2.v l
End

Theorem agree_PERM:
  agree j env2 (cs ++ l) ∧ PERM cs bs ∧ ALL_DISTINCT (MAP FST bs) ⇒
  agree j env2 (bs ++ l)
Proof
  rw [agree_def, ALOOKUP_rel_def]
  \\ ‘ALOOKUP cs = ALOOKUP bs’ by
    (irule ALOOKUP_ALL_DISTINCT_PERM_same
     \\ ‘PERM (MAP FST cs) (MAP FST bs)’ by simp [PERM_MAP]
     \\ imp_res_tac PERM_LIST_TO_SET \\ simp []
     \\ imp_res_tac ALL_DISTINCT_PERM)
  \\ gvs [ALOOKUP_APPEND]
QED

Theorem evaluate_compile_pat_rhs:
  pmatch s p y [] = Match cs ∧ PERM cs bs ∧ ALL_DISTINCT (MAP FST bs) ∧
  ALOOKUP env.v (enc_num_to_name j) = SOME y ∧ j < i ∧ or_ok p ∧
  EVERY (λnm. dec_name_to_num nm < j) (pat_bindings p) ⇒
  ∃env2.
    evaluate env s
      [compile_pat_rhs t i (Var_local t (enc_num_to_name j)) (p,e)] =
    evaluate env2 s [e] ∧ agree j env2 (bs ++ env.v)
Proof
  rw [compile_pat_rhs_def] \\ irule_at Any agree_PERM
  \\ ntac 2 $ first_assum $ irule_at Any
  \\ qmatch_goalsub_abbrev_tac ‘SND rhs’
  \\ ‘∃spt exp2. rhs = (spt,exp2)’ by metis_tac [PAIR]
  \\ gvs [markerTheory.Abbrev_def]
  \\ ‘∃s2 res. evaluate env s [exp2] = (s2,res)’ by metis_tac [PAIR]
  \\ qpat_x_assum ‘_ = compile_pat_bindings _ _ _ _’ (assume_tac o GSYM)
  \\ drule compile_pat_bindings_simulation
  \\ disch_then $ qspecl_then [‘j’,‘env.v’,‘s’,‘[y]’,‘[]’,‘cs’,‘env’] mp_tac
  \\ simp [flatSemTheory.pmatch_def, agree_def]
  \\ impl_tac
  >- (
    simp [ALOOKUP_rel_refl, pure_eval_to_def, evaluate_def] \\ rw []
    \\ gvs [ALOOKUP_rel_def]
    \\ first_x_assum $ qspec_then ‘enc_num_to_name j’ mp_tac
    \\ simp [dec_enc])
  \\ rw [] \\ metis_tac []
QED

Theorem agree_refl[simp]:
  agree j env env.v
Proof
  simp [agree_def, ALOOKUP_rel_refl]
QED

(* --- join points around the code --- *)

Definition is_exit_def[simp]:
  is_exit (Rerr (Rraise (ExitTo n vs))) = T ∧
  is_exit _ = F
End

Theorem is_exit_thm:
  is_exit r ⇔ ∃n vs. r = Rerr (Rraise (ExitTo n vs))
Proof
  Cases_on ‘r’ \\ simp [] \\ Cases_on ‘e’ \\ simp []
  \\ rename1 ‘Rraise x’ \\ Cases_on ‘x’ \\ simp []
QED

Definition nums_ok_def:
  nums_ok k [] = T ∧
  nums_ok k ((ko,r:pat # exp option # exp)::rows) =
    case ko of
    | NONE => nums_ok k rows
    | SOME n => n = k ∧ nums_ok (k+1:num) rows
End

Theorem nums_ok_LESS[local]:
  ∀rows k n r. nums_ok k rows ∧ MEM (SOME n,r) rows ⇒ k ≤ n
Proof
  Induct \\ simp [FORALL_PROD] \\ Cases \\ simp [nums_ok_def]
  \\ rw [] \\ simp [] \\ res_tac \\ simp []
QED

(* relates the result (s,r) of an expression to the result res of the same
   expression with joins_exp around it *)
Definition joins_res_def:
  joins_res env t late fail m k rows (^s,r) res ⇔
    (¬is_exit r ⇒ res = (s,r)) ∧
    (∀n vs. r = Rerr (Rraise (ExitTo (count_shared rows + n) vs)) ⇒
            res = (s,Rerr (Rraise (ExitTo n vs)))) ∧
    (∀n vs p g e s2 r2.
       r = Rerr (Rraise (ExitTo n vs)) ∧ MEM (SOME (k + n),p,g,e) rows ∧
       LENGTH vs = LENGTH (pat_bindings p) ∧
       ALL_DISTINCT (pat_bindings p) ∧
       evaluate (env with v := ZIP (pat_bindings p,vs) ++ env.v) s
         [body_exp t late fail (m - (k + n) - 1) g e] = (s2,r2) ⇒
       (¬is_exit r2 ⇒ res = (s2,r2)) ∧
       ∀n1 vs1.
         r2 = Rerr (Rraise (ExitTo (m - (k + n) - 1 + n1) vs1)) ⇒
         res = (s2,Rerr (Rraise (ExitTo n1 vs1))))
End

Theorem evaluate_Join[local]:
  ¬is_exit (SND (evaluate env ^s [x])) ⇒
  evaluate env s [Join t xs rhs x] = evaluate env s [x]
Proof
  rw [evaluate_def] \\ rpt CASE_TAC \\ gvs []
QED

Theorem joins_res_NONE[local]:
  joins_res env t late fail m k ((NONE,r)::rows) x res =
  joins_res env t late fail m k rows x res
Proof
  Cases_on ‘x’ \\ simp [joins_res_def, count_shared_def]
QED

Theorem joins_exp_correct:
  ∀rows k x.
    nums_ok k rows ∧ m = k + count_shared rows ⇒
    joins_res env t late fail m k rows
      (evaluate env s [x])
      (evaluate env s [joins_exp t late fail m rows x])
Proof
  Induct
  >- (
    rw [joins_exp_def] \\ Cases_on ‘evaluate env s [x]’
    \\ simp [joins_res_def, count_shared_def])
  \\ simp [FORALL_PROD] \\ qx_genl_tac [‘ko’,‘p’,‘g’,‘e’]
  \\ namedCases_on ‘ko’ ["","k1"] \\ simp [nums_ok_def, count_shared_def, joins_exp_def]
  >- (rw [joins_res_NONE] \\ gvs [])
  \\ rpt strip_tac \\ gvs []
  \\ rename1 ‘nums_ok (k + 1) rows’
  \\ first_x_assum drule \\ simp []
  \\ qmatch_goalsub_abbrev_tac ‘joins_exp _ _ _ _ _ (Join t xs rhs x)’
  \\ disch_then $ qspec_then ‘Join t xs rhs x’ mp_tac
  \\ Cases_on ‘evaluate env s [x]’ \\ rename1 ‘_ = (s1,r1)’
  \\ Cases_on ‘is_exit r1’
  >- (
    gvs [is_exit_thm]
    \\ Cases_on ‘n’ \\ simp [evaluate_def]
    >- (
      qmatch_goalsub_abbrev_tac ‘joins_res _ _ _ _ _ _ _ _ res’
      \\ strip_tac
      \\ simp [joins_res_def, count_shared_def]
      \\ rpt gen_tac \\ strip_tac
      >~ [‘MEM _ _’] >- (imp_res_tac nums_ok_LESS \\ gvs [])
      \\ gvs [markerTheory.Abbrev_def, joins_res_def])
    \\ qmatch_goalsub_abbrev_tac ‘joins_res _ _ _ _ _ _ _ _ res’
    \\ simp [joins_res_def, count_shared_def, ADD1]
    \\ rpt strip_tac \\ gvs []
    \\ first_x_assum irule
    \\ simp [SF SFY_ss])
  \\ simp [evaluate_Join, joins_res_def] \\ rw [] \\ gvs []
QED

(* --- what the compiled code is supposed to do --- *)

(* The compiled right-hand sides are not evaluated in exactly the environment
   of the source, only in one that agrees on the variables of the source. Exits
   that escape from right-hand sides are ruled out by the users of ok_match. *)

Definition ok_eval_def:
  ok_eval j l ^s e res ⇔
    ∃env. agree j env l ∧
          (is_exit (SND (evaluate env s [e])) ∨ evaluate env s [e] = res)
End

Definition ok_match_def:
  ok_match j l y fres ^s [] res = (res = (s,fres)) ∧
  ok_match j l y fres s ((p,g,e)::rows) res =
    (ALL_DISTINCT (pat_bindings p) ⇒
     case pmatch s p y [] of
     | Match_type_error => T
     | No_match => ok_match j l y fres s rows res
     | Match bs =>
         case g of
         | NONE => ok_eval j (bs ++ l) s e res
         | SOME ge =>
             ∃env. agree j env (bs ++ l) ∧
                   case evaluate env s [ge] of
                   | (s1,Rerr err) =>
                       (∃n vs. err = Rraise (ExitTo n vs)) ∨ res = (s1,Rerr err)
                   | (s1,Rval vs) =>
                       if HD vs = Boolv T then ok_eval j (bs ++ l) s1 e res
                       else if HD vs = Boolv F then
                         can_pmatch_all s1 (MAP FST rows) y ⇒
                         ok_match j l y fres s1 rows res
                       else T)
End

(* only the last row has a guard *)
Definition late_ok_def:
  late_ok [] = T ∧
  late_ok ((p:pat,g:exp option,e:exp)::rows) =
    ((IS_SOME g ⇒ rows = []) ∧ late_ok rows)
End

(* the first argument is only there for its type *)
Definition fail_ok_def:
  fail_ok ^s nm y fail fres =
    case fail of
    | NONE => fres = Rerr (Rraise (ExitTo 0 []))
    | SOME e => ¬is_exit fres ∧
                ∀env (s1:('c,'ffi) flatSem$state).
                  ALOOKUP env.v nm = SOME y ⇒ evaluate env s1 [e] = (s1,fres)
End

Theorem row_ids_cases:
  ∀rows0 n0 ids.
    row_ids late ^s y n0 rows0 ids ⇒
    ids = [] ∧ ok_match j l y fres s rows0 (s,fres) ∨
    ∃b n q ids1 p g e rows1 bs cs.
      ids = (b,n,q)::ids1 ∧ n0 ≤ n ∧ DROP (n - n0) rows0 = (p,g,e)::rows1 ∧
      (∀res. ok_match j l y fres s ((p,g,e)::rows1) res ⇒
             ok_match j l y fres s rows0 res) ∧
      (late_ok rows0 ⇒ late_ok ((p,g,e)::rows1)) ∧
      (no_ref_rows rows0 ⇒ no_ref_rows ((p,g,e)::rows1)) ∧
      pmatch s p y [] = Match bs ∧ pmatch s q y [] = Match cs ∧ or_ok q ∧
      (ALL_DISTINCT (MAP FST bs) ⇒ PERM cs bs) ∧
      (b ⇔ IS_SOME g ∧ ¬late) ∧
      (b ⇒ row_ids late s y (n+1) rows1 ids1)
Proof
  Induct
  >- simp [row_ids_def, ok_match_def]
  \\ simp [FORALL_PROD, row_ids_def] \\ qx_genl_tac [‘p’,‘g’,‘e’]
  \\ rpt gen_tac \\ Cases_on ‘pmatch s p y []’ \\ simp []
  >- (
    strip_tac \\ first_x_assum drule \\ strip_tac
    >- simp [ok_match_def]
    \\ disj2_tac \\ gvs []
    \\ rpt $ first_assum $ irule_at Any
    \\ ‘n − n0 = SUC (n - (n0 + 1))’ by decide_tac
    \\ gvs [ok_match_def, late_ok_def, no_ref_rows_def])
  \\ strip_tac \\ disj2_tac
  \\ Cases_on ‘IS_SOME g ∧ ¬late’ \\ gvs []
  \\ rpt $ first_assum $ irule_at Any \\ simp []
QED

Theorem row_ids_no_ref:
  ∀rows n ids.
    row_ids late ^s y n rows ids ∧ no_ref_rows rows ⇒
    row_ids late (s1:('c,'ffi) flatSem$state) y n rows ids
Proof
  Induct \\ simp [FORALL_PROD, row_ids_def, no_ref_rows_def]
  \\ qx_genl_tac [‘p’,‘g’,‘e’] \\ rpt gen_tac \\ strip_tac
  \\ ‘pmatch s p y [] = pmatch s1 p y []’ by
    (irule (cj 1 pmatch_no_ref) \\ simp [])
  \\ Cases_on ‘pmatch s1 p y []’ \\ gvs []
  \\ rename1 ‘or_ok q’
  \\ ‘pmatch s q y [] = pmatch s1 q y []’ by
    (irule (cj 1 pmatch_no_ref) \\ simp [])
  \\ qexists_tac ‘q’ \\ simp []
  \\ Cases_on ‘IS_SOME g ∧ ¬late’ \\ gvs []
QED

Theorem agree_lookup:
  agree j env2 (bs ++ l) ∧ ALOOKUP l (enc_num_to_name j) = SOME y ∧
  EVERY (λnm. dec_name_to_num nm < j) (MAP FST bs) ⇒
  ALOOKUP env2.v (enc_num_to_name j) = SOME y
Proof
  rw [agree_def, ALOOKUP_rel_def]
  \\ first_x_assum $ qspec_then ‘enc_num_to_name j’ mp_tac
  \\ simp [dec_enc, ALOOKUP_APPEND]
  \\ CASE_TAC \\ simp []
  \\ imp_res_tac ALOOKUP_MEM
  \\ gvs [EVERY_MEM, MEM_MAP, PULL_EXISTS, EXISTS_PROD]
  \\ res_tac \\ gvs [dec_enc]
QED

(* the row at a leaf *)

Theorem nums_ok_share_rows:
  ∀rows n k. nums_ok k (share_rows late d n k rows)
Proof
  Induct \\ simp [share_rows_def, nums_ok_def, FORALL_PROD]
  \\ rw [] \\ simp [nums_ok_def]
QED

Theorem oEL_share_rows:
  ∀rows n k i p g e.
    oEL i rows = SOME (p,g,e) ⇒
    ∃ko. oEL i (share_rows late d n k rows) = SOME (ko,p,g,e)
Proof
  Induct \\ simp [oEL_def, FORALL_PROD, share_rows_def]
  \\ rw [] \\ gvs [oEL_def]
QED

Theorem evaluate_Var_locals[local]:
  ∀ns vs.
    LIST_REL (λn v. ALOOKUP env.v n = SOME v) ns vs ⇒
    evaluate env s (MAP (Var_local t) ns) = (s, Rval vs)
Proof
  Induct \\ simp [evaluate_def, PULL_EXISTS] \\ rw []
  \\ simp [Once evaluate_cons, evaluate_def]
  \\ first_x_assum drule \\ simp []
QED

Theorem evaluate_bound_vars[local]:
  ALL_DISTINCT (MAP FST bs) ∧ agree j env (bs ++ l) ∧
  EVERY (λnm. dec_name_to_num nm < j) (MAP FST bs) ⇒
  evaluate env s (REVERSE (MAP (Var_local t) (MAP FST bs))) =
    (s,Rval (REVERSE (MAP SND bs)))
Proof
  rw [GSYM MAP_REVERSE]
  \\ irule evaluate_Var_locals
  \\ simp [MAP_REVERSE, EVERY2_REVERSE1]
  \\ simp [LIST_REL_EL_EQN, EL_MAP] \\ rw []
  \\ gvs [agree_def, ALOOKUP_rel_def]
  \\ first_x_assum $ qspec_then ‘FST (EL n bs)’ mp_tac
  \\ gvs [EVERY_EL, EL_MAP] \\ res_tac
  \\ simp [ALOOKUP_APPEND, ALOOKUP_ALL_DISTINCT_EL]
QED

Theorem leaf_exp_correct[local]:
  oEL n rows1 = SOME (ko,p,g,e) ∧ nums_ok 0 rows1 ∧
  MAP FST bs = pat_bindings p ∧ ALL_DISTINCT (pat_bindings p) ∧
  EVERY (λnm. dec_name_to_num nm < j) (pat_bindings p) ∧
  agree j env2 (bs ++ env.v) ∧
  evaluate env2 ^s [leaf_exp t late fail m n rows1 a] = (s1,r1) ∧
  (¬is_exit r1 ⇒ joins_res env t late fail m 0 rows1 (s1,r1) res) ∧
  (∀k vs. r1 = Rerr (Rraise (ExitTo (k + a) vs)) ⇒
          joins_res env t late fail m 0 rows1
            (s1,Rerr (Rraise (ExitTo k vs))) res) ∧
  m = count_shared rows1 ⇒
  ∃env3 m3 s2 r2.
    agree j env3 (bs ++ env.v) ∧
    evaluate env3 s [body_exp t late fail m3 g e] = (s2,r2) ∧
    (¬is_exit r2 ⇒ res = (s2,r2)) ∧
    ∀k vs. r2 = Rerr (Rraise (ExitTo (m3 + k) vs)) ⇒
           res = (s2,Rerr (Rraise (ExitTo k vs)))
Proof
  strip_tac \\ gvs [leaf_exp_def]
  \\ namedCases_on ‘ko’ ["","k"] \\ gvs []
  >- (
    qexistsl [‘env2’,‘a + count_shared rows1’] \\ simp []
    \\ rw [] \\ gvs [joins_res_def])
  \\ qexistsl [‘env with v := bs ++ env.v’,‘count_shared rows1 - k - 1’]
  \\ ‘∃s2 r2. evaluate (env with v := bs ++ env.v) s
       [body_exp t late fail (count_shared rows1 − k − 1) g e] = (s2,r2)’ by
    metis_tac [PAIR]
  \\ ‘evaluate env2 s (REVERSE (MAP (Var_local t) (pat_bindings p))) =
        (s,Rval (REVERSE (MAP SND bs)))’ by
    (qpat_x_assum ‘_ = pat_bindings p’ $ assume_tac o GSYM
     \\ gvs [] \\ irule evaluate_bound_vars \\ simp [SF SFY_ss])
  \\ gvs [evaluate_def]
  \\ simp [agree_def, ALOOKUP_rel_refl]
  \\ ‘MEM (SOME k,p,g,e) rows1’ by
    (gvs [oEL_EQ_EL, MEM_EL] \\ first_assum $ irule_at Any \\ simp [])
  \\ ‘ZIP (pat_bindings p, MAP SND bs) = bs ∧
      LENGTH bs = LENGTH (pat_bindings p)’ by
    (qpat_x_assum ‘_ = pat_bindings p’ $ rewrite_tac o single o GSYM
     \\ simp [ZIP_MAP_FST_SND_EQ])
  \\ fs [joins_res_def]
  \\ first_x_assum drule \\ simp []
QED

(* --- decision trees --- *)

Definition names_ok_def:
  names_ok j rows =
    EVERY (λ(p,g:exp option,e:exp).
             EVERY (λnm. dec_name_to_num nm < j) (pat_bindings p)) rows
End

Theorem row_ids_first[local]:
  row_ids late ^s y n0 (DROP n0 rows) ((b,n,q)::ids) ∧
  names_ok j (DROP n0 rows) ⇒
  ∃p g e bs cs.
    oEL n rows = SOME (p,g,e) ∧
    (∀res. (ALL_DISTINCT (pat_bindings p) ⇒
            ok_match j l y fres s ((p,g,e)::DROP (n+1) rows) res) ⇒
           ok_match j l y fres s (DROP n0 rows) res) ∧
    (late_ok (DROP n0 rows) ⇒ IS_SOME g ⇒ DROP (n+1) rows = []) ∧
    (no_ref_rows (DROP n0 rows) ⇒ no_ref_rows (DROP (n+1) rows)) ∧
    names_ok j (DROP (n+1) rows) ∧
    pmatch s p y [] = Match bs ∧ pmatch s q y [] = Match cs ∧ or_ok q ∧
    MAP FST bs = pat_bindings p ∧
    EVERY (λnm. dec_name_to_num nm < j) (pat_bindings p) ∧
    (ALL_DISTINCT (pat_bindings p) ⇒
     PERM cs bs ∧ EVERY (λnm. dec_name_to_num nm < j) (pat_bindings q)) ∧
    (b ⇔ IS_SOME g ∧ ¬late) ∧
    (b ⇒ row_ids late s y (n+1) (DROP (n+1) rows) ids)
Proof
  strip_tac \\ drule row_ids_cases
  \\ disch_then $ qspecl_then [‘l’,‘j’,‘fres’] strip_assume_tac \\ gvs []
  \\ gvs [DROP_DROP_T]
  \\ ‘n < LENGTH rows ∧ EL n rows = (p,g,e) ∧ DROP (n + 1) rows = rows1’ by
    (‘n < LENGTH rows’ by (CCONTR_TAC \\ gvs [NOT_LESS, DROP_LENGTH_TOO_LONG])
     \\ gvs [DROP_EL_CONS])
  \\ gvs [oEL_EQ_EL]
  \\ imp_res_tac (cj 1 flatPropsTheory.pmatch_bindings) \\ gvs []
  \\ ‘names_ok j (DROP n rows)’ by
    (‘DROP n rows = DROP (n - n0) (DROP n0 rows)’ by simp [DROP_DROP_T]
     \\ pop_assum $ rewrite_tac o single
     \\ gvs [names_ok_def] \\ irule EVERY_DROP \\ simp [])
  \\ gvs [names_ok_def, no_ref_rows_def, late_ok_def]
  \\ rw []
  >- (
    first_x_assum irule
    \\ Cases_on ‘ALL_DISTINCT (pat_bindings p)’
    >- fs []
    \\ simp [ok_match_def])
  \\ gvs []
  \\ ‘PERM (MAP FST cs) (MAP FST bs)’ by simp [PERM_MAP]
  \\ gvs [] \\ metis_tac [PERM_EVERY]
QED

Theorem tree_exp_correct:
  ∀d ^s ids n0 res.
    dt_eval r y d = SOME ids ∧
    row_ids late s y n0 (DROP n0 rows) ids ∧
    joins_res env t late fail m 0 rows1
      (evaluate env s
        [tree_exp t i (Var_local t (enc_num_to_name j)) late fail m rows1 d])
      res ∧
    (∀refs. r = SOME refs ⇒ refs = s.refs) ∧
    (late ⇒ late_ok (DROP n0 rows)) ∧
    (¬late ⇒ r = NONE ∧ no_ref_rows (DROP n0 rows)) ∧
    fail_ok s (enc_num_to_name j) y fail fres ∧
    ALOOKUP env.v (enc_num_to_name j) = SOME y ∧ j < i ∧
    names_ok j (DROP n0 rows) ∧
    (∀n p g e. oEL n rows = SOME (p,g,e) ⇒
               ∃ko. oEL n rows1 = SOME (ko,p,g,e)) ∧
    nums_ok 0 rows1 ∧ m = count_shared rows1 ⇒
    ok_match j env.v y fres s (DROP n0 rows) res
Proof
  Induct \\ rpt strip_tac
  >- suspend "dLeaf"
  >- suspend "dFail"
  >- suspend "dTry"
  \\ suspend "dTest"
QED

Resume tree_exp_correct[dLeaf]:
  gvs [dt_eval_def]
  \\ drule_all row_ids_first
  \\ disch_then $ qspecl_then [‘env.v’,‘fres’] strip_assume_tac
  \\ first_x_assum irule \\ strip_tac
  \\ first_x_assum drule \\ strip_tac
  \\ rename1 ‘dLeaf n q’ \\ rename1 ‘oEL n rows = SOME (p,g,e)’
  \\ ‘∃ko. oEL n rows1 = SOME (ko,p,g,e)’ by (first_x_assum irule \\ simp [])
  \\ qpat_assum ‘pmatch s q y [] = _’
       (mp_then (Pos hd) mp_tac evaluate_compile_pat_rhs)
  \\ disch_then $ qspecl_then
       [‘t’,‘j’,‘i’,‘env’,‘leaf_exp t late fail (count_shared rows1) n rows1 0’] mp_tac
  \\ simp [] \\ disch_then $ qspec_then ‘bs’ mp_tac \\ simp [] \\ strip_tac
  \\ ‘∃s1 r1. evaluate env2 s [leaf_exp t late fail (count_shared rows1) n rows1 0] = (s1,r1)’ by
    metis_tac [PAIR]
  \\ qpat_x_assum ‘joins_res _ _ _ _ _ _ _ _ _’ mp_tac
  \\ simp [tree_exp_def] \\ strip_tac
  \\ qpat_assum ‘evaluate env2 _ _ = _’
       (mp_then (Pos $ el 7) mp_tac leaf_exp_correct)
  \\ disch_then drule \\ simp []
  \\ disch_then $ qspecl_then [‘res’,‘j’,‘env’,‘bs’] mp_tac
  \\ impl_tac >- (simp [] \\ rw [] \\ gvs [])
  \\ strip_tac
  \\ Cases_on ‘g’
  >- (
    simp [ok_match_def, ok_eval_def] \\ qexists_tac ‘env3’
    \\ gvs [body_exp_def] \\ Cases_on ‘is_exit r2’ \\ gvs [])
  \\ rename1 ‘ok_match _ _ _ _ _ ((_,SOME ge,_)::_) _’
  \\ fs [] \\ gvs []
  \\ simp [ok_match_def] \\ qexists_tac ‘env3’ \\ simp []
  \\ Cases_on ‘evaluate env3 s [ge]’ \\ rename1 ‘_ = (s3,r3)’
  \\ fs [body_exp_def, evaluate_def]
  \\ reverse $ Cases_on ‘r3’ \\ gvs []
  >- (
    rename1 ‘Rerr err’ \\ Cases_on ‘is_exit (Rerr err : (v list, v raised) result)’
    \\ gvs [is_exit_thm])
  \\ Cases_on ‘HD a = Boolv T’
  >- (
    gvs [do_if_Boolv, ok_eval_def] \\ qexists_tac ‘env3’ \\ simp []
    \\ Cases_on ‘is_exit r2’ \\ gvs [])
  \\ simp [] \\ rpt strip_tac \\ gvs [do_if_Boolv]
  \\ ‘DROP (n + 1) rows = []’ by simp [DROP_EQ_NIL]
  \\ simp [ok_match_def]
  \\ Cases_on ‘fail’ \\ gvs [fail_ok_def, fail_exp_def]
  >- gvs [evaluate_def]
  \\ ‘ALOOKUP env3.v (enc_num_to_name j) = SOME y’ by
    (irule agree_lookup \\ qpat_assum ‘agree j env3 _’ $ irule_at Any \\ simp [])
  \\ qpat_x_assum ‘∀env s1. _’ $ qspecl_then [‘env3’,‘s3’] mp_tac
  \\ simp [] \\ strip_tac \\ gvs []
QED

Resume tree_exp_correct[dFail]:
  gvs [dt_eval_def, tree_exp_def]
  \\ drule row_ids_cases \\ simp []
  \\ disch_then $ qspecl_then [‘env.v’,‘j’,‘fres’] assume_tac
  \\ ‘res = (s,fres)’ suffices_by simp []
  \\ Cases_on ‘fail’ \\ gvs [fail_ok_def, fail_exp_def]
  \\ gvs [evaluate_def, joins_res_def]
QED

Resume tree_exp_correct[dTry]:
  qpat_x_assum ‘dt_eval _ _ _ = _’ mp_tac
  \\ simp [dt_eval_def] \\ strip_tac \\ gvs []
  \\ drule_all row_ids_first
  \\ disch_then $ qspecl_then [‘env.v’,‘fres’] strip_assume_tac \\ gvs []
  \\ qpat_x_assum ‘∀res. _ ⇒ ok_match _ _ _ _ _ _ res’ irule
  \\ strip_tac \\ gvs []
  \\ qpat_x_assum ‘∀n. _’ drule \\ strip_tac
  \\ Cases_on ‘g’ \\ gvs [] \\ rename1 ‘ok_match _ _ _ _ _ ((p1,SOME ge,e)::_) _’
  \\ qpat_assum ‘pmatch s p y [] = _’
       (mp_then (Pos hd) mp_tac evaluate_compile_pat_rhs)
  \\ disch_then $ qspecl_then
       [‘t’,‘j’,‘i’,‘env’,
        ‘If t ge (leaf_exp t F fail (count_shared rows1) n rows1 1)
           (Exit t 0 [])’] mp_tac
  \\ simp [] \\ disch_then $ qspec_then ‘bs’ mp_tac \\ simp [] \\ strip_tac
  \\ simp [ok_match_def] \\ qexists_tac ‘env2’ \\ simp []
  \\ qpat_x_assum ‘joins_res _ _ _ _ _ _ _ _ _’ mp_tac
  \\ simp [tree_exp_def, guard_exp_def]
  \\ ntac 2 (simp [Once evaluate_def])
  \\ Cases_on ‘evaluate env2 s [ge]’ \\ rename1 ‘_ = (s3,r3)’
  \\ reverse $ Cases_on ‘r3’ \\ simp []
  >- (strip_tac \\ rpt (FULL_CASE_TAC \\ gvs [joins_res_def]))
  \\ Cases_on ‘HD a = Boolv T’
  >- (
    simp [do_if_Boolv] \\ strip_tac
    \\ ‘∃s1 r1. evaluate env2 s3 [leaf_exp t F fail (count_shared rows1) n rows1 1]
                = (s1,r1)’ by metis_tac [PAIR]
    \\ qpat_assum ‘evaluate env2 s3 _ = _’
         (mp_then (Pos $ el 7) mp_tac leaf_exp_correct)
    \\ disch_then drule \\ simp []
    \\ disch_then $ qspecl_then [‘res’,‘j’,‘env’,‘bs’] mp_tac
    \\ impl_tac
    >- (simp [] \\ rw [] \\ gvs [] \\ rpt (FULL_CASE_TAC \\ gvs []))
    \\ strip_tac
    \\ simp [ok_eval_def] \\ qexists_tac ‘env3’
    \\ gvs [body_exp_def] \\ Cases_on ‘is_exit r2’ \\ gvs [])
  \\ simp [] \\ rpt strip_tac \\ gvs [do_if_Boolv]
  \\ first_x_assum irule
  \\ drule_all row_ids_no_ref \\ strip_tac \\ simp []
  \\ ‘<|v := env.v|> = env’ by simp [environment_component_equality]
  \\ gvs [evaluate_def, fail_ok_def]
QED

Resume tree_exp_correct[dTest]:
  rename1 ‘dTest f d1 d2’
  \\ qpat_x_assum ‘dt_eval _ _ _ = _’ mp_tac \\ simp [dt_eval_def]
  \\ Cases_on ‘feval r y f’ \\ simp [] \\ rename1 ‘feval r y f = SOME b’
  \\ ‘evaluate env s [form_exp t (Var_local t (enc_num_to_name j)) f] =
        (s,Rval [Boolv b])’ by
    (irule evaluate_form_exp
     \\ qpat_assum ‘feval _ _ _ = _’ $ irule_at Any \\ simp [evaluate_def])
  \\ qpat_x_assum ‘joins_res _ _ _ _ _ _ _ _ _’ mp_tac
  \\ rewrite_tac [tree_exp_def, evaluate_SmartIf]
  \\ simp_tac (srw_ss()) [Once evaluate_def]
  \\ pop_assum $ simp_tac (srw_ss()) o single
  \\ Cases_on ‘b’ \\ simp_tac (srw_ss()) [do_if_Boolv] \\ rpt strip_tac
  \\ first_x_assum drule_all \\ simp []
QED

Finalise tree_exp_correct;

(* --- complete matches --- *)

Theorem rows_exp_correct:
  dt_eval r y d = SOME ids ∧
  row_ids late ^s y 0 rows ids ∧
  (∀refs. r = SOME refs ⇒ refs = s.refs) ∧
  (late ⇒ late_ok rows) ∧ (¬late ⇒ r = NONE ∧ no_ref_rows rows) ∧
  fail_ok s (enc_num_to_name j) y fail fres ∧
  ALOOKUP env.v (enc_num_to_name j) = SOME y ∧ j < i ∧ names_ok j rows ⇒
  ok_match j env.v y fres s rows
    (evaluate env s
      [rows_exp t i (Var_local t (enc_num_to_name j)) late fail rows d])
Proof
  rw [rows_exp_def]
  \\ qabbrev_tac ‘rows1 = share_rows late d 0 0 rows’
  \\ ‘nums_ok 0 rows1’ by simp [Abbr‘rows1’, nums_ok_share_rows]
  \\ qspecl_then [‘d’,‘s’,‘ids’,‘0’] (irule o SRULE []) tree_exp_correct
  \\ simp []
  \\ irule_at Any joins_exp_correct
  \\ simp []
  \\ qexistsl [‘r’,‘ids’] \\ simp []
  \\ rw [Abbr‘rows1’] \\ irule oEL_share_rows \\ simp []
QED

Theorem seq_guards:
  ∀rows n. EVERY (λ(f,g,n,p). ¬g) (expand_rows T n rows)
Proof
  Induct \\ simp [expand_rows_def, FORALL_PROD, add_alts_eq, EVERY_MAP]
QED

Theorem late_exp_correct:
  can_pmatch_all ^s (MAP FST rows) y ∧ late_ok rows ∧
  fail_ok s (enc_num_to_name j) y fail fres ∧
  ALOOKUP env.v (enc_num_to_name j) = SOME y ∧ j < i ∧ names_ok j rows ⇒
  ok_match j env.v y fres s rows
    (evaluate env s
      [late_exp t i (Var_local t (enc_num_to_name j)) fail rows])
Proof
  rw [late_exp_def]
  \\ ‘∃ids. cands (SOME s.refs) y (expand_rows T 0 rows) = SOME ids ∧
            row_ids T s y 0 rows ids’ by (irule expand_rows_correct \\ simp [])
  \\ irule rows_exp_correct \\ simp []
  \\ first_assum $ irule_at Any
  \\ qexists_tac ‘SOME s.refs’ \\ simp []
  \\ CASE_TAC
  >- (irule seq_correct \\ simp [seq_guards])
  \\ CASE_TAC \\ drule comp_correct \\ disch_then irule \\ simp []
QED

Theorem split_rows_correct:
  ∀rows. FLAT (split_rows rows) = rows ∧ EVERY late_ok (split_rows rows)
Proof
  Induct \\ simp [split_rows_def, FORALL_PROD]
  \\ Cases_on ‘split_rows rows’ \\ gvs [late_ok_def]
  \\ rw [] \\ gvs [late_ok_def]
QED

Theorem can_pmatch_all_APPEND[simp]:
  ∀xs ys. can_pmatch_all s (xs ++ ys) v ⇔
          can_pmatch_all s xs v ∧ can_pmatch_all s ys v
Proof
  Induct \\ simp [can_pmatch_all_def, CONJ_ASSOC]
QED

Theorem ok_eval_imp[local]:
  ok_eval j l s e res1 ∧ (¬is_exit (SND res1) ⇒ res = res1) ⇒
  ok_eval j l s e res
Proof
  rw [ok_eval_def] \\ first_assum $ irule_at Any \\ gvs []
  \\ Cases_on ‘is_exit (SND (evaluate env s [e]))’ \\ gvs []
QED

Theorem ok_match_append:
  ∀rows ^s.
    ok_match j l y (Rerr (Rraise (ExitTo 0 []))) s rows res1 ∧
    can_pmatch_all s (MAP FST (rows ++ rest)) y ∧
    (¬is_exit (SND res1) ⇒ res = res1) ∧
    (∀s1. res1 = (s1,Rerr (Rraise (ExitTo 0 []))) ∧
          can_pmatch_all s1 (MAP FST rest) y ⇒
          ok_match j l y fres s1 rest res) ⇒
    ok_match j l y fres s (rows ++ rest) res
Proof
  Induct \\ simp [ok_match_def, FORALL_PROD, can_pmatch_all_def]
  \\ qx_genl_tac [‘p’,‘g’,‘e’] \\ rpt strip_tac \\ gvs []
  \\ Cases_on ‘pmatch s p y []’ \\ gvs []
  \\ Cases_on ‘g’ \\ gvs []
  >- (drule ok_eval_imp \\ disch_then irule \\ simp [])
  \\ first_assum $ irule_at Any
  \\ rename1 ‘evaluate env s [ge]’
  \\ Cases_on ‘evaluate env s [ge]’ \\ rename1 ‘_ = (s3,r3)’
  \\ reverse $ Cases_on ‘r3’ \\ gvs []
  >- (
    rename1 ‘Rerr err’
    \\ Cases_on ‘is_exit (Rerr err : (v list, v raised) result)’
    \\ gvs [is_exit_thm])
  \\ IF_CASES_TAC \\ gvs []
  >- (drule ok_eval_imp \\ disch_then irule \\ simp [])
  \\ rpt strip_tac \\ gvs []
QED

Theorem split_exp_correct:
  ∀rss ^s.
    can_pmatch_all s (MAP FST (FLAT rss)) y ∧ EVERY late_ok rss ∧
    fail_ok s (enc_num_to_name j) y (SOME e) fres ∧
    ALOOKUP env.v (enc_num_to_name j) = SOME y ∧ j < i ∧
    names_ok j (FLAT rss) ⇒
    ok_match j env.v y fres s (FLAT rss)
      (evaluate env s
        [split_exp t i (Var_local t (enc_num_to_name j)) e rss])
Proof
  Induct
  >- (rw [ok_match_def, split_exp_def] \\ gvs [fail_ok_def])
  \\ rw [split_exp_def]
  >- (gvs [NULL_EQ] \\ irule late_exp_correct \\ simp [])
  \\ rename1 ‘ok_match _ _ _ _ _ (rs ++ FLAT rss) _’
  \\ qmatch_goalsub_abbrev_tac ‘Join t [] rhs body’
  \\ ‘ok_match j env.v y (Rerr (Rraise (ExitTo 0 []))) s rs
        (evaluate env s [body])’ by
    (simp [Abbr‘body’] \\ irule late_exp_correct
     \\ gvs [fail_ok_def, names_ok_def])
  \\ irule ok_match_append \\ first_assum $ irule_at Any \\ simp []
  \\ Cases_on ‘evaluate env s [body]’ \\ rename1 ‘_ = (s1,r1)’
  \\ simp [Once evaluate_def]
  \\ conj_tac
  >- (
    strip_tac
    \\ ‘<|v := env.v|> = env’ by simp [environment_component_equality]
    \\ simp [] \\ first_x_assum irule
    \\ gvs [names_ok_def, fail_ok_def])
  \\ simp [evaluate_Join]
QED

Theorem compile_rows_correct:
  can_pmatch_all ^s (MAP FST rows) y ∧
  fail_ok s (enc_num_to_name j) y (SOME e) fres ∧
  ALOOKUP env.v (enc_num_to_name j) = SOME y ∧ j < i ∧ names_ok j rows ⇒
  ok_match j env.v y fres s rows
    (evaluate env s
      [compile_rows cfg sg t i (Var_local t (enc_num_to_name j)) e rows])
Proof
  strip_tac \\ simp [compile_rows_def, match_exp_def]
  \\ ‘ok_match j env.v y fres s rows
        (evaluate env s
          [split_exp t i (Var_local t (enc_num_to_name j)) e
             (split_rows rows)])’ by
    (qspecl_then [‘split_rows rows’,‘s’] mp_tac split_exp_correct
     \\ simp [split_rows_correct])
  \\ IF_CASES_TAC \\ gvs []
  \\ CASE_TAC \\ simp []
  \\ CASE_TAC \\ simp []
  \\ IF_CASES_TAC \\ simp []
  \\ irule rows_exp_correct \\ simp []
  \\ ‘∃ids. cands NONE y (expand_rows F 0 rows) = SOME ids ∧
            row_ids F s y 0 rows ids’ by (irule expand_rows_correct \\ simp [])
  \\ first_assum $ irule_at Any
  \\ drule comp_correct \\ disch_then irule \\ simp []
QED

(* --- conditionals --- *)

Theorem evaluate_decs_no_exit:
  ∀ds ^s s1 n vs. evaluate_decs s ds ≠ (s1,SOME (Rraise (ExitTo n vs)))
Proof
  Induct \\ rw [evaluate_def] \\ CCONTR_TAC \\ gvs [AllCaseEqs()]
QED

Theorem evaluate_no_exit:
  (∀env ^s es s1 n vs.
     EVERY no_exit es ⇒
     evaluate env s es ≠ (s1,Rerr (Rraise (ExitTo n vs)))) ∧
  (∀env ^s v pes err s1 n vs.
     EVERY no_exit (row_exps pes) ⇒
     evaluate_match env s v pes err ≠ (s1,Rerr (Rraise (ExitTo n vs))))
Proof
  ho_match_mp_tac (evaluate_ind
    |> Q.SPECL [`P`, `P1`, `\_ _. T`, `\_ _. T`]
    |> SIMP_RULE bool_ss [] |> Q.GEN `P1` |> Q.GEN `P`)
  \\ rpt strip_tac
  >~ [‘evaluate_match _ _ _ ((_,g,_)::_) _ = _’]
  >- (Cases_on ‘g’ \\ gvs [evaluate_def, AllCaseEqs()])
  \\ gvs [evaluate_def, AllCaseEqs(), EVERY_REVERSE, evaluate_decs_no_exit, do_if_def]
QED

Theorem no_exit_thm:
  no_exit e ⇒ ¬is_exit (SND (evaluate env ^s [e]))
Proof
  Cases_on ‘evaluate env s [e]’ \\ rw [is_exit_thm]
  \\ qspecl_then [‘env’,‘s’,‘[e]’] mp_tac (cj 1 evaluate_no_exit) \\ simp []
QED

Theorem dest_bool_thm:
  dest_bool e = SOME b ⇒ evaluate env ^s [e] = (s,Rval [Boolv b])
Proof
  simp [dest_bool_def, AllCaseEqs()] \\ rw []
  \\ simp [evaluate_def, Boolv_def]
QED

Theorem small_exp_no_exit:
  small_exp e ⇒ no_exit e
Proof
  ‘∀e. atom_exp e ⇒ no_exit e’ by
    (Cases \\ simp [atom_exp_def, NULL_EQ]
     \\ rename1 ‘App _ op _’ \\ Cases_on ‘op’ \\ simp [atom_exp_def, NULL_EQ])
  \\ Cases_on ‘e’ \\ simp [small_exp_def, atom_exp_def, NULL_EQ]
  \\ rw [] \\ gvs [EVERY_MEM]
QED

Theorem shift_exit_thm:
  shift_exit e = SOME e1 ⇒
  evaluate env ^s [Join t [] w e1] = evaluate env s [e]
Proof
  strip_tac
  \\ Cases_on ‘∃t1 n. e = Exit t1 n []’
  >- gvs [shift_exit_def, evaluate_def]
  \\ ‘small_exp e ∧ e1 = e’ by gvs [shift_exit_def, AllCaseEqs()]
  \\ gvs [evaluate_Join, small_exp_no_exit, no_exit_thm]
QED

Theorem evaluate_If_cong[local]:
  (∀s1. evaluate env ^s [a] = (s1,Rval [Boolv T]) ⇒
        evaluate env s1 [x] = evaluate env s1 [x1]) ∧
  (∀s1. evaluate env s [a] = (s1,Rval [Boolv F]) ⇒
        evaluate env s1 [y] = evaluate env s1 [y1]) ⇒
  evaluate env s [If t a x y] = evaluate env s [If t1 a x1 y1]
Proof
  rw [evaluate_def] \\ Cases_on ‘evaluate env s [a]’
  \\ rename1 ‘_ = (s1,r)’ \\ Cases_on ‘r’ \\ gvs []
  \\ imp_res_tac evaluate_sing \\ gvs [do_if_def]
  \\ IF_CASES_TAC \\ gvs [] \\ IF_CASES_TAC \\ gvs []
QED

Theorem evaluate_If_not_exit[local]:
  ¬is_exit (SND (evaluate env ^s [If t a b c])) ⇒
  ¬is_exit (SND (evaluate env s [a])) ∧
  (∀s1. evaluate env s [a] = (s1,Rval [Boolv T]) ⇒
        ¬is_exit (SND (evaluate env s1 [b]))) ∧
  (∀s1. evaluate env s [a] = (s1,Rval [Boolv F]) ⇒
        ¬is_exit (SND (evaluate env s1 [c])))
Proof
  simp [evaluate_def] \\ Cases_on ‘evaluate env s [a]’
  \\ rename1 ‘_ = (s1,r)’ \\ Cases_on ‘r’ \\ rw [] \\ gvs [do_if_Boolv]
QED

Theorem evaluate_If_If[local]:
  evaluate env ^s [If t (If t1 a b c) x y] =
  evaluate env s [If t a (If t b x y) (If t c x y)]
Proof
  simp [evaluate_def] \\ Cases_on ‘evaluate env s [a]’
  \\ rename1 ‘_ = (s1,r)’ \\ Cases_on ‘r’ \\ gvs []
  \\ simp [do_if_def] \\ IF_CASES_TAC \\ simp [evaluate_def, do_if_def]
  \\ IF_CASES_TAC \\ simp [evaluate_def, do_if_def]
QED

Theorem evaluate_If_dest_bool[local]:
  dest_bool b = SOME b1 ⇒
  evaluate env ^s [If t b x y] = evaluate env s [if b1 then x else y]
Proof
  rw [] \\ drule dest_bool_thm \\ simp [evaluate_def, do_if_Boolv]
QED

Theorem evaluate_Join_If[local]:
  evaluate env ^s [body] = evaluate env s [If t1 a x y] ∧
  ¬is_exit (SND (evaluate env s [a])) ⇒
  evaluate env s [Join t [] w body] =
  evaluate env s [If t a (Join t [] w x) (Join t [] w y)]
Proof
  strip_tac \\ ONCE_REWRITE_TAC [evaluate_def] \\ asm_rewrite_tac []
  \\ simp [evaluate_def] \\ Cases_on ‘evaluate env s [a]’
  \\ rename1 ‘_ = (s1,r)’ \\ reverse $ Cases_on ‘r’ \\ gvs []
  >- (rpt CASE_TAC \\ gvs [])
  \\ simp [do_if_def] \\ IF_CASES_TAC \\ simp [evaluate_def]
  \\ IF_CASES_TAC \\ simp [evaluate_def]
QED

Theorem evaluate_Join_Exit[local]:
  evaluate env ^s [Join t [] w (Exit t1 0 [])] = evaluate env s [w] ∧
  evaluate env s [Join t [] w (Exit t1 1 [])] = evaluate env s [Exit t1 0 []]
Proof
  ‘<|v := env.v|> = env’ by simp [environment_component_equality]
  \\ simp [evaluate_def]
QED

Theorem evaluate_push_if:
  ∀t c x y env ^s.
    ¬is_exit (SND (evaluate env s [c])) ⇒
    evaluate env s [push_if t c x y] = evaluate env s [If t c x y]
Proof
  ho_match_mp_tac push_if_ind \\ rpt strip_tac
  >~ [‘push_if _ (If _ _ _ _) _ _’] >- (
    drule evaluate_If_not_exit \\ strip_tac
    \\ rename1 ‘If t1 a b d’ \\ simp [push_if_def]
    \\ reverse $ Cases_on ‘dest_bool b’ \\ reverse $ Cases_on ‘dest_bool d’
    \\ fs [] \\ imp_res_tac evaluate_If_dest_bool
    >- (simp [evaluate_If_If] \\ irule evaluate_If_cong \\ simp [])
    \\ (IF_CASES_TAC \\ fs [evaluate_If_If]
        >- (irule evaluate_If_cong \\ simp []))
    \\ rpt CASE_TAC \\ simp [evaluate_If_If]
    \\ fs [] \\ first_x_assum $ drule_then assume_tac
    \\ drule_all evaluate_Join_If \\ disch_then $ rewrite_tac o single
    \\ irule evaluate_If_cong \\ simp [evaluate_Join_Exit]
    \\ drule shift_exit_thm \\ simp [])
  \\ simp [push_if_def, evaluate_SmartIf]
QED

Theorem evaluate_Join_same[local]:
  evaluate env ^s [x] = evaluate env s [y] ⇒
  evaluate env s [Join t [] w x] = evaluate env s [Join t [] w y]
Proof
  rw [evaluate_def]
QED

Theorem evaluate_cond_exp:
  ¬is_exit (SND (evaluate env ^s [If t c x y])) ⇒
  evaluate env s [cond_exp t sg c x y] = evaluate env s [If t c x y]
Proof
  strip_tac \\ drule evaluate_If_not_exit \\ strip_tac
  \\ simp [cond_exp_def] \\ IF_CASES_TAC \\ simp [evaluate_SmartIf]
  \\ pairarg_tac \\ simp []
  \\ ‘∀w x y. evaluate env s [Join t [] w (push_if t c x y)] =
              evaluate env s [If t c (Join t [] w x) (Join t [] w y)]’ by
    (rpt gen_tac \\ irule evaluate_Join_If \\ simp [evaluate_push_if]
     \\ irule_at Any EQ_REFL)
  \\ IF_CASES_TAC \\ IF_CASES_TAC \\ simp [evaluate_push_if]
  >~ [‘Join _ _ _ (Join _ _ _ _)’]
  >- (
    qmatch_goalsub_abbrev_tac ‘Join t [] y inner’
    \\ ‘evaluate env s [inner] =
        evaluate env s [If t c (Join t [] x (Exit t 0 []))
                               (Join t [] x (Exit t 1 []))]’ by simp [Abbr‘inner’]
    \\ drule_all evaluate_Join_If \\ disch_then $ rewrite_tac o single
    \\ irule evaluate_If_cong \\ rw []
    \\ metis_tac [evaluate_Join, evaluate_Join_same, evaluate_Join_Exit])
  \\ irule evaluate_If_cong \\ simp [evaluate_Join_Exit, evaluate_Join]
QED
