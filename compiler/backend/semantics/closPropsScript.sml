(*
  Properties about closLang and its semantics
*)
Theory closProps
Ancestors
  closLang closSem backendProps
Libs
  preamble

val _ = temp_delsimps ["lift_disj_eq", "lift_imp_disj"]

Theorem with_same_clock[simp]:
   (s:('c,'ffi) closSem$state) with clock := s.clock = s
Proof
  srw_tac[][closSemTheory.state_component_equality]
QED

Theorem dec_clock_code:
   (dec_clock x y).code = y.code
Proof
  EVAL_TAC
QED

Theorem dec_clock_ffi:
   (dec_clock x y).ffi = y.ffi
Proof
  EVAL_TAC
QED

Theorem dec_clock_compile_oracle[simp]:
   (closSem$dec_clock n s).compile_oracle = s.compile_oracle
Proof
  EVAL_TAC
QED

Theorem dec_clock_compile[simp]:
   (closSem$dec_clock n s).compile = s.compile
Proof
  EVAL_TAC
QED

Theorem list_to_v_EVERY_APPEND:
   !(x: closSem$v) y xs ys.
     v_to_list x = SOME xs /\
     v_to_list y = SOME ys /\
     (!t l. P (Block t l) <=> EVERY P l) /\
     P x /\ P y ==>
       P (list_to_v (xs ++ ys))
Proof
  ho_match_mp_tac v_to_list_ind \\ rw [v_to_list_def, case_eq_thms] \\ fs []
  >-
   (qpat_x_assum `v_to_list _ = _` mp_tac
    \\ pop_assum mp_tac
    \\ ConseqConv.SPEC_ALL_TAC
    \\ ho_match_mp_tac v_to_list_ind
    \\ rw [v_to_list_def, case_eq_thms]
    \\ fs [list_to_v_def])
  \\ rfs []
  \\ res_tac
  \\ fs [list_to_v_def]
QED

Theorem forall_sum[local]:
  (∀x. P x) ⇔ (∀a. P (INL a)) ∧ ∀ b. P (INR b)
Proof
  eq_tac \\ fs [] \\ rw [] \\ Cases_on ‘x’ \\ fs []
QED

Theorem evaluate_better_ind:
  (∀xs s1.
    (∀ys s2. s2.clock ≤ s1.clock ∧ (s2.clock = s1.clock ⇒  exp3_alt_size ys < exp3_alt_size xs) ⇒ P1 ys s2) ⇒
    (∀args s2. s2.clock ≤ s1.clock ∧ (s2.clock = s1.clock ⇒  LENGTH args < exp3_alt_size xs) ⇒ P2 args s2) ⇒
    P1 xs s1) ∧
  (∀args s1.
    (∀ys s2. s2.clock ≤ s1.clock ∧ (s2.clock = s1.clock ⇒  exp3_alt_size ys < LENGTH args) ⇒ P1 ys s2) ⇒
    (∀args' s2. s2.clock ≤ s1.clock ∧ (s2.clock = s1.clock ⇒  LENGTH args' < LENGTH args) ⇒ P2 args' s2) ⇒
    P2 args s1) ⇒
  (∀(xs:closLang$exp list) (s1:('c,'ffi) closSem$state). P1 xs s1) ∧
  (∀(args:v list) (s1:('c,'ffi) closSem$state). P2 args s1)
Proof
  strip_tac
  \\ qsuff_tac ‘∀(s1:('c,'ffi) closSem$state) x. case x of INL xs => P1 xs s1 | INR args => P2 args s1’
  >- (rpt $ pop_assum kall_tac \\ simp [forall_sum])
  \\ gen_tac
  \\ completeInduct_on ‘s1.clock’
  \\ strip_tac
  \\ strip_tac
  \\ strip_tac
  \\ pop_assum mp_tac
  \\ qid_spec_tac ‘s1’
  \\ completeInduct_on ‘case x of INL xs => exp3_alt_size xs | INR args => LENGTH args’
  \\ rw []
  \\ gvs [forall_sum,SF DNF_ss, AND_IMP_INTRO, GSYM CONJ_ASSOC]
  \\ Cases_on ‘x’ \\ simp []
  \\ last_x_assum irule
  \\ rw []
  \\ last_x_assum kall_tac
  \\ gvs []
  \\ gvs [LESS_OR_EQ]
QED

Definition ref_rel_def[simp]:
  (ref_rel R (ValueArray vs) (ValueArray ws) ⇔ LIST_REL R vs ws) ∧
  (ref_rel R (ByteArray as) (ByteArray bs) ⇔ as = bs) ∧
  (ref_rel R (Thunk ma a) (Thunk mb b) ⇔ ma = mb ∧ R a b) ∧
  (ref_rel _ _ _ = F)
End

Theorem ref_rel_simp[simp]:
   (ref_rel R (ValueArray vs) y ⇔ ∃ws. y = ValueArray ws ∧ LIST_REL R vs ws) ∧
   (ref_rel R (ByteArray bs) y ⇔ y = ByteArray bs) ∧
   (ref_rel R (Thunk m a) y ⇔ ∃b. y = Thunk m b ∧ R a b)
Proof
  Cases_on`y`>>simp[ref_rel_def] >> srw_tac[][EQ_IMP_THM]
QED

Definition code_locs_def:
  (code_locs [] = []) /\
  (code_locs (x::y::xs) =
     let c1 = code_locs [x] in
     let c2 = code_locs (y::xs) in
       c1 ++ c2) /\
  (code_locs [Var _ v] = []) /\
  (code_locs [If _ x1 x2 x3] =
     let c1 = code_locs [x1] in
     let c2 = code_locs [x2] in
     let c3 = code_locs [x3] in
       c1 ++ c2 ++ c3) /\
  (code_locs [Let _ xs x2] =
     let c1 = code_locs xs in
     let c2 = code_locs [x2] in
       c1 ++ c2) /\
  (code_locs [Raise _ x1] =
     code_locs [x1]) /\
  (code_locs [Tick _ x1] =
     code_locs [x1]) /\
  (code_locs [Op _ op xs] =
     code_locs xs) /\
  (code_locs [App _ loc_opt x1 xs] =
     let c1 = code_locs [x1] in
     let c2 = code_locs xs in
         c1++c2) /\
  (code_locs [Fn _ loc_opt vs num_args x1] =
     let loc = case loc_opt of NONE => 0 | SOME n => n in
     let c1 = code_locs [x1] in
       c1 ++ [loc]) /\
  (code_locs [Letrec _ loc_opt vs fns x1] =
     let loc = case loc_opt of NONE => 0 | SOME n => n in
     let c1 = code_locs (MAP SND fns) in
     let c2 = code_locs [x1] in
     c1 ++ GENLIST (λn. loc + 2*n) (LENGTH fns) ++ c2) /\
  (code_locs [Handle _ x1 x2] =
     let c1 = code_locs [x1] in
     let c2 = code_locs [x2] in
       c1 ++ c2) /\
  (code_locs [Call _ ticks dest xs] =
     code_locs xs) /\
  (code_locs [Join _ n x1 x2] =
     let c2 = code_locs [x2] in
     let c1 = code_locs [x1] in
       c2 ++ c1) /\
  (code_locs [Exit _ n xs] =
     code_locs xs)
Termination
  WF_REL_TAC `measure (list_size exp_size)` \\ rw []
  \\ gvs [list_size_pair_size_MAP_FST_SND]
End

Theorem code_locs_cons:
   ∀x xs. code_locs (x::xs) = code_locs [x] ++ code_locs xs
Proof
  gen_tac >> Cases >> simp[code_locs_def]
QED

Theorem code_locs_append:
   !l1 l2. code_locs (l1 ++ l2) = code_locs l1 ++ code_locs l2
Proof
  Induct >> simp[code_locs_def] >>
  simp[Once code_locs_cons] >>
  simp[Once code_locs_cons,SimpRHS]
QED

Theorem code_locs_map:
   !xs f. code_locs (MAP f xs) = FLAT (MAP (\x. code_locs [f x]) xs)
Proof
  Induct \\ full_simp_tac(srw_ss())[code_locs_def]
  \\ ONCE_REWRITE_TAC [code_locs_cons] \\ full_simp_tac(srw_ss())[code_locs_def]
QED

Theorem BIGUNION_MAP_code_locs_SND_SND:
   BIGUNION (set (MAP (set ∘ code_locs ∘ (λx. [SND (SND x)])) xs)) =
    set (code_locs (MAP (SND o SND) xs))
Proof
  Induct_on `xs` \\ fs [code_locs_def]
  \\ once_rewrite_tac [code_locs_cons]
  \\ fs [code_locs_def]
QED

Definition contains_App_SOME_def:
  (contains_App_SOME max_app [] ⇔ F) /\
  (contains_App_SOME max_app (x::y::xs) ⇔
     contains_App_SOME max_app [x] ∨
     contains_App_SOME max_app (y::xs)) /\
  (contains_App_SOME max_app [Var _ v] ⇔ F) /\
  (contains_App_SOME max_app [If _ x1 x2 x3] ⇔
     contains_App_SOME max_app [x1] ∨
     contains_App_SOME max_app [x2] ∨
     contains_App_SOME max_app [x3]) /\
  (contains_App_SOME max_app [Let _ xs x2] ⇔
     contains_App_SOME max_app [x2] ∨
     contains_App_SOME max_app xs) /\
  (contains_App_SOME max_app [Raise _ x1] ⇔
     contains_App_SOME max_app [x1]) /\
  (contains_App_SOME max_app [Tick _ x1] ⇔
     contains_App_SOME max_app [x1]) /\
  (contains_App_SOME max_app [Op _ (ThunkOp ForceThunk) xs] ⇔
     max_app < 1 ∨
     contains_App_SOME max_app xs) /\
  (contains_App_SOME max_app [Op _ op xs] ⇔
     contains_App_SOME max_app xs) /\
  (contains_App_SOME max_app [App _ loc_opt x1 x2] ⇔
     IS_SOME loc_opt ∨ max_app < LENGTH x2 ∨
     contains_App_SOME max_app [x1] ∨
     contains_App_SOME max_app x2) /\
  (contains_App_SOME max_app [Fn _ loc vs num_args x1] ⇔
     contains_App_SOME max_app [x1]) /\
  (contains_App_SOME max_app [Letrec _ loc vs fns x1] ⇔
     contains_App_SOME max_app (MAP SND fns) ∨
     contains_App_SOME max_app [x1]) /\
  (contains_App_SOME max_app [Handle _ x1 x2] ⇔
     contains_App_SOME max_app [x1] ∨
     contains_App_SOME max_app [x2]) /\
  (contains_App_SOME max_app [Call _ ticks dest xs] ⇔
     contains_App_SOME max_app xs) /\
  (contains_App_SOME max_app [Join _ n x1 x2] ⇔
     contains_App_SOME max_app [x1] ∨
     contains_App_SOME max_app [x2]) /\
  (contains_App_SOME max_app [Exit _ n xs] ⇔
     contains_App_SOME max_app xs)
Termination
  WF_REL_TAC `measure (list_size exp_size o SND)`
  \\ gvs [list_size_pair_size_MAP_FST_SND]
End

Theorem contains_App_SOME_EXISTS:
   ∀ls max_app. contains_App_SOME max_app ls ⇔ EXISTS (λx. contains_App_SOME max_app [x]) ls
Proof
  Induct >> simp[contains_App_SOME_def] >>
  Cases_on`ls`>>full_simp_tac(srw_ss())[contains_App_SOME_def]
QED

Definition every_Fn_SOME_def[simp]:
  (every_Fn_SOME [] ⇔ T) ∧
  (every_Fn_SOME (x::y::xs) ⇔
     every_Fn_SOME [x] ∧
     every_Fn_SOME (y::xs)) ∧
  (every_Fn_SOME [Var _ v] ⇔ T) ∧
  (every_Fn_SOME [If _ x1 x2 x3] ⇔
     every_Fn_SOME [x1] ∧
     every_Fn_SOME [x2] ∧
     every_Fn_SOME [x3]) ∧
  (every_Fn_SOME [Let _ xs x2] ⇔
     every_Fn_SOME [x2] ∧
     every_Fn_SOME xs) ∧
  (every_Fn_SOME [Raise _ x1] ⇔
     every_Fn_SOME [x1]) ∧
  (every_Fn_SOME [Tick _ x1] ⇔
     every_Fn_SOME [x1]) ∧
  (every_Fn_SOME [Op _ op xs] ⇔
     every_Fn_SOME xs) ∧
  (every_Fn_SOME [App _ loc_opt x1 x2] ⇔
     every_Fn_SOME [x1] ∧
     every_Fn_SOME x2) ∧
  (every_Fn_SOME [Fn _ loc_opt vs num_args x1] ⇔
     IS_SOME loc_opt ∧
     every_Fn_SOME [x1]) ∧
  (every_Fn_SOME [Letrec _ loc_opt vs fns x1] ⇔
     IS_SOME loc_opt ∧
     every_Fn_SOME (MAP SND fns) ∧
     every_Fn_SOME [x1]) ∧
  (every_Fn_SOME [Handle _ x1 x2] ⇔
     every_Fn_SOME [x1] ∧
     every_Fn_SOME [x2]) ∧
  (every_Fn_SOME [Call _ ticks dest xs] ⇔
     every_Fn_SOME xs) ∧
  (every_Fn_SOME [Join _ n x1 x2] ⇔
     every_Fn_SOME [x1] ∧
     every_Fn_SOME [x2]) ∧
  (every_Fn_SOME [Exit _ n xs] ⇔
     every_Fn_SOME xs)
Termination
  WF_REL_TAC `measure (list_size exp_size)`
  \\ gvs [list_size_pair_size_MAP_FST_SND]
End

Theorem every_Fn_SOME_EVERY:
   ∀ls. every_Fn_SOME ls ⇔ EVERY (λx. every_Fn_SOME [x]) ls
Proof
  Induct >> simp[every_Fn_SOME_def] >>
  Cases_on`ls`>>full_simp_tac(srw_ss())[every_Fn_SOME_def]
QED

Theorem every_Fn_SOME_APPEND[simp]:
   every_Fn_SOME (l1 ++ l2) ⇔ every_Fn_SOME l1 ∧ every_Fn_SOME l2
Proof
  once_rewrite_tac[every_Fn_SOME_EVERY] \\ rw[]
QED

Definition every_Fn_vs_NONE_def[simp]:
  (every_Fn_vs_NONE [] ⇔ T) ∧
  (every_Fn_vs_NONE (x::y::xs) ⇔
     every_Fn_vs_NONE [x] ∧
     every_Fn_vs_NONE (y::xs)) ∧
  (every_Fn_vs_NONE [Var _ v] ⇔ T) ∧
  (every_Fn_vs_NONE [If _ x1 x2 x3] ⇔
     every_Fn_vs_NONE [x1] ∧
     every_Fn_vs_NONE [x2] ∧
     every_Fn_vs_NONE [x3]) ∧
  (every_Fn_vs_NONE [Let _ xs x2] ⇔
     every_Fn_vs_NONE [x2] ∧
     every_Fn_vs_NONE xs) ∧
  (every_Fn_vs_NONE [Raise _ x1] ⇔
     every_Fn_vs_NONE [x1]) ∧
  (every_Fn_vs_NONE [Tick _ x1] ⇔
     every_Fn_vs_NONE [x1]) ∧
  (every_Fn_vs_NONE [Op _ op xs] ⇔
     every_Fn_vs_NONE xs) ∧
  (every_Fn_vs_NONE [App _ loc_opt x1 x2] ⇔
     every_Fn_vs_NONE [x1] ∧
     every_Fn_vs_NONE x2) ∧
  (every_Fn_vs_NONE [Fn _ loc vs_opt num_args x1] ⇔
     IS_NONE vs_opt ∧
     every_Fn_vs_NONE [x1]) ∧
  (every_Fn_vs_NONE [Letrec _ loc vs_opt fns x1] ⇔
     IS_NONE vs_opt ∧
     every_Fn_vs_NONE (MAP SND fns) ∧
     every_Fn_vs_NONE [x1]) ∧
  (every_Fn_vs_NONE [Handle _ x1 x2] ⇔
     every_Fn_vs_NONE [x1] ∧
     every_Fn_vs_NONE [x2]) ∧
  (every_Fn_vs_NONE [Call _ ticks dest xs] ⇔
     every_Fn_vs_NONE xs) ∧
  (every_Fn_vs_NONE [Join _ n x1 x2] ⇔
     every_Fn_vs_NONE [x1] ∧
     every_Fn_vs_NONE [x2]) ∧
  (every_Fn_vs_NONE [Exit _ n xs] ⇔
     every_Fn_vs_NONE xs)
Termination
  WF_REL_TAC `measure (list_size exp_size)`
  \\ gvs [list_size_pair_size_MAP_FST_SND]
End

Theorem every_Fn_vs_NONE_EVERY:
   ∀ls. every_Fn_vs_NONE ls ⇔ EVERY (λx. every_Fn_vs_NONE [x]) ls
Proof
  Induct >> simp[every_Fn_vs_NONE_def] >>
  Cases_on`ls`>>full_simp_tac(srw_ss())[every_Fn_vs_NONE_def]
QED

Theorem IMP_every_Fn_vs_NONE_TAKE:
   every_Fn_vs_NONE ls ⇒ every_Fn_vs_NONE (TAKE n ls)
Proof
  once_rewrite_tac[every_Fn_vs_NONE_EVERY]
  \\ Cases_on`n <= LENGTH ls` \\ simp[EVERY_TAKE, TAKE_LENGTH_TOO_LONG]
QED

Theorem every_Fn_vs_NONE_APPEND[simp]:
   every_Fn_vs_NONE (l1 ++ l2) ⇔ every_Fn_vs_NONE l1 ∧ every_Fn_vs_NONE l2
Proof
  once_rewrite_tac[every_Fn_vs_NONE_EVERY] \\ rw[]
QED

Definition every_Fn_vs_SOME_def[simp]:
  (every_Fn_vs_SOME [] ⇔ T) ∧
  (every_Fn_vs_SOME (x::y::xs) ⇔
     every_Fn_vs_SOME [x] ∧
     every_Fn_vs_SOME (y::xs)) ∧
  (every_Fn_vs_SOME [Var _ v] ⇔ T) ∧
  (every_Fn_vs_SOME [If _ x1 x2 x3] ⇔
     every_Fn_vs_SOME [x1] ∧
     every_Fn_vs_SOME [x2] ∧
     every_Fn_vs_SOME [x3]) ∧
  (every_Fn_vs_SOME [Let _ xs x2] ⇔
     every_Fn_vs_SOME [x2] ∧
     every_Fn_vs_SOME xs) ∧
  (every_Fn_vs_SOME [Raise _ x1] ⇔
     every_Fn_vs_SOME [x1]) ∧
  (every_Fn_vs_SOME [Tick _ x1] ⇔
     every_Fn_vs_SOME [x1]) ∧
  (every_Fn_vs_SOME [Op _ op xs] ⇔
     every_Fn_vs_SOME xs) ∧
  (every_Fn_vs_SOME [App _ loc_opt x1 x2] ⇔
     every_Fn_vs_SOME [x1] ∧
     every_Fn_vs_SOME x2) ∧
  (every_Fn_vs_SOME [Fn _ loc vs_opt num_args x1] ⇔
     IS_SOME vs_opt ∧
     every_Fn_vs_SOME [x1]) ∧
  (every_Fn_vs_SOME [Letrec _ loc vs_opt fns x1] ⇔
     IS_SOME vs_opt ∧
     every_Fn_vs_SOME (MAP SND fns) ∧
     every_Fn_vs_SOME [x1]) ∧
  (every_Fn_vs_SOME [Handle _ x1 x2] ⇔
     every_Fn_vs_SOME [x1] ∧
     every_Fn_vs_SOME [x2]) ∧
  (every_Fn_vs_SOME [Call _ ticks dest xs] ⇔
     every_Fn_vs_SOME xs) ∧
  (every_Fn_vs_SOME [Join _ n x1 x2] ⇔
     every_Fn_vs_SOME [x1] ∧
     every_Fn_vs_SOME [x2]) ∧
  (every_Fn_vs_SOME [Exit _ n xs] ⇔
     every_Fn_vs_SOME xs)
Termination
  WF_REL_TAC `measure (list_size exp_size)`
  \\ gvs [list_size_pair_size_MAP_FST_SND]
End

Theorem every_Fn_vs_SOME_EVERY:
   ∀ls. every_Fn_vs_SOME ls ⇔ EVERY (λx. every_Fn_vs_SOME [x]) ls
Proof
  Induct >> simp[every_Fn_vs_SOME_def] >>
  Cases_on`ls`>>full_simp_tac(srw_ss())[every_Fn_vs_SOME_def]
QED

Theorem every_Fn_vs_SOME_APPEND[simp]:
   every_Fn_vs_SOME (l1 ++ l2) ⇔ every_Fn_vs_SOME l1 ∧ every_Fn_vs_SOME l2
Proof
  once_rewrite_tac[every_Fn_vs_SOME_EVERY] \\ rw[]
QED

Definition no_mti_def:
  (no_mti (Var t n) = T) ∧
  (no_mti (If t e1 e2 e3) <=>
    no_mti e1 /\
    no_mti e2 /\
    no_mti e3) ∧
  (no_mti (Let t es e) <=>
    EVERY no_mti es /\
    no_mti e) ∧
  (no_mti (Raise t e) <=>
    no_mti e) ∧
  (no_mti (Handle t e1 e2) <=>
    no_mti e1 /\
    no_mti e2) ∧
  (no_mti (Tick t e) <=>
    no_mti e) ∧
  (no_mti (Call t ticks n es) = F) /\
  (no_mti (App t opt e es) <=>
    LENGTH es = 1 /\ opt = NONE /\
    EVERY no_mti es /\
    no_mti e) ∧
  (no_mti (Fn t opt1 opt2 num_args e) <=>
    num_args = 1 /\ opt1 = NONE /\ opt2 = NONE /\
    no_mti e) /\
  (no_mti (Letrec t opt1 opt2 funs e) <=>
    no_mti e /\ opt1 = NONE /\ opt2 = NONE /\
    EVERY (\x. FST x = 1 /\ no_mti (SND x)) funs) ∧
  (no_mti (closLang$Op t op es) <=>
    EVERY no_mti es) ∧
  (no_mti (Join t n e1 e2) <=>
    no_mti e1 /\
    no_mti e2) ∧
  (no_mti (Exit t n es) <=>
    EVERY no_mti es)
Termination
  WF_REL_TAC `measure exp_size` \\ simp []
End

Definition fv_def:
  (fv n [] <=> F) /\
  (fv n ((x:closLang$exp)::y::xs) <=>
     fv n [x] \/ fv n (y::xs)) /\
  (fv n [Var _ v] <=> (n = v)) /\
  (fv n [If _ x1 x2 x3] <=>
     fv n [x1] \/ fv n [x2] \/ fv n [x3]) /\
  (fv n [Let _ xs x2] <=>
     fv n xs \/ fv (n + LENGTH xs) [x2]) /\
  (fv n [Raise _ x1] <=> fv n [x1]) /\
  (fv n [Tick _ x1] <=> fv n [x1]) /\
  (fv n [Op _ op xs] <=> fv n xs) /\
  (fv n [App _ loc_opt x1 x2] <=>
     fv n [x1] \/ fv n x2) /\
  (fv n [Fn _ loc vs num_args x1] <=>
     fv (n + num_args) [x1]) /\
  (fv n [Letrec _ loc vs fns x1] <=>
     EXISTS (\(num_args, x). fv (n + num_args + LENGTH fns) [x]) fns \/ fv (n + LENGTH fns) [x1]) /\
  (fv n [Handle _ x1 x2] <=>
     fv n [x1] \/ fv (n+1) [x2]) /\
  (fv n [Call _ ticks dest xs] <=> fv n xs) /\
  (fv n [Join _ k x1 x2] <=>
     fv (n+k) [x1] \/ fv n [x2]) /\
  (fv n [Exit _ k xs] <=> fv n xs)
Termination
  WF_REL_TAC `measure (list_size exp_size o SND)` \\ rw []
  \\ gvs [list_size_pair_size_MAP_FST_SND]
End

Theorem fv_append[simp]:
   ∀v l1. fv v (l1 ++ l2) ⇔ fv v l1 ∨ fv v l2
Proof
  ho_match_mp_tac fv_ind
  \\ rpt strip_tac
  \\ rw[fv_def]
  \\ fs[]
  \\ rw[EQ_IMP_THM] \\ rw[]
  \\ Cases_on`l2`\\fs[fv_def]
QED

Theorem fv_nil[simp]:
   fv v [] ⇔ F
Proof
rw[fv_def]
QED

Definition fv1_def:
  fv1 v e = fv v [e]
End

Theorem fv1_intro[simp] =
  GSYM fv1_def
Theorem fv1_thm =
  fv_def |> SIMP_RULE (srw_ss())[]

Theorem fv_cons[simp]:
   fv v (x::xs) ⇔ fv1 v x ∨ fv v xs
Proof
  metis_tac[CONS_APPEND,fv_append,fv1_def]
QED

Theorem fv_exists:
   ∀ls. fv v ls ⇔ EXISTS (fv1 v) ls
Proof
  Induct \\ fs[] \\ rw[Once fv_cons]
QED

Theorem fv_MAPi:
   ∀l x f. fv x (MAPi f l) ⇔ ∃n. n < LENGTH l ∧ fv x [f n (EL n l)]
Proof
  Induct >> simp[fv_def] >> simp[] >> dsimp[arithmeticTheory.LT_SUC]
QED

Theorem fv_GENLIST_Var:
   ∀n. fv v (GENLIST (Var tra) n) ⇔ v < n
Proof
  Induct \\ simp[fv_def,GENLIST,SNOC_APPEND]
  \\ rw[fv_def]
QED

Theorem fv_REPLICATE[simp]:
   fv n (REPLICATE m e) ⇔ 0 < m ∧ fv1 n e
Proof
  Induct_on `m` >> simp[REPLICATE, fv_def,fv1_thm] >>
  simp[] >> metis_tac[]
QED

Theorem do_app_err:
   ∀op ls s e.
     do_app op ls s = Rerr e ⇒
     (op ≠ BlockOp Equal ⇒ ∃a. e = Rabort a)
Proof
  Cases >>
  srw_tac[][do_app_def,case_eq_thms] >>
  fs[case_eq_thms,bool_case_eq,pair_case_eq] >> rw[]
  \\ every_case_tac \\ fs [] \\ rveq \\ fs []
QED

Theorem Boolv_11[simp]:
  closSem$Boolv b1 = Boolv b2 ⇔ b1 = b2
Proof
  EVAL_TAC>>srw_tac[][]
QED

Theorem do_cmp_eq_sym:
  (∀x y.
    (case do_cmp x y of Cmp_val n => Eq_val (n = 0) | _ => Eq_type_error) =
    (case do_cmp y x of Cmp_val n => Eq_val (n = 0) | _ => Eq_type_error)) ∧
  (∀x y.
    (case do_cmp_list x y of Cmp_val n => Eq_val (n = 0) | _ => Eq_type_error) =
    (case do_cmp_list y x of Cmp_val n => Eq_val (n = 0) | _ => Eq_type_error))
Proof
  ho_match_mp_tac do_cmp_ind >> rw []
  >>~- ([`do_cmp_list [] _`], simp [do_cmp_def])
  >~ [`do_cmp_list (_::_) (_::_)`] >- (
    qmatch_goalsub_rename_tac `do_cmp_list (left::_) (right::_)` >>
    once_rewrite_tac [do_cmp_def] >> simp [] >>
    Cases_on `do_cmp left right` >> Cases_on `do_cmp right left` >> fs [] >>
    rpt (IF_CASES_TAC >> gvs []) >> fs []) >>
  Cases_on `x` >> Cases_on `y` >> once_rewrite_tac [do_cmp_def] >>
  simp [semanticPrimitivesTheory.compare_int_eq_zero,
        semanticPrimitivesTheory.compare_lit_eq] >>
  simp [EQ_SYM_EQ, CONJ_COMM, semanticPrimitivesTheory.lit_same_type_def] >>
  rpt (IF_CASES_TAC >> gvs [semanticPrimitivesTheory.compare_int_eq_zero]) >> fs []
QED

Theorem do_cmp_list_rel:
   ∀l1 l2 l3 l4.
     LENGTH l1 = LENGTH l2 ∧ LENGTH l3 = LENGTH l4 ∧
     LIST_REL (λp1 p2. UNCURRY do_cmp p1 = UNCURRY do_cmp p2) (ZIP(l1,l2)) (ZIP(l3,l4)) ⇒
     closSem$do_cmp_list l1 l2 = do_cmp_list l3 l4
Proof
   Induct >> simp[LENGTH_NIL_SYM] >- (
     simp[GSYM AND_IMP_INTRO, ZIP_EQ_NIL] ) >>
   gen_tac >> Cases >> simp[PULL_EXISTS] >>
   Cases >> simp[LENGTH_NIL_SYM] >>
   Cases >> simp[CONJUNCT2 do_cmp_def] >>
   strip_tac >> BasicProvers.CASE_TAC >> srw_tac[][]
QED

val evaluate_LENGTH_ind =
  evaluate_ind
  |> Q.SPEC `\(xs,s,env).
       (case evaluate (xs,s,env) of (Rval res,s1) => (LENGTH xs = LENGTH res)
            | _ => T)`
  |> Q.SPEC `\x1 x2 x3 x4.
       (case evaluate_app x1 x2 x3 x4 of (Rval res,s1) => (LENGTH res = 1)
            | _ => T)`;

val evaluate_LENGTH = prove(evaluate_LENGTH_ind |> concl |> rand,
  MATCH_MP_TAC evaluate_LENGTH_ind
  \\ REPEAT STRIP_TAC \\ full_simp_tac(srw_ss())[]
  \\ ONCE_REWRITE_TAC [evaluate_def] \\ full_simp_tac(srw_ss())[LET_THM]
  \\ BasicProvers.EVERY_CASE_TAC \\ full_simp_tac(srw_ss())[] \\ rev_full_simp_tac(srw_ss())[] \\ full_simp_tac(srw_ss())[])
  |> SIMP_RULE std_ss [FORALL_PROD];

Theorem evaluate_LENGTH =
  evaluate_LENGTH;

Theorem evaluate_IMP_LENGTH:
   (evaluate (xs,s,env) = (Rval res,s1)) ==> (LENGTH xs = LENGTH res)
Proof
  REPEAT STRIP_TAC
  \\ (evaluate_LENGTH |> CONJUNCT1 |> Q.ISPECL_THEN [`xs`,`s`,`env`] MP_TAC)
  \\ full_simp_tac(srw_ss())[]
QED

Theorem evaluate_app_IMP_LENGTH:
   (evaluate_app x1 x2 x3 x4 = (Rval res,s1)) ==> (LENGTH res = 1)
Proof
  REPEAT STRIP_TAC
  \\ (evaluate_LENGTH |> CONJUNCT2 |> Q.ISPECL_THEN [`x1`,`x2`,`x3`,`x4`] MP_TAC)
  \\ full_simp_tac(srw_ss())[]
QED

Theorem evaluate_SING:
   (evaluate ([x],s,env) = (Rval r,s2)) ==> ?r1. r = [r1]
Proof
  REPEAT STRIP_TAC \\ IMP_RES_TAC evaluate_IMP_LENGTH
  \\ Cases_on `r` \\ full_simp_tac(srw_ss())[] \\ Cases_on `t` \\ full_simp_tac(srw_ss())[]
QED

Theorem evaluate_CONS:
   evaluate (x::xs,env,s) =
      case evaluate ([x],env,s) of
      | (Rval v,s2) =>
         (case evaluate (xs,env,s2) of
          | (Rval vs,s1) => (Rval (HD v::vs),s1)
          | t => t)
      | t => t
Proof
  Cases_on `xs` \\ full_simp_tac(srw_ss())[evaluate_def]
  \\ Cases_on `evaluate ([x],env,s)` \\ full_simp_tac(srw_ss())[evaluate_def]
  \\ Cases_on `q` \\ full_simp_tac(srw_ss())[evaluate_def]
  \\ IMP_RES_TAC evaluate_IMP_LENGTH
  \\ Cases_on `a` \\ full_simp_tac(srw_ss())[]
  \\ Cases_on `t` \\ full_simp_tac(srw_ss())[]
QED

Theorem evaluate_APPEND:
  !xs ys env s.
    evaluate (xs ++ ys,env,s) =
      case evaluate (xs,env,s) of
        (Rval vs,s2) =>
          (case evaluate (ys,env,s2) of
             (Rval ws,s1) => (Rval (vs ++ ws),s1)
           | (Rerr v8,s1) => (Rerr v8,s1))
      | (Rerr v10,s2) => (Rerr v10,s2)
Proof
  Induct \\ fs [evaluate_def]
  THEN1 (rw [] \\ every_case_tac \\ fs [])
  \\ once_rewrite_tac [evaluate_CONS] \\ rw []
  \\ every_case_tac \\ fs []
  \\ rveq \\ fs []
QED

Theorem evaluate_SNOC:
   !xs env s x.
      evaluate (SNOC x xs,env,s) =
      case evaluate (xs,env,s) of
      | (Rval vs,s2) =>
         (case evaluate ([x],env,s2) of
          | (Rval v,s1) => (Rval (vs ++ v),s1)
          | t => t)
      | t => t
Proof
  fs [SNOC_APPEND,evaluate_APPEND]
QED

val evaluate_const_ind =
  evaluate_ind
  |> Q.SPEC `\(xs,env,s).
       (case evaluate (xs,env,s) of (_,s1) =>
          (s1.max_app = s.max_app))`
  |> Q.SPEC `\x1 x2 x3 x4.
       (case evaluate_app x1 x2 x3 x4 of (_,s1) =>
          (s1.max_app = x4.max_app))`;

Theorem do_install_const:
   do_install vs s = (res,s') ⇒
   s'.max_app = s.max_app ∧
   s'.ffi = s.ffi
Proof
   rw[do_install_def,case_eq_thms]
   \\ pairarg_tac \\ fs[bool_case_eq,case_eq_thms,pair_case_eq]
   \\ rw[]
QED

val evaluate_const_lemma = prove(
  evaluate_const_ind |> concl |> rand,
  MATCH_MP_TAC evaluate_const_ind
  \\ REPEAT STRIP_TAC \\ full_simp_tac(srw_ss())[]
  \\ ONCE_REWRITE_TAC [evaluate_def] \\ full_simp_tac(srw_ss())[LET_THM]
  \\ BasicProvers.EVERY_CASE_TAC \\ full_simp_tac(srw_ss())[] \\ rev_full_simp_tac(srw_ss())[]
  \\ BasicProvers.EVERY_CASE_TAC \\ full_simp_tac(srw_ss())[] \\ rev_full_simp_tac(srw_ss())[]
  \\ gvs [block_exits_cases]
  \\ IMP_RES_TAC do_app_const
  \\ IMP_RES_TAC do_install_const
  \\ full_simp_tac(srw_ss())[dec_clock_def])
  |> SIMP_RULE std_ss [FORALL_PROD]

Theorem evaluate_const:
   (evaluate (xs,env,s) = (res,s1)) ==>
      (s1.max_app = s.max_app)
Proof
  REPEAT STRIP_TAC
  \\ (evaluate_const_lemma |> CONJUNCT1 |> Q.ISPECL_THEN [`xs`,`env`,`s`] mp_tac)
  \\ full_simp_tac(srw_ss())[]
QED

Theorem evaluate_app_const:
   (evaluate_app x1 x2 x3 x4 = (res,s1)) ==>
      (s1.max_app = x4.max_app)
Proof
  REPEAT STRIP_TAC
  \\ (evaluate_const_lemma |> CONJUNCT2 |> Q.ISPECL_THEN [`x1`,`x2`,`x3`,`x4`] mp_tac)
  \\ full_simp_tac(srw_ss())[]
QED

Definition code_ext_def[local]:
  code_ext s s1 ⇔
    ∃n. s1.compile_oracle = shift_seq n s.compile_oracle ∧
        let ls = FLAT (MAP (SND o SND) (GENLIST s.compile_oracle n)) in
        s1.code = s.code |++ ls ∧
        ALL_DISTINCT (MAP FST ls) ∧
        DISJOINT (FDOM s.code) (set (MAP FST ls))
End

Theorem code_ext_refl[local]:
  s1.code = s.code ∧ s1.compile_oracle = s.compile_oracle ⇒ code_ext s s1
Proof
  rw [code_ext_def] \\ qexists_tac ‘0’
  \\ simp [FUPDATE_LIST_THM, shift_seq_def, FUN_EQ_THM]
QED

Theorem code_ext_trans[local]:
  code_ext s1 s2 ∧ code_ext s2 s3 ⇒ code_ext s1 s3
Proof
  rw [code_ext_def]
  \\ rename1 ‘s2.compile_oracle = shift_seq n1 _’
  \\ rename1 ‘s3.compile_oracle = shift_seq n2 _’
  \\ qexists_tac ‘n2 + n1’
  \\ gvs [GENLIST_APPEND, shift_seq_def, FUN_EQ_THM, FUPDATE_LIST_APPEND,
          ALL_DISTINCT_APPEND, FDOM_FUPDATE_LIST, IN_DISJOINT]
  \\ ‘GENLIST s2.compile_oracle n2 =
      GENLIST (λt. s1.compile_oracle (n1 + t)) n2’
    by simp [GENLIST_FUN_EQ]
  \\ gvs [] \\ metis_tac []
QED

Theorem code_ext_dec_clock[local,simp]:
  code_ext (dec_clock n s) t = code_ext s t ∧
  code_ext (s with clock := k) t = code_ext s t ∧
  code_ext s (dec_clock n t) = code_ext s t ∧
  code_ext s (t with clock := k) = code_ext s t ∧
  code_ext s (t with refs := rs) = code_ext s t
Proof
  simp [code_ext_def, dec_clock_def]
QED

Theorem do_install_code_ext[local]:
  do_install vs s = (r,s1) ⇒ code_ext s s1
Proof
  Cases_on ‘s.compile_oracle 0’
  \\ simp [do_install_def, AllCaseEqs()] \\ rw []
  \\ simp [code_ext_refl]
  \\ rw [code_ext_def] \\ qexists_tac ‘1’
  \\ gvs []
QED

Theorem do_app_code_ext[local]:
  do_app op vs s = Rval (v,s1) ⇒ code_ext s s1
Proof
  rw [] \\ imp_res_tac do_app_const \\ simp [code_ext_refl]
QED

Theorem evaluate_code_lemma[local]:
  (∀p. code_ext (SND (SND p)) (SND (evaluate p) : ('c,'ffi) closSem$state)) ∧
  (∀loc_opt f args (s:('c,'ffi) closSem$state). code_ext s (SND (evaluate_app loc_opt f args s)))
Proof
  ho_match_mp_tac evaluate_ind \\ rw []
  \\ once_rewrite_tac [evaluate_def] \\ simp []
  \\ rpt (CASE_TAC \\ gvs [])
  \\ simp [code_ext_refl]
  \\ gvs [block_exits_cases]
  \\ imp_res_tac do_install_code_ext
  \\ imp_res_tac do_app_code_ext
  \\ metis_tac [code_ext_trans]
QED

Theorem evaluate_code:
   (evaluate (xs,env,s) = (res,s1)) ==>
      ∃n. s1.compile_oracle = shift_seq n s.compile_oracle ∧
          let ls = FLAT (MAP (SND o SND) (GENLIST s.compile_oracle n)) in
          s1.code = s.code |++ ls ∧
          ALL_DISTINCT (MAP FST ls) ∧
          DISJOINT (FDOM s.code) (set (MAP FST ls))
Proof
  strip_tac
  \\ qspec_then ‘(xs,env,s)’ mp_tac (CONJUNCT1 evaluate_code_lemma)
  \\ gvs [code_ext_def]
QED

Theorem evaluate_app_code:
   (evaluate_app lopt f args s = (res,s1)) ==>
      ∃n. s1.compile_oracle = shift_seq n s.compile_oracle ∧
          let ls = FLAT (MAP (SND o SND) (GENLIST s.compile_oracle n)) in
          s1.code = s.code |++ ls ∧
          ALL_DISTINCT (MAP FST ls) ∧
          DISJOINT (FDOM s.code) (set (MAP FST ls))
Proof
  strip_tac
  \\ qspecl_then [‘lopt’,‘f’,‘args’,‘s’] mp_tac (CONJUNCT2 evaluate_code_lemma)
  \\ gvs [code_ext_def]
QED

Theorem evaluate_mono:
   !xs env s1 vs s2.
     (evaluate (xs,env,s1) = (vs,s2)) ==>
     s1.code SUBMAP s2.code
Proof
  rw[] \\ imp_res_tac evaluate_code \\ fs[]
  \\ rw[DISTINCT_FUPDATE_LIST_UNION]
  \\ match_mp_tac SUBMAP_FUNION \\ rw[]
QED

Theorem evaluate_MAP_Op_Const:
   ∀f env s ls.
      evaluate (MAP (λx. Op tra (IntOp (Const (f x))) []) ls,env,s) =
      (Rval (MAP (Number o f) ls),s)
Proof
  ntac 3 gen_tac >> Induct >>
  simp[evaluate_def] >>
  simp[Once evaluate_CONS] >>
  simp[evaluate_def,do_app_def,do_int_app_def]
QED

Theorem lookup_vars_NONE:
   !vs. (lookup_vars vs env = NONE) <=> ?v. MEM v vs /\ LENGTH env <= v
Proof
  Induct \\ full_simp_tac(srw_ss())[lookup_vars_def]
  \\ REPEAT STRIP_TAC \\ full_simp_tac(srw_ss())[]
  \\ Cases_on `h < LENGTH env` \\ full_simp_tac(srw_ss())[NOT_LESS]
  \\ Cases_on `lookup_vars vs env` \\ full_simp_tac(srw_ss())[]
  THEN1 METIS_TAC []
  \\ CCONTR_TAC \\ full_simp_tac(srw_ss())[] \\ METIS_TAC [NOT_LESS]
QED

Theorem lookup_vars_SOME:
   !vs env xs.
      (lookup_vars vs env = SOME xs) ==>
      (LENGTH vs = LENGTH xs)
Proof
  Induct \\ full_simp_tac(srw_ss())[lookup_vars_def] \\ REPEAT STRIP_TAC
  \\ Cases_on `lookup_vars vs env` \\ full_simp_tac(srw_ss())[] \\ SRW_TAC [] [] \\ RES_TAC
QED

Theorem lookup_vars_MEM = Q.prove(
  `!ys n x (env2:closSem$v list).
      (lookup_vars ys env2 = SOME x) /\ n < LENGTH ys ==>
      (EL n ys) < LENGTH env2 /\
      (EL n x = EL (EL n ys) env2)`,
  Induct \\ full_simp_tac(srw_ss())[lookup_vars_def] \\ NTAC 5 STRIP_TAC
  \\ Cases_on `lookup_vars ys env2` \\ full_simp_tac(srw_ss())[]
  \\ Cases_on `n` \\ full_simp_tac(srw_ss())[] \\ SRW_TAC [] [] \\ full_simp_tac(srw_ss())[])
  |> SPEC_ALL

Theorem clock_lemmas:
 !s. (s with clock := s.clock) = s
Proof
 srw_tac[][state_component_equality]
QED

Theorem evaluate_app_rw:
 (!args loc_opt f s.
  args ≠ [] ⇒
  evaluate_app loc_opt f args s =
    case dest_closure s.max_app loc_opt f args of
       | NONE => (Rerr(Rabort Rtype_error),s)
       | SOME (Partial_app v) =>
           if s.clock < LENGTH args then
             (Rerr(Rabort Rtimeout_error),s with clock := 0)
           else (Rval [v], dec_clock (LENGTH args) s)
       | SOME (Full_app exp env rest_args) =>
           if s.clock < (LENGTH args - LENGTH rest_args) then
             (Rerr(Rabort Rtimeout_error),s with clock := 0)
           else
             case block_exits (evaluate ([exp],env,dec_clock (LENGTH args - LENGTH rest_args) s)) of
                | (Rval [v], s1) =>
                    evaluate_app loc_opt v rest_args s1
                | res => res)
Proof
 Cases_on `args` >>
 full_simp_tac(srw_ss())[evaluate_def]
QED

Theorem EVERY_pure_correct:
  (∀t es E (s:('c,'ffi) closSem$state). t = (es,E,s) ∧ EVERY closLang$pure es ⇒
               case evaluate(es, E, s) of
                 (Rval vs, s') => s' = s ∧ LENGTH vs = LENGTH es
               | (Rerr (Rraise a), _) => F
               | (Rerr (Rabort a), _) => a = Rtype_error) ∧
   (∀(n: num option) (v:closSem$v)
     (vl : closSem$v list) (s : ('c,'ffi) closSem$state). T)
Proof
  ho_match_mp_tac evaluate_ind >> simp[pure_def] >>
  rpt strip_tac >> simp[evaluate_def]
  >- (every_case_tac >> full_simp_tac(srw_ss())[] >>
      rpt (qpat_x_assum `_ ==> _` mp_tac) >> simp[] >> full_simp_tac(srw_ss())[] >>
      full_simp_tac(srw_ss())[EVERY_MEM, EXISTS_MEM] >> metis_tac[])
  >- srw_tac[][]
  >- (full_simp_tac(srw_ss())[] >> every_case_tac >> full_simp_tac(srw_ss())[])
  >- (full_simp_tac (srw_ss() ++ ETA_ss) [] >> every_case_tac >> full_simp_tac(srw_ss())[])
  >- (full_simp_tac(srw_ss())[] >> every_case_tac >> full_simp_tac(srw_ss())[])
  >- (
    rename1 `closLang$pure_op opn` >>
    Cases_on `opn = Install` >- fs[pure_op_def] >>
    Cases_on `opn = ThunkOp ForceThunk` >- fs[pure_op_def] >>
    fsrw_tac[ETA_ss][]
    \\ PURE_CASE_TAC \\ fs[]
    \\ PURE_CASE_TAC \\ fs[]
    \\ rveq
    \\ reverse PURE_CASE_TAC \\ fs[]
    >- (
      rename1 `closLang$pure_op opn` >>
      gvs [oneline pure_op_def, AllCasePreds()] >>
      full_simp_tac(srw_ss())[pure_op_def, do_app_def, case_eq_thms, bool_case_eq, CaseEq "sum"] >>
      rveq \\ fs[] \\ fs[CaseEq"prod"] )
    \\ rename1 `closLang$pure_op opn`
    \\ gvs [oneline pure_op_def, AllCasePreds()]
    \\ fs[pure_op_def, do_app_def, case_eq_thms, bool_case_eq, CaseEq "sum"] \\ rveq \\ fs[]
    \\ fs[CaseEq"prod"]
    \\ rveq \\ fs[])
  >- (every_case_tac >> simp[])
  >- (every_case_tac >> full_simp_tac(srw_ss())[])
QED

Theorem EVERY_pure_correct[allow_rebind] =
  EVERY_pure_correct |> SIMP_RULE (srw_ss()) [];

Theorem pure_correct =
  EVERY_pure_correct |> Q.SPECL [`[e]`, `env`, `s`]
                     |> SIMP_RULE (srw_ss()) [];

Theorem evaluate_pure:
  evaluate (xs,env,s) = (res,t:('c,'ffi) state) ∧ EVERY pure xs ⇒
  ∃vs. res = Rval vs ∧ t = s ∨ res = Rerr (Rabort Rtype_error)
Proof
  strip_tac
  \\ qspecl_then [‘xs’,‘env’,‘s’] mp_tac EVERY_pure_correct
  \\ fs [] \\ Cases_on ‘res’ \\ fs []
  \\ fs [] \\ Cases_on ‘e’ \\ fs []
QED

Theorem pair_lam_lem[local]:
  !f v z. (let (x,y) = z in f x y) = v ⇔ ∃x1 x2. z = (x1,x2) ∧ (f x1 x2 = v)
Proof
  srw_tac[][]
QED

Theorem do_app_split_list:
  do_app op vs s = res
  <=>
  vs = [] /\ do_app op [] s = res \/
  ?v vs1. vs = v::vs1 /\ do_app op (v::vs1) s = res
Proof
  Cases_on `vs` \\ fs []
QED

Theorem dest_closure_none_loc:
  !max_app l cl vs v e env rest.
    (dest_closure max_app l cl vs = SOME (Partial_app v) ⇒ l = NONE) ∧
    (dest_closure max_app l cl vs = SOME (Full_app e env rest) ∧ rest ≠ [] ⇒ l = NONE)
Proof
  rpt gen_tac >>
  simp [dest_closure_def] >>
  Cases_on `cl` >>
  simp [] >>
  srw_tac[][] >>
  Cases_on `l` >>
  full_simp_tac(srw_ss())[check_loc_def] >>
  srw_tac[][] >>
  rev_full_simp_tac(srw_ss())[DROP_NIL] >>
  Cases_on `EL n l1` >>
  full_simp_tac(srw_ss())[] >>
  srw_tac[][] >>
  rev_full_simp_tac(srw_ss())[DROP_NIL]
QED

Definition is_closure_def[simp]:
  (is_closure (Closure _ _ _ _ _) ⇔ T) ∧
  (is_closure (Recclosure _ _ _ _ _) ⇔ T) ∧
  (is_closure _ ⇔ F)
End

Definition clo_to_loc_def[simp]:
  (clo_to_loc (Closure l _ _ _ _) = l) ∧
  (clo_to_loc (Recclosure l _ _ _ i) = OPTION_MAP ((+) (2 * i)) l)
End

Definition clo_to_env_def[simp]:
  (clo_to_env (Closure _ _ env _ _) = env) ∧
  (clo_to_env (Recclosure loc _ env fns _) =
   GENLIST (Recclosure loc [] env fns) (LENGTH fns) ++ env)
End

Definition clo_to_partial_args_def[simp]:
  (clo_to_partial_args (Closure _ args _ _ _) = args) ∧
  (clo_to_partial_args (Recclosure _ args _ _ _) = args)
End

Definition clo_add_partial_args_def[simp]:
  (clo_add_partial_args args (Closure x1 args' x2 x3 x4) =
   Closure x1 (args ++ args') x2 x3 x4) ∧
  (clo_add_partial_args args (Recclosure x1 args' x2 x3 x4) =
   Recclosure x1 (args ++ args') x2 x3 x4)
End

Definition clo_to_num_params_def[simp]:
  (clo_to_num_params (Closure _ _ _ n _) = n) ∧
  (clo_to_num_params (Recclosure _ _ _ fns i) = FST (EL i fns))
End

Definition rec_clo_ok_def[simp]:
  (rec_clo_ok (Recclosure _ _ _ fns i) ⇔ i < LENGTH fns) ∧
  (rec_clo_ok (Closure _ _ _ _ _) ⇔ T)
End

Theorem dest_closure_full_length:
  !max_app l v vs e args rest.
    dest_closure max_app l v vs = SOME (Full_app e args rest)
    ⇒
    LENGTH (clo_to_partial_args v) < clo_to_num_params v ∧
    LENGTH vs + LENGTH (clo_to_partial_args v) = clo_to_num_params v + LENGTH rest ∧
    LENGTH args = clo_to_num_params v + LENGTH (clo_to_env v)
Proof
  rpt gen_tac >>
  simp [dest_closure_def] >>
  BasicProvers.EVERY_CASE_TAC >>
  full_simp_tac(srw_ss())[is_closure_def, clo_to_partial_args_def, clo_to_num_params_def, clo_to_env_def]
  >- (`n - LENGTH l' ≤ LENGTH vs` by decide_tac >>
      srw_tac[][] >>
      simp [LENGTH_TAKE]) >>
  Cases_on `EL n l1` >>
  full_simp_tac(srw_ss())[] >>
  srw_tac[][] >>
  simp []
QED

Theorem evaluate_app_clock_less:
  !loc_opt f args s1 vs s2.
    args ≠ [] ∧
    evaluate_app loc_opt f args s1 = (Rval vs, s2)
    ⇒
    s2.clock < s1.clock
Proof
  srw_tac[][] >>
  rev_full_simp_tac(srw_ss())[evaluate_app_rw] >>
  BasicProvers.EVERY_CASE_TAC >>
  full_simp_tac(srw_ss())[] >>
  srw_tac[][] >>
  TRY decide_tac >>
  imp_res_tac evaluate_SING >>
  full_simp_tac(srw_ss())[] >>
  imp_res_tac evaluate_clock >>
  full_simp_tac(srw_ss())[dec_clock_def] >>
  imp_res_tac dest_closure_full_length >>
  TRY decide_tac >>
  Cases_on `args` >>
  full_simp_tac(srw_ss())[] >>
  decide_tac
QED

Theorem clo_add_partial_args_nil[simp]:
 !x. is_closure x ⇒ clo_add_partial_args [] x = x
Proof
 Cases_on `x` >>
 srw_tac[][is_closure_def, clo_add_partial_args_def]
QED

Definition clo_can_apply_def:
  clo_can_apply loc cl num_args ⇔
    LENGTH (clo_to_partial_args cl) < clo_to_num_params cl ∧
    rec_clo_ok cl ∧
    (loc ≠ NONE ⇒
     loc = clo_to_loc cl ∧
     num_args = clo_to_num_params cl ∧
     clo_to_partial_args cl = [])
End

Definition check_closures_def:
  check_closures cl cl' ⇔
    !loc num_args.
      clo_can_apply loc cl num_args ⇒ clo_can_apply loc cl' num_args
End

Theorem dest_closure_partial_is_closure:
  dest_closure max_app l v vs = SOME (Partial_app v') ⇒
  is_closure v'
Proof
  dsimp[dest_closure_def, case_eq_thms, bool_case_eq, is_closure_def, UNCURRY]
  >> rw[] >> gvs[]
QED

Theorem is_closure_add_partial_args_nil:
   is_closure v ⇒ (clo_add_partial_args [] v = v)
Proof
  Cases_on `v` >> simp[]
QED

Theorem evaluate_app_clock0:
   s0.clock = 0 ∧ args ≠ [] ⇒
   evaluate_app lopt r args s0 ≠ (Rval vs, s)
Proof
  strip_tac >> `∃a1 args0. args = a1::args0` by (Cases_on `args` >> full_simp_tac(srw_ss())[]) >>
  simp[evaluate_def] >>
  Cases_on `dest_closure s0.max_app lopt r (a1::args0)` >> simp[] >>
  rename1 `dest_closure s0.max_app lopt r (a1::args0) = SOME c` >>
  Cases_on `c` >> simp[] >>
  rename1 `dest_closure max_app lopt r (a1::args0) = SOME (Full_app b env rest)` >>
  srw_tac[][] >>
  `SUC (LENGTH args0) ≤ LENGTH rest` by simp[] >>
  imp_res_tac dest_closure_full_length >> lfs[]
QED

Theorem evaluate_app_clock0_timeout:
   s0.clock = 0 ∧ args ≠ [] ∧
   evaluate_app lopt r args s0 = (Rerr e, s) ∧
   e ≠ Rabort Rtype_error ⇒
     e = Rabort Rtimeout_error
Proof
  strip_tac >> `∃a1 args0. args = a1::args0` by (Cases_on `args` >> full_simp_tac(srw_ss())[]) >>
  qpat_x_assum `evaluate_app _ _ _ _ = _` mp_tac >>
  simp[evaluate_def] >>
  Cases_on `dest_closure s0.max_app lopt r (a1::args0)` >> simp[] >>
  rename1 `dest_closure s0.max_app lopt r (a1::args0) = SOME c` >>
  Cases_on `c` >> simp[] >>
  rename1 `dest_closure max_app lopt r (a1::args0) = SOME (Full_app b env rest)` >>
  srw_tac[][] >>
  `SUC (LENGTH args0) ≤ LENGTH rest` by simp[] >>
  imp_res_tac dest_closure_full_length >> lfs[]
QED

Theorem evaluate_app_clock_drop:
   ∀args f lopt s0 s vs.
     evaluate_app lopt f args s0 = (Rval vs, s) ⇒
     s.clock + LENGTH args ≤ s0.clock
Proof
  gen_tac >> completeInduct_on `LENGTH args` >>
  full_simp_tac (srw_ss() ++ DNF_ss) [] >> qx_gen_tac `args` >>
  `args = [] ∨ ∃a1 as. args = a1::as` by (Cases_on `args` >> simp[]) >>
  dsimp[evaluate_def, case_eq_thms, bool_case_eq, pair_case_eq, dec_clock_def] >>
  rpt strip_tac >> imp_res_tac evaluate_SING >> full_simp_tac(srw_ss())[] >> srw_tac[][] >>
  rename1 `evaluate_app lopt r1 args' s1` >>
  Cases_on `args' = []`
  >- (full_simp_tac(srw_ss())[evaluate_def] >> srw_tac[][] >> imp_res_tac evaluate_clock >> full_simp_tac(srw_ss())[] >> simp[])
  >- (`SUC (LENGTH as) ≤ LENGTH args' + s0.clock` by simp[] >>
      `LENGTH args' < SUC (LENGTH as)`
        by (imp_res_tac dest_closure_full_length >> lfs[]) >>
      `s.clock + LENGTH args' ≤ s1.clock` by metis_tac[] >>
      imp_res_tac evaluate_clock  >> full_simp_tac(srw_ss())[] >> simp[])
QED

Theorem dest_closure_is_closure:
   dest_closure max_app lopt f vs = SOME r ⇒ is_closure f
Proof
  Cases_on `f` >> simp[is_closure_def, dest_closure_def]
QED

Theorem stage_partial_app:
   is_closure c ∧
   dest_closure max_app NONE v (rest ++ used) =
     SOME (Partial_app (clo_add_partial_args rest c)) ⇒
   dest_closure max_app NONE c rest =
     SOME (Partial_app (clo_add_partial_args rest c))
Proof
  rw[] >> Cases_on `v` >>
  fs[dest_closure_def, case_eq_thms, bool_case_eq, UNCURRY] >>
  Cases_on `c` >> fs[clo_add_partial_args_def, is_closure_def, check_loc_def] >>
  gvs[]
QED

Theorem dest_closure_full_addargs:
   dest_closure max_app NONE c vs = SOME (Full_app b env r) ∧
   LENGTH more + LENGTH vs ≤ max_app ⇒
   dest_closure max_app NONE c (more ++ vs) = SOME (Full_app b env (more ++ r))
Proof
  Cases_on `c` >> csimp[dest_closure_def, bool_case_eq, revdroprev, UNCURRY] >>
  simp[DROP_APPEND1, revdroprev, TAKE_APPEND1, TAKE_APPEND2] >>
  simp[check_loc_def]
QED

Theorem evaluate_append:
 !es1 es2 env s.
  evaluate (es1 ++ es2, env, s) =
    case evaluate (es1, env, s) of
    | (Rval vs1, s') =>
        (case evaluate (es2, env, s') of
         | (Rval vs2, s'') => (Rval (vs1++vs2), s'')
         | x => x)
    | x => x
Proof
 Induct_on `es1` >>
 srw_tac[][evaluate_def]
 >- (
   every_case_tac >>
   srw_tac[][]) >>
 ONCE_REWRITE_TAC [evaluate_CONS] >>
 every_case_tac >>
 srw_tac[][]
QED

Theorem evaluate_GENLIST_Var:
   ∀n env s.
   evaluate (GENLIST (Var tra) n, env, s) =
   if n ≤ LENGTH env then
     (Rval (TAKE n env),s)
   else
     (Rerr (Rabort Rtype_error),s)
Proof
  Induct \\ simp[evaluate_def,GENLIST,SNOC_APPEND,evaluate_append]
  \\ rw[]
  \\ REWRITE_TAC[GSYM SNOC_APPEND]
  \\ match_mp_tac SNOC_EL_TAKE
  \\ simp[]
QED

Theorem evaluate_length_imp:
 evaluate (es,env,s1) = (Rval vs, s2) ⇒ LENGTH es = LENGTH vs
Proof
 srw_tac[][] >>
 Q.ISPECL_THEN [`es`, `env`, `s1`] mp_tac (hd (CONJUNCTS evaluate_LENGTH)) >>
 srw_tac[][]
QED

Theorem evaluate_app_length_imp:
 evaluate_app l f args s = (Rval vs, s2) ⇒ LENGTH vs = 1
Proof
 srw_tac[][] >>
 Q.ISPECL_THEN [`l`, `f`, `args`, `s`] mp_tac (hd (tl (CONJUNCTS evaluate_LENGTH))) >>
 srw_tac[][]
QED

Theorem dest_closure_none_append:
 !max_app l f args1 args2.
  dest_closure max_app NONE f args2 = NONE ⇒
  dest_closure max_app NONE f (args1 ++ args2) = NONE
Proof
 srw_tac[][dest_closure_def] >>
 Cases_on `f` >>
 full_simp_tac(srw_ss())[check_loc_def] >>
 srw_tac[][] >>
 full_simp_tac(srw_ss())[LET_THM] >>
 every_case_tac >>
 full_simp_tac(srw_ss())[] >>
 simp []
QED

Theorem dest_closure_none_append2:
  ∀max_app l f args1 args2.
    LENGTH args1 + LENGTH args2 ≤ max_app ∧
    dest_closure max_app NONE f (args1 ++ args2) = NONE ⇒
    dest_closure max_app NONE f args2 = NONE
Proof
  rw [dest_closure_def]
  \\ gvs [AllCaseEqs()]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ gvs [AllCaseEqs(),check_loc_def]
QED

Theorem dest_closure_rest_length:
 dest_closure max_app NONE f args = SOME (Full_app e l rest) ⇒ LENGTH rest < LENGTH args
Proof
 simp [dest_closure_def] >>
 Cases_on `f` >>
 simp [check_loc_def]
 >- (srw_tac[][] >> simp []) >>
 Cases_on `EL n l1`
 >- (srw_tac[][] >> simp [])
QED

Theorem dest_closure_partial_twice:
 ∀max_app f args1 args2 cl res.
  LENGTH args1 + LENGTH args2 ≤ max_app ∧
  dest_closure max_app NONE f (args1 ++ args2) = res ∧
  dest_closure max_app NONE f args2 = SOME (Partial_app cl)
  ⇒
  dest_closure max_app NONE cl args1 = res
Proof
 simp [dest_closure_def] >>
 Cases_on `f` >>
 simp [check_loc_def]
 >- (
   Cases_on `cl` >>
   simp [] >>
   TRY (srw_tac[][] >> NO_TAC) >>
   srw_tac[][] >>
   simp [TAKE_APPEND, DROP_APPEND] >>
   full_simp_tac (srw_ss()++ARITH_ss) [NOT_LESS, NOT_LESS_EQUAL]
   >- (
     Q.ISPECL_THEN [`REVERSE args2`, `n - LENGTH l`] mp_tac TAKE_LENGTH_TOO_LONG >>
     impl_tac THEN1 fs [] >>
     disch_then (rewrite_tac o single) >> fs []) >>
   CCONTR_TAC >>
   full_simp_tac(srw_ss())[] >>
   srw_tac[][] >>
   full_simp_tac (srw_ss()++ARITH_ss) []) >>
 Cases_on `EL n l1` >>
 full_simp_tac(srw_ss())[] >>
 Cases_on `cl` >>
 simp [] >>
 TRY (srw_tac[][] >> NO_TAC) >>
 srw_tac[][] >>
 simp [TAKE_APPEND, DROP_APPEND] >>
 full_simp_tac (srw_ss()++ARITH_ss) [NOT_LESS, NOT_LESS_EQUAL] >>
 srw_tac[][] >>
 Q.ISPECL_THEN [`REVERSE args2`, `q - LENGTH l`] mp_tac TAKE_LENGTH_TOO_LONG >>
 impl_tac THEN1 fs [] >>
 disch_then (rewrite_tac o single) >> fs []
QED

Theorem evaluate_app_append:
 !args2 f args1 s.
  LENGTH (args1 ++ args2) ≤ s.max_app ⇒
  evaluate_app NONE f (args1 ++ args2) s =
    case evaluate_app NONE f args2 s of
    | (Rval vs1, s1) => evaluate_app NONE (HD vs1) args1 s1
    | err => err
Proof
 gen_tac >>
 completeInduct_on `LENGTH args2` >>
 srw_tac[][] >>
 Cases_on `args1++args2 = []`
 >- full_simp_tac(srw_ss())[evaluate_def, APPEND_eq_NIL] >>
 Cases_on `args2 = []`
 >- full_simp_tac(srw_ss())[evaluate_def, APPEND_eq_NIL] >>
 srw_tac[][evaluate_app_rw] >>
 `dest_closure s.max_app NONE f args2 = NONE ∨
   ?x. dest_closure s.max_app NONE f args2 = SOME x` by metis_tac [option_nchotomy] >>
 full_simp_tac(srw_ss())[]
 >- (
   imp_res_tac dest_closure_none_append >>
   srw_tac[][]) >>
 Cases_on `x` >>
 full_simp_tac(srw_ss())[]
 >- ( (* args2 partial app *)
   `dest_closure s.max_app NONE f (args1++args2) = NONE ∨
    ?x. dest_closure s.max_app NONE f (args1++args2) = SOME x` by metis_tac [option_nchotomy] >>
   simp []
   >- (imp_res_tac dest_closure_none_append2 >> full_simp_tac(srw_ss())[]) >>
   imp_res_tac dest_closure_partial_twice >>
   srw_tac[][] >>
   simp [] >>
   Cases_on `x` >>
   simp [] >>
   full_simp_tac (srw_ss()++ARITH_ss) [NOT_LESS] >>
   imp_res_tac dest_closure_rest_length >>
   full_simp_tac (srw_ss()++ARITH_ss) [NOT_LESS] >>
   Cases_on `args1 = []` >>
   full_simp_tac (srw_ss()++ARITH_ss) [] >>
   full_simp_tac(srw_ss())[evaluate_app_rw, dec_clock_def] >>
   simp [evaluate_def] >>
   srw_tac[][] >>
   full_simp_tac (srw_ss()++ARITH_ss) [NOT_LESS])
 >- ( (* args2 full app *)
   imp_res_tac dest_closure_full_addargs >>
   simp [] >>
   IF_CASES_TAC >> simp [] >>
   `?res s1. block_exits (evaluate ([e],l,
       dec_clock (LENGTH args2 - LENGTH l0) s)) = (res,s1)`
     by metis_tac [PAIR] >>
   simp [] >>
   Cases_on `res` >> gvs [] >>
   imp_res_tac evaluate_SING >> gvs [] >>
   `LENGTH l0 < LENGTH args2` by metis_tac [dest_closure_rest_length] >>
   first_x_assum drule >>
   imp_res_tac evaluate_const >> gvs [dec_clock_def])
QED

Theorem revnil[local]:
  [] = REVERSE l ⇔ l = []
Proof
  CONV_TAC (LAND_CONV (REWR_CONV EQ_SYM_EQ)) >> simp[]
QED

Theorem dest_closure_full_maxapp:
   dest_closure max_app NONE c vs = SOME (Full_app b env r) ∧ r ≠ [] ⇒
   LENGTH vs ≤ max_app
Proof
  Cases_on `c` >> simp[dest_closure_def, check_loc_def, UNCURRY]
QED

Theorem dest_closure_full_split':
   dest_closure max_app loc v vs = SOME (Full_app e env rest) ⇒
   ∃used.
    vs = rest ++ used ∧ dest_closure max_app loc v used = SOME (Full_app e env [])
Proof
  simp[dest_closure_def] >> Cases_on `v` >>
  simp[bool_case_eq, revnil, DROP_NIL, DECIDE ``0n >= x ⇔ x = 0``, UNCURRY,
       NOT_LESS, DECIDE ``x:num >= y ⇔ y ≤ x``, DECIDE ``¬(x:num ≤ y) ⇔ y < x``]
   >- (strip_tac >> rename1 `TAKE (n - LENGTH l) (REVERSE vs)` >>
      dsimp[LENGTH_NIL] >> rveq >>
      simp[revdroprev] >>
      qexists_tac `DROP (LENGTH l + LENGTH vs - n) vs` >> simp[] >>
      reverse conj_tac
      >- simp[TAKE_REVERSE,LASTN_DROP_UNCOND]
      >> Cases_on `loc` >> lfs[check_loc_def]) >>
  simp[GSYM LASTN_def,GSYM BUTLASTN_def] >>
  simp[revdroprev] >> dsimp[LENGTH_NIL] >> rpt strip_tac >> rveq >>
  rename1 `vs = BUTLASTN (l2 - LENGTH l) vs ++ _` >>
  qexists_tac `LASTN (l2 - LENGTH l) vs` >> simp[APPEND_BUTLASTN_LASTN] >>
  reverse conj_tac >- simp[LASTN_def] >>
  Cases_on `loc` >> lfs[check_loc_def,LASTN_def]
QED

Theorem dest_closure_partial_split:
 !max_app v1 vs v2 n.
  dest_closure max_app NONE v1 vs = SOME (Partial_app v2) ∧
  n ≤ LENGTH vs
  ⇒
  ?v3.
    dest_closure max_app NONE v1 (DROP n vs) = SOME (Partial_app v3) ∧
    v2 = clo_add_partial_args (TAKE n vs) v3
Proof
 srw_tac[][dest_closure_def] >>
 Cases_on `v1` >>
 simp [] >>
 full_simp_tac(srw_ss())[check_loc_def]
 >- (Cases_on `LENGTH vs + LENGTH l < n'` >>
     full_simp_tac(srw_ss())[] >>
     srw_tac[][clo_add_partial_args_def] >>
     decide_tac) >>
 full_simp_tac(srw_ss())[LET_THM] >>
 Cases_on `EL n' l1` >>
 full_simp_tac(srw_ss())[] >>
 srw_tac[][clo_add_partial_args_def] >>
 full_simp_tac(srw_ss())[] >>
 simp [] >>
 Cases_on `LENGTH vs + LENGTH l < q` >>
 full_simp_tac(srw_ss())[] >>
 decide_tac
QED

Theorem dest_closure_partial_split':
   ∀max_app n v vs cl.
      dest_closure max_app NONE v vs = SOME (Partial_app cl) ∧ n ≤ LENGTH vs ⇒
      ∃cl0 used rest.
         vs = rest ++ used ∧ LENGTH rest = n ∧
         dest_closure max_app NONE v used = SOME (Partial_app cl0) ∧
         cl = clo_add_partial_args rest cl0
Proof
  rpt strip_tac >>
  IMP_RES_THEN
    (IMP_RES_THEN (qx_choose_then `cl0` strip_assume_tac))
    (REWRITE_RULE [GSYM AND_IMP_INTRO] dest_closure_partial_split) >>
  map_every qexists_tac [`cl0`, `DROP n vs`, `TAKE n vs`] >> simp[]
QED

Theorem dest_closure_NONE_Full_to_Partial:
   dest_closure max_app  NONE v (l1 ++ l2) = SOME (Full_app b env []) ∧ l1 ≠ [] ⇒
   ∃cl. dest_closure max_app NONE v l2 = SOME (Partial_app cl) ∧
        dest_closure max_app NONE cl l1 = SOME (Full_app b env [])
Proof
  Cases_on `v` >>
  dsimp[dest_closure_def, bool_case_eq, revnil, DROP_NIL, GREATER_EQ,
        check_loc_def, UNCURRY] >> srw_tac[][] >>
  `0 < LENGTH l1` by (Cases_on `l1` >> full_simp_tac(srw_ss())[]) >> simp[] >>
  simp[TAKE_APPEND2] >> Cases_on `l2` >> full_simp_tac(srw_ss())[]
QED

Theorem dec_clock_with_clock[simp]:
   ((dec_clock n s) with clock := y) = (s with clock := y)
Proof
  EVAL_TAC
QED

val case_eq_thms = pair_case_eq::bool_case_eq::list_case_eq::option_case_eq::map TypeBase.case_eq_of
  [``:'a ffi_result``, ``:v``, ``:'a ref``, ``:closLang$op``, ``:closLang$mem_op``,
   ``:closLang$int_op``, ``:closLang$word_op``, ``:closLang$block_op``, ``:closLang$glob_op``,
   ``:word_size``, ``:cmp_result``, ``:('a,'b) result``, ``:'a error_result``, ``:app_kind``]
  |> LIST_CONJ;

Theorem do_app_ffi_error_IMP:
   do_app op vs s = Rerr (Rabort (Rffi_error f)) ==> ?i. op = FFI i
Proof
  fs [case_eq_thms,do_app_def] \\ rw [] \\ fs [AllCaseEqs()]
QED

Theorem do_app_add_to_clock:
   (do_app op vs (s with clock := s.clock + extra) =
    map_result (λ(v,s). (v,s with clock := s.clock + extra)) I (do_app op vs s))
Proof
  Cases_on`do_app op vs s` \\ gvs [do_app_def,AllCaseEqs()]
QED

Theorem do_install_add_to_clock:
   do_install vs s = (Rval e,s') ⇒
   do_install vs (s with clock := s.clock + extra) =
     (Rval e, s' with clock := s'.clock + extra)
Proof
  rw[do_install_def,case_eq_thms]
  \\ pairarg_tac
  \\ fs[case_eq_thms,pair_case_eq,bool_case_eq]
  \\ rw[] \\ fs[]
QED

Theorem do_install_type_error_add_to_clock:
   do_install vs s = (Rerr(Rabort Rtype_error),t) ⇒
   do_install vs (s with clock := s.clock + extra) =
     (Rerr(Rabort Rtype_error),t with clock := t.clock + extra)
Proof
  rw[do_install_def,case_eq_thms] \\ fs []
  \\ pairarg_tac
  \\ fs[case_eq_thms,pair_case_eq,bool_case_eq]
  \\ rw[] \\ fs[]
QED

Theorem do_install_not_Rraise[simp]:
   do_install vs s = (res,t) ==> res ≠ Rerr(Rraise r)
Proof
  rw[do_install_def,case_eq_thms,UNCURRY,bool_case_eq,pair_case_eq]
QED

Theorem do_install_not_Rffi_error[simp]:
   do_install vs s = (res,t) ==> res ≠ Rerr(Rabort (Rffi_error f))
Proof
  rw[do_install_def,case_eq_thms,UNCURRY,bool_case_eq,pair_case_eq]
QED

val s = ``s:('c,'ffi) closSem$state``;

Theorem dec_clock_add_to_clock[local]:
  ¬(s.clock < k) ⇒
  dec_clock k (s with clock := extra + s.clock) =
  dec_clock k s with clock := extra + (dec_clock k s).clock
Proof
  simp [dec_clock_def, state_component_equality]
QED

Theorem do_install_add_to_clock_any[local]:
  do_install vs s = (r,s') ∧ r ≠ Rerr (Rabort Rtimeout_error) ⇒
  do_install vs (s with clock := extra + s.clock) =
    (r,s' with clock := extra + s'.clock)
Proof
  rw [] \\ Cases_on ‘r’
  >- (drule do_install_add_to_clock \\ simp [])
  \\ imp_res_tac do_install_not_Rraise
  \\ imp_res_tac do_install_not_Rffi_error
  \\ Cases_on ‘e’ \\ gvs []
  \\ Cases_on ‘a’ \\ gvs []
  \\ drule do_install_type_error_add_to_clock \\ simp []
QED

Theorem evaluate_add_to_clock:
   (∀p es env ^s r s'.
       p = (es,env,s) ∧
       evaluate (es,env,s) = (r,s') ∧
       r ≠ Rerr (Rabort Rtimeout_error) ⇒
       evaluate (es,env,s with clock := s.clock + extra) =
         (r,s' with clock := s'.clock + extra)) ∧
   (∀loc_opt v rest_args ^s r s'.
       evaluate_app loc_opt v rest_args s = (r,s') ∧
       r ≠ Rerr (Rabort Rtimeout_error) ⇒
       evaluate_app loc_opt v rest_args (s with clock := s.clock + extra) =
         (r,s' with clock := s'.clock + extra))
Proof
  ho_match_mp_tac evaluate_ind >>
  rw [] >>
  gvs [evaluate_def, AllCaseEqs(), block_exits_cases,
       ONCE_REWRITE_RULE [ADD_COMM] do_app_add_to_clock,
       dec_clock_add_to_clock] >>
  imp_res_tac do_install_add_to_clock_any >> gvs []
QED

Theorem evaluate_add_clock =
  evaluate_add_to_clock
  |> CONJUNCT1 |> SIMP_RULE std_ss []
  |> SPEC_ALL |> UNDISCH |> Q.GEN `extra`
  |> DISCH_ALL |> GEN_ALL

Theorem evaluate_add_clock_initial_state:
  evaluate (es,env,initial_state ffi ma code co cc pe k) = (r,s') ∧
  r ≠ Rerr (Rabort Rtimeout_error) ⇒
  ∀extra.
    evaluate (es,env,initial_state ffi ma code co cc pe (k + extra)) =
    (r,s' with clock := s'.clock + extra)
Proof
  rw [] \\ drule evaluate_add_clock \\ fs []
  \\ disch_then (qspec_then `extra` mp_tac)
  \\ fs [initial_state_def]
QED

Theorem do_app_io_events_mono[local]:
  do_app op vs s = Rval(v,s') ⇒
   s.ffi.io_events ≼ s'.ffi.io_events
Proof
  strip_tac \\ gvs [oneline do_app_def,AllCaseEqs()]
  \\ gvs [ffiTheory.call_FFI_def,AllCaseEqs()]
QED

Theorem evaluate_io_events_mono:
   (∀p. ((SND(SND p)):('c,'ffi) closSem$state).ffi.io_events ≼ (SND (evaluate p)).ffi.io_events) ∧
   (∀loc_opt v rest ^s.
     s.ffi.io_events ≼ (SND(evaluate_app loc_opt v rest s)).ffi.io_events)
Proof
  ho_match_mp_tac evaluate_ind >> srw_tac[][evaluate_def] >>
  every_case_tac >> full_simp_tac(srw_ss())[] >> rev_full_simp_tac(srw_ss())[] >> full_simp_tac(srw_ss())[dec_clock_def] >>
  gvs[block_exits_cases] >>
  metis_tac[IS_PREFIX_TRANS,do_app_io_events_mono,do_install_const]
QED

Theorem evaluate_io_events_mono_imp[local]:
  evaluate (es,env,s) = (r,s') ⇒
    s.ffi.io_events ≼ s'.ffi.io_events
Proof
  metis_tac[evaluate_io_events_mono,FST,SND,PAIR]
QED

Theorem with_clock_ffi[local]:
   (s with clock := k).ffi = s.ffi
Proof EVAL_TAC
QED

Theorem evaluate_app_io_events_mono_imp[local]:
  evaluate_app l v r s = (res,s') ⇒
    s.ffi.io_events ≼ s'.ffi.io_events
Proof
  metis_tac[evaluate_io_events_mono,FST,SND,PAIR]
QED

Theorem timeout_add_to_clock_io_events[local]:
   (∀p es env ^s s'.
     p = (es,env,s) ∧
     evaluate (es,env,s) = (Rerr (Rabort Rtimeout_error),s') ⇒
     s'.ffi.io_events ≼
     (SND(evaluate (es,env,s with clock := s.clock + extra))).ffi.io_events) ∧
   (∀l v r ^s s'.
     evaluate_app l v r s = (Rerr (Rabort Rtimeout_error),s') ⇒
     s'.ffi.io_events ≼
     (SND(evaluate_app l v r (s with clock := s.clock + extra))).ffi.io_events)
Proof
  ho_match_mp_tac evaluate_ind >>
  rw [] >>
  gvs [evaluate_def, AllCaseEqs(), block_exits_cases,
       ONCE_REWRITE_RULE [ADD_COMM] do_app_add_to_clock,
       dec_clock_add_to_clock] >>
  imp_res_tac do_install_add_to_clock_any >> gvs [] >>
  imp_res_tac evaluate_add_to_clock >> gvs [] >>
  rpt (CASE_TAC >>
       gvs [block_exits_cases, ONCE_REWRITE_RULE [ADD_COMM] do_app_add_to_clock]) >>
  imp_res_tac do_install_const >>
  imp_res_tac do_app_io_events_mono >>
  imp_res_tac evaluate_io_events_mono_imp >>
  imp_res_tac evaluate_app_io_events_mono_imp >>
  gvs [dec_clock_add_to_clock, dec_clock_ffi] >>
  metis_tac [IS_PREFIX_TRANS, dec_clock_ffi, with_clock_ffi,
             evaluate_io_events_mono |> SRULE [FORALL_PROD]]
QED

Theorem evaluate_add_to_clock_io_events_mono:
   (∀p es env ^s.
     p = (es,env,s) ⇒
     (SND(evaluate p)).ffi.io_events ≼
     (SND(evaluate (es,env,s with clock := s.clock + extra))).ffi.io_events) ∧
   (∀l v r ^s.
     (SND(evaluate_app l v r s)).ffi.io_events ≼
     (SND(evaluate_app l v r (s with clock := s.clock + extra))).ffi.io_events)
Proof
  rpt strip_tac >> rveq
  >- (
    Cases_on ‘evaluate (es,env,s)’ >>
    rename1 ‘_ = (res,s1)’ >>
    Cases_on ‘res = Rerr (Rabort Rtimeout_error)’ >> gvs []
    >- (drule (cj 1 timeout_add_to_clock_io_events |> SRULE []) >> simp []) >>
    drule (cj 1 evaluate_add_to_clock |> SRULE []) >> simp []) >>
  Cases_on ‘evaluate_app l v r s’ >>
  rename1 ‘_ = (res,s1)’ >>
  Cases_on ‘res = Rerr (Rabort Rtimeout_error)’ >> gvs []
  >- (drule (cj 2 timeout_add_to_clock_io_events) >> simp []) >>
  drule (cj 2 evaluate_add_to_clock) >> simp []
QED

Theorem do_app_never_timesout[simp]:
   do_app op args s ≠ Rerr (Rabort Rtimeout_error)
Proof
  Cases_on `op` >> Cases_on `args` >>
  simp[do_app_def, case_eq_thms, bool_case_eq, pair_case_eq, AllCaseEqs()]
QED

Theorem evaluate_timeout_clocks0:
   (∀v (s:('c,'ffi) closSem$state).
      evaluate v = (Rerr (Rabort Rtimeout_error), s) ⇒ s.clock = 0) ∧
   (∀locopt v env (s:('c,'ffi) closSem$state) s'.
       evaluate_app locopt v env s = (Rerr (Rabort Rtimeout_error), s') ⇒
       s'.clock = 0)
Proof
  ho_match_mp_tac evaluate_ind >> rw [] >>
  gvs [evaluate_def, AllCaseEqs(), block_exits_cases] >>
  gvs [do_install_def, AllCaseEqs(), UNCURRY]
QED

Theorem evaluate_eq_nil[simp]:
   closSem$evaluate(es,env,s0) = (Rval [], s) ⇔ s0 = s ∧ es = []
Proof
  Cases_on `es` >> simp[evaluate_def] >>
  strip_tac >> rename1 `evaluate(h::t, env, s0)` >>
  Q.ISPECL_THEN [`h::t`, `env`, `s0`] mp_tac (CONJUNCT1 evaluate_LENGTH) >>
  simp[]
QED

(* finding the SetGlobal operations *)
Definition op_gbag_def:
  op_gbag (GlobOp (SetGlobal n)) = BAG_INSERT n {||} ∧
  op_gbag _ = {||}
End


Definition set_globals_def[simp]:
  (set_globals (Var _ _) = {||}) ∧
  (set_globals (If _ e1 e2 e3) =
    set_globals e1 ⊎ set_globals e2 ⊎ set_globals e3) ∧
  (set_globals (Let _ binds e) = set_globals e ⊎ elist_globals binds) ∧
  (set_globals (Raise _ e) = set_globals e) ∧
  (set_globals (Handle _ e1 e2) = set_globals e1 ⊎ set_globals e2) ∧
  (set_globals (Tick _ e) = set_globals e) ∧
  (set_globals (Call _ _ _ args) = elist_globals args) ∧
  (set_globals (App _ _ f args) = set_globals f ⊎ elist_globals args) ∧
  (set_globals (Fn _ _ _ _ bod) = set_globals bod) ∧
  (set_globals (Letrec _ _ _ fbinds bod) =
    set_globals bod ⊎ elist_globals (MAP SND fbinds)) ∧
  (set_globals (Op _ opn args) = op_gbag opn ⊎ elist_globals args) ∧
  (set_globals (Join _ _ e1 e2) = set_globals e1 ⊎ set_globals e2) ∧
  (set_globals (Exit _ _ args) = elist_globals args) ∧
  (elist_globals [] = {||}) ∧
  (elist_globals (e::es) = set_globals e ⊎ elist_globals es)
Termination
  WF_REL_TAC ‘measure (sum_size exp_size (list_size exp_size))’
  \\ rw [] \\ gvs [list_size_pair_size_MAP_FST_SND]
End

(* {foo}sgc_free: foo is free of SetGlobal closures, meaning closures that
   include calls to SetGlobal, for
     foo = {(e)xpr, (v)alue, (r)esult, and (s)tate}
*)

(* value is setglobal-closure free *)
Definition vsgc_free_def:
  (vsgc_free (Closure _ VL1 VL2 _ body) ⇔
     set_globals body = {||} ∧
     EVERY vsgc_free VL1 ∧ EVERY vsgc_free VL2) ∧
  (vsgc_free (Recclosure _ VL1 VL2 bods _) ⇔
     elist_globals (MAP SND bods) = {||} ∧
     EVERY vsgc_free VL1 ∧ EVERY vsgc_free VL2) ∧
  (vsgc_free (Block _ VL) ⇔ EVERY vsgc_free VL) ∧
  (vsgc_free _ ⇔ T)
Termination
  WF_REL_TAC `measure closSem$v_size`
End

Theorem vsgc_free_def[simp,allow_rebind] =
  SIMP_RULE (bool_ss ++ ETA_ss) [] vsgc_free_def

Theorem vsgc_free_Unit[simp]:
   vsgc_free Unit
Proof
  simp[Unit_def]
QED

Theorem vsgc_free_Boolv[simp]:
   vsgc_free (Boolv b)
Proof
  simp[Boolv_def]
QED

(* result is setglobal-closure free *)
Definition rsgc_free_def[simp]:
  (rsgc_free (Rval vs) ⇔ EVERY vsgc_free vs) ∧
  (rsgc_free (Rerr (Rabort _)) ⇔ T) ∧
  (rsgc_free (Rerr (Rraise (Exn v))) ⇔ vsgc_free v) ∧
  (rsgc_free (Rerr (Rraise (ExitTo _ vs))) ⇔ EVERY vsgc_free vs)
End

Definition esgc_free_def:
  (esgc_free (Var _ _) ⇔ T) ∧
  (esgc_free (If _ e1 e2 e3) ⇔ esgc_free e1 ∧ esgc_free e2 ∧ esgc_free e3) ∧
  (esgc_free (Let _ binds e) ⇔ EVERY esgc_free binds ∧ esgc_free e) ∧
  (esgc_free (Raise _ e) ⇔ esgc_free e) ∧
  (esgc_free (Handle _ e1 e2) ⇔ esgc_free e1 ∧ esgc_free e2) ∧
  (esgc_free (Tick _ e) ⇔ esgc_free e) ∧
  (esgc_free (Call _ _ _ args) ⇔ EVERY esgc_free args) ∧
  (esgc_free (App _ _ e args) ⇔ esgc_free e ∧ EVERY esgc_free args) ∧
  (esgc_free (Fn _ _ _ _ b) ⇔ set_globals b = {||}) ∧
  (esgc_free (Letrec _ _ _ binds bod) ⇔
    elist_globals (MAP SND binds) = {||} ∧ esgc_free bod) ∧
  (esgc_free (Op _ _ args) ⇔ EVERY esgc_free args) ∧
  (esgc_free (Join _ _ e1 e2) ⇔ esgc_free e1 ∧ esgc_free e2) ∧
  (esgc_free (Exit _ _ args) ⇔ EVERY esgc_free args)
Termination
  WF_REL_TAC `measure exp_size` >> simp[]
End

Theorem esgc_free_def[simp,compute,allow_rebind] =
  SIMP_RULE (bool_ss ++ ETA_ss) [] esgc_free_def

(* state is setglobal-closure free *)
Definition ssgc_free_def:
  ssgc_free ^s ⇔
    (∀n m e md. FLOOKUP s.code n = SOME (m,e,md) ⇒ set_globals e = {||}) ∧
    (∀n vl. FLOOKUP s.refs n = SOME (ValueArray vl) ⇒ EVERY vsgc_free vl) ∧
    (∀n m v. FLOOKUP s.refs n = SOME (Thunk m v) ⇒ vsgc_free v) ∧
    (∀v. MEM (SOME v) s.globals ⇒ vsgc_free v) ∧
    (∀n exp aux. SND (s.compile_oracle n) = (exp, aux) ⇒ EVERY esgc_free exp ∧
         elist_globals (MAP (FST o SND o SND) aux) = {||})
End

Theorem ssgc_free_clockupd[simp]:
   ssgc_free (s with clock updated_by f) = ssgc_free s
Proof
  simp[ssgc_free_def]
QED

Theorem ssgc_free_dec_clock[simp]:
   ssgc_free (dec_clock n s) ⇔ ssgc_free s
Proof
  simp[dec_clock_def]
QED

Theorem elglobals_EQ_EMPTY:
   elist_globals l = {||} ⇔ ∀e. MEM e l ⇒ set_globals e = {||}
Proof
  Induct_on `l` >> dsimp[]
QED

Theorem set_globals_empty_esgc_free:
   set_globals e = {||} ⇒ esgc_free e
Proof
  qid_spec_tac ‘e’ >> ho_match_mp_tac closLangTheory.exp_induction >>
  rw[] >>
  gvs[EVERY_MEM, elglobals_EQ_EMPTY, MEM_MAP, PULL_EXISTS, FORALL_PROD]
QED

Theorem elist_globals_append:
   ∀a b. elist_globals (a++b) =
  elist_globals a ⊎ elist_globals b
Proof
  Induct>>fs[set_globals_def,ASSOC_BAG_UNION]
QED
Theorem elist_globals_FOLDR:
   elist_globals es = FOLDR BAG_UNION {||} (MAP set_globals es)
Proof
  Induct_on `es` >> simp[]
QED

Theorem elist_globals_reverse:
   ∀ls. elist_globals (REVERSE ls) = elist_globals ls
Proof
  Induct>>fs[set_globals_def,elist_globals_append,COMM_BAG_UNION]
QED

(* generic do_app compile proof *)

Definition isClos_def[simp]:
  isClos (Closure x1 x2 x3 x4 x5) = T /\
  isClos (Recclosure y1 y2 y3 y4 y5) = T /\
  isClos _ = F
End

Theorem isClos_cases:
   isClos x <=>
    (?x1 x2 x3 x4 x5. x = Closure x1 x2 x3 x4 x5) \/
    (?y1 y2 y3 y4 y5. x = Recclosure y1 y2 y3 y4 y5)
Proof
  Cases_on `x` \\ fs []
QED

Definition simple_val_rel_def:
  simple_val_rel vr <=>
   (∀x n. vr x (Number n) ⇔ x = Number n) ∧
   (∀x p n.
      vr x (Block n p) ⇔
      ∃xs. x = Block n xs ∧ LIST_REL vr xs p) ∧
   (∀x p. vr x (Word64 p) ⇔ x = Word64 p) ∧
   (∀x p. vr x (ByteVector p) ⇔ x = ByteVector p) ∧
   (∀x p b. vr x (RefPtr b p) ⇔ x = RefPtr b p) ∧
   (∀x5 x4 x3 x2 x1 x.
      vr x (Closure x1 x2 x3 x4 x5) ==> isClos x) ∧
   (∀y5 y4 y3 y2 y1 x.
      vr x (Recclosure y1 y2 y3 y4 y5) ==> isClos x)
End

Theorem simple_val_rel_alt[local]:
  simple_val_rel vr <=>
     (∀x n. vr x (Number n) ⇔ x = Number n) ∧
     (∀x p n.
        vr x (Block n p) ⇔
        ∃xs. x = Block n xs ∧ LIST_REL vr xs p) ∧
     (∀x p. vr x (Word64 p) ⇔ x = Word64 p) ∧
     (∀x p. vr x (ByteVector p) ⇔ x = ByteVector p) ∧
     (∀x p b. vr x (RefPtr b p) ⇔ x = RefPtr b p) ∧
     (∀x5 x4 x3 x2 x1 x.
        vr x (Closure x1 x2 x3 x4 x5) ==> isClos x) ∧
     (∀y5 y4 y3 y2 y1 x.
        vr x (Recclosure y1 y2 y3 y4 y5) ==> isClos x) /\
     (!b1 b2. vr (Boolv b1) (Boolv b2) <=> (b1 = b2)) /\
     (vr (Unit) (Unit) <=> T)
Proof
  rw [simple_val_rel_def] \\ eq_tac \\ rw [] \\ fs [] \\ res_tac \\ fs []
  >- (Cases_on `b1` \\ Cases_on `b2` \\ fs [Boolv_def] \\ EVAL_TAC)
  >- (fs[Unit_def])
QED

Definition simple_state_rel_def:
  simple_state_rel vr sr <=>
    (!s t ptr. FLOOKUP t.refs ptr = NONE /\ sr s t ==>
               FLOOKUP s.refs ptr = NONE) /\
    (∀w t s ptr.
      FLOOKUP t.refs ptr = SOME (ByteArray w) ∧ sr s t ⇒
      FLOOKUP s.refs ptr = SOME (ByteArray w)) /\
    (∀w (t:('c,'ffi) closSem$state) (s:('d,'ffi) closSem$state) ptr.
      FLOOKUP t.refs ptr = SOME (ValueArray w) ∧ sr s t ⇒
      ∃w1.
        FLOOKUP s.refs ptr = SOME (ValueArray w1) ∧
        LIST_REL vr w1 w) /\
    (∀m v t s ptr.
      FLOOKUP t.refs ptr = SOME (Thunk m v) ∧ sr s t ⇒
      ∃w.
        FLOOKUP s.refs ptr = SOME (Thunk m w) ∧
        vr w v) /\
    (!s t. sr s t ==> s.ffi = t.ffi /\ FDOM s.refs = FDOM t.refs /\
                      LIST_REL (OPTREL vr) s.globals t.globals) /\
    (!f s t.
      sr s t ==> sr (s with ffi := f)
                    (t with ffi := f)) /\
    (!bs s t p.
      sr s t ==> sr (s with refs := s.refs |+ (p,ByteArray bs))
                    (t with refs := t.refs |+ (p,ByteArray bs))) /\
    (!s t p xs ys.
      sr s t /\ LIST_REL vr xs ys ==>
      sr (s with refs := s.refs |+ (p,ValueArray xs))
         (t with refs := t.refs |+ (p,ValueArray ys))) /\
    (!s t p m v w.
      sr s t /\ vr v w ==>
      sr (s with refs := s.refs |+ (p,Thunk m v))
         (t with refs := t.refs |+ (p,Thunk m w))) /\
    (!s t xs ys.
      sr s t /\ LIST_REL (OPTREL vr) xs ys ==>
      sr (s with globals := xs) (t with globals := ys)) /\
    (!s t. sr s t ==> s.ptr_eq_oracle = t.ptr_eq_oracle) /\
    (!s t pe.
      sr s t ==> sr (s with ptr_eq_oracle := pe)
                    (t with ptr_eq_oracle := pe))
End

Theorem simple_state_rel_ffi:
   simple_state_rel vr sr /\ sr s t ==> s.ffi = t.ffi
Proof
  fs [simple_state_rel_def]
QED

Theorem simple_state_rel_fdom:
   simple_state_rel vr sr /\ sr s t ==> FDOM s.refs = FDOM t.refs
Proof
  fs [simple_state_rel_def]
QED

Theorem simple_state_rel_update_ffi[local]:
    simple_state_rel vr sr /\ sr s t ==>
    sr (s with ffi := f) (t with ffi := f)
Proof
  fs [simple_state_rel_def]
QED

Theorem simple_state_rel_update_bytes[local]:
    simple_state_rel vr sr /\ sr s t ==>
    sr (s with refs := s.refs |+ (p,ByteArray bs))
       (t with refs := t.refs |+ (p,ByteArray bs))
Proof
  fs [simple_state_rel_def]
QED

Theorem simple_state_rel_update_values[local]:
    simple_state_rel vr sr /\ sr s t /\ LIST_REL vr xs ys ==>
    sr (s with refs := s.refs |+ (p,ValueArray xs))
       (t with refs := t.refs |+ (p,ValueArray ys))
Proof
  fs [simple_state_rel_def]
QED

Theorem simple_state_rel_update_thunks[local]:
    simple_state_rel vr sr /\ sr s t /\ vr v w ==>
    sr (s with refs := s.refs |+ (p,Thunk m v))
       (t with refs := t.refs |+ (p,Thunk m w))
Proof
  fs [simple_state_rel_def]
QED

Theorem simple_state_rel_update_globals[local]:
    simple_state_rel vr sr /\ sr s t /\ LIST_REL (OPTREL vr) xs ys ==>
    sr (s with globals := xs) (t with globals := ys)
Proof
  fs [simple_state_rel_def]
QED

Theorem simple_state_rel_get_global[local]:
    simple_state_rel vr sr /\ sr s t /\ get_global n t.globals = x ⇒
    case x of
    | NONE => get_global n s.globals = NONE
    | SOME NONE => get_global n s.globals = SOME NONE
    | SOME (SOME y) => ?x. get_global n s.globals = SOME (SOME x) /\ vr x y
Proof
  fs [simple_state_rel_def] \\ fs [get_global_def] \\ rw [] \\ fs []
  \\ `LIST_REL (OPTREL vr) s.globals t.globals` by fs []
  \\ imp_res_tac LIST_REL_LENGTH \\ fs []
  \\ fs [LIST_REL_EL_EQN]
  \\ qpat_x_assum `_ = _` assume_tac \\ fs []
  \\ first_x_assum drule
  \\ Cases_on `EL n t.globals` \\ fs [OPTREL_def]
QED

Theorem list_to_v_INJ[simp]:
 !xs ys.
  list_to_v xs = list_to_v ys <=>
  xs = ys
Proof
  Induct \\ rw[list_to_v_def] \\
  Cases_on `ys` >> fs[list_to_v_def]
QED

Theorem isClos_IMP_v_to_list_NONE[local]:
    isClos x ==> v_to_list x = NONE
Proof
  Cases_on `x` \\ fs [v_to_list_def]
QED

Theorem v_rel_to_list_ByteVector[local]:
    simple_val_rel vr ==>
    !lv x.
      vr x lv ==>
      !wss. (v_to_list x = SOME (MAP ByteVector wss) <=>
             v_to_list lv = SOME (MAP ByteVector wss))
Proof
  strip_tac \\ fs [simple_val_rel_def]
  \\ ho_match_mp_tac v_to_list_ind \\ rw []
  \\ fs [v_to_list_def]
  \\ Cases_on `tag = cons_tag` \\ fs []
  \\ res_tac \\ rveq
  \\ imp_res_tac isClos_IMP_v_to_list_NONE \\ fs []
  \\ first_x_assum drule
  \\ fs [case_eq_thms]
  \\ Cases_on `wss` \\ fs []
  \\ eq_tac \\ rw [] \\ fs []
  \\ rfs []
  \\ Cases_on `h` \\ fs [] \\ rfs []
  \\ res_tac \\ fs []
QED

Theorem v_rel_to_list_byte1[local]:
    simple_val_rel vr ==>
    !y x.
      vr x y ==>
      !ns. (v_to_list x = SOME (MAP (Number ∘ $&) ns)) <=>
           (v_to_list y = SOME (MAP (Number ∘ $&) ns))
Proof
  strip_tac \\ fs [simple_val_rel_def]
  \\ ho_match_mp_tac v_to_list_ind \\ rw []
  \\ fs [v_to_list_def] \\ res_tac
  \\ imp_res_tac isClos_IMP_v_to_list_NONE \\ fs []
  \\ Cases_on `tag = cons_tag` \\ fs []
  \\ first_x_assum drule \\ strip_tac
  \\ fs [case_eq_thms]
  \\ Cases_on `ns` \\ fs []
  \\ eq_tac \\ rw [] \\ fs []
  \\ res_tac \\ fs []
  \\ Cases_on `h` \\ rfs []
  \\ res_tac \\ fs []
QED

Theorem v_rel_to_list_byte2[local]:
    simple_val_rel vr ==>
    !y x.
      vr x y ==>
      !ns. (v_to_list x = SOME (MAP (Number ∘ $&) ns) ∧
            EVERY (λn. n < 256) ns) <=>
           (v_to_list y = SOME (MAP (Number ∘ $&) ns) ∧
            EVERY (λn. n < 256) ns)
Proof
  metis_tac [v_rel_to_list_byte1]
QED

Theorem v_to_list_SOME[local]:
    simple_val_rel vr ==>
    !y ys x.
      vr x y /\ v_to_list y = SOME ys ==>
      ∃xs. LIST_REL vr xs ys ∧ v_to_list x = SOME xs
Proof
  strip_tac \\ fs [simple_val_rel_def]
  \\ ho_match_mp_tac v_to_list_ind \\ rw []
  \\ fs [v_to_list_def] \\ rveq \\ fs []
  \\ fs [case_eq_thms] \\ rveq \\ fs []
  \\ res_tac \\ fs []
QED

Theorem v_to_list_NONE[local]:
    simple_val_rel vr ==>
    !y x. vr x y /\ v_to_list y = NONE ==>
          v_to_list x = NONE
Proof
  strip_tac \\ fs [simple_val_rel_def]
  \\ ho_match_mp_tac v_to_list_ind \\ rw []
  \\ fs [v_to_list_def] \\ res_tac
  \\ imp_res_tac isClos_IMP_v_to_list_NONE \\ fs []
  \\ rw [] \\ fs [case_eq_thms]
QED

Theorem v_rel_do_cmp[local]:
    simple_val_rel vr ==>
    (!y1 y2 x1 x2.
      vr x1 y1 /\ vr x2 y2 ==>
      do_cmp x1 x2 = do_cmp y1 y2) /\
    (!y1 y2 x1 x2.
      LIST_REL vr x1 y1 /\ LIST_REL vr x2 y2 ==>
      do_cmp_list x1 x2 = do_cmp_list y1 y2)
Proof
  strip_tac \\ fs [simple_val_rel_def]
  \\ ho_match_mp_tac do_cmp_ind \\ rw []
  >~ [`do_cmp_list [] _`] >- simp [do_cmp_def]
  >~ [`do_cmp_list _ []`] >- simp [do_cmp_def]
  >~ [`do_cmp_list (_::_) (_::_)`] >- (
    once_rewrite_tac [do_cmp_def] \\ fs []
    \\ Cases_on `do_cmp y1 y2` \\ fs []
    \\ rpt (IF_CASES_TAC \\ gvs []) \\ fs [])
  \\ Cases_on `y1` \\ fs [] \\ rfs [] \\ rveq \\ fs []
  \\ Cases_on `y2` \\ rfs [do_cmp_def]
  \\ res_tac \\ fs [isClos_cases]
  \\ imp_res_tac LIST_REL_LENGTH \\ fs []
  \\ full_simp_tac bool_ss [NULL_LENGTH]
QED

Theorem simple_state_rel_FLOOKUP_refs_IMP:
   simple_state_rel vr sr /\ sr s t /\
    FLOOKUP t.refs p = x ==>
    case x of
    | NONE => FLOOKUP s.refs p = NONE
    | SOME (ByteArray bs) => FLOOKUP s.refs p = SOME (ByteArray bs)
    | SOME (ValueArray vs) =>
        ?xs. FLOOKUP s.refs p = SOME (ValueArray xs) /\ LIST_REL vr xs vs
    | SOME (Thunk m w) =>
        ?v. FLOOKUP s.refs p = SOME (Thunk m v) /\ vr v w
Proof
  fs [simple_state_rel_def] \\ Cases_on `x` \\ rw []
  \\ res_tac \\ fs [] \\ rename1 `_ = SOME yy` \\ Cases_on `yy` \\ fs []
QED

Theorem refs_ffi_lemma[local]:
    ((s:('c,'ffi) closSem$state) with <|refs := refs'; ffi := ffi'|>) =
    ((s with refs := refs') with ffi := ffi')
Proof
  fs []
QED

Theorem simple_val_rel_list:
   !x x1 xs vr.
     simple_val_rel vr /\
     vr x x1 /\
     v_to_list x1 = SOME xs
     ==>
     ?xs1.
     vr (list_to_v xs1) (list_to_v xs) /\
     v_to_list x = SOME xs1
Proof
   recInduct v_to_list_ind \\ rw []
   \\ fs [v_to_list_def, list_to_v_def]
   \\ rfs [simple_val_rel_alt] \\ rw [] \\ rfs []
   \\ Cases_on `x1` \\ fs [] \\ rfs [] \\ rw []
   \\ fs [v_to_list_def, list_to_v_def] \\ rw []
   \\ fs [v_to_list_def, list_to_v_def] \\ rw []
   \\ fs [case_eq_thms] \\ rw []
   \\ Cases_on `y'` \\ fs [v_to_list_def] \\ rfs [] \\ fs [] \\ rw []
   \\ fs [list_to_v_def, PULL_EXISTS]
   \\ first_x_assum drule
   \\ rpt (disch_then drule \\ fs []) \\ rw []
   \\ metis_tac []
QED

Theorem simple_val_rel_APPEND:
   !xs1 ys1 xs2 ys2 vr.
   simple_val_rel vr /\
   vr (list_to_v xs1) (list_to_v xs2) /\
   vr (list_to_v ys1) (list_to_v ys2)
   ==>
   vr (list_to_v (xs1++ys1)) (list_to_v (xs2++ys2))
Proof
  Induct \\ rw []
  \\ rfs [simple_val_rel_alt]
  \\ fs [list_to_v_def]
  \\ Cases_on `xs2` \\ rfs [list_to_v_def]
  \\ first_x_assum drule
  \\ fs [PULL_EXISTS]
  \\ metis_tac []
QED

Theorem vr_list_NONE:
   !x x1 vr.
   simple_val_rel vr /\
   vr x x1 /\
   v_to_list x1 = NONE ==>
   v_to_list x = NONE
Proof
  recInduct v_to_list_ind \\ rw []
  \\ Cases_on `x1` \\ rfs [simple_val_rel_alt]
  \\ fs [v_to_list_def] \\ rw [] \\ fs [v_to_list_def, case_eq_thms]
  \\ TRY (first_x_assum drule)
  \\ rpt (disch_then drule \\ fs [])
  \\ rw [] \\ metis_tac [isClos_def]
QED

Theorem vr_list_to_v:
  !xs vys.
  simple_val_rel vr ==>
  vr vys (list_to_v xs) = (?ys. vys = (list_to_v ys) /\ LIST_REL vr ys xs)
Proof
  Induct >> rw[list_to_v_def]
  >- fs[simple_val_rel_alt]
  >- (fs[] >> rfs[simple_val_rel_alt] >>
 fs[PULL_EXISTS,list_to_v_def])
QED

(*TODO move to semanticPrimitivesProps*)
Theorem result_rel_Rval2[local,simp]:
 result_rel R1 R2 r (Rval v) = ∃v'. (r = Rval v') ∧ R1 v' v
Proof
 Cases_on `r` >> srw_tac[][]
QED

(*TODO upstream to HOL*)
Theorem PAIR_REL_SIMP[local,simp]:
  (((R1 ### R2) n (c,d)) <=> (?x y. n = (x,y) /\ R1 x c /\ R2 y d)) /\
  (((R1 ### R2) (a,b) m) <=> (?x y. m = (x,y) /\ R1 a x /\ R2 b y))
Proof
  Cases_on `n` >> Cases_on `m` >>
  simp[PAIR_REL_THM]
QED

(*TODO remove once its in Typebase and automatically
 simp*)
fun case_constant typ =
  prove_case_const_thm {case_def = TypeBase.case_def_of typ,
  nchotomy = TypeBase.nchotomy_of typ};
Theorem v_case_const[local,simp] = case_constant ``:closSem$v``
Theorem option_case_const[local,simp] = case_constant ``:'a option``
Theorem list_case_const[local,simp] = case_constant ``:'a list``

Theorem LIST_REL_REFL_EVERY:
  ! l.
  LIST_REL R l l <=> EVERY (\x. R x x) l
Proof
  Induct >> fs[]
QED

Theorem POS_INT_EQ_NUM:
  0 ≤ (i:int) <=> ∃n. i = &n
Proof
  Cases_on `i` >> fs[]
QED

Theorem simple_val_rel_Boolv:
  simple_val_rel vr ⇒
  (vr (Boolv b) v1 ⇒ v1 = Boolv b) ∧
  (vr v1 (Boolv b) ⇒ v1 = Boolv b)
Proof
  Cases_on ‘b’
  \\ rw [simple_val_rel_def,Boolv_def]
  \\ Cases_on ‘v1’ \\ rfs []
  \\ res_tac \\ gvs [isClos_def]
QED

val _ = print "The following proof is slow due to Rerr cases.\n";
Theorem simple_val_rel_smallnum_witness:
  simple_val_rel vr /\ simple_state_rel vr sr /\ sr s t /\ vr x y ==>
  smallnum_witness_length s.refs x = smallnum_witness_length t.refs y
Proof
  rpt strip_tac
  \\ Cases_on `y`
  \\ gvs [simple_val_rel_def, smallnum_witness_length_def]
  >~ [`FLOOKUP`] >- (
    qmatch_goalsub_rename_tac `FLOOKUP t.refs ptr`
    \\ namedCases_on `FLOOKUP t.refs ptr` ["", "entry"]
    >- (drule_all simple_state_rel_FLOOKUP_refs_IMP \\ simp [])
    \\ Cases_on `entry`
    \\ drule_all simple_state_rel_FLOOKUP_refs_IMP
    \\ simp []
    \\ strip_tac
    \\ imp_res_tac LIST_REL_LENGTH
    \\ gvs [])
  \\ imp_res_tac LIST_REL_LENGTH
  \\ res_tac
  \\ gvs [isClos_cases, smallnum_witness_length_def]
QED

Theorem simple_val_rel_do_app_rev:
    simple_val_rel vr /\ simple_state_rel vr sr ==>
    sr s (t:('c,'ffi) closSem$state) /\ LIST_REL vr xs ys ==>
    case do_app opp ys t of
    | Rerr err2 => (?err1. do_app opp xs s = Rerr err1 /\
                           exc_rel (raised_rel vr) err1 err2)
    | Rval (y,t1) => ?x s1. vr x y /\ sr s1 t1 /\
                            do_app opp xs s = Rval (x,s1)
Proof
  qsuff_tac `
    simple_val_rel vr /\ simple_state_rel vr sr ==>
    sr s (t:('c,'ffi) closSem$state) /\ LIST_REL vr xs ys ==>
    result_rel (vr ### sr) (raised_rel vr) (do_app opp xs s) (do_app opp ys t)`
  THEN1 (
     rw[] >> Cases_on `do_app opp ys t` >> fs[] >>
     rename1 `(_ ### _) a' a` >>
     Cases_on `a` >> Cases_on `a'` >>
     fs[])
  \\ `?this_is_case. this_is_case opp` by (qexists_tac `K T` \\ fs [])
  \\ Cases_on `?b. opp = MemOp (CopyWord b)`
  >- suspend "CopyWord"
  \\ Cases_on `∃test. opp = BlockOp (BoolTest test)`
  >- suspend "BoolTest"
  \\ Cases_on `∃test. opp = BlockOp BoolNot`
  >- suspend "BoolNot"
  \\ Cases_on `∃test. opp = WordOp (WordTest W8 test)`
  >- suspend "WordTest"
  \\ Cases_on `opp = MemOp XorByte`
  >- suspend "XorByte"
  \\ Cases_on `opp = BlockOp ListAppend`
  >- suspend "ListAppend"
  \\ Cases_on `?i. opp = IntOp i`
  >- suspend "IntOp"
  \\ Cases_on `?i. opp = ThunkOp i`
  >- suspend "Thunk"
  \\ Cases_on `?w. opp = WordOp w`
  >- suspend "WordOp"
  \\ Cases_on `(?n. opp = Label n) \/ opp = Install`
  >- suspend "Install"
  \\ Cases_on `(?b. opp = BlockOp b ∧ (
      b = LengthBlock \/ (?n. b = Cons n) \/ (?c. b = Build c) \/
      b = BoundsCheckBlock \/ (?i. b = EqualConst i) \/ (?n. b = TagEq n) \/
      (?n. b = LenEq n) \/ (?n n1. b = TagLenEq n n1))) \/
    (?m. opp = MemOp m ∧ (m = ConfigGC \/ m = LengthByteVec \/ m = ConcatByteVec))`
  >- suspend "Build"
  \\ Cases_on `∃c. opp = BlockOp (Constant c)`
  >- suspend "Constant"
  \\ Cases_on `
      (?m. opp = MemOp m ∧ (
        m = Length \/ (?b. m = BoundsCheckByte b) \/
        m = BoundsCheckArray \/ m = BoundsCheckBit \/ m = LengthByte \/
        m = DerefByteVec \/ m = DerefByte \/ m = DerefBit \/ m = El \/
        (∃neq. m = ScanByte neq) \/
        ∃test. m = StringCmp test)) \/
      (?g. opp = GlobOp g ∧ (g = GlobalsPtr \/ g = SetGlobalsPtr)) \/
      (?n. opp = BlockOp (ElemAt n))`
  >- suspend "Lookup"
  \\ Cases_on `?n. opp = BlockOp (ConsExtend n)`
  >- suspend "ConsExtend"
  \\ Cases_on `opp = MemOp ToListByte`
  >- suspend "ToListByte"
  \\ Cases_on `opp = MemOp FromListByte`
  >- suspend "FromListByte"
  \\ Cases_on `?b. opp = BlockOp (FromList b)`
  >- suspend "FromList"
  \\ Cases_on `?n. opp = GlobOp (Global n)`
  >- suspend "Global"
  \\ Cases_on `opp = BlockOp PolyCompare`
  >- suspend "PolyCompare"
  \\ Cases_on `opp = BlockOp Equal`
  >- suspend "Equal"
  \\ Cases_on `opp = BlockOp PtrEqual`
  >- suspend "PtrEqual"
  \\ Cases_on `?n. opp = GlobOp (SetGlobal n)`
  >- suspend "SetGlobal"
  \\ Cases_on `opp = GlobOp AllocGlobal`
  >- suspend "AllocGlobal"
  \\ Cases_on `?m. opp = MemOp m ∧ (m = RefArray \/ m = Ref \/ (?b. m = RefByte b))`
  >- suspend "Allocate"
  \\ Cases_on `opp = MemOp UpdateBit`
  >- suspend "UpdateBit"
  \\ Cases_on `?m. opp = MemOp m ∧ (m = UpdateByte \/ m = Update) \/ ?n. opp = FFI n`
  >- suspend "Update"
  \\ Cases_on `?b. opp = MemOp (CopyByte b)`
  >- suspend "CopyByte"
  (* MutCons/UpdateCons/FinaliseCons: vacuous, closSem$do_app is Error *)
  \\ Cases_on `?tg i. opp = MemOp (MutCons tg i)` THEN1 (gvs [do_app_def])
  \\ Cases_on `opp = MemOp UpdateCons` THEN1 (gvs [do_app_def])
  \\ Cases_on `opp = MemOp FinaliseCons` THEN1 (gvs [do_app_def])
  \\ Cases_on `opp` \\ fs []
  >~ [`this_is_case (BlockOp block_op)`]
  >- (Cases_on `block_op` \\ fs [])
  >~ [`this_is_case (GlobOp glob_op)`]
  >- (Cases_on `glob_op` \\ fs [])
  \\ rename1 `this_is_case (MemOp mem_op)`
  \\ Cases_on `mem_op` \\ fs []
QED

Resume simple_val_rel_do_app_rev[BoolTest]:
  gvs [do_app_def] \\ rw []
  \\ rename [‘LIST_REL _ xs ys’] \\ Cases_on ‘xs’ \\ gvs []
  \\ rename [‘LIST_REL _ xs ys’] \\ Cases_on ‘xs’ \\ gvs []
  \\ rename [‘LIST_REL _ xs ys’] \\ Cases_on ‘xs’ \\ gvs []
  \\ drule simple_val_rel_Boolv
  \\ strip_tac
  \\ rpt (IF_CASES_TAC \\ gvs [] \\ res_tac)
  \\ gvs []
  \\ gvs [simple_val_rel_def,Boolv_def]
QED

Resume simple_val_rel_do_app_rev[BoolNot]:
  gvs [do_app_def] \\ rw []
  \\ gvs [simple_val_rel_def,Boolv_def]
  \\ rename [‘LIST_REL _ xs ys’] \\ Cases_on ‘xs’ \\ gvs []
  \\ rename [‘LIST_REL _ xs ys’] \\ Cases_on ‘xs’ \\ gvs []
  \\ rw []
  \\ gvs [backend_commonTheory.true_tag_def,
          backend_commonTheory.false_tag_def] \\ rfs []
  \\ rename1 `vr (Block _ []) target_value`
  \\ Cases_on `target_value` \\ gvs [] \\ res_tac \\ fs [isClos_def]
QED

Resume simple_val_rel_do_app_rev[WordTest]:
  gvs []
  \\ rename1 `this_is_case (WordOp (WordTest W8 comparison))`
  \\ Cases_on `do_app (WordOp (WordTest W8 comparison)) xs s`
  \\ gvs [oneline do_app_def,oneline do_word_app_def,AllCaseEqs()]
  \\ rw [PULL_EXISTS]
  \\ gvs [simple_val_rel_def]
  \\ qmatch_goalsub_rename_tac `first_value = Number _`
  \\ Cases_on `first_value` \\ res_tac \\ gvs [isClos_def]
  \\ qmatch_goalsub_rename_tac `second_value = Number _`
  \\ Cases_on `second_value` \\ res_tac \\ gvs [isClos_def]
  \\ gvs [Boolv_def]
QED

Resume simple_val_rel_do_app_rev[XorByte]:
  Cases_on `do_app opp ys t` \\ fs [] \\ rveq \\ pop_assum mp_tac
  \\ rw[Once do_app_def,AllCaseEqs(),PULL_EXISTS]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ fs[] \\ rveq \\ simp[do_app_def]
  \\ res_tac \\ fs [isClos_cases]
  \\ drule (GEN_ALL simple_state_rel_FLOOKUP_refs_IMP)
  \\ disch_then drule
  \\ disch_then imp_res_tac \\ fs []
  \\ match_mp_tac (GEN_ALL simple_state_rel_update_bytes)
  \\ asm_exists_tac \\ fs [LIST_REL_REPLICATE_same]
QED

Resume simple_val_rel_do_app_rev[ListAppend]:
  Cases_on `do_app opp ys t` \\ fs[] \\ rveq \\ pop_assum mp_tac
  \\ rw [Once do_app_def, AllCaseEqs(), PULL_EXISTS]
  \\ drule_then assume_tac vr_list_to_v
  \\ simp[do_app_def]
  \\ map_every (drule_then (assume_tac))
      [v_to_list_SOME,v_to_list_NONE]
  \\ res_tac >> fs[]
  \\ irule LIST_REL_APPEND_suff
  \\ fs[]
QED

Resume simple_val_rel_do_app_rev[IntOp]:
  Cases_on `?smallop i j witness.
    opp = IntOp (Smallnum smallop) /\ ys = [Number i; Number j; witness]`
  >- (
    gvs []
    \\ rpt strip_tac
    \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
    \\ gvs []
    \\ imp_res_tac simple_val_rel_smallnum_witness
    \\ simp [do_app_def]
    \\ rpt TOP_CASE_TAC
    \\ fs [])
  \\ Cases_on `do_app opp ys t` \\ fs[] \\ rveq \\ pop_assum mp_tac
  \\ rw [Once do_app_def, AllCaseEqs(), PULL_EXISTS]
  \\ fs[] \\ rveq \\ simp[do_app_def]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ qpat_x_assum `do_int_app _ _ = _` mp_tac
  \\ rw [Once $oneline  do_int_app_def, AllCaseEqs(), PULL_EXISTS]
  \\ fs[] \\ rveq \\ simp[oneline do_int_app_def]
  \\ res_tac >> fs[isClos_cases]
QED

Resume simple_val_rel_do_app_rev[WordOp]:
  Cases_on `do_app opp ys t` \\ fs[] \\ rveq \\ pop_assum mp_tac
  \\ rw [Once do_app_def, AllCaseEqs(), PULL_EXISTS]
  \\ fs[] \\ rveq \\ simp[do_app_def]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ qpat_x_assum `do_word_app _ _ = _` mp_tac
  \\ rw [Once $oneline  do_word_app_def, AllCaseEqs(), PULL_EXISTS]
  \\ fs[] \\ rveq \\ simp[oneline do_word_app_def]
  \\ res_tac >> fs[isClos_cases,Boolv_def]
QED

Resume simple_val_rel_do_app_rev[Install]:
  Cases_on `do_app opp ys t` \\ fs[] \\ rveq \\ pop_assum mp_tac
  \\ rw [Once do_app_def, AllCaseEqs(), PULL_EXISTS]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ fs[] \\ rveq \\ simp[do_app_def]
  \\ res_tac >> fs[isClos_cases]
QED

Resume simple_val_rel_do_app_rev[Build]:
  Cases_on `do_app opp ys t` \\ fs[] \\ rveq \\ pop_assum mp_tac
  \\ rw [Once do_app_def, AllCaseEqs(), PULL_EXISTS]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ fs[] \\ rveq \\ simp[do_app_def]
  \\ imp_res_tac LIST_REL_LENGTH \\ fs []
  \\ drule_then assume_tac  v_rel_to_list_ByteVector
  \\ res_tac >> fs[isClos_cases]
QED

Resume simple_val_rel_do_app_rev[Constant]:
  Cases_on `do_app opp ys t` \\ fs [] \\ rveq \\ pop_assum mp_tac
  \\ rw [Once do_app_def, AllCaseEqs(), PULL_EXISTS]
  \\ simp[do_app_def]
  \\ rename1 `vr (make_const constant) _`
  \\ qid_spec_tac `constant`
  \\ recInduct closLangTheory.const_induction
  \\ fs [make_const_def,simple_val_rel_def,LIST_REL_REFL_EVERY]
  \\ fs[EVERY_MAP,EVERY_MEM]
QED

Resume simple_val_rel_do_app_rev[Lookup]:
  Cases_on `do_app opp ys t` \\ fs [] \\ rveq \\ pop_assum mp_tac
  \\ rw[Once do_app_def,AllCaseEqs(),PULL_EXISTS]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ fs[] \\ rveq \\ simp[do_app_def]
  \\ drule (GEN_ALL simple_state_rel_FLOOKUP_refs_IMP)
  \\ disch_then drule \\ disch_then imp_res_tac \\ fs []
  \\ imp_res_tac LIST_REL_LENGTH \\ fs []
  \\ fs [LIST_REL_EL_EQN,POS_INT_EQ_NUM]
  \\ rfs[]
  \\ res_tac \\ fs[isClos_cases]
QED

Resume simple_val_rel_do_app_rev[ConsExtend]:
  Cases_on `do_app opp ys t` \\ fs [] \\ rveq \\ pop_assum mp_tac
  \\ rw[Once do_app_def,AllCaseEqs(),PULL_EXISTS]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ fs[] \\ rveq \\ simp[do_app_def]
  \\ imp_res_tac LIST_REL_LENGTH \\ fs []
  \\ res_tac >> fs[isClos_cases]
  \\ match_mp_tac EVERY2_APPEND_suff \\ fs[]
  \\ match_mp_tac EVERY2_TAKE \\ fs []
  \\ match_mp_tac EVERY2_DROP \\ fs []
QED

Resume simple_val_rel_do_app_rev[ToListByte]:
  Cases_on `do_app opp ys t` \\ fs [] \\ rveq \\ pop_assum mp_tac
  \\ rw[Once do_app_def,AllCaseEqs(),PULL_EXISTS]
  \\ drule_then assume_tac vr_list_to_v
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ fs[] \\ rveq \\ simp[do_app_def]
  \\ fs[LIST_REL_REFL_EVERY,EVERY_MAP]
  \\ res_tac \\ fs[isClos_cases]
QED

Resume simple_val_rel_do_app_rev[FromListByte]:
  Cases_on `do_app opp ys t` \\ fs [] \\ rveq \\ pop_assum mp_tac
  \\ rw[Once do_app_def,AllCaseEqs(),PULL_EXISTS]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ fs[] \\ rveq \\ simp[do_app_def]
  \\ drule_then assume_tac v_rel_to_list_byte2
  \\ res_tac \\ fs[]
QED

Resume simple_val_rel_do_app_rev[FromList]:
  Cases_on `do_app opp ys t` \\ fs [] \\ rveq \\ pop_assum mp_tac
  \\ rw[Once do_app_def,AllCaseEqs(),PULL_EXISTS]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ fs[] \\ rveq \\ simp[do_app_def]
  \\ map_every (drule_then assume_tac) [v_to_list_SOME,v_to_list_NONE]
  \\ res_tac >> fs[]
QED

Resume simple_val_rel_do_app_rev[Global]:
  Cases_on `do_app opp ys t` \\ fs [] \\ rveq \\ pop_assum mp_tac
  \\ rw[Once do_app_def,AllCaseEqs(),PULL_EXISTS]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ fs[] \\ rveq \\ simp[do_app_def]
  \\ drule_then assume_tac (GEN_ALL simple_state_rel_get_global)
  \\ res_tac \\ fs[isClos_cases]
QED

Resume simple_val_rel_do_app_rev[PolyCompare]:
  Cases_on `do_app opp ys t` \\ fs [] \\ rveq \\ pop_assum mp_tac
  \\ rw[Once do_app_def,AllCaseEqs(),PULL_EXISTS]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ fs[] \\ rveq \\ simp[do_app_def]
  \\ imp_res_tac v_rel_do_cmp \\ fs []
QED

Resume simple_val_rel_do_app_rev[Equal]:
  Cases_on `do_app opp ys t` \\ fs [] \\ rveq \\ pop_assum mp_tac
  \\ rw[Once do_app_def,AllCaseEqs(),PULL_EXISTS]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ fs[] \\ rveq \\ simp[do_app_def]
  \\ imp_res_tac v_rel_do_cmp \\ fs []
QED

Resume simple_val_rel_do_app_rev[PtrEqual]:
  Cases_on `do_app opp ys t` \\ fs [] \\ rveq \\ pop_assum mp_tac
  \\ rw[Once do_app_def,AllCaseEqs(),PULL_EXISTS]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ fs[] \\ rveq \\ simp[do_app_def]
  \\ imp_res_tac v_rel_do_cmp \\ fs []
  \\ `s.ptr_eq_oracle = t.ptr_eq_oracle` by fs [simple_state_rel_def]
  \\ drule simple_val_rel_Boolv \\ strip_tac \\ fs []
  \\ fs [simple_state_rel_def]
QED

Resume simple_val_rel_do_app_rev[SetGlobal]:
  Cases_on `do_app opp ys t` \\ fs [] \\ rveq \\ pop_assum mp_tac
  \\ rw[Once do_app_def,AllCaseEqs(),PULL_EXISTS]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ fs[] \\ rveq \\ simp[do_app_def]
  \\ drule_then assume_tac (GEN_ALL simple_state_rel_get_global)
  \\ res_tac \\ fs[isClos_cases]
  \\ match_mp_tac simple_state_rel_update_globals \\ fs []
  \\ match_mp_tac EVERY2_LUPDATE_same \\ fs[]
  \\ fs [simple_state_rel_def]
QED

Resume simple_val_rel_do_app_rev[AllocGlobal]:
  Cases_on `do_app opp ys t` \\ fs [] \\ rveq \\ pop_assum mp_tac
  \\ rw[Once do_app_def,AllCaseEqs(),PULL_EXISTS]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ fs[] \\ rveq \\ simp[do_app_def]
  >- (
    match_mp_tac simple_state_rel_update_globals \\ fs []
    \\ irule LIST_REL_APPEND_suff \\ fs []
    \\ fs[LIST_REL_REPLICATE_same]
    \\ fs[simple_state_rel_def])
  \\ rename1 `v_CASE source_value _ _ _ _ _ _ _ = Rerr _`
  \\ res_tac \\ Cases_on `source_value` \\ fs [isClos_def]
QED

Resume simple_val_rel_do_app_rev[Allocate]:
  Cases_on `do_app opp ys t` \\ fs [] \\ rveq \\ pop_assum mp_tac
  \\ rw[Once do_app_def,AllCaseEqs(),PULL_EXISTS]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ fs[] \\ rveq \\ simp[do_app_def]
  \\ res_tac \\ fs[isClos_cases]
  >~[`w2n`]
  >- (IF_CASES_TAC >> gvs[])
  \\ `FDOM s.refs = FDOM t.refs` by fs [simple_state_rel_def] \\ fs []
  >~ [`ByteArray _`] >- (
    match_mp_tac (GEN_ALL simple_state_rel_update_bytes)
    \\ asm_exists_tac \\ fs [])
  \\ match_mp_tac (GEN_ALL simple_state_rel_update_values)
  \\ asm_exists_tac \\ fs [LIST_REL_REPLICATE_same]
QED

Resume simple_val_rel_do_app_rev[UpdateBit]:
  Cases_on `do_app opp ys t` \\ fs [] \\ rveq \\ pop_assum mp_tac
  \\ rw[Once do_app_def,AllCaseEqs(),PULL_EXISTS]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ fs[] \\ rveq
  \\ imp_res_tac simple_val_rel_Boolv \\ gvs []
  \\ simp[do_app_def]
  \\ res_tac \\ fs [isClos_cases]
  \\ drule (GEN_ALL simple_state_rel_FLOOKUP_refs_IMP)
  \\ strip_tac >> res_tac \\ fs[]
  \\ full_simp_tac(bool_ss)[GSYM state_fupdcanon]
  >~ [`Rerr (Rabort Rtype_error)`] >- (
    rw [] \\ gvs [] \\ imp_res_tac simple_val_rel_Boolv \\ gvs [])
  \\ match_mp_tac (GEN_ALL simple_state_rel_update_bytes)
  \\ asm_exists_tac \\ fs []
QED

Resume simple_val_rel_do_app_rev[Update]:
  Cases_on `do_app opp ys t` \\ fs [] \\ rveq \\ pop_assum mp_tac
  \\ rw[Once do_app_def,AllCaseEqs(),PULL_EXISTS]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ fs[] \\ rveq \\ simp[do_app_def]
  \\ res_tac \\ fs [isClos_cases]
  \\ drule (GEN_ALL simple_state_rel_FLOOKUP_refs_IMP)
  \\ strip_tac >> res_tac \\ fs[]
  \\ imp_res_tac LIST_REL_LENGTH \\ fs []
  \\ `s.ffi = t.ffi` by fs [simple_state_rel_def] \\ fs []
  >~ [`w2n`]
  >- (IF_CASES_TAC >> gvs[])
  \\ full_simp_tac(bool_ss)[GSYM state_fupdcanon]
  >~ [`this_is_case (FFI _)`]
  >- (
    match_mp_tac (GEN_ALL simple_state_rel_update_ffi)
    \\ asm_exists_tac \\ fs []
    \\ match_mp_tac (GEN_ALL simple_state_rel_update_bytes)
    \\ asm_exists_tac \\ fs [])
  >~ [`this_is_case (MemOp UpdateByte)`]
  >- (
    match_mp_tac (GEN_ALL simple_state_rel_update_bytes)
    \\ asm_exists_tac \\ fs [])
  \\ match_mp_tac (GEN_ALL simple_state_rel_update_values)
  \\ asm_exists_tac \\ fs []
  \\ match_mp_tac EVERY2_LUPDATE_same \\ fs []
QED

Resume simple_val_rel_do_app_rev[CopyByte]:
  Cases_on `do_app opp ys t` \\ fs [] \\ rveq \\ pop_assum mp_tac
  \\ rw[Once do_app_def,AllCaseEqs(),PULL_EXISTS]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ fs[] \\ rveq \\ simp[do_app_def]
  \\ res_tac \\ fs [isClos_cases]
  \\ drule (GEN_ALL simple_state_rel_FLOOKUP_refs_IMP)
  \\ disch_then drule
  \\ disch_then imp_res_tac \\ fs []
  \\ match_mp_tac (GEN_ALL simple_state_rel_update_bytes)
  \\ asm_exists_tac \\ fs []
QED

Resume simple_val_rel_do_app_rev[Thunk]:
  Cases_on `do_app opp ys t` \\ fs[] \\ rveq \\ pop_assum mp_tac
  \\ simp [do_app_def]
  \\ ntac 2 (TOP_CASE_TAC \\ gvs [])
  >>~ [`AllocThunk m`]
  >- (
    ntac 2 (TOP_CASE_TAC \\ gvs [])
    \\ rpt (strip_tac \\ gvs [])
    \\ rename1 `vr source_value target_value`
    \\ IF_CASES_TAC \\ gvs []
    >- (
      gvs [bad_thunk_update_def, oneline dest_thunk_def, AllCaseEqs()]
      \\ Cases_on `source_value` \\ gvs [simple_val_rel_def]
      \\ res_tac \\ gvs []
      \\ drule_all simple_state_rel_FLOOKUP_refs_IMP \\ gvs []
      \\ metis_tac [])
    \\ gvs [simple_val_rel_def]
    \\ `FDOM s.refs = FDOM t.refs` by fs [simple_state_rel_def] \\ gvs []
    \\ match_mp_tac (GEN_ALL simple_state_rel_update_thunks)
    \\ asm_exists_tac \\ fs [])
  >- (
    TOP_CASE_TAC \\ gvs []
    >- (
      IF_CASES_TAC \\ gvs []
      \\ rpt (strip_tac \\ gvs [])
      \\ IF_CASES_TAC \\ gvs []
      \\ gvs [bad_thunk_update_def, oneline dest_thunk_def, AllCaseEqs()]
      \\ rename1 `vr _ target_value`
      \\ Cases_on `target_value` \\ gvs [simple_val_rel_def]
      \\ rename1 `FLOOKUP s.refs pointer = SOME _`
      \\ Cases_on `FLOOKUP t.refs pointer` \\ gvs []
      \\ drule_all simple_state_rel_FLOOKUP_refs_IMP \\ gvs []
      \\ TOP_CASE_TAC \\ gvs [])
    \\ rpt (strip_tac \\ gvs []))
  >>~ [`UpdateThunk m`]
  >- (
    ntac 8 (TOP_CASE_TAC \\ gvs [])
    \\ rpt (strip_tac \\ gvs [])
    \\ rename1 `vr source_ref (RefPtr F pointer)`
    \\ `source_ref = RefPtr F pointer` by gvs [simple_val_rel_def] \\ gvs []
    \\ qmatch_goalsub_rename_tac `bad_thunk_update _ source_value s.refs`
    \\ IF_CASES_TAC \\ gvs []
    >- (
      gvs [bad_thunk_update_def, oneline dest_thunk_def, AllCaseEqs()]
      \\ Cases_on `source_value` \\ gvs [simple_val_rel_def]
      \\ res_tac \\ gvs []
      \\ imp_res_tac simple_state_rel_FLOOKUP_refs_IMP \\ gvs []
      \\ metis_tac [])
    \\ drule_all_then assume_tac simple_state_rel_FLOOKUP_refs_IMP \\ gvs []
    \\ conj_tac >- gvs [Unit_def, simple_val_rel_def]
    \\ `FDOM s.refs = FDOM t.refs` by fs [simple_state_rel_def] \\ gvs []
    \\ match_mp_tac (GEN_ALL simple_state_rel_update_thunks)
    \\ asm_exists_tac \\ fs [])
  >- (
    TOP_CASE_TAC \\ gvs []
    >- (rpt (strip_tac \\ gvs []))
    \\ rpt (strip_tac \\ gvs [])
    \\ TOP_CASE_TAC \\ gvs []
    \\ rename1 `v_CASE target_ref _ _ _ _ _ _ _ = Rerr _`
    \\ Cases_on `target_ref` \\ gvs [simple_val_rel_def]
    >- (
      ntac 2 (TOP_CASE_TAC \\ gvs [])
      \\ IF_CASES_TAC \\ gvs []
      >- (gvs [bad_thunk_update_def, oneline dest_thunk_def, AllCaseEqs()])
      \\ qmatch_goalsub_rename_tac `FLOOKUP s.refs pointer`
      \\ qmatch_asmsub_rename_tac `bad_thunk_update _ target_value t.refs`
      \\ namedCases_on `FLOOKUP t.refs pointer` ["", "target_cell"] \\ gvs []
      \\ drule_all_then assume_tac simple_state_rel_FLOOKUP_refs_IMP \\ gvs []
      \\ Cases_on `target_cell` \\ gvs []
      \\ TOP_CASE_TAC \\ gvs []
      \\ gvs [bad_thunk_update_def, oneline dest_thunk_def, AllCaseEqs()]
      \\ Cases_on `target_value` \\ gvs []
      \\ rename1 `∀cell. FLOOKUP t.refs value_pointer ≠ SOME cell ∨
          (∀vs. cell ≠ ValueArray vs) ∧ ∀bs. cell ≠ ByteArray bs`
      \\ Cases_on `FLOOKUP t.refs value_pointer` \\ gvs []
      \\ drule_all simple_state_rel_FLOOKUP_refs_IMP \\ gvs []
      \\ TOP_CASE_TAC \\ gvs [])
    >- (res_tac \\ gvs [])
    >- (res_tac \\ gvs []))
QED

Resume simple_val_rel_do_app_rev[CopyWord]:
  Cases_on `do_app opp ys t`
  \\ fs [] \\ rveq \\ pop_assum mp_tac
  \\ rw [Once do_app_def, AllCaseEqs(), PULL_EXISTS]
  \\ drule_then strip_assume_tac $ iffLR simple_val_rel_alt
  \\ fs [] \\ rveq \\ simp [do_app_def]
  \\ res_tac \\ fs [isClos_cases]
  \\ drule (GEN_ALL simple_state_rel_FLOOKUP_refs_IMP)
  \\ disch_then drule
  \\ disch_then imp_res_tac
  \\ fs []
  \\ imp_res_tac LIST_REL_LENGTH
  \\ fs [semanticPrimitivesTheory.copy_array_def]
  \\ gvs [AllCaseEqs(), LIST_REL_TAKE, LIST_REL_DROP]
  \\ match_mp_tac (GEN_ALL simple_state_rel_update_values)
  \\ asm_exists_tac
  \\ fs [LIST_REL_APPEND_suff, LIST_REL_TAKE, LIST_REL_DROP]
QED

Finalise simple_val_rel_do_app_rev;

Theorem simple_val_rel_do_app:
   simple_val_rel vr /\ simple_state_rel vr sr ==>
    sr s (t:('c,'ffi) closSem$state) /\ LIST_REL vr xs ys ==>
    case do_app opp xs s of
    | Rerr err1 => (?err2. do_app opp ys t = Rerr err2 /\
                           exc_rel (raised_rel vr) err1 err2)
    | Rval (x,s1) => ?y t1. vr x y /\ sr s1 t1 /\
                            do_app opp ys t = Rval (y,t1)
Proof
  rpt strip_tac
  \\ mp_tac simple_val_rel_do_app_rev \\ fs []
  \\ Cases_on `do_app opp xs s` \\ fs []
  \\ Cases_on `do_app opp ys t` \\ fs []
  \\ TRY (PairCases_on `a` \\ fs [])
  \\ TRY (PairCases_on `a'` \\ fs [])
QED

(* generic do_install compile proof *)
Definition simple_compile_state_rel_def:
  simple_compile_state_rel vr sr comp cr <=>
    simple_state_rel vr sr /\
    (! (s:('c, 'ffi) closSem$state) (t:('c, 'ffi) closSem$state).
        sr s t ==>
        t.clock = s.clock /\ s.compile = pure_cc comp t.compile /\
        t.compile_oracle = pure_co comp o s.compile_oracle /\
        (! n exps res p aux. SND (s.compile_oracle n) = (p, aux) ==>
            comp (p, aux) = (exps, res) ==>
            res = [] /\ LENGTH exps = LENGTH p /\ cr p exps) /\
        (!n. SND (SND (s.compile_oracle n)) = []) /\
        (! n. sr (s with <| clock := n; compile_oracle :=
                        shift_seq 1 s.compile_oracle; code := s.code |>)
             (t with <| clock := n; compile_oracle :=
                        shift_seq 1 t.compile_oracle; code := t.code |>)))
End

Theorem simple_val_rel_v_to_mlstring:
  simple_val_rel vr /\ vr x y ==> v_to_mlstring x = v_to_mlstring y
Proof
  strip_tac
  \\ Cases_on `y` \\ gvs [simple_val_rel_alt, v_to_mlstring_def]
  \\ res_tac
  \\ Cases_on `x` \\ gvs []
QED

Theorem simple_val_rel_Word64_left:
  simple_val_rel vr ==> !x w. vr (Word64 w) x = (x = Word64 w)
Proof
  strip_tac \\ Cases_on `x` \\ rfs [simple_val_rel_alt] \\ rw []
  \\ metis_tac [isClos_def]
QED

Theorem val_rel_to_words_lemma:
  simple_val_rel vr ==> (!xs ys. LIST_REL vr xs ys ==>
    !ns. (xs = MAP Word64 ns) = (ys = MAP Word64 ns))
Proof
  disch_tac \\ ho_match_mp_tac LIST_REL_ind
  \\ rw []
  \\ Cases_on `ns` \\ fs []
  \\ imp_res_tac simple_val_rel_Word64_left
  \\ eq_tac \\ rw [] \\ fs []
  \\ rfs [simple_val_rel_alt]
QED

Theorem simple_val_rel_v_to_words:
  !x y. simple_val_rel vr /\ vr x y ==> v_to_words x = v_to_words y
Proof
  rw [] \\ Cases_on `v_to_list y` \\ rw [v_to_words_def]
  \\ imp_res_tac v_to_list_NONE \\ fs []
  \\ imp_res_tac v_to_list_SOME
  \\ imp_res_tac val_rel_to_words_lemma
  \\ fs []
QED

fun first_term f tm = f (find_term (can f) tm);

fun TYPE_CASE_TAC nm (g as (_, tm)) =
  (* CASE_TAC restricted to a particular type. Works in the proof below,
     but needs more code from BasicProvers to be robust. *)
  let
    val ERR = mk_HOL_ERR "TYPE_CASE_TAC"
    fun m (_, x, _) = if fst (dest_type (type_of x)) = nm
        then x else raise ERR "TYPE_CASE_TAC" "no match"
    val t = first_term (m o TypeBase.dest_case) tm
  in CHANGED_TAC (Cases_on `^t`) end g;

Theorem simple_val_rel_do_install:
  !comp. simple_val_rel vr /\ simple_compile_state_rel vr sr comp cr ==>
    sr s (t:('c,'ffi) closSem$state) /\ LIST_REL vr xs ys ==>
    case do_install xs s of
      | (Rerr err1, s1) => ?err2 t1. do_install ys t = (Rerr err2, t1) /\
                            exc_rel (raised_rel vr) err1 err2 /\ sr s1 t1
      | (Rval exps1, s1) => ?exps2 t1. sr s1 t1 /\ (~ (exps1 = [])) /\
                               cr exps1 exps2 /\
                               do_install ys t = (Rval exps2, t1)
Proof
  fs [simple_compile_state_rel_def] \\ rw []
  \\ FIRST_X_ASSUM drule \\ rw []
  \\ qpat_assum `!n. v = []` (ASSUME_TAC o Q.SPEC `0`)
  \\ Cases_on `s.compile_oracle 0` \\ Cases_on `SND (s.compile_oracle 0)`
  \\ rfs [] \\ fs [] \\ rveq
  \\ simp [do_install_def]
  \\ fs [pure_co_def]
  \\ rpt (TYPE_CASE_TAC "list" \\ fs [])
  \\ imp_res_tac simple_val_rel_v_to_mlstring
  \\ imp_res_tac simple_val_rel_v_to_words
  \\ Cases_on `SND (s.compile_oracle 0)`
  \\ FIRST_X_ASSUM drule \\ rfs [] \\ rveq
  \\ rfs [pure_co_def, EVAL ``shift_seq k s 0``, pure_cc_def]
  \\ `s.ptr_eq_oracle = t.ptr_eq_oracle` by fs [simple_state_rel_def]
  \\ `!n. sr (s with <| ptr_eq_oracle := shift_seq 1 t.ptr_eq_oracle;
                        code := s.code;
                        compile_oracle := shift_seq 1 s.compile_oracle;
                        clock := n |>)
             (t with <| ptr_eq_oracle := shift_seq 1 t.ptr_eq_oracle;
                        code := t.code;
                        compile_oracle := shift_seq 1 ((I ## comp) o s.compile_oracle);
                        clock := n |>)`
       by (`!s1 t1 pe. sr s1 t1 ==>
              sr (s1 with ptr_eq_oracle := pe) (t1 with ptr_eq_oracle := pe)`
             by fs [simple_state_rel_def]
           \\ gen_tac
           \\ first_x_assum (qspecl_then
                [`s with <| clock := n;
                            compile_oracle := shift_seq 1 s.compile_oracle;
                            code := s.code |>`,
                 `t with <| clock := n;
                            compile_oracle := shift_seq 1 ((I ## comp) o s.compile_oracle);
                            code := t.code |>`,
                 `shift_seq 1 t.ptr_eq_oracle`] mp_tac)
           \\ impl_tac >- fs []
           \\ strip_tac \\ fs [])
  \\ EVERY_CASE_TAC \\ rfs [] \\ fs [finite_mapTheory.FUPDATE_LIST_THM]
QED

(* after do_install evaluate uses the LAST element, and this helps *)
(* FIXME move *)
Theorem LIST_REL_LAST:
  !P. LIST_REL P xs ys /\ (~ (xs = [])) ==> P (LAST xs) (LAST ys)
Proof
  Q.ISPEC_THEN `xs` ASSUME_TAC SNOC_CASES
  \\ Q.ISPEC_THEN `ys` ASSUME_TAC SNOC_CASES
  \\ fs [LIST_REL_SNOC]
QED

(* a generic semantics preservation lemma *)

Theorem FST_EQ_LEMMA[local]:
    FST x = y <=> ?y1. x = (y,y1)
Proof
  Cases_on `x` \\ fs []
QED

Theorem initial_state_max_app[simp]:
   (initial_state ffi max_app code co cc pe k).max_app = max_app
Proof
  EVAL_TAC
QED

Definition eval_sim_def:
  eval_sim ffi max_app pe code1 co1 cc1 es1 code2 co2 cc2 es2 rel allow_fail =
    !k res1 s2.
      evaluate (es1,[],initial_state ffi max_app code1 co1 cc1 pe k) = (res1,s2) /\
      (allow_fail \/ res1 <> Rerr (Rabort Rtype_error)) /\
      rel code1 co1 cc1 es1 code2 co2 cc2 es2 ==>
      ?ck res2 t2.
        evaluate (es2,[],
          initial_state ffi max_app code2 co2 cc2 pe (k+ck)) = (res2,t2) /\
        result_rel (\x y. T) (raised_rel (\x y. T)) res1 res2 /\ s2.ffi = t2.ffi
End

val evaluate_add_to_clock_io_events_mono_alt =
  evaluate_add_to_clock_io_events_mono
  |> SIMP_RULE std_ss [] |> CONJUNCT1 |> SPEC_ALL
  |> DISCH ``evaluate (es,env,s) = (res,s1:('c,'ffi) closSem$state)``
  |> SIMP_RULE std_ss [] |> GEN_ALL;

Theorem initial_state_with_clock[local]:
    (initial_state ffi ma code co cc pe k with clock :=
      (initial_state ffi ma code co cc pe k).clock + ck) =
    initial_state ffi ma code co cc pe (k + ck)
Proof
  fs [initial_state_def]
QED

Theorem IMP_semantics_eq_lemma[local]:
   eval_sim ffi max_app pe code1 co1 cc1 es1 code2 co2 cc2 es2 rel F /\
   semantics_body (ffi:'ffi ffi_state) max_app code1 co1 cc1 pe es1 <> Fail ==>
   rel code1 co1 cc1 es1 code2 co2 cc2 es2 ==>
   semantics_body ffi max_app code2 co2 cc2 pe es2 =
   semantics_body ffi max_app code1 co1 cc1 pe es1
Proof
  rewrite_tac [GSYM AND_IMP_INTRO]
  \\ strip_tac
  \\ simp [Once semantics_body_def]
  \\ IF_CASES_TAC \\ fs [] \\ disch_then kall_tac
  \\ strip_tac
  \\ once_rewrite_tac [EQ_SYM_EQ]
  \\ simp [Once semantics_body_def] \\ rw []
  \\ DEEP_INTRO_TAC some_intro \\ simp []
  \\ conj_tac
  >-
   (gen_tac \\ strip_tac \\ rveq \\ simp []
    \\ simp [semantics_body_def]
    \\ IF_CASES_TAC \\ fs [] THEN1
     (first_x_assum (qspec_then `k'` mp_tac)
      \\ strip_tac
      \\ Cases_on `evaluate (es1,[],initial_state ffi max_app code1 co1 cc1 pe k')`
      \\ fs [eval_sim_def]
      \\ last_x_assum drule \\ fs []
      \\ CCONTR_TAC \\ fs[]
      \\ fs [FST_EQ_LEMMA]
      \\ qpat_x_assum `_ = (Rerr (Rabort Rtype_error),_)` assume_tac
      \\ drule evaluate_add_clock_initial_state \\ fs []
      \\ qexists_tac `ck` \\ fs []
      \\ CCONTR_TAC \\ fs [])
    \\ DEEP_INTRO_TAC some_intro \\ simp []
    \\ reverse conj_tac
    THEN1
     (fs [FST_EQ_LEMMA]
      \\ rveq \\ fs [eval_sim_def]
      \\ first_x_assum drule \\ fs []
      \\ impl_tac
      THEN1 (fs [FST_EQ_LEMMA] \\ strip_tac \\ fs [] \\ rfs [])
      \\ strip_tac
      \\ asm_exists_tac \\ fs []
      \\ every_case_tac \\ fs [] \\ rveq \\ fs []
      \\ Cases_on `r` \\ fs []
      \\ Cases_on `e` \\ fs [])
    \\ gen_tac \\ strip_tac \\ rveq \\ fs []
    \\ qabbrev_tac `st1 = initial_state ffi max_app code1 co1 cc1 pe`
    \\ qabbrev_tac `st2 = initial_state ffi max_app code2 co2 cc2 pe`
    \\ drule evaluate_add_to_clock_io_events_mono_alt
    \\ qpat_x_assum `evaluate (es1,[],st1 k) = _` assume_tac
    \\ drule evaluate_add_to_clock_io_events_mono_alt
    \\ `!extra k. st1 k with clock := (st1 k).clock + extra = st1 (k + extra)`
          by (unabbrev_all_tac \\ fs [initial_state_def])
    \\ `!extra k. st2 k with clock := (st2 k).clock + extra = st2 (k + extra)`
          by (unabbrev_all_tac \\ fs [initial_state_def])
    \\ fs []
    \\ ntac 2 (disch_then assume_tac)
    \\ qpat_x_assum `∀extra._` mp_tac
    \\ first_x_assum (qspec_then `k'` assume_tac)
    \\ first_assum (subterm (fn tm =>
          Cases_on`^(assert has_pair_type tm)`) o concl)
    \\ fs []
    \\ strip_tac
    \\ rveq \\ fs [eval_sim_def]
    \\ first_x_assum drule \\ fs []
    \\ impl_tac THEN1 (fs [FST_EQ_LEMMA] \\ strip_tac \\ fs [] \\ rfs [])
    \\ strip_tac \\ rveq \\ fs []
    \\ qhdtm_x_assum `evaluate` mp_tac
    \\ imp_res_tac evaluate_add_clock
    \\ pop_assum mp_tac
    \\ impl_tac
    >- (strip_tac \\ rveq \\ fs [FST_EQ_LEMMA] \\ rfs [])
    \\ disch_then (qspec_then `ck + k` mp_tac)
    \\ unabbrev_all_tac \\ fs [initial_state_def]
    \\ ntac 2 strip_tac \\ rveq \\ fs []
    \\ qpat_x_assum `_ ==> _` mp_tac \\ impl_tac THEN1 (strip_tac \\ fs [])
    \\ qpat_x_assum `_ ==> _` mp_tac \\ impl_tac THEN1 (strip_tac \\ fs [])
    \\ disch_then (qspec_then `0` assume_tac)
    \\ disch_then (qspec_then `k'` assume_tac)
    \\ fs []
    \\ rveq \\ fs [] \\ rveq \\ fs []
    \\ every_case_tac \\ fs [])
  \\ strip_tac
  \\ simp [semantics_body_def]
  \\ IF_CASES_TAC \\ fs []
  THEN1
   (last_x_assum (qspec_then `k` assume_tac) \\ rfs [FST_EQ_LEMMA]
    \\ Cases_on `evaluate (es1,[],initial_state ffi max_app code1 co1 cc1 pe k)` \\ fs []
    \\ rveq \\ fs [eval_sim_def]
    \\ first_x_assum drule \\ fs []
    \\ CCONTR_TAC \\ fs []
    \\ qpat_x_assum `_ = (Rerr (Rabort Rtype_error),_)` assume_tac
    \\ drule evaluate_add_clock \\ fs []
    \\ qexists_tac `ck` \\ fs [initial_state_def]
    \\ CCONTR_TAC \\ fs [])
  \\ DEEP_INTRO_TAC some_intro \\ simp []
  \\ conj_tac
  THEN1
   (spose_not_then assume_tac \\ rw []
    \\ fsrw_tac [QUANT_INST_ss[pair_default_qp]] []
    \\ last_assum (qspec_then `k` mp_tac)
    \\ (fn g => subterm (fn tm => Cases_on`^(assert (can dest_prod o type_of) tm)` g) (#2 g))
    \\ strip_tac \\ fs[]
    \\ rveq \\ fs [eval_sim_def]
    \\ first_x_assum drule \\ fs []
    \\ CCONTR_TAC \\ fs []
    \\ pop_assum (assume_tac o GSYM)
    \\ qmatch_assum_rename_tac `evaluate (_,[],_ k) = (_,rr)`
    \\ qpat_x_assum `∀x y. ¬z` mp_tac \\ simp []
    \\ qexists_tac `k` \\ simp []
    \\ qhdtm_x_assum `evaluate` mp_tac
    \\ imp_res_tac evaluate_add_clock
    \\ pop_assum mp_tac
    \\ impl_tac
    >- (strip_tac \\ fs [])
    \\ disch_then (qspec_then `ck` mp_tac)
    \\ fs [initial_state_with_clock]
    \\ rpt strip_tac \\ rveq \\ fs []
    \\ rpt (CASE_TAC \\ fs []))
  \\ strip_tac
  \\ qmatch_abbrev_tac `build_lprefix_lub l1 = build_lprefix_lub l2`
  \\ `(lprefix_chain l1 ∧ lprefix_chain l2) ∧ equiv_lprefix_chain l1 l2`
     suffices_by metis_tac [build_lprefix_lub_thm,
                            lprefix_lub_new_chain,
                            unique_lprefix_lub]
  \\ conj_asm1_tac
  THEN1
   (unabbrev_all_tac
    \\ conj_tac
    \\ Ho_Rewrite.ONCE_REWRITE_TAC [GSYM o_DEF]
    \\ REWRITE_TAC [IMAGE_COMPOSE]
    \\ match_mp_tac prefix_chain_lprefix_chain
    \\ simp [prefix_chain_def, PULL_EXISTS]
    \\ qx_genl_tac [`k1`,`k2`]
    \\ qspecl_then [`k1`,`k2`] mp_tac LESS_EQ_CASES
    \\ strip_tac \\ fs [LESS_EQ_EXISTS] \\ rveq
    \\ metis_tac
        [evaluate_add_to_clock_io_events_mono,
         initial_state_with_clock])
  \\ simp [equiv_lprefix_chain_thm]
  \\ unabbrev_all_tac \\ simp [PULL_EXISTS]
  \\ simp [LNTH_fromList, PULL_EXISTS, GSYM FORALL_AND_THM]
  \\ rpt gen_tac
  \\ Cases_on `evaluate (es1,[],initial_state ffi max_app code1 co1 cc1 pe k)`
  \\ rveq \\ fs [eval_sim_def]
  \\ first_x_assum drule \\ fs []
  \\ impl_tac
  THEN1 (CCONTR_TAC \\ fs [FST_EQ_LEMMA] \\ rfs [])
  \\ strip_tac \\ fs []
  \\ conj_tac \\ rw []
  THEN1 (qexists_tac `ck + k` \\ fs [])
  \\ qexists_tac `k` \\ fs []
  \\ qmatch_assum_abbrev_tac `_ < (LENGTH (_ ffi1))`
  \\ qsuff_tac `ffi1.io_events ≼ r.ffi.io_events`
  THEN1 (rw [] \\ fs [IS_PREFIX_APPEND] \\ simp [EL_APPEND1])
  \\ qunabbrev_tac `ffi1`
  \\ metis_tac
        [evaluate_add_to_clock_io_events_mono,
         initial_state_with_clock,SND,ADD_SYM]
QED

Theorem IMP_semantics_eq_no_fail_lemma[local]:
   eval_sim ffi max_app pe code1 co1 cc1 es1 code2 co2 cc2 es2 rel T ==>
   rel code1 co1 cc1 es1 code2 co2 cc2 es2 ==>
   semantics_body ffi max_app code2 co2 cc2 pe es2 =
   semantics_body ffi max_app code1 co1 cc1 pe es1
Proof
  strip_tac
  \\ once_rewrite_tac [EQ_SYM_EQ]
  \\ simp [Once semantics_body_def] \\ rw []
  THEN1
   (fs[semantics_body_def] \\ IF_CASES_TAC \\ fs []
    \\ sg `F` \\ fs [FST_EQ_LEMMA]
    \\ fs [eval_sim_def]
    \\ last_x_assum drule \\ fs []
    \\ CCONTR_TAC \\ fs[])
  \\ DEEP_INTRO_TAC some_intro \\ simp []
  \\ conj_tac
  >-
   (gen_tac \\ strip_tac \\ rveq \\ simp []
    \\ simp [semantics_body_def]
    \\ IF_CASES_TAC \\ fs [] THEN1
     (first_x_assum (qspec_then `k'` mp_tac)
      \\ strip_tac
      \\ Cases_on `evaluate (es1,[],initial_state ffi max_app code1 co1 cc1 pe k')`
      \\ fs [eval_sim_def]
      \\ last_x_assum drule \\ fs []
      \\ CCONTR_TAC \\ fs[]
      \\ fs [FST_EQ_LEMMA]
      \\ qpat_x_assum `_ = (Rerr (Rabort Rtype_error),_)` assume_tac
      \\ drule evaluate_add_clock_initial_state \\ fs []
      \\ qexists_tac `ck` \\ fs []
      \\ CCONTR_TAC \\ fs [])
    \\ DEEP_INTRO_TAC some_intro \\ simp []
    \\ reverse conj_tac
    THEN1
     (fs [FST_EQ_LEMMA]
      \\ rveq \\ fs [eval_sim_def]
      \\ first_x_assum drule \\ strip_tac
      \\ asm_exists_tac \\ fs []
      \\ every_case_tac \\ fs [] \\ rveq \\ fs [])
    \\ gen_tac \\ strip_tac \\ rveq \\ fs []
    \\ qabbrev_tac `st1 = initial_state ffi max_app code1 co1 cc1 pe`
    \\ qabbrev_tac `st2 = initial_state ffi max_app code2 co2 cc2 pe`
    \\ drule evaluate_add_to_clock_io_events_mono_alt
    \\ qpat_x_assum `evaluate (es1,[],st1 k) = _` assume_tac
    \\ drule evaluate_add_to_clock_io_events_mono_alt
    \\ `!extra k. st1 k with clock := (st1 k).clock + extra = st1 (k + extra)`
          by (unabbrev_all_tac \\ fs [initial_state_def])
    \\ `!extra k. st2 k with clock := (st2 k).clock + extra = st2 (k + extra)`
          by (unabbrev_all_tac \\ fs [initial_state_def])
    \\ fs []
    \\ ntac 2 (disch_then assume_tac)
    \\ qpat_x_assum `∀extra._` mp_tac
    \\ first_x_assum (qspec_then `k'` assume_tac)
    \\ first_assum (subterm (fn tm =>
          Cases_on`^(assert has_pair_type tm)`) o concl)
    \\ fs []
    \\ strip_tac
    \\ rveq \\ fs [eval_sim_def]
    \\ first_x_assum drule \\ fs []
    \\ strip_tac \\ rveq \\ fs []
    \\ qhdtm_x_assum `evaluate` mp_tac
    \\ imp_res_tac evaluate_add_clock
    \\ pop_assum mp_tac
    \\ impl_tac
    >- (strip_tac \\ rveq \\ fs [FST_EQ_LEMMA] \\ rfs [])
    \\ disch_then (qspec_then `ck + k` mp_tac)
    \\ unabbrev_all_tac \\ fs [initial_state_def]
    \\ ntac 2 strip_tac \\ rveq \\ fs []
    \\ qpat_x_assum `_ ==> _` mp_tac \\ impl_tac THEN1 (strip_tac \\ fs [])
    \\ qpat_x_assum `_ ==> _` mp_tac \\ impl_tac THEN1 (strip_tac \\ fs [])
    \\ disch_then (qspec_then `0` assume_tac)
    \\ disch_then (qspec_then `k'` assume_tac)
    \\ fs []
    \\ rveq \\ fs [] \\ rveq \\ fs []
    \\ every_case_tac \\ fs [])
  \\ strip_tac
  \\ simp [semantics_body_def]
  \\ IF_CASES_TAC \\ fs []
  THEN1
   (last_x_assum (qspec_then `k` assume_tac) \\ rfs [FST_EQ_LEMMA]
    \\ Cases_on `evaluate (es1,[],initial_state ffi max_app code1 co1 cc1 pe k)` \\ fs []
    \\ rveq \\ fs [eval_sim_def]
    \\ first_x_assum drule \\ fs []
    \\ CCONTR_TAC \\ fs []
    \\ qpat_x_assum `_ = (Rerr (Rabort Rtype_error),_)` assume_tac
    \\ drule evaluate_add_clock \\ fs []
    \\ qexists_tac `ck` \\ fs [initial_state_def]
    \\ CCONTR_TAC \\ fs [])
  \\ DEEP_INTRO_TAC some_intro \\ simp []
  \\ conj_tac
  THEN1
   (spose_not_then assume_tac \\ rw []
    \\ fsrw_tac [QUANT_INST_ss[pair_default_qp]] []
    \\ last_assum (qspec_then `k` mp_tac)
    \\ (fn g => subterm (fn tm => Cases_on`^(assert (can dest_prod o type_of) tm)` g) (#2 g))
    \\ strip_tac \\ fs[]
    \\ rveq \\ fs [eval_sim_def]
    \\ first_x_assum drule \\ fs []
    \\ CCONTR_TAC \\ fs []
    \\ pop_assum (assume_tac o GSYM)
    \\ qmatch_assum_rename_tac `evaluate (_,[],_ k) = (_,rr)`
    \\ qpat_x_assum `∀x y. ¬z` mp_tac \\ simp []
    \\ qexists_tac `k` \\ simp []
    \\ qhdtm_x_assum `evaluate` mp_tac
    \\ imp_res_tac evaluate_add_clock
    \\ pop_assum mp_tac
    \\ impl_tac
    >- (strip_tac \\ fs [])
    \\ disch_then (qspec_then `ck` mp_tac)
    \\ fs [initial_state_with_clock]
    \\ rpt strip_tac \\ rveq \\ fs []
    \\ rpt (CASE_TAC \\ fs []))
  \\ strip_tac
  \\ qmatch_abbrev_tac `build_lprefix_lub l1 = build_lprefix_lub l2`
  \\ `(lprefix_chain l1 ∧ lprefix_chain l2) ∧ equiv_lprefix_chain l1 l2`
     suffices_by metis_tac [build_lprefix_lub_thm,
                            lprefix_lub_new_chain,
                            unique_lprefix_lub]
  \\ conj_asm1_tac
  THEN1
   (unabbrev_all_tac
    \\ conj_tac
    \\ Ho_Rewrite.ONCE_REWRITE_TAC [GSYM o_DEF]
    \\ REWRITE_TAC [IMAGE_COMPOSE]
    \\ match_mp_tac prefix_chain_lprefix_chain
    \\ simp [prefix_chain_def, PULL_EXISTS]
    \\ qx_genl_tac [`k1`,`k2`]
    \\ qspecl_then [`k1`,`k2`] mp_tac LESS_EQ_CASES
    \\ strip_tac \\ fs [LESS_EQ_EXISTS] \\ rveq
    \\ metis_tac
        [evaluate_add_to_clock_io_events_mono,
         initial_state_with_clock])
  \\ simp [equiv_lprefix_chain_thm]
  \\ unabbrev_all_tac \\ simp [PULL_EXISTS]
  \\ simp [LNTH_fromList, PULL_EXISTS, GSYM FORALL_AND_THM]
  \\ rpt gen_tac
  \\ Cases_on `evaluate (es1,[],initial_state ffi max_app code1 co1 cc1 pe k)`
  \\ rveq \\ fs [eval_sim_def]
  \\ first_x_assum drule \\ fs []
  \\ strip_tac \\ fs []
  \\ conj_tac \\ rw []
  THEN1 (qexists_tac `ck + k` \\ fs [])
  \\ qexists_tac `k` \\ fs []
  \\ qmatch_assum_abbrev_tac `_ < (LENGTH (_ ffi1))`
  \\ qsuff_tac `ffi1.io_events ≼ r.ffi.io_events`
  THEN1 (rw [] \\ fs [IS_PREFIX_APPEND] \\ simp [EL_APPEND1])
  \\ qunabbrev_tac `ffi1`
  \\ metis_tac
        [evaluate_add_to_clock_io_events_mono,
         initial_state_with_clock,SND,ADD_SYM]
QED

Theorem result_rel_T_refl[simp]:
  result_rel (λx y. T) (raised_rel (λx y. T)) res res
Proof
  Cases_on ‘res’ \\ simp []
  \\ rename1 ‘exc_rel _ err _’ \\ Cases_on ‘err’ \\ simp []
  \\ rename1 ‘raised_rel _ rr _’ \\ Cases_on ‘rr’ \\ simp [LIST_REL_EL_EQN]
QED

Theorem raised_rel_IMP_T:
  raised_rel R x y ⇒
  raised_rel (λx y. T) x y ∧ raised_rel (λx y. T) y x
Proof
  Cases_on ‘x’ \\ Cases_on ‘y’ \\ rw [LIST_REL_EL_EQN]
QED

Theorem eval_sim_no_exit[local]:
  eval_sim ffi max_app pe code1 co1 cc1 es1 code2 co2 cc2 es2 rel allow_fail ∧
  rel code1 co1 cc1 es1 code2 co2 cc2 es2 ∧
  (allow_fail ∨
   ∀k. FST (evaluate (es1,[],initial_state ffi max_app code1 co1 cc1 pe k)) ≠
       Rerr (Rabort Rtype_error)) ∧
  FST (evaluate (es2,[],initial_state ffi max_app code2 co2 cc2 pe k)) =
    Rerr (Rraise (ExitTo n vs)) ⇒
  ∃vs1. FST (evaluate (es1,[],initial_state ffi max_app code1 co1 cc1 pe k)) =
        Rerr (Rraise (ExitTo n vs1))
Proof
  strip_tac
  \\ Cases_on ‘evaluate (es1,[],initial_state ffi max_app code1 co1 cc1 pe k)’
  \\ rename1 ‘_ = (res1,s2)’
  \\ ‘allow_fail ∨ res1 ≠ Rerr (Rabort Rtype_error)’ by metis_tac [FST]
  \\ qpat_x_assum ‘eval_sim _ _ _ _ _ _ _ _ _ _ _ _ _’
       (mp_tac o REWRITE_RULE [eval_sim_def])
  \\ disch_then drule \\ simp []
  \\ strip_tac
  \\ Cases_on ‘evaluate (es2,[],initial_state ffi max_app code2 co2 cc2 pe k)’
  \\ gvs []
  \\ drule evaluate_add_clock_initial_state \\ simp []
  \\ disch_then (qspec_then ‘ck’ mp_tac)
  \\ rw [] \\ gvs []
  \\ rename1 ‘raised_rel _ rr _’
  \\ Cases_on ‘rr’ \\ gvs []
QED

Theorem IMP_semantics_eq:
   eval_sim ffi max_app pe code1 co1 cc1 es1 code2 co2 cc2 es2 rel F /\
   semantics (ffi:'ffi ffi_state) max_app code1 co1 cc1 pe es1 <> Fail ==>
   rel code1 co1 cc1 es1 code2 co2 cc2 es2 ==>
   semantics ffi max_app code2 co2 cc2 pe es2 =
   semantics ffi max_app code1 co1 cc1 pe es1
Proof
  simp [semantics_def]
  \\ IF_CASES_TAC \\ simp []
  \\ rpt strip_tac
  \\ drule_all IMP_semantics_eq_lemma \\ strip_tac
  \\ IF_CASES_TAC \\ simp []
  \\ ‘∀k. FST (evaluate (es1,[],initial_state ffi max_app code1 co1 cc1 pe k)) ≠
          Rerr (Rabort Rtype_error)’ by
    (rpt strip_tac \\ fs [semantics_body_def] \\ metis_tac [])
  \\ metis_tac [eval_sim_no_exit]
QED

Theorem IMP_semantics_eq_no_fail:
   eval_sim ffi max_app pe code1 co1 cc1 es1 code2 co2 cc2 es2 rel T ==>
   rel code1 co1 cc1 es1 code2 co2 cc2 es2 ==>
   semantics ffi max_app code2 co2 cc2 pe es2 =
   semantics ffi max_app code1 co1 cc1 pe es1
Proof
  rpt strip_tac
  \\ drule_all IMP_semantics_eq_no_fail_lemma
  \\ strip_tac
  \\ simp [semantics_def]
  \\ ‘(∃k n vs. FST (evaluate (es2,[],
                   initial_state ffi max_app code2 co2 cc2 pe k)) =
                 Rerr (Rraise (ExitTo n vs))) ⇔
      (∃k n vs. FST (evaluate (es1,[],
                   initial_state ffi max_app code1 co1 cc1 pe k)) =
                 Rerr (Rraise (ExitTo n vs)))’ suffices_by simp []
  \\ eq_tac
  >- metis_tac [eval_sim_no_exit]
  \\ strip_tac
  \\ fs [eval_sim_def,FST_EQ_LEMMA]
  \\ first_x_assum drule \\ strip_tac
  \\ gvs []
  \\ rename1 ‘raised_rel _ _ rr’
  \\ Cases_on ‘rr’ \\ gvs []
  \\ metis_tac []
QED

Definition adj_orac_rel_def:
  adj_orac_rel cc f s1 s2 ⇔
     (!n x y. s1.compile_oracle n = (x, y) ==>
        OPTION_MAP (I ## (I ## f)) (s1.compile x y) = cc (f x) y) /\
     s2 = <|
      globals := s1.globals; refs := s1.refs;
      ffi := s1.ffi; clock := s1.clock;
      compile := cc;
      compile_oracle := (f ## I) o s1.compile_oracle;
      code := s1.code; max_app := s1.max_app;
      ptr_eq_oracle := s1.ptr_eq_oracle |>
End

Theorem do_install_adj_orac:
   do_install xs z1 = (r,s1) ∧
   adj_orac_rel cc f z1 z2 ∧
   r ≠ Rerr (Rabort Rtype_error) ⇒
   ∃s2.
     do_install xs z2 = (r,s2) ∧
     adj_orac_rel cc f s1 s2
Proof
  rw[closSemTheory.do_install_def]
  \\ fs[CaseEq"list",CaseEq"option",pair_case_eq] \\ rw[]
  \\ rpt (pairarg_tac \\ fs[])
  \\ imp_res_tac adj_orac_rel_def
  \\ fs []
  \\ rveq \\ fs[]
  \\ IF_CASES_TAC \\ fs[] \\ fs[]
  \\ TOP_CASE_TAC \\ fs[]
  \\ TOP_CASE_TAC \\ fs[]
  \\ TOP_CASE_TAC \\ fs[]
  \\ TOP_CASE_TAC \\ fs[]
  \\ fs [pair_case_eq]
  \\ fs[shift_seq_def]
  \\ fs [bool_case_eq] \\ rveq \\ fs []
  \\ fs [adj_orac_rel_def, FUN_EQ_THM]
  \\ fsrw_tac [SATISFY_ss] []
  \\ fs [closSemTheory.state_component_equality, o_DEF]
QED

Theorem raised_rel_eq[local,simp]:
  raised_rel $= = $=
Proof
  simp [FUN_EQ_THM] \\ Cases \\ Cases \\ simp []
QED

Theorem do_app_lemma_simp[local]:
  (exc_rel (raised_rel $=) err1 err2 <=> err1 = err2) /\
    LIST_REL $= xs xs /\
    simple_state_rel $= (adj_orac_rel cc f) /\
    simple_val_rel $=
Proof
  rw [] \\ fs [simple_state_rel_def,adj_orac_rel_def] \\ rw []
  THEN1
   (Cases_on `err1` \\ fs [semanticPrimitivesPropsTheory.exc_rel_def]
    \\ eq_tac \\ rw [])
  \\ fs [simple_val_rel_def] \\ fs []
QED

val do_app_lemma =
  simple_val_rel_do_app
  |> Q.GENL [`vr`,`sr`]
  |> ISPEC ``(=):closSem$v -> closSem$v -> bool``
  |> ISPEC ``adj_orac_rel cc f``
  |> Q.INST [`opp`|->`op`,`s`|->`s1`,`t`|->`s2`,`ys`|->`xs`]
  |> SIMP_RULE std_ss [do_app_lemma_simp]

Theorem do_app_adj_orac_Rerr:
   ∀op xs s1 s2 r.
    do_app op xs s1 = Rerr r ∧
    adj_orac_rel cc f s1 s2 ⇒
    do_app op xs s2 = Rerr r
Proof
  rw [] \\ imp_res_tac do_app_lemma
  \\ pop_assum (assume_tac o SPEC_ALL) \\ rfs []
QED

Theorem do_app_adj_orac_Rval:
   ∀op xs s1 s2 r z1.
    do_app op xs s1 = Rval (r,z1) ∧
    adj_orac_rel cc f s1 s2 ⇒
    ∃z2.
    do_app op xs s2 = Rval (r,z2) ∧
    adj_orac_rel cc f z1 z2
Proof
  rw [] \\ imp_res_tac do_app_lemma
  \\ pop_assum (assume_tac o SPEC_ALL) \\ rfs []
QED

Theorem evaluate_adj_orac:
   (∀p (z1:('a, 'ffi)closSem$state) r s1 s2 (z2:('b,'ffi)closSem$state).
    closSem$evaluate p = (r,s1) ∧
    SND (SND p) = z1 ∧
    r ≠ Rerr (Rabort Rtype_error) ∧
    adj_orac_rel cc f z1 z2
    ⇒
    ∃s2.
    closSem$evaluate (FST p, FST (SND p), z2) = (r,s2) ∧
    adj_orac_rel cc f s1 s2) ∧
   (∀w x y (z1:('a, 'ffi)closSem$state) r s1 s2 (z2:('b,'ffi)closSem$state).
    evaluate_app w x y z1 = (r,s1) ∧
    r ≠ Rerr (Rabort Rtype_error) ∧
    adj_orac_rel cc f z1 z2
    ⇒
    ∃s2.
    evaluate_app w x y z2 = (r,s2) ∧
    adj_orac_rel cc f s1 s2)
Proof
  ho_match_mp_tac closSemTheory.evaluate_ind
  \\ rw []
  \\ fs [closSemTheory.evaluate_def]
  \\ TRY (
    rename [`if _ = Install then _ else _`]
    \\ fs[CaseEq"option",CaseEq"prod",CaseEq"semanticPrimitives$result",PULL_EXISTS]
    \\ fs[]
    \\ rveq \\ fs[]
    \\ res_tac \\ fs[]
    \\ Cases_on`op = Install`
    \\ fs[CaseEq"prod",CaseEq"semanticPrimitives$result",PULL_EXISTS]
    \\ rveq \\ fs[]
    \\ TRY (drule_then drule do_install_adj_orac \\ rw [])
    \\ imp_res_tac do_app_adj_orac_Rval
    \\ imp_res_tac do_app_adj_orac_Rerr
    \\ fs [adj_orac_rel_def] \\ fsrw_tac [SATISFY_ss] []
    \\ gvs [AllCaseEqs(), block_exits_cases, AppUnit_def, dec_clock_def]
    \\ rveq \\ fs[]
    \\ fs [adj_orac_rel_def] \\ fsrw_tac [SATISFY_ss] [])
  \\ TRY (
       fs[closSemTheory.evaluate_def,
          bool_case_eq,
          CaseEq"prod", CaseEq"option", CaseEq"list",
          CaseEq"semanticPrimitives$result",
          CaseEq"app_kind",
          CaseEq"error_result",
          CaseEq"raised", block_exits_cases,
          dec_clock_def]
    \\ rw[]
    \\ fs[PULL_EXISTS]
    \\ res_tac \\ fs[]
    \\ fs [Q.ISPEC `(_, _)` EQ_SYM_EQ]
    \\ res_tac \\ fs[]
    \\ fs [adj_orac_rel_def] \\ fsrw_tac [SATISFY_ss] []
    \\ NO_TAC
  )
QED

Theorem semantics_adj_orac:
   semantics ffi max_app code co cc_x pe es ≠ Fail /\
   (co_x = (f ## I) o co) /\
   (!n x y. co n = (x, y) ==> cc (f x) y = OPTION_MAP (I ## (I ## f)) (cc_x x y)) ==>
   semantics ffi max_app code co_x cc pe es =
   semantics ffi max_app code co cc_x pe es
Proof
  rw[]
  \\ irule IMP_semantics_eq
  \\ rw[eval_sim_def]
  \\ qexists_tac`K (K (K (K (K (K (K (K T)))))))` \\ rw[]
  \\ qspec_then `f` drule (Q.GEN `f` (CONJUNCT1 evaluate_adj_orac))
  \\ simp []
  \\ disch_then (qspecl_then [`f`, `cc`,
        `initial_state ffi max_app code ((f ## I) o co) cc pe k`] mp_tac)
  \\ impl_tac
  >- (
    simp[adj_orac_rel_def, initial_state_def]
    \\ fsrw_tac [SATISFY_ss] [FORALL_PROD, state_cc_def, state_co_def, FUN_EQ_THM]
  )
  \\ strip_tac \\ fs[]
  \\ fs [adj_orac_rel_def]
  \\ qexists_tac `0`
  \\ simp []
QED

Theorem semantics_CURRY_I_gen:
   (∀n x y. co n = (x, y) ⇒ cc_x x y = state_cc (CURRY I) cc x y) ⇒
   semantics ffi max_app code co cc_x pe es ≠ Fail ⇒
   semantics ffi max_app code (state_co (CURRY I) co) cc pe es =
   semantics ffi max_app code co cc_x pe es
Proof
  rw[]
  \\ irule semantics_adj_orac
  \\ simp []
  \\ qexists_tac `SND`
  \\ fsrw_tac [SATISFY_ss] [FORALL_PROD, FUN_EQ_THM, state_co_def]
  \\ rw [state_cc_def] \\ rpt (pairarg_tac \\ fs[])
  \\ every_case_tac \\ simp []
QED

Theorem semantics_CURRY_I:
   semantics ffi max_app code co (state_cc (CURRY I) cc) pe es ≠ Fail ⇒
   semantics ffi max_app code (state_co (CURRY I) co) cc pe es =
   semantics ffi max_app code co (state_cc (CURRY I) cc) pe es
Proof
  rw[]
  \\ irule semantics_CURRY_I_gen
  \\ simp []
QED

Theorem semantics_nil[simp]:
   semantics ffi maxapp code co cc pe [] = Terminate Success ffi.io_events
Proof
  rw[semantics_def, semantics_body_def, evaluate_def]
  \\ DEEP_INTRO_TAC some_intro
  \\ rw[] \\ EVAL_TAC
QED

Theorem find_code_SUBMAP:
   find_code dest vs code1 = SOME p ∧ code1 ⊑ code2 ⇒
   find_code dest vs code2 = SOME p
Proof
  rw[closSemTheory.find_code_def, CaseEq"option", pair_case_eq]
  \\ imp_res_tac FLOOKUP_SUBMAP \\ fs []
QED

Definition SUBMAP_rel_def:
  SUBMAP_rel z1 z2 ⇔
    z2 = z1 with code := z2.code ∧ z1.code ⊑ z2.code ∧
    oracle_monotonic (set ∘ MAP FST ∘ SND ∘ SND) $<
        (FDOM z2.code) z1.compile_oracle
End

Theorem find_code_SUBMAP_rel:
   find_code dest vs s1.code = SOME p ∧ SUBMAP_rel s1 s2 ⇒
   find_code dest vs s2.code = SOME p
Proof
  rw[SUBMAP_rel_def]
  \\ imp_res_tac find_code_SUBMAP
QED

Theorem SUBMAP_rel_EX:
  SUBMAP_rel z1 z2 ==> ?code. z2 = z1 with code := code /\ z1.code ⊑ code
Proof
  Cases_on `z2` \\ fs [SUBMAP_rel_def] \\ metis_tac []
QED

Theorem do_install_SUBMAP:
  do_install xs z1 = (r,s1) ∧ r ≠ Rerr (Rabort Rtype_error) ∧
  SUBMAP_rel z1 z2 ⇒
  ∃s2. do_install xs z2 = (r,s2) ∧ SUBMAP_rel s1 s2
Proof
  rw[closSemTheory.do_install_def]
  \\ fs[CaseEq"list",CaseEq"option"] \\ rw[]
  \\ pairarg_tac \\ fs[]
  \\ pairarg_tac \\ fs[]
  \\ imp_res_tac SUBMAP_rel_EX
  \\ fs[CaseEq"bool",CaseEq"option"]
  \\ fs[CaseEq"prod", Once (CaseEq"bool")]
  \\ fs[GSYM PULL_EXISTS, GSYM CONJ_ASSOC]
  \\ conj_asm1_tac
  >- (
    fs [SUBMAP_rel_def]
    \\ drule (Q.SPEC `0` backendPropsTheory.oracle_monotonic_DISJOINT_init)
    \\ fs [irreflexive_def]
  )
  \\ fs[CaseEq"bool",CaseEq"option",CaseEq"prod"]
  \\ rveq \\ fs []
  \\ fs[SUBMAP_rel_def]
  \\ rw []
  \\ (irule SUBMAP_mono_FUPDATE_LIST ORELSE
        irule backendPropsTheory.oracle_monotonic_shift_seq)
  \\ fs [SUBMAP_FLOOKUP_EQN, FLOOKUP_DRESTRICT, FDOM_FUPDATE_LIST]
  \\ fs [Once CONJ_COMM] \\ asm_exists_tac \\ fs []
QED

Theorem do_app_lemma_simp[local]:
    (exc_rel (raised_rel $=) err1 err2 <=> err1 = err2) /\
    LIST_REL $= xs xs /\
    simple_state_rel $= SUBMAP_rel /\
    simple_val_rel $=
Proof
  rw [] \\ fs [simple_state_rel_def]
  THEN1
   (Cases_on `err1` \\ fs [semanticPrimitivesPropsTheory.exc_rel_def]
    \\ eq_tac \\ rw [])
  \\ fs [simple_val_rel_def]
  \\ fs[SUBMAP_rel_def, closSemTheory.state_component_equality]
  \\ metis_tac[]
QED

val do_app_lemma =
  simple_val_rel_do_app
  |> Q.GENL [`vr`,`sr`]
  |> ISPEC ``(=):closSem$v -> closSem$v -> bool``
  |> ISPEC ``SUBMAP_rel``
  |> Q.INST [`opp`|->`op`,`s`|->`s1`,`t`|->`s2`,`ys`|->`xs`]
  |> SIMP_RULE std_ss [do_app_lemma_simp]

Theorem do_app_SUBMAP_Rerr:
   ∀op xs s1 s2 r.
    do_app op xs s1 = Rerr r ∧
    SUBMAP_rel s1 s2 ⇒
    do_app op xs s2 = Rerr r
Proof
  rw [] \\ imp_res_tac do_app_lemma
  \\ pop_assum (assume_tac o SPEC_ALL) \\ rfs []
QED

Theorem do_app_SUBMAP_Rval:
   ∀op xs s1 s2 r z1.
    do_app op xs s1 = Rval (r,z1) ∧
    SUBMAP_rel s1 s2 ⇒
    ∃z2.
    do_app op xs s2 = Rval (r,z2) ∧
    SUBMAP_rel z1 z2
Proof
  rw [] \\ imp_res_tac do_app_lemma
  \\ pop_assum (assume_tac o SPEC_ALL) \\ rfs []
QED

Theorem SUBMAP_rel_eqs[local]:
  SUBMAP_rel s1 s2 ⇒
  s2.refs = s1.refs ∧ s2.clock = s1.clock ∧ s2.max_app = s1.max_app
Proof
  rw [SUBMAP_rel_def, state_component_equality]
QED

Theorem SUBMAP_rel_updates[local]:
  SUBMAP_rel s1 s2 ⇒
  SUBMAP_rel (dec_clock n s1) (dec_clock n s2) ∧
  SUBMAP_rel (s1 with clock := k) (s2 with clock := k) ∧
  SUBMAP_rel (s1 with refs := refs) (s2 with refs := refs)
Proof
  rw [SUBMAP_rel_def, dec_clock_def, state_component_equality]
QED

Theorem evaluate_code_SUBMAP:
   (∀p x y (z1:('c, 'ffi)closSem$state) r s1 s2 (z2:('c,'ffi)closSem$state).
    p = (x,y,z1) ∧
    closSem$evaluate (x,y,z1) = (r,s1) ∧
    r ≠ Rerr (Rabort Rtype_error) ∧
    SUBMAP_rel z1 z2
    ⇒
    ∃s2.
    closSem$evaluate (x,y,z2) = (r,s2) ∧
    SUBMAP_rel s1 s2) ∧
   (∀w x y (z1:('c, 'ffi)closSem$state) r s1 s2 (z2:('c,'ffi)closSem$state).
    evaluate_app w x y z1 = (r,s1) ∧
    r ≠ Rerr (Rabort Rtype_error) ∧
    SUBMAP_rel z1 z2
    ⇒
    ∃s2.
    evaluate_app w x y z2 = (r,s2) ∧
    SUBMAP_rel s1 s2)
Proof
  ho_match_mp_tac closSemTheory.evaluate_ind
  \\ rpt strip_tac
  \\ gvs [closSemTheory.evaluate_def, AllCaseEqs(), block_exits_cases]
  \\ simp [PULL_EXISTS]
  \\ rpt (first_x_assum (drule_then strip_assume_tac) \\ gvs [])
  \\ imp_res_tac SUBMAP_rel_eqs \\ gvs []
  \\ imp_res_tac do_install_SUBMAP \\ gvs []
  \\ imp_res_tac do_app_SUBMAP_Rval \\ gvs []
  \\ imp_res_tac do_app_SUBMAP_Rerr \\ gvs []
  \\ imp_res_tac find_code_SUBMAP_rel \\ gvs []
  \\ imp_res_tac SUBMAP_rel_updates \\ gvs []
  \\ rpt (first_x_assum (drule_then strip_assume_tac) \\ gvs [])
  \\ qpat_x_assum ‘∀n. SUBMAP_rel _ _’ (fn th =>
       first_x_assum (resolve_then Any strip_assume_tac th))
  \\ res_tac \\ gvs []
QED

Definition obeys_max_app_def:
  (obeys_max_app m (Var _ _) ⇔ T) ∧
  (obeys_max_app m (If _ e1 e2 e3) ⇔ obeys_max_app m e1 ∧ obeys_max_app m e2 ∧ obeys_max_app m e3) ∧
  (obeys_max_app m (Let _ es e) ⇔ EVERY (obeys_max_app m) es ∧ obeys_max_app m e) ∧
  (obeys_max_app m (Raise _ e) ⇔ obeys_max_app m e) ∧
  (obeys_max_app m (Handle _ e1 e2) ⇔ obeys_max_app m e1 ∧ obeys_max_app m e2) ∧
  (obeys_max_app m (Tick _ e) ⇔ obeys_max_app m e) ∧
  (obeys_max_app m (Call _ _ _ es) ⇔ EVERY (obeys_max_app m) es) ∧
  (obeys_max_app m (App _ _ e es) ⇔ LENGTH es ≤ m ∧ obeys_max_app m e ∧ EVERY (obeys_max_app m) es) ∧
  (obeys_max_app m (Fn _ _ _ _ e) ⇔ obeys_max_app m e) ∧
  (obeys_max_app m (Letrec _ _ _ es e) ⇔ EVERY (obeys_max_app m) (MAP SND es) ∧ obeys_max_app m e) ∧
  (obeys_max_app m (Op _ _ es) ⇔ EVERY (obeys_max_app m) es) ∧
  (obeys_max_app m (Join _ _ e1 e2) ⇔ obeys_max_app m e1 ∧ obeys_max_app m e2) ∧
  (obeys_max_app m (Exit _ _ es) ⇔ EVERY (obeys_max_app m) es)
Termination
  wf_rel_tac`measure (exp_size o SND)`
  \\ rw [list_size_pair_size_MAP_FST_SND]
  \\ imp_res_tac MEM_list_size
  \\ pop_assum $ qspec_then ‘exp_size’ mp_tac
  \\ gvs []
End

Theorem obeys_max_app_def[simp,compute,allow_rebind] =
  obeys_max_app_def
  |> SIMP_RULE (srw_ss()++ETA_ss)[MAP_MAP_o]

Definition no_Labels_def:
  (no_Labels (Var _ _) ⇔ T) ∧
  (no_Labels (If _ e1 e2 e3) ⇔ no_Labels e1 ∧ no_Labels e2 ∧ no_Labels e3) ∧
  (no_Labels (Let _ es e) ⇔ EVERY no_Labels es ∧ no_Labels e) ∧
  (no_Labels (Raise _ e) ⇔ no_Labels e) ∧
  (no_Labels (Handle _ e1 e2) ⇔ no_Labels e1 ∧ no_Labels e2) ∧
  (no_Labels (Tick _ e) ⇔ no_Labels e) ∧
  (no_Labels (Call _ _ _ es) ⇔ EVERY no_Labels es) ∧
  (no_Labels (App _ _ e es) ⇔ no_Labels e ∧ EVERY no_Labels es) ∧
  (no_Labels (Fn _ _ _ _ e) ⇔ no_Labels e) ∧
  (no_Labels (Letrec _ _ _ es e) ⇔ EVERY no_Labels (MAP SND es) ∧ no_Labels e) ∧
  (no_Labels (Op _ op es) ⇔ (∀n. op ≠ Label n) ∧ EVERY no_Labels es) ∧
  (no_Labels (Join _ _ e1 e2) ⇔ no_Labels e1 ∧ no_Labels e2) ∧
  (no_Labels (Exit _ _ es) ⇔ EVERY no_Labels es)
Termination
  wf_rel_tac `measure exp_size`
  \\ rw [list_size_pair_size_MAP_FST_SND]
  \\ imp_res_tac MEM_list_size
  \\ pop_assum $ qspec_then ‘exp_size’ mp_tac
  \\ gvs []
End

Theorem no_Labels_def[simp,compute,allow_rebind] =
  no_Labels_def
  |> SIMP_RULE (srw_ss()++ETA_ss)[MAP_MAP_o]

Definition app_call_dests_def:
  (app_call_dests opt [] = {}) /\
  (app_call_dests opt (x::y::xs) =
     let c1 = app_call_dests opt [x] in
     let c2 = app_call_dests opt (y::xs) in
       c1 ∪ c2) /\
  (app_call_dests opt [Var _ v] = {}) /\
  (app_call_dests opt [If _ x1 x2 x3] =
     let c1 = app_call_dests opt [x1] in
     let c2 = app_call_dests opt [x2] in
     let c3 = app_call_dests opt [x3] in
       c1 ∪ c2 ∪ c3) /\
  (app_call_dests opt [Let _ xs x2] =
     let c1 = app_call_dests opt xs in
     let c2 = app_call_dests opt [x2] in
       c1 ∪ c2) /\
  (app_call_dests opt [Raise _ x1] =
     app_call_dests opt [x1]) /\
  (app_call_dests opt [Tick _ x1] =
     app_call_dests opt [x1]) /\
  (app_call_dests opt [Op _ op xs] =
     app_call_dests opt xs) /\
  (app_call_dests opt [App _ loc_opt x1 xs] =
     let ll = if opt = SOME T then {} else
                case loc_opt of SOME n => {n} | _ => {} in
     let c1 = app_call_dests opt [x1] in
     let c2 = app_call_dests opt xs in
         ll ∪ c1 ∪ c2) /\
  (app_call_dests opt [Fn _ loc_opt vs num_args x1] =
     let c1 = app_call_dests opt [x1] in c1) /\
  (app_call_dests opt [Letrec _ loc_opt vs fns x1] =
     let c1 = app_call_dests opt (MAP SND fns) in
     let c2 = app_call_dests opt [x1] in
     c1 ∪ c2) /\
  (app_call_dests opt [Handle _ x1 x2] =
     let c1 = app_call_dests opt [x1] in
     let c2 = app_call_dests opt [x2] in
       c1 ∪ c2) /\
  (app_call_dests opt [Call _ ticks dest xs] =
     if opt = SOME F then app_call_dests opt xs else
       dest INSERT app_call_dests opt xs) /\
  (app_call_dests opt [Join _ n x1 x2] =
     let c1 = app_call_dests opt [x1] in
     let c2 = app_call_dests opt [x2] in
       c1 ∪ c2) /\
  (app_call_dests opt [Exit _ n xs] =
     app_call_dests opt xs)
Termination
  wf_rel_tac `measure (list_size exp_size o SND)`
  \\ rw [list_size_pair_size_MAP_FST_SND]
End

Theorem app_call_dests_def[simp,compute,allow_rebind] =
  app_call_dests_def

Overload call_dests = ``app_call_dests (SOME T)``
Overload app_dests = ``app_call_dests (SOME F)``
Overload any_dests = ``app_call_dests NONE``

val app_call_dests_ind = theorem"app_call_dests_ind";

Theorem app_call_dests_cons:
   ∀y x. app_call_dests opt (x::y) =
         app_call_dests opt [x] ∪ app_call_dests opt y
Proof
  Induct \\ rw[app_call_dests_def]
QED

Theorem any_dest_cons =
  app_call_dests_cons |> Q.INST [`opt`|->`NONE`]
Theorem call_dest_cons =
  app_call_dests_cons |> Q.INST [`opt`|->`SOME T`]
Theorem app_dest_cons =
  app_call_dests_cons |> Q.INST [`opt`|->`SOME F`]

Theorem app_call_dests_append:
   ∀l1 l2. app_call_dests opt (l1 ++ l2) =
           app_call_dests opt l1 ∪ app_call_dests opt l2
Proof
  Induct_on `l1` \\ fs [app_call_dests_def]
  \\ once_rewrite_tac [app_call_dests_cons]
  \\ fs [AC UNION_COMM UNION_ASSOC]
QED

Theorem any_dest_append =
  app_call_dests_append |> Q.INST [`opt`|->`NONE`]
Theorem call_dest_append =
  app_call_dests_append |> Q.INST [`opt`|->`SOME T`]
Theorem app_dest_append =
  app_call_dests_append |> Q.INST [`opt`|->`SOME F`]

Theorem app_call_dests_map:
   ∀ls. app_call_dests opt (MAP f ls) =
        BIGUNION (set (MAP (λx. app_call_dests opt [f x]) ls))
Proof
  Induct \\ rw[app_call_dests_def]
  \\ rw[Once app_call_dests_cons]
QED

Theorem any_dests_call_dests_app_dests:
   !xs. any_dests xs = call_dests xs UNION app_dests xs
Proof
  qid_spec_tac `opt:bool option`
  \\ ho_match_mp_tac app_call_dests_ind
  \\ fs [app_call_dests_def] \\ rw []
  \\ fs [AC UNION_COMM UNION_ASSOC]
  \\ Cases_on `opt = SOME F` \\ fs []
  \\ fs [EXTENSION] \\ rw[] \\ eq_tac \\ rw [] \\ fs []
QED

Definition get_code_labels_def:
  (get_code_labels (Var _ _) = {}) ∧
  (get_code_labels (If _ e1 e2 e3) =
    get_code_labels e1 ∪
    get_code_labels e2 ∪
    get_code_labels e3) ∧
  (get_code_labels (Let _ es e) =
    BIGUNION (set (MAP get_code_labels es)) ∪
    get_code_labels e) ∧
  (get_code_labels (Raise _ e) = get_code_labels e) ∧
  (get_code_labels (Handle _ e1 e2) =
    get_code_labels e1 ∪
    get_code_labels e2) ∧
  (get_code_labels (Tick _ e) = get_code_labels e) ∧
  (get_code_labels (Call _ _ l es) =
    {l} ∪ BIGUNION (set (MAP get_code_labels es))) ∧
  (get_code_labels (App _ l e es) =
    (case l of NONE => {} | SOME n => {n}) ∪
    get_code_labels e ∪
    BIGUNION (set (MAP get_code_labels es))) ∧
  (get_code_labels (Fn _ l _ _ e) =
   (case l of NONE => {} | SOME n => {n}) ∪
   get_code_labels e) ∧
  (get_code_labels (Letrec _ l _ es e) =
   (case l of NONE => {} | SOME n =>
     IMAGE (λk. n + 2 * k) (count (LENGTH es))) ∪
    get_code_labels e ∪
    BIGUNION (set (MAP get_code_labels (MAP SND es)))) ∧
  (get_code_labels (Op _ op es) =
    BIGUNION (set (MAP get_code_labels es)) ∪
    closLang$assign_get_code_label op) ∧
  (get_code_labels (Join _ _ e1 e2) =
    get_code_labels e1 ∪
    get_code_labels e2) ∧
  (get_code_labels (Exit _ _ es) =
    BIGUNION (set (MAP get_code_labels es)))
Termination
  wf_rel_tac `measure exp_size`
  \\ rw [list_size_pair_size_MAP_FST_SND]
  \\ imp_res_tac MEM_list_size
  \\ pop_assum $ qspec_then ‘exp_size’ mp_tac
  \\ gvs []
End

Theorem get_code_labels_def[simp,compute,allow_rebind] =
  get_code_labels_def
  |> SIMP_RULE (srw_ss()++ETA_ss)[MAP_MAP_o]

val code_locs_ind = theorem"code_locs_ind";

Theorem get_code_labels_code_locs:
   ∀xs. EVERY no_Labels xs ∧ every_Fn_SOME xs ⇒
        BIGUNION (set (MAP get_code_labels xs)) =
        set (code_locs xs) ∪ any_dests xs
Proof
  recInduct code_locs_ind
  \\ rw[code_locs_def, app_call_dests_def] \\ fs[]
  >~ [`assign_get_code_label op`]
  >- ( Cases_on`op` \\ fs[closLangTheory.assign_get_code_label_def] )
  >~ [`GENLIST`]
  >- (
    fs[IS_SOME_EXISTS]
    \\ fs[MAP_MAP_o]
    \\ rw[EXTENSION, MEM_GENLIST, MEM_MAP, PULL_EXISTS, code_locs_map, MEM_FLAT]
    \\ metis_tac[] )
  \\ fs[IS_SOME_EXISTS] \\ rw[EXTENSION]
  \\ metis_tac[]
QED

Theorem initial_state_clock:
  (initial_state ffi max_app f co cc pe k).clock = k /\
  ((initial_state ffi max_app f co cc pe k' with clock := k) =
   initial_state ffi max_app f co cc pe k)
Proof
  EVAL_TAC
QED

(* exits and value relations *)

Theorem raised_rel_simps[simp]:
  (raised_rel R (Exn v) y ⇔ ∃w. y = Exn w ∧ R v w) ∧
  (raised_rel R x (Exn w) ⇔ ∃v. x = Exn v ∧ R v w) ∧
  (raised_rel R (ExitTo m vs) y ⇔ ∃ws. y = ExitTo m ws ∧ LIST_REL R vs ws) ∧
  (raised_rel R x (ExitTo n ws) ⇔ ∃vs. x = ExitTo n vs ∧ LIST_REL R vs ws)
Proof
  Cases_on ‘x’ \\ Cases_on ‘y’ \\ simp [] \\ metis_tac []
QED

Theorem block_exits_rel:
  block_exits (r1:(closSem$v list, closSem$v raised) result,s1:'s) = (q1,s2) ∧
  result_rel R (raised_rel Q) r1 (r2:(closSem$v list, closSem$v raised) result) ⇒
  s2 = s1 ∧
  ∃q2. (∀t:'s. block_exits (r2,t) = (q2,t)) ∧ result_rel R (raised_rel Q) q1 q2
Proof
  rw [block_exits_cases] \\ gvs []
  \\ qexists_tac ‘r2’ \\ CCONTR_TAC \\ gvs []
QED

Theorem block_exits_rel_rev:
  block_exits (r2:(closSem$v list, closSem$v raised) result,t1:'s) = (q2,t2) ∧
  result_rel R (raised_rel Q) (r1:(closSem$v list, closSem$v raised) result) r2 ⇒
  t2 = t1 ∧
  ∃q1. (∀s:'s. block_exits (r1,s) = (q1,s)) ∧ result_rel R (raised_rel Q) q1 q2
Proof
  rw [block_exits_cases] \\ gvs []
  \\ qexists_tac ‘r1’ \\ CCONTR_TAC \\ gvs []
QED

Theorem block_exits_imp:
  block_exits x = (r,s) ⇒ ∃q. x = (q,s) ∧ block_exits (q,s) = (r,s)
Proof
  rw [block_exits_cases] \\ simp []
QED

Theorem block_exits_ok:
  block_exits x = (r,s) ∧ r ≠ Rerr (Rabort Rtype_error) ⇒
  x = (r,s) ∧ ∀n vs. r ≠ Rerr (Rraise (ExitTo n vs))
Proof
  rw [block_exits_cases] \\ gvs []
QED

Theorem block_exits_same[simp]:
  (∀n vs. r ≠ Rerr (Rraise (ExitTo n vs))) ⇒ block_exits (r,s) = (r,s)
Proof
  rw [block_exits_cases]
QED

Theorem block_exits_idem[simp]:
  block_exits (block_exits r) = block_exits r
Proof
  Cases_on ‘block_exits r’ \\ gvs [block_exits_cases]
QED

Theorem block_exits_rel_ok:
  result_rel R (raised_rel Q) r1 r2 ∧
  (∀n vs. r1 ≠ Rerr (Rraise (ExitTo n vs))) ⇒
  ∀n vs. r2 ≠ Rerr (Rraise (ExitTo n vs))
Proof
  rpt strip_tac \\ gvs []
QED

Theorem block_exits_rel_rev_ok:
  result_rel R (raised_rel Q) r1 r2 ∧
  (∀n vs. r2 ≠ Rerr (Rraise (ExitTo n vs))) ⇒
  ∀n vs. r1 ≠ Rerr (Rraise (ExitTo n vs))
Proof
  rpt strip_tac \\ gvs []
QED

Theorem block_exits_exc_rel_rev_ok:
  exc_rel (raised_rel Q) e1 e2 ∧
  (∀n vs. e2 ≠ Rraise (ExitTo n vs)) ⇒
  ∀n vs. e1 ≠ Rraise (ExitTo n vs)
Proof
  rpt strip_tac \\ gvs []
QED

Theorem block_exits_exc_rel_ok:
  exc_rel (raised_rel Q) e1 e2 ∧
  (∀n vs. e1 ≠ Rraise (ExitTo n vs)) ⇒
  ∀n vs. e2 ≠ Rraise (ExitTo n vs)
Proof
  rpt strip_tac \\ gvs []
QED
