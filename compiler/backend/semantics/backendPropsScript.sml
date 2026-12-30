(*
  General definitions and theorems that are useful within the proofs
  about the compiler backend.
*)
Theory backendProps
Ancestors
  misc backend_common[qualified] semanticPrimitives[qualified]
Libs
  preamble

Definition unsafe_index_bound_def:
  unsafe_index_bound length_of [] = SOME NONE /\
  unsafe_index_bound length_of [witness] =
    OPTION_MAP SOME (length_of witness) /\
  unsafe_index_bound length_of _ = NONE
End

Definition str_test_def:
  str_test test s1 s2 =
    case test of
    | Equal => (s1 = s2:mlstring)
    | Compare cmp => semanticPrimitives$str_cmp F cmp s1 s2
    | AltCompare cmp => semanticPrimitives$str_cmp T cmp s1 s2
End

Definition smallnum_app_def:
  smallnum_app SmallAdd (i:int) j = SOME (INL (i + j)) /\
  smallnum_app SmallSub i j = SOME (INL (i - j)) /\
  smallnum_app SmallMult i j = SOME (INL (i * j)) /\
  smallnum_app SmallDiv i j =
    (if j = 0 then NONE else SOME (INL (i / j))) /\
  smallnum_app SmallMod i j =
    (if j = 0 then NONE else SOME (INL (i % j))) /\
  smallnum_app SmallLess i j = SOME (INR (i < j)) /\
  smallnum_app SmallLessEq i j = SOME (INR (i <= j)) /\
  smallnum_app SmallGreater i j = SOME (INR (i > j)) /\
  smallnum_app SmallGreaterEq i j = SOME (INR (i >= j)) /\
  smallnum_app SmallEqual i j = SOME (INR (i = j)) /\
  smallnum_app SmallAnd i j = SOME (INL (int_and i j)) /\
  smallnum_app SmallOr i j = SOME (INL (int_or i j)) /\
  smallnum_app SmallXor i j = SOME (INL (int_xor i j)) /\
  smallnum_app SmallShift i j = SOME (INL (int_shift i j))
End

Definition bounded_smallnum_app_def:
  bounded_smallnum_app bound op i j =
    if semanticPrimitives$index_in_bounds bound i /\
       semanticPrimitives$index_in_bounds bound j then
      (case smallnum_app op i j of
       | NONE => NONE
       | SOME (INL n) => if semanticPrimitives$index_in_bounds bound n
                         then SOME (INL n) else NONE
       | SOME (INR b) => SOME (INR b))
    else NONE
End

Definition arch_smallnum_app_def:
  arch_smallnum_app aw op i j =
    if backend_common$is_smallnum aw i /\
       backend_common$is_smallnum aw j then
      (case smallnum_app op i j of
       | NONE => NONE
       | SOME (INL n) => if backend_common$is_smallnum aw n
                         then SOME (INL n) else NONE
       | SOME (INR b) => SOME (INR b))
    else NONE
End

Theorem index_in_bounds_NONE_is_smallnum:
  semanticPrimitives$index_in_bounds NONE i ==>
  backend_common$is_smallnum aw i
Proof
  Cases_on `aw`
  \\ simp [semanticPrimitivesTheory.index_in_bounds_def,
           backend_commonTheory.is_smallnum_def, asmTheory.arch_width_bits_def]
  \\ intLib.COOPER_TAC
QED

Theorem bounded_smallnum_app_arch:
  bounded_smallnum_app NONE op i j = SOME r ==>
  arch_smallnum_app aw op i j = SOME r
Proof
  rw [bounded_smallnum_app_def, arch_smallnum_app_def]
  \\ gvs [AllCaseEqs()]
  \\ imp_res_tac index_in_bounds_NONE_is_smallnum
  \\ gvs []
QED

Theorem index_in_bounds_mono:
  len <= len' /\ semanticPrimitives$index_in_bounds (SOME len) i ==>
  semanticPrimitives$index_in_bounds (SOME len') i
Proof
  simp [semanticPrimitivesTheory.index_in_bounds_def]
  \\ intLib.COOPER_TAC
QED

Theorem bounded_smallnum_app_mono:
  (!n. semanticPrimitives$index_in_bounds bound n ==>
       semanticPrimitives$index_in_bounds bound' n) /\
  bounded_smallnum_app bound op i j = SOME r ==>
  bounded_smallnum_app bound' op i j = SOME r
Proof
  rw [bounded_smallnum_app_def]
  \\ gvs [AllCaseEqs()]
  \\ res_tac
  \\ gvs []
QED

Definition state_cc_def:
  state_cc f cc =
    (\(state,cfg) prog.
       let (state1,prog1) = f state prog in
         case cc cfg prog1 of
         | NONE => NONE
         | SOME (code,data,cfg1) => SOME (code,data,state1,cfg1))
End

Definition pure_cc_def:
  pure_cc f cc =
    (\cfg prog.
       let prog1 = f prog in
         cc cfg prog1)
End

Definition state_co_def:
  state_co f co =
     (λn.
        (let
           ((state,cfg),progs) = co n ;
           (state1,progs) = f state progs
         in
           (cfg,progs)))
End

Theorem FST_state_co:
   FST (state_co f co n) = SND(FST(co n))
Proof
  rw[state_co_def,UNCURRY]
QED

Theorem SND_state_co:
   SND (state_co f co n) = SND (f (FST(FST(co n))) (SND(co n)))
Proof
  EVAL_TAC \\ pairarg_tac \\ fs[] \\ rw[UNCURRY]
QED

Theorem the_eqn:
  the x y = case y of NONE => x | SOME z => z
Proof
  Cases_on `y`>>rw[miscTheory.the_def]
QED

Theorem the_F_eq:
  the F opt = (?x. (opt = SOME x) /\ x)
Proof
  Cases_on `opt` >> rw[the_eqn]
QED

Definition pure_co_def:
  pure_co f = I ## f
End

Theorem SND_pure_co[simp]:
   SND (pure_co co x) = co (SND x)
Proof
  Cases_on`x` \\ EVAL_TAC
QED

Theorem FST_pure_co[simp]:
   FST (pure_co co x) = FST x
Proof
  Cases_on`x` \\ EVAL_TAC
QED

Theorem pure_co_comb_pure_co:
  pure_co f o pure_co g o co = pure_co (f o g) o co
Proof
  rw [FUN_EQ_THM, pure_co_def]
  \\ Cases_on `co x`
  \\ fs []
QED

Theorem pure_co_I:
  pure_co I = I
Proof
  fs [FUN_EQ_THM, FORALL_PROD, pure_co_def]
QED

Theorem pure_cc_I:
  pure_cc I = I
Proof
  fs [FUN_EQ_THM, FORALL_PROD, pure_cc_def]
QED

(* somewhat generic wrappers for defining standard properties about oracles *)

(* identifiers that appear in the initial state and in oracle steps
   increase monotonically in some sense. *)
Definition oracle_monotonic_def:
  oracle_monotonic (f : 'a -> 'b set) (R : 'b -> 'b -> bool) (S : 'b set)
    (orac : num -> 'a) =
    ((!i j x y. i < j /\ x IN f (orac i) /\ y IN f (orac j) ==> R x y)
        /\ (! i x y. x IN S /\ y IN f (orac i) ==> R x y))
End

val conjs = MATCH_MP quotientTheory.EQ_IMPLIES (SPEC_ALL oracle_monotonic_def)
  |> UNDISCH_ALL |> CONJUNCTS |> map DISCH_ALL

Theorem oracle_monotonic_step = hd conjs;
Theorem oracle_monotonic_init = hd (tl conjs);

Theorem oracle_monotonic_step2:
  oracle_monotonic f R St orac ⇒
     ∀i j x y. x ∈ f (orac i) ∧ y ∈ f (orac j) ∧ i < j ⇒ R x y
Proof
  metis_tac [oracle_monotonic_step]
QED

Theorem oracle_monotonic_subset:
  ((St' ⊆ St) /\ (!n. f' (co' n) ⊆ f (co n))) ==>
  oracle_monotonic f R St co ==>
  oracle_monotonic f' R St' co'
Proof
  fs [oracle_monotonic_def, SUBSET_DEF]
  \\ metis_tac []
QED

Theorem oracle_monotonic_shift_subset:
  ((St' ⊆ (IMAGE ((+) (i : num)) St ∪ count i)) /\
    (!n. f' (co' n) ⊆ (IMAGE ((+) i) (f (co n))))) ==>
  oracle_monotonic f (<) St co ==>
  oracle_monotonic f' (<) St' co'
Proof
  fs [oracle_monotonic_def]
  \\ rw []
  \\ fs [SUBSET_DEF]
  \\ rpt (first_x_assum (fn t => drule t \\ imp_res_tac t))
  \\ fs []
QED

Theorem oracle_monotonic_shift_seq:
  !i. (oracle_monotonic f R St co /\ i > 0 /\
    St' ⊆ f (co (i - 1)) ∪ St ==>
    oracle_monotonic f R St' (shift_seq i co)
  )
Proof
  rw [] \\ rw [oracle_monotonic_def]
  \\ fs [shift_seq_def]
  \\ imp_res_tac SUBSET_IMP
  \\ fs []
  \\ TRY (
    drule oracle_monotonic_step2
    \\ disch_then match_mp_tac
    \\ rpt (asm_exists_tac \\ fs [])
    \\ NO_TAC
  )
  \\ drule oracle_monotonic_init
  \\ disch_then match_mp_tac
  \\ rpt (asm_exists_tac \\ fs [])
QED

Theorem oracle_monotonic_DISJOINT_init:
  !i. oracle_monotonic f R St co /\ irreflexive R
    ==> DISJOINT St (f (co i))
Proof
  metis_tac [oracle_monotonic_init, irreflexive_def, IN_DISJOINT]
QED

(* check that an oracle with config values lists the config values that
   would be produced by the incremental compiler. *)
Definition is_state_oracle_def:
  is_state_oracle compile_inc_f co =
    (!n. FST (FST (co (SUC n)))
        = FST (compile_inc_f (FST (FST (co n))) (SND (co n))))
End

Theorem is_state_oracle_shift:
  is_state_oracle compile_inc_f co =
  (is_state_oracle compile_inc_f (shift_seq 1 co) /\
        FST (FST (co 1)) = FST (compile_inc_f (FST (FST (co 0))) (SND (co 0))))
Proof
  fs [is_state_oracle_def, shift_seq_def]
  \\ EQ_TAC \\ rw [] \\ fs [GSYM arithmeticTheory.ADD1]
  \\ full_simp_tac bool_ss [arithmeticTheory.ONE]
  \\ Cases_on `n`
  \\ fs []
QED

Theorem is_state_oracle_shift_imp:
  is_state_oracle compile_inc_f co ==>
  is_state_oracle compile_inc_f (shift_seq n co)
Proof
  rw [is_state_oracle_def, shift_seq_def]
  \\ fs [arithmeticTheory.ADD_CLAUSES]
QED

Theorem is_state_oracle_k:
  !k. is_state_oracle compile_inc_f co ==>
  ?st oth_st prog. co k = ((st, oth_st), prog)
    /\ FST (FST (co (SUC k))) = FST (compile_inc_f st prog)
Proof
  rw []
  \\ Cases_on `co k`
  \\ Cases_on `FST (co k)`
  \\ fs [is_state_oracle_def]
  \\ rfs []
QED

(* constructive combinators for building up the config part of an oracle *)

Definition syntax_to_full_oracle_def:
  syntax_to_full_oracle mk progs i = (mk progs i,progs i)
End

Definition state_orac_states_def:
  state_orac_states f st progs 0 = st /\
  state_orac_states f st progs (SUC n) =
    FST (f (state_orac_states f st progs n) (progs n))
End

Definition state_co_progs_def:
  state_co_progs f st orac = let
    states = state_orac_states f st orac;
  in \i. SND (f (states i) (orac i))
End

Definition add_state_co_def:
  add_state_co f st mk progs = let
    states = state_orac_states f st progs;
    next_progs = state_co_progs f st progs;
    next_orac = mk next_progs in
    (\i. (states i, next_orac i))
End

Theorem state_co_add_state_co:
  state_co f (syntax_to_full_oracle (add_state_co f st mk) progs)
    = syntax_to_full_oracle mk (state_co_progs f st progs)
Proof
  rw [FUN_EQ_THM]
  \\ fs [state_co_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ fs [syntax_to_full_oracle_def, add_state_co_def]
  \\ simp [state_co_progs_def]
QED

Definition pure_co_progs_def:
  pure_co_progs f (orac : num -> 'a) = f o orac
End

Theorem pure_co_syntax_to_full_oracle:
  pure_co f o (syntax_to_full_oracle (mk o pure_co_progs f) progs) =
    syntax_to_full_oracle mk (pure_co_progs f progs)
Proof
  rw [FUN_EQ_THM]
  \\ fs [pure_co_def, syntax_to_full_oracle_def, pure_co_progs_def]
QED

Theorem syntax_to_full_oracle_o_assoc:
  syntax_to_full_oracle (f o g o h) progs =
  syntax_to_full_oracle ((f o g) o h) progs
Proof
  simp_tac bool_ss [o_ASSOC]
QED

Theorem oracle_monotonic_SND_syntax_to_full:
  oracle_monotonic (f o SND) R St (syntax_to_full_oracle mk progs) =
  oracle_monotonic (f o SND) R St (I syntax_to_full_oracle I progs) /\
  oracle_monotonic (a o b o c) = oracle_monotonic ((a o b) o c)
Proof
  fs [oracle_monotonic_def, syntax_to_full_oracle_def]
QED

Theorem is_state_oracle_add_state_co:
  is_state_oracle f (syntax_to_full_oracle (add_state_co f st mk) progs)
Proof
  fs [is_state_oracle_def, syntax_to_full_oracle_def, add_state_co_def]
  \\ fs [state_orac_states_def]
  \\ metis_tac []
QED

Theorem syntax_oracle_unpack = LIST_CONJ (map GEN_ALL [
    pure_co_syntax_to_full_oracle, state_co_add_state_co,
    syntax_to_full_oracle_o_assoc,
    syntax_to_full_oracle_def, oracle_monotonic_SND_syntax_to_full,
    is_state_oracle_add_state_co])

Theorem FST_add_state_co_0:
  FST (add_state_co f st mk orac 0) = st
Proof
  simp [add_state_co_def, state_orac_states_def]
QED

Theorem state_orac_states_inv:
  P st /\
  (! st prog st' prog'. f_inc st prog = (st', prog') /\ P st ==> P st') ==>
  P (state_orac_states f_inc st orac i)
Proof
  rw []
  \\ Induct_on `i`
  \\ fs [state_orac_states_def]
  \\ fs [PAIR_FST_SND_EQ]
QED

Theorem oracle_monotonic_state_with_inv:
  !P n_f. P (FST (FST (orac 0))) /\
  (!x. x ∈ St ==> x < n_f (FST (FST (orac 0)))) /\
  (! st prog st' prog'. f_inc st prog = (st', prog') /\ P st ==>
    P st' /\ n_f st <= n_f st' /\
    (!cfg x. x ∈ f (cfg, prog') ==> n_f st <= x /\ x < n_f st')) /\
  is_state_oracle f_inc orac ==>
  oracle_monotonic f (<) (St : num set) (state_co f_inc orac)
Proof
  rw []
  \\ `!i. P (FST (FST (orac i))) /\
        (!j. j <= i ==> n_f (FST (FST (orac j))) <= n_f (FST (FST (orac i))))`
  by (
    Induct \\ fs [is_state_oracle_def]
    \\ fs [PAIR_FST_SND_EQ, LE]
    \\ rw [] \\ fs []
    \\ metis_tac [LESS_EQ_TRANS]
  )
  \\ fs [oracle_monotonic_def, is_state_oracle_def, state_co_def, UNCURRY]
  \\ fs [PAIR_FST_SND_EQ]
  \\ rw []
  \\ metis_tac [state_orac_states_def, LESS_LESS_EQ_TRANS,
        arithmeticTheory.LESS_OR, LESS_EQ_TRANS,
        arithmeticTheory.ZERO_LESS_EQ]
QED

Theorem oracle_monotonic_state_with_inv_init:
  !P n_f. f_inc st0 prog0 = (st, prog) /\ P st0 /\
  St ⊆ f (cfg, prog) /\ FST (FST (orac 0)) = st /\
  (! st prog st' prog'. f_inc st prog = (st', prog') /\ P st ==>
    P st' /\ n_f st <= n_f st' /\
    (!cfg x. x ∈ f (cfg, prog') ==> n_f st <= x /\ x < n_f st')) /\
  is_state_oracle f_inc orac ==>
  oracle_monotonic f (<) (St : num set) (state_co f_inc orac)
Proof
  rw []
  \\ match_mp_tac oracle_monotonic_state_with_inv
  \\ qexists_tac `P` \\ qexists_tac `n_f`
  \\ simp []
  \\ metis_tac [SUBSET_IMP]
QED

Theorem oracle_monotonic_state = oracle_monotonic_state_with_inv
  |> Q.SPEC `\x. T` |> SIMP_RULE bool_ss []

Theorem oracle_monotonic_state_init = oracle_monotonic_state_with_inv_init
  |> Q.SPEC `\x. T` |> SIMP_RULE bool_ss []

Definition restrict_zero_def:
  restrict_zero (labels : num # num -> bool) =
    {l | l ∈ labels ∧ SND l = 0}
End

Definition restrict_nonzero_def:
  restrict_nonzero (labels : num # num -> bool) =
    {l | l ∈ labels ∧ SND l ≠ 0}
End

Theorem restrict_nonzero_SUBSET:
  restrict_nonzero l ⊆ l
Proof
  rw[restrict_nonzero_def,SUBSET_DEF]
QED

Theorem restrict_nonzero_SUBSET_left:
  s ⊆ t ⇒
  restrict_nonzero s ⊆ t
Proof
  metis_tac[restrict_nonzero_SUBSET,SUBSET_TRANS]
QED

Theorem restrict_nonzero_left_union :
  restrict_nonzero s ⊆ a ∪ b ⇒
  restrict_nonzero s ⊆ restrict_nonzero a ∪ b
Proof
  rw[restrict_nonzero_def,SUBSET_DEF]
QED

Theorem restrict_nonzero_right_union :
  restrict_nonzero s ⊆ a ∪ b ⇒
  restrict_nonzero s ⊆ a ∪ restrict_nonzero b
Proof
  rw[restrict_nonzero_def,SUBSET_DEF]
QED

Theorem restrict_nonzero_mono:
  s ⊆ t ⇒
  restrict_nonzero s ⊆ restrict_nonzero t
Proof
 rw[restrict_nonzero_def,SUBSET_DEF]
QED

Theorem restrict_nonzero_BIGUNION:
  restrict_nonzero(BIGUNION ss) = BIGUNION (IMAGE restrict_nonzero ss)
Proof
  rw[restrict_nonzero_def,EXTENSION]>>
  rw[EQ_IMP_THM]
  >-
    (qexists_tac`{x | x ∈ s ∧ SND x ≠ 0}`>>
    simp[]>>
    qexists_tac`s`>>simp[])>>
  metis_tac[]
QED

Definition option_le_def[simp]:
  option_le _ NONE = T /\
  option_le NONE (SOME _) = F /\
  option_le (SOME n1) (SOME n2) = (n1 <= n2:num)
End

Theorem option_le_refl[simp]:
  !x. option_le x x
Proof
  Cases_on `x` \\ fs []
QED

Theorem option_le_SOME_0[simp]:
  option_le (SOME 0) x
Proof
  Cases_on `x` \\ fs []
QED

Theorem option_le_trans:
  !x y z. option_le x y /\ option_le y z ==> option_le x z
Proof
  Cases_on `x` \\ Cases_on `y` \\ Cases_on `z` \\ fs []
QED

Theorem option_le_max:
  option_le (OPTION_MAP2 MAX n m) x ⇔ option_le n x /\ option_le m x
Proof
  Cases_on `x` >> Cases_on `n` >> Cases_on `m` >> rw[]
QED

Theorem option_le_max_right:
  option_le x (OPTION_MAP2 MAX n m) ⇔ option_le x n \/ option_le x m
Proof
  Cases_on `x` >> Cases_on `n` >> Cases_on `m` >> rw[]
QED

Theorem option_add_comm:
  OPTION_MAP2 ($+) (n:num option) m = OPTION_MAP2 ($+) m n
Proof
  Cases_on `n` >> Cases_on `m` >> rw[]
QED

Theorem option_add_assoc:
  OPTION_MAP2 ($+) (n:num option) (OPTION_MAP2 ($+) m p)
  = OPTION_MAP2 ($+) (OPTION_MAP2 ($+) n m) p
Proof
  Cases_on `n` >> Cases_on `m` >>  Cases_on `p` >> rw[]
QED

Theorem option_le_eq_eqns:
  (option_le (OPTION_MAP2 $+ n m) (OPTION_MAP2 $+ n p)
   <=> (n = NONE \/ option_le m p)) /\
  (option_le (OPTION_MAP2 $+ n m) (OPTION_MAP2 $+ p n)
   <=> (n = NONE \/ option_le m p)) /\
  (option_le (OPTION_MAP2 $+ n m) (OPTION_MAP2 $+ p m)
   <=> (m = NONE \/ option_le n p)) /\
  (option_le (OPTION_MAP2 $+ n m) (OPTION_MAP2 $+ m p)
   <=> (m = NONE \/ option_le n p))
Proof
  Cases_on `n` >> Cases_on `m` >> Cases_on `p` >> rw[]
QED

Theorem option_map2_max_add:
  (OPTION_MAP2 $+ n (OPTION_MAP2 MAX m p) =
   OPTION_MAP2 MAX (OPTION_MAP2 $+ n m) (OPTION_MAP2 $+ n p)) /\
  (OPTION_MAP2 $+ (OPTION_MAP2 MAX m p) n =
   OPTION_MAP2 MAX (OPTION_MAP2 $+ m n) (OPTION_MAP2 $+ p n))
Proof
  Cases_on `n` >> Cases_on `m` >> Cases_on `p` >> rw[MAX_DEF]
QED

Theorem option_le_add:
  option_le n (OPTION_MAP2 $+ n m)
Proof
  Cases_on `n` >> Cases_on `m` >> rw[]
QED

Theorem OPTION_MAP2_MAX_COMM:
  OPTION_MAP2 MAX x y = OPTION_MAP2 MAX y x
Proof
  Cases_on `x` \\ Cases_on `y` \\ fs [MAX_DEF]
QED

Theorem OPTION_MAP2_MAX_ASSOC:
  OPTION_MAP2 MAX x (OPTION_MAP2 MAX y z) =
  OPTION_MAP2 MAX (OPTION_MAP2 MAX x y) z
Proof
  Cases_on `x` \\ Cases_on `y` \\ Cases_on `z` \\ fs [MAX_DEF]
QED

(* exported as simp rules by wordProps *)

Theorem PAIR_MAP_EQ_PAIR:
  (f ## g) p = (a,b) ⇔ ∃x y. p = (x,y) ∧ f x = a ∧ g y = b
Proof
  Cases_on `p` >> fs[] \\ eq_tac \\ gvs []
QED

Theorem OPTION_CASE_OPTION_MAP:
  (option_CASE (OPTION_MAP f a) e g) = option_CASE a e (λx. g (f x))
Proof
  Cases_on `a`
  >> fs[]
QED
