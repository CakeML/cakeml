(*
    This script defines Eval and other core definitions used by the
    translator. The theorems about Eval serve as an interface between
    the source semantics and the translator's automation.
*)
Theory ml_translator
Ancestors
  machine_ieee integer ml_prog ast semanticPrimitives semanticPrimitivesProps
  evaluateProps fpSem mlvector
  mlstring mlint evaluate
Libs
  packLib integer_wordSyntax preamble
  integer_wordSyntax[qualified]

Type state = ``:'ffi semanticPrimitives$state``

Overload True_ast[local] =
  “App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]”;

Overload False_ast[local] =
  “App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]”;

(* Definitions *)
Definition empty_state_def:
  empty_state = <|
    clock := 0;
    refs := empty_store;
    (* force the ffi state to unit
       the monadic translator must be used for FFI calls *)
    ffi := initial_ffi_state ARB ();
    next_type_stamp := 0;
    next_exn_stamp := 0;
    eval_state := NONE;
    ptr_eq_oracle := K (K F);
    eval_oracle := K (SOME «»,K (K (K 0)))|>
End

Definition build_state_def:
  build_state refs po =
    empty_state with <| refs := refs; ptr_eq_oracle := po |>
End

Definition Eval_def:
  Eval env exp P =
    !refs po. ?res refs' po'.
      eval_rel
        (build_state refs po) env exp
        (build_state (refs ++ refs') po') res /\
      P (res:v)
End

Definition AppReturns_def: (* think of this as a Hoare triple {P} cl {Q} *)
  AppReturns P cl Q =
    !v. P v ==>
      !refs po. ?env exp refs' po' u.
        do_opapp [cl;v] = SOME (env,exp) /\
        eval_rel (build_state refs po) env exp
                 (build_state (refs++refs') po') u /\
        Q u
End

Definition Arrow_def:
  Arrow a b =
    \f v. !x. AppReturns (a x) v (b (f x))
End

Overload "-->" = ``Arrow``

Definition Eq_def:
  Eq (abs:'a->v->bool) x =
    (\y v. (x = y) /\ abs y v)
End

Definition And_def:
  And a P x v = (P x /\ a (x:'a) (v:v))
End

Definition UNIT_TYPE_def:
  UNIT_TYPE (u:unit) (v:v) = (v = Conv NONE [])
End

Definition INT_def:
  INT i = \v:v. (v = Litv (IntLit i))
End

Definition NUM_def:
  NUM n = INT (& n)
End

Definition BOOL_def:
  BOOL b = \v:v. (v = Boolv b)
End

Definition WORD_def:
  WORD (w:'a word) =
    \v:v. dimindex (:'a) <= 64 /\
          (v = Litv (if dimindex (:'a) <= 8
                     then Word8 (w2w w << (8 - dimindex (:'a)))
                     else Word64 (w2w w << (64 - dimindex (:'a)))))
End

Definition FLOAT64_def:
  FLOAT64 (f:(52,11)float) =
    λv:v. v = Litv (Float64 (machine_ieee$float_to_fp64 f))
End

Definition CHAR_def:
  CHAR (c:char) = \v:v. (v = Litv (Char c))
End

Definition STRING_TYPE_def:
  STRING_TYPE s = \v:v. (v = Litv (StrLit s))
End

Theorem explode_eq:
  explode s = l <=> s = strlit l
Proof
  rw[EQ_IMP_THM]
  \\ rw[]
QED

Theorem eq_explode:
  l = explode s <=> s = strlit l
Proof
  rw[EQ_IMP_THM]
  \\ rw[]
QED

Definition HOL_STRING_TYPE_def:
  HOL_STRING_TYPE cs = STRING_TYPE (implode cs)
End

Definition CONTAINER_def:
  CONTAINER x = x
End

Definition TAG_def:
  TAG n x = x
End

Definition PRECONDITION_def:
  PRECONDITION b = (b:bool)
End

Definition PreImp_def:
  PreImp b1 b2 = (PRECONDITION b1 ==> b2)
End

Definition PreImpEval_def:
  PreImpEval b env code P = PreImp b (Eval env code P)
End

(* Theorems *)

Theorem build_state_simp[simp]:
  (build_state refs po).refs = refs ∧
  (build_state refs po).ptr_eq_oracle = po ∧
  (build_state refs po).clock = empty_state.clock ∧
  (build_state refs po).ffi = empty_state.ffi ∧
  (build_state refs po).next_type_stamp = empty_state.next_type_stamp ∧
  (build_state refs po).next_exn_stamp = empty_state.next_exn_stamp ∧
  (build_state refs po).eval_state = empty_state.eval_state
Proof
  fs [build_state_def]
QED

Theorem AppReturns_thm:
  AppReturns P cl Q ⇔
    ∀v. P v ⇒
        ∃env exp.
          do_opapp [cl;v] = SOME (env,exp) ∧
          ∀refs po.
            ∃refs' po' u.
              eval_rel (build_state refs po) env exp
                       (build_state (refs++refs') po') u ∧
              Q u
Proof
  fs [AppReturns_def] \\ eq_tac \\ rw []
  \\ first_x_assum drule
  \\ Cases_on ‘cl’ \\ fs [do_opapp_def,AllCaseEqs()]
  \\ rename [‘find_recfun x1 x2’]
  \\ Cases_on ‘find_recfun x1 x2’ \\ fs []
  \\ PairCases_on ‘x’ \\ fs []
  \\ rename [‘ALL_DISTINCT xx’]
  \\ Cases_on ‘ALL_DISTINCT xx’ \\ fs []
QED

local
  val Eval_lemma = prove(
    ``∀env exp P.
        Eval env exp P ⇔
         ∀refs po.
             ∃ck1 res refs' ck2 po'.
                 evaluate (empty_state with <|clock := ck1; refs := refs;
                                              ptr_eq_oracle := po|>)
                   env [exp] =
                 (empty_state with <|clock := ck2; refs := refs ⧺ refs';
                                     ptr_eq_oracle := po'|>,
                  Rval [res]) ∧ P res``,
     metis_tac [Eval_def |> SIMP_RULE (srw_ss())
                  [eval_rel_def,build_state_def,PULL_EXISTS]]);
in
  val Eval_rw = LIST_CONJ [evaluate_def, Eval_lemma, build_state_def]
end;

Theorem evaluate_empty_state_IMP:
   eval_rel (build_state s.refs s.ptr_eq_oracle) env exp
            (build_state (s.refs ++ refs') po') x ⇒
   eval_rel (s:'ffi state) env exp
            (s with <| refs := s.refs ++ refs'; ptr_eq_oracle := po' |>) x
Proof
  rw [eval_rel_def]
  \\ dxrule_then (qspec_then `s` mp_tac) evaluatePropsTheory.evaluate_ffi_etc_intro
  \\ simp [empty_state_def,build_state_def]
  \\ ‘s with ptr_eq_oracle := s.ptr_eq_oracle = s’ by
       simp [state_component_equality]
  \\ simp []
QED

Theorem Eval_Arrow:
    Eval env x1 ((a --> b) f) ==>
    Eval env x2 (a x) ==>
    Eval env (App Opapp [x1;x2]) (b (f x))
Proof
  rw[Eval_rw,Arrow_def,AppReturns_def]
  \\ pop_assum (qspecl_then [`refs`,`po`] strip_assume_tac) \\ fs []
  \\ drule evaluate_add_to_clock
  \\ first_x_assum (qspecl_then [`refs ++ refs'`,`po'`] strip_assume_tac) \\ fs []
  \\ drule evaluate_add_to_clock
  \\ first_x_assum drule
  \\ disch_then (qspecl_then [`refs ++ refs' ++ refs''`,`po''`] strip_assume_tac)
  \\ fs [eval_rel_def]
  \\ disch_then (qspec_then `ck2+1+ck1''` strip_assume_tac)
  \\ disch_then (qspec_then `ck1'+1+ck1''` strip_assume_tac) \\ fs []
  \\ qexists_tac `ck1+ck1'+1+ck1''` \\ fs []
  \\ fs [evaluateTheory.dec_clock_def,eval_rel_def]
  \\ ntac 2 (pop_assum kall_tac)
  \\ drule evaluate_add_to_clock \\ fs []
  \\ fs [empty_state_def,state_component_equality]
QED

Theorem Eval_Fun:
   (!v x. a x v ==> Eval (write name v env) body (b ((f:'a->'b) x))) ==>
    Eval env (Fun name body) ((a --> b) f)
Proof
  rw[Eval_rw,Arrow_def,AppReturns_def]
  \\ fs [empty_state_def,state_component_equality]
  \\ rw [] \\ first_x_assum drule
  \\ disch_then (qspec_then `refs` strip_assume_tac)
  \\ fs [do_opapp_def,eval_rel_def,PULL_EXISTS]
  \\ metis_tac [write_def]
QED

Theorem Eval_Fun_Eq:
   (!v. a x v ==> Eval (write name v env) body (b (f x))) ==>
    Eval env (Fun name body) ((Eq a x --> b) f)
Proof
  rw[Eval_rw,Arrow_def,AppReturns_def]
  \\ fs [empty_state_def,state_component_equality,Eq_def]
  \\ rw [] \\ first_x_assum drule
  \\ disch_then (qspec_then `refs` strip_assume_tac)
  \\ fs [do_opapp_def,eval_rel_def,PULL_EXISTS]
  \\ metis_tac [write_def]
QED

Theorem And_IMP_Eq:
   Eval env exp ((And a P --> b) f) ==>
    (P x ==> Eval env exp ((Eq a x --> b) f))
Proof
  fs [Eval_rw,Arrow_def,AppReturns_def,And_def,Eq_def] \\ metis_tac []
QED

Theorem Eq_IMP_And:
   (!x. P x ==> Eval env (Fun name exp) ((Eq a x --> b) f)) ==>
    Eval env (Fun name exp) ((And a P --> b) f)
Proof
  simp[Eval_rw,Arrow_def,AppReturns_def,And_def,Eq_def]
  \\ fs[state_component_equality]
QED

Theorem Eval_Fun_And:
   (!v x. P x ==> a x v ==> Eval (write name v env) body (b (f x))) ==>
    Eval env (Fun name body) ((And a P --> b) f)
Proof
  fs [GSYM And_def,AND_IMP_INTRO]
  \\ rw [] \\ match_mp_tac Eval_Fun \\ simp []
QED

Theorem Eval_Let:
   Eval env exp (a res) /\
    (!v. a res v ==> Eval (write name v env) body (b (f res))) ==>
    Eval env (Let (SOME name) exp body) (b (LET f res))
Proof
  rw[Eval_rw,write_def]
  \\ last_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ drule evaluate_add_to_clock
  \\ first_x_assum drule
  \\ disch_then (qspecl_then [`refs++refs'`,`po'`] strip_assume_tac)
  \\ drule evaluate_add_to_clock
  \\ disch_then (qspec_then `ck2` strip_assume_tac)
  \\ disch_then (qspec_then `ck1'` strip_assume_tac)
  \\ fs [] \\ qexists_tac `ck1+ck1'`
  \\ fs [namespaceTheory.nsOptBind_def]
  \\ fs [empty_state_def,state_component_equality]
QED

Theorem Eval_Var_general:
   P v ==> !iden. nsLookup env.v iden = SOME v ==> Eval env (Var iden) P
Proof
  fs [Eval_rw,state_component_equality]
QED

Theorem Eval_Var_Short:
   P v ==> !name env.
               (nsLookup env.v (Short name) = SOME v) ==>
               Eval env (Var (Short name)) P
Proof
  fs [Eval_Var_general]
QED

Theorem Eval_Var_Long:
   P v ==> !m name env.
               (nsLookup env.v (Long m (Short name)) = SOME v) ==>
               Eval env (Var (Long m (Short name))) P
Proof
  fs [Eval_Var_general]
QED

Theorem Eval_Var_SWAP_ENV:
   !env1.
      Eval env1 (Var (Short name)) P /\
      (lookup_var name env = lookup_var name env1) ==>
      Eval env (Var (Short name)) P
Proof
  fs [FORALL_PROD,lookup_var_def,Eval_rw]
QED

Definition LOOKUP_VAR_def:
  LOOKUP_VAR name env x = (lookup_var name env = SOME x)
End

Theorem LOOKUP_VAR_THM:
   LOOKUP_VAR name env x ==> Eval env (Var (Short name)) ($= x)
Proof
  fs [FORALL_PROD,lookup_var_def,Eval_rw,LOOKUP_VAR_def]
  \\ fs [state_component_equality]
QED

Theorem LOOKUP_VAR_SIMP:
   LOOKUP_VAR name (write x v  env) y =
    if x = name then (v = y) else LOOKUP_VAR name env y
Proof
  simp [LOOKUP_VAR_def,write_def,lookup_var_def] \\ rw []
QED

Theorem Eval_Val_INT:
   !n. Eval env (Lit (IntLit n)) (INT n)
Proof
  simp [Eval_rw,state_component_equality,INT_def]
QED

Theorem Eval_Val_NUM:
   !n. Eval env (Lit (IntLit (&n))) (NUM n)
Proof
  simp [Eval_rw,state_component_equality,INT_def,NUM_def]
QED

Theorem Eval_Val_UNIT:
   Eval env (Con NONE []) (UNIT_TYPE ())
Proof
  simp [Eval_rw,state_component_equality,UNIT_TYPE_def]
  \\ fs [EVAL ``do_con_check env.c NONE 0``,state_component_equality,
         EVAL ``build_conv env.c NONE []``]
QED

Theorem Eval_Val_BOOL_T:
   Eval env True_ast (BOOL T)
Proof
  fs [Eval_rw,do_app_def,empty_state_def,state_component_equality,
      do_test_def,dest_Litv_def,BOOL_def]
QED

Theorem Eval_Val_BOOL_F:
   Eval env False_ast (BOOL F)
Proof
  fs [Eval_rw,do_app_def,empty_state_def,state_component_equality,
      do_test_def,dest_Litv_def,BOOL_def]
QED

Theorem Eval_Val_CHAR:
   !c. Eval env (Lit (Char c)) (CHAR c)
Proof
  fs [Eval_rw,empty_state_def,state_component_equality,CHAR_def]
QED

Theorem Eval_Val_STRING:
   !s. Eval env (Lit (StrLit s)) (STRING_TYPE s)
Proof
  fs [Eval_rw,empty_state_def,state_component_equality,STRING_TYPE_def]
QED

Theorem Eval_Val_WORD:
   !w:'a word.
    dimindex(:'a) ≤ 64 ⇒
    Eval env (Lit (if dimindex(:'a) ≤ 8
                   then Word8 (w2w w << (8-dimindex(:'a)))
                   else Word64 (w2w w << (64-dimindex(:'a)))))
             (WORD w)
Proof
  simp [WORD_def,Eval_rw,state_component_equality]
QED

Theorem Eval_Val_FLOAT64:
  ∀f : (52,11) float.
    Eval env (Lit (Float64 (float_to_fp64 f))) (FLOAT64 f)
Proof
  simp[FLOAT64_def, Eval_rw, state_component_equality]
QED

(* Equality *)

Definition no_closures_def:
  (no_closures (Conv _ vs) = EVERY no_closures vs) /\
  (no_closures (Vectorv vs) = EVERY no_closures vs) /\
  (no_closures (Closure _ _ _) = F) /\
  (no_closures (Recclosure _ _ _) = F) /\
  (no_closures (Env _ _) = F) /\
  (no_closures _ = T)
Termination
  WF_REL_TAC `measure v_size` \\ REPEAT STRIP_TAC
  \\ Induct_on `vs` \\ FULL_SIMP_TAC (srw_ss()) [MEM]
  \\ REPEAT STRIP_TAC \\ FULL_SIMP_TAC (srw_ss()) [MEM,v_size_def]
  \\ DECIDE_TAC
End

Definition types_match_def:
  (types_match (Litv l1) (Litv l2) = lit_same_type l1 l2) /\
  (types_match (Loc b1 l1) (Loc b2 l2) = (b1 ∧ b2)) /\
  (types_match (Conv cn1 vs1) (Conv cn2 vs2) =
    (ctor_same_type cn1 cn2 /\ ((cn1 = cn2) ⇒ types_match_list vs1 vs2))) /\
  (types_match _ _ = F) /\
  (types_match_list [] [] = T) /\
  (types_match_list (v1::vs1) (v2::vs2) =
    (types_match v1 v2 /\ types_match_list vs1 vs2)) /\
(* We could change this case to T, or change the semantics to have a type error
 * when equality reaches unequal-length lists *)
  (types_match_list _ _ = F)
End

Definition EqualityType_def:
  EqualityType (abs:'a->v->bool) <=>
    (!x1 v1. abs x1 v1 ==> no_closures v1) /\
    (!x1 v1 x2 v2. abs x1 v1 /\ abs x2 v2 ==> ((v1 = v2) = (x1 = x2))) /\
    (!x1 v1 x2 v2. abs x1 v1 /\ abs x2 v2 ==> types_match v1 v2)
End

Theorem LSL_n2w_eq[local]:
  a < 2 ** (dimindex (:'a) - n) /\ b < 2 ** (dimindex (:'a) - n) /\
    n <= dimindex (:'a) ==>
  ((n2w a ≪ n) = ((n2w b : 'a word) ≪ n) <=> a = b)
Proof
  rw [WORD_MUL_LSL, word_mul_n2w]
  \\ qsuff_tac `(a * 2 ** n) < dimword (:'a) /\ (b * 2 ** n) < dimword (:'a)`
  \\ simp []
  \\ qsuff_tac `(2 : num) ** dimindex(:'a) = (2 ** (dimindex (:α) − n)) * (2 ** n)`
  \\ simp_tac bool_ss [dimword_def]
  \\ simp []
  \\ simp [GSYM EXP_ADD]
QED

Theorem EqualityType_NUM_BOOL:
  EqualityType NUM /\ EqualityType INT /\
  EqualityType BOOL /\ EqualityType WORD /\
  EqualityType CHAR /\ EqualityType STRING_TYPE /\
  EqualityType UNIT_TYPE /\ EqualityType HOL_STRING_TYPE /\
  EqualityType WORD /\ EqualityType FLOAT64
Proof
  EVAL_TAC \\ fs [no_closures_def, float_to_fp64_11,
    types_match_def, lit_same_type_def,
    stringTheory.ORD_11,mlstringTheory.explode_11]
  \\ SRW_TAC [] [] \\ EVAL_TAC
  \\ fs [w2w_def] \\ Cases_on `x1`
  \\ fs[STRING_TYPE_def] \\ EVAL_TAC
  \\ Cases_on `x2` \\ fs[STRING_TYPE_def] \\ EVAL_TAC
  \\ DEP_REWRITE_TAC [LSL_n2w_eq]
  \\ simp [GSYM dimword_def]
QED

Definition EqualityType_at_def:
  EqualityType_at (abs:'a->v->bool) x <=>
    (!v. abs x v ==> no_closures v) /\
    (!v x2 v2. abs x v /\ abs x2 v2 ==> ((v = v2) = (x = x2))) /\
    (!v x2 v2. abs x v /\ abs x2 v2 ==> types_match v v2)
End

Theorem EqualityType_eq_at:
  EqualityType TY = (!x. EqualityType_at TY x)
Proof
  simp [EqualityType_def, EqualityType_at_def]
  \\ metis_tac []
QED

Theorem EqualityType_at_eq_Case_rearranged:
  EqualityType_at TY x <=>
  !y vx vy. Case (x, y, vx, vy) ==>
  TY x vx /\ TY y vy ==>
  (x = y ==> vx = vy ==> no_closures vx)
        /\ (vx = vy <=> x = y) /\ types_match vx vy
Proof
  fs [EqualityType_at_def, markerTheory.Case_def] \\ metis_tac []
QED

(* If the values of a type carry the position of their constructor in their
   stamp, only values with the same constructor need to be compared. *)
Theorem EqualityType_at_split_ctor:
  (!z vz. TY z vz ==> ?s vs. vz = Conv (SOME (TypeStamp s tn (pos z))) vs) ==>
  (EqualityType_at TY x <=>
   !y vx vy. pos y = pos x ==> Case (x, y, vx, vy) ==>
   TY x vx /\ TY y vy ==>
   (x = y ==> vx = vy ==> no_closures vx)
         /\ (vx = vy <=> x = y) /\ types_match vx vy)
Proof
  strip_tac
  \\ rewrite_tac [EqualityType_at_eq_Case_rearranged, markerTheory.Case_def]
  \\ eq_tac \\ strip_tac \\ rpt gen_tac
  >- (strip_tac \\ first_x_assum (qspecl_then [‘y’,‘vx’,‘vy’] ACCEPT_TAC))
  \\ Cases_on ‘pos y = pos x’
  >- (first_x_assum (qspecl_then [‘y’,‘vx’,‘vy’] mp_tac)
      \\ asm_rewrite_tac [])
  \\ strip_tac
  \\ ‘x ≠ y’ by (strip_tac \\ gvs [])
  \\ qpat_x_assum ‘∀z vz. _’ (fn sh =>
       qpat_assum ‘TY x vx’ (strip_assume_tac o MATCH_MP sh)
       \\ qpat_assum ‘TY y vy’ (strip_assume_tac o MATCH_MP sh))
  \\ gvs [types_match_def, ctor_same_type_def, same_type_def]
QED

Theorem EqualityType_def_rearranged:
   EqualityType abs = (!x y vx vy. abs x vx /\ abs y vy
    ==> (x = y ==> vx = vy ==> no_closures vx)
        /\ (vx = vy <=> x = y) /\ types_match vx vy)
Proof
  fs [EqualityType_def] \\ metis_tac []
QED

Theorem EqualityType_from_ONTO:
   (!a. ?r. (a = num2a r) ∧ r < (N : num))
    ==> (!TY stamps stn. (GENLIST (\n v. TY (num2a n) v) N
                = MAPi (\pos st v. v = Conv (SOME (TypeStamp st stn pos)) []) stamps)
        ==> ALL_DISTINCT stamps
        ==> EqualityType TY)
Proof
  rpt strip_tac
  \\ fs [EqualityType_def_rearranged]
  \\ rpt GEN_TAC
  \\ FIRST_X_ASSUM (fn a => ((dest_exists o snd o dest_forall o concl) a;
        ASSUME_TAC (CONJ (Q.SPEC `x` a) (Q.SPEC `y` a))))
  \\ fs []
  \\ FIRST_X_ASSUM (fn a => MP_TAC (LIST_CONJ [Q.AP_TERM `LENGTH` a,
        Q.AP_TERM `EL r` a, Q.AP_TERM `EL r'` a]))
  \\ fs [EL_MAPi, satTheory.AND_IMP, FUN_EQ_THM, no_closures_def,
        types_match_def, ctor_same_type_def, listTheory.EL_ALL_DISTINCT_EL_EQ,
        same_type_def]
  \\ metis_tac (map TypeBase.one_one_of [``:stamp``, ``:'a option``, ``: v``])
QED

Theorem EqualityType_from_ONTO_Exn:
   (!a. ?r. (a = num2a r) ∧ r < (N : num))
    ==> (!TY stamps. (GENLIST (\n v. TY (num2a n) v) N
                = MAP (\st v. v = Conv (SOME (ExnStamp st)) []) stamps)
        ==> ALL_DISTINCT stamps
        ==> EqualityType TY)
Proof
  rpt strip_tac
  \\ fs [EqualityType_def_rearranged]
  \\ rpt GEN_TAC
  \\ FIRST_X_ASSUM (fn a => ((dest_exists o snd o dest_forall o concl) a;
        ASSUME_TAC (CONJ (Q.SPEC `x` a) (Q.SPEC `y` a))))
  \\ fs []
  \\ FIRST_X_ASSUM (fn a => MP_TAC (LIST_CONJ [Q.AP_TERM `LENGTH` a,
        Q.AP_TERM `EL r` a, Q.AP_TERM `EL r'` a]))
  \\ fs [EL_MAP, satTheory.AND_IMP, FUN_EQ_THM, no_closures_def,
        types_match_def, ctor_same_type_def, listTheory.EL_ALL_DISTINCT_EL_EQ,
        same_type_def]
  \\ metis_tac (map TypeBase.one_one_of [``:stamp``, ``:'a option``, ``: v``])
QED

Definition UNIT_v_def:
  UNIT_v (u : unit) = (Conv NONE [])
End

Definition INT_v_def:
  INT_v i = Litv (IntLit i)
End

Definition NUM_v_def:
  NUM_v n = INT_v (& n)
End

Definition BOOL_v_def:
  BOOL_v b = Boolv b
End

Definition WORD_v_def:
  WORD_v (w:'a word) =
    if dimindex (:'a) <= 8
    then Litv (Word8 (w2w w << (8 - dimindex (:'a))))
    else if dimindex (:'a) <= 64
    then Litv (Word64 (w2w w << (64 - dimindex (:'a))))
    else Conv NONE []
End

Definition CHAR_v_def:
  CHAR_v (c:char) = Litv (Char c)
End

Definition STRING_v_def:
  STRING_v s = Litv (StrLit s)
End

Definition HOL_STRING_v_def:
  HOL_STRING_v cs = STRING_v (implode cs)
End

Theorem types_match_list_REPLICATE[local]:
  !n m. types_match_list (REPLICATE n x) (REPLICATE m y) =
  (n = m /\ (0 < n ==> types_match x y))
Proof
  Induct \\ simp [] \\ Cases \\ simp [types_match_def]
  \\ metis_tac []
QED

(* nearly all types with equality will be fully representable within v *)
Definition IsTypeRep_def:
  IsTypeRep f R <=> (!x. R x (f x : v))
End

Theorem IsTypeRep_EqualityType_Unique:
  EqualityType R ==> IsTypeRep f R ==> IsTypeRep g R ==>
  g = f
Proof
  rw [EqualityType_def, FUN_EQ_THM]
  \\ rpt (first_x_assum (qspecl_then [`x`, `f x`, `x`, `g x`] mp_tac))
  \\ fs [IsTypeRep_def]
QED

Theorem IsTypeRep_EqualityType_INJ:
  EqualityType R ==> IsTypeRep f R ==> INJ f UNIV UNIV
Proof
  rw [EqualityType_def, pred_setTheory.INJ_DEF]
  \\ rpt (first_x_assum (qspecl_then [`x`, `f x`, `y`, `f y`] mp_tac))
  \\ fs [IsTypeRep_def]
QED

Definition DUMMY_TYPE_REP_v:
  DUMMY_TYPE_REP_v x = UNIT_v ()
End

Theorem IsTypeRep_NUM_BOOL:
  IsTypeRep NUM_v NUM /\ IsTypeRep INT_v INT /\
  IsTypeRep BOOL_v BOOL /\
  IsTypeRep CHAR_v CHAR /\
  IsTypeRep UNIT_v UNIT_TYPE /\
  IsTypeRep STRING_v STRING_TYPE /\
  IsTypeRep HOL_STRING_v HOL_STRING_TYPE /\
  (dimindex (:'a) <= 64 ==> IsTypeRep WORD_v (WORD : 'a word -> v -> bool))
Proof
  simp [] \\ EVAL_TAC \\ simp []
  \\ rpt (conj_tac ORELSE disch_tac)
  \\ Cases
  \\ EVAL_TAC
  \\ rw []
QED

Theorem types_match_list_length:
   !vs1 vs2. types_match_list vs1 vs2 ==> LENGTH vs1 = LENGTH vs2
Proof
  Induct \\ Cases_on`vs2` \\ rw[types_match_def]
QED

Theorem type_match_implies_do_eq_succeeds:
  (!v1 v2. types_match v1 v2 ==> (do_eq v1 v2 = Eq_val (v1 = v2))) /\
  (!vs1 vs2.
     types_match_list vs1 vs2 ==> (do_eq_list vs1 vs2 = Eq_val (vs1 = vs2)))
Proof
  ho_match_mp_tac do_eq_ind
  \\ rw [do_eq_def, types_match_def]
  \\ imp_res_tac types_match_list_length
  \\ fs[] \\ Cases_on`cn1=cn2`\\fs[]
  \\ imp_res_tac types_match_list_length
QED

Theorem do_eq_succeeds[local]:
  (!a x1 v1 x2 v2. EqualityType a /\ a x1 v1 /\ a x2 v2 ==>
                   (do_eq v1 v2 = Eq_val (x1 = x2)))
Proof
  rw [EqualityType_def]
 \\ res_tac
 \\ imp_res_tac type_match_implies_do_eq_succeeds
 \\ Cases_on `v1 = v2`
 \\ fs []
QED

Theorem empty_state_with_refs_eq[local]:
  empty_state with refs := r =
   s2 with <| refs := r'; ffi := f |> ⇔
   ∃refs ffi.
   s2 = empty_state with <| refs := refs; ffi := ffi |> ∧
   r' = r ∧ f = empty_state.ffi
Proof
  rw[state_component_equality,EQ_IMP_THM]
QED

Theorem empty_state_with_ffi_elim[local]:
  empty_state with <| refs := r; ffi := empty_state.ffi |> =
    empty_state with refs := r
Proof
  rw[state_component_equality]
QED

val Eval2_tac =
  first_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ drule evaluate_add_to_clock
  \\ first_x_assum (qspecl_then [`refs++refs'`,`po'`] strip_assume_tac)
  \\ drule evaluate_add_to_clock
  \\ disch_then (qspec_then `ck2` strip_assume_tac)
  \\ disch_then (qspec_then `ck1'` strip_assume_tac)
  \\ fs [] \\ qexists_tac `ck1+ck1'` \\ fs [];

Theorem Eval_Equality:
   Eval env x1 (a y1) /\ Eval env x2 (a y2) ==>
    EqualityType a ==>
    Eval env (App Equality [x1;x2]) (BOOL (y1 = y2))
Proof
  simp [Eval_rw,BOOL_def] \\ rw []
  \\ Eval2_tac
  \\ fs [do_app_def] \\ imp_res_tac do_eq_succeeds \\ fs []
  \\ rw[state_component_equality]
QED

Definition ptr_eq_def:
  ptr_eq x y = (x = y:'a)
End

(* PtrEq returns some boolean c, and if c holds the arguments are equal *)
Theorem Eval_PtrEq_guard[local]:
  Eval env x1 (a y1) /\ Eval env x2 (a y2) ==>
  EqualityType a ==>
  Eval env (App PtrEq [x1;x2]) (λv. ∃c. v = Boolv c ∧ (c ⇒ y1 = y2))
Proof
  simp [Eval_rw] \\ rw []
  \\ Eval2_tac
  \\ imp_res_tac do_eq_succeeds \\ fs []
  \\ rw [state_component_equality]
QED

(* If whose guard is only known to satisfy R *)
Theorem Eval_If_guard[local]:
  Eval env x1 (λv. ∃c. v = Boolv c ∧ R c) /\
  (∀c. R c ⇒ Eval env (if c then x2 else x3) (b t)) ==>
  Eval env (If x1 x2 x3) (b t)
Proof
  rw [Eval_rw]
  \\ last_x_assum (qspecl_then [‘refs’,‘po’] strip_assume_tac)
  \\ first_x_assum drule \\ strip_tac
  \\ first_x_assum (qspecl_then [‘refs ++ refs'’,‘po'’] strip_assume_tac)
  \\ qpat_x_assum ‘evaluate _ env [x1] = _’ assume_tac
  \\ drule_then (qspec_then ‘ck1'’ mp_tac) evaluate_add_to_clock
  \\ qpat_x_assum ‘evaluate _ env [if c then x2 else x3] = _’ assume_tac
  \\ drule_then (qspec_then ‘ck2’ mp_tac) evaluate_add_to_clock
  \\ rw []
  \\ qexists_tac ‘ck1 + ck1'’ \\ gvs [do_if_def, Boolv_def]
  \\ rw [state_component_equality]
QED

Theorem Eval_PtrEq:
  Eval env x1 (a y1) /\ Eval env x2 (a y2) /\ Eval env e1 (b t1) /\ Eval env e2 (b t2) ==>
  EqualityType a /\ (y1 = y2 ⇒ t1 = t2) ==>
  Eval env (If (App PtrEq [x1;x2]) e1 e2) (b (if ptr_eq y1 y2 then t1 else t2))
Proof
  rpt strip_tac
  \\ irule Eval_If_guard
  \\ qexists_tac ‘λc. c ⇒ y1 = y2’ \\ BETA_TAC
  \\ conj_tac >- (rw [ptr_eq_def] \\ gvs [])
  \\ irule Eval_PtrEq_guard \\ qexists_tac ‘a’ \\ simp []
QED

(* Guards that may give false negatives, composable with andalso *)
Theorem Eval_PtrEq_test:
  Eval env x1 (a y1) /\ Eval env x2 (a y2) ==>
  EqualityType a ==>
  Eval env (App PtrEq [x1;x2])
    (\v. ?c. v = Boolv c /\ (c ==> ptr_eq y1 y2))
Proof
  rewrite_tac [ptr_eq_def]
  \\ MATCH_ACCEPT_TAC Eval_PtrEq_guard
QED

Theorem Eval_Bool_guard:
  Eval env e (BOOL p) ==>
  Eval env e (\v. ?c. v = Boolv c /\ (c ==> p))
Proof
  rw [Eval_def, BOOL_def]
  \\ first_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ asm_exists_tac \\ simp []
QED

Theorem Eval_And_guard:
  Eval env e1 (\v. ?c. v = Boolv c /\ (c ==> p)) /\
  Eval env e2 (\v. ?c. v = Boolv c /\ (c ==> q)) ==>
  Eval env (Log Andalso e1 e2)
    (\v. ?c. v = Boolv c /\ (c ==> p /\ q))
Proof
  rw [Eval_rw]
  \\ last_x_assum assume_tac
  \\ Eval2_tac
  \\ qmatch_asmsub_rename_tac `guard_value ==> p`
  \\ Cases_on `guard_value`
  \\ fs [EVAL ``do_log Andalso (Boolv T) e2``,
         EVAL ``do_log Andalso (Boolv F) e2``, state_component_equality]
  \\ qexists_tac `F` \\ simp [EVAL ``Boolv F``]
QED

Theorem Eval_PtrEq_If:
  (a1 ==> Eval env e (\v. ?c. v = Boolv c /\ (c ==> p))) /\
  (a2 ==> Eval env e1 (b t1)) /\ (a3 ==> Eval env e2 (b t2)) ==>
  (p ==> t1 = t2) ==>
  (a1 /\ (CONTAINER p ==> a2) /\ a3 ==>
   Eval env (If e e1 e2) (b (if p then t1 else t2)))
Proof
  rw [CONTAINER_def]
  \\ irule Eval_If_guard
  \\ qexists_tac ‘λc. c ⇒ p’
  \\ rw [] \\ gvs []
QED

(* booleans *)

Theorem Eval_Or:
   (a1 ==> Eval env x1 (BOOL b1)) /\
   (a2 ==> Eval env x2 (BOOL b2))
   ==>
   (a1 /\ (~CONTAINER b1 ==> a2) ==>
    Eval env (Log Orelse x1 x2) (BOOL (b1 \/ b2)))
Proof
  Cases_on `b1`
  \\ rw[Eval_rw,BOOL_def,CONTAINER_def] \\ fs []
  THEN1
   (pop_assum kall_tac
    \\ pop_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
    \\ qexists_tac `ck1`
    \\ fs [EVAL``do_log Orelse (Boolv T) x``]
    \\ fs [EVAL``Boolv T``,state_component_equality])
  \\ last_x_assum assume_tac
  \\ Eval2_tac
  \\ fs [EVAL``do_log Orelse (Boolv F) x``]
  \\ fs [EVAL``Boolv F``,state_component_equality]
QED

Theorem Eval_And:
   (a1 ==> Eval env x1 (BOOL b1)) /\
   (a2 ==> Eval env x2 (BOOL b2))
   ==>
   (a1 /\ (CONTAINER b1 ==> a2) ==>
    Eval env (Log Andalso x1 x2) (BOOL (b1 /\ b2)))
Proof
  reverse (Cases_on `b1`)
  \\ rw[Eval_rw,BOOL_def,CONTAINER_def] \\ fs []
  THEN1
   (pop_assum kall_tac
    \\ pop_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
    \\ qexists_tac `ck1`
    \\ fs [EVAL``do_log Andalso (Boolv F) x``]
    \\ fs [EVAL``Boolv F``,state_component_equality])
  \\ last_x_assum assume_tac
  \\ Eval2_tac
  \\ fs [EVAL``do_log Andalso (Boolv T) x``]
  \\ fs [EVAL``Boolv F``,state_component_equality]
QED

Theorem Eval_If:
   (a1 ==> Eval env x1 (BOOL b1)) /\
   (a2 ==> Eval env x2 (a b2)) /\
   (a3 ==> Eval env x3 (a b3))
   ==>
   (a1 /\ (CONTAINER b1 ==> a2) /\ (~CONTAINER b1 ==> a3) ==>
    Eval env (If x1 x2 x3) (a (if b1 then b2 else b3)))
Proof
  rw[Eval_rw,BOOL_def,CONTAINER_def] \\ fs []
  \\ qpat_x_assum `_ ==> _` kall_tac
  \\ last_x_assum assume_tac
  \\ Eval2_tac
  \\ fs [EVAL``do_if (Boolv T) x y``,EVAL``do_if (Boolv F) x y``,
         state_component_equality]
QED

Theorem Eval_Bool_Not:
  Eval env x1 (BOOL b1) ==>
  Eval env (App (Arith Not BoolT) [x1]) (BOOL (~b1))
Proof
  rw[Eval_rw,BOOL_def,do_app_def,do_arith_def]
  \\ pop_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ qexists_tac `ck1` \\ fs [empty_state_def]
  \\ Cases_on `b1`
  \\ fs [check_type_def,dest_Litv_def,check_type_def,do_eq_def,Boolv_def,
         ctor_same_type_def,same_type_def]
QED

Theorem Eval_Implies:
  Eval env x1 (BOOL b1) ==>
  Eval env x2 (BOOL b2) ==>
  Eval env (If x1 x2 True_ast) (BOOL (b1 ==> b2))
Proof
  reverse (Cases_on `b1`)
  \\ rw[Eval_rw,BOOL_def,CONTAINER_def] \\ fs []
  >-
   (last_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
    \\ qexists_tac `ck1` \\ fs [EVAL ``do_if (Boolv F) x2 x1``]
    \\ fs [Eval_rw,do_app_def,state_component_equality,do_test_def,dest_Litv_def])
  \\ last_x_assum assume_tac \\ Eval2_tac
  \\ fs [EVAL ``do_if (Boolv T) x2 x1``,state_component_equality]
QED

Theorem Eval_BOOL_EQ:
  Eval env x1 (BOOL b1) ==>
  Eval env x2 (BOOL b2) ==>
  Eval env (App (Test Equal BoolT) [x1; x2]) (BOOL (b1 = b2))
Proof
  simp [Eval_rw,BOOL_def] \\ rw []
  \\ Eval2_tac
  \\ fs [do_app_def,do_test_def] \\ imp_res_tac do_eq_succeeds \\ fs []
  \\ fs [check_type_def]
  \\ Cases_on `b1` \\ Cases_on `b2`
  \\ gvs [Boolv_def,do_eq_def]
  \\ rw[state_component_equality]
  \\ fs [ctor_same_type_def,same_type_def]
QED

(* misc *)

Theorem Eval_Var_SIMP:
   Eval (write x v env) (Var (Short y)) p =
      if x = y then p v else Eval env (Var (Short y)) p
Proof
  simp [LOOKUP_VAR_def,write_def,lookup_var_def,Eval_rw]
  \\ rw [] \\ fs [state_component_equality]
QED

Theorem Eval_Eq:
   Eval env exp (a x) ==> Eval env exp ((Eq a x) x)
Proof
  simp [Eval_def,Eq_def]
QED

val FUN_FORALL = new_binder_definition("FUN_FORALL",
  ``($FUN_FORALL) = \ (abs:'a->'b->v->bool) a v. !y. abs y a v``);

val FUN_EXISTS = new_binder_definition("FUN_EXISTS",
  ``($FUN_EXISTS) = \ (abs:'a->'b->v->bool) a v. ?y. abs y a v``);

Theorem FUN_FORALL_INTRO:
   (!x. p x f v) ==> (FUN_FORALL x. p x) f v
Proof
  fs [FUN_FORALL]
QED

Theorem eval_rel_11:
   eval_rel s1 env e s2 x2 /\ eval_rel s1 env e s3 x3 ==>
    s2 = s3 /\ x2 = x3
Proof
  rw [eval_rel_def]
  \\ drule evaluate_add_to_clock
  \\ qpat_x_assum `evaluate _ _ _ = _` mp_tac
  \\ drule evaluate_add_to_clock
  \\ disch_then (qspec_then `ck1'` strip_assume_tac)
  \\ strip_tac
  \\ disch_then (qspec_then `ck1` strip_assume_tac)
  \\ fs [state_component_equality]
QED

Theorem Eval_FUN_FORALL:
   (!x. Eval env exp ((p x) f)) ==>
    Eval env exp ((FUN_FORALL x. p x) f)
Proof
  rw[Eval_def,FUN_FORALL]
  \\ first_assum (qspecl_then [`ARB`,`refs`,`po`] strip_assume_tac)
  \\ asm_exists_tac \\ fs [] \\ rw []
  \\ first_assum (qspecl_then [`y`,`refs`,`po`] strip_assume_tac)
  \\ imp_res_tac eval_rel_11 \\ fs []
QED

Theorem Eval_FUN_FORALL_EQ:
   (!x. Eval env exp ((p x) f)) =
    Eval env exp ((FUN_FORALL x. p x) f)
Proof
  REPEAT STRIP_TAC \\ EQ_TAC \\ FULL_SIMP_TAC std_ss [Eval_FUN_FORALL]
  \\ EVAL_TAC \\ FULL_SIMP_TAC std_ss [FUN_FORALL] \\ METIS_TAC []
QED

val FUN_FORALL_PUSH1 = Q.prove(
  `(FUN_FORALL x. a --> (b x)) = (a --> FUN_FORALL x. b x)`,
  rw [Arrow_def,FUN_EQ_THM,AppReturns_def,FUN_FORALL]
  \\ METIS_TAC[eval_rel_11,PAIR_EQ,result_11,SOME_11]) |> GEN_ALL;

val FUN_FORALL_PUSH2 = Q.prove(
  `(FUN_FORALL x. (a x) --> b) = ((FUN_EXISTS x. a x) --> b)`,
  FULL_SIMP_TAC std_ss [Arrow_def,FUN_EQ_THM,AppReturns_def,FUN_FORALL,FUN_EXISTS,
    Eval_def] \\ METIS_TAC []) |> GEN_ALL;

val FUN_EXISTS_Eq = Q.prove(
  `(FUN_EXISTS x. Eq a x) = a`,
  SIMP_TAC std_ss [FUN_EQ_THM,FUN_EXISTS,Eq_def]) |> GEN_ALL;

Theorem FUN_QUANT_SIMP =
  LIST_CONJ [FUN_EXISTS_Eq,FUN_FORALL_PUSH1,FUN_FORALL_PUSH2]

(* Lemmas for function arguments with preconditions. A function argument
   f : 'a -> 'b -> 'c with precondition f_pre has the invariant
   FUN_FORALL x. Eq a x --> And b (f_pre x) --> c, i.e. the precondition is
   checked at the last application; for one argument, And a f_pre --> c. *)

Theorem Eval_FUN_FORALL_SPEC:
  !y. Eval env exp ((FUN_FORALL x. p x) f) ==> Eval env exp ((p y) f)
Proof
  rw [GSYM Eval_FUN_FORALL_EQ]
QED

Theorem Eval_And_intro:
  Eval env exp (a x) ==> !P. PRECONDITION (P x) ==> Eval env exp (And a P x)
Proof
  rw [Eval_def, And_def, PRECONDITION_def]
QED

Theorem Eval_Fun_ForallEq:
  (!v x. a x v ==> Eval (write name v env) body ((b x) (f x))) ==>
  Eval env (Fun name body) ((FUN_FORALL x. Eq a x --> b x) f)
Proof
  rw [GSYM Eval_FUN_FORALL_EQ] \\ irule Eval_Fun_Eq \\ rw []
QED

Theorem And_T:
  And a (\x. T) = a
Proof
  rw [FUN_EQ_THM, And_def]
QED

Theorem Eval_Recclosure_ALT:
   !funs fname name body.
      (ALL_DISTINCT (MAP (\ (f,x,e). f) funs)) ==>
      (!v. a n v ==>
           Eval (write name v (write_rec funs env2 env2)) body (b (f n))) ==>
      LOOKUP_VAR fname env (Recclosure env2 funs fname) ==>
      (find_recfun fname funs = SOME (name,body)) ==>
      Eval env (Var (Short fname)) ((Eq a n --> b) f)
Proof
  rw[write_rec_thm,write_def]
  \\ IMP_RES_TAC LOOKUP_VAR_THM
  \\ fs[Eval_rw,Arrow_def] \\ REPEAT STRIP_TAC
  \\ Cases_on `nsLookup env.v (Short fname)` \\ fs [state_component_equality]
  \\ rveq
  \\ rw[AppReturns_def,build_state_def,Eq_def,do_opapp_def,PULL_EXISTS]
  \\ fs[build_rec_env_def,FOLDR,eval_rel_def]
  \\ METIS_TAC[APPEND_ASSOC]
QED

Theorem Eval_Recclosure:
   (!v. a n v ==>
         Eval (write name v (write_rec [(fname,name,body)] env2 env2))
              body (b (f n))) ==>
    LOOKUP_VAR fname env (Recclosure env2 [(fname,name,body)] fname) ==>
    Eval env (Var (Short fname)) ((Eq a n --> b) f)
Proof
  (Eval_Recclosure_ALT |> Q.SPECL [`[(fname,name,body)]`,`fname`]
    |> SIMP_RULE (srw_ss()) [Once find_recfun_def] |> ASSUME_TAC)
  \\ FULL_SIMP_TAC std_ss []
QED

Definition SafeVar_def:
  SafeVar = Var
End

Theorem Eval_Eq_Recclosure:
   LOOKUP_VAR name env (Recclosure x1 x2 x3) ==>
    (P f (Recclosure x1 x2 x3) =
     Eval env (Var (Short name)) (P f))
Proof
  simp [Eval_Var_SIMP,Eval_rw,LOOKUP_VAR_def,lookup_var_def]
  \\ simp [state_component_equality]
QED

Theorem Eval_Eq_Fun:
   Eval env (Fun v x) p ==>
    !env2. Eval env2 (Var name) ($= (Closure env v x)) ==>
           Eval env2 (Var name) p
Proof
  simp [Eval_Var_SIMP,Eval_rw] \\ rw []
  \\ Cases_on `nsLookup env2.v name` \\ fs []
  \\ fs [state_component_equality]
QED

Theorem Eval_WEAKEN:
   Eval env exp P ==> (!v. P v ==> Q v) ==> Eval env exp Q
Proof
  simp [Eval_def] \\ metis_tac []
QED

Theorem Eval_CONST:
   (!v. P v = (v = x)) ==>
    Eval env (Var name) ($= x) ==> Eval env (Var name) P
Proof
  simp [Eval_def]
QED

(* arithmetic for integers *)

Theorem Eval_INT_ADD:
  ∀n1 n2.
    Eval env x1 (INT n1) ⇒
    Eval env x2 (INT n2) ⇒
    Eval env (App (Arith Add IntT) [x1; x2]) (INT (n1 + n2))
Proof
  rw[Eval_rw,INT_def,PRECONDITION_def]
  \\ Eval2_tac \\ fs [do_app_def, do_arith_def] \\ rw []
  \\ fs [state_component_equality, check_type_def]
QED

Theorem Eval_INT_SUB:
  ∀n1 n2.
    Eval env x1 (INT n1) ⇒
    Eval env x2 (INT n2) ⇒
    Eval env (App (Arith Sub IntT) [x1; x2]) (INT (n1 - n2))
Proof
  rw[Eval_rw,INT_def,PRECONDITION_def]
  \\ Eval2_tac \\ fs [do_app_def, do_arith_def] \\ rw []
  \\ fs [state_component_equality, check_type_def]
QED

Theorem Eval_INT_MULT:
  ∀n1 n2.
    Eval env x1 (INT n1) ⇒
    Eval env x2 (INT n2) ⇒
    Eval env (App (Arith Mul IntT) [x1; x2]) (INT (n1 * n2))
Proof
  rw[Eval_rw,INT_def,PRECONDITION_def]
  \\ Eval2_tac \\ fs [do_app_def, do_arith_def] \\ rw []
  \\ fs [state_component_equality, check_type_def]
QED

Theorem Eval_INT_DIV:
  ∀n1 n2.
    Eval env x1 (INT n1) ⇒
    Eval env x2 (INT n2) ⇒
    PRECONDITION (n2 ≠ 0) ⇒
    Eval env (App (Arith (Div RoundDown) IntT) [x1; x2]) (INT (n1 / n2))
Proof
  rw[Eval_rw,INT_def,PRECONDITION_def]
  \\ Eval2_tac \\ fs [do_app_def, do_arith_def] \\ rw []
  \\ fs [state_component_equality, check_type_def]
QED

Theorem Eval_INT_MOD:
  ∀n1 n2.
    Eval env x1 (INT n1) ⇒
    Eval env x2 (INT n2) ⇒
    PRECONDITION (n2 ≠ 0) ⇒
    Eval env (App (Arith (Mod RoundDown) IntT) [x1; x2]) (INT (n1 % n2))
Proof
  rw[Eval_rw,INT_def,PRECONDITION_def]
  \\ Eval2_tac \\ fs [do_app_def, do_arith_def] \\ rw []
  \\ fs [state_component_equality, check_type_def]
QED

Theorem Eval_INT_QUOT:
  ∀n1 n2.
    Eval env x1 (INT n1) ⇒
    Eval env x2 (INT n2) ⇒
    PRECONDITION (n2 ≠ 0) ⇒
    Eval env (App (Arith (Div TowardsZero) IntT) [x1; x2]) (INT (n1 quot n2))
Proof
  rw[Eval_rw,INT_def,PRECONDITION_def]
  \\ Eval2_tac \\ fs [do_app_def, do_arith_def] \\ rw []
  \\ fs [state_component_equality, check_type_def]
QED

Theorem Eval_INT_REM:
  ∀n1 n2.
    Eval env x1 (INT n1) ⇒
    Eval env x2 (INT n2) ⇒
    PRECONDITION (n2 ≠ 0) ⇒
    Eval env (App (Arith (Mod TowardsZero) IntT) [x1; x2]) (INT (n1 rem n2))
Proof
  rw[Eval_rw,INT_def,PRECONDITION_def]
  \\ Eval2_tac \\ fs [do_app_def, do_arith_def] \\ rw []
  \\ fs [state_component_equality, check_type_def]
QED

Theorem Eval_INT_CMP[local]:
  ∀f n1 n2.
    Eval env x1 (INT n1) ==>
    Eval env x2 (INT n2) ==>
    Eval env (App (Test (Compare f) IntT) [x1;x2]) (BOOL (int_cmp f n1 n2))
Proof
  rw[Eval_rw,INT_def,PRECONDITION_def,BOOL_def]
  \\ Eval2_tac \\ fs [do_app_def] \\ rw []
  \\ fs [state_component_equality,do_test_def,dest_Litv_def]
QED

Theorem Eval_INT_LESS       = Eval_INT_CMP |> Q.SPEC ‘Lt’  |> SRULE [int_cmp_def];
Theorem Eval_INT_LESS_EQ    = Eval_INT_CMP |> Q.SPEC ‘Leq’ |> SRULE [int_cmp_def];
Theorem Eval_INT_GREATER    = Eval_INT_CMP |> Q.SPEC ‘Gt’  |> SRULE [int_cmp_def];
Theorem Eval_INT_GREATER_EQ = Eval_INT_CMP |> Q.SPEC ‘Geq’ |> SRULE [int_cmp_def];

Theorem Eval_INT_EQ:
  Eval env x1 (INT i1) ==>
  Eval env x2 (INT i2) ==>
  Eval env (App (Test Equal IntT) [x1; x2]) (BOOL (i1 = i2))
Proof
  simp [Eval_rw,INT_def] \\ rw []
  \\ Eval2_tac
  \\ fs [do_app_def,do_test_def,check_type_def,do_eq_def,lit_same_type_def]
  \\ rw[state_component_equality]
  \\ fs [ctor_same_type_def,same_type_def,BOOL_def]
QED

Theorem Eval_NUM_EQ:
  Eval env x1 (NUM n1) ==>
  Eval env x2 (NUM n2) ==>
  Eval env (App (Test Equal IntT) [x1; x2]) (BOOL (n1 = n2))
Proof
  rewrite_tac [NUM_def]
  \\ strip_tac \\ drule Eval_INT_EQ
  \\ rpt strip_tac
  \\ first_x_assum dxrule \\ gvs []
QED

Theorem Eval_Num:
   Eval env x1 (INT i) ==> PRECONDITION (0 <= i) ==>
   Eval env x1 (NUM (Num i))
Proof
  SIMP_TAC std_ss [NUM_def,PRECONDITION_def] \\ rw[]
  \\ `&Num i = i` by intLib.COOPER_TAC \\ simp[]
QED

local

val th0 = Q.SPEC `0` Eval_Val_INT
val th_sub = MATCH_MP (MATCH_MP Eval_INT_SUB (Q.SPEC `0` Eval_Val_INT))
            (ASSUME ``Eval env (Var (Short «k»)) (INT k)``)
val th1 = ASSUME ``Eval env (Var (Short «k»)) (INT k)``
val th2 = Eval_INT_LESS  |> Q.SPECL [`k`,`0`]
          |> (fn th => MATCH_MP th th1) |> (fn th => MATCH_MP th th0)
val th = MATCH_MP Eval_If (LIST_CONJ (map (DISCH T) [th2,th_sub,th1]))
         |> REWRITE_RULE [CONTAINER_def]
val code =
  ``Let (SOME «k») x1
       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
          (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)])
          (Var (Short «k»)))``

in

Theorem Eval_Num_ABS:
   Eval env x1 (INT i) ==>
   Eval env ^code (NUM (Num (ABS i)))
Proof
  SIMP_TAC std_ss [NUM_def]
  \\ `&(Num (ABS i)) = let k = i in if k < 0 then 0 - k else k` by
    (FULL_SIMP_TAC std_ss [LET_DEF] THEN intLib.COOPER_TAC)
  \\ FULL_SIMP_TAC std_ss [] \\ REPEAT STRIP_TAC
  \\ MATCH_MP_TAC (GEN_ALL Eval_Let)
  \\ Q.EXISTS_TAC `INT` \\ FULL_SIMP_TAC std_ss [] \\ REPEAT STRIP_TAC
  \\ MATCH_MP_TAC (GEN_ALL (DISCH_ALL th))
  \\ FULL_SIMP_TAC std_ss [Eval_Var_SIMP]
QED

end;

Definition num_of_int_def:
  num_of_int i = Num (ABS i)
End

Theorem num_of_int_num[simp]:
   num_of_int (& n) = n /\ num_of_int (- & n) = n
Proof
  fs [num_of_int_def] \\ intLib.COOPER_TAC
QED

Theorem Eval_num_of_int =
  Eval_Num_ABS |> REWRITE_RULE [GSYM num_of_int_def]

Theorem Eval_int_of_num:
   Eval env x1 (NUM n) ==>
   Eval env x1 (INT (int_of_num n))
Proof
  SIMP_TAC std_ss [NUM_def]
QED

Theorem Eval_int_of_num_o:
   Eval env x1 ((A --> NUM) f) ==>
   Eval env x1 ((A --> INT) (int_of_num o f))
Proof
  SIMP_TAC std_ss [NUM_def,Arrow_def]
QED

Theorem Eval_o_int_of_num:
   Eval env x1 ((INT --> A) f) ==>
   Eval env x1 ((NUM --> A) (f o int_of_num))
Proof
  SIMP_TAC std_ss [NUM_def,Arrow_def,Eval_def]
  \\ METIS_TAC[]
QED

Theorem Eval_int_negate:
   Eval env x1 (INT i) ==>
   Eval env (App (Arith Sub IntT) [Lit (IntLit 0); x1]) (INT (-i))
Proof
  rw[Eval_rw]
  \\ first_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ qexists_tac `ck1`
  \\ fs [do_app_def,do_arith_def,check_type_def,
         INT_def,state_component_equality]
QED

(* arithmetic for num *)
Theorem Eval_NUM_SUB =
  Eval_INT_SUB |> Q.SPECL [`&n`,`&m`]
  |> UNDISCH_ALL |> DISCH ``PRECONDITION ((m:num) <= n)``
  |> SIMP_RULE std_ss [GSYM NUM_def,INT_SUB,PRECONDITION_def]
  |> CONV_RULE ((RATOR_CONV o RAND_CONV) (ONCE_REWRITE_CONV [GSYM PRECONDITION_def]))
  |> DISCH ``Eval env x2 (INT (&m))``
  |> DISCH ``Eval env x1 (INT (&n))``
  |> SIMP_RULE std_ss [GSYM NUM_def]

Theorem Eval_NUM_ADD =
  Eval_INT_ADD |> Q.SPECL [`&n1`,`&n2`]
  |> REWRITE_RULE [GSYM NUM_def,INT_ADD]

Theorem Eval_NUM_MULT =
  Eval_INT_MULT |> Q.SPECL [`&n1`,`&n2`]
  |> REWRITE_RULE [GSYM NUM_def,INT_MUL]

Theorem Eval_NUM_DIV =
  Eval_INT_DIV |> Q.SPECL [`&n1`,`&n2`]
  |> UNDISCH_ALL |> DISCH ``PRECONDITION (&n2 <> 0:int)``
  |> SIMP_RULE std_ss [GSYM NUM_def,INT_DIV,PRECONDITION_def,INT_INJ]
  |> CONV_RULE ((RATOR_CONV o RAND_CONV) (ONCE_REWRITE_CONV [GSYM PRECONDITION_def]))
  |> DISCH ``Eval env x2 (INT (&n2))``
  |> DISCH ``Eval env x1 (INT (&n1))``
  |> SIMP_RULE std_ss [GSYM NUM_def,INT_DIV]

Theorem Eval_NUM_MOD =
  Eval_INT_MOD |> Q.SPECL [`&n1`,`&n2`]
  |> UNDISCH_ALL |> DISCH ``PRECONDITION (&n2 <> 0:int)``
  |> SIMP_RULE std_ss [GSYM NUM_def,INT_MOD,PRECONDITION_def,INT_INJ]
  |> CONV_RULE ((RATOR_CONV o RAND_CONV) (ONCE_REWRITE_CONV [GSYM PRECONDITION_def]))
  |> DISCH ``Eval env x2 (INT (&n2))``
  |> DISCH ``Eval env x1 (INT (&n1))``
  |> SIMP_RULE std_ss [GSYM NUM_def,INT_MOD]

val Eval_NUM_MULT =
  Eval_INT_MULT |> Q.SPECL [`&n1`,`&n2`]
  |> REWRITE_RULE [GSYM NUM_def,INT_MUL]

local

val th0 = Q.SPEC `0` Eval_Val_INT
val th1 = ASSUME ``Eval env (Var (Short «k»)) (INT k)``
val th2 = Eval_INT_LESS  |> Q.SPECL [`k`,`0`]
          |> (fn th => MATCH_MP th th1) |> (fn th => MATCH_MP th th0)
val th = MATCH_MP Eval_If (LIST_CONJ (map (DISCH T) [th2,th0,th1]))
         |> REWRITE_RULE [CONTAINER_def]
val code =
  ``Let (SOME «k») (App (Arith Sub IntT) [x1; x2])
      (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
          (Lit (IntLit 0)) (Var (Short «k»))): exp``

in

Definition sub_check_def:
  sub_check (n:num) m = n - m
End

Theorem Eval_NUM_SUB_check:
  Eval env x1 (NUM m) ==>
  Eval env x2 (NUM n) ==>
  Eval env ^code (NUM (sub_check m n))
Proof
  SIMP_TAC std_ss [NUM_def,sub_check_def]
  \\ `&(m - n:num) = let k = &m - &n in if k < 0 then 0 else k:int` by
   (FULL_SIMP_TAC std_ss [LET_DEF,INT_LT_SUB_RADD,INT_ADD,INT_LT]
    \\ Cases_on `m<n` \\ FULL_SIMP_TAC std_ss []
    THEN1 (`m - n = 0` by DECIDE_TAC \\ ASM_REWRITE_TAC [])
    \\ FULL_SIMP_TAC std_ss [NOT_LESS,INT_SUB])
  \\ FULL_SIMP_TAC std_ss [] \\ REPEAT STRIP_TAC
  \\ MATCH_MP_TAC (GEN_ALL Eval_Let)
  \\ Q.EXISTS_TAC `INT` \\ FULL_SIMP_TAC std_ss [] \\ REPEAT STRIP_TAC
  \\ FULL_SIMP_TAC std_ss [Eval_INT_SUB]
  \\ MATCH_MP_TAC (GEN_ALL (DISCH_ALL th))
  \\ FULL_SIMP_TAC std_ss [Eval_Var_SIMP]
QED

Theorem Eval_NUM_SUB_check':
  Eval env x1 (NUM m) ==>
  Eval env x2 (NUM n) ==>
  Eval env ^code (NUM (m - n))
Proof
  simp[GSYM sub_check_def,Eval_NUM_SUB_check]
QED

end;

Theorem Eval_NUM_LESS =
  Eval_INT_LESS |> Q.SPECL [`&n1`,`&n2`]
  |> REWRITE_RULE [GSYM NUM_def,INT_LT,INT_LE,int_ge,int_gt];

Theorem Eval_NUM_LESS_EQ =
  Eval_INT_LESS_EQ |> Q.SPECL [`&n1`,`&n2`]
  |> REWRITE_RULE [GSYM NUM_def,INT_LT,INT_LE,int_ge,int_gt];

Theorem Eval_NUM_GREATER =
  Eval_INT_GREATER |> Q.SPECL [`&n1`,`&n2`]
  |> REWRITE_RULE [GSYM NUM_def,INT_LT,INT_LE,int_ge,int_gt]
  |> REWRITE_RULE [GSYM GREATER_DEF, GSYM GREATER_EQ];

Theorem Eval_NUM_GREATER_EQ =
  Eval_INT_GREATER_EQ |> Q.SPECL [`&n1`,`&n2`]
  |> REWRITE_RULE [GSYM NUM_def,INT_LT,INT_LE,int_ge,int_gt]
  |> REWRITE_RULE [GSYM GREATER_DEF, GSYM GREATER_EQ];

Theorem Eval_NUM_EQ_0:
   !n. Eval env x (NUM n) ==>
        Eval env (App (Test Equal IntT) [x; Lit (IntLit 0)]) (BOOL (n = 0))
Proof
  rw [Eval_def,evaluate_def,eval_rel_def,AllCaseEqs(),PULL_EXISTS]
  \\ first_x_assum $ qspecl_then [‘refs’,‘po’] mp_tac \\ strip_tac
  \\ last_x_assum $ irule_at Any
  \\ fs [do_app_def,do_test_def,check_type_def,NUM_def,INT_def,do_eq_def,
         lit_same_type_def,BOOL_def,empty_state_def,state_component_equality]
QED

(* word operations *)

val tac =
  qmatch_goalsub_abbrev_tac `Arith _ ws`
  \\ rw[Eval_rw] \\ Eval2_tac \\ fs [do_app_def,WORD_def]
  \\ reverse IF_CASES_TAC
  >-
   (qsuff_tac ‘F’ \\ fs [Abbr‘ws’]
    \\ pop_assum mp_tac \\ rw [check_type_def])
  \\ rw [] \\ fs [WORD_def,Abbr‘ws’,state_component_equality]
  \\ fs [do_app_def,do_arith_def,state_component_equality]
  \\ fs [GSYM WORD_w2w_OVER_BITWISE];

Theorem Eval_word_and:
  Eval env x1 (WORD (w1:'a word)) /\
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env
       (App (Arith And (if dimindex (:'a) <= 8 then WordT W8 else WordT W64)) [x1;x2])
       (WORD (word_and w1 w2))
Proof
  tac
QED

Theorem Eval_word_or:
  Eval env x1 (WORD (w1:'a word)) /\
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env
       (App (Arith Or (if dimindex (:'a) <= 8 then WordT W8 else WordT W64)) [x1;x2])
       (WORD (word_or w1 w2))
Proof
  tac
QED

Theorem Eval_word_xor:
  Eval env x1 (WORD (w1:'a word)) /\
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env
       (App (Arith Xor (if dimindex (:'a) <= 8 then WordT W8 else WordT W64)) [x1;x2])
       (WORD (word_xor w1 w2))
Proof
  tac
QED

Theorem DISTRIB_ANY[local]:
  (p * m + p * n = p * (m + n)) /\
    (p * m + n * p = p * (m + n)) /\
    (m * p + p * n = p * (m + n)) /\
    (m * p + n * p = p * (m + n:num)) /\
    (p * m - p * n = p * (m - n)) /\
    (p * m - n * p = p * (m - n)) /\
    (m * p - p * n = p * (m - n)) /\
    (m * p - n * p = p * (m - n:num))
Proof
  fs [LEFT_ADD_DISTRIB]
QED

Theorem MOD_COMMON_FACTOR_ANY[local]:
  !n p q. 0 < n ∧ 0 < q ==>
            ((n * p) MOD (n * q) = n * (p MOD q)) /\
            ((p * n) MOD (n * q) = n * (p MOD q)) /\
            ((n * p) MOD (q * n) = n * (p MOD q)) /\
            ((p * n) MOD (q * n) = n * (p MOD q))
Proof
  fs [GSYM MOD_COMMON_FACTOR]
QED

Theorem Eval_word_add_lemma[local]:
  dimindex (:'a) <= k ==>
    (2 ** (k − dimindex (:α)) * (q MOD dimword (:α))) MOD 2 ** k =
    (2 ** (k − dimindex (:α)) * q) MOD 2 ** k
Proof
  rw [] \\ fs [LESS_EQ_EXISTS]
  \\ rw [EXP_ADD,dimword_def,MOD_COMMON_FACTOR_ANY]
QED

Theorem Eval_word_add:
  Eval env x1 (WORD (w1:'a word)) /\
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env
       (App (Arith Add (if dimindex (:'a) <= 8 then WordT W8 else WordT W64)) [x1;x2])
       (WORD (word_add w1 w2))
Proof
  tac
  \\ Cases_on `w1` \\ Cases_on `w2`
  \\ fs [word_add_n2w,w2w_def,WORD_MUL_LSL,word_mul_n2w,GSYM RIGHT_ADD_DISTRIB]
  \\ imp_res_tac Eval_word_add_lemma \\ fs []
QED

Theorem Eval_word_sub_lemma[local]:
  dimindex (:'a) <= k /\ n' < dimword (:α) ==>
    (n * 2 ** (k − dimindex (:α)) +
      (2 ** k − (n' * 2 ** (k − dimindex (:α))) MOD 2 ** k) MOD 2 ** k) MOD 2 ** k =
    ((n + dimword (:α) − n') * 2 ** (k − dimindex (:α))) MOD 2 ** k
Proof
  fs [LESS_EQ_EXISTS,dimword_def] \\ rw []
  \\ fs [RIGHT_ADD_DISTRIB,RIGHT_SUB_DISTRIB,EXP_ADD]
  \\ full_simp_tac std_ss [DISTRIB_ANY,MOD_COMMON_FACTOR_ANY]
  \\ simp[]
QED

Theorem Eval_word_sub:
  Eval env x1 (WORD (w1:'a word)) /\
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env
       (App (Arith Sub (if dimindex (:'a) <= 8 then WordT W8 else WordT W64)) [x1;x2])
       (WORD (word_sub w1 w2))
Proof
  tac
  \\ Cases_on `w1` \\ Cases_on `w2`
  \\ fs [word_add_n2w,w2w_def,WORD_MUL_LSL,word_mul_n2w,GSYM RIGHT_ADD_DISTRIB]
  \\ once_rewrite_tac [WORD_ADD_COMM]
  \\ fs [GSYM (SIMP_CONV (srw_ss()) [word_sub_def] ``w-v:'a word``)]
  \\ fs [word_add_n2w,w2w_def,WORD_MUL_LSL,word_mul_n2w,GSYM RIGHT_ADD_DISTRIB]
  \\ imp_res_tac Eval_word_add_lemma
  \\ fs [word_2comp_n2w,word_add_n2w]
  \\ imp_res_tac Eval_word_sub_lemma \\ fs []
QED

Theorem Eval_word_eq:
  Eval env x1 (WORD (w1:'a word)) /\
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env
    (App (Test Equal (WordT (if dimindex (:'a) <= 8 then W8 else W64))) [x1;x2])
    (BOOL (w1 = w2))
Proof
  rw[Eval_rw] \\ Eval2_tac \\ fs [do_app_def,WORD_def,do_test_def,check_type_def]
  \\ rw [] \\ fs [WORD_def,state_component_equality,do_eq_def,lit_same_type_def]
  \\ gvs [BOOL_def]
  \\ gvs [fcpTheory.CART_EQ,word_lsl_def,fcpTheory.FCP_BETA,w2w]
  \\ eq_tac \\ rw []
  >- (first_x_assum $ qspec_then ‘(8 + i) - dimindex (:α)’ mp_tac
      \\ impl_tac >- fs [] \\ gvs [])
  >- (first_x_assum $ qspec_then ‘(64 + i) - dimindex (:α)’ mp_tac
      \\ impl_tac >- fs [] \\ gvs [])
QED

Theorem less_two_pow_lemma[local]:
  (n:num) < 2 ** k ∧ k ≤ d ⇒ n * 2 ** (d - k) < 2 ** d
Proof
  simp [LESS_EQ_EXISTS] \\ rw [] \\ gvs [EXP_ADD]
QED

Theorem Eval_word_lo:
  Eval env x1 (WORD (w1:'a word)) /\
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env
    (if dimindex (:'a) <= 8 then
       App (Test (Compare Lt) (WordT W8)) [x1;x2]
     else
       App (Test (Compare Lt) IntT) [App (FromTo (WordT W64) IntT) [x1];
                                     App (FromTo (WordT W64) IntT) [x2]])
    (BOOL (w1 <+ w2))
Proof
  rw[Eval_rw] \\ Eval2_tac \\ fs [do_app_def,WORD_def,do_test_def,check_type_def]
  \\ rw [] \\ fs [WORD_def,state_component_equality,do_eq_def,lit_same_type_def]
  >-
   (fs [dest_Litv_def,state_component_equality,BOOL_def]
    \\ Cases_on ‘w1’ \\ Cases_on ‘w2’ \\ fs [w2w_def,WORD_LO,word_lsl_n2w]
    \\ ‘~(8 < 9 − dimindex (:α))’ by (‘0 < dimindex (:'a)’ by fs [] \\ decide_tac)
    \\ fs []
    \\ DEP_REWRITE_TAC [LESS_MOD] \\ fs [WORD_LO]
    \\ rpt strip_tac
    \\ irule LESS_LESS_EQ_TRANS
    \\ qexists_tac ‘2 ** 8’ \\ (reverse conj_tac >- EVAL_TAC)
    \\ irule less_two_pow_lemma
    \\ asm_rewrite_tac [GSYM dimword_def]
    \\ rewrite_tac [w2n_lt])
  \\ fs [AllCaseEqs(),PULL_EXISTS,do_test_def,empty_state_def,
         BOOL_def,w2w_def,word_lsl_n2w,dest_Litv_def,do_conversion_def]
  \\ DEP_REWRITE_TAC [LESS_MOD] \\ fs [WORD_LO]
  \\ rpt strip_tac
  \\ irule LESS_LESS_EQ_TRANS
  \\ qexists_tac ‘2 ** 64’ \\ (reverse conj_tac >- EVAL_TAC)
  \\ irule less_two_pow_lemma
  \\ asm_rewrite_tac [GSYM dimword_def]
  \\ rewrite_tac [w2n_lt]
QED

Theorem Eval_word_ls:
  Eval env x1 (WORD (w1:'a word)) /\
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env
    (if dimindex (:'a) <= 8 then
       App (Test (Compare Leq) (WordT W8)) [x1;x2]
     else
       App (Test (Compare Leq) IntT) [App (FromTo (WordT W64) IntT) [x1];
                                      App (FromTo (WordT W64) IntT) [x2]])
    (BOOL (w1 <=+ w2))
Proof
  rw[Eval_rw] \\ Eval2_tac \\ fs [do_app_def,WORD_def,do_test_def,check_type_def]
  \\ rw [] \\ fs [WORD_def,state_component_equality,do_eq_def,lit_same_type_def]
  >-
   (fs [dest_Litv_def,state_component_equality,BOOL_def]
    \\ Cases_on ‘w1’ \\ Cases_on ‘w2’ \\ fs [w2w_def,WORD_LO,word_lsl_n2w]
    \\ ‘~(8 < 9 − dimindex (:α))’ by (‘0 < dimindex (:'a)’ by fs [] \\ decide_tac)
    \\ fs []
    \\ DEP_REWRITE_TAC [LESS_MOD] \\ fs [WORD_LS]
    \\ rpt strip_tac
    \\ irule LESS_LESS_EQ_TRANS
    \\ qexists_tac ‘2 ** 8’ \\ (reverse conj_tac >- EVAL_TAC)
    \\ irule less_two_pow_lemma
    \\ asm_rewrite_tac [GSYM dimword_def]
    \\ rewrite_tac [w2n_lt])
  \\ fs [AllCaseEqs(),PULL_EXISTS,do_test_def,empty_state_def,
         BOOL_def,w2w_def,word_lsl_n2w,dest_Litv_def,do_conversion_def]
  \\ DEP_REWRITE_TAC [LESS_MOD] \\ fs [WORD_LS]
  \\ rpt strip_tac
  \\ irule LESS_LESS_EQ_TRANS
  \\ qexists_tac ‘2 ** 64’ \\ (reverse conj_tac >- EVAL_TAC)
  \\ irule less_two_pow_lemma
  \\ asm_rewrite_tac [GSYM dimword_def]
  \\ rewrite_tac [w2n_lt]
QED

Theorem Eval_word_hi = Eval_word_lo
  |> REWRITE_RULE [GSYM WORD_HIGHER]
  |> Q.INST [‘x1’|->‘x2’,‘x2’|->‘x1’,‘w1’|->‘w2’,‘w2’|->‘w1’]
  |> ONCE_REWRITE_RULE [CONJ_COMM];

Theorem Eval_word_hs = Eval_word_ls
  |> REWRITE_RULE [GSYM WORD_HIGHER_EQ]
  |> Q.INST [‘x1’|->‘x2’,‘x2’|->‘x1’,‘w1’|->‘w2’,‘w2’|->‘w1’]
  |> ONCE_REWRITE_RULE [CONJ_COMM];

Theorem w2n_w2w_8[local]:
  dimindex (:α) < 8 ==>
    w2n ((w2w:'a word ->word8) w << (8 − dimindex (:α)) >>>
            (8 − dimindex (:α))) = w2n w
Proof
  Cases_on `w` \\ fs [w2n_lsr,w2w_def,WORD_MUL_LSL,word_mul_n2w,dimword_def]
  \\ rw []  \\ drule (DECIDE ``n<m ==> n <= m:num``)
  \\ fs [LESS_EQ_EXISTS] \\ fs [] \\ rw []
  \\ fs [] \\ pop_assum (assume_tac o GSYM)
  \\ full_simp_tac std_ss []
  \\ full_simp_tac bool_ss [GSYM (EVAL ``2n ** 8``),EXP_ADD]
  \\ full_simp_tac std_ss [MOD_COMMON_FACTOR_ANY]
  \\ fs [MULT_DIV]
QED

Theorem w2n_w2w_64[local]:
  dimindex (:α) < 64 ==>
    w2n ((w2w:'a word ->word64) w << (64 − dimindex (:α)) >>>
            (64 − dimindex (:α))) = w2n w
Proof
  Cases_on `w` \\ fs [w2n_lsr,w2w_def,WORD_MUL_LSL,word_mul_n2w,dimword_def]
  \\ rw []  \\ drule (DECIDE ``n<m ==> n <= m:num``)
  \\ fs [LESS_EQ_EXISTS] \\ fs [] \\ rw []
  \\ fs [] \\ pop_assum (assume_tac o GSYM)
  \\ full_simp_tac std_ss []
  \\ full_simp_tac bool_ss [GSYM (EVAL ``2n ** 64``),EXP_ADD]
  \\ full_simp_tac std_ss [MOD_COMMON_FACTOR_ANY]
  \\ fs [MULT_DIV]
QED

(* Encode natural-number shift counts without wrapping large shifts. *)
Definition shift_count8_def:
  shift_count8 sh n : word8 =
    n2w (if sh = Ror then n MOD 8 else MIN n 8)
End

Definition shift_count64_def:
  shift_count64 sh n : word64 =
    n2w (if sh = Ror then n MOD 64 else MIN n 64)
End

Theorem do_arith_shift_count8[local,simp]:
  do_arith (Shift sh) (WordT W8)
    [Litv (Word8 w); Litv (Word8 (shift_count8 sh n))] =
  SOME (INR (Litv (Word8 (shift8_lookup sh w n))))
Proof
  Cases_on `sh` >>
  simp [shift_count8_def, do_arith_def, the_Litv_Word8_def,
        shift8_lookup_def, dimword_def] >>
  Cases_on `n < 8` >> simp [MIN_DEF, LSL_LIMIT, LSR_LIMIT, ASR_LIMIT] >>
  `n MOD 8 < 256` by (
    irule LESS_TRANS >> qexists_tac `8` >> simp []) >>
  simp []
QED

Theorem do_arith_shift_count64[local,simp]:
  do_arith (Shift sh) (WordT W64)
    [Litv (Word64 w); Litv (Word64 (shift_count64 sh n))] =
  SOME (INR (Litv (Word64 (shift64_lookup sh w n))))
Proof
  Cases_on `sh` >>
  simp [shift_count64_def, do_arith_def, the_Litv_Word64_def,
        shift64_lookup_def, dimword_def] >>
  Cases_on `n < 64` >> simp [MIN_DEF, LSL_LIMIT, LSR_LIMIT, ASR_LIMIT] >>
  `n MOD 64 < 2 ** 64` by (
    irule LESS_TRANS >> qexists_tac `64` >> simp []) >>
  fs []
QED

Theorem do_app_shift_counts[local,simp]:
  do_app st (Arith (Shift sh) (WordT W8))
    [Litv (Word8 w8); Litv (Word8 (shift_count8 sh n))] =
    SOME (st, Rval (Litv (Word8 (shift8_lookup sh w8 n)))) /\
  do_app st (Arith (Shift sh) (WordT W64))
    [Litv (Word64 w64); Litv (Word64 (shift_count64 sh n))] =
    SOME (st, Rval (Litv (Word64 (shift64_lookup sh w64 n))))
Proof
  Cases_on `st` >> simp [do_app_def, check_type_def]
QED

Overload ShiftExp[local] =
  ``\sz sh n x.
      App (Arith (Shift sh) (WordT sz))
        [x; Lit (if sz = W8 then Word8 (shift_count8 sh n)
                 else Word64 (shift_count64 sh n))]``;

Theorem Eval_word_shift8:
  Eval env x1 (WORD (w:word8)) /\
  Eval env x2 (WORD (shift_count8 sh n)) ==>
  Eval env (App (Arith (Shift sh) (WordT W8)) [x1; x2])
    (WORD (shift8_lookup sh w n))
Proof
  rw [Eval_rw] >> Eval2_tac >>
  fs [WORD_def, state_component_equality]
QED

Theorem Eval_word_shift64:
  Eval env x1 (WORD (w:word64)) /\
  Eval env x2 (WORD (shift_count64 sh n)) ==>
  Eval env (App (Arith (Shift sh) (WordT W64)) [x1; x2])
    (WORD (shift64_lookup sh w n))
Proof
  rw [Eval_rw] >> Eval2_tac >>
  fs [WORD_def, state_component_equality]
QED

Theorem Eval_w2n:
    Eval env x1 (WORD (w:'a word)) ==>
    Eval env
      (if dimindex (:'a) = 8 then
         App (FromTo (WordT W8) IntT) [x1]
       else if dimindex (:'a) = 64 then
         App (FromTo (WordT W64) IntT) [x1]
       else if dimindex (:'a) < 8 then
         App (FromTo (WordT W8) IntT) [ShiftExp W8 Lsr (8 - dimindex (:'a)) x1]
       else
         App (FromTo (WordT W64) IntT) [ShiftExp W64 Lsr (64 - dimindex (:'a)) x1])
      (NUM (w2n w))
Proof
  rw[Eval_rw,WORD_def] \\ fs []
  \\ first_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ qexists_tac `ck1`
  \\ fs [do_app_def,state_component_equality,NUM_def,INT_def,do_conversion_def,check_type_def]
  \\ TRY (fs [w2w_def] \\ assume_tac w2n_lt \\ rfs [dimword_def] \\ NO_TAC)
  \\ EVAL_TAC \\ fs [w2n_w2w_64,w2n_w2w_8]
QED

local
  val lemma = Q.prove(
    `(∀v. NUM (w2n w) v ⇒ Eval (write «x» v env)
                 (If (App (Test (Compare Lt) IntT) [Var (Short «x»); Lit (IntLit (& k))])
                    (Var (Short «x»))
                    (App (Arith Sub IntT) [Var (Short «x»); Lit (IntLit (& d))]))
        (INT ((\n. if n < k then &n else &n - &d) (w2n w))))`,
    fs [] \\ rpt strip_tac
    \\ match_mp_tac (MP_CANON Eval_If |> GEN_ALL)
    \\ qexists_tac `~(w2n w < k)`
    \\ qexists_tac `w2n w < k`
    \\ qexists_tac `T`
    \\ fs [CONTAINER_def]
    \\ rw []
    THEN1
     (match_mp_tac (MP_CANON Eval_NUM_LESS)
      \\ fs [Eval_Val_NUM] \\ fs [Eval_Var_SIMP])
    THEN1 (fs [Eval_Var_SIMP,NUM_def])
    \\ match_mp_tac (MP_CANON Eval_INT_SUB)
    \\ fs [Eval_Val_INT] \\ fs [Eval_Var_SIMP,NUM_def])
  val th1 = MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] Eval_Let) (UNDISCH Eval_w2n)
  val th2 = MATCH_MP th1 lemma |> Q.INST [`k`|->`INT_MIN (:α)`,`d`|->`dimword (:'a)`]
  val th3 = th2 |> SIMP_RULE std_ss [LET_THM,GSYM integer_wordTheory.w2i_eq_w2n]
  val th4 = th3 |> DISCH_ALL |> SIMP_RULE std_ss [INT_MIN_def,dimword_def]
  val _ = th4 |> concl |> rand |> rand |> rand
              |> integer_wordSyntax.is_w2i orelse failwith "Eval_w2i failed"
in
  val Eval_w2i = save_thm("Eval_w2i",th4)
end;

Theorem Eval_i2w:
    dimindex (:'a) <= 64 ==>
    Eval env x1 (INT n) ==>
    Eval env
      (if dimindex (:'a) = 8 then
         App (FromTo IntT (WordT W8)) [x1]
       else if dimindex (:'a) = 64 then
         App (FromTo IntT (WordT W64)) [x1]
       else if dimindex (:'a) < 8 then
         ShiftExp W8 Lsl (8 - dimindex (:'a)) (App (FromTo IntT (WordT W8)) [x1])
       else
         ShiftExp W64 Lsl (64 - dimindex (:'a)) (App (FromTo IntT (WordT W64)) [x1]))
      (WORD ((i2w n):'a word))
Proof
  rw[Eval_rw,WORD_def] \\ fs [] \\ rfs []
  \\ first_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ qexists_tac `ck1` \\ fs [do_app_def,INT_def]
  \\ fs [state_component_equality]
  \\ TRY
   (fs [do_app_def,NUM_def,INT_def,w2w_def,integer_wordTheory.i2w_def,
        check_type_def,do_conversion_def]
    \\ rw [] \\ fs [dimword_def]
    \\ fs [wordsTheory.word_2comp_n2w,dimword_def]
    \\ fs [empty_state_def]
    \\ NO_TAC)
  \\ fs [shift8_lookup_def,shift64_lookup_def,check_type_def,do_conversion_def,
         w2w_def,integer_wordTheory.i2w_def,WORD_MUL_LSL,word_mul_n2w,empty_state_def]
  \\ rw []
  \\ fs [shift8_lookup_def,shift64_lookup_def,wordsTheory.word_2comp_n2w,
         w2w_def,integer_wordTheory.i2w_def,WORD_MUL_LSL,word_mul_n2w,dimword_def]
  \\ rw [dimword_def] \\ TRY (drule (DECIDE ``n<m ==> n <= m:num``))
  \\ fs [LESS_EQ_EXISTS] \\ fs [] \\ rw [] \\ fs []
  \\ qpat_x_assum ‘_ + _ = NUMERAL _’ (assume_tac o GSYM)
  \\ full_simp_tac std_ss []
  \\ full_simp_tac bool_ss
       [GSYM (EVAL ``2n ** 8``),GSYM (EVAL ``2n ** 64``),EXP_ADD]
  \\ fs [MOD_COMMON_FACTOR_ANY,MULT_DIV]
  \\ Cases_on `n` \\ fs []
  \\ match_mp_tac MOD_MINUS \\ fs []
QED

Theorem Eval_n2w:
    dimindex (:'a) <= 64 ==>
    Eval env x1 (NUM n) ==>
    Eval env
      (if dimindex (:'a) = 8 then
         App (FromTo IntT (WordT W8)) [x1]
       else if dimindex (:'a) = 64 then
         App (FromTo IntT (WordT W64)) [x1]
       else if dimindex (:'a) < 8 then
         ShiftExp W8 Lsl (8 - dimindex (:'a)) (App (FromTo IntT (WordT W8)) [x1])
       else
         ShiftExp W64 Lsl (64 - dimindex (:'a)) (App (FromTo IntT (WordT W64)) [x1]))
      (WORD ((n2w n):'a word))
Proof
  qsuff_tac `(n2w n : 'a word) = i2w (& n)` THEN1
    fs [SIMP_RULE (srw_ss()) [] Eval_i2w, NUM_def]
  \\ fs [integer_wordTheory.i2w_def]
QED

Theorem Eval_w2w:
    dimindex (:'a) <= 64 /\ dimindex (:'b) <= 64 ==>
    Eval env x1 (WORD (w:'b word)) ==>
    Eval env
      (if (dimindex (:'a) <= 8 <=> dimindex (:'b) <= 8) then
         let w = if dimindex (:'a) <= 8 then W8 else W64 in
           if dimindex (:'b) <= dimindex (:'a) then
             ShiftExp w Lsr (dimindex (:'a) - dimindex (:'b)) x1
           else
             ShiftExp w Lsl (dimindex (:'b) - dimindex (:'a)) x1
       else if dimindex (:'b) <= 8 then
         ShiftExp W64 Lsl (64 - dimindex (:'a))
           (ShiftExp W64 Lsr (8 - dimindex (:'b))
             (App (FromTo IntT (WordT W64)) [App (FromTo (WordT W8) IntT) [x1]]))
       else
         ShiftExp W8 Lsl (8 - dimindex (:'a))
           (App (FromTo IntT (WordT W8)) [App (FromTo (WordT W64) IntT)
              [ShiftExp W64 Lsr (64 - dimindex (:'b)) x1]]))
      (WORD ((w2w w):'a word))
Proof
  IF_CASES_TAC THEN1
   (Cases_on `dimindex (:'a) ≤ 8` \\ fs []
    \\ IF_CASES_TAC
    \\ fs [GSYM NOT_LESS] \\ fs [NOT_LESS]
    \\ fs [Eval_rw,WORD_def] \\ rpt strip_tac
    \\ pop_assum (qspecl_then [`refs`,`po`] mp_tac) \\ strip_tac
    \\ qexists_tac `ck1` \\ fs []
    \\ fs [empty_state_def]
    \\ fs [do_app_def,shift8_lookup_def,shift64_lookup_def]
    \\ fs [fcpTheory.CART_EQ,w2w,fcpTheory.FCP_BETA,word_lsl_def,word_lsr_def]
    \\ rw []
    \\ Cases_on `i + dimindex (:'a) < dimindex (:'b) + 8` \\ fs []
    \\ Cases_on `i + dimindex (:'a) < dimindex (:'b) + 64` \\ fs []
    \\ fs [fcpTheory.CART_EQ,w2w,fcpTheory.FCP_BETA,word_lsl_def,word_lsr_def])
  \\ IF_CASES_TAC \\ fs [] \\ rw []
  THEN1
   (fs [GSYM NOT_LESS] \\ fs [NOT_LESS]
    \\ fs [Eval_rw,WORD_def] \\ rpt strip_tac \\ rfs []
    \\ pop_assum (qspecl_then [`refs`,`po`] mp_tac) \\ strip_tac
    \\ qexists_tac `ck1` \\ fs []
    \\ simp [do_app_def,empty_state_def,do_conversion_def,check_type_def]
    \\ fs [shift64_lookup_def,shift8_lookup_def]
    \\ fs [fcpTheory.CART_EQ,w2w,fcpTheory.FCP_BETA,word_lsl_def,word_lsr_def]
    \\ rpt strip_tac
    \\ eq_tac \\ strip_tac \\ fs []
    \\ rfs [fcpTheory.FCP_BETA,w2w]
    \\ fs [fcpTheory.FCP_BETA,w2w,EVAL ``dimindex (:8)``]
    \\ rfs [fcpTheory.FCP_BETA,w2w,EVAL ``dimindex (:8)``]
    \\ Cases_on `i + dimindex (:α) − 64 < 8`
    \\ fs [fcpTheory.FCP_BETA,w2w,EVAL ``dimindex (:8)``])
  THEN1
   (fs [GSYM NOT_LESS] \\ fs [NOT_LESS]
    \\ fs [Eval_rw,WORD_def] \\ rpt strip_tac \\ rfs []
    \\ pop_assum (qspecl_then [`refs`,`po`] mp_tac) \\ strip_tac
    \\ qexists_tac `ck1` \\ fs []
    \\ simp [do_app_def,empty_state_def,do_conversion_def,check_type_def]
    \\ fs [shift64_lookup_def,shift8_lookup_def]
    \\ fs [fcpTheory.CART_EQ,w2w,fcpTheory.FCP_BETA,word_lsl_def,word_lsr_def])
QED

Theorem Eval_word_lsl:
   !n.
      Eval env x1 (WORD (w1:'a word)) ==>
      Eval env (ShiftExp (if dimindex (:'a) <= 8 then W8 else W64) Lsl n x1)
        (WORD (word_lsl w1 n))
Proof
  rw[Eval_rw,WORD_def] \\ fs []
  \\ pop_assum (qspecl_then [`refs`,`po`] mp_tac) \\ strip_tac
  \\ qexists_tac `ck1` \\ fs [do_app_def,empty_state_def,check_type_def]
  \\ fs [LESS_EQ_EXISTS]
  \\ qpat_x_assum ‘_ + _ = NUMERAL _’ (assume_tac o GSYM)
  \\ full_simp_tac std_ss []
  \\ fs [do_app_def,shift8_lookup_def,shift64_lookup_def]
  \\ fs [fcpTheory.CART_EQ,word_lsl_def,fcpTheory.FCP_BETA,w2w] \\ rw []
  \\ Cases_on `w1 ' (i − (n + p))` \\ fs []
QED

Theorem Eval_word_lsr:
   !n.
      Eval env x1 (WORD (w1:'a word)) ==>
      Eval env (let w = (if dimindex (:'a) <= 8 then W8 else W64) in
                let k = (if dimindex (:'a) <= 8 then 8 else 64) - dimindex(:'a) in
                  if dimindex (:'a) = 8 \/ dimindex (:'a) = 64 then
                    ShiftExp w Lsr n x1
                  else
                    ShiftExp w Lsl k (ShiftExp w Lsr (n+k) x1))
        (WORD (word_lsr w1 n))
Proof
  rw[Eval_rw,WORD_def]
  \\ first_x_assum (qspecl_then [`refs`,`po`] mp_tac) \\ strip_tac
  \\ qexists_tac `ck1` \\ fs [do_app_def,empty_state_def,check_type_def]
  \\ TRY
   (fs [do_app_def,shift8_lookup_def,shift64_lookup_def]
    \\ fs [fcpTheory.CART_EQ,word_lsr_def,fcpTheory.FCP_BETA,w2w] \\ rw []
    \\ eq_tac \\ rfs [w2w] \\ rw [] \\ rfs [w2w] \\ NO_TAC)
  \\ fs [LESS_EQ_EXISTS,do_app_def]
  \\ qpat_x_assum ‘_ + _ = NUMERAL _’ (assume_tac o GSYM)
  \\ full_simp_tac std_ss [shift8_lookup_def,shift64_lookup_def,ADD_ASSOC] \\ fs []
  \\ fs [fcpTheory.CART_EQ,word_lsr_def,word_lsl_def,fcpTheory.FCP_BETA,w2w]
  \\ rw [] \\ fs [] \\ eq_tac \\ rw [] \\ fs []
  \\ fs [fcpTheory.FCP_BETA,w2w]
  \\ imp_res_tac (DECIDE  ``p <= i ==> (i - p + n = (i + n) - p:num)``) \\ fs []
  \\ TRY (`i − p + (n + p) < 8` by decide_tac \\ fs [fcpTheory.FCP_BETA,w2w])
  \\ TRY (`i − p + (n + p) < 64` by decide_tac \\ fs [fcpTheory.FCP_BETA,w2w])
QED

Theorem Eval_word_asr:
   !n.
      Eval env x1 (WORD (w1:'a word)) ==>
      Eval env (let w = (if dimindex (:'a) <= 8 then W8 else W64) in
                let k = (if dimindex (:'a) <= 8 then 8 else 64) - dimindex(:'a) in
                  if dimindex (:'a) = 8 \/ dimindex (:'a) = 64 then
                    ShiftExp w Asr n x1
                  else
                    ShiftExp w Lsl k (ShiftExp w Asr (n+k) x1))
        (WORD (word_asr w1 n))
Proof
  rw[Eval_rw,WORD_def]
  \\ first_x_assum (qspecl_then [`refs`,`po`] mp_tac) \\ strip_tac
  \\ qexists_tac `ck1` \\ fs [do_app_def,empty_state_def,check_type_def]
  \\ TRY (* takes care of = 8 and = 64 cases *)
   (fs [do_app_def,shift8_lookup_def,shift64_lookup_def]
    \\ fs [fcpTheory.CART_EQ,word_asr_def,fcpTheory.FCP_BETA,w2w] \\ rw []
    \\ fs [word_msb_def] \\ rfs [w2w] \\ rw [] \\ rfs [w2w] \\ NO_TAC)
  \\ fs [LESS_EQ_EXISTS,do_app_def]
  \\ qpat_x_assum ‘_ + _ = NUMERAL _’ (assume_tac o GSYM)
  \\ full_simp_tac std_ss [shift8_lookup_def,shift64_lookup_def,ADD_ASSOC] \\ fs []
  \\ fs [fcpTheory.CART_EQ,word_asr_def,word_lsl_def,fcpTheory.FCP_BETA,w2w]
  \\ rw [] \\ fs [] \\ eq_tac \\ rw [] \\ fs []
  \\ fs [fcpTheory.FCP_BETA,w2w,word_msb_def]
  \\ imp_res_tac (DECIDE ``k = 8 ==> 7 = k - 1n``) \\ fs []
  \\ imp_res_tac (DECIDE ``k = 64 ==> 63 = k - 1n``) \\ fs []
  \\ pop_assum (assume_tac o GSYM)
  \\ full_simp_tac std_ss [] \\ pop_assum kall_tac
  \\ fs []
QED

Theorem Eval_word_ror:
   !n.
      Eval env x1 (WORD (w1:'a word)) ==>
      (dimindex (:'a) <> 8 ==> dimindex (:'a) = 64) ==>
      Eval env (ShiftExp (if dimindex (:'a) <= 8 then W8 else W64) Ror n x1)
        (WORD (word_ror w1 n))
Proof
  Cases_on `dimindex (:'a) = 8` \\ fs []
  \\ Cases_on `dimindex (:'a) = 64` \\ fs []
  \\ rw[Eval_rw,WORD_def]
  \\ first_x_assum (qspecl_then [`refs`,`po`] mp_tac) \\ strip_tac
  \\ qexists_tac `ck1` \\ fs [do_app_def,empty_state_def,check_type_def]
  \\ fs [LESS_EQ_EXISTS]
  \\ fs [do_app_def,shift8_lookup_def,shift64_lookup_def]
  \\ fs [fcpTheory.CART_EQ,word_ror_def,fcpTheory.FCP_BETA,w2w] \\ rw []
QED

(* variable-length shifts *)

Theorem WORD_word8[local]:
  dimindex (:'a) <= 8 ==>
  WORD (w:'a word) = WORD ((w2w w << (8 - dimindex (:'a))):word8)
Proof
  rw [WORD_def,FUN_EQ_THM,w2w_id]
QED

Theorem WORD_word64[local]:
  ~(dimindex (:'a) <= 8) /\ dimindex (:'a) <= 64 ==>
  WORD (w:'a word) = WORD ((w2w w << (64 - dimindex (:'a))):word64)
Proof
  rw [WORD_def,FUN_EQ_THM,w2w_id]
QED

Theorem Eval_WORD8_to[local]:
  dimindex (:'a) <= 8 ==> Eval env x (WORD (w:'a word)) ==>
  Eval env x (WORD ((w2w w << (8 - dimindex (:'a))):word8))
Proof
  metis_tac [WORD_word8]
QED

Theorem Eval_WORD8_from[local]:
  dimindex (:'a) <= 8 /\
  Eval env x (WORD ((w2w w << (8 - dimindex (:'a))):word8)) ==>
  Eval env x (WORD (w:'a word))
Proof
  metis_tac [WORD_word8]
QED

Theorem Eval_WORD64_to[local]:
  ~(dimindex (:'a) <= 8) ==> dimindex (:'a) <= 64 ==>
  Eval env x (WORD (w:'a word)) ==>
  Eval env x (WORD ((w2w w << (64 - dimindex (:'a))):word64))
Proof
  metis_tac [WORD_word64]
QED

Theorem Eval_WORD64_from[local]:
  ~(dimindex (:'a) <= 8) /\ dimindex (:'a) <= 64 /\
  Eval env x (WORD ((w2w w << (64 - dimindex (:'a))):word64)) ==>
  Eval env x (WORD (w:'a word))
Proof
  metis_tac [WORD_word64]
QED

Theorem WORD_dimindex[local]:
  Eval env x (WORD (w:'a word)) ==> dimindex (:'a) <= 64
Proof
  rw [Eval_rw,WORD_def]
  \\ first_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
QED

Theorem Eval_ShiftExp8[local]:
  Eval env x (WORD (w:word8)) ==>
  Eval env (App (Arith (Shift sh) (WordT W8)) [x; Lit (Word8 (shift_count8 sh n))])
    (WORD (shift8_lookup sh w n))
Proof
  rw [Eval_rw,WORD_def]
  \\ first_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ qexists_tac `ck1` \\ fs [state_component_equality]
QED

Theorem Eval_ShiftExp64[local]:
  Eval env x (WORD (w:word64)) ==>
  Eval env (App (Arith (Shift sh) (WordT W64)) [x; Lit (Word64 (shift_count64 sh n))])
    (WORD (shift64_lookup sh w n))
Proof
  rw [Eval_rw,WORD_def]
  \\ first_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ qexists_tac `ck1` \\ fs [state_component_equality]
QED

Theorem Eval_var_shift8[local]:
  Eval env x1 (WORD (w1:word8)) /\ Eval env x2 (WORD (w2:word8)) ==>
  Eval env (App (Arith (Shift sh) (WordT W8)) [x1; x2])
    (WORD (shift8_lookup sh w1 (w2n w2)))
Proof
  rw [Eval_rw] >> Eval2_tac >>
  fs [WORD_def, state_component_equality, do_app_def, check_type_def,
      do_arith_def, the_Litv_Word8_def]
QED

Theorem Eval_var_shift64[local]:
  Eval env x1 (WORD (w1:word64)) /\ Eval env x2 (WORD (w2:word64)) ==>
  Eval env (App (Arith (Shift sh) (WordT W64)) [x1; x2])
    (WORD (shift64_lookup sh w1 (w2n w2)))
Proof
  rw [Eval_rw] >> Eval2_tac >>
  fs [WORD_def, state_component_equality, do_app_def, check_type_def,
      do_arith_def, the_Litv_Word64_def]
QED

Theorem Eval_WORD_eq[local]:
  Eval env e (WORD a) /\ a = b ==> Eval env e (WORD b)
Proof
  metis_tac []
QED

Theorem w2w_lsl_bv_lemma[local]:
  dimindex (:'a) <= dimindex (:'b) ==>
  w2w (w1:'a word) << (dimindex (:'b) - dimindex (:'a)) << n =
  (w2w (w1 << n) << (dimindex (:'b) - dimindex (:'a))):'b word
Proof
  rw [fcpTheory.CART_EQ,word_lsl_def,w2w,fcpTheory.FCP_BETA]
  \\ eq_tac \\ rw [] \\ gvs [fcpTheory.FCP_BETA,w2w]
QED

Theorem w2w_lsr_bv_lemma[local]:
  dimindex (:'a) <= dimindex (:'b) ==>
  w2w (w1:'a word) << (dimindex (:'b) - dimindex (:'a)) >>> n
    >>> (dimindex (:'b) - dimindex (:'a)) << (dimindex (:'b) - dimindex (:'a)) =
  (w2w (w1 >>> n) << (dimindex (:'b) - dimindex (:'a))):'b word
Proof
  rw [fcpTheory.CART_EQ,word_lsl_def,word_lsr_def,w2w,fcpTheory.FCP_BETA]
  \\ eq_tac \\ rw [] \\ gvs [fcpTheory.FCP_BETA,w2w]
QED

Theorem w2w_asr_bv_lemma[local]:
  dimindex (:'a) <= dimindex (:'b) ==>
  w2w (w1:'a word) << (dimindex (:'b) - dimindex (:'a)) >> n
    >>> (dimindex (:'b) - dimindex (:'a)) << (dimindex (:'b) - dimindex (:'a)) =
  (w2w (w1 >> n) << (dimindex (:'b) - dimindex (:'a))):'b word
Proof
  rw [fcpTheory.CART_EQ,word_lsl_def,word_lsr_def,word_asr_def,word_msb_def,
      w2w,fcpTheory.FCP_BETA]
  \\ eq_tac \\ rw [] \\ gvs [fcpTheory.FCP_BETA,w2w]
QED

Theorem w2n_shift_count_lemma[local]:
  dimindex (:'a) <= dimindex (:'b) ==>
  w2n ((w2w (w:'a word) << (dimindex (:'b) - dimindex (:'a)) >>>
        (dimindex (:'b) - dimindex (:'a))):'b word) = w2n w
Proof
  strip_tac
  \\ `w2w w << (dimindex (:'b) - dimindex (:'a)) >>>
        (dimindex (:'b) - dimindex (:'a)) = (w2w w):'b word` by
    (rw [fcpTheory.CART_EQ,word_lsl_def,word_lsr_def,w2w,fcpTheory.FCP_BETA]
     \\ eq_tac \\ rw [] \\ gvs [fcpTheory.FCP_BETA,w2w])
  \\ simp [w2n_w2w]
QED

Theorem w2n_shift_count_eq_lemma[local]:
  dimindex (:'a) = dimindex (:'b) ==>
  w2n ((w2w (w:'a word) << (dimindex (:'b) - dimindex (:'a))):'b word) = w2n w
Proof
  simp [w2n_w2w]
QED
val var_shift_tac =
  rpt strip_tac
  \\ imp_res_tac WORD_dimindex
  \\ Cases_on `dimindex (:'a) <= 8`
  \\ imp_res_tac Eval_WORD8_to
  \\ imp_res_tac Eval_WORD64_to
  \\ asm_simp_tac (srw_ss()) [LET_THM]
  \\ ((irule Eval_WORD8_from \\ conj_tac >- first_assum ACCEPT_TAC) ORELSE
      (irule Eval_WORD64_from \\ asm_rewrite_tac []))
  \\ IF_CASES_TAC
  \\ irule Eval_WORD_eq
  \\ rpt (irule_at Any Eval_ShiftExp8 ORELSE irule_at Any Eval_ShiftExp64 ORELSE
          irule_at Any Eval_var_shift8 ORELSE irule_at Any Eval_var_shift64)
  \\ rpt (first_assum (irule_at Any))
  \\ rewrite_tac [shift8_lookup_def,shift64_lookup_def,shift_case_def,
                 word_lsl_bv_def,word_lsr_bv_def,word_asr_bv_def]
  \\ DEP_REWRITE_TAC (map (GEN_ALL o REWRITE_RULE [dimindex_8,dimindex_64] o INST_TYPE [beta|->``:8``])
                        [w2n_shift_count_lemma,w2n_shift_count_eq_lemma] @
                      map (GEN_ALL o REWRITE_RULE [dimindex_8,dimindex_64] o INST_TYPE [beta|->``:64``])
                        [w2n_shift_count_lemma,w2n_shift_count_eq_lemma])
  \\ DEP_REWRITE_TAC (map (GEN_ALL o REWRITE_RULE [dimindex_8,dimindex_64] o INST_TYPE [beta|->``:8``])
                        [w2w_lsl_bv_lemma,w2w_lsr_bv_lemma,w2w_asr_bv_lemma] @
                      map (GEN_ALL o REWRITE_RULE [dimindex_8,dimindex_64] o INST_TYPE [beta|->``:64``])
                        [w2w_lsl_bv_lemma,w2w_lsr_bv_lemma,w2w_asr_bv_lemma])
  \\ gvs []
  \\ rw [fcpTheory.CART_EQ,word_lsr_def,word_asr_def,word_msb_def,w2w,
         fcpTheory.FCP_BETA]
  \\ eq_tac \\ rw [] \\ gvs [fcpTheory.FCP_BETA,w2w];

Theorem Eval_word_lsl_bv:
  Eval env x1 (WORD (w1:'a word)) ==>
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env (let w = (if dimindex (:'a) <= 8 then W8 else W64) in
            let k = (if dimindex (:'a) <= 8 then 8 else 64) - dimindex(:'a) in
              if dimindex (:'a) = 8 \/ dimindex (:'a) = 64 then
                App (Arith (Shift Lsl) (WordT w)) [x1; x2]
              else
                App (Arith (Shift Lsl) (WordT w)) [x1; ShiftExp w Lsr k x2])
    (WORD (word_lsl_bv w1 w2))
Proof
  var_shift_tac
QED

Theorem Eval_word_lsr_bv:
  Eval env x1 (WORD (w1:'a word)) ==>
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env (let w = (if dimindex (:'a) <= 8 then W8 else W64) in
            let k = (if dimindex (:'a) <= 8 then 8 else 64) - dimindex(:'a) in
              if dimindex (:'a) = 8 \/ dimindex (:'a) = 64 then
                App (Arith (Shift Lsr) (WordT w)) [x1; x2]
              else
                ShiftExp w Lsl k (ShiftExp w Lsr k
                  (App (Arith (Shift Lsr) (WordT w)) [x1; ShiftExp w Lsr k x2])))
    (WORD (word_lsr_bv w1 w2))
Proof
  var_shift_tac
QED

Theorem Eval_word_asr_bv:
  Eval env x1 (WORD (w1:'a word)) ==>
  Eval env x2 (WORD (w2:'a word)) ==>
  Eval env (let w = (if dimindex (:'a) <= 8 then W8 else W64) in
            let k = (if dimindex (:'a) <= 8 then 8 else 64) - dimindex(:'a) in
              if dimindex (:'a) = 8 \/ dimindex (:'a) = 64 then
                App (Arith (Shift Asr) (WordT w)) [x1; x2]
              else
                ShiftExp w Lsl k (ShiftExp w Lsr k
                  (App (Arith (Shift Asr) (WordT w)) [x1; ShiftExp w Lsr k x2])))
    (WORD (word_asr_bv w1 w2))
Proof
  var_shift_tac
QED


Theorem Eval_word_ror_bv:
  Eval env x1 (WORD (w1:'a word)) ==>
  Eval env x2 (WORD (w2:'a word)) ==>
  (dimindex (:'a) = 8 \/ dimindex (:'a) = 64) ==>
  Eval env
    (App (Arith (Shift Ror) (if dimindex (:'a) <= 8 then WordT W8 else WordT W64))
       [x1; x2])
    (WORD (word_ror_bv w1 w2))
Proof
  rpt strip_tac
  \\ imp_res_tac WORD_dimindex
  \\ Cases_on `dimindex (:'a) <= 8`
  \\ imp_res_tac Eval_WORD8_to
  \\ imp_res_tac Eval_WORD64_to
  \\ asm_simp_tac (srw_ss()) []
  \\ ((irule Eval_WORD8_from \\ conj_tac >- first_assum ACCEPT_TAC) ORELSE
      (irule Eval_WORD64_from \\ asm_rewrite_tac []))
  \\ irule Eval_WORD_eq
  \\ (irule_at Any Eval_var_shift8 ORELSE irule_at Any Eval_var_shift64)
  \\ rpt (first_assum (irule_at Any))
  \\ gvs [shift8_lookup_def,shift64_lookup_def,word_ror_bv_def,w2n_w2w]
  \\ rw [fcpTheory.CART_EQ,word_ror_def,w2w,fcpTheory.FCP_BETA]
QED

val _ = augment_srw_ss [
    rewrites [float_to_fp64_fp64_to_float]
  ]

Definition lift_fp_top_def:
  lift_fp_top f f1 f2 f3 =
  fp64_to_float (fp_top_comp f (float_to_fp64 f1) (float_to_fp64 f2)
                             (float_to_fp64 f3))
End

Definition float64_fix_NaN_def:
  float64_fix_NaN (f:(52,11)float) = fp64_to_float (fix_NaN (float_to_fp64 f))
End

Definition float64_fma_def:
  float64_fma (f1:(52,11)float) f2 f3 =
  float64_fix_NaN (SND (float_mul_add roundTiesToEven f1 f2 f3))
End

Theorem Eval_FLOAT_FMA:
  ∀f1 f2 f3.
    Eval env x2 (FLOAT64 f2) ⇒
    Eval env x3 (FLOAT64 f3) ⇒
    Eval env x1 (FLOAT64 f1) ⇒
    Eval env
         (App (Arith FMA Float64T) [x1; x2; x3])
         (FLOAT64 (float64_fma f2 f3 f1))
Proof
  rw[Eval_rw,FLOAT64_def, lift_fp_top_def]
  \\ first_x_assum mp_tac
  \\ first_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ strip_tac
  \\ drule evaluate_add_to_clock
  \\ last_x_assum (qspecl_then [`refs++refs'`,`po'`] strip_assume_tac)
  \\ drule evaluate_add_to_clock
  \\ first_x_assum (qspecl_then [`refs++refs'++refs''`,`po''`] strip_assume_tac)
  \\ drule evaluate_add_to_clock
  \\ rpt (disch_then assume_tac)
  \\ pop_assum (qspec_then `ck1' + ck1''` strip_assume_tac)
  \\ fs[] \\ qexists_tac `ck1 + ck1' + ck1''` \\ fs[]
  \\ fs[empty_state_def, do_app_def, state_component_equality]
  \\ fs [check_type_def,do_arith_def]
  \\ fs [fpfma_def, lift_fp_top_def, float64_fma_def, float64_fix_NaN_def,
         fp64_to_float_float_to_fp64, fp64_mul_add_def]
QED

Definition lift_fp_bop_def:
  lift_fp_bop f f1 f2 =
  fp64_to_float (fp_bop_comp f (float_to_fp64 f1) (float_to_fp64 f2))
End

Definition float64_add_def:
  float64_add = lift_fp_bop FP_Add
End

Theorem float64_add_thm:
  float64_add f1 f2 = float64_fix_NaN (SND (float_add roundTiesToEven f1 f2))
Proof
  simp[float64_add_def, lift_fp_bop_def, fp_bop_comp_def, fp64_add_def,
       float64_fix_NaN_def,
       fp64_to_float_float_to_fp64, float_to_fp64_fp64_to_float]
QED

Definition float64_sub_def:
  float64_sub = lift_fp_bop FP_Sub
End

Theorem float64_sub_thm:
  float64_sub f1 f2 = float64_fix_NaN (SND (float_sub roundTiesToEven f1 f2))
Proof
  simp[float64_sub_def, lift_fp_bop_def, fp_bop_comp_def, fp64_sub_def,
       float64_fix_NaN_def,
       fp64_to_float_float_to_fp64, float_to_fp64_fp64_to_float]
QED

Definition float64_mul_def:
  float64_mul = lift_fp_bop FP_Mul
End

Theorem float64_mul_thm:
  float64_mul f1 f2 = float64_fix_NaN (SND (float_mul roundTiesToEven f1 f2))
Proof
  simp[float64_mul_def, lift_fp_bop_def, fp_bop_comp_def, fp64_mul_def,
       float64_fix_NaN_def,
       fp64_to_float_float_to_fp64, float_to_fp64_fp64_to_float]
QED

Definition float64_div_def:
  float64_div = lift_fp_bop FP_Div
End

Theorem float64_div_thm:
  float64_div f1 f2 = float64_fix_NaN (SND (float_div roundTiesToEven f1 f2))
Proof
  simp[float64_div_def, lift_fp_bop_def, fp_bop_comp_def, fp64_div_def,
       float64_fix_NaN_def,
       fp64_to_float_float_to_fp64, float_to_fp64_fp64_to_float]
QED

Theorem Eval_FLOAT_ADD:
  ∀f1 f2.
    Eval env x1 (FLOAT64 f1) ⇒
    Eval env x2 (FLOAT64 f2) ⇒
    Eval env (App (Arith Add Float64T) [x1; x2]) (FLOAT64 (float64_add f1 f2))
Proof
  rw[Eval_rw,FLOAT64_def,lift_fp_bop_def]
  \\ Eval2_tac \\ fs [do_app_def] \\ rw []
  \\ fs[empty_state_def, do_app_def, state_component_equality,
        do_arith_def, fp_bop_comp_def,GSYM float64_add_def, check_type_def]
  \\ EVAL_TAC
QED

Theorem Eval_FLOAT_SUB:
  ∀f1 f2.
    Eval env x1 (FLOAT64 f1) ⇒
    Eval env x2 (FLOAT64 f2) ⇒
    Eval env (App (Arith Sub Float64T) [x1; x2]) (FLOAT64 (float64_sub f1 f2))
Proof
  rw[Eval_rw,FLOAT64_def,lift_fp_bop_def]
  \\ Eval2_tac \\ fs [do_app_def] \\ rw []
  \\ fs[empty_state_def, do_app_def, state_component_equality,
        do_arith_def, fp_bop_comp_def,GSYM float64_add_def, check_type_def]
  \\ EVAL_TAC
QED

Theorem Eval_FLOAT_MULT:
  ∀f1 f2.
    Eval env x1 (FLOAT64 f1) ⇒
    Eval env x2 (FLOAT64 f2) ⇒
    Eval env (App (Arith Mul Float64T) [x1; x2]) (FLOAT64 (float64_mul f1 f2))
Proof
  rw[Eval_rw,FLOAT64_def,lift_fp_bop_def]
  \\ Eval2_tac \\ fs [do_app_def] \\ rw []
  \\ fs[empty_state_def, do_app_def, state_component_equality,
        do_arith_def, fp_bop_comp_def,GSYM float64_add_def, check_type_def]
  \\ EVAL_TAC
QED

Theorem Eval_FLOAT_DIV:
  ∀f1 f2.
    Eval env x1 (FLOAT64 f1) ⇒
    Eval env x2 (FLOAT64 f2) ⇒
    Eval env (App (Arith (Div RoundDown) Float64T) [x1; x2]) (FLOAT64 (float64_div f1 f2))
Proof
  rw[Eval_rw,FLOAT64_def,lift_fp_bop_def]
  \\ Eval2_tac \\ fs [do_app_def] \\ rw []
  \\ fs[empty_state_def, do_app_def, state_component_equality,
        do_arith_def, fp_bop_comp_def,GSYM float64_add_def, check_type_def]
  \\ EVAL_TAC
QED

Definition lift_fp_cmp_def:
  lift_fp_cmp f f1 f2 = fp_cmp f (float_to_fp64 f1) (float_to_fp64 f2)
End

Definition float64_less_def:
  float64_less = lift_fp_cmp Lt
End

Theorem float64_less_thm:
  float64_less f1 f2 = float_less_than f1 f2
Proof
  simp[float64_less_def, lift_fp_cmp_def, fp_cmp_def, fp64_lessThan_def,
       fp64_to_float_float_to_fp64, float_to_fp64_fp64_to_float]
QED

Definition float64_less_equal_def:
  float64_less_equal = lift_fp_cmp Leq
End

Theorem float64_less_equal_thm:
  float64_less_equal f1 f2 = float_less_equal f1 f2
Proof
  simp[float64_less_equal_def, lift_fp_cmp_def, fp_cmp_def,
       fp64_lessEqual_def,
       fp64_to_float_float_to_fp64, float_to_fp64_fp64_to_float]
QED

Definition float64_greater_def:
  float64_greater = lift_fp_cmp Gt
End

Theorem float64_greater_thm:
  float64_greater f1 f2 = float_greater_than f1 f2
Proof
  simp[float64_greater_def, lift_fp_cmp_def, fp_cmp_def, fp64_greaterThan_def,
       fp64_to_float_float_to_fp64, float_to_fp64_fp64_to_float]
QED

Definition float64_greater_equal_def:
  float64_greater_equal = lift_fp_cmp Geq
End

Theorem float64_greater_equal_thm:
  float64_greater_equal f1 f2 = float_greater_equal f1 f2
Proof
  simp[float64_greater_equal_def, lift_fp_cmp_def, fp_cmp_def,
       fp64_greaterEqual_def,
       fp64_to_float_float_to_fp64, float_to_fp64_fp64_to_float]
QED

Definition float64_equal_def:
  float64_equal f1 f2 = fp64_equal (float_to_fp64 f1) (float_to_fp64 f2)
End

Theorem float64_equal_thm:
  float64_equal f1 f2 = float_equal f1 f2
Proof
  simp[float64_equal_def, lift_fp_cmp_def, fp64_equal_def,
       fp64_to_float_float_to_fp64, float_to_fp64_fp64_to_float]
QED

Theorem Eval_FP_cmp[local]:
  !cmp f1 f2.
    Eval env x1 (FLOAT64 f1) ==>
    Eval env x2 (FLOAT64 f2) ==>
    Eval env (App (Test (Compare cmp) Float64T) [x1;x2]) (BOOL (lift_fp_cmp cmp f1 f2))
Proof
  rw[Eval_rw,FLOAT64_def,BOOL_def,lift_fp_cmp_def]
  \\ Eval2_tac \\ fs [do_app_def,do_test_def,dest_Litv_def] \\ rw []
  \\ fs[empty_state_def, Boolv_def]
QED

local
  fun f name q = let
    val th = SIMP_RULE (srw_ss())
                       [fp_cmp_comp_def,
                        GSYM float64_less_def,
                        GSYM float64_less_equal_def,
                        GSYM float64_greater_def,
                        GSYM float64_greater_equal_def,
                        GSYM float64_equal_def]
                       (Q.SPEC q Eval_FP_cmp)
    val _ = save_thm("Eval_" ^ name,SPEC_ALL th)
   in th end
in
  val Eval_FLOAT_LESS = f "FLOAT_LESS" `Lt`
  val Eval_FLOAT_LESS_EQ = f "FLOAT_LESS_EQ" `Leq`
  val Eval_FLOAT_GREATER = f "FLOAT_GREATER" `Gt`
  val Eval_FLOAT_GREATER_EQ = f "FLOAT_GREATER_EQ" `Geq`
end;

Theorem Eval_FLOAT_EQ:
  Eval env x1 (FLOAT64 f1) ==>
  Eval env x2 (FLOAT64 f2) ==>
  Eval env (App (Test Equal Float64T) [x1;x2]) (BOOL (float64_equal f1 f2))
Proof
  rw[Eval_rw,FLOAT64_def,BOOL_def,lift_fp_cmp_def]
  \\ Eval2_tac \\ fs [do_app_def,do_test_def,dest_Litv_def] \\ rw []
  \\ fs[empty_state_def, Boolv_def, check_type_def,
        the_Litv_Float64_def, float64_equal_def]
QED

Definition lift_fp_uop_def:
  lift_fp_uop f f1 = fp64_to_float (fp_uop_comp f (float_to_fp64 f1))
End

Definition float64_abs_def:
  float64_abs = lift_fp_uop FP_Abs
End

Theorem float64_abs_thm:
  float64_abs f1 = float_abs f1
Proof
  simp[float64_abs_def, lift_fp_uop_def, fp_uop_comp_def, fp64_abs_def,
       fp64_to_float_float_to_fp64, float_to_fp64_fp64_to_float]
QED

Definition float64_neg_def:
  float64_neg = lift_fp_uop FP_Neg
End

Theorem float64_neg_thm:
  float64_neg f1 = float_negate f1
Proof
  simp[float64_neg_def, lift_fp_uop_def, fp_uop_comp_def, fp64_negate_def,
       fp64_to_float_float_to_fp64, float_to_fp64_fp64_to_float]
QED

Definition float64_sqrt_def:
  float64_sqrt = lift_fp_uop FP_Sqrt
End

Theorem float64_sqrt_thm:
  float64_sqrt f1 = float64_fix_NaN (SND (float_sqrt roundTiesToEven f1))
Proof
  simp[float64_sqrt_def, lift_fp_uop_def, fp_uop_comp_def, fp64_sqrt_def,
       float64_fix_NaN_def,
       fp64_to_float_float_to_fp64, float_to_fp64_fp64_to_float]
QED

Theorem Eval_FLOAT_ABS:
  ∀f1.
    Eval env x1 (FLOAT64 f1) ⇒
    Eval env (App (Arith Absolute Float64T) [x1]) (FLOAT64 (float64_abs f1))
Proof
  rw[Eval_rw, FLOAT64_def]
  \\ first_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ fs[empty_state_def]
  \\ qexists_tac `ck1`
  \\ fs[do_app_def, state_component_equality, fp_uop_comp_def, do_arith_def, check_type_def]
  \\ EVAL_TAC
QED

Theorem Eval_FLOAT_NEG:
  ∀f1.
    Eval env x1 (FLOAT64 f1) ⇒
    Eval env (App (Arith Neg Float64T) [x1]) (FLOAT64 (float64_neg f1))
Proof
  rw[Eval_rw, FLOAT64_def]
  \\ first_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ fs[empty_state_def]
  \\ qexists_tac `ck1`
  \\ fs[do_app_def, state_component_equality, fp_uop_comp_def, do_arith_def, check_type_def]
  \\ EVAL_TAC
QED

Theorem Eval_FLOAT_SQRT:
  ∀f1.
    Eval env x1 (FLOAT64 f1) ⇒
    Eval env (App (Arith Sqrt Float64T) [x1]) (FLOAT64 (float64_sqrt f1))
Proof
  rw[Eval_rw, FLOAT64_def]
  \\ first_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ fs[empty_state_def]
  \\ qexists_tac `ck1`
  \\ fs[do_app_def, state_component_equality, fp_uop_comp_def, do_arith_def, check_type_def]
  \\ EVAL_TAC
QED

Theorem Eval_FP_fromWord:
  !w1.
    Eval env x1 (WORD (w1:word64)) ==>
    Eval env (App (FromTo (WordT W64) Float64T) [x1]) (FLOAT64 (fp64_to_float w1))
Proof
  rw[Eval_rw,WORD_def,FLOAT64_def] >>
  first_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac) >>
  fs[empty_state_def] >>
  qexists_tac `ck1` >>
  simp[do_app_def,check_type_def,do_conversion_def]
QED

Theorem Eval_FP_toWord:
  !f1.
    Eval env x1 (FLOAT64 f1) ==>
    Eval env (App (FromTo Float64T (WordT W64)) [x1]) (WORD (float_to_fp64 f1))
Proof
  rw[Eval_rw,WORD_def,FLOAT64_def] >>
  first_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac) >>
  fs[empty_state_def] >>
  qexists_tac `ck1` >>
  simp[do_app_def,check_type_def,do_conversion_def]
QED


(* list definition *)

Definition LIST_TYPE_def:
  (LIST_TYPE a (x_2::x_1) v <=>
     ?v2_1 v2_2.
       v = Conv (SOME (TypeStamp «::» 1 1)) [v2_1; v2_2] /\
       a x_2 v2_1 /\ LIST_TYPE a x_1 v2_2) /\
  (LIST_TYPE a [] v <=>
     v = Conv (SOME (TypeStamp «[]» 1 0)) [])
End

Theorem LIST_TYPE_SIMP' = Q.prove(
  `!xs b. CONTAINER LIST_TYPE
              (\x v. if b x \/ MEM x xs then p x v else ARB) xs =
           LIST_TYPE (p:('a -> v -> bool)) xs`,
  Induct THEN FULL_SIMP_TAC std_ss [FUN_EQ_THM,LIST_TYPE_def,MEM,
    DISJ_ASSOC,CONTAINER_def]) |> GSYM

Theorem LIST_TYPE_SIMP = LIST_TYPE_SIMP'
  |> Q.SPECL [`xs`,`\x.F`] |> SIMP_RULE std_ss []

Theorem LIST_TYPE_IF_ELIM:
 !v. LIST_TYPE (\x v. if MEM x l then P x v else Q x v) l v = LIST_TYPE P l v
Proof
  `!l' v. (!x. MEM x l ⇒ MEM x l') ⇒
  LIST_TYPE (\x v. if MEM x l' then P x v else Q x v) l v = LIST_TYPE P l v`
   suffices_by metis_tac[]
  >> Induct_on `l`
  >> fs[LIST_TYPE_def]
QED

Theorem LIST_TYPE_mono:
   ∀P Q l v.
   LIST_TYPE P l v ∧ (∀x v. MEM x l ∧ P x v ⇒ Q x v) ⇒
   LIST_TYPE Q l v
Proof
  ntac 2 gen_tac \\ Induct \\ rw[LIST_TYPE_def]
QED

Definition LIST_v_def:
  LIST_v a_v [] = Conv (SOME (TypeStamp «[]» 1 0)) [] /\
  LIST_v a_v (x :: xs) = Conv (SOME (TypeStamp «::» 1 1)) [a_v x; LIST_v a_v xs]
End

Theorem IsTypeRep_LIST:
  IsTypeRep a_v a ==> IsTypeRep (LIST_v a_v) (LIST_TYPE a)
Proof
  rw [] \\ fs [IsTypeRep_def]
  \\ Induct
  \\ simp [LIST_v_def, LIST_TYPE_def]
QED

(* pair definition *)

Definition PAIR_TYPE_def:
    PAIR_TYPE a b (x_2:'a,x_1:'b) v <=>
    ?v1_1 v1_2. v = Conv NONE [v1_1; v1_2] /\ a x_2 v1_1 /\ b x_1 v1_2
End

Theorem PAIR_TYPE_SIMP = Q.prove(
  `!x. CONTAINER PAIR_TYPE (\y v. if y = FST x then a y v else ARB)
                           (\y v. if y = SND x then b y v else ARB) x =
        PAIR_TYPE (a:('a -> v -> bool)) (b:('b -> v -> bool)) x`,
  Cases \\ SIMP_TAC std_ss [PAIR_TYPE_def,CONTAINER_def,FUN_EQ_THM])
  |> GSYM |> SPEC_ALL

Definition PAIR_v_def:
  PAIR_v a_v b_v (x, y) = Conv NONE [a_v x; b_v y]
End

Theorem IsTypeRep_PAIR:
  IsTypeRep a_v a /\ IsTypeRep b_v b ==> IsTypeRep (PAIR_v a_v b_v) (PAIR_TYPE a b)
Proof
  simp [IsTypeRep_def, FORALL_PROD, PAIR_v_def, PAIR_TYPE_def]
QED

(* characters *)

Theorem Eval_Ord:
    Eval env x (CHAR c) ==>
    Eval env (App (FromTo CharT IntT) [x]) (NUM (ORD c))
Proof
  rw[Eval_rw,CHAR_def,NUM_def,INT_def]
  \\ first_x_assum (qspecl_then [`refs`,`po`] mp_tac) \\ strip_tac
  \\ qexists_tac `ck1`
  \\ fs [do_app_def,empty_state_def,check_type_def,do_conversion_def]
QED

Theorem Eval_Chr:
    Eval env x (NUM n) ==>
    n < 256 ==>
    Eval env (App (FromTo IntT CharT) [x]) (CHAR (CHR n))
Proof
  rw[Eval_rw,CHAR_def,NUM_def,INT_def]
  \\ first_x_assum (qspecl_then [`refs`,`po`] mp_tac) \\ strip_tac
  \\ qexists_tac `ck1`
  \\ fs [do_app_def,empty_state_def,check_type_def,do_conversion_def]
  \\ simp[integerTheory.INT_ABS_NUM]
  \\ srw_tac[DNF_ss][]
  \\ intLib.COOPER_TAC
QED

Theorem Eval_char_to_word8:
    Eval env x (CHAR c) ==>
    Eval env (App (FromTo CharT (WordT W8)) [x]) (WORD (char_to_word8 c))
Proof
  rw[Eval_rw,CHAR_def,NUM_def,INT_def,WORD_def]
  \\ first_x_assum (qspecl_then [`refs`,`po`] mp_tac) \\ strip_tac
  \\ qexists_tac `ck1`
  \\ fs [do_app_def,empty_state_def,check_type_def,do_conversion_def]
QED

Theorem Eval_word8_to_char:
    Eval env x (WORD c) ==>
    Eval env (App (FromTo (WordT W8) CharT) [x]) (CHAR (word8_to_char c))
Proof
  rw[Eval_rw,CHAR_def,NUM_def,INT_def,WORD_def]
  \\ first_x_assum (qspecl_then [`refs`,`po`] mp_tac) \\ strip_tac
  \\ qexists_tac `ck1`
  \\ fs [do_app_def,empty_state_def,check_type_def,do_conversion_def]
QED

Theorem Boolv_11:
   (Boolv b1 = Boolv b2) <=> (b1 = b2)
Proof
  Cases_on `b1` \\ Cases_on `b2` \\ EVAL_TAC
QED

Theorem Eval_char_lt:
  Eval env x1 (CHAR c1) ==>
  Eval env x2 (CHAR c2) ==>
  Eval env (App (Test (Compare Lt) CharT) [x1;x2]) (BOOL (c1 < c2))
Proof
  rw[Eval_rw,CHAR_def,NUM_def,INT_def]
  \\ Eval2_tac \\ fs [do_app_def,empty_state_def]
  \\ rw[BOOL_def,Boolv_11,do_test_def,dest_Litv_def]
  \\ rw[stringTheory.char_lt_def]
QED

Theorem Eval_char_le:
  Eval env x1 (CHAR c1) ==>
  Eval env x2 (CHAR c2) ==>
  Eval env (App (Test (Compare Leq) CharT) [x1;x2]) (BOOL (c1 <= c2))
Proof
  rw[Eval_rw,CHAR_def,NUM_def,INT_def]
  \\ Eval2_tac \\ fs [do_app_def,empty_state_def]
  \\ rw[BOOL_def,Boolv_11,do_test_def,dest_Litv_def]
  \\ rw[stringTheory.char_le_def]
QED

Theorem Eval_char_gt = Eval_char_lt
  |> REWRITE_RULE [GSYM char_gt_def,char_lt_def,GSYM GREATER_DEF,AND_IMP_INTRO]
  |> Q.INST [‘x1’|->‘x2’,‘x2’|->‘x1’,‘c1’|->‘c2’,‘c2’|->‘c1’]
  |> ONCE_REWRITE_RULE [CONJ_COMM]
  |> REWRITE_RULE [GSYM AND_IMP_INTRO];

Theorem Eval_char_ge = Eval_char_le
  |> REWRITE_RULE [GSYM char_ge_def,char_le_def,GSYM GREATER_EQ,AND_IMP_INTRO]
  |> Q.INST [‘x1’|->‘x2’,‘x2’|->‘x1’,‘c1’|->‘c2’,‘c2’|->‘c1’]
  |> ONCE_REWRITE_RULE [CONJ_COMM]
  |> REWRITE_RULE [GSYM AND_IMP_INTRO];

Theorem Eval_char_eq:
  Eval env x1 (CHAR c1) ==>
  Eval env x2 (CHAR c2) ==>
  Eval env (App (Test Equal CharT) [x1; x2]) (BOOL (c1 = c2))
Proof
  simp [Eval_rw,CHAR_def] \\ rw []
  \\ Eval2_tac
  \\ fs [do_app_def,do_test_def,check_type_def,do_eq_def,lit_same_type_def]
  \\ rw[state_component_equality]
  \\ fs [ctor_same_type_def,same_type_def,BOOL_def]
QED

(* strings *)

Theorem LIST_TYPE_CHAR_v_to_char_list:
   ∀l v. LIST_TYPE CHAR l v ⇒ v_to_char_list v = SOME l
Proof
  Induct
  \\ simp[LIST_TYPE_def,v_to_char_list_def,PULL_EXISTS,CHAR_def]
  \\ EVAL_TAC \\ simp []
QED

val tac1 =
  rw[Eval_rw,WORD_def]
  \\ first_x_assum (qspecl_then [`refs`,`po`] mp_tac) \\ strip_tac
  \\ qexists_tac `ck1` \\ fs [do_app_def,empty_state_def]
  \\ rw[BOOL_def,Boolv_11] \\ fs[STRING_TYPE_def]

val tac2 =
  rw[Eval_rw,CHAR_def,NUM_def,INT_def]
  \\ Eval2_tac \\ fs [do_app_def,empty_state_def]
  \\ rw[BOOL_def,Boolv_11] \\ fs[STRING_TYPE_def]

Theorem Eval_implode:
   !env x1 l.
      Eval env x1 (LIST_TYPE CHAR l) ==>
      Eval env (App Implode [x1]) (STRING_TYPE (implode l))
Proof
  tac1 \\ fs [option_case_eq,pair_case_eq]
  \\ metis_tac[LIST_TYPE_CHAR_v_to_char_list,
               stringTheory.IMPLODE_EXPLODE_I]
QED

Theorem Eval_explode:
   !env x1 l.
      Eval env x1 (STRING_TYPE s) ==>
      Eval env (App Explode [x1]) (LIST_TYPE CHAR (explode s))
Proof
  tac1 \\ fs [option_case_eq,pair_case_eq]
  \\ Cases_on `s` \\ fs [STRING_TYPE_def]
  \\ rpt (pop_assum kall_tac)
  \\ Induct_on `s'`
  \\ fs [LIST_TYPE_def,list_to_v_def,CHAR_def,list_type_num_def]
QED

Theorem Eval_strlen:
   !env x1 s.
      Eval env x1 (STRING_TYPE s) ==>
      Eval env (App Strlen [x1]) (NUM (strlen s))
Proof
  Cases_on`s` \\ tac1
  \\ fs[NUM_def,INT_def,mlstringTheory.strlen_def]
  \\ metis_tac[]
QED

Theorem Eval_scan_eq:
   !env x1 x2 x3 x4 start end c s.
      Eval env x1 (NUM start) ==>
      Eval env x2 (NUM end) ==>
      Eval env x3 (CHAR c) ==>
      Eval env x4 (STRING_TYPE s) ==>
      start ≤ strlen s ∧ end ≤ strlen s ==>
      Eval env (App StrScanEq [x1; x2; x3; x4]) (NUM (scan_eq start end c s))
Proof
  rw [Eval_rw,NUM_def,INT_def,CHAR_def,STRING_TYPE_def]
  \\ qpat_x_assum `!r p. ?ck r' left p'. evaluate _ env [x4] = _`
       (qspecl_then [`refs`,`po`] (qx_choosel_then
         [`clock4`,`added4`,`left4`,`po4`] strip_assume_tac))
  \\ qpat_x_assum `!r p. ?ck r' left p'. evaluate _ env [x3] = _`
       (qspecl_then [`refs ++ added4`,`po4`] (qx_choosel_then
         [`clock3`,`added3`,`left3`,`po3`] strip_assume_tac))
  \\ qpat_x_assum `!r p. ?ck r' left p'. evaluate _ env [x2] = _`
       (qspecl_then [`refs ++ added4 ++ added3`,`po3`] (qx_choosel_then
         [`clock2`,`added2`,`left2`,`po2`] strip_assume_tac))
  \\ qpat_x_assum `!r p. ?ck r' left p'. evaluate _ env [x1] = _`
       (qspecl_then [`refs ++ added4 ++ added3 ++ added2`,`po2`] (qx_choosel_then
         [`clock1`,`added1`,`left1`,`po1`] strip_assume_tac))
  \\ qpat_x_assum `evaluate _ env [x4] = _`
       (assume_tac o Q.SPEC `clock3 + clock2 + clock1` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qpat_x_assum `evaluate _ env [x3] = _`
       (assume_tac o Q.SPEC `left4 + clock2 + clock1` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qpat_x_assum `evaluate _ env [x2] = _`
       (assume_tac o Q.SPEC `left4 + left3 + clock1` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qpat_x_assum `evaluate _ env [x1] = _`
       (assume_tac o Q.SPEC `left4 + left3 + left2` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qexists_tac `clock4 + clock3 + clock2 + clock1`
  \\ fs [AC ADD_ASSOC ADD_COMM]
  \\ Q.LIST_EXISTS_TAC
       [`added4 ++ added3 ++ added2 ++ added1`, `left1 + (left2 + (left3 + left4))`, `po1`]
  \\ simp [do_app_def,state_component_equality]
QED

Theorem Eval_scan_neq:
   !env x1 x2 x3 x4 start end c s.
      Eval env x1 (NUM start) ==>
      Eval env x2 (NUM end) ==>
      Eval env x3 (CHAR c) ==>
      Eval env x4 (STRING_TYPE s) ==>
      start ≤ strlen s ∧ end ≤ strlen s ==>
      Eval env (App StrScanNeq [x1; x2; x3; x4]) (NUM (scan_neq start end c s))
Proof
  rw [Eval_rw,NUM_def,INT_def,CHAR_def,STRING_TYPE_def]
  \\ qpat_x_assum `!r p. ?ck r' left p'. evaluate _ env [x4] = _`
       (qspecl_then [`refs`,`po`] (qx_choosel_then
         [`clock4`,`added4`,`left4`,`po4`] strip_assume_tac))
  \\ qpat_x_assum `!r p. ?ck r' left p'. evaluate _ env [x3] = _`
       (qspecl_then [`refs ++ added4`,`po4`] (qx_choosel_then
         [`clock3`,`added3`,`left3`,`po3`] strip_assume_tac))
  \\ qpat_x_assum `!r p. ?ck r' left p'. evaluate _ env [x2] = _`
       (qspecl_then [`refs ++ added4 ++ added3`,`po3`] (qx_choosel_then
         [`clock2`,`added2`,`left2`,`po2`] strip_assume_tac))
  \\ qpat_x_assum `!r p. ?ck r' left p'. evaluate _ env [x1] = _`
       (qspecl_then [`refs ++ added4 ++ added3 ++ added2`,`po2`] (qx_choosel_then
         [`clock1`,`added1`,`left1`,`po1`] strip_assume_tac))
  \\ qpat_x_assum `evaluate _ env [x4] = _`
       (assume_tac o Q.SPEC `clock3 + clock2 + clock1` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qpat_x_assum `evaluate _ env [x3] = _`
       (assume_tac o Q.SPEC `left4 + clock2 + clock1` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qpat_x_assum `evaluate _ env [x2] = _`
       (assume_tac o Q.SPEC `left4 + left3 + clock1` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qpat_x_assum `evaluate _ env [x1] = _`
       (assume_tac o Q.SPEC `left4 + left3 + left2` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qexists_tac `clock4 + clock3 + clock2 + clock1`
  \\ fs [AC ADD_ASSOC ADD_COMM]
  \\ Q.LIST_EXISTS_TAC
       [`added4 ++ added3 ++ added2 ++ added1`, `left1 + (left2 + (left3 + left4))`, `po1`]
  \\ simp [do_app_def,state_component_equality]
QED

Theorem Eval_strsub:
   !env x1 x2 s n.
      Eval env x1 (STRING_TYPE s) ==>
      Eval env x2 (NUM n) ==>
      n < strlen s ==>
      Eval env (App Strsub [x1; x2]) (CHAR (strsub s n))
Proof
  tac2 \\ Cases_on `s` \\ fs [STRING_TYPE_def,NUM_def,INT_def]
  \\ fs[STRING_TYPE_def,CHAR_def,stringTheory.IMPLODE_EXPLODE_I,NUM_def,INT_def]
QED

Theorem Eval_strsub_unsafe:
   !env x1 x2 s n.
      Eval env x1 (STRING_TYPE s) ==>
      Eval env x2 (NUM n) ==>
      n < strlen s ==>
      Eval env (App Strsub_unsafe [x1; x2]) (CHAR (strsub_unsafe s n))
Proof
  tac2 \\ Cases_on `s` \\ fs [STRING_TYPE_def,NUM_def,INT_def]
  \\ fs[STRING_TYPE_def,CHAR_def,mlstringTheory.strsub_unsafe_def,NUM_def,INT_def]
QED

Theorem Eval_concat:
   ∀env x ls.
     Eval env x (LIST_TYPE STRING_TYPE ls) ==>
     Eval env (App Strcat [x]) (STRING_TYPE (concat ls))
Proof
  tac1 \\ fs [option_case_eq,pair_case_eq,PULL_EXISTS]
  \\ qhdtm_x_assum`evaluate`kall_tac
  \\ pop_assum mp_tac
  \\ qid_spec_tac`res`
  \\ Induct_on`ls`
  \\ rw[LIST_TYPE_def,v_to_list_def,vs_to_string_def,STRING_TYPE_def]
  THEN1 EVAL_TAC
  \\ fs[v_to_list_def,LIST_TYPE_def]
  \\ first_x_assum drule \\ rw[]
  \\ rename1`concat (s::ls)`
  \\ Cases_on`s` \\ fs[STRING_TYPE_def]
  \\ rw[vs_to_string_def]
  \\ fs[concat_def,STRING_TYPE_def] \\ EVAL_TAC
QED

Theorem Eval_substring:
   ∀env x1 x2 x3 len off st.
    Eval env x1 (STRING_TYPE st) ==>
    Eval env x2 (NUM off) ==>
    Eval env x3 (NUM len) ==>
      off + len <= strlen st ==>
    Eval env (App CopyStrStr [x1; x2; x3]) (STRING_TYPE (substring st off len))
Proof
  fs [Eval_rw] \\ rw []
  \\ rw[Eval_rw,WORD_def]
  \\ first_x_assum (qspecl_then [`refs`,`po`] mp_tac) \\ strip_tac
  \\ first_x_assum (qspecl_then [`refs++refs'`,`po'`] mp_tac) \\ strip_tac
  \\ first_x_assum (qspecl_then [`refs++refs'++refs''`,`po''`] mp_tac) \\ strip_tac
  \\ drule evaluate_add_to_clock
  \\ qpat_x_assum `evaulate _ _ _ = _` kall_tac \\ fs []
  \\ drule evaluate_add_to_clock
  \\ qpat_x_assum `evaulate _ _ _ = _` kall_tac \\ fs []
  \\ drule evaluate_add_to_clock
  \\ qpat_x_assum `evaulate _ _ _ = _` kall_tac \\ fs []
  \\ disch_then (qspec_then `ck1' + ck1''` assume_tac)
  \\ disch_then (qspec_then `ck2 + ck1''` assume_tac)
  \\ disch_then (qspec_then `ck2 + ck2'` assume_tac)
  \\ qexists_tac `ck1+ck1'+ck1''` \\ fs [do_app_def]
  \\ Cases_on`st` \\ fs[STRING_TYPE_def,empty_state_def]
  \\ fs[NUM_def,INT_def,IMPLODE_EXPLODE_I]
  \\ rw[copy_array_def,INT_ABS_NUM,INT_ADD,
        substring_def,SEG_TAKE_DROP,STRING_TYPE_def]
QED

val str_cmp_tac =
  Cases_on ‘s1’ \\ Cases_on ‘s2’
  \\ simp [Eval_rw,STRING_TYPE_def] \\ rw [] \\ Eval2_tac
  \\ fs [do_app_def,do_test_def,check_type_def,do_eq_def,lit_same_type_def]
  \\ rw[state_component_equality]
  \\ fs [ctor_same_type_def,same_type_def,BOOL_def];

Theorem Eval_str_eq:
  Eval env x1 (STRING_TYPE s1) ==>
  Eval env x2 (STRING_TYPE s2) ==>
  Eval env (App (Test Equal StrT) [x1; x2]) (BOOL (s1 = s2))
Proof
  str_cmp_tac
QED

Theorem Eval_mlstring_lt:
  Eval env x1 (STRING_TYPE s1) ==>
  Eval env x2 (STRING_TYPE s2) ==>
  Eval env (App (Test (Compare Lt) StrT) [x1; x2]) (BOOL (mlstring_lt s1 s2))
Proof
  str_cmp_tac
QED

Theorem Eval_mlstring_le:
  Eval env x1 (STRING_TYPE s1) ==>
  Eval env x2 (STRING_TYPE s2) ==>
  Eval env (App (Test (Compare Leq) StrT) [x1; x2]) (BOOL (mlstring_le s1 s2))
Proof
  str_cmp_tac
QED

Theorem Eval_mlstring_gt:
  Eval env x1 (STRING_TYPE s1) ==>
  Eval env x2 (STRING_TYPE s2) ==>
  Eval env (App (Test (Compare Gt) StrT) [x1; x2]) (BOOL (mlstring_gt s1 s2))
Proof
  str_cmp_tac
QED

Theorem Eval_mlstring_ge:
  Eval env x1 (STRING_TYPE s1) ==>
  Eval env x2 (STRING_TYPE s2) ==>
  Eval env (App (Test (Compare Geq) StrT) [x1; x2]) (BOOL (mlstring_ge s1 s2))
Proof
  str_cmp_tac
QED

Theorem Eval_fast_lt:
  Eval env x1 (STRING_TYPE s1) ==>
  Eval env x2 (STRING_TYPE s2) ==>
  Eval env (App (Test (AltCompare Lt) StrT) [x1; x2]) (BOOL (fast_lt s1 s2))
Proof
  str_cmp_tac
QED

Theorem Eval_fast_le:
  Eval env x1 (STRING_TYPE s1) ==>
  Eval env x2 (STRING_TYPE s2) ==>
  Eval env (App (Test (AltCompare Leq) StrT) [x1; x2]) (BOOL (fast_le s1 s2))
Proof
  str_cmp_tac
QED

Theorem Eval_fast_gt:
  Eval env x1 (STRING_TYPE s1) ==>
  Eval env x2 (STRING_TYPE s2) ==>
  Eval env (App (Test (AltCompare Gt) StrT) [x1; x2]) (BOOL (fast_gt s1 s2))
Proof
  str_cmp_tac
QED

Theorem Eval_fast_ge:
  Eval env x1 (STRING_TYPE s1) ==>
  Eval env x2 (STRING_TYPE s2) ==>
  Eval env (App (Test (AltCompare Geq) StrT) [x1; x2]) (BOOL (fast_ge s1 s2))
Proof
  str_cmp_tac
QED

(* char list as string *)

Theorem Eval_implode_nop:
  Eval env x (HOL_STRING_TYPE cs) ==>
  Eval env x (STRING_TYPE (implode cs))
Proof
  rw [HOL_STRING_TYPE_def]
QED

Theorem Eval_HOL_STRING_explode:
  Eval env x (STRING_TYPE s) ==>
  Eval env x (HOL_STRING_TYPE (explode s))
Proof
  rw [HOL_STRING_TYPE_def]
QED

Theorem Eval_HOL_STRING_INTRO:
  Eval env x (LIST_TYPE CHAR cs) ==>
  Eval env (App Implode [x]) (HOL_STRING_TYPE cs)
Proof
  rw [HOL_STRING_TYPE_def]
  \\ imp_res_tac Eval_implode
QED

Theorem Eval_HOL_STRING_DEST:
  Eval env x (HOL_STRING_TYPE cs) ==>
  Eval env (App Explode [x]) (LIST_TYPE CHAR cs)
Proof
  rw [HOL_STRING_TYPE_def]
  \\ imp_res_tac Eval_explode
  \\ fs [explode_def]
QED

Theorem Eval_HOL_STRING_LENGTH:
   !env x1 s.
      Eval env x1 (HOL_STRING_TYPE s) ==>
      Eval env (App Strlen [x1]) (NUM (LENGTH s))
Proof
  rw [HOL_STRING_TYPE_def]
  \\ imp_res_tac Eval_strlen
  \\ fs [strlen_def]
QED

Theorem Eval_HOL_STRING_EL:
   !env x1 x2 s n.
      Eval env x2 (NUM n) ==>
      Eval env x1 (HOL_STRING_TYPE s) ==>
      n < LENGTH s ==>
      Eval env (App Strsub [x1; x2]) (CHAR (EL n s))
Proof
  rw [HOL_STRING_TYPE_def]
  \\ imp_res_tac Eval_strsub
  \\ rfs [strlen_def,strsub_def]
QED

Theorem Eval_HOL_STRING_HD:
   !env x1 s n.
      Eval env x1 (HOL_STRING_TYPE s) ==>
      s <> "" ==>
      Eval env (App Strsub [x1; Lit (IntLit 0)]) (CHAR (HD s))
Proof
  rw [] \\ rewrite_tac [GSYM (EVAL ``EL 0``)]
  \\ irule Eval_HOL_STRING_EL
  \\ fs [DECIDE ``0 < n <=> n <> 0:num``,Eval_Val_NUM]
QED

Theorem Eval_HOL_STRING_APPEND:
   !env x1 x2 s1 s2 n.
      Eval env x1 (HOL_STRING_TYPE s1) ==>
      Eval env x2 (HOL_STRING_TYPE s2) ==>
      lookup_cons (Short «::») env = SOME (2,TypeStamp «::» 1 1) /\
      lookup_cons (Short «[]») env = SOME (0,TypeStamp «[]» 1 0) ==>
      Eval env
        (App Strcat [Con (SOME (Short «::»))
                    [x1; Con (SOME (Short «::»))
                         [x2; Con (SOME (Short «[]»)) []]]])
        (HOL_STRING_TYPE (s1++s2))
Proof
  rw [HOL_STRING_TYPE_def] \\ fs [lookup_cons_def]
  \\ `strlit (STRCAT s1 s2) =
      concat [strlit s1; strlit s2]` by EVAL_TAC
  \\ fs [] \\ match_mp_tac (Eval_concat)
  \\ fs [Eval_def,build_state_def,eval_rel_def]
  \\ fs [evaluate_def,do_con_check_def,build_conv_def] \\ rpt gen_tac
  \\ first_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ first_x_assum (qspecl_then [`refs++refs'`,`po'`] strip_assume_tac)
  \\ qpat_x_assum `_ [x2] = _` assume_tac
  \\ drule evaluate_set_clock \\ simp []
  \\ disch_then (qspec_then `ck1'` strip_assume_tac)
  \\ fs [LIST_TYPE_def,STRING_TYPE_def]
  \\ qexists_tac `refs' ++ refs''`
  \\ qexists_tac `po''`
  \\ qexists_tac `ck1''` \\ fs []
  \\ fs [state_component_equality]
QED

Theorem Eval_HOL_STRING_CONS:
   !env x1 x2 c s n.
      Eval env x1 (CHAR c) ==>
      Eval env x2 (HOL_STRING_TYPE s) ==>
      lookup_cons (Short «::») env = SOME (2,TypeStamp «::» 1 1) /\
      lookup_cons (Short «[]») env = SOME (0,TypeStamp «[]» 1 0) ==>
      Eval env
        (App Strcat [Con (SOME (Short «::»))
                    [App Implode [Con (SOME (Short «::»))
                                    [x1; Con (SOME (Short «[]»)) []]];
                     Con (SOME (Short «::»))
                       [x2; Con (SOME (Short «[]»)) []]]])
        (HOL_STRING_TYPE (STRING c s))
Proof
  rw[] \\ `STRING c s = [c] ++ s` by fs []
  \\ pop_assum (fn th => rewrite_tac [th])
  \\ irule (MP_CANON Eval_HOL_STRING_APPEND) \\ fs []
  \\ irule Eval_HOL_STRING_INTRO
  \\ fs [Eval_def,build_state_def,eval_rel_def,lookup_cons_def]
  \\ fs [evaluate_def,do_con_check_def,build_conv_def] \\ rpt gen_tac
  \\ last_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ fs [LIST_TYPE_def,CHAR_def]
  \\ qexists_tac `refs'` \\ fs []
  \\ qexists_tac `po'` \\ fs []
  \\ qexists_tac `ck1` \\ fs []
  \\ qexists_tac `ck2` \\ fs []
QED

Theorem Eval_HOL_STRING_FLAT:
   ∀env x ls.
     Eval env x (LIST_TYPE HOL_STRING_TYPE ls) ==>
     Eval env (App Strcat [x]) (HOL_STRING_TYPE (FLAT ls))
Proof
  tac1 \\ fs [option_case_eq,pair_case_eq,PULL_EXISTS]
  \\ qhdtm_x_assum`evaluate`kall_tac
  \\ pop_assum mp_tac
  \\ qid_spec_tac`res`
  \\ Induct_on`ls`
  \\ rw[LIST_TYPE_def,v_to_list_def,vs_to_string_def,STRING_TYPE_def]
  THEN1 EVAL_TAC
  THEN1 EVAL_TAC
  \\ fs[v_to_list_def,LIST_TYPE_def,EVAL ``list_type_num``]
  \\ first_x_assum drule \\ rw[]
  \\ fs [] \\ fs [HOL_STRING_TYPE_def,STRING_TYPE_def]
  \\ rveq \\ rw[vs_to_string_def, strcat_def, concat_def]
QED

Theorem Eval_HOL_STRING_IMPLODE:
   !env x1 s.
      Eval env x1 (LIST_TYPE CHAR s) ==>
      Eval env (App Implode [x1]) (HOL_STRING_TYPE (IMPLODE s))
Proof
  rw [stringTheory.IMPLODE_EXPLODE_I]
  \\ imp_res_tac Eval_HOL_STRING_INTRO
QED

Theorem Eval_HOL_STRING_EXPLODE:
   !env x1 s.
      Eval env x1 (HOL_STRING_TYPE s) ==>
      Eval env (App Explode [x1]) (LIST_TYPE CHAR (EXPLODE s))
Proof
  rw [stringTheory.IMPLODE_EXPLODE_I]
  \\ imp_res_tac Eval_HOL_STRING_DEST
QED

Theorem Eval_HOL_STRING_LITERAL:
  !s. Eval env (Lit (StrLit (strlit s))) (HOL_STRING_TYPE s)
Proof
  rpt strip_tac
  \\ qspec_then `strlit s` mp_tac Eval_Val_STRING
  \\ fs[HOL_STRING_TYPE_def]
QED

(* vectors *)

Definition VECTOR_TYPE_def:
  VECTOR_TYPE a (Vector l) v <=>
    ?l'. v = Vectorv l' /\ LENGTH l = LENGTH l' /\ LIST_REL a l l'
End

Theorem Eval_UnsafeIndexArith:
  Eval env x1 (INT i1) ==>
  Eval env x2 (INT i2) ==>
  PRECONDITION (index_in_bounds NONE i1 /\ index_in_bounds NONE i2 /\
    index_in_bounds NONE result /\
    do_arith arith IntT [Litv (IntLit i1); Litv (IntLit i2)] =
      SOME (INR (Litv (IntLit result)))) ==>
  Eval env (App (UnsafeIndexArith arith) [x1; x2]) (INT result)
Proof
  rw [Eval_rw,INT_def,PRECONDITION_def]
  \\ Eval2_tac
  \\ fs [do_app_def,do_unsafe_index_arith_def,unsafe_index_bound_def]
  \\ rw [state_component_equality]
QED

Theorem Eval_UnsafeIndexTest:
  Eval env x1 (INT i1) ==>
  Eval env x2 (INT i2) ==>
  PRECONDITION (index_in_bounds NONE i1 /\ index_in_bounds NONE i2 /\
    do_test test IntT (Litv (IntLit i1)) (Litv (IntLit i2)) = Eq_val result) ==>
  Eval env (App (UnsafeIndexTest test) [x1; x2]) (BOOL result)
Proof
  rw [Eval_rw,INT_def,BOOL_def,PRECONDITION_def]
  \\ Eval2_tac
  \\ fs [do_app_def,do_unsafe_index_test_def,unsafe_index_bound_def]
  \\ rw [state_component_equality]
QED

Theorem Eval_UnsafeIndexArith_vec:
  Eval env x1 (INT i1) ==>
  Eval env x2 (INT i2) ==>
  Eval env x3 (VECTOR_TYPE a witness) ==>
  PRECONDITION (index_in_bounds (SOME (256 * length witness)) i1 /\
    index_in_bounds (SOME (256 * length witness)) i2 /\
    index_in_bounds (SOME (256 * length witness)) result /\
    do_arith arith IntT [Litv (IntLit i1); Litv (IntLit i2)] =
      SOME (INR (Litv (IntLit result)))) ==>
  Eval env (App (UnsafeIndexArith arith) [x1; x2; x3]) (INT result)
Proof
  rw [Eval_rw,INT_def,PRECONDITION_def]
  \\ qmatch_goalsub_rename_tac
       `empty_state with <|clock := _; refs := initial_refs; ptr_eq_oracle := initial_po|>`
  \\ qpat_x_assum `!r p. ?c v r' c' p'. evaluate _ env [x3] = _ /\ _`
       (qspecl_then [`initial_refs`,`initial_po`] (qx_choosel_then
         [`witness_clock`,`witness_value`,`witness_refs`,`witness_left`,`witness_po`]
         strip_assume_tac))
  \\ qpat_x_assum `!r p. ?c r' c' p'. evaluate _ env [x2] = _`
       (qspecl_then [`initial_refs ++ witness_refs`,`witness_po`] (qx_choosel_then
         [`right_clock`,`right_refs`,`right_left`,`right_po`] strip_assume_tac))
  \\ qpat_x_assum `!r p. ?c r' c' p'. evaluate _ env [x1] = _`
       (qspecl_then [`initial_refs ++ witness_refs ++ right_refs`,`right_po`]
         (qx_choosel_then [`left_clock`,`left_refs`,`left_left`,`left_po`]
           strip_assume_tac))
  \\ qpat_x_assum `evaluate _ env [x3] = _`
       (assume_tac o Q.SPEC `right_clock + left_clock` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qpat_x_assum `evaluate _ env [x2] = _`
       (assume_tac o Q.SPEC `witness_left + left_clock` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qpat_x_assum `evaluate _ env [x1] = _`
       (assume_tac o Q.SPEC `witness_left + right_left` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qexists_tac `witness_clock + right_clock + left_clock`
  \\ fs [AC ADD_ASSOC ADD_COMM]
  \\ namedCases_on `witness` ["entries"]
  \\ gvs [VECTOR_TYPE_def,length_def,do_app_def,do_unsafe_index_arith_def,
         unsafe_index_bound_def,index_witness_length_def]
  \\ rw [state_component_equality]
QED

Theorem Eval_UnsafeIndexTest_vec:
  Eval env x1 (INT i1) ==>
  Eval env x2 (INT i2) ==>
  Eval env x3 (VECTOR_TYPE a witness) ==>
  PRECONDITION (index_in_bounds (SOME (256 * length witness)) i1 /\
    index_in_bounds (SOME (256 * length witness)) i2 /\
    do_test test IntT (Litv (IntLit i1)) (Litv (IntLit i2)) = Eq_val result) ==>
  Eval env (App (UnsafeIndexTest test) [x1; x2; x3]) (BOOL result)
Proof
  rw [Eval_rw,INT_def,BOOL_def,PRECONDITION_def]
  \\ qmatch_goalsub_rename_tac
       `empty_state with <|clock := _; refs := initial_refs; ptr_eq_oracle := initial_po|>`
  \\ qpat_x_assum `!r p. ?c v r' c' p'. evaluate _ env [x3] = _ /\ _`
       (qspecl_then [`initial_refs`,`initial_po`] (qx_choosel_then
         [`witness_clock`,`witness_value`,`witness_refs`,`witness_left`,`witness_po`]
         strip_assume_tac))
  \\ qpat_x_assum `!r p. ?c r' c' p'. evaluate _ env [x2] = _`
       (qspecl_then [`initial_refs ++ witness_refs`,`witness_po`] (qx_choosel_then
         [`right_clock`,`right_refs`,`right_left`,`right_po`] strip_assume_tac))
  \\ qpat_x_assum `!r p. ?c r' c' p'. evaluate _ env [x1] = _`
       (qspecl_then [`initial_refs ++ witness_refs ++ right_refs`,`right_po`]
         (qx_choosel_then [`left_clock`,`left_refs`,`left_left`,`left_po`]
           strip_assume_tac))
  \\ qpat_x_assum `evaluate _ env [x3] = _`
       (assume_tac o Q.SPEC `right_clock + left_clock` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qpat_x_assum `evaluate _ env [x2] = _`
       (assume_tac o Q.SPEC `witness_left + left_clock` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qpat_x_assum `evaluate _ env [x1] = _`
       (assume_tac o Q.SPEC `witness_left + right_left` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qexists_tac `witness_clock + right_clock + left_clock`
  \\ fs [AC ADD_ASSOC ADD_COMM]
  \\ namedCases_on `witness` ["entries"]
  \\ gvs [VECTOR_TYPE_def,length_def,do_app_def,do_unsafe_index_test_def,
         unsafe_index_bound_def,index_witness_length_def]
  \\ rw [state_component_equality]
QED

Theorem Eval_UnsafeIndexArith_str:
  Eval env x1 (INT i1) ==>
  Eval env x2 (INT i2) ==>
  Eval env x3 (STRING_TYPE witness) ==>
  PRECONDITION (index_in_bounds (SOME (32 * strlen witness)) i1 /\
    index_in_bounds (SOME (32 * strlen witness)) i2 /\
    index_in_bounds (SOME (32 * strlen witness)) result /\
    do_arith arith IntT [Litv (IntLit i1); Litv (IntLit i2)] =
      SOME (INR (Litv (IntLit result)))) ==>
  Eval env (App (UnsafeIndexArith arith) [x1; x2; x3]) (INT result)
Proof
  rw [Eval_rw,INT_def,PRECONDITION_def]
  \\ qmatch_goalsub_rename_tac
       `empty_state with <|clock := _; refs := initial_refs; ptr_eq_oracle := initial_po|>`
  \\ qpat_x_assum `!r p. ?c v r' c' p'. evaluate _ env [x3] = _ /\ _`
       (qspecl_then [`initial_refs`,`initial_po`] (qx_choosel_then
         [`witness_clock`,`witness_value`,`witness_refs`,`witness_left`,`witness_po`]
         strip_assume_tac))
  \\ qpat_x_assum `!r p. ?c r' c' p'. evaluate _ env [x2] = _`
       (qspecl_then [`initial_refs ++ witness_refs`,`witness_po`] (qx_choosel_then
         [`right_clock`,`right_refs`,`right_left`,`right_po`] strip_assume_tac))
  \\ qpat_x_assum `!r p. ?c r' c' p'. evaluate _ env [x1] = _`
       (qspecl_then [`initial_refs ++ witness_refs ++ right_refs`,`right_po`]
         (qx_choosel_then [`left_clock`,`left_refs`,`left_left`,`left_po`]
           strip_assume_tac))
  \\ qpat_x_assum `evaluate _ env [x3] = _`
       (assume_tac o Q.SPEC `right_clock + left_clock` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qpat_x_assum `evaluate _ env [x2] = _`
       (assume_tac o Q.SPEC `witness_left + left_clock` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qpat_x_assum `evaluate _ env [x1] = _`
       (assume_tac o Q.SPEC `witness_left + right_left` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qexists_tac `witness_clock + right_clock + left_clock`
  \\ fs [AC ADD_ASSOC ADD_COMM]
  \\ gvs [STRING_TYPE_def,do_app_def,do_unsafe_index_arith_def,
         unsafe_index_bound_def,index_witness_length_def]
  \\ rw [state_component_equality]
QED

Theorem Eval_UnsafeIndexTest_str:
  Eval env x1 (INT i1) ==>
  Eval env x2 (INT i2) ==>
  Eval env x3 (STRING_TYPE witness) ==>
  PRECONDITION (index_in_bounds (SOME (32 * strlen witness)) i1 /\
    index_in_bounds (SOME (32 * strlen witness)) i2 /\
    do_test test IntT (Litv (IntLit i1)) (Litv (IntLit i2)) = Eq_val result) ==>
  Eval env (App (UnsafeIndexTest test) [x1; x2; x3]) (BOOL result)
Proof
  rw [Eval_rw,INT_def,BOOL_def,PRECONDITION_def]
  \\ qmatch_goalsub_rename_tac
       `empty_state with <|clock := _; refs := initial_refs; ptr_eq_oracle := initial_po|>`
  \\ qpat_x_assum `!r p. ?c v r' c' p'. evaluate _ env [x3] = _ /\ _`
       (qspecl_then [`initial_refs`,`initial_po`] (qx_choosel_then
         [`witness_clock`,`witness_value`,`witness_refs`,`witness_left`,`witness_po`]
         strip_assume_tac))
  \\ qpat_x_assum `!r p. ?c r' c' p'. evaluate _ env [x2] = _`
       (qspecl_then [`initial_refs ++ witness_refs`,`witness_po`] (qx_choosel_then
         [`right_clock`,`right_refs`,`right_left`,`right_po`] strip_assume_tac))
  \\ qpat_x_assum `!r p. ?c r' c' p'. evaluate _ env [x1] = _`
       (qspecl_then [`initial_refs ++ witness_refs ++ right_refs`,`right_po`]
         (qx_choosel_then [`left_clock`,`left_refs`,`left_left`,`left_po`]
           strip_assume_tac))
  \\ qpat_x_assum `evaluate _ env [x3] = _`
       (assume_tac o Q.SPEC `right_clock + left_clock` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qpat_x_assum `evaluate _ env [x2] = _`
       (assume_tac o Q.SPEC `witness_left + left_clock` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qpat_x_assum `evaluate _ env [x1] = _`
       (assume_tac o Q.SPEC `witness_left + right_left` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qexists_tac `witness_clock + right_clock + left_clock`
  \\ fs [AC ADD_ASSOC ADD_COMM]
  \\ gvs [STRING_TYPE_def,do_app_def,do_unsafe_index_test_def,
         unsafe_index_bound_def,index_witness_length_def]
  \\ rw [state_component_equality]
QED

Theorem index_in_bounds_num_sub[local]:
  (index_in_bounds bound (&i) /\ index_in_bounds bound (&j) /\
   index_in_bounds bound (&(i - j)) /\ &i - &j = &(i - j)) ⇔
  (index_in_bounds bound (&i) /\ index_in_bounds bound (&j) /\ j <= i)
Proof
  Cases_on `j <= i`
  >- (
    simp [INT_SUB]
    \\ Cases_on `bound`
    \\ simp [index_in_bounds_def,INT_LE_LNEG,INT_ADD]
    \\ decide_tac)
  \\ `i - j = 0` by decide_tac
  \\ simp [INT_SUB_0,INT_INJ]
  \\ decide_tac
QED

Theorem index_in_bounds_num_div[local]:
  (index_in_bounds bound (&i) /\ index_in_bounds bound (&j) /\
   index_in_bounds bound (&(i DIV j)) /\ j <> 0) ⇔
  (index_in_bounds bound (&i) /\ index_in_bounds bound (&j) /\ j <> 0)
Proof
  Cases_on `j = 0` \\ simp []
  \\ `0 < j` by decide_tac
  \\ drule DIV_LESS_EQ
  \\ disch_then (qspec_then `i` assume_tac)
  \\ Cases_on `bound`
  \\ simp [index_in_bounds_def,INT_LE_LNEG,INT_ADD]
QED

Theorem index_in_bounds_num_mod[local]:
  (index_in_bounds bound (&i) /\ index_in_bounds bound (&j) /\
   index_in_bounds bound (&(i MOD j)) /\ j <> 0) ⇔
  (index_in_bounds bound (&i) /\ index_in_bounds bound (&j) /\ j <> 0)
Proof
  Cases_on `j = 0` \\ simp []
  \\ `0 < j` by decide_tac
  \\ drule MOD_LESS
  \\ disch_then (qspec_then `i` assume_tac)
  \\ Cases_on `bound`
  \\ simp [index_in_bounds_def,INT_LE_LNEG,INT_ADD]
  \\ decide_tac
QED

Theorem index_in_bounds_mod[local]:
  (index_in_bounds bound i /\ index_in_bounds bound j /\
   index_in_bounds bound (i % j) /\ j <> 0) ⇔
  (index_in_bounds bound i /\ index_in_bounds bound j /\ j <> 0)
Proof
  Cases_on `j = 0` \\ simp []
  \\ drule INT_MOD_BOUNDS
  \\ disch_then (qspec_then `i` mp_tac)
  \\ Cases_on `bound`
  \\ rw [index_in_bounds_def]
  \\ intLib.ARITH_TAC
QED

Theorem int_shift_num[local]:
  int_shift (&m) (&n) = &(m * 2 ** n) /\
  int_shift (&m) (-&n) = &(m DIV 2 ** n)
Proof
  rw [int_bitwiseTheory.int_shift_def,INT_DIV,INT_EXP]
QED

local
  val operations =
    [("add", “ast$Add”, false), ("sub", “ast$Sub”, false), ("mul", “ast$Mul”, false),
     ("div", “ast$Div RoundDown”, false), ("mod", “ast$Mod RoundDown”, false),
     ("and", “ast$And”, false), ("or", “ast$Or”, false), ("xor", “ast$Xor”, false),
     ("lt", “ast$Compare ast$Lt”, true), ("le", “ast$Compare ast$Leq”, true),
     ("gt", “ast$Compare ast$Gt”, true), ("ge", “ast$Compare ast$Geq”, true), ("eq", “ast$Equal”, true)]
  fun shift name = (name, “ast$Shift ast$Lsl”, false)
  fun derive prefix suffix (name, primitive, is_test) = let
    val is_num = prefix = "smallnum"
    val with_witness = suffix <> ""
    val args = if is_num then [“n1:num”, “n2:num”] else [“i1:int”, “i2:int”]
    val args = args @ (case suffix of
        "_vec" => [“witness:'a vector”]
      | "_str" => [“witness:mlstring”]
      | _ => [])
    val def = DB.fetch "mlint" (prefix ^ "_" ^ name ^ suffix ^ "_def")
      |> ISPECL args
      |> SIMP_RULE (srw_ss()) [INT_GT,INT_GE,GREATER_DEF,GREATER_EQ]
    val value = rhs (concl def)
    val result = if is_num andalso not is_test then “&^value” else value
    val generic = case (suffix, is_test) of
        ("_vec", false) => Eval_UnsafeIndexArith_vec
      | ("_vec", true) => Eval_UnsafeIndexTest_vec
      | ("_str", false) => Eval_UnsafeIndexArith_str
      | ("_str", true) => Eval_UnsafeIndexTest_str
      | (_, false) => Eval_UnsafeIndexArith
      | (_, true) => Eval_UnsafeIndexTest
    val theorem = INST
      [“i1:int” |-> (if is_num then “&n1” else “i1:int”),
       “i2:int” |-> (if is_num then “&n2” else “i2:int”),
       mk_var (if is_test then "test" else "arith", type_of primitive) |-> primitive,
       mk_var ("result", type_of result) |-> result] (SPEC_ALL generic)
      |> SIMP_RULE (srw_ss())
           [GSYM NUM_def,do_arith_def,do_test_def,check_type_def,dest_Litv_def,
            do_eq_def,lit_same_type_def,semanticPrimitivesTheory.int_cmp_def,
            INT_ADD,INT_MUL,INT_DIV,INT_MOD,INT_LT,INT_LE,INT_GT,INT_GE,INT_INJ,
            GREATER_DEF,GREATER_EQ,int_shift_num]
      |> REWRITE_RULE
           [index_in_bounds_num_sub,index_in_bounds_num_div,
            index_in_bounds_num_mod,index_in_bounds_mod]
    val def = SIMP_RULE (srw_ss()) [] def
    val theorem = CONV_RULE
      (funpow (if with_witness then 4 else 3) RAND_CONV
        (RAND_CONV (RAND_CONV (REWR_CONV (SYM def))))) theorem
    in save_thm ("Eval_" ^ prefix ^ "_" ^ name ^ suffix, theorem) end
in
  val _ = List.app (fn (prefix, shift_name) =>
    List.app (fn suffix => List.app (fn operation =>
      (derive prefix suffix operation; ())) (shift shift_name :: operations))
      ["", "_vec", "_str"])
    [("smallnum", "shift_left"), ("smallint", "shift")]
end;

(* The source only has Shift Lsl, so a shift right is a shift left by the
   negated amount. *)

Theorem index_in_bounds_shift_right[local]:
  index_in_bounds bound (&i) /\ index_in_bounds bound (&j) ==>
  index_in_bounds bound (-&j) /\ index_in_bounds bound (&(i DIV 2 ** j))
Proof
  `0n < 2 ** j` by simp []
  \\ drule DIV_LESS_EQ
  \\ disch_then (qspec_then `i` assume_tac)
  \\ Cases_on `bound`
  \\ simp [index_in_bounds_def,INT_LE_LNEG,INT_ADD]
QED

Theorem Eval_negated_amount[local]:
  Eval env x2 (NUM j) ==>
  index_in_bounds NONE (&j) ==>
  Eval env (App (UnsafeIndexArith Sub) [Lit (IntLit 0); x2]) (INT (-&j))
Proof
  rw [NUM_def]
  \\ irule Eval_UnsafeIndexArith
  \\ qexistsl_tac [`0`,`&j`]
  \\ gvs [Eval_Val_INT,PRECONDITION_def,do_arith_def,index_in_bounds_def,
          INT_LE_LNEG,INT_ADD]
QED

Theorem Eval_smallnum_shift_right:
  Eval env x1 (NUM n1) ==>
  Eval env x2 (NUM n2) ==>
  PRECONDITION (index_in_bounds NONE (&n1) /\ index_in_bounds NONE (&n2)) ==>
  Eval env (App (UnsafeIndexArith (Shift Lsl))
              [x1; App (UnsafeIndexArith Sub) [Lit (IntLit 0); x2]])
    (NUM (smallnum_shift_right n1 n2))
Proof
  rw [PRECONDITION_def,smallnum_shift_right_def]
  \\ drule_all Eval_negated_amount \\ strip_tac
  \\ imp_res_tac index_in_bounds_shift_right
  \\ fs [NUM_def]
  \\ irule Eval_UnsafeIndexArith
  \\ qexistsl_tac [`&n1`,`-&n2`]
  \\ simp [PRECONDITION_def,do_arith_def,int_shift_num]
QED

Theorem Eval_smallnum_shift_right_vec:
  Eval env x1 (NUM n1) ==>
  Eval env x2 (NUM n2) ==>
  Eval env x3 (VECTOR_TYPE a witness) ==>
  PRECONDITION (index_in_bounds (SOME (256 * length witness)) (&n1) /\
    index_in_bounds (SOME (256 * length witness)) (&n2) /\
    index_in_bounds NONE (&n2)) ==>
  Eval env (App (UnsafeIndexArith (Shift Lsl))
              [x1; App (UnsafeIndexArith Sub) [Lit (IntLit 0); x2]; x3])
    (NUM (smallnum_shift_right_vec n1 n2 witness))
Proof
  rw [PRECONDITION_def,smallnum_shift_right_vec_def]
  \\ drule_all Eval_negated_amount \\ strip_tac
  \\ imp_res_tac index_in_bounds_shift_right
  \\ fs [NUM_def]
  \\ irule Eval_UnsafeIndexArith_vec
  \\ qexistsl_tac [`a`,`&n1`,`-&n2`,`witness`]
  \\ simp [PRECONDITION_def,do_arith_def,int_shift_num]
QED

Theorem Eval_smallnum_shift_right_str:
  Eval env x1 (NUM n1) ==>
  Eval env x2 (NUM n2) ==>
  Eval env x3 (STRING_TYPE witness) ==>
  PRECONDITION (index_in_bounds (SOME (32 * strlen witness)) (&n1) /\
    index_in_bounds (SOME (32 * strlen witness)) (&n2) /\
    index_in_bounds NONE (&n2)) ==>
  Eval env (App (UnsafeIndexArith (Shift Lsl))
              [x1; App (UnsafeIndexArith Sub) [Lit (IntLit 0); x2]; x3])
    (NUM (smallnum_shift_right_str n1 n2 witness))
Proof
  rw [PRECONDITION_def,smallnum_shift_right_str_def]
  \\ drule_all Eval_negated_amount \\ strip_tac
  \\ imp_res_tac index_in_bounds_shift_right
  \\ fs [NUM_def]
  \\ irule Eval_UnsafeIndexArith_str
  \\ qexistsl_tac [`&n1`,`-&n2`,`witness`]
  \\ simp [PRECONDITION_def,do_arith_def,int_shift_num]
QED

Definition VECTOR_v_def:
  VECTOR_v v_a (Vector l) = Vectorv (MAP v_a l)
End

Theorem IsTypeRep_VECTOR:
  IsTypeRep v_a a ==> IsTypeRep (VECTOR_v v_a) (VECTOR_TYPE a)
Proof
  rw [] \\ fs [IsTypeRep_def]
  \\ Cases
  \\ simp [VECTOR_TYPE_def, VECTOR_v_def, EVERY2_MAP, listTheory.EVERY2_refl]
QED

Theorem Eval_sub:
  !env x1 x2 a n v.
     Eval env x1 (VECTOR_TYPE a v) ==>
     Eval env x2 (NUM n) ==>
     n < length v ==>
     Eval env (App Vsub [x1; x2]) (a (sub v n))
Proof
  tac2
  \\ `?l. v = Vector l` by metis_tac [vector_nchotomy]
  \\ rw []
  \\ fs [VECTOR_TYPE_def, length_def, NUM_def, sub_def, INT_def]
  \\ fs [LIST_REL_EL_EQN]
QED

Theorem Eval_sub_unsafe:
  !env x1 x2 a n v.
     Eval env x1 (VECTOR_TYPE a v) ==>
     Eval env x2 (NUM n) ==>
     n < length v ==>
     Eval env (App Vsub_unsafe [x1; x2]) (a (sub_unsafe v n))
Proof
  tac2
  \\ `?l. v = Vector l` by metis_tac [vector_nchotomy]
  \\ rw []
  \\ fs [VECTOR_TYPE_def, length_def, NUM_def, sub_unsafe_def, INT_def]
  \\ fs [LIST_REL_EL_EQN]
QED

Theorem Eval_subvector:
  !env x1 x2 x3 a v off len.
     Eval env x1 (VECTOR_TYPE a v) ==>
     Eval env x2 (NUM off) ==>
     Eval env x3 (NUM len) ==>
     off + len <= length v ==>
     Eval env (App CopyVecVec [x1; x2; x3])
       (VECTOR_TYPE a (subvector v off len))
Proof
  rw [Eval_rw,NUM_def,INT_def]
  \\ qpat_x_assum `!r p. ?ck r' left p'. evaluate _ env [x3] = _`
       (qspecl_then [`refs`,`po`] (qx_choosel_then
         [`clock3`,`added3`,`left3`,`po3`] strip_assume_tac))
  \\ qpat_x_assum `!r p. ?ck r' left p'. evaluate _ env [x2] = _`
       (qspecl_then [`refs ++ added3`,`po3`] (qx_choosel_then
         [`clock2`,`added2`,`left2`,`po2`] strip_assume_tac))
  \\ qpat_x_assum `!r p. ?ck res r' left p'. evaluate _ env [x1] = _ /\ _`
       (qspecl_then [`refs ++ added3 ++ added2`,`po2`] (qx_choosel_then
         [`clock1`,`vecv`,`added1`,`left1`,`po1`] strip_assume_tac))
  \\ qpat_x_assum `evaluate _ env [x3] = _`
       (assume_tac o Q.SPEC `clock2 + clock1` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qpat_x_assum `evaluate _ env [x2] = _`
       (assume_tac o Q.SPEC `left3 + clock1` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qpat_x_assum `evaluate _ env [x1] = _`
       (assume_tac o Q.SPEC `left3 + left2` o SIMP_RULE (srw_ss()) [] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] evaluate_add_to_clock))
  \\ qexists_tac `clock3 + clock2 + clock1`
  \\ fs [AC ADD_ASSOC ADD_COMM]
  \\ `?l. v = Vector l` by metis_tac [vector_nchotomy]
  \\ gvs [VECTOR_TYPE_def,length_def]
  \\ rename1 `LIST_REL a l vs`
  \\ Q.LIST_EXISTS_TAC
       [`Vectorv (TAKE len (DROP off vs))`, `added3 ++ added2 ++ added1`,
        `left1 + (left2 + left3)`, `po1`]
  \\ simp [do_app_def,copy_array_def,state_component_equality,INT_ADD,
           INT_ABS_NUM,subvector_def,toList_thm,VECTOR_TYPE_def]
  \\ gvs [LIST_REL_EL_EQN,EL_TAKE,EL_DROP]
QED

Theorem Eval_vector:
  !env x1 a l.
     Eval env x1 (LIST_TYPE a l) ==>
     Eval env (App VfromList [x1]) (VECTOR_TYPE a (Vector l))
Proof
  tac1 \\ pop_assum mp_tac
  \\ pop_assum kall_tac
  \\ Q.SPEC_TAC (`res`, `res`)
  \\ Induct_on `l` \\ rw []
  \\ fs [LIST_TYPE_def, v_to_list_def, PULL_EXISTS]
  THEN1 (EVAL_TAC \\ fs [])
  \\ fs [bool_case_eq,option_case_eq,pair_case_eq,PULL_EXISTS]
  \\ fs [EVAL ``list_type_num``,VECTOR_TYPE_def]
QED

Theorem list_to_v_LIST_TYPE:
   !xs v ys.
     LIST_TYPE a xs v /\
     v_to_list v = SOME ys ==>
       LIST_TYPE a xs (list_to_v ys)
Proof
  Induct
  \\ fs [LIST_TYPE_def, v_to_list_def, list_to_v_def]
  \\ rw [] \\ fs [v_to_list_def]
  \\ FULL_CASE_TAC \\ fs [] \\ rw []
  \\ fs [list_to_v_def]
  \\ res_tac \\ fs []
QED

(* ListAppend theorems *)

Theorem list_to_v_LIST_TYPE_APPEND:
   !xs ys x y.
     LIST_TYPE a x (list_to_v xs) /\
     LIST_TYPE a y (list_to_v ys) ==>
       LIST_TYPE a (x ++ y) (list_to_v (xs ++ ys))
Proof
  Induct \\ EVAL_TAC \\ rw []
  \\ Cases_on `x` \\ fs [list_to_v_def, LIST_TYPE_def]
QED

Theorem v_to_list_LIST_TYPE:
   !x v.
     LIST_TYPE a x v ==> ?xs. v_to_list v = SOME xs
Proof
  Induct \\ EVAL_TAC \\ rw [] \\ fs [v_to_list_def]
  \\ res_tac \\ fs [] \\ EVAL_TAC
QED

Theorem Eval_ListAppend:
   !env x1 x2 a l1 l2.
     Eval env x2 (LIST_TYPE a l1) ==>
     Eval env x1 (LIST_TYPE a l2) ==>
     Eval env (App ListAppend [x2;x1]) (LIST_TYPE a (l1 ++ l2))
Proof
  tac2 \\ fs [option_case_eq,PULL_EXISTS]
  \\ imp_res_tac v_to_list_LIST_TYPE \\ fs []
  \\ metis_tac [list_to_v_LIST_TYPE, list_to_v_LIST_TYPE_APPEND]
QED

Theorem Eval_length:
   !env x1 x2 a n v.
      Eval env x1 (VECTOR_TYPE a v) ==>
      Eval env (App Vlength [x1]) (NUM (length v))
Proof
  tac1 \\ fs []
  \\ `?l. v = Vector l` by metis_tac [vector_nchotomy]
  \\ rw [] \\ fs [VECTOR_TYPE_def, length_def, NUM_def, INT_def]
QED

(* This is useful to force the type inferencer to give the type unit
   to an unused argument. *)
Definition force_unit_type_def[simp,compute]:
  force_unit_type (u:unit) x = x
End

Theorem Eval_force_unit_type:
    Eval env x1 (UNIT_TYPE u) ==>
    Eval env x2 ((a:'a -> v -> bool) y) ==>
    Eval env (Mat x1 [(Pcon NONE [], NONE, x2)]) (a (force_unit_type u y))
Proof
  fs [Eval_rw] \\ rw []
  \\ fs[Eval_rw,UNIT_TYPE_def,CaseEq"result",pair_case_eq,PULL_EXISTS,CaseEq"bool",
        CaseEq"match_result"]
  \\ last_x_assum (qspecl_then [`refs`,`po`] mp_tac) \\ strip_tac
  \\ first_x_assum (qspecl_then [`refs++refs'`,`po'`] mp_tac) \\ fs []
  \\ drule evaluate_set_clock
  \\ disch_then (qspec_then `0` mp_tac) \\ fs [] \\ strip_tac
  \\ drule evaluate_add_to_clock
  \\ rpt (pop_assum kall_tac) \\ rw []
  \\ first_x_assum (qspec_then `ck1` assume_tac)
  \\ qexists_tac `ck1' + ck1` \\ fs [pat_bindings_def, pmatch_def]
  \\ fs [state_component_equality]
  \\ fs [can_pmatch_all_def,pmatch_def]
QED

Definition force_gc_to_run_def:
  force_gc_to_run (i1:int) (i2:int) = ()
End

Theorem Eval_force_gc_to_run:
    Eval env x1 (INT i1) ==>
    Eval env x2 (INT i2) ==>
    Eval env (App ConfigGC [x1; x2]) (UNIT_TYPE (force_gc_to_run i1 i2))
Proof
  tac2 \\ fs [do_app_def,INT_def,UNIT_TYPE_def]
QED

Definition force_out_of_memory_error_def:
  force_out_of_memory_error (x:'a) = x
End

val two_pow_64 = EVAL ``2i**64`` |> concl |> rand

Theorem Eval_force_out_of_memory_error:
    Eval env x (a i) ==>
    Eval env (Let (SOME «a») x
             (Let (SOME «n») (Lit (IntLit ^two_pow_64))
             (Let NONE (App Aalloc [Var (Short «n»); Var (Short «n»)])
               (Var (Short «a»))))) (a (force_out_of_memory_error i))
Proof
  tac1 \\ fs [namespaceTheory.nsOptBind_def,store_alloc_def,
               force_out_of_memory_error_def]
QED

Theorem Eval_empty_ffi:
   Eval env x (STRING_TYPE s) ==>
   Eval env (App (FFI «») [x; App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
     (UNIT_TYPE (empty_ffi s))
Proof
  rw[Eval_rw,WORD_def] \\ fs [store_alloc_def,do_app_def]
  \\ first_x_assum (qspecl_then [`refs ++ [W8array []]`,`po`] mp_tac) \\ strip_tac
  \\ qexists_tac `ck1` \\ fs [do_app_def,empty_state_def]
  \\ Cases_on `s` \\ fs [STRING_TYPE_def]
  \\ rveq \\ fs [store_lookup_def]
  \\ simp_tac std_ss [APPEND,GSYM APPEND_ASSOC]
  \\ fs [EL_LENGTH_APPEND]
  \\ fs [ffiTheory.call_FFI_def]
  \\ fs [store_assign_def]
  \\ simp_tac std_ss [APPEND,GSYM APPEND_ASSOC]
  \\ fs [EL_LENGTH_APPEND]
  \\ EVAL_TAC \\ fs []
QED

Definition pure_seq_def:
  pure_seq x y = y
End

Theorem Eval_pure_seq:
   Eval env x (a a1) ==>
   Eval env y (b b1) ==>
   Eval env (Let NONE x y) (b (pure_seq a1 b1))
Proof
  rw [Eval_def,build_state_def,eval_rel_def,PULL_EXISTS]
  \\ fs [evaluate_def]
  \\ last_x_assum (qspecl_then [‘refs’,‘po’] strip_assume_tac)
  \\ last_x_assum (qspecl_then [‘refs ++ refs'’,‘po'’] strip_assume_tac)
  \\ last_x_assum assume_tac
  \\ drule evaluate_set_clock
  \\ disch_then (qspec_then ‘ck1'’ mp_tac)
  \\ fs [] \\ strip_tac
  \\ fs [CaseEq"prod",CaseEq"result",PULL_EXISTS]
  \\ asm_exists_tac \\ fs []
  \\ qsuff_tac ‘env with v := nsOptBind NONE res env.v = env’
  THEN1 fs [pure_seq_def,state_component_equality]
  \\ fs [sem_env_component_equality,namespaceTheory.nsOptBind_def]
QED


(* Runtime shape assertions: assert_shape is the identity at the HOL level and
   is translated to the Assert expression. The hypothesis of Eval_Assert
   says that the refinement invariant guarantees the shape; the lemmas below
   discharge it for common refinement invariants. *)

Definition assert_shape_def:
  assert_shape (sa:shape_assert) x = x
End

(* The checked (deep) shape dsa may differ from the HOL-level argument sa,
   e.g. when constructor names are replaced by the translator's names. *)
Theorem Eval_Assert:
  ∀sa.
    Eval env exp (a x) ∧ (∀v. a x v ⇒ check_shape env.c dsa v) ⇒
    Eval env (Assert exp dsa) (a (assert_shape sa x))
Proof
  rw [Eval_def, eval_rel_def, assert_shape_def] >>
  first_x_assum (qspecl_then [`refs`, `po`] strip_assume_tac) >>
  qexistsl_tac [`res`, `refs'`, `po'`] >> simp [evaluate_def] >>
  qexistsl_tac [`ck1`, `ck2`] >> simp []
QED

Theorem check_shape_AnyA:
  check_shape c AnyA v
Proof
  simp [check_shape_def]
QED

Theorem INT_check_shape:
  INT i v ⇒ check_shape c (PrimA IntT) v
Proof
  simp [INT_def, check_shape_def, check_type_def]
QED

Theorem NUM_check_shape:
  NUM n v ⇒ check_shape c (PrimA IntT) v
Proof
  simp [NUM_def, INT_def, check_shape_def, check_type_def]
QED

Theorem BOOL_check_shape:
  BOOL b v ⇒ check_shape c (PrimA BoolT) v
Proof
  Cases_on `b` >> simp [BOOL_def, check_shape_def, check_type_def]
QED

Theorem CHAR_check_shape:
  CHAR ch v ⇒ check_shape c (PrimA CharT) v
Proof
  simp [CHAR_def, check_shape_def, check_type_def]
QED

Theorem STRING_TYPE_check_shape:
  STRING_TYPE str v ⇒ check_shape c (PrimA StrT) v
Proof
  simp [STRING_TYPE_def, check_shape_def, check_type_def]
QED

Theorem LIST_TYPE_check_shape:
  (∀x v. a x v ⇒ check_shape c sa v) ⇒
  ∀l v. LIST_TYPE a l v ⇒ check_shape c (ListA sa) v
Proof
  strip_tac >> Induct >> rw [LIST_TYPE_def] >>
  simp [check_shape_def, v_to_list_def, list_type_num_def] >>
  qpat_x_assum `∀v. LIST_TYPE _ _ v ⇒ _` drule >>
  simp [check_shape_def] >>
  CASE_TAC >> simp [] >> metis_tac []
QED

Theorem PAIR_TYPE_check_shape:
  (∀x v. a x v ⇒ check_shape c sa v) ⇒
  (∀y v. b y v ⇒ check_shape c sb v) ⇒
  ∀p v. PAIR_TYPE a b p v ⇒ check_shape c (TupleA [sa; sb]) v
Proof
  rpt strip_tac >> PairCases_on `p` >> fs [PAIR_TYPE_def] >>
  simp [check_shape_def] >> metis_tac []
QED

(* A constructor of the right type passes ConsA, whichever constructor it is *)
Theorem check_shape_ConsA:
  nsLookup c cn = SOME (n, stamp) ∧
  v = Conv (SOME stamp') vs ∧ same_type stamp stamp' ∧
  (same_ctor stamp stamp' ⇒ LENGTH vs = n) ⇒
  check_shape c (ConsA cn) v
Proof
  `∀m vs. LENGTH vs = m ⇒ pmatch_list c [] (REPLICATE m Pany) vs [] = Match []`
    by (Induct >> Cases >> rw [pmatch_def]) >>
  rw [check_shape_def, con_arity_def, pmatch_def] >> rw []
QED


(* a few misc. lemmas that help the automation *)

Theorem IMP_PreImp:
   !b1 b2 b3. (b1 /\ b2 ==> b3) ==> b1 ==> PreImp b2 b3
Proof
  REPEAT Cases \\ EVAL_TAC
QED

(*
Theorem evaluate_list_SIMP:
   (evaluate_list F env s [] (s',Rval ([])) = (s = s')) /\
    (evaluate_list F env s (x::xs) (s',Rval ((y::ys))) <=>
     ?s''. evaluate F env s x (s'',Rval (y)) /\
     evaluate_list F env s'' xs (s',Rval (ys)))
Proof
  REPEAT STRIP_TAC \\ SIMP_TAC std_ss [Once evaluate_cases]
  \\ FULL_SIMP_TAC (srw_ss()) [EQ_IMP_THM]
QED
*)

Theorem UNCURRY1[local]:
  !f. UNCURRY f = \x. case x of (x,y) => f x y
Proof
  STRIP_TAC \\ FULL_SIMP_TAC std_ss [FUN_EQ_THM,pair_case_def]
  \\ Cases \\ FULL_SIMP_TAC std_ss [FUN_EQ_THM,pair_case_def]
QED

Theorem UNCURRY2[local]:
  !x y f. pair_CASE x f y  = pair_CASE x (\z1 z2. f z1 z2 y)
Proof
  Cases \\ EVAL_TAC \\ SIMP_TAC std_ss []
QED

val UNCURRY3 = Q.prove(
  `pair_CASE (x,y) f = f x y`,
  EVAL_TAC) |> GEN_ALL;

Theorem UNCURRY_SIMP =
  LIST_CONJ [UNCURRY1,UNCURRY2,UNCURRY3]

Theorem num_case_thm:
   num_CASE = \n b f. if n = 0 then b else f (n-1)
Proof
  SIMP_TAC std_ss [FUN_EQ_THM,num_case_def] \\ Cases_on `n`
  \\ EVAL_TAC \\ SIMP_TAC std_ss []
QED

Theorem PUSH_FORALL_INTO_IMP =
  METIS_PROVE [] ``!P Q. (!x. P x ==> Q x) ==> (!x. P x) ==> (!x. Q x)``

Definition FALSE_def:
  FALSE = F
End
Definition TRUE_def:
  TRUE = T
End

Theorem Eval_Val_BOOL_FALSE:
  Eval env False_ast (BOOL FALSE)
Proof
  SIMP_TAC (srw_ss()) [Eval_Val_BOOL_F,FALSE_def]
QED

Theorem Eval_Val_BOOL_TRUE:
  Eval env True_ast (BOOL TRUE)
Proof
  SIMP_TAC (srw_ss()) [Eval_Val_BOOL_T,TRUE_def]
QED

Definition MEMBER_def:
  (MEMBER (x:'a) [] <=> F) /\
  (MEMBER x (y::ys) <=> (x = y) \/ MEMBER x ys)
End

Theorem MEM_EQ_MEMBER[local]:
  !ys x. MEM x ys = MEMBER x ys
Proof
  Induct \\ FULL_SIMP_TAC (srw_ss()) [MEMBER_def]
QED

Theorem MEMBER_INTRO:
   (MEM = MEMBER) /\ (MEM x = MEMBER x) /\ (MEM x ys = MEMBER x ys)
Proof
  FULL_SIMP_TAC std_ss [FUN_EQ_THM,MEM_EQ_MEMBER]
QED

(* lookup cons *)

Theorem lookup_cons_write:
   !funs n x env name env1.
      (lookup_cons name (write n x env) = lookup_cons name env) /\
      (lookup_cons name (write_rec funs env1 env) = lookup_cons name env)
Proof
  Induct \\ REPEAT STRIP_TAC
  \\ fs [write_rec_thm,write_def,lookup_cons_def]
QED

Theorem DISJOINT_set_SIMP:
    (DISJOINT (set []) s <=> T) /\
    (DISJOINT (set (x::xs)) s <=> ~(x IN s) /\ DISJOINT (set xs) s)
Proof
  REPEAT STRIP_TAC THEN1 (SRW_TAC [] []) \\ Cases_on `x IN s` \\ fs []
QED

(* removing shadowed elements from an alist *)

Definition ASHADOW_def:
  (ASHADOW [] = []) /\
  (ASHADOW (x::xs) =
     if EXISTS (\y. FST x = FST y) xs
     then x :: ASHADOW (FILTER (\y. FST x <> FST y) xs)
     else x :: ASHADOW xs)
Termination
  WF_REL_TAC `measure LENGTH` \\ fs [LENGTH] \\ REPEAT STRIP_TAC
  \\ MATCH_MP_TAC LESS_EQ_LESS_TRANS
  \\ Q.EXISTS_TAC `LENGTH xs` \\ fs [rich_listTheory.LENGTH_FILTER_LEQ]
End

Theorem ASHADOW_PREFIX[local]:
  !xs ys.
      ALL_DISTINCT (MAP FST xs) /\
      EVERY (\y. ~(MEM y (MAP FST ys))) (MAP FST xs) ==>
      (ASHADOW (xs ++ ys) = xs ++ ASHADOW ys)
Proof
  Induct \\ fs [FORALL_PROD,ASHADOW_def]
  \\ REPEAT STRIP_TAC \\ SRW_TAC [] []
  \\ fs [EVERY_MEM,FORALL_PROD,EXISTS_MEM,MEM_MAP,EXISTS_PROD,PULL_EXISTS]
  \\ Cases_on `y` \\ fs [] \\ RES_TAC
QED

Theorem MEM_MAP_ASHADOW[local]:
  !xs y. MEM y (MAP FST (ASHADOW xs)) = MEM y (MAP FST xs)
Proof
  STRIP_TAC \\ completeInduct_on `LENGTH xs`
  \\ REPEAT STRIP_TAC \\ fs [PULL_FORALL]
  \\ Cases_on `xs` \\ fs[] THEN1 (EVAL_TAC \\ SIMP_TAC std_ss [])
  \\ fs [FORALL_PROD,ASHADOW_def]
  \\ REPEAT STRIP_TAC \\ SRW_TAC [] []
  \\ `LENGTH (FILTER (\y. FST h <> FST y) t) <= LENGTH t` by
     fs [rich_listTheory.LENGTH_FILTER_LEQ]
  \\ `LENGTH (FILTER (\y. FST h <> FST y) t) < SUC (LENGTH t)` by DECIDE_TAC
  \\ RES_TAC \\ fs[]
  \\ fs [MEM_MAP,MEM_FILTER] \\ METIS_TAC []
QED

Theorem EVERY_ALOOKUP_LEMMA[local]:
  !xs. ALL_DISTINCT (MAP FST xs) ==>
         EVERY (\ (x,y,z). ALOOKUP xs x = SOME (y,z)) xs
Proof
  Induct \\ srw_tac [] [] \\ PairCases_on `h` \\ fs []
  \\ fs [EVERY_MEM,FORALL_PROD] \\ rpt strip_tac
  \\ res_tac \\ Cases_on `h0 = p_1`
  \\ fs [MEM_MAP,FORALL_PROD] \\ metis_tac []
QED

Theorem ALOOKUP_FILTER[local]:
  !t a q. q <> a ==> (ALOOKUP (FILTER (\y. q <> FST y) t) a = ALOOKUP t a)
Proof
  Induct THEN1 (EVAL_TAC \\ SIMP_TAC std_ss [])
  \\ fs [alistTheory.ALOOKUP_def,FORALL_PROD]
  \\ REPEAT STRIP_TAC \\ Cases_on `p_1 = a` \\ fs []
  \\ SRW_TAC [] []
QED

Theorem ALOOKUP_ASHADOW[local]:
  !xs a. ALOOKUP (ASHADOW xs) a = ALOOKUP xs a
Proof
  STRIP_TAC \\ completeInduct_on `LENGTH xs`
  \\ REPEAT STRIP_TAC \\ fs [PULL_FORALL]
  \\ Cases_on `xs` \\ fs [] THEN1 EVAL_TAC
  \\ Cases_on `h` \\ fs [FORALL_PROD,ASHADOW_def]
  \\ SRW_TAC [] []
  \\ sg `LENGTH (FILTER (\y. q <> FST y) t) < SUC (LENGTH t)`
  \\ RES_TAC \\ fs [ALOOKUP_FILTER]
  \\ MATCH_MP_TAC LESS_EQ_LESS_TRANS
  \\ Q.EXISTS_TAC `LENGTH t`
  \\ fs [rich_listTheory.LENGTH_FILTER_LEQ]
QED

Theorem ALL_DISTINCT_MAP_FST_ASHADOW[local]:
  !xs. ALL_DISTINCT (MAP FST (ASHADOW xs))
Proof
  STRIP_TAC \\ completeInduct_on `LENGTH xs`
  \\ REPEAT STRIP_TAC \\ fs [PULL_FORALL]
  \\ Cases_on `xs` \\ fs [] THEN1 EVAL_TAC
  \\ Cases_on `h` \\ fs [ASHADOW_def]
  \\ SRW_TAC [] [MEM_MAP_ASHADOW]
  \\ fs [EXISTS_MEM,MEM_MAP,MEM_FILTER,FORALL_PROD,EVERY_MEM]
  \\ FIRST_X_ASSUM MATCH_MP_TAC
  \\ MATCH_MP_TAC LESS_EQ_LESS_TRANS
  \\ Q.EXISTS_TAC `LENGTH t` \\ fs []
  \\ fs [rich_listTheory.LENGTH_FILTER_LEQ]
QED

(* introducing a module (Tmod) *)

Definition type_names_def:
  (type_names [] names = names) /\
  (type_names (Dtype _ tds :: xs) names =
     type_names xs (MAP (FST o SND) tds ++ names)) /\
  (type_names (x :: xs) names = type_names xs names)
End

Theorem type_names_eq[local]:
   !ds names .
      type_names ds names =
      (FLAT (REVERSE (MAP (\d.
                case d of
                  Dlet _ v6 v7 => []
                | Dletrec _ v8 => []
                | Dmod _ ds => []
                | Dtype _ tds => MAP (\ (tvs,tn,ctors). tn) tds
                | Dtabbrev _ tvs tn t => []
                | Dlocal _ _ => []
                | Dopen _ _ => []
                | Denv _ => []
                | Dexn _ v10 v11 => []) ds))) ++ names
Proof
  Induct \\ fs [type_names_def] \\ Cases_on `h`
  \\ fs [type_names_def] \\ fs [FORALL_PROD,listTheory.MAP_EQ_f]
QED

Theorem lookup_APPEND[local]:
  !xs ys n. ~(MEM n (MAP FST ys)) ==>
              (ALOOKUP (xs ++ ys) n = ALOOKUP xs n)
Proof
  Induct THEN1
   (FULL_SIMP_TAC std_ss [APPEND] \\ Induct
    \\ FULL_SIMP_TAC std_ss [MAP,MEM,FORALL_PROD] >>
    rw [])
  \\ FULL_SIMP_TAC std_ss [FORALL_PROD,APPEND]
  \\ rw []
QED

Theorem FEVERY_DRESTRICT_FUPDATE:
   FEVERY P (DRESTRICT (f |+ (x,y)) (COMPL s)) <=>
    (~(x IN s) ==> P (x,y)) /\
    FEVERY P (DRESTRICT f (COMPL (x INSERT s)))
Proof
  fs [] \\ SRW_TAC [] [finite_mapTheory.FEVERY_FUPDATE]
  THEN1 (`COMPL s INTER COMPL {x} = COMPL (x INSERT s)` by
      (fs [Once pred_setTheory.EXTENSION] \\ METIS_TAC []) \\ fs [])
  \\ `COMPL s = COMPL (x INSERT s)` by
     (fs [Once pred_setTheory.EXTENSION] \\ METIS_TAC []) \\ fs []
QED

Theorem PULL_EXISTS_EXTRA:
   (Q ==> ?x. P x) <=> ?x. Q ==> P x
Proof
  metis_tac []
QED

Theorem Eval_Fun_rw:
   Eval env (Fun n exp) P <=> P (Closure env n exp)
Proof
  rw[Eval_rw,EQ_IMP_THM,empty_state_def]
QED

Theorem evaluate_Var_nsLookup[local]:
  eval_rel s env (Var id) s' r <=>
    ?v. nsLookup env.v id = SOME r ∧ s' = s
Proof
  fs [eval_rel_def,evaluate_def,lookup_var_def,option_case_eq,
      state_component_equality] \\ rw [] \\ eq_tac \\ rw []
QED

Theorem evaluate_Var[local]:
  eval_rel s env (Var (Short n)) s' r <=>
    ?v. lookup_var n env = SOME r ∧ s' = s
Proof
  fs [evaluate_Var_nsLookup,lookup_var_def]
QED

Theorem Eval_Var_nsLookup:
   Eval env (Var id) P <=> case nsLookup env.v id of NONE => F | SOME v => P v
Proof
  fs [Eval_def,evaluate_Var_nsLookup, state_component_equality]
  \\ PURE_CASE_TAC \\ fs []
QED

Theorem Eval_Var:
   Eval env (Var (Short n)) P <=>
   ?v. lookup_var n env = SOME v /\ P v
Proof
  rw[Eval_Var_nsLookup,lookup_var_def] \\ PURE_CASE_TAC \\ fs[]
QED

Theorem Eval_Fun_Var_intro:
   Eval cl_env (Fun n exp) P ==>
   ∀name. LOOKUP_VAR name env (Closure cl_env n exp) ==>
   Eval env (Var (Short name)) P
Proof
  rw[Eval_Fun_rw,Eval_Var,LOOKUP_VAR_def]
QED

Theorem Eval_Var_LOOKUP_VAR_elim:
   (!env. LOOKUP_VAR name env v ==> Eval env (Var (Short name)) P) ==> P v
Proof
  rw[Eval_Var,LOOKUP_VAR_def]
  \\ first_x_assum match_mp_tac
  \\ qexists_tac`<| v := nsSing name v |>`
  \\ EVAL_TAC
QED

Theorem PRECONDITION_T =
  EVAL ``PRECONDITION T``

Definition no_change_refs_def:
  no_change_refs (Lit _) = T /\
  no_change_refs (Var _) = T /\
  no_change_refs (Fun _ _) = T /\
  no_change_refs (Let _ e1 e2) = (no_change_refs e1 /\ no_change_refs e2) /\
  no_change_refs (If e1 e2 e3) =
    (no_change_refs e1 /\ no_change_refs e2 /\ no_change_refs e3) /\
  no_change_refs (Raise e) = no_change_refs e /\
  no_change_refs (Letrec _ e) = no_change_refs e /\
  no_change_refs (Con _ es) = EVERY no_change_refs es /\
  no_change_refs (Tannot e _) = no_change_refs e /\
  no_change_refs (Lannot e _) = no_change_refs e /\
  no_change_refs (Assert e _) = no_change_refs e /\
  no_change_refs (Mat e pats) =
    (no_change_refs e /\
     EVERY (λ(p,g,e). OPTION_ALL no_change_refs g /\ no_change_refs e) pats) /\
  no_change_refs (App oper es) = ((case oper of
          Opassign => F
        | Opapp => F
        | Eval => F
        | Opref => F
        | Aw8alloc => F
        | Aw8update => F
        | Aw8update_unsafe => F
        | Aw8updateBit_unsafe => F
        | Aw8updateBit => F
        | CopyStrAw8 => F
        | CopyAw8Aw8 => F
        | CopyVecArr => F
        | CopyArrArr => F
        | XorAw8Str_unsafe => F
        | Aalloc => F
        | AallocEmpty => F
        | AallocFixed => F
        | Aupdate => F
        | Aupdate_unsafe => F
        | FFI _ => F
        | ThunkOp _ => F
        | _ => T) ∧ EVERY no_change_refs es) /\
  no_change_refs _ = F
Termination
  WF_REL_TAC `measure exp_size`
  \\ simp [MEM_MAP, EXISTS_PROD]
  \\ rw [MEM_SPLIT]
  \\ simp [list_size_APPEND, list_size_def, basicSizeTheory.pair_size_def]
End

Theorem evaluate_no_change_refs:
  (∀(s:'ffi state) env es s1 vs.
     evaluate s env es = (s1,Rval vs) ∧ EVERY no_change_refs es ⇒
     s1.refs = s.refs) ∧
  (∀(s:'ffi state) env v pes errv s1 vs.
     evaluate_match s env v pes errv = (s1,Rval vs) ∧
     EVERY (λ(p,g,e). OPTION_ALL no_change_refs g ∧ no_change_refs e) pes ⇒
     s1.refs = s.refs)
Proof
  ho_match_mp_tac evaluate_ind
  \\ fs [no_change_refs_def] \\ rw []
  \\ gvs [evaluate_def,AllCaseEqs(),semanticPrimitivesTheory.do_if_def]
  \\ fs [SF ETA_ss]
  \\ gvs [do_app_def]
  \\ gvs [AllCaseEqs(),thunk_op_def,store_alloc_def]
QED

Theorem eval_rel_no_change_refs:
  !exp s1 s2 env res.
    eval_rel s1 env exp s2 res /\ no_change_refs exp ==> s1.refs = s2.refs
Proof
  rw [eval_rel_def] \\ imp_res_tac evaluate_no_change_refs \\ fs []
QED

Theorem Eval_constant:
  !refs po.
    Eval env exp P ==>
    ?v refs' po'. eval_rel (build_state refs po) env exp
                           (build_state (refs ++ refs') po') v /\
                  (no_change_refs exp ==> refs' = [])
Proof
  rw[Eval_def]
  \\ first_x_assum(qspecl_then[`refs`,`po`]strip_assume_tac)
  \\ asm_exists_tac \\ fs [] \\ rw []
  \\ imp_res_tac eval_rel_no_change_refs \\ fs [] \\ rveq \\ fs []
QED

Theorem EqualityType_IMP_unique:
  EqualityType a ==> !x v1 v2. a x v1 /\ a x v2 ==> v1 = v2
Proof
  rw [EqualityType_def] \\ metis_tac []
QED

Theorem VECTOR_TYPE_unique:
  (!x v1 v2. a x v1 /\ a x v2 ==> v1 = v2) ==>
  !x v1 v2. VECTOR_TYPE a x v1 /\ VECTOR_TYPE a x v2 ==> v1 = v2
Proof
  strip_tac \\ Cases \\ rw [VECTOR_TYPE_def]
  \\ irule LIST_EQ
  \\ fs [LIST_REL_EL_EQN] \\ metis_tac []
QED

(* When the type predicate pins the value uniquely, that one value serves at
   every oracle. Otherwise the value is oracle-dependent and only the form
   above is available. *)
Theorem Eval_constant_unique:
  (!v1 v2. a x v1 /\ a x v2 ==> v1 = v2) ==>
  Eval env exp (a x) ==>
  ?v. a x v /\
      !refs po. ?refs' po'.
        eval_rel (build_state refs po) env exp
                 (build_state (refs ++ refs') po') v /\
        (no_change_refs exp ==> refs' = [])
Proof
  rw[Eval_def]
  \\ last_assum (qspecl_then [`[]`,`ARB`] strip_assume_tac)
  \\ qexists_tac `res` \\ conj_tac THEN1 fs []
  \\ rpt gen_tac
  \\ last_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ `res' = res` by metis_tac []
  \\ gvs []
  \\ qpat_x_assum `eval_rel (build_state refs po) _ _ _ _` assume_tac
  \\ first_assum (irule_at Any) \\ rw []
  \\ imp_res_tac eval_rel_no_change_refs \\ fs []
QED

(* without PtrEq, evaluation does not consult the oracle, so the value
   computed under one oracle is computed under all of them *)
Theorem Eval_constant_no_ptr_eq:
  no_ptr_eq exp ==>
  Eval env exp P ==>
  !refs. ?v. P v /\
    !po. ?refs' po'.
      eval_rel (build_state refs po) env exp
               (build_state (refs ++ refs') po') v /\
      (no_change_refs exp ==> refs' = [])
Proof
  rw [Eval_def]
  \\ first_x_assum (qspecl_then [`refs`,`ARB`] strip_assume_tac)
  \\ qexists_tac `res` \\ rw []
  \\ qexistsl_tac [`refs'`,`po`]
  \\ reverse conj_tac
  >- (rw [] \\ imp_res_tac eval_rel_no_change_refs \\ fs [])
  \\ fs [eval_rel_def, build_state_def]
  \\ drule_all evaluate_no_ptr_eq_with_oracle
  \\ disch_then (qspec_then `po` assume_tac)
  \\ qexistsl_tac [`ck1`,`ck2`]
  \\ fs [semanticPrimitivesTheory.state_component_equality]
QED

Theorem Eval_evaluate_IMP:
    Eval env exp P /\
    eval_rel s env exp s' v ==>
    P v
Proof
  fs [Eval_def] \\ rw []
  \\ first_x_assum(qspecl_then[`s.refs`,`s.ptr_eq_oracle`]strip_assume_tac)
  \\ imp_res_tac evaluate_empty_state_IMP
  \\ imp_res_tac eval_rel_11 \\ fs []
QED

Theorem pair_CASE_UNCURRY:
   !x y. pair_CASE x y = UNCURRY y x
Proof
  Cases \\ EVAL_TAC \\ fs []
QED

Theorem pair_CASE_ABS:
  pair_CASE p f = (\z. pair_CASE p (\x y. f x y z))
Proof
  Cases_on `p` \\ simp [FUN_EQ_THM]
QED

Theorem IF_T:
  (if T then x else y) = x:'a
Proof
SIMP_TAC std_ss []
QED
Theorem IF_F:
  (if F then x else y) = y:'a
Proof
SIMP_TAC std_ss []
QED

Theorem sat_hyp_lemma:
   (b1 ==> (x1 = x2)) /\ (x1 ==> y) ==> b1 /\ x2 ==> y
Proof
  Cases_on `b1` \\ Cases_on `x1` \\ Cases_on `x2` \\ Cases_on `y` \\ EVAL_TAC
QED

Theorem IMP_EQ_F:
  ~b ==> (b = F)
Proof
REWRITE_TAC []
QED
Theorem IMP_EQ_T:
  b ==> (b = T)
Proof
REWRITE_TAC []
QED

Theorem IF_TAKEN:
   !b x y. b ==> ((if b then x else y) = x:'unlikely)
Proof
  SIMP_TAC std_ss []
QED

Theorem EQ_COND_INTRO =
  METIS_PROVE[]``(b ==> c) ==> (c = if b then T else c)``

Theorem LIST_TYPE_And:
   LIST_TYPE (And a P) = And (LIST_TYPE a) (EVERY (P:'a->bool))
Proof
  SIMP_TAC std_ss [FUN_EQ_THM,And_def] \\ Induct
  \\ FULL_SIMP_TAC std_ss [MEM,LIST_TYPE_def]
  \\ REPEAT STRIP_TAC \\ EQ_TAC \\ REPEAT STRIP_TAC
  \\ FULL_SIMP_TAC (srw_ss()) [And_def]
QED

Theorem EVERY_MEM_CONTAINER:
   !P l. EVERY P l <=> !e. CONTAINER (MEM e l) ==> P (e:'a)
Proof
  SIMP_TAC std_ss [EVERY_MEM,CONTAINER_def]
QED

Theorem PRECONDITION_EQ_CONTAINER:
   (PRECONDITION p = CONTAINER p) /\
    (CONTAINER ~p = ~CONTAINER p) /\ CONTAINER T
Proof
  EVAL_TAC
QED

Theorem CONTAINER_NOT_ZERO:
   !P. (~(CONTAINER (b = 0)) ==> P b) =
        !n. (CONTAINER (b = SUC n)) ==> P (SUC n:num)
Proof
  REPEAT STRIP_TAC THEN Cases_on `b`
  THEN EVAL_TAC THEN SRW_TAC [] [ADD1]
QED

Theorem IMP_PreImp_LEMMA:
   !b1 b2 b3. (b1 ==> b3 ==> b2) ==> b3 ==> PreImp b1 b2
Proof
  REPEAT Cases THEN REWRITE_TAC [PreImp_def,PRECONDITION_def]
QED

Theorem PRE_IMP:
   T /\ PRECONDITION b ==> PRECONDITION b
Proof
  EVAL_TAC
QED

Theorem PreImp_IMP_T:
   PreImp b1 b2 /\ T ==> PreImp b1 b2
Proof
  EVAL_TAC
QED

Theorem CONJ_IMP = Q.prove(`
  !b1 b2 b12 b3 b4 b34.
      (b1 /\ b2 ==> b12) /\ (b3 /\ b4 ==> b34) ==>
      ((b1 /\ b3) /\ (b2 /\ b4) ==> b12 /\ b34)`,
  REPEAT Cases THEN EVAL_TAC) |> SPEC_ALL;

Theorem IMP_SPLIT = Q.prove(`
  !b12 b3 b4 b34.
      (b12 = b12) /\ (b3 /\ b4 ==> b34) ==>
      ((b12 ==> b3) /\ (b12 ==> b4) ==> (b12 ==> b34))`,
  REPEAT Cases THEN EVAL_TAC) |> SPEC_ALL;

Theorem FORALL_SPLIT:
   (!x. P1 x /\ P2 x ==> P (x:'a)) ==>
    ($! P1 ) /\ ($! P2 ) ==> $! P
Proof
  FULL_SIMP_TAC std_ss [FORALL_THM]
QED

Theorem DEFAULT_IMP:
   !b1. b1 /\ b1 ==> b1
Proof
  SIMP_TAC std_ss []
QED

Theorem combine_lemma:
   !b1 b2 b3 b4. (b1 /\ b2 ==> b3) /\ (b3 ==> b4) ==> b2 ==> b1 ==> b4
Proof
  REPEAT Cases THEN SIMP_TAC std_ss []
QED

Theorem IMP_PreImp_THM:
   (b ==> PreImp x y) ==> ((x ==> b) ==> PreImp x y)
Proof
  Cases_on `b` \\ FULL_SIMP_TAC std_ss [PreImp_def,PRECONDITION_def]
QED

Theorem PreImp_IMP:
   (PRECONDITION x ==> PreImp x y) ==> PreImp x y
Proof
  SIMP_TAC std_ss [PreImp_def]
QED

Theorem PreImp_LEMMA:
   (b1 ==> PreImp b1 b2) ==> PreImp b1 b2
Proof
  fs [PreImp_def,PRECONDITION_def]
QED

Theorem SUC_SUB1_LEMMA =
  Q.SPECL [`n`,`1`] ADD_SUB |> REWRITE_RULE [GSYM ADD1]

Theorem LENGTH_EQ_SUC_IMP:
   LENGTH xs = SUC n ==> xs <> []
Proof
  Cases_on `xs` \\ fs []
QED

(* pattern match translation *)

Definition Mat_cases_def:
  Mat_cases (INL (vars,x:exp)) =
    [(Pcon NONE (MAP Pvar vars),NONE:exp option,x)] /\
  Mat_cases (INR ps) =
    MAP (\ (name,vars,x:exp,t:stamp).
      (Pcon (SOME name) (MAP Pvar vars),NONE,x)) ps
End

Definition good_cons_env_def:
  good_cons_env ps env <=>
    EVERY (\ (name,vars,x,t).
      ALL_DISTINCT (pats_bindings (MAP Pvar vars)) /\
      lookup_cons name env = SOME (LENGTH vars, t)) ps /\
    let (name,vars,x,t1) = HD ps in
      EVERY (\ (name,vars,x,t2). same_type t1 t2) ps
End

Theorem evaluate_match_MAP = Q.prove(`
  !l1 xs.
      MEM (x1,x2,x3,t1) full_ps /\ full_ps <> [] /\
      good_cons_env full_ps env /\ set l1 SUBSET set full_ps /\
      ~MEM t1 (MAP (SND o SND o SND) l1) ==>
      evaluate_match (s:'ffi state) env
        (Conv (SOME t1) vals)
        (MAP (λ(name,vars,x,t). (Pcon (SOME name)
           (MAP Pvar vars),NONE,x)) l1 ++ xs) err =
      evaluate_match s env (Conv (SOME t1) vals) xs err`,
  Induct
  \\ fs [FORALL_PROD,evaluate_def,pmatch_def,pat_bindings_def]
  \\ rpt strip_tac
  \\ fs [good_cons_env_def,lookup_cons_def]
  \\ fs [EVERY_MEM]
  \\ res_tac \\ fs []
  \\ `?xx. HD full_ps = xx` by fs [] \\ PairCases_on `xx`
  \\ fs []
  \\ `MEM (HD full_ps) full_ps` by (Cases_on `full_ps` \\ fs [])
  \\ rfs [] \\ fs []
  \\ res_tac \\ fs []
  \\ imp_res_tac same_type_trans \\ fs []
  \\ fs [same_ctor_def]) |> GEN_ALL;

Theorem pmatch_list_MAP_Pvar:
   !vars vals aux.
      LENGTH vars = LENGTH vals ==>
      pmatch_list env refs (MAP Pvar vars) vals aux =
      Match (REVERSE (ZIP (vars, vals)) ++ aux)
Proof
  Induct \\ Cases_on `vals` \\ fs [] \\ fs [pmatch_def]
QED

Definition write_list_def:
  write_list [] (env:v sem_env) = env /\
  write_list ((n,v)::xs) env = write_list xs (write n v env)
End

Theorem write_list_thm:
   !xs env.
      write_list xs (env:v sem_env) =
       (env with v := nsAppend (alist_to_ns (REVERSE xs)) env.v)
Proof
  Induct
  \\ fs [write_list_def,FORALL_PROD,namespaceTheory.alist_to_ns_def,
         write_def,namespaceTheory.nsBind_def]
  \\ rw [] \\ Cases_on `env.v`
  \\ fs [namespaceTheory.nsBind_def,namespaceTheory.nsAppend_def]
  \\ fs [sem_env_component_equality]
QED

Theorem IMP_Eval_Mat_cases:
   !a (r1:'a) env exp r2 y.
      Eval env exp (a r1) /\
      (case y of
       | INL (vars,exp) =>
                   (ALL_DISTINCT (pats_bindings (MAP Pvar vars)) /\
                    (!v. a r1 v ==>
                         ?name vals t.
                           v = Conv NONE vals /\
                           LENGTH vals = LENGTH vars /\
                           Eval (write_list (ZIP (vars,vals)) env) exp r2))
       | INR ps => ALL_DISTINCT (MAP (SND o SND o SND) ps) /\
                   good_cons_env ps env /\
                   (!v. a r1 v ==>
                        ?name vals t vars exp.
                          v = Conv (SOME t) vals /\
                          MEM (name,vars,exp,t) ps /\
                          LENGTH vals = LENGTH vars /\
                          Eval (write_list (ZIP (vars,vals)) env) exp r2)) ==>
      Eval env (Mat exp (Mat_cases y)) r2
Proof
  rpt gen_tac \\ Cases_on `y`
  THEN1
   (Cases_on `x`
    \\ fs [Eval_def,build_state_def,EXISTS_MEM,EXISTS_PROD,eval_rel_def]
    \\ rpt strip_tac
    \\ last_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
    \\ first_x_assum drule \\ strip_tac
    \\ last_x_assum (qspecl_then [`refs++refs'`,`po'`] strip_assume_tac)
    \\ rveq \\ fs []
    \\ fs [PULL_EXISTS,evaluate_def]
    \\ drule evaluate_add_to_clock
    \\ disch_then (qspec_then `ck2` assume_tac) \\ fs []
    \\ qpat_x_assum `_ env [exp] = _` assume_tac
    \\ drule evaluate_add_to_clock
    \\ disch_then (qspec_then `ck1'` assume_tac) \\ fs []
    \\ fs [pair_case_eq,result_case_eq,PULL_EXISTS]
    \\ asm_exists_tac \\ fs [Mat_cases_def]
    \\ fs [can_pmatch_all_def,evaluate_def, pmatch_def,pat_bindings_def]
    \\ fs [pmatch_list_MAP_Pvar,GSYM write_list_thm]
    \\ fs [state_component_equality])
  \\ fs [Eval_def,build_state_def,EXISTS_MEM,EXISTS_PROD,eval_rel_def]
  \\ rpt strip_tac
  \\ last_x_assum (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ first_x_assum drule \\ strip_tac
  \\ last_x_assum (qspecl_then [`refs++refs'`,`po'`] strip_assume_tac)
  \\ rveq \\ fs []
  \\ fs [PULL_EXISTS,evaluate_def]
  \\ drule evaluate_add_to_clock
  \\ disch_then (qspec_then `ck2` assume_tac) \\ fs []
  \\ qpat_x_assum `_ env [exp] = _` assume_tac
  \\ drule evaluate_add_to_clock
  \\ disch_then (qspec_then `ck1'` assume_tac) \\ fs []
  \\ fs [pair_case_eq,result_case_eq,PULL_EXISTS]
  \\ asm_exists_tac \\ fs [Mat_cases_def]
  \\ reverse IF_CASES_TAC
  THEN1
   (qsuff_tac `F` \\ fs [] \\ pop_assum mp_tac \\ simp []
    \\ fs [good_cons_env_def]
    \\ fs [can_pmatch_all_EVERY,EVERY_MEM,MEM_MAP,PULL_EXISTS,FORALL_PROD]
    \\ fs [pmatch_def,CaseEq"option",CaseEq"match_result",pair_case_eq,CaseEq"bool"]
    \\ rpt gen_tac \\ strip_tac
    \\ res_tac \\ fs [lookup_cons_def]
    \\ qabbrev_tac `yy = HD y'`
    \\ `MEM yy y'` by (Cases_on `y'` \\ fs [Abbr`yy`])
    \\ PairCases_on `yy` \\ fs []
    \\ res_tac
    \\ CCONTR_TAC \\ fs []
    \\ rfs [pmatch_list_MAP_Pvar]
    \\ fs [same_ctor_def] \\ rveq \\ fs []
    THEN1
     (Cases_on `name = p_1` \\ fs []
      \\ fs [] \\ rfs []
      \\ qpat_x_assum `MEM (name,_) y'` mp_tac
      \\ rewrite_tac [MEM_SPLIT]
      \\ CCONTR_TAC \\ fs []
      \\ fs [ALL_DISTINCT_APPEND,MEM_MAP,FORALL_PROD]
      \\ metis_tac [])
    \\ res_tac
    \\ metis_tac [same_type_trans,same_type_sym])
  \\ drule (evaluate_match_MAP |> INST_TYPE [``:'ffi``|->``:unit``])
  \\ pop_assum kall_tac
  \\ qpat_x_assum `MEM _ y` (assume_tac o REWRITE_RULE [MEM_SPLIT])
  \\ fs [] \\ fs [ALL_DISTINCT_APPEND]
  \\ disch_then drule
  \\ `set l1 ⊆ set l1 ∪ {(name,vars,exp',t)} ∪ set l2` by fs [SUBSET_DEF,IN_UNION]
  \\ disch_then drule \\ fs []
  \\ simp_tac std_ss [GSYM APPEND_ASSOC]
  \\ disch_then (fn th => rewrite_tac [th]) \\ fs []
  \\ fs [evaluate_def,pmatch_def,pat_bindings_def]
  \\ fs [good_cons_env_def,lookup_cons_def]
  \\ `same_type t t /\ same_ctor t t` by (Cases_on `t` \\ EVAL_TAC) \\ fs []
  \\ fs [pmatch_list_MAP_Pvar,GSYM write_list_thm]
  \\ fs [state_component_equality]
QED

Theorem Eval_Con_lemma[local]:
    !ps refs po.
      (∀p_1 p_2. MEM (p_1,p_2) ps ⇒ Eval env p_2 p_1) ==>
      ?ck1 ck2 refs' vals po'.
        evaluate (empty_state with <|clock := ck1; refs := refs;
                                     ptr_eq_oracle := po|>) env
                 (MAP SND ps) =
        (empty_state with <|clock := ck2; refs := refs ⧺ refs';
                            ptr_eq_oracle := po'|>,Rval vals) /\
        LIST_REL (λ(p,x) v. p v) ps vals
Proof
  Induct THEN1 fs [state_component_equality]
  \\ fs [FORALL_PROD,Eval_def,build_state_def,eval_rel_def,PULL_EXISTS]
  \\ rw [] \\ once_rewrite_tac [evaluate_cons]
  \\ fs [pair_case_eq,result_case_eq,PULL_EXISTS]
  \\ first_assum (qspecl_then [`p_1`,`p_2`] mp_tac)
  \\ rewrite_tac []
  \\ disch_then (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ last_x_assum (qspecl_then [`refs++refs'`,`po'`] strip_assume_tac)
  \\ drule evaluate_add_to_clock
  \\ disch_then (qspec_then `ck2` assume_tac) \\ fs []
  \\ qpat_x_assum `_ env [p_2] = _` assume_tac
  \\ drule evaluate_add_to_clock
  \\ disch_then (qspec_then `ck1'` assume_tac) \\ fs []
  \\ asm_exists_tac \\ fs []
  \\ fs [state_component_equality]
QED

Theorem Eval_Con:
   !ps stamp.
      lookup_cons name env = SOME (LENGTH ps,stamp) /\
      EVERY (\(p,x). Eval env x p) ps /\
      (!vals.
         LIST_REL (\(p,x) v. p v) ps vals ==>
         q (Conv (SOME stamp) vals)) ==>
      Eval env (Con (SOME name) (MAP SND ps)) q
Proof
  rpt strip_tac \\ fs [EVERY_MEM,FORALL_PROD] \\ rw [Eval_def,build_state_def]
  \\ simp [eval_rel_def,PULL_EXISTS,evaluate_def,do_con_check_def]
  \\ fs [lookup_cons_def,build_conv_def]
  \\ `∀p_1 p_2. MEM (p_1,p_2) (REVERSE ps) ⇒ Eval env p_2 p_1` by fs []
  \\ drule Eval_Con_lemma
  \\ disch_then (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ fs [pair_case_eq,result_case_eq,PULL_EXISTS,MAP_REVERSE]
  \\ asm_exists_tac \\ fs []
  \\ fs [GSYM EVERY2_REVERSE1]
QED

Theorem Eval_Con_NONE:
   !ps.
      EVERY (\(p,x). Eval env x p) ps /\
      (!vals.
         LIST_REL (\(p,x) v. p v) ps vals ==>
         q (Conv NONE vals)) ==>
      Eval env (Con NONE (MAP SND ps)) q
Proof
  rpt strip_tac \\ fs [EVERY_MEM,FORALL_PROD] \\ rw [Eval_def,build_state_def]
  \\ simp [eval_rel_def,PULL_EXISTS,evaluate_def,do_con_check_def]
  \\ fs [lookup_cons_def,build_conv_def]
  \\ `∀p_1 p_2. MEM (p_1,p_2) (REVERSE ps) ⇒ Eval env p_2 p_1` by fs []
  \\ drule Eval_Con_lemma
  \\ disch_then (qspecl_then [`refs`,`po`] strip_assume_tac)
  \\ fs [pair_case_eq,result_case_eq,PULL_EXISTS,MAP_REVERSE]
  \\ asm_exists_tac \\ fs []
  \\ fs [GSYM EVERY2_REVERSE1]
QED

(* translation of a new ref *)

Theorem new_ref_thm:
  (∀v1 v2. a x v1 ∧ a x v2 ⇒ v1 = v2) ⇒
  Eval env e (a (x:'a)) ⇒
  no_change_refs e ⇒
  ∃init_v.
    a x init_v ∧
    ∀refs po.
      ∃po'.
        eval_rel (build_state refs po) env (App Opref [e])
                 (build_state (refs ++ [Refv init_v]) po')
                 (Loc T (LENGTH refs))
Proof
  rpt strip_tac
  \\ drule_all Eval_constant_unique \\ strip_tac
  \\ qexists_tac ‘v’ \\ asm_rewrite_tac []
  \\ rpt gen_tac
  \\ first_x_assum (qspecl_then [‘refs’,‘po’] strip_assume_tac)
  \\ gvs [build_state_def,eval_rel_def]
  \\ fs [evaluate_def] \\ rw []
  \\ fs [do_app_def,store_alloc_def,AllCaseEqs()]
  \\ first_assum $ irule_at $ Pos hd
  \\ fs [state_component_equality]
QED
