(*
  Correctness proof for source_to_flat
*)
Theory source_to_flatProof
Ancestors
  source_to_flat flatProps namespaceProps mlstring_namespace mlstring_namespaceProps
  evalSem evalSemProps[qualified]
  semanticPrimitivesProps lprefix_lub[qualified]
  backend_common[qualified] misc[qualified] backendProps
  source_eval_oracleProof
  semanticPrimitives flatLang flatSem raised
  flat_ticksProof[qualified] flat_patternProof[qualified]
Libs
  preamble experimentalLib

val _ = temp_delsimps ["NORMEQ_CONV"]
val _ = diminish_srw_ss ["ABBREV"]
val _ = temp_delsimps ["lift_disj_eq", "lift_imp_disj"]

val build_rec_env_merge = flatPropsTheory.build_rec_env_merge;

Theorem mapi_map:
   !f g l. MAPi f (MAP g l) = MAPi (\i x. f i (g x)) l
Proof
  Induct_on `l` >>
  rw [combinTheory.o_DEF]
QED

Theorem fst_lem[local]:
  (λ(p1,p1',p2). p1) = FST
Proof
  rw [FUN_EQ_THM] >>
  pairarg_tac >>
  rw []
QED

Theorem funion_submap[local]:
  FUNION x y SUBMAP z ∧ DISJOINT (FDOM x) (FDOM y) ⇒ y SUBMAP z
Proof
  rw [SUBMAP_DEF, DISJOINT_DEF, EXTENSION, FUNION_DEF] >>
  metis_tac []
QED

Theorem flookup_funion_submap[local]:
  (x ⊌ y) SUBMAP z ∧
   FLOOKUP (x ⊌ y) k = SOME v
   ⇒
   FLOOKUP z k = SOME v
Proof
  rw [SUBMAP_DEF, FLOOKUP_DEF] >>
  metis_tac []
QED

Theorem FILTER_MAPi_ID:
   ∀ls f. FILTER P (MAPi f ls) = MAPi f ls ⇔
   (∀n. n < LENGTH ls ⇒ P (f n (EL n ls)))
Proof
  Induct \\ reverse(rw[])
  >- (
    qmatch_goalsub_abbrev_tac`a ⇔ b`
    \\ `¬a`
    by (
      simp[Abbr`a`]
      \\ disch_then(mp_tac o Q.AP_TERM`LENGTH`)
      \\ rw[]
      \\ specl_args_of_then``FILTER``LENGTH_FILTER_LEQ mp_tac
      \\ simp[] )
    \\ simp[Abbr`b`]
    \\ qexists_tac`0`
    \\ simp[] )
  \\ simp[Once FORALL_NUM, SimpRHS]
QED

(* -- *)

(* value relation *)


(* bind locals with an arbitrary trace *)
Definition bind_locals_def:
  bind_locals ts locals comp_map =
    msBindList (MAP2 (\t x. (x, Local t x)) ts locals) comp_map
End

Theorem msBindList_Local_bind_locals[local]:
  ∀ls.
  msBindList (MAP (λx. (x, Local t x)) ls) (bind_locals ts locals comp_map) =
  bind_locals (REPLICATE (LENGTH ls) t ++ ts) (ls ++ locals) comp_map
Proof
  Induct \\ gvs [msBindList_def, bind_locals_def]
QED

Datatype:
  global_env =
    <| v : flatSem$v option list; c : (ctor_id # type_id) # num |-> stamp;
        tys : num |-> (ctor_id # num) list |>
End

Theorem submap_distinct_fupdate_flookup:
  x ∉ FDOM f ==>
  (f |+ (x,y) ⊑ g <=> FLOOKUP g x = SOME y /\ f ⊑ g)
Proof
  rw [SUBMAP_FUPDATE, FLOOKUP_DEF]
  \\ EQ_TAC \\ rw []
  \\ fs [SUBMAP_DEF]
  \\ fs [DOMSUB_FAPPLY_THM]
  \\ metis_tac []
QED

Theorem submap_fupdate_flookup:
  (f |+ (x,y) ⊑ g <=> FLOOKUP g x = SOME y /\ f \\ x ⊑ g)
Proof
  rw [SUBMAP_FUPDATE, FLOOKUP_DEF]
  \\ EQ_TAC \\ rw []
  \\ fs [SUBMAP_DEF]
  \\ fs [DOMSUB_FAPPLY_THM]
QED

Definition has_bools_def:
  has_bools genv ⇔
    FLOOKUP genv ((true_tag, SOME bool_id), 0n) = SOME (TypeStamp «True» bool_type_num 1) ∧
    FLOOKUP genv ((false_tag, SOME bool_id), 0n) = SOME (TypeStamp «False» bool_type_num 0)
End

Definition has_lists_def:
  has_lists genv ⇔
    FLOOKUP genv ((cons_tag, SOME list_id), 2n) = SOME (TypeStamp «::» list_type_num 1) ∧
    FLOOKUP genv ((nil_tag, SOME list_id), 0n) = SOME (TypeStamp «[]» list_type_num 0)
End

Definition has_exns_def:
  has_exns genv ⇔
    FLOOKUP genv ((div_tag, NONE), 0n) = SOME div_stamp ∧
    FLOOKUP genv ((chr_tag, NONE), 0n) = SOME chr_stamp ∧
    FLOOKUP genv ((subscript_tag, NONE), 0n) = SOME subscript_stamp ∧
    FLOOKUP genv ((bind_tag, NONE), 0n) = SOME bind_stamp
End

Definition genv_c_order_ok_def:
  genv_c_order_ok genv_c ⇔
    !tag1 tag2 tid arity1 arity2 name1 name2 ty pos1 pos2.
      FLOOKUP genv_c ((tag1,SOME tid),arity1) = SOME (TypeStamp name1 ty pos1) ∧
      FLOOKUP genv_c ((tag2,SOME tid),arity2) = SOME (TypeStamp name2 ty pos2) ∧
      (arity1 = 0n ⇔ arity2 = 0n) ⇒
      compare_int (&tag1) (&tag2) = compare_int (&pos1) (&pos2) ∧
      (pos1 = pos2 ⇒ name1 = name2 ∧ arity1 = arity2)
End

Definition genv_c_ok_def:
  genv_c_ok genv_c ⇔
    has_bools genv_c ∧
    has_exns genv_c ∧
    has_lists genv_c ∧
    genv_c_order_ok genv_c ∧
    (!cn1 cn2 l1 l2 stamp1 stamp2.
      FLOOKUP genv_c (cn1,l1) = SOME stamp1 ∧
      FLOOKUP genv_c (cn2,l2) = SOME stamp2
      ⇒
      (ctor_same_type (SOME stamp1) (SOME stamp2) ⇔ ctor_same_type (SOME cn1) (SOME cn2))) ∧
    (!cn1 cn2 l1 l2 stamp.
      FLOOKUP genv_c (cn1,l1) = SOME stamp ∧
      FLOOKUP genv_c (cn2,l2) = SOME stamp
      ⇒
      cn1 = cn2 ∧ l1 = l2)
End

Theorem genv_c_ok_lookup:
  genv_c_ok c ∧ FLOOKUP c (cn1,arity1) = SOME stamp1 ∧
  FLOOKUP c (cn2,arity2) = SOME stamp2 ⇒
  (ctor_same_type (SOME stamp1) (SOME stamp2) ⇔
   ctor_same_type (SOME cn1) (SOME cn2)) ∧
  (stamp1 = stamp2 ⇔ cn1 = cn2 ∧ arity1 = arity2)
Proof
  rw [genv_c_ok_def]
  >- (
    qpat_x_assum `∀cn1 cn2 l1 l2 stamp1 stamp2. _`
      (qspecl_then [`cn1`, `cn2`, `arity1`, `arity2`, `stamp1`, `stamp2`] mp_tac) >>
    simp []) >>
  eq_tac >> rw [] >> res_tac >> fs []
QED

Theorem genv_c_ok_exn:
  genv_c_ok c ∧ FLOOKUP c (cn,arity) = SOME stamp ⇒
  (same_type (ExnStamp 0) stamp ⇔ SND cn = NONE)
Proof
  rw [genv_c_ok_def, has_exns_def] >>
  qpat_x_assum `∀cn1 cn2 l1 l2 stamp1 stamp2. _`
    (qspecl_then [`(div_tag,NONE)`, `cn`, `0`, `arity`, `div_stamp`, `stamp`] mp_tac) >>
  Cases_on `cn` >> Cases_on `stamp` >>
  simp [semanticPrimitivesTheory.ctor_same_type_def,
        flatSemTheory.ctor_same_type_def, div_stamp_def, same_type_def]
QED

Definition genv_c_tys_ok_def:
  genv_c_tys_ok genv_c genv_tys ⇔
  !cn ty_id arity.
    ((cn, SOME ty_id), arity) IN FDOM genv_c ⇒
      ?ctors. FLOOKUP genv_tys ty_id = SOME ctors ∧
      MEM (cn, arity) ctors
End

(* Visibility follows the compilation map, not every physical local binding.
   Qualified names cannot refer to physical locals. *)
(* what the value of a global is known to be, see source_to_flat$exp_info *)
Definition glob_info_rel_def[simp]:
  glob_info_rel NoInfo (v:semanticPrimitives$v) = T ∧
  glob_info_rel (InfoLit l) v = (v = Litv l) ∧
  glob_info_rel (InfoPrim n op) v =
    (inline_op op ∧
     ∃env x xs. n = LENGTH xs + 1 ∧ ALL_DISTINCT (x::xs) ∧
       v = Closure env x
             (FOLDR Fun (App op (MAP (λy. Var (Short y)) (x::xs))) xs)) ∧
  glob_info_rel (InfoFun xs op ys) v =
    (inline_op op ∧
     ∃env x xs'. xs = x::xs' ∧ ALL_DISTINCT xs ∧ EVERY (λy. MEM y xs) ys ∧
       v = Closure env x (FOLDR Fun (App op (MAP (λy. Var (Short y)) ys)) xs'))
End

(* the flat counterpart of the value of a global with info k: a global with
   InfoFun is not stored, each use compiles to the function itself *)
Definition glob_val_rel_def[simp]:
  glob_val_rel R globals n (InfoFun (x::xs) op ys) value =
    (∀env. R value (flatSem$Closure env x (inline_fun xs op ys))) ∧
  glob_val_rel R globals n k value =
    (n < LENGTH globals ∧
     ∃value'. EL n globals = SOME value' ∧ R value value')
End

Theorem glob_val_rel_mono[mono]:
  (∀value value'. R1 value value' ⇒ R2 value value') ⇒
  glob_val_rel R1 globals n k value ⇒
  glob_val_rel R2 globals n k value
Proof
  simp [oneline glob_val_rel_def] \\ rpt TOP_CASE_TAC \\ metis_tac []
QED

Definition lookup_var_rel_def:
  lookup_var_rel R globals locals id value name ⇔
    case name of
    | Glob t n k =>
        glob_info_rel k value ∧ glob_val_rel R globals n k value
    | Local t n =>
        id = Short n ∧
        ∃value'. ALOOKUP locals n = SOME value' ∧ R value value'
End

Definition lookup_env_rel_def:
  lookup_env_rel R (genv:global_env) (comp_map:source_to_flat$environment)
      (env:semanticPrimitives$v sem_env) locals ⇔
    ms_wf comp_map.v ∧ ms_wf comp_map.c ∧
    nsAll2 (lookup_var_rel R genv.v locals) env.v (ms_to_ns comp_map.v) ∧
    nsAll2 (λid (arity,stamp) (cn,ty_gp).
      FLOOKUP genv.c ((cn, OPTION_MAP FST ty_gp), arity) = SOME stamp ∧
      ∀ty_id ctors. ty_gp = SOME (ty_id,ctors) ⇒
        FLOOKUP genv.tys ty_id = SOME ctors) env.c (ms_to_ns comp_map.c)
End

Theorem lookup_var_rel_mono[local]:
  (∀value value'. R1 value value' ⇒ R2 value value') ⇒
  lookup_var_rel R1 globals locals id value name ⇒
  lookup_var_rel R2 globals locals id value name
Proof
  Cases_on `name` >> rw [lookup_var_rel_def] >> metis_tac [glob_val_rel_mono]
QED

Theorem lookup_env_rel_mono[mono]:
  (∀value value'. R1 value value' ⇒ R2 value value') ⇒
  lookup_env_rel R1 genv comp_map env locals ⇒
  lookup_env_rel R2 genv comp_map env locals
Proof
  rw [lookup_env_rel_def] >>
  irule nsAll2_mono >> goal_assum (drule_at Any) >>
  metis_tac [lookup_var_rel_mono]
QED

Theorem lookup_env_rel_open[local]:
  lookup_env_rel R genv comp_map env locals ∧
  open_dec_env path env = SOME opened ⇒
  ∃opened_map.
    open_compile_env path comp_map = SOME opened_map ∧
    lookup_env_rel R genv opened_map opened locals
Proof
  rw [lookup_env_rel_def, open_dec_env_def] >>
  gvs [AllCaseEqs()] >>
  drule_all nsAll2_after_nsOpen >>
  disch_then (qx_choose_then `opened_map_c` strip_assume_tac) >>
  qpat_x_assum `nsAll2 _ env.c _` kall_tac >>
  drule_all nsAll2_after_nsOpen >>
  disch_then (qx_choose_then `opened_map_v` strip_assume_tac) >>
  gvs [nsOpen_ms_to_ns] >>
  rename1 `msOpen path comp_map.c = SOME opened_c` >>
  rename1 `msOpen path comp_map.v = SOME opened_v` >>
  qexists_tac `<|v := opened_v; c := opened_c|>` >>
  simp [open_compile_env_def] >>
  imp_res_tac ms_wf_msOpen >>
  fs [] >> irule nsAll2_mono >> goal_assum (drule_at Any) >>
  rpt strip_tac >>
  rename1 `lookup_var_rel _ _ _ id value name` >>
  Cases_on `path` >> gvs [namespaceTheory.nsOpen_def] >>
  Cases_on `name` >>
  gvs [lookup_var_rel_def, namespaceTheory.mk_id_def]
QED

Theorem lookup_env_rel_extend[local]:
  lookup_env_rel R genv map1 env1 locals ∧
  lookup_env_rel R genv map2 env2 locals ⇒
  lookup_env_rel R genv (extend_env map1 map2)
    (extend_dec_env env1 env2) locals
Proof
  rw [lookup_env_rel_def, extend_env_def, extend_dec_env_def] >>
  irule nsAll2_nsAppend >> simp []
QED

Theorem lookup_env_rel_bind[local]:
  lookup_env_rel R genv comp_map env locals ∧ R value value' ⇒
  lookup_env_rel R genv
    (comp_map with v := msBind name (Local trace name) comp_map.v)
    (env with v := nsBind name value env.v) ((name,value')::locals)
Proof
  rw [lookup_env_rel_def] >>
  qabbrev_tac `cv = ms_to_ns comp_map.v` >>
  rw [namespaceTheory.nsAll2_def, namespaceTheory.nsSub_def]
  >- (
    Cases_on `id = Short name` >> gvs []
    >- simp [lookup_var_rel_def] >>
    drule_all nsAll2_nsLookup1 >>
    disch_then (qx_choose_then `compiled_name` strip_assume_tac) >>
    qexists_tac `compiled_name` >> simp [] >>
    Cases_on `compiled_name` >> gvs [lookup_var_rel_def])
  >- (
    fs [namespaceTheory.nsAll2_def, namespaceTheory.nsSub_def] >>
    qpat_x_assum `∀p. nsLookupMod cv p = NONE ⇒ _`
      (qspec_then `path` mp_tac) >>
    Cases_on `path` >> Cases_on `env.v` >> Cases_on `cv` >>
    gvs [namespaceTheory.nsBind_def, namespaceTheory.nsLookupMod_def])
  >- (
    rename1 `nsLookup _ id = SOME compiled_name` >>
    Cases_on `id = Short name` >> gvs []
    >- simp [lookup_var_rel_def] >>
    drule_all nsAll2_nsLookup2 >>
    disch_then (qx_choose_then `source_value` strip_assume_tac) >>
    qexists_tac `source_value` >> simp [] >>
    Cases_on `compiled_name` >> gvs [lookup_var_rel_def])
  >- (
    fs [namespaceTheory.nsAll2_def, namespaceTheory.nsSub_def] >>
    qpat_x_assum `∀p. nsLookupMod env.v p = NONE ⇒ _`
      (qspec_then `path` mp_tac) >>
    Cases_on `path` >> Cases_on `env.v` >> Cases_on `cv` >>
    gvs [namespaceTheory.nsBind_def, namespaceTheory.nsLookupMod_def])
QED

Inductive v_rel:
  (!genv lit.
    v_rel genv ((Litv lit):semanticPrimitives$v) ((Litv lit):flatSem$v)) ∧
  (!genv cn cn' vs vs'.
    LIST_REL (v_rel genv) vs vs' ∧
    FLOOKUP genv.c (cn', LENGTH vs) = SOME cn
    ⇒
    v_rel genv (Conv (SOME cn) vs) (Conv (SOME cn') vs')) ∧
  (!genv vs vs'.
    LIST_REL (v_rel genv) vs vs'
    ⇒
    v_rel genv (Conv NONE vs) (Conv NONE vs')) ∧
  (!genv comp_map env x e flat_env t arg_trace.
    lookup_env_rel (v_rel genv) genv comp_map env flat_env.v
    ⇒
    v_rel genv
      (Closure env x e)
      (Closure flat_env x
        (compile_exp t
          (comp_map with v := msBind x (Local arg_trace x) comp_map.v)
          e))) ∧
  (* For expression level let recs *)
  (!genv comp_map env funs x flat_env t ts.
    lookup_env_rel (v_rel genv) genv comp_map env flat_env.v ∧
    LENGTH ts = LENGTH funs
    ⇒
    v_rel genv
      (Recclosure env funs x)
      (Recclosure flat_env
        (compile_funs t
          (comp_map with v := bind_locals ts (MAP FST funs) comp_map.v) funs)
          x)) ∧
  (* For top-level let recs *)
  (!genv comp_map env funs flat_env x y e new_vars t1 t2.
    MAP FST new_vars = MAP FST (REVERSE funs) ∧
    lookup_env_rel (v_rel genv) genv comp_map env [] ∧
    flat_env.v = [] ∧
    find_recfun x funs = SOME (y, e) ∧
    (* A syntactic way of relating the recursive function environment, rather
     * than saying that they build v_rel related environments, which looks to
     * require step-indexing *)
    (!x. x ∈ set (MAP FST funs) ⇒
       ?n y e t1 t2 t3.
         ALOOKUP new_vars x = SOME (Glob t1 n NoInfo) ∧
         n < LENGTH genv.v ∧
         find_recfun x funs = SOME (y,e) ∧
         EL n genv.v =
           SOME (Closure flat_env y
                  (compile_exp t2 (comp_map with v := msBindList ((y, Local t3 y)::new_vars) comp_map.v) e)))
    ⇒
    v_rel genv
      (Recclosure env funs x)
      (Closure flat_env y
        (compile_exp t1
          (comp_map with v := msBindList ((y, Local t2 y)::new_vars) comp_map.v)
          e))) ∧
  (!genv loc b.
    v_rel genv (Loc b loc) (Loc b (loc + 1))) ∧
  (!genv vs vs'.
    LIST_REL (v_rel genv) vs vs'
    ⇒
    v_rel genv (Vectorv vs) (Vectorv vs')) ∧
  (!genv.
    env_rel genv (nsEmpty : (modN,varN,semanticPrimitives$v) namespace) []) ∧
  (!genv x v env env' v'.
    env_rel genv env env' ∧
    v_rel genv v v'
    ⇒
    env_rel genv (nsBind x v env) ((x,v')::env')) ∧
  (!genv comp_map shadowers env.
    ms_wf comp_map.v ∧ ms_wf comp_map.c ∧
    (!x v.
       x ∉ IMAGE Short shadowers ∧
       nsLookup env.v x = SOME v
       ⇒
       ?n t k.
         nsLookup (ms_to_ns comp_map.v) x = SOME (Glob t n k) ∧
         glob_val_rel (v_rel genv) genv.v n k v ∧ glob_info_rel k v) ∧
    (!x arity stamp.
      nsLookup env.c x = SOME (arity, stamp) ⇒
      ∃cn ty_gp. nsLookup (ms_to_ns comp_map.c) x = SOME (cn, ty_gp) ∧
        FLOOKUP genv.c ((cn, OPTION_MAP FST ty_gp), arity) = SOME stamp ∧
        (! ty_id ctors. ty_gp = SOME (ty_id, ctors) ⇒
            FLOOKUP genv.tys ty_id = SOME ctors)
    )
    ⇒
    global_env_inv genv comp_map shadowers env)
End

(*
Theorem v_rel_eqns:
   (!genv l v.
    v_rel genv (Litv l) v ⇔
      (v = Litv l)) ∧
   (!genv vs v.
    v_rel genv (Conv cn vs) v ⇔
      ?vs' cn'.
        LIST_REL (v_rel genv) vs vs' ∧
        v = Conv cn' vs' ∧
        case cn of
        | NONE => cn' = NONE
        | SOME cn =>
          ?cn2. cn' = SOME cn2 ∧ FLOOKUP genv.c (cn2, LENGTH vs) = SOME cn) ∧
   (!genv l v b.
    v_rel genv (Loc b l) v ⇔
      (v = Loc b l)) ∧
   (!genv vs v.
    v_rel genv (Vectorv vs) v ⇔
      ?vs'. LIST_REL (v_rel genv) vs vs' ∧ (v = Vectorv vs')) ∧
   (!genv fp v.
      v_rel genv (FP_WordTree fp) v <=>
      v = Litv (Word64 (compress_word fp))) /\
   (! genv fp v cn.
      v_rel genv (FP_BoolTree fp) v <=>
      FLOOKUP (genv.c) (((if (compress_bool fp) then true_tag else false_tag),SOME bool_id), 0) =
        SOME (TypeStamp (if (compress_bool fp) then «True» else «False») bool_type_num
          (if compress_bool fp then 1 else 0)) /\
      v = Boolv (compress_bool fp)) /\
   (!genv env'.
    env_rel genv nsEmpty env' ⇔
      env' = []) ∧
   (!genv x v env env'.
    env_rel genv (nsBind x v env) env' ⇔
      ?v' env''. v_rel genv v v' ∧ env_rel genv env env'' ∧ env' = ((x,v')::env'')) ∧
   (!genv comp_map shadowers env.
    global_env_inv genv comp_map shadowers env ⇔
      (!x v.
       x ∉ IMAGE Short shadowers ∧
       nsLookup env.v x = SOME v
       ⇒
       ?n v' t.
         nsLookup comp_map.v x = SOME (Glob t n) ∧
         n < LENGTH genv.v ∧
         EL n genv.v = SOME v' ∧
         v_rel genv v v') ∧
      (!x arity stamp.
        nsLookup env.c x = SOME (arity, stamp) ⇒
        ∃cn. nsLookup comp_map.c x = SOME cn ∧
          FLOOKUP genv.c (cn,arity) = SOME stamp))
Proof
  srw_tac[][semanticPrimitivesTheory.Boolv_def,flatSemTheory.Boolv_def] >>
  srw_tac[][Once v_rel_cases] >>
  srw_tac[][Q.SPECL[`genv`,`nsEmpty`](CONJUNCT1(CONJUNCT2 v_rel_cases))] >>
  srw_tac[][flatSemTheory.Boolv_def, semanticPrimitivesTheory.Boolv_def] >>
  every_case_tac >>
  fs [genv_c_ok_def, has_bools_def] >>
  TRY eq_tac >>
  rw [] >>
  metis_tac []
*)

Theorem v_rel_eqns[local] =
  [``v_rel genv (Litv l) v``, ``v_rel genv (Conv cn vs) v``,
    ``v_rel genv (Loc b l) v``, ``v_rel genv (Vectorv vs) v``,
    ``env_rel genv nsEmpty env'``, ``env_rel genv (nsBind x v env) env'``,
    ``v_rel genv (Env e id) v``]
  |> map (SIMP_CONV (srw_ss ()) [Once v_rel_cases])
  |> map GEN_ALL
  |> LIST_CONJ

Theorem v_rel_more_eqns =
  [``v_rel genv (Closure env nm exp) v``,
    ``v_rel genv (Recclosure env funs x) v``]
  |> map (SIMP_CONV (srw_ss ()) [Once v_rel_cases])
  |> map GEN_ALL
  |> LIST_CONJ
  |> CONJ v_rel_eqns

Theorem v_rel_global_eqn = SIMP_CONV (srw_ss ()) [Once v_rel_cases]
  ``global_env_inv genv comp_map shadowers env``

Theorem env_rel_LIST_REL:
  !xs ys. env_rel genv (alist_to_ns xs) ys <=>
  LIST_REL (\x y. FST x = FST y /\ v_rel genv (SND x) (SND y)) xs ys
Proof
  Induct \\ simp [Once v_rel_cases]
  \\ simp [FORALL_PROD, PULL_EXISTS]
  \\ rw []
  \\ EQ_TAC
  \\ simp [PULL_EXISTS, FORALL_PROD]
QED

Theorem env_rel_dom[local]:
  !genv env env'.
    env_rel genv env env'
    ⇒
    ?l. env = alist_to_ns l ∧ MAP FST l = MAP FST env'
Proof
  induct_on `env'` >>
  simp [Once v_rel_cases] >>
  rw [] >>
  first_x_assum drule >>
  rw [] >>
  rw_tac list_ss [GSYM alist_to_ns_cons] >>
  prove_tac [MAP, FST]
QED

Theorem env_rel_lookup[local]:
  !genv env x v env'.
    ALOOKUP env x = SOME v ∧
    env_rel genv (alist_to_ns env) env'
    ⇒
    ?v'.
      v_rel genv v v' ∧
      ALOOKUP env' x = SOME v'
Proof
  induct_on `env'` >>
  simp [] >>
  simp [Once v_rel_cases] >>
  rw [] >>
  rw [] >>
  fs [] >>
  rw [] >>
  Cases_on `env` >>
  TRY (PairCases_on `h`) >>
  fs [alist_to_ns_cons] >>
  rw [] >>
  metis_tac []
QED

Theorem env_rel_append[local]:
  !genv env1 env2 env1' env2'.
    env_rel genv env1 env1' ∧
    env_rel genv env2 env2'
    ⇒
    env_rel genv (nsAppend env1 env2) (env1'++env2')
Proof
  induct_on `env1'` >>
  rw []
  >- (
    `env1 = nsEmpty` by fs [Once v_rel_cases] >>
    rw []) >>
  qpat_x_assum `env_rel _ _ (_::_)` mp_tac >>
  simp [Once v_rel_cases] >>
  rw [] >>
  rw [] >>
  simp [Once v_rel_cases]
QED

Theorem env_rel_one[local]:
  env_rel genv (nsBind a b nsEmpty) xs <=>
  ?v. xs = [(a, v)] /\ v_rel genv b v
Proof
  simp [Once v_rel_cases]
  \\ Cases_on `xs` \\ simp []
  \\ simp [Once v_rel_cases]
  \\ metis_tac []
QED

Theorem env_rel_bind_one = env_rel_append
  |> Q.SPECL [`genv`, `nsBind a b nsEmpty`, `env2`, `[(c, d)]`]
  |> GEN_ALL
  |> SIMP_RULE (srw_ss ()) [env_rel_one]

Theorem env_rel_el[local]:
  !genv env env_i1.
    env_rel genv (alist_to_ns env) env_i1 ⇔
    LENGTH env = LENGTH env_i1 ∧
    !n. n < LENGTH env ⇒
        (FST (EL n env) = FST (EL n env_i1)) ∧
        v_rel genv (SND (EL n env)) (SND (EL n env_i1))
Proof
  induct_on `env` >>
  srw_tac[][v_rel_eqns] >>
  PairCases_on `h` >>
  srw_tac[][v_rel_eqns] >>
  eq_tac >>
  srw_tac[][] >>
  srw_tac[][]
  >- (cases_on `n` >>
      full_simp_tac(srw_ss())[])
  >- (cases_on `n` >>
      full_simp_tac(srw_ss())[])
  >- (cases_on `env_i1` >>
      full_simp_tac(srw_ss())[] >>
      FIRST_ASSUM (qspecl_then [`0`] mp_tac) >>
      SIMP_TAC (srw_ss()) [] >>
      srw_tac[][] >>
      qexists_tac `SND h` >>
      srw_tac[][] >>
      FIRST_X_ASSUM (qspecl_then [`SUC n`] mp_tac) >>
      srw_tac[][])
QED

Theorem lookup_env_rel_bind_locals[local]:
  ∀bindings flat_bindings traces comp_map env locals.
    env_rel genv (alist_to_ns bindings) flat_bindings ∧
    lookup_env_rel (v_rel genv) genv comp_map env locals ∧
    LENGTH traces = LENGTH flat_bindings ⇒
    lookup_env_rel (v_rel genv) genv
      (comp_map with v := bind_locals traces (MAP FST flat_bindings) comp_map.v)
      (env with v := nsAppend (alist_to_ns bindings) env.v)
      (flat_bindings ++ locals)
Proof
  Induct_on `bindings` >>
  Cases_on `flat_bindings` >> Cases_on `traces` >>
  simp [env_rel_LIST_REL, FORALL_PROD, bind_locals_def,
        msBindList_def, alist_to_ns_cons] >>
  rpt strip_tac >>
  rename1 `v_rel genv source_value (SND flat_binding)` >>
  namedCases_on `flat_binding` ["name flat_value"] >>
  rename1 `LENGTH tail_traces = LENGTH tail_bindings` >>
  rename1 `Local head_trace _` >>
  first_x_assum (qspecl_then
    [`tail_bindings`, `tail_traces`, `comp_map`, `env`, `locals`] mp_tac) >>
  simp [env_rel_LIST_REL] >> strip_tac >>
  fs [] >> drule_all lookup_env_rel_bind >>
  disch_then (qspecl_then [`head_trace`, `name`] mp_tac) >>
  simp [lookup_env_rel_def, bind_locals_def, msBindList_def]
QED

Definition subglobals_def:
  subglobals g1 g2 ⇔
    LENGTH g1 ≤ LENGTH g2 ∧
    !n. n < LENGTH g1 ∧ IS_SOME (EL n g1) ⇒ EL n g1 = EL n g2
End

Theorem subglobals_refl[local]:
  !g. subglobals g g
Proof
  rw [subglobals_def]
QED

Theorem subglobals_trans[local]:
  !g1 g2 g3. subglobals g1 g2 ∧ subglobals g2 g3 ⇒ subglobals g1 g3
Proof
  rw [subglobals_def] >>
  res_tac >>
  fs []
QED

Theorem glob_val_rel_weak[local]:
  subglobals g1 g2 ∧ (∀value value'. R1 value value' ⇒ R2 value value') ∧
  glob_val_rel R1 g1 n k v ⇒
  glob_val_rel R2 g2 n k v
Proof
  simp [oneline glob_val_rel_def, subglobals_def] \\ rpt TOP_CASE_TAC \\ rw []
  \\ metis_tac [IS_SOME_DEF, LESS_LESS_EQ_TRANS]
QED

Theorem subglobals_refl_append[local]:
  !g1 g2 g3.
    subglobals (g1 ++ g2) (g1 ++ g3) = subglobals g2 g3 ∧
    (LENGTH g2 = LENGTH g3 ⇒ subglobals (g2 ++ g1) (g3 ++ g1) = subglobals g2 g3)
Proof
  rw [subglobals_def] >>
  eq_tac >>
  rw []
  >- (
    first_x_assum (qspec_then `n + LENGTH (g1:'a option list)` mp_tac) >>
    rw [EL_APPEND_EQN])
  >- (
    first_x_assum (qspec_then `n - LENGTH (g1:'a option list)` mp_tac) >>
    rw [EL_APPEND_EQN] >>
    fs [EL_APPEND_EQN])
  >- (
    first_x_assum (qspec_then `n` mp_tac) >>
    rw [EL_APPEND_EQN])
  >- (
    Cases_on `n < LENGTH g3` >>
    fs [EL_APPEND_EQN] >>
    rfs [] >>
    fs [])
QED

Theorem lookup_env_rel_weak[local]:
  subglobals genv.v genv'.v ∧ genv.c ⊑ genv'.c ∧
  genv.tys ⊑ genv'.tys ∧
  (∀value value'. R1 value value' ⇒ R2 value value') ∧
  lookup_env_rel R1 genv comp_map env locals ⇒
  lookup_env_rel R2 genv' comp_map env locals
Proof
  rw [lookup_env_rel_def] >>
  irule nsAll2_mono >> goal_assum (drule_at Any)
  >- (
    map_every qx_gen_tac [`id`, `value`, `name`] >>
    Cases_on `name` >> rw [lookup_var_rel_def] >>
    metis_tac [glob_val_rel_weak]) >>
  simp [FORALL_PROD] >> metis_tac [SUBMAP_FLOOKUP_EQN]
QED

Theorem v_rel_weakening[local]:
  (!genv v v'.
    v_rel genv v v'
    ⇒
    !genv'. genv.c = genv'.c ∧ genv.tys = genv'.tys ∧
        subglobals genv.v genv'.v ⇒ v_rel genv' v v') ∧
   (!genv env env'.
    env_rel genv env env'
    ⇒
    !genv'. genv.c = genv'.c ∧ genv.tys = genv'.tys ∧
        subglobals genv.v genv'.v ⇒ env_rel genv' env env') ∧
   (!genv comp_map shadowers env.
    global_env_inv genv comp_map shadowers env
    ⇒
    !genv'. genv.c = genv'.c ∧ genv.tys = genv'.tys ∧
        subglobals genv.v genv'.v ⇒ global_env_inv genv' comp_map shadowers env)
Proof
  ho_match_mp_tac v_rel_ind >>
  srw_tac[][v_rel_eqns, subglobals_def] >> fs [LIST_REL_EL_EQN]
  >- (
    simp [Once v_rel_cases] >>
    qexistsl_tac [`comp_map`, `t`, `arg_trace`] >> simp [] >>
    irule lookup_env_rel_weak >> goal_assum (drule_at Any) >>
    simp [subglobals_def])
  >- (
    simp [Once v_rel_cases] >>
    qexistsl_tac [`comp_map`, `t`, `ts`] >> simp [] >>
    irule lookup_env_rel_weak >> goal_assum (drule_at Any) >>
    simp [subglobals_def])
  >- (
    simp [Once v_rel_cases] >>
    qexistsl_tac [`comp_map`, `new_vars`, `t1`, `t2`] >> simp [] >>
    conj_tac
    >- (
      irule lookup_env_rel_weak >> goal_assum (drule_at Any) >>
      simp [subglobals_def]) >>
    metis_tac [IS_SOME_DEF, LESS_LESS_EQ_TRANS])
  >- (
    rw [v_rel_global_eqn] >>
    first_x_assum drule_all >> strip_tac >>
    goal_assum drule >> simp [] >>
    irule glob_val_rel_weak >> goal_assum (drule_at Any) >>
    simp [subglobals_def]
  )
QED

Theorem v_rel_weakening2[local]:
   (!genv v v'.
    v_rel genv v v'
    ⇒
    ∀gc. genv.c ⊑ genv'.c ∧ genv.tys ⊑ genv'.tys ∧ genv.v = genv'.v ⇒
    v_rel genv' v v') ∧
   (!genv env env'.
    env_rel genv env env'
    ⇒
    ∀gc. genv.c ⊑ genv'.c ∧ genv.tys ⊑ genv'.tys ∧ genv.v = genv'.v ⇒
    env_rel genv' env env') ∧
   (!genv comp_map shadowers env.
    global_env_inv genv comp_map shadowers env
    ⇒
    ∀gc. genv.c ⊑ genv'.c ∧ genv.tys ⊑ genv'.tys ∧ genv.v = genv'.v ⇒
    global_env_inv genv' comp_map shadowers env)
Proof
  ho_match_mp_tac v_rel_ind >>
  srw_tac[][v_rel_eqns] >>
  fs [SUBMAP_FLOOKUP_EQN, LIST_REL_EL_EQN]
  >- (
    simp [Once v_rel_cases] >>
    qexistsl_tac [`comp_map`, `t`, `arg_trace`] >> simp [] >>
    irule lookup_env_rel_weak >> goal_assum (drule_at Any) >>
    simp [subglobals_refl, SUBMAP_FLOOKUP_EQN])
  >- (
    simp [Once v_rel_cases] >>
    qexistsl_tac [`comp_map`, `t`, `ts`] >> simp [] >>
    irule lookup_env_rel_weak >> goal_assum (drule_at Any) >>
    simp [subglobals_refl, SUBMAP_FLOOKUP_EQN])
  >- (
    simp [Once v_rel_cases] >>
    qexistsl_tac [`comp_map`, `new_vars`, `t1`, `t2`] >> simp [] >>
    irule lookup_env_rel_weak >> goal_assum (drule_at Any) >>
    simp [subglobals_refl, SUBMAP_FLOOKUP_EQN])
  >- (
    fs [v_rel_global_eqn] >>
    RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV ETA_CONV)) >>
    rw [] >>
    res_tac >>
    fs [] >>
    metis_tac []
  )
QED

Theorem drestrict_lem[local]:
  f1 SUBMAP f2 ⇒ DRESTRICT f2 (COMPL (FDOM f1)) ⊌ f1 = f2
Proof
  rw [FLOOKUP_EXT, FUN_EQ_THM, FLOOKUP_FUNION] >>
  every_case_tac >>
  fs [FLOOKUP_DRESTRICT, SUBMAP_DEF,AllCaseEqs(),FLOOKUP_DEF]
QED

Theorem v_rel_weak:
   !genv v v' genv'.
   v_rel genv v v' ∧
   genv.c ⊑ genv'.c ∧
   genv.tys ⊑ genv'.tys ∧
   subglobals genv.v genv'.v
   ⇒
   v_rel genv' v v'
Proof
  rw [] >>
  FIRST (map drule (CONJUNCTS v_rel_weakening)) >>
  disch_then (qspec_then `genv with v := genv'.v` mp_tac) >>
  rw [] >>
  FIRST (map drule (CONJUNCTS v_rel_weakening2)) >>
  disch_then irule >>
  simp []
QED

Theorem env_rel_weak:
   !genv env env' genv'.
   env_rel genv env env' ∧
   genv.c ⊑ genv'.c ∧
   genv.tys ⊑ genv'.tys ∧
   subglobals genv.v genv'.v
   ⇒
   env_rel genv' env env'
Proof
  rw [] >>
  FIRST (map drule (CONJUNCTS v_rel_weakening)) >>
  disch_then (qspec_then `genv with v := genv'.v` mp_tac) >>
  rw [] >>
  FIRST (map drule (CONJUNCTS v_rel_weakening2)) >>
  disch_then irule >>
  simp []
QED

Theorem global_env_inv_weak:
   !genv comp_map shadowers env genv'.
   global_env_inv genv comp_map shadowers env ∧
   genv.c ⊑ genv'.c ∧
   genv.tys ⊑ genv'.tys ∧
   subglobals genv.v genv'.v
   ⇒
   global_env_inv genv' comp_map shadowers env
Proof
  rw [] >>
  FIRST (map drule (CONJUNCTS v_rel_weakening)) >>
  disch_then (qspec_then `genv with v := genv'.v` mp_tac) >>
  rw [] >>
  FIRST (map drule (CONJUNCTS v_rel_weakening2)) >>
  disch_then irule >>
  simp []
QED

Inductive result_rel:
  (∀genv v v'.
    f genv v v'
    ⇒
    result_rel f genv (Rval v) (Rval v')) ∧
  (∀genv v v'.
    v_rel genv v v'
    ⇒
    result_rel f genv (Rerr (Rraise v)) (Rerr (Rraise v'))) ∧
  (!genv a.
    result_rel f genv (Rerr (Rabort a)) (Rerr (Rabort a)))
End

Theorem result_rel_eqns[local]:
  (!genv v r.
    result_rel f genv (Rval v) r ⇔
      ?v'. f genv v v' ∧ r = Rval v') ∧
   (!genv v r.
    result_rel f genv (Rerr (Rraise v)) r ⇔
      ?v'. v_rel genv v v' ∧ r = Rerr (Rraise v')) ∧
   (!genv v r a.
    result_rel f genv (Rerr (Rabort a)) r ⇔
      r = Rerr (Rabort a))
Proof
  srw_tac[][result_rel_cases] >>
  metis_tac []
QED

Definition exn_error_def[simp]:
  exn_error (Rraise v) = Rraise (Exn v) ∧
  exn_error (Rabort a) = Rabort a
End

Theorem exn_error_11[simp]:
  exn_error e1 = exn_error e2 ⇔ e1 = e2
Proof
  Cases_on ‘e1’ \\ Cases_on ‘e2’ \\ simp []
QED

Theorem exn_error_eq[simp]:
  (exn_error e = Rraise (Exn v) ⇔ e = Rraise v) ∧
  (exn_error e = Rabort a ⇔ e = Rabort a) ∧
  (Rraise (Exn v) = exn_error e ⇔ e = Rraise v) ∧
  (Rabort a = exn_error e ⇔ e = Rabort a)
Proof
  Cases_on ‘e’ \\ simp [] \\ metis_tac []
QED

Theorem exn_result_Rerr[local,simp]:
  exn_result (Rerr e) = Rerr (exn_error e)
Proof
  Cases_on ‘e’ \\ simp []
QED

Theorem exn_result_11[local,simp]:
  exn_result r1 = exn_result r2 ⇔ r1 = r2
Proof
  Cases_on ‘r1’ \\ Cases_on ‘r2’ \\ simp []
QED

Theorem stop_exits_exn_result[local,simp]:
  stop_exits (s, exn_result r) = (s, exn_result r)
Proof
  Cases_on ‘r’ \\ simp [] \\ Cases_on ‘e’ \\ simp []
QED

Theorem exn_result_eq_sym[local,simp]:
  (Rval x = exn_result r ⇔ r = Rval x) ∧
  (Rerr (Rabort a) = exn_result r ⇔ r = Rerr (Rabort a)) ∧
  (Rerr (Rraise (Exn v)) = exn_result r ⇔ r = Rerr (Rraise v))
Proof
  rpt conj_tac \\ CONV_TAC (LAND_CONV (REWR_CONV EQ_SYM_EQ)) \\ simp []
QED

Inductive sv_rel:
  (!genv v v'.
    v_rel genv v v'
    ⇒
    sv_rel genv (Refv v) (Refv v')) ∧
  (!genv w.
    sv_rel genv (W8array w) (W8array w)) ∧
  (!genv vs vs'.
    LIST_REL (v_rel genv) vs vs'
    ⇒
    sv_rel genv (Varray vs) (Varray vs')) ∧
  (!genv m v v'.
    v_rel genv v v'
    ⇒
    sv_rel genv (Thunk m v) (Thunk m v'))
End

Theorem sv_rel_weak[local]:
  !genv sv sv' genv'.
   sv_rel genv sv sv' ∧
   genv.c ⊑ genv'.c ∧
   genv.tys ⊑ genv'.tys ∧
   subglobals genv.v genv'.v
   ⇒
   sv_rel genv' sv sv'
Proof
  srw_tac[][sv_rel_cases] >>
  metis_tac [v_rel_weak, LIST_REL_EL_EQN]
QED

Inductive s_rel:
  (!genv s s'.
    ~ NULL s'.refs ∧
    LIST_REL (sv_rel genv) s.refs (TL s'.refs) ∧
    s.clock = s'.clock ∧
    s.ffi = s'.ffi ∧
    s.ptr_eq_oracle = s'.ptr_eq_oracle
    ⇒
    s_rel genv s s')
End

Inductive env_all_rel:
  (!genv map env (env':flatSem$v flatSem$environment).
    lookup_env_rel (v_rel genv) genv map env env'.v
    ⇒
    env_all_rel genv map env env')
End

Theorem env_all_rel_weak[local]:
  !genv map env env' genv'.
   env_all_rel genv map env env' ∧
   genv.c ⊑ genv'.c ∧
   genv.tys ⊑ genv'.tys ∧
   subglobals genv.v genv'.v
   ⇒
   env_all_rel genv' map env env'
Proof
  rw [env_all_rel_cases] >>
  irule lookup_env_rel_weak >> goal_assum (drule_at Any) >>
  simp [] >> metis_tac [v_rel_weak]
QED

Definition match_result_rel_def:
  (match_result_rel genv env' (Match env) (Match env_i1) =
     ?env''. env = env'' ++ env' ∧ env_rel genv (alist_to_ns env'') env_i1) ∧
   (match_result_rel genv env' No_match No_match = T) ∧
   (match_result_rel genv env' Match_type_error _ = T) ∧
   (match_result_rel genv env' _ _ = F)
End

Theorem match_result_rel_imp:
  match_result_rel genv env m1 m2 ==>
  (m1 = Match_type_error \/ (m1 = No_match /\ m2 = No_match)
    \/ (?env1 env2. m1 = Match env1 /\ m2 = Match env2))
Proof
  Cases_on `m1` \\ Cases_on `m2` \\ simp [match_result_rel_def]
QED

(* semantic functions respect relation *)

Theorem do_cmp_Conv[local]:
  genv_c_ok c ∧
  FLOOKUP c (cn1,LENGTH xs) = SOME stamp1 ∧
  FLOOKUP c (cn2,LENGTH ys) = SOME stamp2 ∧
  LENGTH xs = LENGTH xs' ∧ LENGTH ys = LENGTH ys' ∧
  (stamp1 = stamp2 ⇒ do_cmp_list xs' ys' = do_compare_list xs ys) ⇒
  do_cmp (Conv (SOME cn1) xs') (Conv (SOME cn2) ys') =
  do_compare (Conv (SOME stamp1) xs) (Conv (SOME stamp2) ys)
Proof
  strip_tac >>
  `(ctor_same_type (SOME stamp1) (SOME stamp2) ⇔
    ctor_same_type (SOME cn1) (SOME cn2)) ∧
   (stamp1 = stamp2 ⇔ cn1 = cn2 ∧ LENGTH xs = LENGTH ys)` by (
    irule genv_c_ok_lookup >> qexists_tac `c` >> simp []) >>
  Cases_on `stamp1 = stamp2`
  >- (
    gvs [semanticPrimitivesTheory.do_compare_def, flatSemTheory.do_cmp_def,
         semanticPrimitivesPropsTheory.ctor_same_type_refl]) >>
  reverse (Cases_on `ctor_same_type (SOME stamp1) (SOME stamp2)`)
  >- gvs [semanticPrimitivesTheory.do_compare_def, flatSemTheory.do_cmp_def] >>
  `NULL xs = NULL xs' ∧ NULL ys = NULL ys'` by
    asm_simp_tac bool_ss [NULL_LENGTH] >>
  imp_res_tac genv_c_ok_exn >>
  `genv_c_order_ok c` by fs [genv_c_ok_def] >>
  qpat_x_assum `genv_c_ok c` kall_tac >>
  namedCases_on `cn1` ["tag1 tid1"] >>
  namedCases_on `cn2` ["tag2 tid2"] >>
  namedCases_on `stamp1` ["name1 ty1 pos1", "exn1"] >>
  namedCases_on `stamp2` ["name2 ty2 pos2", "exn2"] >>
  fs [semanticPrimitivesTheory.ctor_same_type_def, same_type_def,
       flatSemTheory.ctor_same_type_def] >>
  simp [semanticPrimitivesTheory.do_compare_def, flatSemTheory.do_cmp_def,
        semanticPrimitivesTheory.ctor_same_type_def, same_type_def,
        flatSemTheory.ctor_same_type_def, compare_stamp_def] >>
  namedCases_on `tid1` ["", "tid"] >> fs [] >>
  `(NULL xs' ⇔ NULL ys') ⇒
   compare_int (&tag1) (&tag2) = compare_int (&pos1) (&pos2) ∧
   (pos1 = pos2 ⇒ name1 = name2 ∧ LENGTH xs' = LENGTH ys')` by (
    qpat_x_assum `genv_c_order_ok c`
      (qspecl_then [`tag1`, `tag2`, `tid`, `LENGTH xs'`, `LENGTH ys'`,
                    `name1`, `name2`, `ty2`, `pos1`, `pos2`] mp_tac o
       REWRITE_RULE [genv_c_order_ok_def]) >>
    asm_simp_tac bool_ss [GSYM NULL_LENGTH]) >>
  Cases_on `xs'` >> Cases_on `ys'` >> fs [] >>
  rpt (IF_CASES_TAC >> fs []) >>
  gvs [compare_int_def, AllCaseEqs()]
QED

Theorem do_compare[local]:
  !genv. genv_c_ok genv.c ⇒
   (!v1 v2 r v1_i1 v2_i1.
    do_compare v1 v2 = r ∧
    v_rel genv v1 v1_i1 ∧ v_rel genv v2 v2_i1 ⇒
    do_cmp v1_i1 v2_i1 = r) ∧
   (!vs1 vs2 r vs1_i1 vs2_i1.
    do_compare_list vs1 vs2 = r ∧
    LIST_REL (v_rel genv) vs1 vs1_i1 ∧
    LIST_REL (v_rel genv) vs2 vs2_i1 ⇒
    do_cmp_list vs1_i1 vs2_i1 = r)
Proof
  ntac 2 strip_tac >>
  ho_match_mp_tac semanticPrimitivesTheory.do_compare_ind >>
  rpt strip_tac >> fs [v_rel_more_eqns] >> rveq
  >~ [`do_cmp (Conv (SOME _) _) (Conv (SOME _) _)`] >- (
    qmatch_goalsub_rename_tac
      `do_compare (Conv _ left_source_fields) (Conv _ right_source_fields)` >>
    irule do_cmp_Conv >> imp_res_tac LIST_REL_LENGTH >> simp [] >>
    conj_tac
    >- (qexists_tac `genv.c` >> fs []) >>
    strip_tac >> gvs [semanticPrimitivesPropsTheory.ctor_same_type_refl] >>
    fs [genv_c_ok_def] >> res_tac >> fs []) >>
  imp_res_tac LIST_REL_LENGTH >>
  fs [semanticPrimitivesTheory.do_compare_def, flatSemTheory.do_cmp_def,
      semanticPrimitivesTheory.ctor_same_type_def, ctor_same_type_OPTREL,
      OPTREL_def] >>
  fs [flatSemTheory.ctor_same_type_def] >>
  qmatch_goalsub_rename_tac `do_compare left_head right_head` >>
  Cases_on `do_compare left_head right_head` >> fs [AllCaseEqs()] >>
  qmatch_asmsub_rename_tac `do_compare left_head right_head = Cmp_val head_result` >>
  Cases_on `head_result = 0` >> fs [] >> res_tac >> fs []
QED

Theorem do_eq[local]:
  !genv. genv_c_ok genv.c ⇒
   (!v1 v2 r v1_i1 v2_i1.
    do_eq v1 v2 = r ∧
    v_rel genv v1 v1_i1 ∧ v_rel genv v2 v2_i1 ⇒
    (case do_cmp v1_i1 v2_i1 of
       Cmp_val n => Eq_val (n = 0)
     | Cmp_type_error => Eq_type_error) = r) ∧
   (!vs1 vs2 r vs1_i1 vs2_i1.
    do_eq_list vs1 vs2 = r ∧
    LIST_REL (v_rel genv) vs1 vs1_i1 ∧
    LIST_REL (v_rel genv) vs2 vs2_i1 ⇒
    (case do_cmp_list vs1_i1 vs2_i1 of
       Cmp_val n => Eq_val (n = 0)
     | Cmp_type_error => Eq_type_error) = r)
Proof
  gen_tac >> strip_tac >> conj_tac >> rpt strip_tac >>
  fs [GSYM (CONJUNCT1 semanticPrimitivesTheory.do_compare_eq),
      GSYM (CONJUNCT2 semanticPrimitivesTheory.do_compare_eq), AllCaseEqs()] >>
  imp_res_tac do_compare >> fs [SF SFY_ss]
QED

Theorem genv_lookup_nil:
  genv_c_ok genv_c ==>
  (FLOOKUP genv_c cn = SOME (TypeStamp «[]» list_type_num 0)
  <=> cn = ((nil_tag, SOME list_id), 0))
Proof
  Cases_on `cn`
  \\ simp [genv_c_ok_def, has_lists_def]
  \\ metis_tac []
QED

Theorem genv_lookup_cons:
  genv_c_ok genv_c ==>
  (FLOOKUP genv_c cn = SOME (TypeStamp «::» list_type_num 1)
  <=> cn = ((cons_tag, SOME list_id), 2))
Proof
  Cases_on `cn`
  \\ simp [genv_c_ok_def, has_lists_def]
  \\ metis_tac []
QED

Theorem v_to_char_list[local]:
  !genv. genv_c_ok genv.c ⇒
   !v1 v2 vs1.
    v_rel genv v1 v2 ∧
    v_to_char_list v1 = SOME vs1
    ⇒
    v_to_char_list v2 = SOME vs1
Proof
  ntac 2 strip_tac >>
  ho_match_mp_tac semanticPrimitivesTheory.v_to_char_list_ind >>
  srw_tac[][semanticPrimitivesTheory.v_to_char_list_def] >>
  every_case_tac >>
  full_simp_tac(srw_ss())[v_rel_more_eqns, flatSemTheory.v_to_char_list_def] >>
  imp_res_tac genv_lookup_nil >>
  imp_res_tac genv_lookup_cons >>
  fs [] >>
  rw [flatSemTheory.v_to_char_list_def]
QED

Theorem v_to_list[local]:
  !genv. genv_c_ok genv.c ⇒
   !v1 v2 vs1.
    v_rel genv v1 v2 ∧
    v_to_list v1 = SOME vs1
    ⇒
    ?vs2.
      v_to_list v2 = SOME vs2 ∧
      LIST_REL (v_rel genv) vs1 vs2
Proof
  ntac 2 strip_tac >>
  ho_match_mp_tac semanticPrimitivesTheory.v_to_list_ind >>
  srw_tac[][semanticPrimitivesTheory.v_to_list_def] >>
  every_case_tac >>
  full_simp_tac(srw_ss())[v_rel_eqns, flatSemTheory.v_to_list_def] >>
  srw_tac[][] >>
    imp_res_tac genv_lookup_nil >>
  imp_res_tac genv_lookup_cons >>
  fs [] >>
  rw [flatSemTheory.v_to_list_def] >>
  res_tac >>
  fs []
QED

Theorem vs_to_string[local]:
  ∀v1 v2 s.
    LIST_REL (v_rel genv) v1 v2 ⇒
    vs_to_string v1 = SOME s ⇒
    vs_to_string v2 = SOME s
Proof
  ho_match_mp_tac semanticPrimitivesTheory.vs_to_string_ind
  \\ rw[semanticPrimitivesTheory.vs_to_string_def,vs_to_string_def]
  \\ fs[v_rel_eqns]
  \\ pop_assum mp_tac
  \\ TOP_CASE_TAC \\ strip_tac \\ rveq \\ fs[]
  \\ rw[vs_to_string_def]
QED

Theorem v_rel_lems[local]:
  !genv. genv_c_ok genv.c ⇒
    (!b. v_rel genv (Boolv b) (Boolv b)) ∧
    v_rel genv div_exn_v div_exn_v ∧
    v_rel genv chr_exn_v chr_exn_v ∧
    v_rel genv bind_exn_v bind_exn_v ∧
    v_rel genv sub_exn_v subscript_exn_v
Proof
  rw [semanticPrimitivesTheory.div_exn_v_def, flatSemTheory.div_exn_v_def,
      semanticPrimitivesTheory.chr_exn_v_def, flatSemTheory.chr_exn_v_def,
      semanticPrimitivesTheory.bind_exn_v_def, flatSemTheory.bind_exn_v_def,
      semanticPrimitivesTheory.sub_exn_v_def, flatSemTheory.subscript_exn_v_def,
      v_rel_eqns, genv_c_ok_def, has_exns_def, has_bools_def,
      semanticPrimitivesTheory.Boolv_def, flatSemTheory.Boolv_def] >>
  every_case_tac >>
  simp [v_rel_eqns]
QED

Theorem list_to_v_v_rel:
   !xs ys.
     has_lists genv.c ∧ LIST_REL (v_rel genv) xs ys ⇒
       v_rel genv (list_to_v xs) (list_to_v ys)
Proof
  Induct >>
  rw [] >>
  fs [LIST_REL_EL_EQN, flatSemTheory.list_to_v_def, has_lists_def,
      v_rel_eqns, semanticPrimitivesTheory.list_to_v_def]
QED

Theorem LIST_REL_IMP_EL2: (* TODO: move *)
  !P xs ys. LIST_REL P xs ys ==> !i. i < LENGTH ys ==> P (EL i xs) (EL i ys)
Proof
  Induct_on `xs` \\ fs [PULL_EXISTS] \\ rw [] \\ Cases_on `i` \\ fs []
QED

Theorem LIST_REL_IMP_EL: (* TODO: move *)
  !P xs ys. LIST_REL P xs ys ==> !i. i < LENGTH xs ==> P (EL i xs) (EL i ys)
Proof
  Induct_on `xs` \\ fs [PULL_EXISTS] \\ rw [] \\ Cases_on `i` \\ fs []
QED

Theorem NOT_NULL_EQ[local]:
  (~ NULL xs) = (?y ys. xs = CONS y ys)
Proof
  Cases_on `xs` \\ simp []
QED

Theorem v_rel_check_type:
  v_rel genv v1 w1 ∧ genv_c_ok genv.c ∧ check_type ty v1 ⇒ check_type ty w1
Proof
  Cases_on ‘ty’ using prim_type_cases
  \\ rw [] \\ gvs [semanticPrimitivesTheory.check_type_def]
  \\ gvs [v_rel_eqns,semanticPrimitivesTheory.Boolv_def]
  \\ rw [] \\ gvs [flatSemTheory.check_type_def,Boolv_def]
  \\ gvs [genv_c_ok_def,has_bools_def] \\ res_tac \\ fs []
QED

Theorem do_test_lemma[local]:
  do_test test ty v1 v2 = Eq_val b ∧
  genv_c_ok genv.c ∧
  v_rel genv v1 w1 ∧ v_rel genv v2 w2 ⇒
  do_test test ty w1 w2 = Eq_val b
Proof
  strip_tac
  \\ gvs [oneline semanticPrimitivesTheory.do_test_def, AllCaseEqs()]
  \\ gvs [oneline flatSemTheory.do_test_def, AllCaseEqs()]
  >-
   (gvs [semanticPrimitivesTheory.check_type_def]
    \\ fs [Once v_rel_cases] \\ gvs []
    \\ fs [the_Litv_Float64_def]
    \\ fs [semanticPrimitivesTheory.the_Litv_Float64_def]
    \\ gvs [check_type_def])
  >- (
    drule_all (cj 1 do_eq) >> simp [AllCaseEqs()] >>
    imp_res_tac v_rel_check_type >> fs [])
  >-
   (gvs [oneline semanticPrimitivesTheory.dest_Litv_def, AllCaseEqs()]
    \\ gvs [oneline flatSemTheory.dest_Litv_def, AllCaseEqs()] \\ gvs [v_rel_eqns])
  \\ gvs [semanticPrimitivesTheory.dest_Litv_def |> oneline, AllCaseEqs()]
  \\ fs [Once v_rel_cases] \\ gvs [dest_Litv_def]
QED


Theorem check_type_IMP_v_rel:
  check_type ty v ∧ genv_c_ok genv.c ⇒ v_rel genv v (v_to_flat v)
Proof
  Cases_on ‘ty’ using prim_type_cases
  \\ gvs [semanticPrimitivesTheory.check_type_def]
  \\ rw [] \\ gvs [v_to_flat_def]
  \\ EVAL_TAC \\ simp [Once v_rel_cases]
  \\ gvs [genv_c_ok_def,has_bools_def,EVAL “true_tag”,EVAL “false_tag”,EVAL “bool_id”]
  \\ EVAL_TAC
QED

Theorem check_type_v_rel_flat_to_v:
  check_type ty v ∧ v_rel genv v y ∧ genv_c_ok genv.c ⇒ flat_to_v y = v
Proof
  Cases_on ‘ty’ using prim_type_cases
  \\ gvs [semanticPrimitivesTheory.check_type_def] \\ rw []
  \\ fs [Once v_rel_cases,flat_to_v_def]
  \\ gvs [Boolv_def,semanticPrimitivesTheory.Boolv_def]
  \\ gvs [genv_c_ok_def,has_bools_def,EVAL “true_tag”,EVAL “false_tag”,EVAL “bool_id”]
  \\ rw [] \\ gvs [semanticPrimitivesTheory.ctor_same_type_def,FORALL_PROD]
  \\ Cases_on ‘cn'’ \\ gvs [] \\ res_tac
QED

Theorem check_type_v_rel_MAP_flat_to_v:
  ∀v y.
    EVERY (check_type ty) v ∧ LIST_REL (v_rel genv) v y ∧ genv_c_ok genv.c ⇒
    MAP flat_to_v y = v
Proof
  Induct \\ gvs [PULL_EXISTS] \\ rpt strip_tac
  \\ drule_all check_type_v_rel_flat_to_v \\ fs []
QED

Theorem do_arith_INL[local]:
  EVERY (check_type ty) vs ∧ genv_c_ok genv.c ∧
  LIST_REL (v_rel genv) vs vs_i1 ∧
  do_arith a ty vs = SOME (INL exn) ⇒
  exn = div_exn_v ∧
  EVERY (check_type ty) (MAP flat_to_v vs_i1) ∧
  ∃e. do_arith a ty (MAP flat_to_v vs_i1) = SOME (INL e)
Proof
  strip_tac
  \\ drule_all check_type_v_rel_MAP_flat_to_v
  \\ strip_tac \\ fs []
  \\ gvs [oneline do_arith_def,AllCaseEqs()]
QED

Theorem do_arith_INR[local]:
  EVERY (check_type ty) vs ∧ genv_c_ok genv.c ∧
  LIST_REL (v_rel genv) vs vs_i1 ∧
  do_arith a ty vs = SOME (INR r) ⇒
  EVERY (check_type ty) (MAP flat_to_v vs_i1) ∧
  ∃r'. do_arith a ty (MAP flat_to_v vs_i1) = SOME (INR r') ∧
       v_rel genv r (v_to_flat r')
Proof
  strip_tac
  \\ drule_all check_type_v_rel_MAP_flat_to_v
  \\ strip_tac \\ fs []
  \\ drule_all do_arith_check_type
  \\ rpt strip_tac
  \\ drule_all check_type_IMP_v_rel
  \\ simp []
QED

Theorem do_conversion_INL[local]:
  check_type ty1 v ∧ genv_c_ok genv.c ∧
  v_rel genv v v_i1 ∧
  do_conversion v ty1 ty2 = SOME (INL exn) ⇒
  exn = chr_exn_v ∧
  check_type ty1 (flat_to_v v_i1) ∧
  ∃e. do_conversion (flat_to_v v_i1) ty1 ty2 = SOME (INL e)
Proof
  strip_tac
  \\ drule_all check_type_v_rel_flat_to_v
  \\ strip_tac \\ fs []
  \\ gvs [oneline do_conversion_def,AllCaseEqs()]
QED

Theorem do_conversion_INR[local]:
  check_type ty1 v ∧ genv_c_ok genv.c ∧
  v_rel genv v v_i1 ∧
  do_conversion v ty1 ty2 = SOME (INR r) ⇒
  check_type ty1 (flat_to_v v_i1) ∧
  ∃r'. do_conversion (flat_to_v v_i1) ty1 ty2 = SOME (INR r') ∧
       v_rel genv r (v_to_flat r')
Proof
  strip_tac
  \\ drule_all check_type_v_rel_flat_to_v
  \\ strip_tac \\ fs []
  \\ drule_all do_conversion_check_type
  \\ rpt strip_tac
  \\ drule_all check_type_IMP_v_rel
  \\ simp []
QED

val s_i1 = ``s_i1 : ('f_orac_st, 'ffi) flatSem$state``;
val s1_i1 = mk_var ("s1_i1", type_of s_i1);

Theorem v_rel_Bool_eqn:
  genv_c_ok genv.c ==> (v_rel genv (Boolv b) v <=> (v = Boolv b))
Proof
  rw [v_rel_eqns, Boolv_def, semanticPrimitivesTheory.Boolv_def, genv_c_ok_def,
    has_bools_def, PULL_EXISTS]
  \\ EQ_TAC \\ fs []
  \\ rw []
  \\ metis_tac []
QED

Theorem index_witness_length_rel[local]:
  !genv refs refs' v v' n.
    genv_c_ok genv.c /\ ~NULL refs' /\
    LIST_REL (sv_rel genv) refs (TL refs') /\
    v_rel genv v v' /\
    semanticPrimitives$index_witness_length refs v = SOME n
    ==>
    flatSem$index_witness_length refs' v' = SOME n
Proof
  rpt strip_tac
  \\ Cases_on `v`
  \\ gvs [semanticPrimitivesTheory.index_witness_length_def,
          flatSemTheory.index_witness_length_def, v_rel_eqns]
  \\ imp_res_tac LIST_REL_LENGTH
  \\ gvs []
  >~ [`flatSem$index_witness_length _ (flatSem$Litv _)`] >- (
    qmatch_goalsub_rename_tac `flatSem$Litv literal`
    \\ Cases_on `literal`
    \\ gvs [semanticPrimitivesTheory.index_witness_length_def,
            flatSemTheory.index_witness_length_def])
  \\ Cases_on `refs'`
  \\ gvs [store_lookup_def, LIST_REL_EL_EQN,
          REWRITE_RULE [ADD1] EL, ADD1]
  \\ rename1 `if ptr < LENGTH target_refs then SOME _ else NONE`
  \\ Cases_on `ptr < LENGTH target_refs`
  \\ gvs [sv_rel_cases, LIST_REL_LENGTH]
  \\ qpat_x_assum `!k. k < LENGTH target_refs ==> _`
       (qspec_then `ptr` assume_tac)
  \\ imp_res_tac LIST_REL_LENGTH
  \\ gvs [LIST_REL_EL_EQN]
QED

Theorem unsafe_index_bound_rel[local]:
  genv_c_ok genv.c /\ ~NULL refs' /\
  LIST_REL (sv_rel genv) refs (TL refs') /\
  LIST_REL (v_rel genv) witnesses witnesses' /\
  semanticPrimitives$unsafe_index_bound refs witnesses = SOME bound
  ==>
  backendProps$unsafe_index_bound
    (flatSem$index_witness_length refs') witnesses' = SOME bound
Proof
  rpt strip_tac
  \\ namedCases_on `witnesses` ["", "witness remaining_witnesses"]
  \\ gvs [semanticPrimitivesTheory.unsafe_index_bound_def,
          backendPropsTheory.unsafe_index_bound_def]
  \\ Cases_on `remaining_witnesses`
  \\ gvs [semanticPrimitivesTheory.unsafe_index_bound_def,
          backendPropsTheory.unsafe_index_bound_def]
  \\ drule_all index_witness_length_rel
  \\ simp []
QED

Theorem unsafe_index_bound_rel_cons[local]:
  genv_c_ok genv.c /\
  LIST_REL (sv_rel genv) refs target_refs /\
  LIST_REL (v_rel genv) witnesses witnesses' /\
  semanticPrimitives$unsafe_index_bound refs witnesses = SOME bound
  ==>
  backendProps$unsafe_index_bound
    (flatSem$index_witness_length (head::target_refs)) witnesses' = SOME bound
Proof
  rpt strip_tac
  \\ irule unsafe_index_bound_rel
  \\ simp []
  \\ metis_tac []
QED

Theorem do_app[local]:
  ∀genv s1 s2 op vs r ^s1_i1 vs_i1.
    do_app s1 op vs = SOME (s2, r) ∧
    LIST_REL (sv_rel genv) (FST s1) (TL s1_i1.refs) ∧
    ~ NULL s1_i1.refs ∧
    LIST_REL (v_rel genv) vs vs_i1 ∧
    SND s1 = s1_i1.ffi ∧
    genv_c_ok genv.c ∧
    op ≠ AallocEmpty ∧
    op ≠ Env_id
    ⇒
     ∃r_i1 s2_i1.
       LIST_REL (sv_rel genv) (FST s2) (TL s2_i1.refs) ∧
       ~ NULL s2_i1.refs ∧
       SND s2 = s2_i1.ffi ∧
       s1_i1.globals = s2_i1.globals ∧
       TAKE 1 s1_i1.refs = TAKE 1 s2_i1.refs ∧
       result_rel v_rel genv r r_i1 ∧
       do_app s1_i1 (astOp_to_flatOp op) vs_i1 = SOME (s2_i1, r_i1)
Proof
  rpt gen_tac >>
  namedCases_on `s1` ["source_refs source_ffi"] >>
  namedCases_on `s1_i1.refs` ["", "reserved_ref target_refs"] >> simp [] >>
  Cases_on `s1_i1` >>
  Cases_on `op = ConfigGC` >-
     (simp [astOp_to_flatOp_def] >>
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, Unitv_def]) >>
  pop_assum mp_tac >>
  Cases_on `op` >>
  simp [astOp_to_flatOp_def]
  >~ [‘Aw8ScanEq’] >- (
    rw [semanticPrimitivesPropsTheory.do_app_cases,flatSemTheory.do_app_def]
    \\ gvs [v_rel_eqns,result_rel_cases,v_rel_lems]
    \\ gvs [store_lookup_def,AllCaseEqs(),ADD1,REWRITE_RULE [ADD1] EL]
    \\ gvs [LIST_REL_EL_EQN,sv_rel_cases]
    \\ res_tac \\ gvs []
    \\ fs [v_rel_lems]
  )
  >~ [‘Aw8ScanNeq’] >- (
    rw [semanticPrimitivesPropsTheory.do_app_cases,flatSemTheory.do_app_def]
    \\ gvs [v_rel_eqns,result_rel_cases,v_rel_lems]
    \\ gvs [store_lookup_def,AllCaseEqs(),ADD1,REWRITE_RULE [ADD1] EL]
    \\ gvs [LIST_REL_EL_EQN,sv_rel_cases]
    \\ res_tac \\ gvs []
    \\ fs [v_rel_lems]
  )
  >~ [‘StrScanEq’] >- (
    rw [semanticPrimitivesPropsTheory.do_app_cases,flatSemTheory.do_app_def]
    \\ gvs [v_rel_eqns,result_rel_cases,v_rel_lems])
  >~ [‘StrScanNeq’] >- (
    rw [semanticPrimitivesPropsTheory.do_app_cases,flatSemTheory.do_app_def]
    \\ gvs [v_rel_eqns,result_rel_cases,v_rel_lems])
  >~ [`PolyCompare`] >- (
    rw [semanticPrimitivesPropsTheory.do_app_cases] >>
    gvs [v_rel_eqns, result_rel_cases, v_rel_lems] >>
    drule_all (cj 1 do_compare) >> strip_tac >>
    gvs [flatSemTheory.do_app_def])
  >~ [`Equality`] >- (
    rw [semanticPrimitivesPropsTheory.do_app_cases] >>
    gvs [v_rel_eqns, result_rel_cases] >>
    drule_all (cj 1 do_eq) >> strip_tac >>
    gvs [AllCaseEqs(), flatSemTheory.do_app_def, v_rel_lems])
  >~ [‘PtrEq’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases])
  >~ [‘Arith a ty’] >- (
      gvs [oneline semanticPrimitivesTheory.do_app_def,AllCaseEqs()]
      \\ gvs [oneline flatSemTheory.do_app_def,AllCaseEqs()]
      \\ reverse (rw []) \\ fs []
      \\ simp [result_rel_cases,PULL_EXISTS]
      >- (drule_all do_arith_INR \\ strip_tac \\ simp [])
      \\ drule_all do_arith_INL \\ strip_tac \\ gvs []
      \\ EVAL_TAC
      \\ simp [Once v_rel_cases]
      \\ gvs [genv_c_ok_def,has_exns_def,EVAL “div_tag”]
      \\ EVAL_TAC)
  >~ [‘UnsafeIndexArith a’] >- (
    rpt strip_tac
    \\ gvs [oneline semanticPrimitivesTheory.do_app_def,
            oneline flatSemTheory.do_app_def, AllCaseEqs()]
    \\ gvs [do_unsafe_index_arith_def, AllCaseEqs(), v_rel_eqns]
    \\ qmatch_asmsub_rename_tac
         `semanticPrimitives$unsafe_index_bound source_refs source_witnesses = SOME witness_bound`
    \\ qmatch_asmsub_rename_tac
         `LIST_REL (v_rel genv) source_witnesses target_witnesses`
    \\ `backendProps$unsafe_index_bound
         (flatSem$index_witness_length (reserved_ref::target_refs)) target_witnesses = SOME witness_bound` by (
      irule unsafe_index_bound_rel_cons \\ simp [] \\ metis_tac [])
    >~ [`do_arith _ IntT _ = SOME (INL _)`] >- (
      gvs [semanticPrimitivesTheory.do_arith_def, AllCaseEqs(),
           result_rel_cases, div_exn_v_def, v_rel_eqns]
      \\ gvs [genv_c_ok_def, has_exns_def, EVAL ``div_tag``]
      \\ EVAL_TAC
      \\ simp [Once v_rel_cases, semanticPrimitivesTheory.div_stamp_def])
    \\ gvs [result_rel_cases, v_rel_eqns])
  >~ [‘UnsafeIndexTest test’] >- (
    rpt strip_tac
    \\ gvs [oneline semanticPrimitivesTheory.do_app_def,
            oneline flatSemTheory.do_app_def, AllCaseEqs()]
    \\ gvs [do_unsafe_index_test_def, AllCaseEqs(), v_rel_eqns]
    \\ qmatch_asmsub_rename_tac
         `semanticPrimitives$unsafe_index_bound source_refs source_witnesses = SOME witness_bound`
    \\ qmatch_asmsub_rename_tac
         `LIST_REL (v_rel genv) source_witnesses target_witnesses`
    \\ `backendProps$unsafe_index_bound
          (flatSem$index_witness_length (reserved_ref::target_refs)) target_witnesses = SOME witness_bound`
         by (irule unsafe_index_bound_rel_cons \\ simp [] \\ metis_tac [])
    \\ gvs [result_rel_cases, v_rel_Bool_eqn])
  >~ [‘FromTo ty1 ty2’] >- (
      gvs [oneline semanticPrimitivesTheory.do_app_def,AllCaseEqs()]
      \\ gvs [oneline flatSemTheory.do_app_def,AllCaseEqs()]
      \\ reverse (rw []) \\ fs []
      \\ simp [result_rel_cases,PULL_EXISTS]
      >- (drule_all do_conversion_INR \\ strip_tac \\ simp [])
      \\ drule_all do_conversion_INL \\ strip_tac \\ gvs []
      \\ imp_res_tac v_rel_lems \\ gvs [])
  >~ [‘Test test ty’] >- (
      gvs [oneline semanticPrimitivesTheory.do_app_def,AllCaseEqs()]
      \\ gvs [oneline flatSemTheory.do_app_def,AllCaseEqs()]
      \\ rw [PULL_EXISTS] \\ gvs []
      \\ drule_all do_test_lemma \\ fs []
      \\ full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems])
  >~ [‘Opapp’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems])
  >~ [‘Opassign’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      full_simp_tac(srw_ss())[store_assign_def,store_v_same_type_def, Unitv_def] >>
      every_case_tac >> full_simp_tac(srw_ss())[GSYM ADD1, LUPDATE_def] >-
      metis_tac [EVERY2_LUPDATE_same, sv_rel_rules] >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN,sv_rel_cases] >>
      srw_tac[][] >> rev_full_simp_tac(srw_ss())[] >> res_tac >> full_simp_tac(srw_ss())[])
  >~ [‘Opref’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      full_simp_tac(srw_ss())[store_alloc_def] >>
      srw_tac[][sv_rel_cases] >>
      full_simp_tac(srw_ss())[ADD1] >>
      metis_tac [LIST_REL_LENGTH])
  >~ [‘Opderef’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      full_simp_tac(srw_ss())[store_lookup_def, ADD1] >>
      full_simp_tac(srw_ss())[] >>
      imp_res_tac LIST_REL_LENGTH >>
      every_case_tac >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN, sv_rel_cases, REWRITE_RULE [ADD1] EL] >>
      res_tac >>
      srw_tac[][] >>
      full_simp_tac(srw_ss())[] >>
      srw_tac[][])
  >~ [‘Aw8alloc’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      full_simp_tac(srw_ss())[store_alloc_def] >>
      full_simp_tac(srw_ss())[store_lookup_def, ADD1, REWRITE_RULE [ADD1] EL] >>
      srw_tac[][sv_rel_cases, PULL_EXISTS, ADD1] >>
      metis_tac [LIST_REL_LENGTH, v_rel_lems])
  >~ [‘Aw8sub’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      full_simp_tac(srw_ss())[store_lookup_def] >>
      full_simp_tac(srw_ss())[ADD1, REWRITE_RULE [ADD1] EL] >>
      imp_res_tac LIST_REL_LENGTH >>
      every_case_tac >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN, sv_rel_cases] >>
      res_tac >>
      srw_tac[][] >>
      full_simp_tac(srw_ss())[] >>
      srw_tac[][markerTheory.Abbrev_def, v_rel_lems])
  >~ [‘Aw8length’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      full_simp_tac(srw_ss())[store_lookup_def] >>
      full_simp_tac(srw_ss())[ADD1, REWRITE_RULE [ADD1] EL] >>
      imp_res_tac LIST_REL_LENGTH >>
      srw_tac[][] >>
      every_case_tac >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN, sv_rel_cases] >>
      res_tac >>
      srw_tac[][] >>
      full_simp_tac(srw_ss())[] >>
      srw_tac[][markerTheory.Abbrev_def])
  >~ [‘Aw8update’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      full_simp_tac(srw_ss())[store_lookup_def, store_assign_def, store_v_same_type_def] >>
      full_simp_tac(srw_ss())[ADD1, REWRITE_RULE [ADD1] EL, REWRITE_RULE [ADD1] LUPDATE_def] >>
      imp_res_tac LIST_REL_LENGTH >>
      srw_tac[][Unitv_def] >>
      every_case_tac >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN, sv_rel_cases] >>
      res_tac >>
      srw_tac[][] >>
      fsrw_tac[][] >>
      srw_tac[][markerTheory.Abbrev_def, EL_LUPDATE] >>
      srw_tac[][v_rel_lems])
  >~ [‘Aw8subBit’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      full_simp_tac(srw_ss())[store_lookup_def] >>
      full_simp_tac(srw_ss())[ADD1, REWRITE_RULE [ADD1] EL] >>
      imp_res_tac LIST_REL_LENGTH >>
      every_case_tac >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN, sv_rel_cases] >>
      res_tac >>
      srw_tac[][] >>
      full_simp_tac(srw_ss())[] >>
      srw_tac[][markerTheory.Abbrev_def, v_rel_lems] >>
      intLib.ARITH_TAC)
  >~ [‘Aw8updateBit’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      gvs [v_rel_Bool_eqn] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      full_simp_tac(srw_ss())[store_lookup_def, store_assign_def, store_v_same_type_def] >>
      full_simp_tac(srw_ss())[ADD1, REWRITE_RULE [ADD1] EL, REWRITE_RULE [ADD1] LUPDATE_def] >>
      imp_res_tac LIST_REL_LENGTH >>
      srw_tac[][Unitv_def] >>
      every_case_tac >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN, sv_rel_cases] >>
      res_tac >>
      srw_tac[][] >>
      fsrw_tac[][] >>
      srw_tac[][markerTheory.Abbrev_def, EL_LUPDATE] >>
      srw_tac[][v_rel_lems] >>
      fs [flatSemTheory.Boolv_def, backend_commonTheory.true_tag_def,
      backend_commonTheory.false_tag_def])
  >~ [`CopyVecVec`] >- (
    rw [semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def]
    \\ fs [v_rel_eqns, result_rel_cases, v_rel_lems]
    \\ rename1 `LIST_REL (v_rel genv) copy_source copy_target`
    \\ qmatch_asmsub_rename_tac
         `copy_array (copy_source,copy_offset) copy_length NONE`
    \\ `OPTREL (LIST_REL (v_rel genv))
          (copy_array (copy_source,copy_offset) copy_length NONE)
          (copy_array (copy_target,copy_offset) copy_length NONE)` by (
      irule semanticPrimitivesPropsTheory.LIST_REL_copy_array
      \\ simp [OPTREL_def])
    \\ gvs [OPTREL_def, v_rel_lems, v_rel_eqns])
  >~ [`CopyVecArr`] >- (
    rw [semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def]
    \\ fs [v_rel_eqns, result_rel_cases, PULL_EXISTS,
            store_lookup_def, EXISTS_PROD, store_assign_def, Unitv_def]
    \\ fs [REWRITE_RULE [ADD1] EL, ADD1]
    \\ imp_res_tac LIST_REL_LENGTH
    \\ rw []
    \\ imp_res_tac LIST_REL_EL_EQN
    \\ rfs [sv_rel_cases, v_rel_lems, v_rel_eqns, ADD1]
    \\ qmatch_asmsub_rename_tac
         `copy_array (copy_source,copy_offset) copy_length
           (SOME (copy_destination,copy_destination_offset))`
    \\ rename1 `LIST_REL (v_rel genv) copy_source copy_target_source`
    \\ rename1 `LIST_REL (v_rel genv) copy_destination copy_target_destination`
    \\ `OPTREL (LIST_REL (v_rel genv))
          (copy_array (copy_source,copy_offset) copy_length
            (SOME (copy_destination,copy_destination_offset)))
          (copy_array (copy_target_source,copy_offset) copy_length
            (SOME (copy_target_destination,copy_destination_offset)))` by (
      irule semanticPrimitivesPropsTheory.LIST_REL_copy_array
      \\ simp [OPTREL_def])
    \\ gvs [OPTREL_def, v_rel_lems, v_rel_eqns, store_v_same_type_def,
             REWRITE_RULE [ADD1] LUPDATE_def]
    \\ match_mp_tac EVERY2_LUPDATE_same
    \\ simp [sv_rel_cases])
  >~ [`CopyArrVec`] >- (
    rw [semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def]
    \\ fs [v_rel_eqns, result_rel_cases, PULL_EXISTS,
            store_lookup_def, EXISTS_PROD]
    \\ fs [REWRITE_RULE [ADD1] EL, ADD1]
    \\ imp_res_tac LIST_REL_LENGTH
    \\ rw []
    \\ imp_res_tac LIST_REL_EL_EQN
    \\ rfs [sv_rel_cases, v_rel_lems, v_rel_eqns, ADD1]
    \\ rename1 `LIST_REL (v_rel genv) copy_source copy_target`
    \\ qmatch_asmsub_rename_tac
         `copy_array (copy_source,copy_offset) copy_length NONE`
    \\ `OPTREL (LIST_REL (v_rel genv))
          (copy_array (copy_source,copy_offset) copy_length NONE)
          (copy_array (copy_target,copy_offset) copy_length NONE)` by (
      irule semanticPrimitivesPropsTheory.LIST_REL_copy_array
      \\ simp [OPTREL_def])
    \\ gvs [OPTREL_def, v_rel_lems, v_rel_eqns])
  >~ [`CopyArrArr`] >- (
    rw [semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def]
    \\ fs [v_rel_eqns, result_rel_cases, PULL_EXISTS,
            store_lookup_def, EXISTS_PROD, store_assign_def, Unitv_def]
    \\ fs [REWRITE_RULE [ADD1] EL, ADD1]
    \\ imp_res_tac LIST_REL_LENGTH
    \\ rw []
    \\ imp_res_tac LIST_REL_EL_EQN
    \\ rfs [sv_rel_cases, v_rel_lems, v_rel_eqns, ADD1]
    \\ qmatch_asmsub_rename_tac
         `copy_array (copy_source,copy_offset) copy_length
           (SOME (copy_destination,copy_destination_offset))`
    \\ rename1 `LIST_REL (v_rel genv) copy_source copy_target_source`
    \\ rename1 `LIST_REL (v_rel genv) copy_destination copy_target_destination`
    \\ `OPTREL (LIST_REL (v_rel genv))
          (copy_array (copy_source,copy_offset) copy_length
            (SOME (copy_destination,copy_destination_offset)))
          (copy_array (copy_target_source,copy_offset) copy_length
            (SOME (copy_target_destination,copy_destination_offset)))` by (
      irule semanticPrimitivesPropsTheory.LIST_REL_copy_array
      \\ simp [OPTREL_def])
    \\ gvs [OPTREL_def, v_rel_lems, v_rel_eqns, store_v_same_type_def,
             REWRITE_RULE [ADD1] LUPDATE_def]
    \\ match_mp_tac EVERY2_LUPDATE_same
    \\ simp [sv_rel_cases])
  >~ [‘CopyStrStr’] >- (
    rw[semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def]
    \\ fs[v_rel_eqns,IMPLODE_EXPLODE_I,result_rel_cases]
    \\ simp[v_rel_lems,v_rel_eqns])
  >~ [‘CopyStrAw8’] >- (
    rw[semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def]
    \\ fs[v_rel_eqns,IMPLODE_EXPLODE_I,result_rel_cases,PULL_EXISTS,
          store_lookup_def,EXISTS_PROD,store_assign_def,Unitv_def]
    \\ fs [REWRITE_RULE [ADD1] EL, ADD1]
    \\ imp_res_tac LIST_REL_LENGTH \\ rw[]
    \\ imp_res_tac LIST_REL_EL_EQN
    \\ rfs[sv_rel_cases,v_rel_lems,v_rel_eqns,ADD1]
    \\ simp[store_v_same_type_def, REWRITE_RULE [ADD1] LUPDATE_def]
    \\ match_mp_tac EVERY2_LUPDATE_same
    \\ simp[sv_rel_cases])
  >~ [‘CopyAw8Str’] >- (
    rw[semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def]
    \\ fs[v_rel_eqns,IMPLODE_EXPLODE_I,result_rel_cases,PULL_EXISTS,
          store_lookup_def,EXISTS_PROD,store_assign_def,Unitv_def]
    \\ fs [REWRITE_RULE [ADD1] EL, ADD1]
    \\ imp_res_tac LIST_REL_LENGTH \\ rw[]
    \\ imp_res_tac LIST_REL_EL_EQN
    \\ rfs[sv_rel_cases,v_rel_lems,v_rel_eqns])
  >~ [‘CopyAw8Aw8’] >- (
    rw[semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def]
    \\ fs[v_rel_eqns,IMPLODE_EXPLODE_I,result_rel_cases,PULL_EXISTS,
          store_lookup_def,EXISTS_PROD,store_assign_def,Unitv_def]
    \\ fs [REWRITE_RULE [ADD1] EL, ADD1]
    \\ imp_res_tac LIST_REL_LENGTH \\ rw[]
    \\ imp_res_tac LIST_REL_EL_EQN
    \\ rfs[sv_rel_cases,v_rel_lems,v_rel_eqns]
    \\ simp[store_v_same_type_def, REWRITE_RULE [ADD1] LUPDATE_def]
    \\ match_mp_tac EVERY2_LUPDATE_same
    \\ simp[sv_rel_cases])
  >~ [‘XorAw8Str_unsafe’] >- (
    rw[semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def]
    \\ fs[v_rel_eqns,IMPLODE_EXPLODE_I,result_rel_cases,PULL_EXISTS,
          store_lookup_def,EXISTS_PROD,store_assign_def,Unitv_def]
    \\ fs [REWRITE_RULE [ADD1] EL, ADD1]
    \\ imp_res_tac LIST_REL_LENGTH \\ rw[]
    \\ imp_res_tac LIST_REL_EL_EQN
    \\ rfs[sv_rel_cases,v_rel_lems,v_rel_eqns]
    \\ simp[store_v_same_type_def, REWRITE_RULE [ADD1] LUPDATE_def]
    \\ match_mp_tac EVERY2_LUPDATE_same
    \\ simp[sv_rel_cases])
  >~ [‘Implode’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      imp_res_tac v_to_char_list >>
      srw_tac[][])
  >~ [‘Explode’] >- (
    srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
    full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
    irule list_to_v_v_rel >>
    fs [genv_c_ok_def, LIST_REL_EL_EQN, EL_MAP, v_rel_eqns])
  >~ [‘Strsub’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_eqns] >>
      srw_tac[][markerTheory.Abbrev_def] >>
      srw_tac[][markerTheory.Abbrev_def] >>
      full_simp_tac(srw_ss())[v_rel_lems]
      >> rename1 ‘explode str’ >> Cases_on ‘str’ >> fs [])
  >~ [‘Strsub_unsafe’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      rename1 ‘explode str’ >> Cases_on ‘str’ >> fs [])
  >~ [‘Strlen’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems])
  >~ [‘Strcat’] >- (
    rw[semanticPrimitivesPropsTheory.do_app_cases,flatSemTheory.do_app_def]
    \\ fs[LIST_REL_def]
    \\ imp_res_tac v_to_list \\ fs[]
    \\ imp_res_tac vs_to_string \\ fs[result_rel_cases,v_rel_eqns] )
  >~ [‘VfromList’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_eqns] >>
      imp_res_tac v_to_list >>
      srw_tac[][])
  >~ [‘Vsub’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      srw_tac[][markerTheory.Abbrev_def] >>
      srw_tac[][markerTheory.Abbrev_def] >>
      full_simp_tac(srw_ss())[] >>
      imp_res_tac LIST_REL_LENGTH >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN, sv_rel_cases] >>
      full_simp_tac(srw_ss())[arithmeticTheory.NOT_GREATER_EQ, GSYM arithmeticTheory.LESS_EQ, v_rel_lems])
  >~ [‘Vsub_unsafe’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      srw_tac[][markerTheory.Abbrev_def] >>
      srw_tac[][markerTheory.Abbrev_def] >>
      full_simp_tac(srw_ss())[] >>
      imp_res_tac LIST_REL_LENGTH >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN, sv_rel_cases] >>
      full_simp_tac(srw_ss())[arithmeticTheory.NOT_GREATER_EQ, GSYM arithmeticTheory.LESS_EQ, v_rel_lems])
  >~ [‘Vlength’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      srw_tac[][] >>
      metis_tac [LIST_REL_LENGTH])
  >~ [‘Aalloc’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      full_simp_tac(srw_ss())[store_alloc_def] >>
      srw_tac[][sv_rel_cases, LIST_REL_REPLICATE_same, ADD1] >>
      metis_tac [LIST_REL_LENGTH, v_rel_lems])
  >~ [‘AallocFixed’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      full_simp_tac(srw_ss())[store_alloc_def] >>
      srw_tac[][sv_rel_cases, LIST_REL_REPLICATE_same, ADD1] >>
      metis_tac [LIST_REL_LENGTH, v_rel_lems])
  >~ [‘Asub’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      full_simp_tac(srw_ss())[store_lookup_def] >>
      fs [REWRITE_RULE [ADD1] EL, ADD1] >>
      srw_tac[][] >>
      full_simp_tac(srw_ss())[] >>
      imp_res_tac LIST_REL_LENGTH >>
      full_simp_tac(srw_ss())[LET_THM, arithmeticTheory.NOT_GREATER_EQ, GSYM arithmeticTheory.LESS_EQ] >>
      every_case_tac >>
      full_simp_tac(srw_ss())[] >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN, sv_rel_cases] >>
      res_tac >>
      full_simp_tac(srw_ss())[] >>
      srw_tac[][] >>
      full_simp_tac(srw_ss())[] >>
      imp_res_tac LIST_REL_LENGTH >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN, v_rel_lems] >>
      decide_tac)
  >~ [‘Alength’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      srw_tac[][] >>
      full_simp_tac(srw_ss())[store_lookup_def, sv_rel_cases] >>
      fs [REWRITE_RULE [ADD1] EL, ADD1] >>
      every_case_tac >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN] >>
      res_tac >>
      full_simp_tac(srw_ss())[sv_rel_cases] >>
      metis_tac [store_v_distinct, store_v_11, LIST_REL_LENGTH])
  >~ [‘Aupdate’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      full_simp_tac(srw_ss())[store_lookup_def, store_assign_def, store_v_same_type_def,Unitv_def] >>
      fs [REWRITE_RULE [ADD1] EL, ADD1, REWRITE_RULE [ADD1] LUPDATE_def] >>
      srw_tac[][] >>
      full_simp_tac(srw_ss())[] >>
      imp_res_tac LIST_REL_LENGTH >>
      full_simp_tac(srw_ss())[LET_THM, arithmeticTheory.NOT_GREATER_EQ, GSYM arithmeticTheory.LESS_EQ] >>
      every_case_tac >>
      full_simp_tac(srw_ss())[] >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN, sv_rel_cases] >>
      res_tac >>
      full_simp_tac(srw_ss())[] >>
      srw_tac[][] >>
      full_simp_tac(srw_ss())[] >>
      imp_res_tac LIST_REL_LENGTH >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN, v_rel_lems] >>
      srw_tac[][markerTheory.Abbrev_def, EL_LUPDATE] >>
      srw_tac[][] >>
      decide_tac)
  >~ [‘Asub_unsafe’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      full_simp_tac(srw_ss())[store_lookup_def] >>
      fs [REWRITE_RULE [ADD1] EL, ADD1, REWRITE_RULE [ADD1] LUPDATE_def] >>
      srw_tac[][] >>
      full_simp_tac(srw_ss())[] >>
      imp_res_tac LIST_REL_LENGTH >>
      full_simp_tac(srw_ss())[LET_THM, arithmeticTheory.NOT_GREATER_EQ, GSYM arithmeticTheory.LESS_EQ] >>
      every_case_tac >>
      full_simp_tac(srw_ss())[] >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN, sv_rel_cases] >>
      res_tac >>
      full_simp_tac(srw_ss())[] >>
      srw_tac[][] >>
      full_simp_tac(srw_ss())[] >>
      imp_res_tac LIST_REL_LENGTH >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN, v_rel_lems] >>
      decide_tac)
  >~ [‘Aupdate_unsafe’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      full_simp_tac(srw_ss())[store_lookup_def, store_assign_def, store_v_same_type_def] >>
      fs [REWRITE_RULE [ADD1] EL, ADD1, REWRITE_RULE [ADD1] LUPDATE_def] >>
      srw_tac[][] >>
      full_simp_tac(srw_ss())[] >>
      imp_res_tac LIST_REL_LENGTH >>
      full_simp_tac(srw_ss())[LET_THM, arithmeticTheory.NOT_GREATER_EQ, GSYM arithmeticTheory.LESS_EQ] >>
      drule_then drule LIST_REL_IMP_EL2 >>
      disch_tac >>
      every_case_tac >>
      full_simp_tac(srw_ss())[sv_rel_cases] >>
      imp_res_tac LIST_REL_LENGTH >>
      full_simp_tac(srw_ss())[Unitv_def] >>
      DEP_REWRITE_TAC [listTheory.EVERY2_LUPDATE_same] >>
      full_simp_tac(srw_ss())[Unitv_def, sv_rel_cases] >>
      DEP_REWRITE_TAC [listTheory.EVERY2_LUPDATE_same] >>
      gvs [] >>
      decide_tac)
  >~ [‘Aw8sub_unsafe’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      full_simp_tac(srw_ss())[store_lookup_def] >>
      fs [REWRITE_RULE [ADD1] EL, ADD1, REWRITE_RULE [ADD1] LUPDATE_def] >>
      imp_res_tac LIST_REL_LENGTH >>
      every_case_tac >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN, sv_rel_cases] >>
      res_tac >>
      srw_tac[][] >>
      full_simp_tac(srw_ss())[] >>
      rfs[] >>
      srw_tac[][markerTheory.Abbrev_def, v_rel_lems])
  >~ [‘Aw8update_unsafe’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      full_simp_tac(srw_ss())[store_lookup_def, store_assign_def, store_v_same_type_def] >>
      fs [REWRITE_RULE [ADD1] EL, ADD1, REWRITE_RULE [ADD1] LUPDATE_def] >>
      imp_res_tac LIST_REL_LENGTH >>
      srw_tac[][] >>
      every_case_tac >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN, Unitv_def, sv_rel_cases] >>
      res_tac >>
      srw_tac[][] >>
      fsrw_tac[][] >>
      srw_tac[][markerTheory.Abbrev_def, EL_LUPDATE] >>
      srw_tac[][v_rel_lems] >> CCONTR_TAC >> rfs [] >> rveq >> fs [])
  >~ [‘Aw8subBit_unsafe’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      full_simp_tac(srw_ss())[store_lookup_def] >>
      fs [REWRITE_RULE [ADD1] EL, ADD1, REWRITE_RULE [ADD1] LUPDATE_def] >>
      imp_res_tac LIST_REL_LENGTH >>
      every_case_tac >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN, sv_rel_cases] >>
      res_tac >>
      srw_tac[][] >>
      full_simp_tac(srw_ss())[] >>
      rfs[] >>
      srw_tac[][markerTheory.Abbrev_def, v_rel_lems])
  >~ [‘Aw8updateBit_unsafe’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      gvs [v_rel_Bool_eqn] >>
      full_simp_tac(srw_ss())[v_rel_eqns, result_rel_cases, v_rel_lems] >>
      full_simp_tac(srw_ss())[store_lookup_def, store_assign_def, store_v_same_type_def] >>
      fs [REWRITE_RULE [ADD1] EL, ADD1, REWRITE_RULE [ADD1] LUPDATE_def] >>
      imp_res_tac LIST_REL_LENGTH >>
      srw_tac[][] >>
      every_case_tac >>
      full_simp_tac(srw_ss())[LIST_REL_EL_EQN, Unitv_def, sv_rel_cases] >>
      res_tac >>
      srw_tac[][] >>
      fsrw_tac[][] >>
      srw_tac[][markerTheory.Abbrev_def, EL_LUPDATE] >>
      srw_tac[][v_rel_lems] >> CCONTR_TAC >> rfs [] >> rveq >>
      fs [flatSemTheory.Boolv_def, backend_commonTheory.true_tag_def,
          backend_commonTheory.false_tag_def])
  >- (
    srw_tac[][semanticPrimitivesPropsTheory.do_app_cases,
              flatSemTheory.do_app_def, thunk_op_def] >>
    gvs[AllCaseEqs(), PULL_EXISTS]
    >- (
      ntac 2 (pairarg_tac >> gvs[]) >>
      gvs[store_alloc_def] >>
      srw_tac[][sv_rel_cases, result_rel_cases, v_rel_eqns] >>
      gvs[LIST_REL_EL_EQN] >>
      gvs[semanticPrimitivesTheory.bad_thunk_update_def,
          bad_thunk_update_def] >>
      gvs[oneline semanticPrimitivesTheory.dest_thunk_def,
           oneline dest_thunk_def, AllCaseEqs()] >>
      gvs[Once v_rel_cases, store_lookup_def] >>
      first_x_assum drule >> gvs[sv_rel_cases, EL_CONS, PRE_SUB1, SF DNF_ss])
    >- (
      gvs[store_assign_def, store_v_same_type_def] >>
      qmatch_asmsub_rename_tac `v_rel genv (Loc F source_index) target_location` >>
      namedCases_on `EL source_index source_refs`
        ["ref_value", "bytes", "values", "thunk_mode thunk_value"] >>
      gvs[] >> Cases_on `thunk_mode` >> gvs[] >>
      qpat_x_assum `v_rel _ (Loc _ _) _` mp_tac >> rw[Once v_rel_cases] >>
      gvs [LIST_REL_EL_EQN, REWRITE_RULE [ADD1] LUPDATE_def, EL_LUPDATE]
      >- (rw[] >> simp [Once sv_rel_cases])
      >- simp[Once result_rel_cases, Once v_rel_cases]
      >- (
        gvs[semanticPrimitivesTheory.bad_thunk_update_def,
            bad_thunk_update_def] >>
        gvs[oneline semanticPrimitivesTheory.dest_thunk_def,
             oneline dest_thunk_def, AllCaseEqs()] >>
        gvs[Once v_rel_cases, store_lookup_def] >>
        qmatch_goalsub_rename_tac `EL (child_index + 1) (reserved_ref::target_refs)` >>
        first_x_assum $ qspec_then `child_index` assume_tac >>
        gvs[sv_rel_cases, EL_CONS, PRE_SUB1, SF DNF_ss])
      >- (
        rw[REWRITE_RULE [ADD1] EL] >>
        first_x_assum drule >> gvs[] >>
        CASE_TAC >> rw[Once sv_rel_cases])))
  >~ [‘ListAppend’] >- (
    simp [semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
    rw [] >>
    fs [] >>
    rw [] >>
    imp_res_tac v_to_list >>
    fs [] >>
    rw [result_rel_cases] >>
    irule list_to_v_v_rel >>
    fs [genv_c_ok_def, LIST_REL_EL_EQN, EL_APPEND_EQN] >>
    rw [])
  >~ [‘FFI’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def] >>
      fs[v_rel_eqns,Unitv_def] \\ rw[] \\
      fs[store_lookup_def, LIST_REL_EL_EQN] \\ fs[] \\ rfs[] \\
      fs [REWRITE_RULE [ADD1] EL, ADD1, REWRITE_RULE [ADD1] LUPDATE_def] \\
      res_tac \\
      qpat_x_assum`EL _ _ = _`assume_tac \\ fs[] \\
      qhdtm_x_assum`sv_rel`mp_tac \\
      simp[Once sv_rel_cases] \\ rw[] \\
      fs[IMPLODE_EXPLODE_I,combinTheory.o_DEF] \\
      CASE_TAC \\ fs[store_assign_def,store_v_same_type_def,EL_LUPDATE] \\
      fs [REWRITE_RULE [ADD1] EL, ADD1, REWRITE_RULE [ADD1] LUPDATE_def]
      \\ rfs[] \\ rw[EL_LUPDATE]
      \\ rw[sv_rel_cases, result_rel_cases, v_rel_eqns])
  >~ [‘Eval’] >- (
      srw_tac[][semanticPrimitivesPropsTheory.do_app_cases, flatSemTheory.do_app_def]
  )
QED


Theorem find_recfun[local]:
  !x funs e comp_map y t.
    find_recfun x funs = SOME (y,e)
    ⇒
    find_recfun x (compile_funs t comp_map funs) =
      SOME (y, compile_exp (x::t) (comp_map with v := msBind y (Local None y) comp_map.v) e)
Proof
  induct_on `funs` >>
   srw_tac[][Once find_recfun_def, compile_exp_def] >>
   PairCases_on `h` >>
   full_simp_tac(srw_ss())[] >>
   every_case_tac >>
   full_simp_tac(srw_ss())[Once find_recfun_def, compile_exp_def]
QED

Theorem do_app_rec_help[local]:
  !genv comp_map env flat_env funs t.
    lookup_env_rel (v_rel genv) genv comp_map env flat_env.v ∧
    LENGTH ts = LENGTH funs'
    ⇒
     env_rel genv
       (alist_to_ns
          (MAP
             (λ(f,n,e).
                (f,
                 Recclosure env funs' f)) funs))
       (MAP
          (λ(fn,n,e).
             (fn,
              Recclosure flat_env
                (compile_funs t
                   (comp_map with v :=
                     bind_locals ts (MAP FST funs') comp_map.v) funs')
                fn))
          (compile_funs t
             (comp_map with v :=
               bind_locals ts (MAP FST funs') comp_map.v) funs))
Proof
  Induct_on `funs` >>
  simp [FORALL_PROD, compile_exp_def, v_rel_eqns] >>
  rpt strip_tac >>
  simp [Once v_rel_cases] >>
  qexistsl_tac [`comp_map`, `t`, `ts`] >> simp []
QED

Theorem global_env_inv_add_locals[local]:
  !genv comp_map locals1 locals2 env.
    global_env_inv genv comp_map locals1 env
    ⇒
    global_env_inv genv comp_map (locals2 ∪ locals1) env
Proof
  srw_tac[][v_rel_global_eqn] >>
  metis_tac []
QED

Theorem global_env_inv_extend2[local]:
  !genv comp_map env new_vars env' locals env_c.
    set (MAP (Short o FST) new_vars) = nsDom env' ∧
    global_env_inv genv comp_map locals env ∧
    global_env_inv genv (comp_map with v := alist_to_ms new_vars) locals <| v := env'; c := env_c |>
    ⇒
    global_env_inv genv (comp_map with v := msBindList new_vars comp_map.v) locals
        (env with v := nsAppend env' env.v)
Proof
  rw [v_rel_global_eqn, GSYM nsAppend_to_nsBindList] >>
  fs [nsLookup_nsAppend_some, nsLookup_alist_to_ns_none, nsLookup_alist_to_ns_some] >>
  res_tac >>
  fs [] >>
  rw [] >>
  fs [] >> rveq >> fs [] >>
  goal_assum (first_assum o mp_then (Pat `glob_val_rel _ _ _ _ _`) mp_tac) >>
  simp [] >>
  Cases_on `x` >>
  fs [] >> rw []
  >- (
    `Short n' ∉ nsDom env'` by metis_tac [nsLookup_nsDom, NOT_SOME_NONE] >>
    qexists_tac `t` >>
    disj2_tac >>
    rw [ALOOKUP_NONE] >>
    qpat_x_assum `_ = nsDom _` (assume_tac o GSYM) >>
    fs [MEM_MAP] >>
    fs [namespaceTheory.id_to_mods_def])
  >- (
    fs [namespaceTheory.id_to_mods_def] >>
    Cases_on `p1` >>
    fs [] >>
    rw [])
QED

Theorem sem_env_eq_lemma[local]:
  !(env:'a sem_env) x. (env with v := x) = <| v := x; c := env.c |>
Proof
  rw [] >>
  rw [sem_env_component_equality]
QED

Theorem map_rec_env_names[local]:
  ∀xs env funs.
    MAP (λ(f,n,e). (f,semanticPrimitives$Recclosure env funs f)) xs =
    MAP (λname. (name,semanticPrimitives$Recclosure env funs name))
      (MAP FST xs)
Proof
  Induct >> simp [] >> rpt gen_tac >> PairCases_on ‘h’ >> simp []
QED

Theorem do_opapp[local]:
  !genv vs vs_i1 env e.
    semanticPrimitives$do_opapp vs = SOME (env, e) ∧
    LIST_REL (v_rel genv) vs vs_i1
    ⇒
     ∃comp_map env_i1 t.
       env_all_rel genv comp_map env env_i1 ∧
       flatSem$do_opapp vs_i1 = SOME (env_i1, compile_exp t comp_map e)
Proof
  rw [do_opapp_cases, flatSemTheory.do_opapp_def, LIST_REL_CONS1] >>
  fs [LIST_REL_CONS1] >> rveq
  >- (
    qpat_x_assum `v_rel genv (semanticPrimitives$Closure _ _ _) _` mp_tac >>
    rw [Once v_rel_cases] >>
    rename1 `v_rel genv argument target_argument` >>
    rename1 `lookup_env_rel _ genv code_env captured target_env.v` >>
    rename1 `nsBind parameter argument captured.v` >>
    rename1 `Local binding_trace parameter` >>
    rename1 `compile_exp body_trace _ e` >>
    qexistsl_tac
      [`code_env with v := msBind parameter (Local binding_trace parameter) code_env.v`,
       `target_env with v := (parameter,target_argument)::target_env.v`,
       `body_trace`] >>
    simp [env_all_rel_cases, flatSemTheory.environment_component_equality] >>
    irule lookup_env_rel_bind >> simp [])
  >> qpat_x_assum `v_rel genv (semanticPrimitives$Recclosure _ _ _) _` mp_tac >>
  rw [Once v_rel_cases]
  >- (
    rename1 `lookup_env_rel _ genv code_env captured target_env.v` >>
    rename1 `find_recfun function_name funs = SOME (parameter,e)` >>
    rename1 `v_rel genv argument target_argument` >>
    drule find_recfun >>
    disch_then (qspecl_then
      [`code_env with v := bind_locals ts (MAP FST funs) code_env.v`, `t`]
      assume_tac) >>
    simp [] >>
    qexistsl_tac
      [`code_env with v := msBind parameter (Local None parameter)
         (bind_locals ts (MAP FST funs) code_env.v)`, `function_name::t`] >>
    conj_tac
    >- (
      drule_all do_app_rec_help >>
      disch_then (qspecl_then [`funs`, `t`] assume_tac) >>
      drule lookup_env_rel_bind_locals >>
      disch_then (qspecl_then [`ts`, `code_env`, `captured`, `target_env.v`] mp_tac) >>
      simp [compile_funs_map, MAP_MAP_o, o_DEF, LAMBDA_PROD] >>
      strip_tac >>
      drule_all lookup_env_rel_bind >>
      disch_then (qspecl_then [`None`, `parameter`] mp_tac) >>
      simp [env_all_rel_cases, semanticPrimitivesPropsTheory.build_rec_env_merge,
            flatPropsTheory.build_rec_env_merge, MAP_MAP_o, o_DEF,
            LAMBDA_PROD, FST_triple])
    >> fs [compile_funs_map, MAP_MAP_o, o_DEF, LAMBDA_PROD, FST_triple])
  >> rename1 `lookup_env_rel _ genv code_env captured []` >>
  rename1 `find_recfun function_name funs = SOME (parameter,e)` >>
  rename1 `v_rel genv argument target_argument` >>
  rename1 `compile_exp body_trace _ e` >>
  rename1 `Local binding_trace parameter` >>
  simp [] >>
  qexistsl_tac
    [`code_env with v := msBindList
       ((parameter,Local binding_trace parameter)::new_vars) code_env.v`,
     `body_trace`] >>
  simp [env_all_rel_cases] >>
  `nsAll2 (lookup_var_rel (v_rel genv) genv.v [])
     (alist_to_ns (MAP (\(f,n,e). (f,semanticPrimitives$Recclosure captured funs f)) funs)
       : (modN,varN,semanticPrimitives$v) namespace)
     (alist_to_ns new_vars)`
    by (
      rw [namespaceTheory.nsAll2_def, namespaceTheory.nsSub_def,
          nsLookup_alist_to_ns_some, nsLookupMod_alist_to_ns]
      >- (
        rename1 `ALOOKUP _ recursive_name = SOME source_closure` >>
        `MEM recursive_name (MAP FST funs)`
          by (imp_res_tac ALOOKUP_MEM >>
              fs [MEM_MAP, EXISTS_PROD] >> metis_tac []) >>
        gvs [map_rec_env_names, miscTheory.ALOOKUP_MAP_names] >>
        qpat_assum `∀x. MEM x (MAP FST funs) ⇒ _`
          (qspec_then `recursive_name` (mp_tac o UNDISCH)) >>
        disch_then (qx_choosel_then
          [`global_index`, `formal`, `body`, `global_trace`, `closure_trace`, `param_trace`]
          strip_assume_tac) >>
        qexists_tac `Glob global_trace global_index NoInfo` >>
        simp [lookup_var_rel_def] >>
        simp [Once v_rel_cases] >>
        qexistsl_tac [`code_env`, `new_vars`, `closure_trace`, `param_trace`] >>
        simp [])
      >- (Cases_on `path` >> fs [namespaceTheory.nsLookupMod_def])
      >- (
        rename1 `ALOOKUP new_vars recursive_name = SOME compiled_name` >>
        `MEM recursive_name (MAP FST new_vars)`
          by metis_tac [ALOOKUP_NONE, NOT_SOME_NONE] >>
        `MEM recursive_name (MAP FST funs)`
          by (
            fs [MAP_REVERSE] >>
            metis_tac [MEM_REVERSE]) >>
        qpat_assum `∀x. MEM x (MAP FST funs) ⇒ _`
          (qspec_then `recursive_name` (mp_tac o UNDISCH)) >>
        disch_then (qx_choosel_then
          [`global_index`, `formal`, `body`, `global_trace`, `closure_trace`, `param_trace`]
          strip_assume_tac) >>
        fs [] >> rveq >>
        qexists_tac `semanticPrimitives$Recclosure captured funs recursive_name`
        >> conj_tac
        >- (
          qspecl_then
            [`recursive_name`, `MAP FST funs`,
             `\name. semanticPrimitives$Recclosure captured funs name`]
            mp_tac (GEN_ALL ALOOKUP_TABULATE) >>
          simp [MAP_MAP_o, o_DEF, ELIM_UNCURRY])
        >> simp [lookup_var_rel_def, Once v_rel_cases] >>
        qexistsl_tac [`code_env`, `new_vars`, `closure_trace`, `param_trace`] >>
        simp [])
      >> Cases_on `path` >> fs [namespaceTheory.nsLookupMod_def]) >>
  `lookup_env_rel (v_rel genv) genv
     (code_env with v := msBindList new_vars code_env.v)
     (captured with v := build_rec_env funs captured captured.v) []`
    by (
      fs [lookup_env_rel_def, semanticPrimitivesPropsTheory.build_rec_env_merge,
          GSYM nsAppend_to_nsBindList] >>
      irule nsAll2_nsAppend >> simp []) >>
  drule_all lookup_env_rel_bind >>
  disch_then (qspecl_then [`binding_trace`, `parameter`] mp_tac) >>
  simp [msBindList_def]
QED


Theorem pat_bindings_compile_pat[simp]:
 !comp_map (p:ast$pat). pat_bindings (compile_pat comp_map p) = pat_bindings p
Proof
  ho_match_mp_tac compile_pat_ind >>
  simp [compile_pat_def, astTheory.pat_bindings_def, pat_bindings_def] >>
  induct_on `ps` >>
  rw [] >>
  fs [pat_bindings_def,astTheory.pat_bindings_def, PULL_FORALL]
QED

Theorem eta2[local]:
  !f x. (\y. f x y) = f x
Proof
  metis_tac []
QED

Theorem ctor_same_type_refl[local]:
  ctor_same_type x x
Proof
  Cases_on `x` >>
  rw [ctor_same_type_def] >>
  rename [`SOME x`] >>
  Cases_on `x` >>
  rw [ctor_same_type_def]
QED

Theorem ctor_same_type_SND[local]:
  ctor_same_type (SOME x) (SOME y) = (SND x = SND y)
Proof
  Cases_on `x` \\ Cases_on `y` \\ simp [ctor_same_type_def]
QED

Theorem genv_c_ok_pmatch_stamps_ok:
  s_rel genv s t /\
  nsLookup comp_map_c nm = SOME (flat_cn, ty_gp) /\
  same_type src_stamp src_stamp' /\
  genv_c_ok genv.c /\
  genv_c_tys_ok genv.c genv.tys /\
  FLOOKUP genv.c ((flat_cn, OPTION_MAP FST ty_gp), l) = SOME src_stamp /\
  FLOOKUP genv.c (flat_stamp', l') = SOME src_stamp' /\
  (!ty_id ctors. ty_gp = SOME (ty_id, ctors) ==>
    FLOOKUP genv.tys ty_id = SOME ctors)
  ==>
  pmatch_stamps_ok (SOME (flat_cn, ty_gp)) (SOME flat_stamp') l l'
Proof
  rw [genv_c_ok_def]
  \\ `ctor_same_type (SOME src_stamp) (SOME src_stamp')`
    by simp [semanticPrimitivesTheory.ctor_same_type_def]
  \\ `OPTION_MAP FST ty_gp = SND flat_stamp'`
    by metis_tac [ctor_same_type_SND, SND]
  \\ PairCases_on `flat_stamp'`
  \\ Cases_on `flat_stamp'1`
  >- (
    (* exceptions *)
    fs []
    \\ rw [pmatch_stamps_ok_cases]
    \\ fs [s_rel_cases, FDOM_FLOOKUP]
  )
  \\ fs [EXISTS_PROD]
  \\ simp [pmatch_stamps_ok_cases]
  \\ fs [s_rel_cases, FDOM_FLOOKUP]
  \\ imp_res_tac (REWRITE_RULE [FDOM_FLOOKUP] genv_c_tys_ok_def)
  \\ fs [] \\ rveq \\ fs []
QED

Theorem FST_PAIR_MAP_I[local]:
  FST ((I ## f) x) = FST x
Proof
  Cases_on `x` \\ simp []
QED

Theorem genv_c_ok_same_type_FST_eq_imp_same_ctor:
  genv_c_ok genv_c ∧
  FLOOKUP genv_c (cn1, l1) = SOME stamp1 ∧
  FLOOKUP genv_c (cn2, l2) = SOME stamp2 ∧
  same_type stamp1 stamp2 ∧
  FST cn1 = FST cn2 ∧ l1 = l2 ⇒
  same_ctor stamp1 stamp2
Proof
  Cases_on `cn1` \\ Cases_on `cn2`
  \\ fs [genv_c_ok_def, ctor_same_type_OPTREL, OPTREL_def,
            semanticPrimitivesTheory.ctor_same_type_def, same_ctor_def]
  \\ metis_tac [SND, SOME_11]
QED

Theorem pmatch[local]:
  (!cenv s p v env r env' env'' env_i1 ^s_i1 v_i1 st'.
   semanticPrimitives$pmatch cenv s p v env = r ∧
   s_rel genv st' s_i1 ∧
   global_env_inv genv comp_map2 shadowers senv ∧
   genv_c_ok genv.c ∧
   genv_c_tys_ok genv.c genv.tys ∧
   cenv = senv.c ∧
   comp_map2.c = comp_map.c ∧
   env = env' ++ env'' ∧
   s_i1.globals = genv.v ∧
   s = st'.refs ∧
   v_rel genv v v_i1 ∧
   env_rel genv (alist_to_ns env') env_i1
   ⇒
   ?r_i1.
     flatSem$pmatch s_i1 (compile_pat comp_map p) v_i1 env_i1 = r_i1 ∧
     match_result_rel genv env'' r r_i1) ∧
  (!cenv s ps vs env r env' env'' env_i1 ^s_i1 vs_i1 st'.
   pmatch_list cenv s ps vs env = r ∧
   global_env_inv genv comp_map2 shadowers senv ∧
   genv_c_ok genv.c ∧
   genv_c_tys_ok genv.c genv.tys ∧
   cenv = senv.c ∧
   comp_map2.c = comp_map.c ∧
   env = env' ++ env'' ∧
   s_i1.globals = genv.v ∧
   s_rel genv st' s_i1 ∧
   s = st'.refs ∧
   LIST_REL (v_rel genv) vs vs_i1 ∧
   env_rel genv (alist_to_ns env') env_i1
   ⇒
   ?r_i1.
     pmatch_list s_i1 (MAP (compile_pat comp_map) ps) vs_i1 env_i1 = r_i1 ∧
     match_result_rel genv env'' r r_i1)
Proof
  ho_match_mp_tac semanticPrimitivesTheory.pmatch_ind >>
  srw_tac[][semanticPrimitivesTheory.pmatch_def, flatSemTheory.pmatch_def, compile_pat_def] >>
  full_simp_tac(srw_ss())[match_result_rel_def, flatSemTheory.pmatch_def, v_rel_eqns] >>
  imp_res_tac LIST_REL_LENGTH
  >- (fs[compile_pat_def, v_rel_eqns] >> rveq >> fs[pmatch_def] >>
    TOP_CASE_TAC >- simp [match_result_rel_def] >>
    fs [] >>
    qmatch_assum_rename_tac `nsLookup _ _ = SOME p` >>
    `?l stamp. p = (l, stamp)` by metis_tac [pair_CASES] >> fs [] >>
    TOP_CASE_TAC >> simp [match_result_rel_def] >>
    fs [v_rel_global_eqn] >>
    last_assum (drule_then strip_assume_tac) >>
    rfs [eta2] >>
    drule_then (drule_then (fn t => CHANGED_TAC (DEP_REWRITE_TAC [t])))
        genv_c_ok_pmatch_stamps_ok >>
    simp [] >>
    TOP_CASE_TAC >> simp [match_result_rel_def]
    >- (
      (* same ctor *)
      TOP_CASE_TAC >> simp [match_result_rel_def] >>
      rw [] >>
      fs [semanticPrimitivesTheory.same_ctor_def, genv_c_ok_def] >>
      metis_tac [genv_c_ok_def, FST]
    )
    >- (
      (* diff ctor *)
      fs [] >>
      rw [match_result_rel_def] >>
      drule_then (drule_then (drule_then drule))
        genv_c_ok_same_type_FST_eq_imp_same_ctor >>
      simp []
    )
  )
  >- (simp [pmatch_stamps_ok_cases] >>
      every_case_tac >>
      full_simp_tac(srw_ss())[match_result_rel_def, s_rel_cases] >>
      metis_tac [])
  >- (imp_res_tac s_rel_cases >>
      imp_res_tac NOT_NULL_EQ >>
      full_simp_tac(srw_ss())[store_lookup_def, ADD1, REWRITE_RULE [ADD1] EL] >>
      imp_res_tac LIST_REL_LENGTH >>
      rw [match_result_rel_def] >>
      fs [] >>
      imp_res_tac LIST_REL_IMP_EL2 >>
      fs [sv_rel_cases, match_result_rel_def]
  )
  >- (
    gvs []
    \\ ‘((i,v)::(env' ++ env'')) = ((i,v)::env') ++ env''’
      by gs []
    \\ pop_assum SUBST_ALL_TAC
    \\ first_x_assum irule \\ gs []
    \\ simp [env_rel_bind_one])
  >- (
    IF_CASES_TAC \\ simp [match_result_rel_def] \\ fs []
    \\ first_x_assum (qspecl_then [‘s_i1’, ‘v_i1’, ‘st'’] mp_tac)
    \\ first_x_assum (qspecl_then [‘env'’, ‘env''’, ‘env_i1’, ‘s_i1’, ‘v_i1’, ‘st'’] mp_tac)
    \\ simp [] \\ rpt strip_tac
    \\ imp_res_tac match_result_rel_imp \\ fs [match_result_rel_def]
    \\ drule (CONJUNCT1 semanticPrimitivesPropsTheory.pmatch_extend) \\ strip_tac
    \\ fs [env_rel_LIST_REL]
    \\ irule EVERY2_APPEND_suff \\ simp []
    \\ irule evalSemPropsTheory.LIST_REL_reorder_bindings
    \\ gvs [] \\ metis_tac [MEM_PERM])
  >- (
      rfs [] >>
      first_x_assum (qsubterm_then
          `pmatch _ (compile_pat _ _) _ _` mp_tac) >>
      rpt (disch_then (first_assum o mp_then Any mp_tac)) >>
      rw [] >>
      imp_res_tac match_result_rel_imp >> fs [match_result_rel_def] >>
      rpt (first_x_assum (first_assum o mp_then Any strip_assume_tac)) >>
      fs [] >>
      imp_res_tac match_result_rel_imp >> fs [match_result_rel_def]
  )
QED

(* compiler correctness *)

Theorem opt_bind_lem[local]:
  opt_bind NONE = \x y.y
Proof
  rw [FUN_EQ_THM, miscTheory.opt_bind_def]
QED

Theorem env_updated_lem[local]:
  env with v updated_by (λy. y) = (env : 'a flatSem$environment)
Proof
  rw [environment_component_equality]
QED

Theorem evaluate_foldr_let_err[local]:
  !env s s' exps e x.
    flatSem$evaluate env s exps = (s', Rerr x)
    ⇒
    evaluate env s [FOLDR (Let t NONE) e exps] = (s', Rerr x)
Proof
  Induct_on `exps` >>
  rw [evaluate_def] >>
  fs [Once evaluate_cons] >>
  every_case_tac >>
  fs [evaluate_def] >>
  rw [] >>
  first_x_assum drule >>
  disch_then (qspec_then `e` mp_tac) >>
  rw [] >>
  every_case_tac >>
  fs [opt_bind_lem, env_updated_lem]
QED

Definition env_domain_eq_def:
  env_domain_eq (var_map : source_to_flat$environment) (env : 'a sem_env)⇔
    nsDom (ms_to_ns var_map.v) = nsDom env.v ∧
    nsDomMod (ms_to_ns var_map.v) = nsDomMod env.v ∧
    nsDom (ms_to_ns var_map.c) = nsDom env.c ∧
    nsDomMod (ms_to_ns var_map.c) = nsDomMod env.c
End

Theorem nsAll2_from_lookup_domains[local]:
  nsDom comp_ns = nsDom env ∧ nsDomMod comp_ns = nsDomMod env ∧
  (∀id value. nsLookup env id = SOME value ⇒
    ∃compiled. nsLookup comp_ns id = SOME compiled ∧ R id value compiled) ⇒
  nsAll2 R env comp_ns
Proof
  rw [namespaceTheory.nsAll2_def, namespaceTheory.nsSub_def]
  >> fs [namespaceTheory.nsDomMod_def, EXTENSION, GSPECIFICATION,
         EXISTS_PROD] >>
  metis_tac [nsLookup_nsDom, option_nchotomy, NOT_SOME_NONE, SOME_11]
QED

Theorem global_env_inv_lookup_env_rel[local]:
  global_env_inv genv comp_map {} env ∧ env_domain_eq comp_map env ⇒
  lookup_env_rel (v_rel genv) genv comp_map env locals
Proof
  rw [v_rel_global_eqn, env_domain_eq_def, lookup_env_rel_def] >>
  irule nsAll2_from_lookup_domains >> simp [FORALL_PROD]
  >- (
    rw [] >> first_x_assum drule >>
    disch_then (qx_choosel_then [`slot`, `trace`, `info`]
      strip_assume_tac) >>
    qexists_tac `Glob trace slot info` >> simp [lookup_var_rel_def]) >>
  simp [EXISTS_PROD]
QED

Theorem nsDomMod_eq_lookup_none[local]:
  nsDomMod env1 = nsDomMod env2 ⇒
  ∀path. nsLookupMod env1 path = NONE ⇔ nsLookupMod env2 path = NONE
Proof
  rw [namespaceTheory.nsDomMod_def, EXTENSION, GSPECIFICATION,
      EXISTS_PROD] >>
  metis_tac [option_nchotomy, NOT_SOME_NONE]
QED

Theorem nsOpen_domain_eq[local]:
  nsDom env1 = nsDom env2 ∧
  nsDomMod env1 = nsDomMod env2 ∧
  nsOpen path env1 = SOME opened1 ∧
  nsOpen path env2 = SOME opened2 ⇒
  nsDom opened1 = nsDom opened2 ∧
  nsDomMod opened1 = nsDomMod opened2
Proof
  rw [namespaceTheory.nsDom_def, namespaceTheory.nsDomMod_def,
      EXTENSION, GSPECIFICATION, EXISTS_PROD] >>
  metis_tac [nsLookup_after_nsOpen, nsLookupMod_after_nsOpen,
             option_nchotomy, NOT_SOME_NONE]
QED

Theorem open_env_invs[local]:
  env_domain_eq comp_map env ∧
  global_env_inv genv comp_map {} env ∧
  open_dec_env path env = SOME opened ⇒
  ∃opened_map.
    open_compile_env path comp_map = SOME opened_map ∧
    env_domain_eq opened_map opened ∧
    global_env_inv genv opened_map {} opened
Proof
  rw [env_domain_eq_def, open_dec_env_def, open_compile_env_def,
      AllCaseEqs()] >>
  `∃opened_v. msOpen path comp_map.v = SOME opened_v` by (
    `∃ns_v. nsOpen path (ms_to_ns comp_map.v) = SOME ns_v` by
      metis_tac [nsOpen_some_from_same_mod_domain, nsDomMod_eq_lookup_none] >>
    gvs [nsOpen_ms_to_ns]) >>
  `∃opened_c. msOpen path comp_map.c = SOME opened_c` by (
    `∃ns_c. nsOpen path (ms_to_ns comp_map.c) = SOME ns_c` by
      metis_tac [nsOpen_some_from_same_mod_domain, nsDomMod_eq_lookup_none] >>
    gvs [nsOpen_ms_to_ns]) >>
  `nsOpen path (ms_to_ns comp_map.v) = SOME (ms_to_ns opened_v) ∧
   nsOpen path (ms_to_ns comp_map.c) = SOME (ms_to_ns opened_c)`
    by simp [nsOpen_ms_to_ns] >>
  qexists_tac `<|v := opened_v; c := opened_c|>` >>
  simp [] >>
  rpt conj_tac
  >- metis_tac [nsOpen_domain_eq]
  >- metis_tac [nsOpen_domain_eq]
  >- metis_tac [nsOpen_domain_eq]
  >- metis_tac [nsOpen_domain_eq]
  >- (
    fs [v_rel_global_eqn] >>
    imp_res_tac ms_wf_msOpen >>
    rw []
    >- (
      qpat_x_assum `∀x v. nsLookup env.v x = SOME v ⇒ _`
        (qspecl_then
          [`mk_id (path ++ id_to_mods x) (id_to_n x)`, `v`] mp_tac) >>
      impl_tac >- metis_tac [nsLookup_after_nsOpen] >>
      rw [] >>
      qexistsl_tac [`n`, `t`] >>
      metis_tac [nsLookup_after_nsOpen])
    >- (
      qpat_x_assum
        `∀x arity stamp. nsLookup env.c x = SOME (arity,stamp) ⇒ _`
        (qspecl_then
          [`mk_id (path ++ id_to_mods x) (id_to_n x)`, `arity`, `stamp`]
          mp_tac) >>
      impl_tac >- metis_tac [nsLookup_after_nsOpen] >>
      rw [] >>
      qexistsl_tac [`cn`, `ty_gp`] >>
      metis_tac [nsLookup_after_nsOpen]))
QED

Theorem env_domain_eq_append[local]:
  env_domain_eq env1 env1' ∧
   env_domain_eq env2 env2' ∧
   ms_wf env1.v ∧ ms_wf env1.c ∧ ms_wf env2.v ∧ ms_wf env2.c
   ⇒
   env_domain_eq (extend_env env1 env2) (extend_dec_env env1' env2')
Proof
  simp [env_domain_eq_def, extend_env_def, extend_dec_env_def] >>
  rw [nsLookupMod_nsAppend_some,
      nsLookup_nsAppend_some, nsLookup_nsDom, namespaceTheory.nsDomMod_def,
      EXTENSION, GSPECIFICATION, EXISTS_PROD] >>
  metis_tac [option_nchotomy, NOT_SOME_NONE, pair_CASES]
QED

Theorem global_env_inv_append[local]:
  !genv var_map1 var_map2 env1 env2.
    env_domain_eq var_map1 env1 ∧
    global_env_inv genv var_map1 {} env1 ∧
    global_env_inv genv var_map2 {} env2
    ⇒
    global_env_inv genv (extend_env var_map1 var_map2) {} (extend_dec_env env1 env2)
Proof
  rw [env_domain_eq_def, v_rel_global_eqn, nsLookup_nsAppend_some,
    extend_env_def, extend_dec_env_def] >>
  first_x_assum drule >>
  rw [] >> rw []
  >- (
    goal_assum (first_assum o mp_then (Pat `glob_val_rel _ _ _ _ _`) mp_tac) >>
    rw [] >>
    fs [EXTENSION, namespacePropsTheory.nsLookup_nsDom,
        namespaceTheory.nsDomMod_def, GSPECIFICATION, EXISTS_PROD] >>
    metis_tac [NOT_SOME_NONE, option_nchotomy]
  )
  >- (
    qsuff_tac `nsLookup (ms_to_ns var_map1.c) x = NONE`
    >- (
      fs [EXTENSION, namespacePropsTheory.nsLookup_nsDom,
          namespaceTheory.nsDomMod_def, GSPECIFICATION, EXISTS_PROD] >>
      metis_tac [NOT_SOME_NONE, option_nchotomy]
    ) >>
    fs [EXTENSION, namespacePropsTheory.nsLookup_nsDom] >>
    metis_tac [NOT_SOME_NONE, option_nchotomy]
  )
QED

val result_rel_imp = hd (RES_CANON result_rel_cases);

Definition idx_prev_def:
  idx_prev idx idx2 <=>
  idx.vidx <= idx2.vidx /\ idx.tidx <= idx2.tidx /\ idx.eidx <= idx2.eidx
End

Theorem idx_prev_refl:
  idx_prev idx idx
Proof
  simp [idx_prev_def]
QED

Theorem idx_prev_trans:
  idx_prev idx idx2 /\ idx_prev idx2 idx3 ==> idx_prev idx idx3
Proof
  simp [idx_prev_def]
QED

Datatype:
  idx_types =
  Idx_Var | Idx_Type | Idx_Exn
End

Theorem idx_types_FORALL:
  (!x. P x) = (P Idx_Var ∧ P Idx_Type ∧ P Idx_Exn)
Proof
  EQ_TAC \\ rw []
  \\ Cases_on `x` \\ simp []
QED

Definition ALL_DISJOINT_DEF:
  ALL_DISJOINT xs ⇔
  ∀i j. i < LENGTH xs ∧ j < LENGTH xs ∧ i ≠ j ⇒ EL i xs ∩ EL j xs = ∅
End

Theorem ALL_DISJOINT_CONS:
  (ALL_DISJOINT [x] = T) ∧
  (ALL_DISJOINT (x :: y :: zs) = (DISJOINT x y ∧ ALL_DISJOINT (x ∪ y :: zs)))
Proof
  simp [ALL_DISJOINT_DEF, GSYM DISJOINT_DEF]
  \\ simp [arithmeticTheory.LT_SUC, satTheory.AND_IMP]
  \\ simp [DISJ_IMP_THM, IMP_CONJ_THM, FORALL_AND_THM, PULL_EXISTS]
  \\ simp [LEFT_AND_OVER_OR]
  \\ simp [DISJ_IMP_THM, IMP_CONJ_THM, FORALL_AND_THM, PULL_EXISTS]
  \\ metis_tac [DISJOINT_SYM]
QED

Definition idx_block_def:
  idx_block start_idx end_idx =
  {(i, Idx_Var) | start_idx.vidx ≤ i ∧ i < end_idx.vidx} ∪
  {(i, Idx_Type) | start_idx.tidx ≤ i ∧ i < end_idx.tidx} ∪
  {(i, Idx_Exn) | start_idx.eidx ≤ i ∧ i < end_idx.eidx}
End

Definition idx_final_block_def:
  idx_final_block start_idx =
  {(i, Idx_Var) | start_idx.vidx ≤ i} ∪
  {(i, Idx_Type) | start_idx.tidx ≤ i} ∪
  {(i, Idx_Exn) | start_idx.eidx ≤ i}
End

Definition genv_allocated_idxs_def:
  genv_allocated_idxs genv =
     {(i, Idx_Var) | i < LENGTH genv.v ∧ EL i genv.v <> NONE} ∪
        {(i, Idx_Type) | ?cn a. ((cn, SOME i), a) ∈ FDOM genv.c} ∪
        {(i, Idx_Type) | i ∈ FDOM genv.tys} ∪
        {(i, Idx_Exn) | ?a. ((i, NONE), a) ∈ FDOM genv.c}
End

(* simple invariants on env generations and stores: allocation from the
   next field will always be free *)
Definition env_gen_inv_def:
  env_gen_inv (e : environment_generation_store) =
    (domain e.envs ⊆ count e.next)
End

Definition env_store_inv_def:
  env_store_inv (e : environment_store) =
    (domain e.env_gens ⊆ count e.next)
End

Theorem inc_compile_prog_env_submap:
  inc_compile_prog env_id c p = (c', p') /\
  env_store_inv c.envs ==>
  env_store_inv c'.envs /\
  subspt c.envs.env_gens c'.envs.env_gens
Proof
  simp [inc_compile_prog_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rw [env_store_inv_def]
  \\ fs []
  >- (
    drule_then irule SUBSET_TRANS
    \\ irule pred_setTheory.COUNT_MONO
    \\ simp []
  )
  >- (
    rw [subspt_def, lookup_insert]
    \\ imp_res_tac SUBSET_IMP
    \\ fs []
  )
QED

(* The source oracle states can always be decoded according to the
   optional decode function provided. The state
   part of the oracle sequence should be what is produced by repeatedly
   applying compile_prog *)
Definition src_orac_step_invs_def:
  src_orac_step_invs ci (g : ast$dec list -> ast$dec list) eval_state =
  (case (ci, eval_state) of
    | (NONE, NONE) => T
    | (SOME dec, SOME (EvalOracle s)) => (
    (!k env_id state_v decs. s.oracle k = (env_id, state_v, decs) ==>
        ?c x. dec state_v = SOME (c, x)) /\
    let c_orac = FST o THE o dec o FST o SND o s.oracle in
    (!k env_id state_v decs. s.oracle k = (env_id, state_v, decs) ==>
        c_orac (SUC k) = FST (inc_compile_prog env_id (c_orac k) (g decs))))
    | _ => F
  )
End

(* the flatLang oracle is derived from the source oracle by compile_prog,
   and the two compile oracles agree also *)
Definition orac_rel_inner_def:
  orac_rel_inner dec s (s_compiler : compiler_fun)
        (g : ast$dec list -> ast$dec list) c <=>
    !k env_id state_v decs. s.oracle k = (env_id, state_v, decs) ==>
        let x = THE (dec state_v) in
        let f_decs = SND (inc_compile_prog env_id (FST x) (g decs)) in
        c.compile_oracle k = (SND x, f_decs) /\
        (ISR (s_compiler (env_id, state_v, decs)) ==>
            ?bytes words f_st st_v2.
            c.compile (SND x) f_decs = SOME (bytes, words, f_st) /\
            s_compiler (env_id, state_v, decs) = INR (st_v2, bytes, words) /\
            (!x2. dec st_v2 = SOME x2 ==> SND x2 = f_st))
End

Definition orac_rel_def:
  orac_rel interp g src_eval flat_eval <=> (case (interp, src_eval) of
    | (_, NONE) => T
    | (SOME dec, SOME (EvalOracle s)) => (
    ? s_compiler.
    s.custom_do_eval = source_eval_oracleProof$do_eval_oracle s_compiler g /\
    orac_rel_inner dec s s_compiler g flat_eval
      )
    | _ => F)
End

Theorem orac_rel_SOME_eval:
  orac_rel interp g (SOME eval_state) flat_eval ==>
  ? dec orac_st.
  interp = SOME dec /\ eval_state = EvalOracle orac_st
Proof
  simp [orac_rel_def] \\ every_case_tac \\ rw [] \\ fs []
QED

Definition src_orac_next_cfg_inner_def:
  src_orac_next_cfg_inner interp orac_0 = case (interp, orac_0) of
    | (SOME dec, (env_id, state_v, decs)) =>
      (case dec state_v of
        | SOME (c, x) => SOME c
        | _ => NONE
      )
    | _ => NONE
End

Definition src_orac_next_cfg_def:
  src_orac_next_cfg interp eval_state = case eval_state of
    | SOME (EvalOracle s) => src_orac_next_cfg_inner interp (s.oracle 0)
    | _ => NONE
End

(* every env stored in the eval state is related to a concrete env
   representation in the next oracle state *)
Definition src_orac_env_invs_def:
  src_orac_env_invs interp genv eval_state = (case eval_state of
    | NONE => T
    | SOME (EvalOracle s) =>
    (?c. src_orac_next_cfg interp eval_state = SOME c /\
      env_store_inv c.envs /\
      c.envs.next = LENGTH s.envs /\
      (!g_id id. g_id < LENGTH s.envs /\ id < LENGTH (EL g_id s.envs) ==>
        ?comp_map_gen comp_map.
        lookup g_id c.envs.env_gens = SOME comp_map_gen /\
        lookup id comp_map_gen = SOME comp_map /\
        global_env_inv genv comp_map {} (EL id (EL g_id s.envs)) /\
        env_domain_eq comp_map (EL id (EL g_id s.envs))
    ))
    | _ => F
  )
End

Definition src_orac_gen_inv_def:
  src_orac_gen_inv eval_state = (case eval_state of
    | NONE => T
    | SOME (EvalOracle s) =>
    s.generation < LENGTH s.envs
  )
End

Definition src_orac_invs_def:
  src_orac_invs interp g genv eval_state <=>
  src_orac_step_invs interp g eval_state /\
  src_orac_env_invs interp genv eval_state /\
  src_orac_gen_inv eval_state
End

Theorem src_orac_invs_weak:
   src_orac_invs interp g genv src_eval ∧
   genv.c ⊑ genv'.c ∧
   genv.tys ⊑ genv'.tys ∧
   subglobals genv.v genv'.v
   ⇒
   src_orac_invs interp g genv' src_eval
Proof
  simp [src_orac_invs_def, src_orac_env_invs_def, src_orac_gen_inv_def]
  \\ every_case_tac \\ fs []
  \\ rw [] \\ fs []
  \\ metis_tac [global_env_inv_weak]
QED

(* the current generation of envs in the compiler state matches that
   generation in oracle state - this one is tricky, because it will stop
   being true for a while if some declaration are never executed because
   of an exception that is later handled *)
Definition env_gen_rel_def:
  env_gen_rel gen eval_state = (case eval_state of
    | NONE => T
    | SOME (EvalOracle s) =>
        gen.generation = s.generation ∧
        s.generation < LENGTH s.envs ∧
        gen.next = LENGTH (EL s.generation s.envs)
    | _ => F
  )
End

(* the oracle state is in the future, where this generation
   has already been compiled and its environments saved *)
Definition env_gen_future_rel_def:
  env_gen_future_rel interp gen eval_state =
    (case src_orac_next_cfg interp eval_state of
      | SOME c => ? gen_final.
        lookup gen.generation c.envs.env_gens = SOME gen_final /\
        subspt gen.envs gen_final
      | NONE => T)
End

(* indexes and ranges: the source-to-flat compiler allocates names in order.
   however, evaluation order is different to compile order. each block of
   decs is compiled together, but evaluated one at a time, and evaluation may
   call Eval and jump to the processing of another block.
   so, index parameters (idx, end_idx, others) and fin_idx:
     - idx .. end_idx are the indices used in this block
     - fin_idx is the final state after all completed compilation, so the
        indices after fin_idx are still available
       + fin_idx changes with each Eval, so we keep it out of the index tuple
         to make the invariant (and inductive hyps) easier to instantiate
     - other blocks may be on the stack of dec blocks being evaluated
   all of those blocks of indices are disjoint, and they are also disjoint
   from those indices that have actually been initialised. *)
Definition idx_range_rel_def:
  idx_range_rel interp genv s_n_ts s_n_en s_eval idxs ⇔
    ?idx end_idx fin_idx other_blocks.
    idxs = (idx, end_idx, other_blocks) ∧
    (case src_orac_next_cfg interp s_eval of NONE => T
        | SOME c => fin_idx = c.next) ∧
    idx_prev end_idx fin_idx ∧
    ALL_DISJOINT [idx_block idx end_idx; idx_final_block fin_idx; other_blocks;
        genv_allocated_idxs genv] ∧
    (!cn t pos. t ≥ s_n_ts ⇒ TypeStamp cn t pos ∉ FRANGE genv.c) ∧
    (!cn. cn ≥ s_n_en ⇒ ExnStamp cn ∉ FRANGE genv.c)
End

(* in eval mode, the length of the allocated globals space will end at the
   next vidx available for the next compilation. if no eval config, we've
   lost that information, but the prior end index will be before *)
Definition fin_idx_match_def:
  fin_idx_match len end_idx next_cfg = (case next_cfg of
    | NONE => end_idx.vidx <= len
    | SOME c => c.next.vidx = len)
End

Definition eval_ref_inv_def:
  eval_ref_inv first_global first_ref <=>
  first_global = [SOME (Loc T 0)] /\
  ?v. first_ref = [Refv v]
End

Definition invariant_def:
  invariant interp g gen genv idxs s s_i1 ⇔
    genv_c_ok genv.c ∧
    genv_c_tys_ok genv.c genv.tys ∧
    s_rel genv s s_i1 ∧
    idx_range_rel interp genv s.next_type_stamp
         s.next_exn_stamp s.eval_state idxs ∧
    src_orac_invs interp g genv s.eval_state ∧
    orac_rel interp g s.eval_state s_i1.eval_config ∧
    genv.v = s_i1.globals ∧
    eval_ref_inv (TAKE 1 s_i1.globals) (TAKE 1 s_i1.refs) ∧
    env_gen_inv gen ∧
    fin_idx_match (LENGTH s_i1.globals) (FST (SND idxs))
        (src_orac_next_cfg interp s.eval_state)
End

(* subsequent oracle config will still have the previous envs in store *)
Definition orac_config_envs_subspt_def:
  orac_config_envs_subspt interp es1 es2 ⇔
    OPTREL (\c c'.  subspt c.envs.env_gens c'.envs.env_gens)
    (src_orac_next_cfg interp es1)
    (src_orac_next_cfg interp es2)
End

Theorem orac_config_envs_subspt_trans:
  orac_config_envs_subspt interp es1 es2 ∧
  orac_config_envs_subspt interp es2 es3 ⇒
  orac_config_envs_subspt interp es1 es3
Proof
  simp [orac_config_envs_subspt_def, OPTREL_def]
  \\ rw [] \\ fs []
  \\ metis_tac [subspt_trans]
QED

Theorem orac_config_envs_subspt_refl:
  orac_config_envs_subspt interp es1 es1
Proof
  simp [orac_config_envs_subspt_def]
QED

(* this relation holds over any successful evaluate or evaluate_decs
   - the eval generation stack will be back to the same generation
*)
Definition eval_state_call_rel_def:
  eval_state_call_rel es1 es2 ⇔
    (case es1 of
      | SOME (EvalOracle s1) => ?s2. es2 = SOME (EvalOracle s2) /\
        s2.generation = s1.generation /\
        LENGTH s1.envs <= LENGTH s2.envs /\
        (!i. i < s1.generation ==> EL i s2.envs = EL i s1.envs)
      | _ => T)
End

Theorem eval_state_call_rel_trans:
  eval_state_call_rel es1 es2 /\ eval_state_call_rel es2 es3 ==>
  eval_state_call_rel es1 es3
Proof
  fs [eval_state_call_rel_def]
  \\ every_case_tac \\ fs []
  \\ rw []
QED

Theorem eval_state_call_rel_refl:
  eval_state_call_rel es1 es1
Proof
  fs [eval_state_call_rel_def]
  \\ every_case_tac \\ fs []
QED

Definition orac_forward_rel_def:
  orac_forward_rel interp es1 es2 <=>
  orac_config_envs_subspt interp es1 es2 /\
  eval_state_call_rel es1 es2
End

Theorem orac_forward_rel_trans:
  orac_forward_rel interp es1 es2 /\ orac_forward_rel interp es2 es3 ==>
  orac_forward_rel interp es1 es3
Proof
  metis_tac [orac_forward_rel_def, orac_config_envs_subspt_trans,
    eval_state_call_rel_trans]
QED

Theorem orac_forward_rel_refl[simp]:
  orac_forward_rel interp es1 es1
Proof
  fs [orac_forward_rel_def, orac_config_envs_subspt_refl,
    eval_state_call_rel_refl]
QED

Theorem env_all_rel_global_env_inv[local]:
  env_all_rel genv comp_map env flat_env ⇒
  global_env_inv genv comp_map UNIV env
Proof
  rw [env_all_rel_cases, lookup_env_rel_def, v_rel_global_eqn] >>
  drule_all nsAll2_nsLookup1
  >- (
    disch_then (qx_choose_then `compiled_name` strip_assume_tac) >>
    Cases_on `compiled_name` >> fs [lookup_var_rel_def] >>
    metis_tac []) >>
  simp [EXISTS_PROD]
QED

Theorem MAP_FST_compile_pes[local]:
  ∀pes. MAP FST (compile_pes t comp_map pes) = MAP (compile_pat comp_map o FST) pes
Proof
  Induct \\ simp [compile_exp_def, FORALL_PROD]
  \\ qx_genl_tac [‘p’, ‘g’, ‘e’] \\ Cases_on ‘g’ \\ simp [compile_exp_def]
QED

Theorem can_pmatch_all_compile_pes:
  can_pmatch_all env.c st.refs (MAP FST pes) v /\
  invariant interp g gen genv idxs st s_i1 /\
  env_all_rel genv comp_map env env_i1 /\
  v_rel genv v v' ==>
  can_pmatch_all s_i1 (MAP FST (compile_pes t comp_map pes)) v'
Proof
  simp [MAP_FST_compile_pes]
  \\ Induct_on `pes`
  \\ fs [can_pmatch_all_def,FORALL_PROD]
  \\ rw []
  \\ fs [can_pmatch_all_def, semanticPrimitivesTheory.can_pmatch_all_def]
  \\ rename1 `semanticPrimitives$pmatch env.c st.refs pattern v [] ≠ Match_type_error`
  \\ imp_res_tac env_all_rel_global_env_inv
  \\ fs [invariant_def, env_all_rel_cases]
  \\ `∃res. semanticPrimitives$pmatch env.c st.refs pattern v [] = res`
       by simp []
  \\ drule_then drule (pmatch |> CONJUNCT1)
  \\ rpt (disch_then drule)
  \\ disch_then (qsubterm_then `pmatch _ _ _ _` mp_tac)
  \\ simp [evalSemTheory.state_component_equality, v_rel_rules]
  \\ rw []
  \\ imp_res_tac match_result_rel_imp \\ fs [match_result_rel_def]
QED

val s = mk_var("s",
  ``evalSem$evaluate`` |> type_of |> strip_fun |> #1 |> el 1
  |> type_subst[alpha |-> ``:'ffi``]);

Theorem invariant_globals:
  invariant interp g gen genv idxs s s_i1 ==> s_i1.globals = genv.v
Proof
  simp [invariant_def]
QED

Theorem invariant_genv_c_ok:
  invariant interp g gen genv idxs s s_i1 ==> genv_c_ok genv.c
Proof
  simp [invariant_def]
QED

Theorem invariant_change_clock:
   invariant interp g gen genv env st1 st2 ⇒
   invariant interp g gen genv env (st1 with clock := k) (st2 with clock := k)
Proof
  srw_tac[][invariant_def] >> full_simp_tac(srw_ss())[s_rel_cases]
QED

Theorem invariant_dec_clock:
   invariant interp g gen genv env st1 st2 ⇒
   st1.clock = st2.clock ∧
   invariant interp g gen genv env (dec_clock st1) (dec_clock st2)
Proof
  simp [invariant_def, dec_clock_def, evalSemTheory.dec_clock_def]
  \\ simp [s_rel_cases]
QED

Theorem evaluate_Bool:
  s_rel genv s s' ∧ genv_c_ok genv.c ==>
  evaluate env s' [Bool t b] = (s', Rval [Boolv b])
Proof
  rw [s_rel_cases, Bool_def]
  \\ simp [evaluate_def]
  \\ fs [genv_c_ok_def, has_bools_def, FDOM_FLOOKUP]
  \\ simp [backend_commonTheory.bool_to_tag_def, Boolv_def]
  \\ every_case_tac
QED

Theorem Boolv_11:
  (Boolv b = Boolv b') = (b = b')
Proof
  simp [Boolv_def] \\ every_case_tac \\ EVAL_TAC
QED

Theorem opt_case_bool_eq[local]:
  option_CASE opt nc scc <=> (opt = NONE /\ nc) \/ (?x. opt = SOME x /\ scc x)
Proof
  Cases_on `opt` \\ simp []
QED

Theorem bind_locals_fold_msBind:
  msBind nm (Local t nm) (bind_locals ts locals v_map) =
  bind_locals (t :: ts) (nm :: locals) v_map
Proof
  simp [bind_locals_def, msBindList_def]
QED

Theorem compile_decs_acc_idx_prev[local]:
  (!t n next env envs d n' next' env' envs' ds_i1.
    source_to_flat$compile_dec t n next env envs d = (n', next', env', envs', ds_i1)
    ⇒
    idx_prev next next') ∧
  (!t n next env envs ds acc n' next' env' envs' ds_i1.
    compile_decs_acc t n next env envs ds acc = (n', next', env', envs', ds_i1)
    ⇒
    idx_prev next next')
Proof
  ho_match_mp_tac compile_decs_acc_ind
  \\ rw [compile_decs_acc_def, idx_prev_def]
  \\ rw []
  \\ rpt (pairarg_tac \\ fs [])
  \\ gvs [CaseEq "option", CaseEq "prod", CaseEq "var_name"]
QED

Theorem compile_decs_idx_prev:
  !t n next env envs ds n' next' env' envs' ds_i1.
    compile_decs t n next env envs ds = (n', next', env', envs', ds_i1)
    ⇒
    idx_prev next next'
Proof
  rw [compile_decs_def]
  \\ drule (cj 2 compile_decs_acc_idx_prev)
  \\ simp []
QED

Theorem inc_compile_prog_idx_prev:
  inc_compile_prog env_id c0 decs = (c1, fdecs) ==>
  idx_prev c0.next c1.next
Proof
  simp [inc_compile_prog_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ drule compile_decs_idx_prev
  \\ rw []
  \\ simp []
QED

Theorem compile_decs_acc_generation[local]:
  (!t n next env envs d n' next' env' envs' ds_i1.
    source_to_flat$compile_dec t n next env envs d = (n', next', env', envs', ds_i1)
    ⇒
    envs'.generation = envs.generation) ∧
  (!t n next env envs ds acc n' next' env' envs' ds_i1.
    compile_decs_acc t n next env envs ds acc = (n', next', env', envs', ds_i1)
    ⇒
    envs'.generation = envs.generation)
Proof
  ho_match_mp_tac compile_decs_acc_ind
  \\ rw [compile_decs_acc_def]
  \\ rw []
  \\ rpt (pairarg_tac \\ fs [])
  \\ gvs [CaseEq "option", CaseEq "prod", CaseEq "var_name"]
QED

Theorem compile_decs_generation:
  !t n next env envs ds n' next' env' envs' ds_i1.
    compile_decs t n next env envs ds = (n', next', env', envs', ds_i1)
    ⇒
    envs'.generation = envs.generation
Proof
  rw [compile_decs_def]
  \\ drule (cj 2 compile_decs_acc_generation)
  \\ simp []
QED

Theorem compile_decs_acc_env_gen_inv[local]:
  (!t n next env envs d n' next' env' envs' ds_i1.
    source_to_flat$compile_dec t n next env envs d = (n', next', env', envs', ds_i1) ∧
    env_gen_inv envs
    ⇒
    env_gen_inv envs' ∧
    subspt envs.envs envs'.envs) ∧
  (!t n next env envs ds acc n' next' env' envs' ds_i1.
    compile_decs_acc t n next env envs ds acc = (n', next', env', envs', ds_i1) ∧
    env_gen_inv envs
    ⇒
    env_gen_inv envs' ∧
    subspt envs.envs envs'.envs)
Proof
  ho_match_mp_tac compile_decs_acc_ind
  \\ rw [compile_decs_acc_def]
  \\ rw []
  \\ rpt (pairarg_tac \\ fs [])
  \\ gvs [CaseEq "option", CaseEq "prod", CaseEq "var_name"]
  \\ fs [env_gen_inv_def]
  \\ fsrw_tac [SATISFY_ss] [subspt_trans]
  \\ rw [subspt_def, lookup_insert]
  \\ imp_res_tac SUBSET_IMP
  \\ fs []
  \\ drule_then irule SUBSET_TRANS
  \\ irule pred_setTheory.COUNT_MONO
  \\ fs []
QED

Theorem compile_decs_env_gen_inv:
  !t n next env envs ds n' next' env' envs' ds_i1.
    compile_decs t n next env envs ds = (n', next', env', envs', ds_i1) ∧
    env_gen_inv envs
    ⇒
    env_gen_inv envs' ∧
    subspt envs.envs envs'.envs
Proof
  rw [compile_decs_def]
  \\ drule_all (cj 2 compile_decs_acc_env_gen_inv)
  \\ simp []
QED

Theorem v_rel_eqns_non_global[local] =
  v_rel_eqns |> BODY_CONJUNCTS
    |> filter (null o find_terms (can (match_term ``global_env_inv``)) o concl)
    |> map GEN_ALL |> LIST_CONJ

Theorem ALL_DISJOINT_SUBSETS:
  !xs ys. ALL_DISJOINT xs ∧ LIST_REL (\x y. y ⊆ x) xs ys ⇒
  ALL_DISJOINT ys
Proof
  rw [ALL_DISJOINT_DEF, LIST_REL_EL_EQN]
  \\ fs [EXTENSION, SUBSET_DEF]
  \\ metis_tac []
QED

Theorem ALL_DISJOINT_MOVE:
  ! i j mv_set xs ys. ALL_DISJOINT xs ∧
  ys = LUPDATE (EL i xs DIFF mv_set) i (LUPDATE (EL j xs UNION mv_set) j xs) ∧
  mv_set ⊆ EL i xs ∧
  i < LENGTH xs ∧
  j < LENGTH xs
  ⇒
  ALL_DISJOINT ys
Proof
  rw [ALL_DISJOINT_DEF, LIST_REL_EL_EQN, EL_LUPDATE]
  \\ rw []
  \\ fs [EXTENSION, SUBSET_DEF]
  \\ metis_tac []
QED

Theorem idx_range_shrink:
  idx_range_rel i genv nts nes eval_config (l_idx, r_idx, etc) ∧
  idx_prev l_idx l_idx' ∧ idx_prev l_idx' r_idx
  ⇒
  idx_range_rel i genv nts nes eval_config (l_idx', r_idx, etc)
Proof
  rw [idx_range_rel_def]
  \\ TRY asm_exists_tac
  \\ simp []
  \\ drule_then irule ALL_DISJOINT_SUBSETS
  \\ simp [SUBSET_DEF]
  \\ simp [idx_block_def]
  \\ fs [idx_prev_def]
  \\ rw []
QED

Theorem invariant_idx_range_shrink:
  invariant interp g gen genv (l_idx, r_idx, etc) st st' ∧
  idx_prev l_idx l_idx' ∧ idx_prev l_idx' r_idx
  ⇒
  invariant interp g gen genv (l_idx', r_idx, etc) st st'
Proof
  simp [invariant_def]
  \\ metis_tac [idx_range_shrink]
QED

Theorem invariant_idx_range_shrink_gen:
  invariant interp g gen genv (l_idx, r_idx, etc) st st' ∧
  idx_prev l_idx l_idx' ∧ idx_prev l_idx' r_idx ∧
  (env_gen_inv gen ⇒ env_gen_inv gen')
  ⇒
  invariant interp g gen' genv (l_idx', r_idx, etc) st st'
Proof
  rw [invariant_def]
  \\ metis_tac [idx_range_shrink]
QED

Theorem pmatch_invariant:
  invariant interp g gen genv idxs st st' ∧
  env_all_rel genv comp_map2 env env' ∧
  comp_map2.c = comp_map.c ∧
  v_rel genv v v' ⇒
  match_result_rel genv [] (pmatch env.c st.refs p v [])
    (pmatch st' (compile_pat comp_map p) v' [])
Proof
  rw [invariant_def]
  \\ imp_res_tac env_all_rel_global_env_inv
  \\ `?res. pmatch env.c st.refs p v [] = res` by simp []
  \\ drule_then drule (CONJUNCT1 pmatch)
  \\ simp [evalSemTheory.state_component_equality]
  \\ disch_then irule
  \\ simp [v_rel_eqns]
  \\ fs [env_all_rel_cases]
  \\ metis_tac []
QED

Theorem evaluate_make_varls[local]:
  !n t idx vars g g' s env vals len.
    s.globals = g ++ REPLICATE len NONE ++ g' ∧
    LENGTH g = idx ∧
    LENGTH vals = LENGTH vars ∧
    len = LENGTH vars ∧
    (!n. n < LENGTH vals ⇒ ALOOKUP env.v (EL n vars) = SOME (EL n vals))
    ⇒
    flatSem$evaluate env s [make_varls n t idx vars] =
    (s with globals := g ++ MAP SOME vals ++ g', Rval [flatSem$Conv NONE []])
Proof
  ho_match_mp_tac make_varls_ind >>
  rw [make_varls_def, evaluate_def]
  >- fs [state_component_equality]
  >- (
    every_case_tac >>
    fs [] >>
    rfs [do_app_def, state_component_equality, ALOOKUP_NONE] >>
    rw []
    >- (
      imp_res_tac ALOOKUP_MEM >>
      fs [MEM_MAP] >>
      metis_tac [FST])
    >- (
      fs [EL_APPEND_EQN] >>
      `1 = SUC 0` by decide_tac >>
      full_simp_tac bool_ss [REPLICATE] >>
      fs []) >>
    `LENGTH g ≤ LENGTH g` by rw [] >>
    imp_res_tac LUPDATE_APPEND2 >>
    full_simp_tac std_ss [GSYM APPEND_ASSOC] >>
    `1 = SUC 0` by decide_tac >>
    full_simp_tac bool_ss [REPLICATE] >>
    fs [LUPDATE_compute] >>
    imp_res_tac ALOOKUP_MEM >>
    fs [] >>
    rw [] >>
    Cases_on `vals` >>
    fs [Unitv_def]) >>
  every_case_tac >>
  fs [] >>
  rfs [do_app_def, state_component_equality, ALOOKUP_NONE]
  >- (
    first_x_assum (qspec_then `0` mp_tac) >>
    simp [] >>
    CCONTR_TAC >>
    fs [] >>
    imp_res_tac ALOOKUP_MEM >>
    fs [MEM_MAP] >>
    metis_tac [FST])
  >- fs [EL_APPEND_EQN] >>
  `env with v updated_by opt_bind NONE v = env`
  by rw [environment_component_equality, miscTheory.opt_bind_def] >>
  rw [] >>
 `LENGTH g ≤ LENGTH g` by rw [] >>
  imp_res_tac LUPDATE_APPEND2 >>
  full_simp_tac std_ss [GSYM APPEND_ASSOC] >>
  fs [LUPDATE_compute] >>
  first_x_assum (qspecl_then [`g++[SOME x']`, `g'`, `q`, `env`, `TL vals`] mp_tac) >>
  simp [] >>
  Cases_on `vals` >>
  fs [] >>
  impl_tac
  >- (
    rw [] >>
    first_x_assum (qspec_then `n+1` mp_tac) >>
    simp [GSYM ADD1]) >>
  first_x_assum (qspec_then `0` mp_tac) >>
  rw [state_component_equality]
QED

Theorem EL_APPEND_IF:
  EL i (xs ++ ys) = if i < LENGTH xs then EL i xs else EL (i - LENGTH xs) ys
Proof
  rw [EL_APPEND1, EL_APPEND2]
QED

Theorem ALL_DISJOINT_elem:
  !x i. ALL_DISJOINT xs ∧
  i < LENGTH xs ∧
  x ∈ EL i xs ⇒
  EVERY I (MAPi (\j y. j = i ∨ x ∉ y) xs)
Proof
  simp [ALL_DISJOINT_DEF, EVERY_EL, EXTENSION]
  \\ metis_tac []
QED

Theorem subglobals_NONE:
  subglobals (REPLICATE n NONE) g <=> n <= LENGTH g
Proof
  csimp [subglobals_def, EL_REPLICATE]
QED

Theorem EL_add_SOME_SOME[local]:
  EL i (pre ++ MAP SOME xs ++ post) <> NONE <=>
  (EL i (pre ++ REPLICATE (LENGTH xs) NONE ++ post) <> NONE ∨
    (LENGTH pre <= i ∧ i < LENGTH pre + LENGTH xs))
Proof
  simp [EL_APPEND_IF]
  \\ rw []
  \\ fs [EL_MAP]
QED

Theorem ALOOKUP_alloc_defs_EL[local]:
  !funs l n m.
    ALL_DISTINCT (MAP (λ(x,y,z). x) funs) ∧
    n < LENGTH funs
    ⇒
    ∃tt.
    ALOOKUP (alloc_defs m l (MAP FST (REVERSE funs))) (EL n (MAP FST funs)) =
      SOME (Glob tt (l + LENGTH funs − (n + 1)) NoInfo)
Proof
  gen_tac >>
  Induct_on `LENGTH funs` >>
  rw [] >>
  Cases_on `REVERSE funs` >>
  fs [alloc_defs_def] >>
  rw []
  >- (
    `LENGTH funs = n + 1` suffices_by decide_tac >>
    rfs [EL_MAP] >>
    `funs = REVERSE (h::t)` by metis_tac [REVERSE_REVERSE] >>
    fs [] >>
    rw [] >>
    CCONTR_TAC >>
    fs [] >>
    `n < LENGTH t` by decide_tac >>
    fs [EL_APPEND1, FST_triple] >>
    fs [ALL_DISTINCT_APPEND, MEM_MAP, FORALL_PROD] >>
    fs [MEM_EL, EL_REVERSE] >>
    `PRE (LENGTH t - n) < LENGTH t` by decide_tac >>
    fs [METIS_PROVE [] ``~x ∨ y ⇔ x ⇒ y``] >>
    metis_tac [FST, pair_CASES, PAIR_EQ])
  >- (
    `funs = REVERSE (h::t)` by metis_tac [REVERSE_REVERSE] >>
    fs [] >>
    rw [] >>
    Cases_on `n = LENGTH t` >>
    fs [EL_APPEND2] >>
    `n < LENGTH t` by decide_tac >>
    fs [EL_APPEND1, ADD1] >>
    first_x_assum (qspec_then `REVERSE t` mp_tac) >>
    simp [] >>
    fs [ALL_DISTINCT_APPEND, ALL_DISTINCT_REVERSE, MAP_REVERSE]>>
    disch_then(qspec_then`l+1` assume_tac)>>fs[])
QED

Theorem ALOOKUP_alloc_defs[local]:
  !env x v l tt.
    ALOOKUP (REVERSE env) x = SOME v
    ⇒
    ∃n t.
      ALOOKUP (alloc_defs tt l (MAP FST (REVERSE env))) x = SOME (Glob t (l + n) NoInfo) ∧
      n < LENGTH (MAP FST env) ∧
      EL n (REVERSE (MAP SOME (MAP SND env))) = SOME v
Proof
  Induct_on `env` >>
  rw [ALOOKUP_APPEND, alloc_defs_append] >>
  every_case_tac >>
  fs [alloc_defs_def]
  >- (
    PairCases_on `h` >>
    fs [EL_APPEND_EQN])
  >- (
    PairCases_on `h` >>
    fs [] >>
    first_x_assum drule >>
    disch_then (qspecl_then [`l`,`tt`] mp_tac) >>
    rw [])
  >- (
    PairCases_on `h` >>
    fs [] >>
    rw [] >>
    fs [ALOOKUP_NONE, MAP_REVERSE] >>
    drule ALOOKUP_MEM >>
    rw [] >>
    `MEM h0 (MAP FST (alloc_defs tt l (REVERSE (MAP FST env))))`
      by (rw [MEM_MAP] >> metis_tac [FST]) >>
    fs [fst_alloc_defs])
  >- (
    first_x_assum drule >>
    disch_then (qspecl_then [`l`,`tt`] mp_tac) >>
    rw [EL_APPEND_EQN])
QED

Theorem global_env_inv_extend[local]:
  !pat_env genv pat_env' tt g1 g2.
    env_rel genv (alist_to_ns pat_env) pat_env' ∧
    genv.v = g1 ⧺ MAP SOME (REVERSE (MAP SND pat_env')) ⧺ g2 ∧
    ALL_DISTINCT (MAP FST pat_env)
    ⇒
    global_env_inv genv
      <|c := msEmpty;
        v := alist_to_ms (alloc_defs tt (LENGTH g1) (REVERSE (MAP FST pat_env')))|>
      ∅
      <|v := alist_to_ns pat_env; c := nsEmpty|>
Proof
  rw [v_rel_global_eqn, extend_dec_env_def, extend_env_def,
      nsLookup_nsAppend_some, nsLookup_alist_to_ns_some] >>
  rfs [Once (GSYM alookup_distinct_reverse)] >>
  drule ALOOKUP_alloc_defs >>
  disch_then (qspecl_then [`LENGTH g1`, `tt`] strip_assume_tac) >>
  drule env_rel_dom >>
  fs [env_rel_el] >>
  rw [] >>
  fs [MAP_REVERSE, PULL_EXISTS] >>
  rw [EL_APPEND_EQN] >>
  rw [EL_REVERSE, EL_MAP] >>
  irule v_rel_weak >>
  qexists_tac `genv` >>
  rw [subglobals_def] >>
  fs [EL_APPEND_EQN] >>
  rw [] >>
  fs [EL_REPLICATE] >>
  rfs [EL_REVERSE, EL_MAP] >>
  rw []
QED

Theorem LIST_REL_sv_rel_weak:
  LIST_REL (sv_rel genv) vs vs' ∧
  subglobals genv.v genv'.v ∧
  genv.c ⊑ genv'.c ∧
  genv.tys ⊑ genv'.tys ⇒
  LIST_REL (sv_rel genv') vs vs'
Proof
  rw []
  \\ irule LIST_REL_mono
  \\ simp [Once CONJ_COMM]
  \\ asm_exists_tac
  \\ rw []
  \\ drule_then irule sv_rel_weak
  \\ simp []
QED

Theorem idx_range_rel_v_REPLICATE_NONE:
  idx_range_rel interp genv nts nes eval_state (idx, end_idx, others) ∧
  fin_idx_match (LENGTH genv.v) end_idx
        (src_orac_next_cfg interp eval_state) ∧
  n + idx.vidx <= end_idx.vidx
  ==>
  ?pre post. genv.v = pre ++ REPLICATE n NONE ++ post ∧
    LENGTH pre = idx.vidx
Proof
  rw [idx_range_rel_def]
  \\ qexists_tac `TAKE idx.vidx genv.v`
  \\ qexists_tac `DROP (idx.vidx + n) genv.v`
  \\ fs [idx_prev_def]
  \\ `idx.vidx + n <= LENGTH genv.v`
    by (every_case_tac \\ fs [fin_idx_match_def])
  \\ qsuff_tac `!i. idx.vidx <= i /\ i < n + idx.vidx ==> EL i genv.v = NONE`
  >- (
    REWRITE_TAC [GSYM LIST_REL_eq, LIST_REL_EL_EQN]
    \\ simp [EL_APPEND_IF]
    \\ rw [] \\ rw []
    \\ simp [EL_TAKE, EL_REPLICATE, EL_DROP]
  )
  \\ rw []
  \\ qspecl_then [`(i, Idx_Var)`, `0`] drule ALL_DISJOINT_elem
  \\ simp [idx_block_def, genv_allocated_idxs_def, DISJ_EQ_IMP]
QED

Theorem invariant_make_varls:
  invariant interp g gen genv (idx, end_idx, others) st st' ∧
  idx.vidx = vidx ∧
  idx.vidx + LENGTH vars <= end_idx.vidx ∧
  vars = REVERSE (MAP FST env.v) ∧
  ALL_DISTINCT (MAP FST env.v)
  ⇒
  ?genv' st''.
  evaluate env st' [make_varls n t vidx vars] = (st'', Rval [Unitv]) ∧
  invariant interp g gen genv' (idx with vidx := idx.vidx + LENGTH vars, end_idx, others)
    st st'' ∧
  genv'.c = genv.c ∧
  genv'.tys = genv.tys ∧
  subglobals genv.v genv'.v ∧
  (!env1 tt. env_rel genv' (alist_to_ns env1) env.v ⇒
    global_env_inv genv'
      <|c := msEmpty;
        v := alist_to_ms (alloc_defs tt vidx (REVERSE (MAP FST env.v)))|>
      ∅
      <|v := alist_to_ns env1; c := nsEmpty|>
  )
Proof
  rw []
  \\ Cases_on `env.v = []`
  >- (
    fs [make_varls_def, evaluate_def, Unitv_def]
    \\ simp [Q.prove (`n with vidx := n.vidx = n`,
        simp [next_indices_component_equality])]
    \\ asm_exists_tac
    \\ rw [subglobals_refl, alloc_defs_def]
    \\ fs [env_rel_LIST_REL]
    \\ simp [v_rel_global_eqn]
  )
  \\ fs [invariant_def]
  \\ drule idx_range_rel_v_REPLICATE_NONE
  \\ fs [LENGTH_REVERSE]
  \\ disch_then drule
  \\ rw []
  \\ drule_then drule evaluate_make_varls
  \\ disch_then (qsubterm_then `evaluate _ _ _ ` mp_tac)
  \\ disch_then (qspec_then `REVERSE (MAP SND env.v)` mp_tac)
  \\ simp []
  \\ impl_tac
  >- (
    rw []
    \\ simp [GSYM MAP_REVERSE, EL_MAP, EL_REVERSE]
    \\ simp [ALOOKUP_ALL_DISTINCT_EL]
  )
  \\ rw []
  \\ simp [Unitv_def]
  \\ qexists_tac `genv with v :=
    pre ++ MAP SOME (REVERSE (MAP SND env.v)) ++ post`
  \\ simp [subglobals_refl_append, subglobals_NONE]
  \\ rpt conj_tac
  >- (
    fs [s_rel_cases]
    \\ drule_then irule LIST_REL_sv_rel_weak
    \\ simp [subglobals_refl_append, subglobals_NONE]
  )
  >- (
    fs [idx_range_rel_def]
    \\ TRY asm_exists_tac
    \\ simp [genv_allocated_idxs_def, EL_add_SOME_SOME]
    \\ drule_then irule (Q.SPECL [`0`, `3`] ALL_DISJOINT_MOVE)
    \\ simp []
    \\ qexists_tac `{(i, Idx_Var) | idx.vidx <= i /\ i < idx.vidx + LENGTH env.v}`
    \\ simp [LUPDATE_compute]
    \\ simp [EXTENSION, FORALL_PROD, idx_types_FORALL, idx_block_def,
        SUBSET_DEF, genv_allocated_idxs_def]
    \\ rw []
    \\ EQ_TAC \\ rw []
    \\ simp []
  )
  >- (
    drule_then irule src_orac_invs_weak
    \\ simp [subglobals_refl_append, subglobals_NONE]
  )
  >- (
    fs [TAKE_APPEND, eval_ref_inv_def]
    \\ Cases_on `pre` \\ fs []
    \\ fs [Q.ISPEC `0 : num` EQ_SYM_EQ]
    \\ Cases_on `env.v` \\ fs []
  )
  >- (
    fs [fin_idx_match_def]
  )
  >- (
    rw []
    \\ qpat_assum `LENGTH _ = _.vidx` (fn t => REWRITE_TAC [GSYM t])
    \\ irule global_env_inv_extend
    \\ imp_res_tac env_rel_dom
    \\ fs []
  )
QED

Theorem compile_funs_dom2:
  MAP FST (compile_funs t env funs) = MAP FST funs
Proof
  qspec_then `funs` mp_tac source_to_flatTheory.compile_funs_dom
  \\ simp [ELIM_UNCURRY, ETA_THM]
QED

Theorem genv_c_order_ok_extend[local]:
  genv_c_order_ok c ∧ genv_c_order_ok c_ext ∧
  (!cn arity stamp cn' arity' stamp'.
    FLOOKUP c_ext (cn,arity) = SOME stamp ∧
    FLOOKUP c (cn',arity') = SOME stamp' ∧ SND cn ≠ NONE ⇒
    SND cn ≠ SND cn') ⇒
  genv_c_order_ok (FUNION c c_ext)
Proof
  strip_tac >> simp_tac bool_ss [Once genv_c_order_ok_def] >>
  map_every qx_gen_tac [`tag1`, `tag2`, `tid`, `arity1`, `arity2`,
                       `name1`, `name2`, `ty`, `pos1`, `pos2`] >>
  strip_tac >> gvs [FLOOKUP_FUNION, option_case_eq]
  >- (
    qpat_x_assum `genv_c_order_ok c_ext`
      (qspecl_then [`tag1`, `tag2`, `tid`, `arity1`, `arity2`,
                    `name1`, `name2`, `ty`, `pos1`, `pos2`] mp_tac o
       REWRITE_RULE [genv_c_order_ok_def]) >>
    simp [])
  >- (
    qpat_x_assum `∀cn arity stamp cn' arity' stamp'. _`
      (qspecl_then [`(tag1,SOME tid)`, `arity1`, `TypeStamp name1 ty pos1`,
                    `(tag2,SOME tid)`, `arity2`, `TypeStamp name2 ty pos2`] mp_tac) >>
    simp [])
  >- (
    qpat_x_assum `∀cn arity stamp cn' arity' stamp'. _`
      (qspecl_then [`(tag2,SOME tid)`, `arity2`, `TypeStamp name2 ty pos2`,
                    `(tag1,SOME tid)`, `arity1`, `TypeStamp name1 ty pos1`] mp_tac) >>
    simp []) >>
  qpat_x_assum `genv_c_order_ok c`
    (qspecl_then [`tag1`, `tag2`, `tid`, `arity1`, `arity2`,
                  `name1`, `name2`, `ty`, `pos1`, `pos2`] mp_tac o
     REWRITE_RULE [genv_c_order_ok_def]) >>
  simp []
QED

Theorem genv_c_ok_extend:
  genv_c_ok c ∧ genv_c_order_ok c_ext ∧
  (! cn arity stamp. FLOOKUP c_ext (cn, arity) = SOME stamp ⇒
    (same_type (ExnStamp 0) stamp <=> SND cn = NONE) ∧
    (! cn' arity' stamp'. FLOOKUP c_ext (cn', arity') = SOME stamp' ⇒
      (same_type stamp stamp' <=> ctor_same_type (SOME cn) (SOME cn')) ∧
      (stamp = stamp' ⇒ (cn = cn' ∧ arity = arity'))) ∧
    (! cn' arity' stamp'. FLOOKUP c (cn', arity') = SOME stamp' ⇒
      stamp <> stamp' ∧
      (SND cn <> NONE ⇒ SND cn <> SND cn') ∧
      (! s s' n pos pos'. stamp = TypeStamp s n pos ⇒
        stamp' <> TypeStamp s' n pos')))
  ⇒
  genv_c_ok (FUNION c c_ext)
Proof
  strip_tac >>
  `!cn arity stamp. FLOOKUP c (cn,arity) = SOME stamp ⇒
    (same_type (ExnStamp 0) stamp ⇔ SND cn = NONE)` by (
    rpt strip_tac >> drule_all genv_c_ok_exn >> simp []) >>
  `genv_c_order_ok (FUNION c c_ext)` by (
    irule genv_c_order_ok_extend >> fs [genv_c_ok_def] >> rpt strip_tac
    >- (
      qpat_x_assum `∀cn arity stamp. FLOOKUP c_ext (cn,arity) = SOME stamp ⇒ _`
        (qspecl_then [`cn`, `arity`, `stamp`] mp_tac) >>
      disch_then (strip_assume_tac o UNDISCH) >>
      qpat_x_assum `∀cn' arity' stamp'. FLOOKUP c (cn',arity') = SOME stamp' ⇒ _`
        (qspecl_then [`cn'`, `arity'`, `stamp'`] mp_tac) >>
      simp [])) >>
  fs [genv_c_ok_def] >> simp [FORALL_PROD] >> rpt conj_tac
  >- (
    fs [has_bools_def, FLOOKUP_FUNION])
  >- (
    fs [has_exns_def, FLOOKUP_FUNION])
  >- (
    fs [has_lists_def, FLOOKUP_FUNION])
  >- (
    rw [] >> fs [FLOOKUP_FUNION, option_case_eq, FORALL_PROD] >> res_tac >>
    fs [semanticPrimitivesTheory.ctor_same_type_def, same_type_def,
        ctor_same_type_def] >>
    fs [ctor_same_type_refl] >>
    Cases_on `stamp1` >> Cases_on `stamp2` >>
    fs [semanticPrimitivesTheory.ctor_same_type_def, same_type_def,
        ctor_same_type_def] >> rfs [])
  >- (
    rpt strip_tac >> fs [FLOOKUP_FUNION, option_case_eq, FORALL_PROD] >>
    res_tac >> fs [])
QED

Theorem genv_c_tys_ok_extend:
  genv_c_tys_ok c tys ∧
  genv_c_tys_ok c_ext tys_ext ∧
  DISJOINT (FDOM tys) (FDOM tys_ext)
  ⇒
  genv_c_tys_ok (FUNION c c_ext) (FUNION tys tys_ext)
Proof
  rw [genv_c_tys_ok_def]
  \\ res_tac
  \\ TRY (simp [FLOOKUP_FUNION] \\ NO_TAC)
  \\ drule_then (fn t => REWRITE_TAC [t]) FUNION_COMM
  \\ simp [FLOOKUP_FUNION]
QED

Theorem maybe_all_list_SOME:
  !xs ys. maybe_all_list xs = SOME ys ==> xs = MAP SOME ys
Proof
  Induct \\ simp [Once maybe_all_list_def]
  \\ rw []
  \\ every_case_tac
  \\ fs []
  \\ rveq \\ fs []
QED

Theorem some_f_inj_eq:
  INJ f UNIV UNIV /\ y = f x
  ==>
  (some x. y = f x) = SOME x
Proof
  DEEP_INTRO_TAC some_intro \\ fs[]
  \\ rw []
  \\ rfs [INJ_DEF]
QED

Theorem v_to_mlstring_rel:
  semanticPrimitives$v_to_mlstring bytes_v = SOME bytes /\
  v_rel genv bytes_v v' /\
  genv_c_ok genv.c ==>
  flatSem$v_to_mlstring v' = SOME bytes
Proof
  rw [semanticPrimitivesTheory.v_to_mlstring_def]
  \\ fs [AllCaseEqs()] \\ rveq
  \\ fs [v_rel_eqns]
  \\ rw [flatSemTheory.v_to_mlstring_def]
QED

Theorem v_to_word64_list_rel:
  v_to_word64_list words_v = SOME words /\
  v_rel genv words_v v' /\
  genv_c_ok genv.c ==>
  v_to_words v' = SOME words
Proof
  rw [v_to_word64_list_def]
  \\ fs [case_eq_thms]
  \\ drule_then drule v_to_list
  \\ drule maybe_all_list_SOME
  \\ rw [v_to_words_def]
  \\ simp []
  \\ irule some_f_inj_eq
  \\ simp [INJ_DEF, INJ_MAP_EQ_IFF]
  \\ fs [LIST_REL_EL_EQN, LIST_EQ_REWRITE]
  \\ rfs []
  \\ rw []
  \\ rpt (first_x_assum drule)
  \\ simp [v_to_word64_def, EL_MAP]
  \\ every_case_tac \\ simp [v_rel_eqns]
QED

Theorem inc_compile_prog_nonempty:
  inc_compile_prog env_id st decs = (st', fdecs) ==> fdecs ≠ []
Proof
  rw [inc_compile_prog_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
QED

Theorem src_orac_env_invs_lookup_env:
  lookup_env es env_id = SOME env /\
  src_orac_env_invs interp genv (SOME (EvalOracle es)) /\
  es.oracle 0 = (env_id,st_v,decs)
  ==>
  ? c x gen comp_map.
  (THE interp) st_v = SOME (c, x) /\
  lookup (FST env_id) c.envs.env_gens = SOME gen /\
  lookup (SND env_id) gen = SOME comp_map /\
  global_env_inv genv comp_map {} env /\
  env_domain_eq comp_map env
Proof
  PairCases_on `env_id`
  \\ rw [lookup_env_def, case_eq_thms]
  \\ fs [src_orac_invs_def, src_orac_env_invs_def, src_orac_next_cfg_def,
        src_orac_next_cfg_inner_def]
  \\ every_case_tac \\ fs []
  \\ rfs []
  \\ fs [oEL_THM]
  \\ rveq \\ fs []
  \\ first_x_assum (drule_then drule)
  \\ rw [] \\ simp []
QED

Theorem FST_SND_EQ_CASE[local]:
  FST = (\ (a, b). a) /\ SND = (\ (a, b). b)
Proof
  simp [FUN_EQ_THM, FORALL_PROD]
QED

Theorem step_1[local]:
  src_orac_step_invs interp g (SOME (EvalOracle es)) ==>
  ? i_f env_id0 st_v0 decs0 fdecs0 c0 x0 env_id1 st_v1 decs1 c1 x1.
  interp = SOME i_f /\
  es.oracle 0 = (env_id0, st_v0, decs0) /\
  es.oracle 1 = (env_id1, st_v1, decs1) /\
  i_f st_v0 = SOME (c0, x0) /\
  i_f st_v1 = SOME (c1, x1) /\
  inc_compile_prog env_id0 c0 (g decs0) = (c1, fdecs0) /\
  src_orac_next_cfg (SOME i_f) (SOME (EvalOracle es)) = SOME c0
Proof
  rw []
  \\ simp [PAIR_FST_SND_EQ, FST_SND_EQ_CASE]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ fs [src_orac_step_invs_def, EXISTS_PROD]
  \\ every_case_tac \\ fs []
  \\ res_tac
  \\ fs []
  \\ pairarg_tac \\ fs []
  \\ rfs []
  \\ fs []
  \\ simp [src_orac_next_cfg_def, src_orac_next_cfg_inner_def]
QED

Theorem subglobals_add_NONE:
  subglobals gs (gs ++ REPLICATE n NONE)
Proof
  simp [subglobals_def, EL_APPEND_IF]
QED

Theorem do_eval:
  !vs'.
  do_eval vs s.eval_state = SOME (env, decs, eval_state) /\
  invariant interp g gen genv idxs s t /\
  LIST_REL (v_rel genv) vs vs'
  ==>
  ?genv' env_id c decs' eval_config' c' idx end_idx fin_idx other.
  idxs = (idx, end_idx, other) /\
  do_eval (DROP 4 vs') t.eval_config = SOME (decs', eval_config', Unitv) /\
  LENGTH vs' = 6 /\
  inc_compile_prog env_id c decs = (c', decs') /\
  decs' <> [] /\
  invariant interp g <|next := 0; generation := c.envs.next; envs := LN|> genv'
    (c.next, c'.next, idx_block idx end_idx ∪ other)
    (s with <| eval_state := eval_state;
        ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle |>)
    (t with <| eval_config := eval_config';
        globals := t.globals ++ REPLICATE (c'.next.vidx - c.next.vidx) NONE;
        ptr_eq_oracle := shift_seq 1 t.ptr_eq_oracle |>)
  /\
  env_gen_rel <|next := 0; generation := c.envs.next; envs := LN|> eval_state /\
  (let (_, _, _, gen, _) = compile_decs [] 1 c.next
    (lookup_env_id env_id c.envs)
    <|next := 0; generation := c.envs.next; envs := LN|> decs in
    env_gen_future_rel interp gen eval_state) /\
  global_env_inv genv' (lookup_env_id env_id c.envs) ∅ env /\
  env_domain_eq (lookup_env_id env_id c.envs) env /\
  src_orac_next_cfg interp eval_state = SOME c' /\
  idx_prev end_idx c'.next /\
  genv.c ⊑ genv'.c /\
  genv.tys ⊑ genv'.tys /\
  subglobals genv.v genv'.v /\
  orac_config_envs_subspt interp s.eval_state eval_state ∧
  (case s.eval_state of SOME (EvalOracle s) =>
    ?s'. eval_state = SOME (EvalOracle s') /\
    s'.envs = (add_env_generation s).envs /\
    s'.generation = (add_env_generation s).generation
    | _ => F
  )
Proof
  rw [evalSemTheory.do_eval_def, do_eval_def]
  \\ fs [case_eq_thms, invariant_def]
  \\ rfs [CaseEq "eval_state"]
  \\ imp_res_tac orac_rel_SOME_eval
  \\ fs [orac_rel_def]
  \\ rveq \\ fs []
  \\ fs [source_eval_oracleProofTheory.do_eval_oracle_def]
  \\ fs [case_eq_thms] \\ rveq \\ fs []
  \\ rpt (pairarg_tac \\ fs [])
  \\ fs [case_eq_thms, pair_case_eq]
  \\ rveq \\ fs []
  \\ drule_then drule v_to_word64_list_rel
  \\ drule_then drule v_to_mlstring_rel
  \\ rw []
  \\ fs []
  \\ every_case_tac \\ fs []
  \\ PairCases_on `idxs` \\ fs []
  \\ imp_res_tac orac_rel_inner_def
  \\ fs [src_orac_invs_def]
  \\ drule step_1
  \\ rw []
  \\ fs [] \\ rfs []
  \\ drule inc_compile_prog_nonempty
  \\ rw []
  \\ goal_assum (first_assum o mp_then (Pat `inc_compile_prog _ _ _ = _`) mp_tac)
  \\ simp [EVAL ``(add_env_generation s).envs``,
        EVAL ``(add_env_generation s).generation``]
  \\ qmatch_goalsub_abbrev_tac `src_orac_next_cfg (SOME i_f) (SOME es2) = SOME c1`
  \\ `src_orac_next_cfg (SOME i_f) (SOME es2) = SOME c1`
    by (
    fs [src_orac_next_cfg_def, markerTheory.Abbrev_def, add_env_generation_def,
        src_orac_next_cfg_inner_def, shift_seq_def]
  )
  \\ fs []
  \\ imp_res_tac inc_compile_prog_idx_prev
  \\ fsrw_tac [SATISFY_ss] [idx_prev_trans]
  \\ qexists_tac `genv with
    <| v := genv.v ++ REPLICATE (c1.next.vidx - c0.next.vidx) NONE |>`
  \\ simp []
  \\ `subglobals t.globals (t.globals ++ REPLICATE (c1.next.vidx - c0.next.vidx) NONE)`
    by simp [subglobals_add_NONE]
  \\ simp [env_gen_inv_def]
  \\ rpt conj_tac
  >- (
    simp [shift_seq_def]
    \\ fs [orac_rel_inner_def]
    \\ first_x_assum (qspec_then `1` drule)
    \\ simp []
  )
  >- (
    fs [s_rel_cases]
    \\ drule_then irule LIST_REL_sv_rel_weak
    \\ simp []
  )
  >- (
    fs [idx_range_rel_def, genv_allocated_idxs_def,
        add_env_generation_def, idx_prev_refl]
    \\ qspecl_then [`0`, `2`] drule ALL_DISJOINT_MOVE
    \\ simp []
    \\ disch_then (qspec_then `idx_block idxs0 idxs1` mp_tac)
    \\ rw [LUPDATE_compute]
    \\ qspecl_then [`1`, `0`] drule ALL_DISJOINT_MOVE
    \\ disch_then (qspec_then `idx_block c0.next c1.next` mp_tac)
    \\ simp [LUPDATE_compute]
    \\ impl_tac
    >- (
      simp [idx_block_def, idx_final_block_def]
      \\ simp [SUBSET_DEF, PULL_EXISTS]
    )
    \\ rw []
    \\ csimp [EL_APPEND_IF, bool_case_eq, EL_REPLICATE]
    \\ drule_then irule ALL_DISJOINT_SUBSETS
    \\ simp [SUBSET_DEF, PULL_EXISTS, EL_APPEND_IF, bool_case_eq]
    \\ simp [idx_final_block_def, idx_block_def]
    \\ fs [idx_prev_def, idx_types_FORALL, FORALL_PROD]
  )
  >- (
    fs [markerTheory.Abbrev_def, add_env_generation_def]
    \\ fs [src_orac_step_invs_def, shift_seq_def]
    \\ rw []
    \\ res_tac
    \\ fs [GSYM SUC_ADD_SYM]
  )
  >- (
    fs [markerTheory.Abbrev_def, add_env_generation_def]
    \\ fs [src_orac_env_invs_def]
    \\ simp [src_orac_next_cfg_def, src_orac_next_cfg_inner_def, shift_seq_def]
    \\ imp_res_tac inc_compile_prog_env_submap
    \\ rfs []
    \\ rveq \\ fs []
    \\ rw [EL_APPEND_IF]
    >- (
      fs [inc_compile_prog_def]
      \\ rpt (pairarg_tac \\ fs [])
      \\ rveq \\ fs []
    )
    >- (
      res_tac
      \\ imp_res_tac subspt_lookup
      \\ fs []
      \\ drule_then irule global_env_inv_weak
      \\ simp []
    )
    >- (
      rfs [EL_CONS_IF]
    )
  )
  >- (
    fs [src_orac_gen_inv_def, markerTheory.Abbrev_def, add_env_generation_def]
  )
  >- (
    fs [markerTheory.Abbrev_def, add_env_generation_def, orac_rel_inner_def]
    \\ qexists_tac `s_compiler`
    \\ rw [shift_seq_def]
    \\ fsrw_tac [SATISFY_ss] []
  )
  >- (
    Cases_on `t.globals` \\ fs [eval_ref_inv_def]
  )
  >- (
    fs [fin_idx_match_def, idx_prev_def]
  )
  >- (
    fs [markerTheory.Abbrev_def, add_env_generation_def, env_gen_rel_def]
    \\ rveq \\ fs []
    \\ simp [EL_APPEND_IF]
    \\ fs [src_orac_env_invs_def]
  )
  >- (
    fs [inc_compile_prog_def, markerTheory.Abbrev_def, add_env_generation_def]
    \\ rpt (pairarg_tac \\ fs [])
    \\ simp [env_gen_future_rel_def, src_orac_next_cfg_def]
    \\ rfs [src_orac_next_cfg_def]
    \\ rveq \\ fs []
    \\ imp_res_tac compile_decs_generation
    \\ fs []
    \\ simp [subspt_def, lookup_insert, bool_case_eq]
    \\ imp_res_tac compile_decs_env_gen_inv
    \\ fs [env_gen_inv_def]
    \\ rw []
    \\ imp_res_tac SUBSET_IMP
    \\ fs []
  )
  >- (
    drule_then drule src_orac_env_invs_lookup_env
    \\ rw []
    \\ simp [lookup_env_id_def]
    \\ drule_then irule global_env_inv_weak
    \\ simp []
  )
  >- (
    drule_then drule src_orac_env_invs_lookup_env
    \\ rw []
    \\ simp [lookup_env_id_def]
  )
  >- (
    fs [idx_range_rel_def]
    \\ fsrw_tac [SATISFY_ss] [idx_prev_trans]
  )
  >- (
    fs [markerTheory.Abbrev_def, add_env_generation_def]
    \\ fs [orac_config_envs_subspt_def, src_orac_next_cfg_def]
    \\ rfs [OPTREL_def]
    \\ drule inc_compile_prog_env_submap
    \\ fs [src_orac_env_invs_def, src_orac_next_cfg_def]
    \\ rfs []
    \\ fs []
  )
QED

Theorem invariant_end_eval:
  invariant interp g gen' genv (x, end_idx1, idx_block idx end_idx ∪ other) st st' ∧
  invariant interp g gen prev_genv (idx, end_idx, other) prev_st prev_st' ∧
  orac_forward_rel interp begin_eval_state st.eval_state ∧
  idx_prev end_idx end_idx1 ∧
  orac_config_envs_subspt interp prev_st.eval_state begin_eval_state ∧
  (case prev_st.eval_state of SOME (EvalOracle s) =>
    ?s'. begin_eval_state = SOME (EvalOracle s') ∧
    s'.envs = (add_env_generation s).envs ∧
    s'.generation = (add_env_generation s).generation
    | _ => F
  )
  ⇒
  invariant interp g gen genv (idx, end_idx, other) (st with
        eval_state := reset_env_generation prev_st.eval_state st.eval_state)
    st' ∧
  orac_forward_rel interp prev_st.eval_state
    (reset_env_generation prev_st.eval_state st.eval_state) ∧
  (env_gen_rel gen prev_st.eval_state ⇒
    env_gen_rel gen (reset_env_generation prev_st.eval_state st.eval_state))
Proof
  every_case_tac \\ fs []
  \\ rpt disch_tac
  \\ fs [invariant_def, src_orac_invs_def]
  \\ Cases_on `interp`
  >- (
    fs [src_orac_step_invs_def, orac_forward_rel_def] \\ rfs []
  )
  \\ fs [orac_forward_rel_def, eval_state_call_rel_def]
  \\ fs [evalSemTheory.reset_env_generation_def]
  \\ rfs [src_orac_next_cfg_def]
  \\ rw []
  \\ TRY (fs [src_orac_env_invs_def, src_orac_next_cfg_def, s_rel_cases, fin_idx_match_def]
    \\ NO_TAC)
  >- (
    fs [idx_range_rel_def, src_orac_next_cfg_def]
    \\ qexists_tac `fin_idx`
    \\ fsrw_tac [SATISFY_ss] [idx_prev_trans]
    \\ drule (Q.SPECL [`2`, `0`, `mv_set`, `[_; _; mv_set ∪ other; _]`]
          ALL_DISJOINT_MOVE)
    \\ rw [LUPDATE_compute]
    \\ drule_then irule ALL_DISJOINT_SUBSETS
    \\ simp [SUBSET_DEF, PULL_EXISTS]
    \\ imp_res_tac (Q.SPECL [`x`, `2`] ALL_DISJOINT_elem)
    \\ fs []
  )
  >- (
    fsrw_tac [SATISFY_ss] [src_orac_step_invs_def]
  )
  >- (
    fs [src_orac_gen_inv_def, add_env_generation_def]
  )
  >- (
    fs [orac_rel_def, orac_rel_inner_def]
    \\ qexists_tac `s_compiler`
    \\ fsrw_tac [SATISFY_ss] []
  )
  >- (
    fs [fin_idx_match_def]
    \\ imp_res_tac step_1 \\ fs []
    \\ every_case_tac \\ fs []
    \\ rfs [src_orac_next_cfg_def]
  )
  >- (
    drule_then irule orac_config_envs_subspt_trans
    \\ drule_then irule orac_config_envs_subspt_trans
    \\ simp [orac_config_envs_subspt_def, src_orac_next_cfg_def]
    \\ every_case_tac \\ simp []
  )
  >- (
    fs [add_env_generation_def]
  )
  >- (
    fs [add_env_generation_def, src_orac_gen_inv_def]
    \\ fs [EL_APPEND_IF]
  )
  >- (
    fs [env_gen_rel_def, add_env_generation_def, EL_APPEND_IF]
  )
QED

Theorem alloc_tags1_imp:
  ! ctors con_tags spt tag_list.
  alloc_tags1 ctors = (con_tags, spt, tag_list) ∧
  ALL_DISTINCT (MAP FST ctors) ==>
  ? cn_tags.
  con_tags = MAP (\ (cn, tag, arity). (cn, tag)) cn_tags ∧
  set (MAP (\(tag,arity). (tag,if arity = 0 then 0 else 1))
    (MAP SND cn_tags)) = {(tag, cls) |
    ∃max. lookup cls spt = SOME max ∧ tag < max} ∧
  tag_list = MAP SND cn_tags ∧
  ALL_DISTINCT tag_list ∧
  LIST_REL (\ (cn, ts) (cn', _, arity). cn = cn' ∧ arity = LENGTH ts)
    ctors cn_tags ∧
  MAP FST ctors = MAP FST cn_tags
Proof
  ho_match_mp_tac alloc_tags1_ind >> simp [alloc_tags1_def] >> rw [] >>
  rpt (pairarg_tac >> fs []) >> rveq >> fs [] >>
  simp [PULL_EXISTS, EXISTS_PROD, lookup_def] >>
  qexists_tac `cn_tags` >>
  fs [lookup_inc_def, option_case_eq] >> rveq >> fs [] >>
  simp [EVERY_MEM, MEM_MAP, FORALL_PROD, EXISTS_PROD] >>
  simp [lookup_insert, EXTENSION] >>
  rw []
  >>~- ([`¬MEM _ _ (* g *)`],
    strip_tac >>
    fs [EXTENSION, EQ_IMP_THM, MEM_MAP, PULL_EXISTS, EXISTS_PROD, FORALL_PROD] >>
    res_tac >> gvs []) >>
  namedCases_on `x` ["tag cls"] >> rw [] >> gvs [] >> decide_tac
QED

Theorem alloc_tags1_order[local]:
  !ctors con_tags spt tags.
    alloc_tags1 ctors = (con_tags,spt,tags) ∧ ALL_DISTINCT (MAP FST ctors) ⇒
    !i j. i < j ∧ j < LENGTH tags ∧
      (SND (EL i tags) = 0 ⇔ SND (EL j tags) = 0) ⇒
      FST (EL j tags) < FST (EL i tags)
Proof
  ho_match_mp_tac alloc_tags1_ind >> simp [alloc_tags1_def] >>
  rpt gen_tac >> strip_tac >> rpt (pairarg_tac >> fs []) >>
  rw [] >> namedCases_on `i` ["", "i0"]
  >- (
    namedCases_on `j` ["", "j0"] >> fs [] >>
    drule_all alloc_tags1_imp >> strip_tac >>
    `MEM (EL j0 tag_list) tag_list` by simp [EL_MEM] >>
    namedCases_on `EL j0 tag_list` ["other_tag arity"] >>
    gvs [EXTENSION, EQ_IMP_THM, MEM_MAP, PULL_EXISTS, EXISTS_PROD, FORALL_PROD] >>
    res_tac >> gvs [lookup_inc_def, option_case_eq])
  >- (
    namedCases_on `j` ["", "j0"] >> fs [])
QED

(* FIXME also in flat_pattern *)
Theorem ALOOKUP_MAP_3:
  (!x. MEM x xs ==> FST (f x) = FST x) ==>
  ALOOKUP (MAP f xs) x = OPTION_MAP (\y. SND (f (x, y))) (ALOOKUP xs x)
Proof
  Induct_on `xs` \\ rw []
  \\ fs [DISJ_IMP_THM, FORALL_AND_THM]
  \\ Cases_on `f h`
  \\ Cases_on `h`
  \\ rw []
  \\ fs []
QED

Theorem alloc_tags_invariant:
  alloc_tags idx.tidx (ctors : (mlstring # ast_t list) list) = (ns, cids) ∧
  invariant interp g gen genv (idx, end_idx, os) st st' ∧
  global_env_inv genv comp_map {} env ∧
  ALL_DISTINCT (MAP FST ctors) ∧
  idx.tidx + 1 <= end_idx.tidx
  ⇒
  ?genv'.
  genv.c ⊑ genv'.c ∧
  genv.tys ⊑ genv'.tys ∧
  genv'.v = genv.v ∧
  invariant interp g gen genv' (idx with tidx := idx.tidx + 1, end_idx, os)
    (st with next_type_stamp := st.next_type_stamp + 1) st' ∧
  (let build_env = <| c := alist_to_ns
        (REVERSE (build_constrs st.next_type_stamp ctors)); v := nsEmpty |> in
   global_env_inv genv' <| c := ns; v := msEmpty |> {} build_env ∧
   env_domain_eq <|c := ns; v := msEmpty|> build_env)
Proof
  rw [invariant_def]
  \\ fs [s_rel_cases]
  \\ fs [alloc_tags_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ Cases_on `ctors = []`
  >- (
    fs [alloc_tags1_def] \\ rveq \\ fs []
    \\ qexists_tac `genv`
    \\ simp [lookup_def, build_constrs_def, v_rel_cases, env_domain_eq_def]
    \\ fs [idx_range_rel_def]
    \\ asm_exists_tac
    \\ simp []
    \\ drule_then irule ALL_DISJOINT_SUBSETS
    \\ simp []
    \\ simp [SUBSET_DEF, idx_block_def]
    \\ rw []
  )
  \\ drule alloc_tags1_imp
  \\ rw [MAP_REVERSE]
  \\ `? r_ctors. ctors = REVERSE r_ctors`
    by metis_tac [REVERSE_REVERSE]
  \\ fs [MAP_REVERSE]
  \\ qexists_tac `genv with <| c := FUNION genv.c (alist_to_fmap
        (MAPi (\pos (cn,tag,arity). (((tag,SOME idx.tidx),arity),
            TypeStamp cn st.next_type_stamp pos)) (REVERSE cn_tags)));
        tys := FUNION genv.tys (alist_to_fmap [(idx.tidx, MAP SND (REVERSE cn_tags))])
    |>`
  \\ rw [SUBMAP_FUNION_ID]
  >- (
    drule_then irule genv_c_ok_extend >> conj_tac
    >- (
      rw [FORALL_PROD] >> imp_res_tac ALOOKUP_MEM >>
      fs [MEM_MAPi, ELIM_UNCURRY] >>
      gvs [same_type_def, ctor_same_type_def] >>
      rpt strip_tac >> gvs [] >>
      fs [idx_range_rel_def, genv_allocated_idxs_def] >>
      rfs [FRANGE_FLOOKUP] >>
      qspecl_then [`(i,Idx_Type)`, `0`] drule ALL_DISJOINT_elem >>
      simp [idx_block_def] >> qexists_tac `idx.tidx` >>
      simp [FDOM_FLOOKUP] >> metis_tac [])
    >- (
      rw [genv_c_order_ok_def] >> imp_res_tac ALOOKUP_MEM >>
      gvs [MEM_MAPi, ELIM_UNCURRY] >>
      `ALL_DISTINCT (MAP FST r_ctors)` by fs [] >>
      qpat_x_assum `alloc_tags1 _ = _` (mp_then Any mp_tac alloc_tags1_order) >>
      simp [EL_MAP] >> strip_tac >> fs [EL_REVERSE] >>
      Cases_on `pos1 = pos2` >> gvs [] >>
      `PRE (LENGTH cn_tags - pos1) < LENGTH cn_tags ∧
       PRE (LENGTH cn_tags - pos2) < LENGTH cn_tags` by decide_tac >>
      qpat_assum `!i j. _ ⇒ FST _ < FST _`
        (qspecl_then [`PRE (LENGTH cn_tags - pos1)`,
                     `PRE (LENGTH cn_tags - pos2)`] mp_tac) >>
      qpat_x_assum `!i j. _ ⇒ FST _ < FST _`
        (qspecl_then [`PRE (LENGTH cn_tags - pos2)`,
                     `PRE (LENGTH cn_tags - pos1)`] mp_tac) >>
      simp [EL_MAP] >> rpt strip_tac >>
      simp [compare_int_def] >> rpt IF_CASES_TAC >> fs [] >> decide_tac))
  >- (
    irule genv_c_tys_ok_extend >> simp [genv_c_tys_ok_def] >> conj_tac
    >- (
      fs [idx_range_rel_def, genv_c_tys_ok_def, genv_allocated_idxs_def] >>
      qspecl_then [`(i,Idx_Type)`, `0`] drule ALL_DISJOINT_elem >> simp [] >>
      disch_then (qspec_then `idx.tidx` mp_tac) >> simp [idx_block_def]) >>
    simp [genv_c_tys_ok_def, MEM_MAP, EXISTS_PROD, PULL_EXISTS] >>
    simp [FLOOKUP_UPDATE, MEM_MAPi, ELIM_UNCURRY] >>
    rw [] >> simp [MEM_MAP] >>
    qmatch_assum_rename_tac `index < LENGTH cn_tags` >>
    qexists_tac `EL index (REVERSE cn_tags)` >> simp [] >>
    metis_tac [EL_MEM, LENGTH_REVERSE, MEM_REVERSE])
  >- (
    drule_then irule LIST_REL_sv_rel_weak >>
    simp [subglobals_refl, SUBMAP_FUNION_ID])
  >- (
    fs [idx_range_rel_def, genv_allocated_idxs_def] >> asm_exists_tac >>
    rw [] >>
    fs [FRANGE_FLOOKUP, FLOOKUP_FUNION, option_case_eq, FLOOKUP_UPDATE]
    >>~- ([`ALOOKUP _ _ ≠ SOME _ (* sg *)`],
      gen_tac >> CCONTR_TAC >> fs [] >> imp_res_tac ALOOKUP_MEM >>
      gvs [MEM_MAPi, ELIM_UNCURRY]) >>
    simp [o_DEF, ELIM_UNCURRY, MAPi_EQ_MAP] >>
    drule_then irule (Q.SPECL [`0`, `3`] ALL_DISJOINT_MOVE) >>
    simp [LUPDATE_compute] >> qexists_tac `{(idx.tidx,Idx_Type)}` >>
    simp [EXTENSION, FORALL_PROD, idx_types_FORALL, idx_block_def] >>
    simp [MEM_MAP, EXISTS_PROD, PULL_EXISTS] >>
    metis_tac [])
  >- (
    drule_then irule src_orac_invs_weak >>
    simp [subglobals_refl, SUBMAP_FUNION_ID])
  >- (
    simp [build_constrs_def, MAP_REVERSE] >> simp [Once v_rel_cases] >>
    rw [nsLookup_alist_to_ns_some] >> imp_res_tac ALOOKUP_MEM >>
    fs [MEM_MAPi, ELIM_UNCURRY] >>
    qpat_x_assum `LIST_REL _ r_ctors cn_tags`
      (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN] o MATCH_MP LIST_REL_REVERSE) >>
    strip_tac >>
    qpat_x_assum `!n. _` (qspec_then `pos` mp_tac) >>
    simp [] >> strip_tac >>
    qexistsl_tac [`FST (SND (EL pos (REVERSE cn_tags)))`,
                 `SOME (idx.tidx,REVERSE (MAP SND cn_tags))`] >>
    gvs [] >>
    conj_tac
    >- (
      irule alistTheory.ALOOKUP_ALL_DISTINCT_MEM >>
      simp [MAP_MAP_o, o_DEF, ETA_THM] >> simp [MEM_MAP] >>
      qexists_tac `EL pos (REVERSE cn_tags)` >> simp [] >>
      metis_tac [EL_MEM, LENGTH_REVERSE, MEM_REVERSE])
    >- (
      fs [idx_range_rel_def, genv_allocated_idxs_def] >>
      qspecl_then [`(i,Idx_Type)`, `0`] drule ALL_DISJOINT_elem >> simp [] >>
      disch_then (qspec_then `idx.tidx` mp_tac) >>
      simp [idx_block_def, GSYM (cj 1 flookup_thm)] >> strip_tac >>
      simp [FLOOKUP_FUNION, FLOOKUP_UPDATE] >>
      irule alistTheory.ALOOKUP_ALL_DISTINCT_MEM >> conj_tac
      >- (
        simp [MAP_MAPi, o_DEF, MAPi_EQ_MAP] >>
        `MAP (λx. ((FST (SND x),SOME idx.tidx),SND (SND x))) (REVERSE cn_tags) =
         MAP (λx. ((FST x,SOME idx.tidx),SND x)) (MAP SND (REVERSE cn_tags))`
          by simp [MAP_MAP_o, o_DEF] >>
        pop_assum SUBST1_TAC >>
        irule ALL_DISTINCT_MAP_INJ >> simp [FORALL_PROD, MAP_REVERSE])
      >- (
        simp [MEM_MAPi] >> qexists_tac `pos` >> simp [])))
  >- (
    simp [env_domain_eq_def, MAP_MAP_o, o_DEF, build_constrs_def,
          MAP_REVERSE, ELIM_UNCURRY, MAP_MAPi, MAPi_EQ_MAP] >>
    simp [GSYM MAP_MAP_o |> REWRITE_RULE [o_DEF] |> Q.SPEC `f`
                |> Q.ISPEC `FST`])
QED

Theorem nsAppend_foldl'[local]:
  !l ns ns'.
   nsAppend (FOLDL (λns (l,cids). nsAppend l ns) ns' l) ns
   =
   FOLDL (λns (l,cids). nsAppend l ns) (nsAppend ns' ns) l
Proof
  Induct_on `l` >>
  rw [] >>
  PairCases_on `h` >>
  rw []
QED

Theorem nsAppend_foldl[local]:
  !l ns.
   FOLDL (λns (l,cids). nsAppend l ns) ns l
   =
   nsAppend (FOLDL (λns (l,cids). nsAppend l ns) nsEmpty l) ns
Proof
  metis_tac [nsAppend_foldl', nsAppend_nsEmpty]
QED

Theorem msAppend_foldl[local]:
  ∀l ns.
    ms_wf ns ∧ EVERY (λ(l,cids). ms_wf l) l ⇒
    ms_wf (FOLDL (λns (l,cids). msAppend l ns) ns l) ∧
    ms_to_ns (FOLDL (λns (l,cids). msAppend l ns) ns l) =
    ms_to_ns (msAppend (FOLDL (λns (l,cids). msAppend l ns) msEmpty l) ns)
Proof
  Induct \\ simp [FORALL_PROD]
  \\ rpt gen_tac \\ strip_tac
  \\ qmatch_goalsub_rename_tac ‘msAppend tags ns’
  \\ qabbrev_tac ‘rest = FOLDL (λns (l,cids). msAppend l ns) msEmpty l’
  \\ ‘ms_wf rest’
    by (first_x_assum (qspec_then ‘msEmpty’ mp_tac) \\ simp [Abbr ‘rest’])
  \\ first_x_assum (qspec_then ‘tags’ mp_tac)
  \\ simp [] \\ strip_tac
  \\ simp [ms_to_ns_msAppend_assoc]
  \\ irule ms_to_ns_msAppend_cong
  \\ simp []
QED

Theorem global_env_inv_ms_wf[local]:
  global_env_inv genv m sh env ⇒ ms_wf m.v ∧ ms_wf m.c
Proof
  simp [v_rel_global_eqn]
QED

Theorem EVERY_alloc_tags_ms_wf[local]:
  EVERY (λ(l,cids). ms_wf l)
    (MAPi (λtid (_,_,constrs). alloc_tags (tid + n) constrs) tds)
Proof
  rw [EVERY_MEM, MEM_MAPi]
  \\ ‘∃a b c. EL tid tds = (a,b,c)’ by metis_tac [pair_CASES]
  \\ simp [alloc_tags_def]
  \\ qabbrev_tac ‘r = alloc_tags1 (REVERSE c)’ \\ PairCases_on ‘r’ \\ simp []
QED

Theorem FOLDL_msAppend_env[local]:
  ms_wf c0 ∧ EVERY (λ(l,cids). ms_wf l) ls ⇒
  (env_domain_eq
     <|c := FOLDL (λns (l,cids). msAppend l ns) c0 ls;
       v := msEmpty|> env ⇔
   env_domain_eq
     (extend_env <|c := FOLDL (λns (l,cids). msAppend l ns) msEmpty ls;
                   v := msEmpty|>
                 <|c := c0; v := msEmpty|>) env) ∧
  (global_env_inv genv
     <|c := FOLDL (λns (l,cids). msAppend l ns) c0 ls;
       v := msEmpty|> sh env ⇔
   global_env_inv genv
     (extend_env <|c := FOLDL (λns (l,cids). msAppend l ns) msEmpty ls;
                   v := msEmpty|>
                 <|c := c0; v := msEmpty|>) sh env)
Proof
  strip_tac
  \\ qmatch_goalsub_abbrev_tac ‘env_domain_eq m1 env ⇔ env_domain_eq m2 env’
  \\ ‘ms_wf m1.v ∧ ms_wf m1.c ∧ ms_wf m2.v ∧ ms_wf m2.c ∧
      ms_to_ns m1.v = ms_to_ns m2.v ∧ ms_to_ns m1.c = ms_to_ns m2.c’
    suffices_by (strip_tac \\ simp [env_domain_eq_def, v_rel_global_eqn])
  \\ unabbrev_all_tac \\ simp [extend_env_def]
  \\ qspecl_then [‘ls’, ‘c0’] mp_tac msAppend_foldl
  \\ qspecl_then [‘ls’, ‘msEmpty’] mp_tac msAppend_foldl
  \\ simp [] \\ rpt strip_tac
  \\ irule ms_to_ns_msAppend_cong \\ simp []
QED

Theorem build_tdefs_no_mod[local]:
  !idx tdefs. nsDomMod (build_tdefs idx tdefs) = {[]}
Proof
  Induct_on `tdefs` >>
  rw [build_tdefs_def] >>
  PairCases_on `h` >>
  rw [build_tdefs_def] >>
  pop_assum (qspec_then `idx+1` mp_tac) >>
  rw [nsDomMod_nsAppend_flat]
QED

val extend_env_v_empty =
  ``extend_env <| c := c; v := msEmpty |> <| c := c'; v := msEmpty |>``
  |> SIMP_CONV (srw_ss ()) [extend_env_def];

val extend_dec_env_v_empty =
  ``extend_dec_env <| c := c; v := nsEmpty |> <| c := c'; v := nsEmpty |>``
  |> SIMP_CONV (srw_ss ()) [extend_dec_env_def];

Theorem nsLookup_nsBind_If:
  nsLookup (nsBind n v e) nm = (if nm = Short n then SOME v else nsLookup e nm)
Proof
  Cases_on `e`
  \\ Cases_on `nm`
  \\ simp [namespaceTheory.nsBind_def, namespaceTheory.nsLookup_def]
  \\ simp [EQ_SYM_EQ]
QED

Theorem invariant_IMP_s_rel:
  invariant interp g gen genv idx st st' ==> s_rel genv st st'
Proof
  simp [invariant_def]
QED

Definition abort_def:
  abort r <=> (case r of Rerr (Rabort a) => T
    | _ => F)
End

Theorem not_abort_IMP_cases[local]:
  (~ abort r ==> P) ==>
  ((?a. r = Rerr (Rabort a)) \/ (~ abort r /\ P))
Proof
  simp [abort_def] \\ every_case_tac \\ simp []
QED

Theorem abort_simps[simp]:
  abort (Rerr (Rabort a)) = T /\
  abort (Rerr (Rraise e)) = F /\
  abort (Rval v) = F
Proof
  simp [abort_def]
QED

Theorem evaluate_tick_n[local]:
  ∀n env s e.
    flatSem$evaluate env s [tick_n n e] =
      case evaluate env s [e] of
      | (s1, Rval vs) =>
          if s1.clock < n then (s1 with clock := 0, Rerr (Rabort Rtimeout_error))
          else (s1 with clock := s1.clock - n, Rval vs)
      | res => res
Proof
  Induct \\ ONCE_REWRITE_TAC [tick_n_def] \\ simp []
  >- (rpt strip_tac \\ Cases_on ‘evaluate env s [e]’ \\ Cases_on ‘r’ \\ gvs [])
  \\ rpt strip_tac \\ simp [evaluate_def]
  \\ Cases_on ‘evaluate env s [e]’ \\ Cases_on ‘r’ \\ gvs []
  \\ rw [dec_clock_def] \\ gvs [state_component_equality]
QED

Theorem do_app_subglobals[local]:
  flatSem$do_app s op vs = SOME (s', r) ⇒ subglobals s.globals s'.globals
Proof
  rw [do_app_def] \\ gvs [AllCaseEqs(), subglobals_refl]
  \\ rpt (pairarg_tac \\ gvs [subglobals_refl])
  \\ gvs [subglobals_def, EL_LUPDATE, EL_APPEND1] \\ rw [] \\ gvs [IS_SOME_EXISTS]
QED

Theorem evaluate_subglobals[local]:
  (∀env (s:('c,'ffi) flatSem$state) es s' r.
     flatSem$evaluate env s es = (s',r) ⇒
     subglobals s.globals s'.globals) ∧
  (∀env (s:('c,'ffi) flatSem$state) v pes err s' r.
     flatSem$evaluate_match env s v pes err = (s',r) ⇒
     subglobals s.globals s'.globals) ∧
  (∀(s:('c,'ffi) flatSem$state) d s' r. flatSem$evaluate_dec s d = (s',r) ⇒
     subglobals s.globals s'.globals) ∧
  (∀(s:('c,'ffi) flatSem$state) ds s' r. flatSem$evaluate_decs s ds = (s',r) ⇒
     subglobals s.globals s'.globals)
Proof
  ho_match_mp_tac flatSemTheory.evaluate_ind
  \\ rpt strip_tac
  \\ pop_assum mp_tac
  \\ simp [Once evaluate_def]
  \\ rpt (TOP_CASE_TAC \\ gvs [fix_clock_def, dec_clock_def, stop_exits_cases])
  \\ rw [] \\ gvs [subglobals_refl]
  \\ imp_res_tac do_app_subglobals
  \\ res_tac \\ gvs []
  \\ metis_tac [subglobals_trans, subglobals_refl]
QED

(* curried calls of a closure, the value of h in any state with more
   globals *)
Theorem evaluate_app_spine_closure[local]:
  ∀es e1 ys b (s:('c,'ffi) flatSem$state).
    (∀s1:('c,'ffi) flatSem$state. subglobals s.globals s1.globals ⇒
       flatSem$evaluate env s1 [h] =
         (s1, Rval [Closure cenv x (FOLDR (flatLang$Fun tr) b ys)])) ∧
    LENGTH ys = LENGTH es ⇒
    flatSem$evaluate env s [app_spine h (e1 :: es)] =
    case evaluate env s (REVERSE (e1 :: es)) of
    | (s1, Rval vs) =>
        if s1.clock ≤ LENGTH es then
          (s1 with clock := 0, Rerr (Rabort Rtimeout_error))
        else
          stop_exits
            (evaluate (cenv with v := ZIP (REVERSE (x::ys), vs) ++ cenv.v)
              (s1 with clock := s1.clock - (LENGTH es + 1)) [b])
    | res => res
Proof
  ho_match_mp_tac SNOC_INDUCT \\ conj_tac
  >- (
    rpt strip_tac \\ gvs [app_spine_def]
    \\ simp [evaluate_def]
    \\ Cases_on ‘evaluate env s [e1]’ \\ rename1 ‘_ = (sb, rb)’
    \\ Cases_on ‘rb’ \\ simp []
    \\ imp_res_tac evaluate_subglobals \\ imp_res_tac evaluate_sing \\ gvs []
    \\ rename1 ‘evaluate env s [e1] = (sb, Rval [v1])’
    \\ ‘flatSem$evaluate env sb [h] = (sb, Rval [Closure cenv x b])’
      by (qpat_x_assum ‘∀s1. _ ⇒ flatSem$evaluate env s1 [h] = _’ irule \\ simp [])
    \\ asm_rewrite_tac [] \\ simp [do_opapp_def, dec_clock_def]
    \\ ‘cenv with v updated_by (λl. (x, v1) :: l) = <| v := (x, v1) :: cenv.v |>’
      by simp [flatSemTheory.environment_component_equality]
    \\ Cases_on ‘sb.clock = 0’ \\ simp [state_component_equality])
  \\ gen_tac \\ strip_tac \\ qx_gen_tac ‘en’ \\ rpt gen_tac \\ strip_tac
  \\ qspec_then ‘ys’ strip_assume_tac SNOC_CASES \\ gvs []
  \\ rename1 ‘FOLDR _ b (SNOC y ys)’
  \\ ‘e1 :: SNOC en es = SNOC en (e1 :: es)’ by simp []
  \\ pop_assum SUBST1_TAC
  \\ simp [app_spine_SNOC, REVERSE_SNOC, FOLDR_SNOC, evaluate_def]
  \\ simp [Once evaluate_cons, SimpRHS]
  \\ Cases_on ‘evaluate env s [en]’ \\ rename1 ‘_ = (sa, ra)’
  \\ Cases_on ‘ra’ \\ simp []
  \\ imp_res_tac evaluate_subglobals \\ imp_res_tac evaluate_sing \\ gvs []
  \\ first_x_assum (qspecl_then [‘e1’, ‘ys’, ‘Fun tr y b’, ‘sa’] mp_tac)
  \\ impl_tac >- (
    gvs [FOLDR_SNOC] \\ rpt strip_tac
    \\ qpat_x_assum ‘∀s1. subglobals s.globals _ ⇒ _’ irule
    \\ metis_tac [subglobals_trans])
  \\ strip_tac \\ simp []
  \\ Cases_on ‘evaluate env sa (REVERSE es ++ [e1])’ \\ rename1 ‘_ = (s1, r1)’
  \\ Cases_on ‘r1’ \\ simp []
  \\ IF_CASES_TAC \\ simp [evaluate_def, do_opapp_def, dec_clock_def]
  \\ rw [ADD1, state_component_equality]
QED

Theorem MAP_ALOOKUP_ZIP[local]:
  ∀ks vs rest.
    ALL_DISTINCT ks ∧ LENGTH ks = LENGTH vs ⇒
    MAP (ALOOKUP (ZIP (ks, vs) ++ rest)) ks = MAP SOME vs
Proof
  Induct \\ rpt gen_tac \\ namedCases_on ‘vs’ ["", "v tl"] \\ rw []
  \\ rename1 ‘ALOOKUP ((k, v) :: _)’
  \\ ‘MAP (ALOOKUP ((k, v) :: (ZIP (ks, tl) ++ rest))) ks =
      MAP (ALOOKUP (ZIP (ks, tl) ++ rest)) ks’
       by (rw [MAP_EQ_f] \\ rw [] \\ gvs [])
  \\ simp []
QED

(* the body of a primitive wrapper, once all its parameters are bound *)
Theorem evaluate_wrapper_body[local]:
  ∀ks vs st.
  ALL_DISTINCT ks ∧ LENGTH vs = LENGTH ks ∧
  fop ≠ Src Opapp ∧ fop ≠ Src Eval ∧ fop ≠ Src (ThunkOp ForceThunk) ⇒
  flatSem$evaluate (cenv with v := ZIP (REVERSE ks, vs) ++ cenv.v) st
    [App t3 fop (MAP (Var_local t4) ks)] =
  case do_app st fop (REVERSE vs) of
  | NONE => (st, Rerr (Rabort Rtype_error))
  | SOME (st', r) => (st', exn_result (list_result r))
Proof
  rpt strip_tac
  \\ ‘evaluate (cenv with v := ZIP (REVERSE ks, vs) ++ cenv.v) st
        (REVERSE (MAP (Var_local t4) ks)) = (st, Rval vs)’
    by (rewrite_tac [GSYM MAP_REVERSE] \\ irule evaluate_MAP_Var_local
        \\ simp [] \\ irule MAP_ALOOKUP_ZIP \\ simp [ALL_DISTINCT_REVERSE])
  \\ once_rewrite_tac [evaluate_def] \\ asm_rewrite_tac [] \\ simp []
QED

(* the inlined primitive of a wrapper behaves as the call of the wrapper *)
Theorem evaluate_inline_prim[local]:
  (∀s1:('c,'ffi) flatSem$state. subglobals s.globals s1.globals ⇒
     flatSem$evaluate env s1 [h] =
       (s1, Rval [Closure cenv x
         (FOLDR (flatLang$Fun tr)
            (App t3 fop (Var_local t4 x :: MAP (Var_local t4) ys)) ys)])) ∧
  ALL_DISTINCT (x::ys) ∧ LENGTH ys = LENGTH es ∧ n = LENGTH ys + 1 ∧
  fop ≠ Src Opapp ∧ fop ≠ Src Eval ∧ fop ≠ Src (ThunkOp ForceThunk) ⇒
  flatSem$evaluate env (s:('c,'ffi) flatSem$state)
    [App t0 fop (tick_n n e1 :: es)] =
  evaluate env s [app_spine h (e1 :: es)]
Proof
  rpt strip_tac \\ gvs []
  \\ qspecl_then [‘es’, ‘e1’, ‘ys’,
                  ‘App t3 fop (Var_local t4 x :: MAP (Var_local t4) ys)’, ‘s’]
       mp_tac evaluate_app_spine_closure
  \\ impl_tac >- simp []
  \\ disch_then SUBST1_TAC
  \\ simp [Once evaluate_def, SimpLHS]
  \\ simp [evaluate_append, evaluate_tick_n]
  \\ Cases_on ‘evaluate env s (REVERSE es)’ \\ rename1 ‘_ = (sa, ra)’
  \\ Cases_on ‘ra’ \\ simp [] \\ rename1 ‘_ = (sa, Rval vsa)’
  \\ Cases_on ‘evaluate env sa [e1]’ \\ rename1 ‘_ = (s1, r1)’
  \\ Cases_on ‘r1’ \\ simp []
  \\ imp_res_tac evaluate_length \\ imp_res_tac evaluate_sing \\ gvs []
  \\ rename1 ‘evaluate env sa [e1] = (s1, Rval [v1])’
  \\ IF_CASES_TAC \\ simp []
  \\ qspecl_then [‘x::ys’, ‘vsa ++ [v1]’, ‘s1 with clock := s1.clock − (LENGTH es + 1)’]
       mp_tac evaluate_wrapper_body
  \\ simp [] \\ strip_tac
  \\ rpt (CASE_TAC \\ simp [])
QED

Theorem inline_op_props[local]:
  inline_op p ⇒
  p ≠ Opapp ∧ p ≠ Eval ∧ p ≠ AallocEmpty ∧ p ≠ Env_id ∧
  astOp_to_flatOp p ≠ Src Opapp ∧ astOp_to_flatOp p ≠ Src Eval ∧
  astOp_to_flatOp p ≠ Src (ThunkOp ForceThunk)
Proof
  rw [inline_op_def] \\ strip_tac
  \\ gvs [astOp_to_flatOp_def, AllCaseEqs()]
QED

Theorem dest_prim_call_SOME[local]:
  ∀env k c p n.
    dest_prim_call env k c = SOME (p, n) ⇒
    ∃f as t i info.
      c = FOLDL (λg a. App Opapp [g; a]) (Var f) as ∧ n = k + LENGTH as ∧
      nsLookup (ms_to_ns env.v) f = SOME (Glob t i info) ∧
      prim_info info = SOME (n, p)
Proof
  ho_match_mp_tac dest_prim_call_ind \\ rw [dest_prim_call_def, AllCaseEqs()]
  >- (qexistsl [‘f’, ‘[]’] \\ simp [])
  \\ rename1 ‘App Opapp [c; y]’
  \\ gvs []
  \\ qexistsl [‘f’, ‘SNOC y as’] \\ simp [FOLDL_SNOC]
QED

Theorem dest_inline_SOME[local]:
  dest_inline comp_map op es = SOME (p, k) ⇒
  op = Opapp ∧ ∃f as e t n info.
    es = [FOLDL (λg a. App Opapp [g; a]) (Var f) as; e] ∧ k = LENGTH as + 1 ∧
    nsLookup (ms_to_ns comp_map.v) f = SOME (Glob t n info) ∧
    prim_info info = SOME (k, p)
Proof
  rw [dest_inline_def, AllCaseEqs()]
  \\ drule dest_prim_call_SOME \\ rw []
QED

Theorem nsLookup_FOLDL_Local[local]:
  ∀ys v0 y.
    ms_wf v0 ⇒
    nsLookup (ms_to_ns (FOLDL (λv z. msBind z (Local None z) v) v0 ys)) (Short y) =
    if MEM y ys then SOME (Local None y) else nsLookup (ms_to_ns v0) (Short y)
Proof
  Induct \\ rw [] \\ gvs []
QED

Theorem compile_exp_FOLDR_Fun[local]:
  ∀xs env.
    compile_exp t env (FOLDR Fun b xs) =
    FOLDR (Fun (join_all_names t))
      (compile_exp t
         (env with v := FOLDL (λv z. msBind z (Local None z) v) env.v xs) b) xs
Proof
  Induct \\ rw [compile_exp_def]
QED

Theorem compile_exps_short_vars[local]:
  ∀ys.
    (∀y. MEM y ys ⇒ ∃tr. nsLookup (ms_to_ns env.v) (Short y) = SOME (Local tr y)) ⇒
    compile_exps t env (MAP (λy. Var (Short y)) ys) = MAP (Var_local None) ys
Proof
  Induct \\ rw [compile_exp_def]
  \\ rename1 ‘nsLookup (ms_to_ns env.v) (Short y)’
  \\ ‘∃tr. nsLookup (ms_to_ns env.v) (Short y) = SOME (Local tr y)’
    by (first_x_assum irule \\ simp [])
  \\ simp [compile_var_res_def, compile_var_def]
QED

(* a wrapper of arity n applied to fewer than n arguments compiles as a call *)
Theorem compile_exp_spine_wrapper[local]:
  nsLookup (ms_to_ns env.v) f = SOME (Glob tr i k) ∧ prim_info k = SOME (n, p) ∧
  LENGTH as < n ⇒
  compile_exp t env (FOLDL (λg a. App Opapp [g; a]) (Var f) as) =
  app_spine (compile_var_res (SOME (Glob tr i k))) (compile_exps t env as)
Proof
  strip_tac
  \\ simp [compile_exp_spine_Var, prim_spine_def, compile_exps_length]
  \\ TOP_CASE_TAC \\ gvs []
QED

Theorem evaluate_GlobalVarLookup_subglobals[local]:
  i < LENGTH (s:('c,'ffi) flatSem$state).globals ∧ EL i s.globals = SOME v ⇒
  ∀env t (s1:('c,'ffi) flatSem$state). subglobals s.globals s1.globals ⇒
    flatSem$evaluate env s1 [App t (GlobalVarLookup i) []] = (s1, Rval [v])
Proof
  rw [subglobals_def]
  \\ ‘i < LENGTH s1.globals ∧ EL i s1.globals = SOME v’
    by metis_tac [IS_SOME_DEF, LESS_LESS_EQ_TRANS]
  \\ simp [evaluate_def, do_app_def]
QED

Theorem evaluate_compile_App_inline[local]:
  env_all_rel genv comp_map env env_i1 ∧ s_i1.globals = genv.v ∧
  dest_inline comp_map op es = SOME (p, k) ⇒
  flatSem$evaluate env_i1 s_i1
    [inline_app p k (App None (Src Opapp) (compile_exps t comp_map es))] =
  evaluate env_i1 s_i1 [App None (Src Opapp) (compile_exps t comp_map es)]
Proof
  rpt strip_tac
  \\ drule dest_inline_SOME \\ strip_tac \\ gvs []
  \\ gvs [env_all_rel_cases, lookup_env_rel_def]
  \\ drule_all nsAll2_nsLookup2 \\ strip_tac
  \\ ‘LENGTH as < LENGTH as + 1’ by simp []
  \\ drule_all compile_exp_spine_wrapper \\ strip_tac
  \\ gvs [lookup_var_rel_def, prim_info_def, AllCaseEqs()]
  >~ [‘InfoFun’] >- (
    imp_res_tac inline_op_props
    \\ simp [compile_exp_def, dest_inline_def, compile_op_app_def,
             GSYM app_spine_SNOC]
    \\ ‘∃a1 rest. SNOC (compile_exp t comp_map e) (compile_exps t comp_map as) =
                  a1 :: rest ∧ LENGTH rest = LENGTH xs'’
      by (Cases_on ‘as’ \\ gvs [compile_exp_def, compile_exps_length])
    \\ qpat_x_assum ‘SNOC _ _ = _’ SUBST1_TAC
    \\ simp [inline_app_spine]
    \\ ‘∀s1:('a,'b) flatSem$state.
          subglobals s_i1.globals s1.globals ⇒
          flatSem$evaluate env_i1 s1
            [compile_var_res (SOME (Glob t' n (InfoFun (x::xs') p (x::xs'))))] =
          (s1, Rval [Closure env_i1 x
            (FOLDR (Fun «»)
               (App None (astOp_to_flatOp p)
                  (Var_local None x :: MAP (Var_local None) xs')) xs')])’
      by simp [compile_var_res_def, inline_fun_def, evaluate_def]
    \\ drule_at (Pos hd) evaluate_inline_prim
    \\ disch_then irule \\ simp [])
  \\ qpat_x_assum ‘v_rel _ _ _’ mp_tac
  \\ imp_res_tac inline_op_props
  \\ simp [Once v_rel_cases] \\ strip_tac
  \\ qpat_x_assum ‘_ = Closure _ _ _’ SUBST_ALL_TAC
  \\ qpat_x_assum ‘EL n genv.v = SOME _’ mp_tac
  \\ qpat_x_assum ‘s_i1.globals = _’ (SUBST_ALL_TAC o SYM)
  \\ ‘ms_wf comp_map'.v ∧ ms_wf comp_map'.c’ by fs [lookup_env_rel_def]
  \\ simp [compile_exp_def, compile_exp_FOLDR_Fun, dest_inline_def,
           compile_op_app_def, compile_exps_short_vars, nsLookup_FOLDL_Local,
           compile_var_res_def, compile_var_def, GSYM app_spine_SNOC]
  \\ strip_tac
  \\ ‘∃a1 rest. SNOC (compile_exp t comp_map e) (compile_exps t comp_map as) =
                a1 :: rest ∧ LENGTH rest = LENGTH xs’
    by (Cases_on ‘as’ \\ gvs [compile_exp_def, compile_exps_length])
  \\ qpat_x_assum ‘SNOC _ _ = _’ SUBST1_TAC
  \\ simp [inline_app_spine]
  \\ drule evaluate_GlobalVarLookup_subglobals \\ disch_then drule
  \\ disch_then (qspecl_then [‘env_i1’, ‘None’] assume_tac)
  \\ drule_at (Pos hd) evaluate_inline_prim
  \\ disch_then irule \\ simp []
QED

Theorem evaluate_App_inline_case[local]:
  env_all_rel genv comp_map env env_i1 ⇒
  invariant interp g gen genv idxs s s_i1 ⇒
  ∀op es t.
    flatSem$evaluate env_i1 s_i1
      [case dest_inline comp_map op es of
       | SOME (p, n) => inline_app p n (compile_op_app op (compile_exps t comp_map es))
       | NONE => compile_op_app op (compile_exps t comp_map es)] =
    evaluate env_i1 s_i1 [compile_op_app op (compile_exps t comp_map es)]
Proof
  rpt strip_tac \\ imp_res_tac invariant_globals
  \\ Cases_on ‘dest_inline comp_map op es’ \\ simp []
  \\ rename1 ‘SOME x’ \\ PairCases_on ‘x’
  \\ drule dest_inline_SOME \\ strip_tac \\ gvs []
  \\ simp [compile_op_app_def, astOp_to_flatOp_def]
  \\ drule_all evaluate_compile_App_inline \\ simp []
QED

Theorem evaluate_exp_info[local]:
  evaluate s env [e] = (s', Rval [x]) ⇒ glob_info_rel (exp_info e) x
Proof
  rw [exp_info_def] \\ Cases_on ‘e’ \\ simp []
  >~ [‘Lit l’] >- (
    Cases_on ‘l’ \\ gvs [evalSemTheory.evaluate_def] \\ rw [])
  \\ simp [Once dest_funs_def] \\ pairarg_tac \\ simp []
  \\ rename1 ‘dest_funs body = (ys, b)’
  \\ Cases_on ‘b’ \\ simp []
  \\ rename1 ‘dest_short_vars args’
  \\ Cases_on ‘dest_short_vars args’ \\ simp []
  \\ IF_CASES_TAC \\ simp []
  \\ drule dest_funs_FOLDR \\ strip_tac
  \\ gvs [evalSemTheory.evaluate_def, dest_short_vars_SOME]
  \\ rpt IF_CASES_TAC \\ simp []
  \\ qexists_tac ‘ys’ \\ simp [ADD1]
QED

Definition compile_env_wf_def:
  compile_env_wf (e:source_to_flat$environment) ⇔ ms_wf e.v ∧ ms_wf e.c
End

Definition compile_env_eq_def:
  compile_env_eq (e1:source_to_flat$environment) (e2:source_to_flat$environment) ⇔
    ms_to_ns e1.v = ms_to_ns e2.v ∧ ms_to_ns e1.c = ms_to_ns e2.c
End

Theorem compile_env_wf_extend[local]:
  compile_env_wf e1 ∧ compile_env_wf e2 ⇒ compile_env_wf (extend_env e1 e2)
Proof
  simp [compile_env_wf_def, extend_env_def]
QED

Theorem compile_dec_wf[local]:
  (∀t n next env envs d n' next' exp gen' code.
     compile_env_wf env ∧
     source_to_flat$compile_dec t n next env envs d = (n',next',exp,gen',code) ⇒
     compile_env_wf exp) ∧
  (∀t n next env envs ds acc n' next' exp gen' code.
     compile_env_wf env ∧ compile_env_wf acc ∧
     compile_decs_acc t n next env envs ds acc = (n',next',exp,gen',code) ⇒
     compile_env_wf exp)
Proof
  ho_match_mp_tac compile_decs_acc_ind
  \\ rw [compile_decs_acc_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ gvs [AllCaseEqs(), compile_env_wf_extend]
  \\ gvs [compile_env_wf_def, empty_env_def, lift_env_def, extend_env_def]
  \\ gvs [open_compile_env_def, AllCaseEqs()]
  >~ [‘ms_wf (FOLDL _ _ _)’]
  >- metis_tac [msAppend_foldl, ms_wf_simps, EVERY_alloc_tags_ms_wf]
  \\ metis_tac [ms_wf_msOpen]
QED

Theorem compile_env_eq_acc[local]:
  compile_env_wf decl_env ∧ compile_env_wf acc1 ∧ compile_env_wf acc2 ∧
  compile_env_wf suffix ∧ compile_env_eq acc2 (extend_env acc1 suffix) ⇒
  compile_env_eq (extend_env decl_env acc2) (extend_env (extend_env decl_env acc1) suffix)
Proof
  rw [compile_env_wf_def, compile_env_eq_def, extend_env_def]
  \\ simp [GSYM ms_to_ns_msAppend_assoc]
  \\ irule ms_to_ns_msAppend_cong
  \\ simp []
QED

Theorem compile_decs_acc_cons[local]:
  compile_decs_acc t n next env envs (d::ds) exports =
    let (n', next1, delta, envs1, d') =
      source_to_flat$compile_dec t n next env envs d in
    let (n'', next2, exports', envs2, ds') =
      compile_decs_acc t n' next1 (extend_env delta env) envs1 ds
        (extend_env delta exports)
    in (n'', next2, exports', envs2, d'++ds')
Proof
  Cases_on ‘ds’
  \\ simp [compile_decs_acc_def]
  \\ pairarg_tac
  \\ simp [compile_decs_acc_def]
QED

(* The accumulator affects only the exports. Updating both accumulators by
   the same declaration preserves their relation by namespace associativity. *)
Theorem compile_decs_acc_exports[local]:
  ∀ds t n next env envs acc1 acc2 suffix n' next' exp gen' code.
    compile_env_wf env ∧ compile_env_wf acc1 ∧ compile_env_wf acc2 ∧
    compile_env_wf suffix ∧ compile_env_eq acc2 (extend_env acc1 suffix) ∧
    compile_decs_acc t n next env envs ds acc2 = (n',next',exp,gen',code) ⇒
    ∃exp1. compile_decs_acc t n next env envs ds acc1 = (n',next',exp1,gen',code) ∧
           compile_env_eq exp (extend_env exp1 suffix)
Proof
  Induct \\ rw [compile_decs_acc_def, compile_decs_acc_cons]
  \\ rpt (pairarg_tac \\ fs [])
  \\ simp []
  \\ imp_res_tac (cj 1 compile_dec_wf)
  \\ qmatch_asmsub_rename_tac
       ‘source_to_flat$compile_dec _ _ _ _ _ _ =
        (head_n,head_next,decl_env,head_gen,head_code)’
  \\ first_x_assum (qspecl_then
       [‘t’, ‘head_n’, ‘head_next’, ‘extend_env decl_env env’, ‘head_gen’,
        ‘extend_env decl_env acc1’, ‘extend_env decl_env acc2’, ‘suffix’] mp_tac)
  \\ gvs [compile_env_wf_extend, compile_env_eq_acc]
QED

Theorem compile_decs_cons[local]:
  compile_env_wf env ∧
  compile_decs t n next env envs (d::ds) = (n2,next2,exp,gen2,code) ⇒
  ∃n1 next1 decl_env gen1 code1 tail_exp tail_code.
    source_to_flat$compile_dec t n next env envs d =
      (n1,next1,decl_env,gen1,code1) ∧
    compile_decs t n next env envs [d] = (n1,next1,decl_env,gen1,code1) ∧
    compile_decs t n1 next1 (extend_env decl_env env) gen1 ds =
      (n2,next2,tail_exp,gen2,tail_code) ∧
    code = code1 ++ tail_code ∧
    compile_env_eq exp (extend_env tail_exp decl_env) ∧
    compile_env_wf exp ∧ compile_env_wf tail_exp ∧ compile_env_wf decl_env
Proof
  simp [compile_decs_single]
  \\ rw [compile_decs_def, compile_decs_acc_cons]
  \\ rpt (pairarg_tac \\ fs [])
  \\ gvs []
  \\ qmatch_asmsub_rename_tac
       ‘source_to_flat$compile_dec _ _ _ _ _ _ = (_,_,decl_env,_,_)’
  \\ imp_res_tac (cj 1 compile_dec_wf)
  \\ ‘compile_env_wf empty_env’ by simp [compile_env_wf_def, empty_env_def]
  \\ ‘compile_env_eq (extend_env decl_env empty_env) (extend_env empty_env decl_env)’
    by simp [compile_env_eq_def, extend_env_def, empty_env_def]
  \\ ‘compile_env_wf (extend_env decl_env env) ∧
      compile_env_wf (extend_env decl_env empty_env)’
    by simp [compile_env_wf_extend]
  \\ drule_all compile_decs_acc_exports
  \\ strip_tac
  \\ ‘compile_env_wf exp ∧ compile_env_wf exp1’
    by metis_tac [cj 2 compile_dec_wf]
  \\ gvs []
QED

Theorem compile_env_eq_transfer[local]:
  compile_env_wf e1 ∧ compile_env_wf e2 ∧ compile_env_eq e1 e2 ⇒
  (global_env_inv genv e1 sh env ⇔ global_env_inv genv e2 sh env) ∧
  (env_domain_eq e1 env ⇔ env_domain_eq e2 env)
Proof
  rw [compile_env_wf_def, compile_env_eq_def, v_rel_global_eqn, env_domain_eq_def]
QED

Theorem compile_correct:
  (∀ ^s env es s' r genv comp_map env_i1 ^s_i1 es_i1 t gen idxs.
    evalSem$evaluate s env es = (s', r) ∧
    invariant interp g gen genv idxs s s_i1 ∧
    env_all_rel genv comp_map env env_i1 ∧
    env_gen_rel gen s.eval_state ∧
    r ≠ Rerr (Rabort Rtype_error) ∧
    es_i1 = compile_exps t comp_map es
    ⇒
    ?s'_i1 r_i1 genv'.
    flatSem$evaluate env_i1 s_i1 es_i1 = (s'_i1, exn_result r_i1) ∧
    result_rel (LIST_REL o v_rel) genv' r r_i1 ∧
    s_rel genv' s' s'_i1 ∧
    (~ abort r ⇒
      invariant interp g gen genv' idxs s' s'_i1 ∧
      env_gen_rel gen s'.eval_state ∧
      orac_forward_rel interp s.eval_state s'.eval_state ∧
      genv.c ⊑ genv'.c ∧
      genv.tys ⊑ genv'.tys ∧
      subglobals genv.v genv'.v)
  ) ∧
  (∀ ^s env v pes err_v genv comp_map s' r env_i1 ^s_i1 v_i1 pes_i1
         err_v_i1 t gen idxs.
    evalSem$evaluate_match s env v pes err_v = (s', r) ∧
    invariant interp g gen genv idxs s s_i1 ∧
    env_all_rel genv comp_map env env_i1 ∧
    v_rel genv v v_i1 ∧
    env_gen_rel gen s.eval_state ∧
    r ≠ Rerr (Rabort Rtype_error) ∧
    pes_i1 = compile_pes t comp_map pes ∧
    v_rel genv err_v err_v_i1
    ⇒
    ?s'_i1 r_i1 genv'.
    flatSem$evaluate_match env_i1 s_i1 v_i1 pes_i1 err_v_i1 =
      (s'_i1, exn_result r_i1) ∧
    result_rel (LIST_REL o v_rel) genv' r r_i1 ∧
    s_rel genv' s' s'_i1 ∧
    (~ abort r ⇒
      invariant interp g gen genv' idxs s' s'_i1 ∧
      env_gen_rel gen s'.eval_state ∧
      orac_forward_rel interp s.eval_state s'.eval_state ∧
      genv.c ⊑ genv'.c ∧
      genv.tys ⊑ genv'.tys ∧
      subglobals genv.v genv'.v)
  ) ∧
  (∀ ^s env ds s' r path t idx end_idx os comp_map ^s_i1 idx'
        comp_map' ds_i1 t' genv gen gen'.
    evalSem$evaluate_decs s env ds = (s',r) ∧
    invariant interp g gen genv (idx, end_idx, os) s s_i1 ∧
    source_to_flat$compile_decs path t idx comp_map gen ds =
        (t', idx', comp_map', gen', ds_i1) ∧
    global_env_inv genv comp_map {} env ∧
    env_domain_eq comp_map env ∧
    r ≠ Rerr (Rabort Rtype_error) ∧
    env_gen_rel gen s.eval_state ∧
    env_gen_future_rel interp gen' s.eval_state ∧
    idx_prev idx' end_idx
    ⇒
    ? ^s1_i1 genv' r_i1.
    flatSem$evaluate_decs s_i1 ds_i1 = (s1_i1,r_i1) ∧
    s_rel genv' s' s1_i1 ∧
    (~ abort r ⇒
      invariant interp g gen' genv' (idx', end_idx, os) s' s1_i1 ∧
      orac_forward_rel interp s.eval_state s'.eval_state ∧
      genv.c ⊑ genv'.c ∧
      genv.tys ⊑ genv'.tys ∧
      subglobals genv.v genv'.v
    ) ∧
    (!env'.
      r = Rval env'
      ⇒
      r_i1 = NONE ∧
      env_domain_eq comp_map' env' ∧
      env_gen_rel gen' s'.eval_state ∧
      global_env_inv genv' comp_map' {} env') ∧
    (!err.
      r = Rerr err
      ⇒
      ?err_i1.
        r_i1 = SOME (exn_error err_i1) ∧
        result_rel (\a b (c:'a). T) genv' (Rerr err) (Rerr err_i1))
  )
Proof
  ho_match_mp_tac (name_ind_cases [] evalSemTheory.full_evaluate_ind)
  \\ rw [evalSemTheory.full_evaluate_def, evaluate_def,
    compile_exp_def, compile_decs_nil, compile_decs_single,
    REWRITE_RULE [GSYM compile_decs_def] compile_decs_acc_def]
  \\ imp_res_tac invariant_IMP_s_rel
  \\ fs [result_rel_eqns, v_rel_eqns_non_global]
  >~ [‘Case (_ :: _ :: _)’] >- suspend "seq"
  >~ [‘Case [Raise _]’] >- suspend "Raise"
  >~ [‘Case [Handle _ _]’] >- suspend "Handle"
  >~ [‘Case [Con _ _]’] >- suspend "Con"
  >~ [‘Case [Var _]’] >- suspend "Var"
  >~ [‘Case [Fun _ _]’] >- suspend "Fun"
  >~ [‘Case [App _ _]’] >- suspend "App"
  >~ [‘Case [Log _ _ _]’] >- suspend "Log"
  >~ [‘Case [If _ _ _]’] >- suspend "If"
  >~ [‘Case [Mat _ _]’] >- suspend "Mat"
  >~ [‘Case [Let _ _ _]’] >- suspend "Let"
  >~ [‘Case [Letrec _ _]’] >- suspend "Letrec"
  >~ [`Case [Open _ _]`] >- suspend "Open"
  >~ [‘Case [Assert _ _]’] >- suspend "Assert"
  >~ [‘Case ((_, _, _) :: _)’] >- suspend "pattern"
  >~ [‘Case ([] : ast$dec list)’] >- suspend "empty_decs"
  >~ [‘Case ((_ :: _ :: _) : ast$dec list)’] >- suspend "cons_decs"
  >~ [‘Case [Dlet _ _ _]’] >- suspend "Dlet"
  >~ [‘Case [Dletrec _ _]’] >- suspend "Dletrec"
  >~ [‘Case [Dtype _ _]’] >- suspend "Dtype"
  >~ [‘Case [Dtabbrev _ _ _ _]’] >- suspend "Dtabbrev"
  >~ [‘Case [Denv _]’] >- suspend "Denv"
  >~ [‘Case [Dexn _ _ _]’] >- suspend "Dexn"
  >~ [‘Case [Dopen _ _]’] >- suspend "Dopen"
  >~ [‘Case [Dmod _ _]’] >- suspend "Dmod"
  >~ [‘Case [Dlocal _ _]’] >- suspend "Dlocal"
  \\ qexists_tac `genv`
  \\ simp [subglobals_refl]
QED

Resume compile_correct[Assert]:
  gvs [AllCaseEqs()]
  \\ first_x_assum drule_all
  \\ disch_then (qspec_then ‘t’ strip_assume_tac)
  \\ first_assum (irule_at Any) \\ simp []
QED

Resume compile_correct[Open]:
  Cases_on `open_dec_env path env` >> fs [] >>
  rename1 `open_dec_env path env = SOME opened` >>
  fs [env_all_rel_cases] >>
  drule_all lookup_env_rel_open >>
  disch_then (qx_choose_then `opened_map` strip_assume_tac) >>
  `lookup_env_rel (v_rel genv) genv (extend_env opened_map comp_map)
     (extend_dec_env opened env) env_i1.v`
    by metis_tac [lookup_env_rel_extend] >>
  simp []
QED

val trans_thms = [SUBMAP_TRANS, SUBSET_TRANS,
    subglobals_trans, orac_forward_rel_trans];

Resume compile_correct[seq]:
  rw []
  \\ fs [pair_case_eq] \\ fs []
  \\ first_x_assum (drule_then (drule_then drule))
  \\ disch_then (qspec_then ‘t’ mp_tac)
  \\ reverse (fs [result_case_eq])
  >- (
    rw []
    \\ fs [result_rel_cases]
    \\ asm_exists_tac \\ simp []
  )
  \\ fs [pair_case_eq]
  \\ rveq \\ fs []
  \\ rw []
  \\ fs [result_rel_cases]
  \\ rveq \\ fs []
  \\ drule_then drule env_all_rel_weak
  \\ rw []
  \\ first_x_assum (drule_then (drule_then drule))
  \\ disch_then (qspec_then ‘t’ mp_tac)
  \\ simp []
  \\ impl_tac >- (CCONTR_TAC >> fs [])
  \\ imp_res_tac evaluate_sing \\ fs [] \\ rveq \\ fs []
  \\ rw [] \\ fs [] \\ rveq \\ fs []
  \\ metis_tac (v_rel_weak :: trans_thms)
QED

Resume compile_correct[Raise]:
  rw []
  \\ fs [pair_case_eq]
  \\ rveq \\ fs []
  \\ first_x_assum (drule_then (drule_then drule))
  \\ disch_then (qspec_then ‘t’ mp_tac)
  \\ simp []
  \\ impl_tac >- (CCONTR_TAC \\ fs [])
  \\ rw []
  \\ fs [result_rel_cases] \\ rveq \\ fs [] \\ rveq \\ fs []
  \\ imp_res_tac evalSemPropsTheory.evaluate_sing
  \\ imp_res_tac evaluate_sing
  \\ rveq \\ fs []
  \\ asm_exists_tac \\ simp []
QED

Resume compile_correct[Handle]:
  rw []
  \\ fs [pair_case_eq] \\ fs []
  \\ first_x_assum (drule_then (drule_then drule))
  \\ disch_then (qspec_then ‘t’ mp_tac)
  \\ simp []
  \\ impl_tac >- (CCONTR_TAC \\ fs [])
  \\ rw []
  \\ imp_res_tac result_rel_imp \\ fs [] \\ rveq \\ fs []
  \\ TRY (asm_exists_tac \\ simp [])
  \\ fs [bool_case_eq, Q.ISPEC `(a, b)` EQ_SYM_EQ]
  \\ drule_then drule env_all_rel_weak
  \\ rw []
  \\ first_x_assum (drule_then drule)
  \\ rpt (disch_then drule)
  \\ disch_then (qspec_then ‘t’ mp_tac)
  \\ DEP_REWRITE_TAC [GEN_ALL can_pmatch_all_compile_pes]
  \\ rw [] \\ fs []
  \\ metis_tac trans_thms
QED

Resume compile_correct[Con]:
  rw []
  \\ fs [pair_case_eq] \\ fs []
  \\ first_x_assum (drule_then (drule_then drule))
  \\ disch_then (qspec_then ‘t’ mp_tac)
  \\ simp []
  \\ impl_tac >- (CCONTR_TAC \\ fs [])
  \\ rw []
  \\ fs [do_con_check_def, opt_case_bool_eq, EXISTS_PROD]
  >- (
    (* tuple *)
    rfs [build_conv_def, compile_exps_reverse, evaluate_def]
    \\ imp_res_tac result_rel_imp \\ fs [] \\ rveq \\ fs [result_rel_eqns]
    \\ simp [v_rel_eqns]
    \\ goal_assum (first_assum o mp_then (Pat `s_rel`) mp_tac)
    \\ simp []
  )
  (* named constructor *)
  \\ rveq \\ fs [build_conv_def, compile_exps_reverse, evaluate_def]
  \\ imp_res_tac env_all_rel_global_env_inv
  \\ fs [env_all_rel_cases] \\ rveq \\ fs []
  \\ fs [v_rel_global_eqn]
  \\ first_x_assum drule
  \\ rw [EXISTS_PROD]
  \\ simp [type_group_id_type_MAP, evaluate_def]
  \\ imp_res_tac result_rel_imp \\ fs [] \\ rveq \\ fs [result_rel_eqns]
  \\ fs [option_case_eq, pair_case_eq] \\ rveq \\ fs []
  \\ goal_assum (qsubterm_then `s_rel _ _ _` mp_tac)
  \\ simp [v_rel_eqns, result_rel_eqns]
  \\ imp_res_tac evalSemPropsTheory.evaluate_length
  \\ fs []
  \\ metis_tac [FLOOKUP_SUBMAP]
QED

Resume compile_correct[Var]:
  rw [] >> fs [option_case_eq, env_all_rel_cases, lookup_env_rel_def] >>
  drule_all nsAll2_nsLookup1 >>
  disch_then (qx_choose_then `compiled_name` strip_assume_tac) >>
  Cases_on `compiled_name` >>
  fs [lookup_var_rel_def, compile_var_res_def, compile_var_def, evaluate_def] >>
  imp_res_tac invariant_globals >> rveq >>
  TRY TOP_CASE_TAC >>
  fs [evaluate_def, do_app_def, result_rel_eqns]
  >~ [‘inline_fun’] >- (
    gvs [] >>
    qmatch_goalsub_rename_tac ‘inline_fun (x::xs) op ys’ >>
    ‘inline_fun (x::xs) op ys = Fun «» x (inline_fun xs op ys)’
      by simp [inline_fun_def] >>
    simp [evaluate_def] >>
    qexists_tac `genv` >> simp [subglobals_refl]) >>
  qexists_tac `genv` >> simp [subglobals_refl] >>
  gvs [v_rel_eqns]
QED

Resume compile_correct[Fun]:
  qexists_tac `genv` >> simp [subglobals_refl] >>
  simp [Once v_rel_cases] >> fs [env_all_rel_cases] >>
  qexistsl_tac [`comp_map`, `t`, `None`] >> simp []
QED

Theorem invariant_change_eval_ref:
  invariant interp g gen genv idxs st st'
  ==>
  invariant interp g gen genv idxs st
    (st' with refs := Refv y :: TL st'.refs)
Proof
  rw [invariant_def]
  \\ fs [s_rel_cases, eval_ref_inv_def]
QED

Theorem declare_env_store_env_id:
  declare_env st.eval_state env = SOME (x, es2) /\
  invariant interp g gen genv idxs st ^s_i1 /\
  env_gen_rel gen st.eval_state /\
  gen_id = gen.generation /\
  id = gen.next /\
  (case src_orac_next_cfg interp st.eval_state of
    | NONE => T
    | SOME c => (case lookup gen_id c.envs.env_gens of
      | NONE => F
      | SOME gen' => (case lookup id gen' of
        | NONE => F
        | SOME e => global_env_inv genv e {} env /\ env_domain_eq e env)))
  ==>
  ?y.
  evaluate_decs s_i1 [store_env_id gen_id id] =
    (s_i1 with refs := Refv y :: TL s_i1.refs, NONE) /\
  invariant interp g (gen with next := gen.next + 1) genv idxs
    (st with eval_state := es2) s_i1
  /\
  (?xs. s_i1.globals = SOME (Loc T 0) :: xs) /\
  v_rel genv x y /\
  orac_forward_rel interp st.eval_state es2
Proof
  fs [invariant_def, s_rel_cases]
  \\ rpt disch_tac
  \\ fs [NOT_NULL_EQ]
  \\ rfs []
  \\ Cases_on `s_i1.globals` \\ fs [eval_ref_inv_def]
  \\ simp [store_env_id_def, evaluate_def, do_app_def, env_id_tuple_def,
    miscTheory.opt_bind_def, store_assign_def]
  \\ rfs []
  \\ rveq \\ fs []
  \\ simp [store_v_same_type_def, LUPDATE_def]
  \\ fs [evalSemTheory.declare_env_def, option_case_eq, src_orac_invs_def]
  \\ every_case_tac \\ fs []
  \\ rveq \\ fs []
  \\ TRY (imp_res_tac step_1 \\ fs [env_gen_rel_def] \\ NO_TAC)
  \\ simp [v_rel_eqns, PULL_EXISTS, nat_to_v_def]
  \\ fs [oEL_THM]
  \\ simp [EL_LUPDATE]
  \\ fs [src_orac_next_cfg_def]
  \\ rw []
  \\ TRY (fs [src_orac_step_invs_def, env_gen_rel_def, orac_rel_def,
    orac_rel_inner_def, src_orac_gen_inv_def] \\ NO_TAC)
  >- (
    fs [idx_range_rel_def, src_orac_next_cfg_def]
    \\ asm_exists_tac
    \\ simp []
  )
  >- (
    fs [src_orac_env_invs_def, src_orac_next_cfg_def]
    \\ rw [EL_LUPDATE]
    \\ Cases_on `id = LENGTH (EL e.generation e.envs)` \\ fs []
    \\ rw [EL_APPEND_IF, EL_CONS_IF]
    \\ rfs [env_gen_rel_def, lookup_env_id_def]
  )
  >- (
    fs [env_gen_inv_def]
    \\ drule_then irule SUBSET_TRANS
    \\ irule pred_setTheory.COUNT_MONO
    \\ simp []
  )
  >- (
    fs [orac_forward_rel_def, eval_state_call_rel_def, EL_LUPDATE]
    \\ fs [orac_config_envs_subspt_def, src_orac_next_cfg_def]
  )
QED

Theorem pmatch_drop_4[local]:
  LENGTH vs = 6 ==>
  pmatch st (Pcon NONE [Pany; Pany; Pany; Pany; Pvar b; Pvar w]) (Conv NONE vs) [] =
  Match [(w, LAST vs); (b, EL 4 vs)]
Proof
  simp [pmatch_def, pmatch_stamps_ok_cases]
  \\ rpt (
    rename [`pmatch_list _ _ pm_vs _`]
    \\ Cases_on `pm_vs` \\ simp [pmatch_def, ADD1]
  )
QED

Theorem drop_4_via_el[local]:
  LENGTH vs = 6 ==> [EL 4 vs; LAST vs] = DROP 4 vs
Proof
  rw [LIST_EQ_REWRITE]
  \\ Cases_on `x` \\ fs [HD_DROP]
  \\ Cases_on `n` \\ fs [EL_DROP]
  \\ DEP_REWRITE_TAC [LAST_EL]
  \\ simp []
  \\ strip_tac
  \\ fs []
QED

Resume compile_correct[App]:
  rpt disch_tac
  \\ drule_then (drule_then assume_tac) evaluate_App_inline_case
  \\ pop_assum (fn th => simp [Once th])
  \\ simp [compile_op_app_def, EVAL “astOp_to_flatOp Opapp”]
  \\ fs [pair_case_eq] \\ fs []
  \\ first_x_assum (drule_then (drule_then drule))
  \\ disch_then (qspec_then ‘t’ mp_tac)
  \\ simp []
  \\ (impl_tac >- (CCONTR_TAC \\ fs []))
  \\ Cases_on `op = AallocEmpty`
  >- (
    (* empty array creation *)
    rpt strip_tac
    \\ fs [semanticPrimitivesTheory.do_app_def]
    \\ every_case_tac \\ fs [] \\ rveq \\ fs []
    >- (
      drule (CONJUNCT1 evalSemPropsTheory.evaluate_length) >>
      rw [] >>
      fs [LENGTH_EQ_NUM_compute] >>
      rveq >> fs [] >>
      simp [compile_exp_def, evaluate_def] >>
      pairarg_tac >>
      fs [store_alloc_def, compile_exp_def] >>
      rpt var_eq_tac >>
      fs [result_rel_cases, Once v_rel_cases] >>
      simp [do_app_def] >>
      pairarg_tac >>
      fs [store_alloc_def] >>
      goal_assum (first_assum o mp_then (Pat `subglobals`) mp_tac) >>
      fs [invariant_def, s_rel_cases] >>
      imp_res_tac NOT_NULL_EQ >>
      rveq >> fs [ADD1] >>
      imp_res_tac LIST_REL_LENGTH >>
      simp [REPLICATE, sv_rel_cases])
    >- (
      rw []
      \\ fs [compile_exps_reverse]
      \\ fs [result_rel_cases] \\ rveq \\ fs []
      \\ drule_then (simp o single) evaluate_foldr_let_err
      \\ goal_assum (first_assum o mp_then (Pat `s_rel`) mp_tac)
      \\ simp []
      )
  )
  \\ reverse (fs [result_case_eq]) \\ rveq \\ fs []
  >- (
    (* Rerr *)
    rw [evaluate_def]
    \\ fs [compile_exps_reverse, result_rel_cases]
    \\ goal_assum (first_assum o mp_then (Pat `s_rel`) mp_tac)
    \\ simp []
    \\ rpt (CASE_TAC \\ fs [])
    \\ gvs [compile_exp_def, evaluate_def]
  )
  \\ Cases_on `op = Eval`
  >- (
    rpt strip_tac
    \\ ‘(∀r. st'.eval_state ≠ SOME (EvalRun r)) ∧
        (∀r. st'.eval_state ≠ SOME (EvalPending r))’
      by (rpt strip_tac \\ gvs [env_gen_rel_def])
    \\ ‘∀vs. do_eval_init vs st'.eval_state (:'ffi) = NONE’
      by (rw [evalSemTheory.do_eval_init_def] \\ every_case_tac \\ gvs [])
    \\ ‘(∀vs. do_eval_fail vs st'.eval_state = NONE) ∧
        ∀x. eval_result st'.eval_state x = x’
      by (rw [evalSemTheory.do_eval_fail_def, evalSemTheory.eval_result_def]
          \\ every_case_tac \\ gvs [])
    \\ fs [evalSemPropsTheory.do_eval_res_not_EvalRun]
    \\ fs [astOp_to_flatOp_def, evaluate_def, compile_exps_reverse,
        evaluate_decs_append, miscTheory.opt_bind_def]
    \\ fs [list_case_eq, option_case_eq, pair_case_eq]
    \\ rveq \\ fs []
    \\ imp_res_tac result_rel_imp \\ fs [result_rel_cases]
    \\ rveq \\ fs []
    \\ fs [compile_exps_reverse, pair_case_eq]
    \\ drule_then drule (Q.SPEC `REVERSE ys` do_eval)
    \\ simp []
    \\ disch_then drule
    \\ rpt strip_tac \\ rveq
    \\ simp [pmatch_drop_4, pat_bindings_def, can_pmatch_all_def]
    \\ simp [evaluate_def, drop_4_via_el]
    \\ drule_then assume_tac invariant_dec_clock
    \\ fs [bool_case_eq] \\ rveq \\ fs []
    >- (
      fs [invariant_def]
      \\ goal_assum (qsubterm_then `s_rel _ _` mp_tac)
      \\ fs [s_rel_cases]
    )
    \\ fs [Q.ISPEC `(a, b)` EQ_SYM_EQ, pair_case_eq]
    \\ fs [inc_compile_prog_def]
    \\ rpt (pairarg_tac \\ fs [])
    \\ rveq \\ fs []
    \\ simp [glob_alloc_def, evaluate_def, do_app_def, Unitv_def]
    \\ first_x_assum (qsubterm_then `source_to_flat$compile_decs _ _ _ _ _ _` mp_tac)
    \\ fs [dec_clock_def, evalSemTheory.dec_clock_def]
    \\ rfs []
    \\ disch_then drule
    \\ simp [idx_prev_refl]
    \\ impl_tac >- (
      rpt strip_tac \\ fs []
    )
    \\ rw []
    \\ fs [evaluate_decs_append]
    \\ reverse (fs [result_case_eq, error_result_case_eq])
    \\ rveq \\ fs [] \\ fsrw_tac [SATISFY_ss] []
    >- (
      rveq \\ fs []
      \\ drule_then (drule_then drule) invariant_end_eval
      \\ rw []
      \\ asm_exists_tac
      \\ imp_res_tac invariant_IMP_s_rel
      \\ simp []
      \\ metis_tac trans_thms
    )
    \\ fs [option_case_eq, pair_case_eq] \\ rveq \\ fs []
    \\ drule_then drule declare_env_store_env_id
    \\ simp []
    \\ impl_tac >- (
      qpat_x_assum `orac_forward_rel _ _ _` mp_tac
      \\ rw [orac_forward_rel_def, orac_config_envs_subspt_def]
      \\ fs [OPTREL_SOME, subspt_lookup, lookup_insert]
      \\ imp_res_tac compile_decs_generation
      \\ fs []
      \\ first_x_assum (qsubterm_then `lookup _ _.envs.env_gens` mp_tac)
      \\ rw []
      >- (
        irule global_env_inv_append
        \\ simp []
        \\ drule_then irule global_env_inv_weak
        \\ fsrw_tac [SATISFY_ss] trans_thms
      )
      >- (
        irule env_domain_eq_append
        \\ imp_res_tac global_env_inv_ms_wf
        \\ simp []
      )
    )
    \\ rw []
    \\ simp [store_lookup_def]
    \\ drule_then drule invariant_end_eval
    \\ simp []
    \\ disch_then (qsubterm_then `orac_config_envs_subspt _ _ _` mp_tac)
    \\ impl_tac >- (
      simp []
      \\ drule_then irule orac_forward_rel_trans
      \\ simp []
    )
    \\ rw []
    \\ simp [miscTheory.opt_bind_def]
    \\ asm_exists_tac
    \\ simp []
    \\ drule_then (qsubterm_then `invariant _ _ _ _ _ _ _` mp_tac)
        invariant_change_eval_ref
    \\ simp []
    \\ metis_tac (invariant_IMP_s_rel :: trans_thms)
  )
  \\ Cases_on `op = Opapp`
  >- (
    (* Opapp *)
    fs [Q.ISPEC `(a, b)` EQ_SYM_EQ, pair_case_eq, option_case_eq] >>
    rw [] >>
    rveq >> fs [] >>
    fs [astOp_to_flatOp_def, evaluate_def, compile_exps_reverse] >>
    fs [result_rel_eqns] >> rveq >> fs [] >>
    drule_then assume_tac EVERY2_REVERSE >>
    drule_then drule do_opapp >>
    rw [] >>
    imp_res_tac invariant_dec_clock >>
    rw []
    >- (
      (* out of clock *)
      fs [] >> rveq >> fs [] >>
      simp [result_rel_eqns] >>
      asm_exists_tac >>
      simp []
    ) >>
    fs [Q.ISPEC `(a, b)` EQ_SYM_EQ] >>
    qpat_x_assum
      `∀genv2 comp_map2 env_i12 s_i12 t2 gen2 idxs2.
        invariant interp g gen2 genv2 idxs2 (dec_clock st') s_i12 ∧
        env_all_rel genv2 comp_map2 env' env_i12 ∧
        env_gen_rel gen2 (dec_clock st').eval_state ⇒ _`
      mp_tac >>
    disch_then (drule_then drule) >>
    simp [evalSemTheory.dec_clock_def, dec_clock_def] >>
    disch_then (qsubterm_then `evaluate _ _ _` mp_tac) >>
    rw [] >>
    fs [evalSemTheory.dec_clock_def, dec_clock_def] >>
    metis_tac (SUBSET_TRANS :: trans_thms)
  )
  \\ Cases_on `op = Env_id`
  >- (
    fs [option_case_eq, pair_case_eq, result_rel_eqns]
    \\ rw []
    \\ fs [semanticPrimitivesTheory.do_app_def]
    \\ fs [case_eq_thms, semanticPrimitivesTheory.v_case_eq, pair_case_eq]
    \\ rveq \\ fs []
    \\ fs [v_rel_eqns]
    \\ rveq \\ fs []
    \\ imp_res_tac evaluate_length
    \\ fs [compile_exps_length]
    \\ fs [LENGTH_EQ_NUM_compute]
    \\ fs [compile_exp_def]
    \\ rw [result_rel_eqns, v_rel_eqns]
    \\ asm_exists_tac \\ fs []
    \\ fs [invariant_def, s_rel_cases]
  ) >>
  Cases_on ‘op = ThunkOp ForceThunk’ >> gs[]
  >- (
    gvs[AllCaseEqs(), evalSemTheory.dec_clock_def, flatSemTheory.dec_clock_def,
        PULL_EXISTS] >> rw[]
    >- (
      gvs[astOp_to_flatOp_def, evaluate_def, compile_exps_reverse,
          AllCaseEqs()] >>
      qpat_x_assum `result_rel _ _ _ r_i1` mp_tac >>
      rw[Once result_rel_cases] >>
      gvs[oneline semanticPrimitivesTheory.dest_thunk_def, AllCaseEqs()] >>
      rgs[Once v_rel_cases] >> gvs[] >>
      simp[dest_thunk_def, AllCaseEqs(), PULL_EXISTS] >>
      gvs[store_lookup_def, s_rel_cases, LIST_REL_EL_EQN] >>
      `∃v''. EL n (TL s'_i1.refs) = Thunk Evaluated v'' ∧
             v_rel genv' v v''` by (
        first_x_assum (qspec_then`n` mp_tac) >>
        gvs[] >> rw[Once sv_rel_cases]) >>
      simp[REWRITE_RULE [ADD1] EL, Once result_rel_cases] >>
      goal_assum drule >> rw[])
    >- (
      gvs[astOp_to_flatOp_def, evaluate_def, compile_exps_reverse,
          AllCaseEqs()] >>
      qpat_x_assum `result_rel _ _ _ r_i1` mp_tac >>
      rw[Once result_rel_cases] >>
      gvs[oneline semanticPrimitivesTheory.dest_thunk_def, AllCaseEqs()] >>
      rgs[Once v_rel_cases] >> gvs[] >>
      simp[dest_thunk_def, AllCaseEqs(), PULL_EXISTS] >>
      gvs[store_lookup_def, s_rel_cases, LIST_REL_EL_EQN] >>
      `∃v'. EL n (TL s'_i1.refs) = Thunk NotEvaluated v' ∧
             v_rel genv' v v'` by (
        qpat_x_assum
          `∀n'. n' < LENGTH s'_i1.refs - 1 ⇒
            sv_rel genv' (EL n' st'.refs) (EL n' (TL s'_i1.refs))`
          (qspec_then `n` mp_tac) >>
        gvs[] >> rw[Once sv_rel_cases]) >>
      simp[REWRITE_RULE [ADD1] EL, Once result_rel_cases, PULL_EXISTS] >>
      simp[AppUnit_def, dec_clock_def] >>
      ntac 5 $ simp[Once evaluate_def] >>
      drule do_opapp >> simp[PULL_EXISTS] >>
      disch_then drule >> simp[Once v_rel_cases] >> strip_tac >> gvs[] >>
      goal_assum drule >> simp[]
      )
    >- (
      gvs[astOp_to_flatOp_def, evaluate_def, compile_exps_reverse,
          AllCaseEqs()] >>
      qpat_x_assum `result_rel _ _ _ r_i1` mp_tac >>
      rw[Once result_rel_cases] >>
      gvs[oneline semanticPrimitivesTheory.dest_thunk_def, AllCaseEqs()] >>
      rgs[Once v_rel_cases] >> gvs[] >>
      simp[dest_thunk_def, AllCaseEqs(), PULL_EXISTS] >>
      gvs[store_lookup_def, s_rel_cases, LIST_REL_EL_EQN] >>
      `∃v'. EL n (TL s'_i1.refs) = Thunk NotEvaluated v' ∧
             v_rel genv' v v'` by (
        first_x_assum (qspec_then`n` mp_tac) >>
        gvs[] >> rw[Once sv_rel_cases]) >>
      simp[REWRITE_RULE [ADD1] EL, Once result_rel_cases, PULL_EXISTS] >>
      simp[AppUnit_def, dec_clock_def] >>
      ntac 5 $ simp[Once evaluate_def] >>
      drule do_opapp >> simp[PULL_EXISTS] >>
      disch_then drule >> simp[Once v_rel_cases] >> strip_tac >> gvs[] >>
      dxrule invariant_dec_clock >> strip_tac >>
      gvs[evalSemTheory.dec_clock_def, flatSemTheory.dec_clock_def] >>
      qmatch_asmsub_rename_tac `do_opapp _ = SOME (_,compile_exp force_trace _ _)` >>
      last_x_assum drule_all >>
      disch_then (qspec_then `force_trace` assume_tac) >> gvs[] >>
      gvs[Once result_rel_cases] >>
      gvs[oneline semanticPrimitivesTheory.update_thunk_def,
          oneline flatSemTheory.update_thunk_def, AllCaseEqs()] >>
      `dest_thunk [y] s'_i1'.refs = NotThunk` by (
        qpat_x_assum `v_rel _ v'3' y` mp_tac >>
        Cases_on `v'3'` >> Cases_on `y` >>
        rw[Once v_rel_cases, dest_thunk_def, Boolv_def] >>
        gvs[semanticPrimitivesTheory.dest_thunk_def, store_lookup_def] >>
        reverse $ rw []
        >- (Cases_on `s'_i1'.refs` >> gvs []) >>
        `n' < LENGTH s'_i1'.refs -1` by (Cases_on `s'_i1'.refs` >> gvs[]) >>
        gvs[] >>
        first_x_assum drule >> simp[REWRITE_RULE [ADD1] EL] >>
        Cases_on `EL n' st2.refs` >> Cases_on `EL n' (TL s'_i1'.refs)` >>
        rw[Once sv_rel_cases] >> gvs[] >> Cases_on `t'` >> gvs[]) >> gvs[] >>
      Cases_on `s'_i1'.refs` >> gvs[] >>
      qexists `genv'3'` >> gvs[] >>
      imp_res_tac SUBMAP_TRANS >> gvs[] >>
      imp_res_tac subglobals_trans >> gvs[] >>
      gvs[store_assign_def, store_v_same_type_def, REWRITE_RULE [ADD1] EL] >>
      rw[]
      >- (
        first_x_assum drule >>
        Cases_on `EL n st2.refs` >> Cases_on `EL n t'` >> gvs[] >>
        rw[Once sv_rel_cases])
      >- rw[REWRITE_RULE [ADD1] LUPDATE_def]
      >- (
        rw[REWRITE_RULE [ADD1] LUPDATE_def, EL_LUPDATE] >>
        simp[Once sv_rel_cases])
      >- (
        rw[REWRITE_RULE [ADD1] LUPDATE_def] >>
        gvs[invariant_def] >>
        rw[REWRITE_RULE [ADD1] LUPDATE_def] >>
        gvs[s_rel_cases, LIST_REL_EL_EQN] >>
        rw[EL_LUPDATE] >> simp[Once sv_rel_cases])
      >- (
        gvs[evalSemTheory.dec_clock_def] >>
        drule_then irule orac_forward_rel_trans >> gvs[])
    )
    >- (
      gvs[astOp_to_flatOp_def, evaluate_def, compile_exps_reverse,
          AllCaseEqs()] >>
      qpat_x_assum `result_rel _ _ _ r_i1` mp_tac >>
      rw[Once result_rel_cases] >>
      gvs[oneline semanticPrimitivesTheory.dest_thunk_def, AllCaseEqs()] >>
      rgs[Once v_rel_cases] >> gvs[] >>
      simp[dest_thunk_def, AllCaseEqs(), PULL_EXISTS] >>
      gvs[store_lookup_def, s_rel_cases, LIST_REL_EL_EQN] >>
      `∃v'. EL n (TL s'_i1.refs) = Thunk NotEvaluated v' ∧
             v_rel genv' v v'` by (
        first_x_assum (qspec_then`n` mp_tac) >>
        gvs[] >> rw[Once sv_rel_cases]) >>
      simp[REWRITE_RULE [ADD1] EL, Once result_rel_cases, PULL_EXISTS] >>
      simp[AppUnit_def, dec_clock_def] >>
      ntac 5 $ simp[Once evaluate_def] >>
      drule do_opapp >> simp[PULL_EXISTS] >>
      disch_then drule >> simp[Once v_rel_cases] >> strip_tac >> gvs[] >>
      dxrule invariant_dec_clock >> strip_tac >>
      gvs[evalSemTheory.dec_clock_def, flatSemTheory.dec_clock_def] >>
      qmatch_asmsub_rename_tac `do_opapp _ = SOME (_,compile_exp force_trace _ _)` >>
      last_x_assum drule_all >>
      disch_then (qspec_then `force_trace` assume_tac) >> gvs[] >>
      qpat_x_assum `result_rel _ _ _ r_i1` mp_tac >> rw[Once result_rel_cases] >>
      goal_assum drule >> simp[] >>
      imp_res_tac SUBMAP_TRANS >> gvs[] >>
      imp_res_tac subglobals_trans >> gvs[] >>
      drule_then irule orac_forward_rel_trans >> gvs[]
    )
  )
  >> Cases_on ‘op = PtrEq’ >> gs[]
  >- (
    strip_tac
    \\ gvs [AllCaseEqs()]
    >- (
      gvs [result_rel_cases]
      \\ fs [evaluate_def, compile_exps_reverse, astOp_to_flatOp_def]
      \\ gvs [listTheory.SWAP_REVERSE_SYM]
      \\ fs [flatSemTheory.do_app_def]
      \\ `genv_c_ok genv'.c` by fs [invariant_def]
      \\ imp_res_tac do_eq \\ fs [AllCaseEqs()]
      \\ qexists_tac `genv'`
      \\ `st'.ptr_eq_oracle = s'_i1.ptr_eq_oracle` by fs [s_rel_cases]
      \\ fs [v_rel_lems]
      \\ fs [invariant_def, s_rel_cases]
    )
    \\ gvs [result_rel_cases]
    \\ fs [evaluate_def, compile_exps_reverse, astOp_to_flatOp_def]
    \\ gvs [listTheory.SWAP_REVERSE_SYM]
    \\ fs [flatSemTheory.do_app_def]
    \\ `genv_c_ok genv'.c` by fs [invariant_def]
    \\ imp_res_tac do_eq \\ fs [AllCaseEqs()]
    \\ qexists_tac `genv'`
    \\ fs [v_rel_lems]) >>
  fs [Q.ISPEC `(a, b)` EQ_SYM_EQ, option_case_eq, pair_case_eq] >>
  rw [] >>
  rveq >> fs [] >>
  fs [result_rel_eqns] >> rveq >> fs [] >>
  drule_then assume_tac EVERY2_REVERSE >>
  imp_res_tac s_rel_cases >>
  drule do_app >> simp [] >>
  rpt (disch_then drule) >>
  (impl_tac >- fs [invariant_def, s_rel_cases]) >>
  rw [] >>
  `astOp_to_flatOp op ≠ Src Opapp ∧ astOp_to_flatOp op ≠ Src Eval ∧
   astOp_to_flatOp op ≠ Src (ThunkOp ForceThunk) ∧
   astOp_to_flatOp op ≠ Src PtrEq`
  by (
    rw [astOp_to_flatOp_def] >>
    Cases_on `op` >>
    simp [] >>
    Cases_on `t'` >> gvs []) >>
  fs [evaluate_def, compile_exps_reverse] >>
  imp_res_tac do_app_state_unchanged >>
  imp_res_tac flatPropsTheory.do_app_ptr_eq_oracle >>
  imp_res_tac do_app_const >>
  rename [`result_rel v_rel genv2`] >>
  qexists_tac `genv2` >>
  simp [] >>
  conj_tac >- fs [result_rel_cases] >>
  qpat_x_assum `invariant interp g gen genv2 idxs st' s'_i1` mp_tac >>
  simp [invariant_def, s_rel_cases] >>
  rpt (TOP_CASE_TAC >> gs[result_rel_cases, semanticPrimitivesTheory.Boolv_def, Boolv_def, v_rel_eqns])
QED



Resume compile_correct[Log]:
  rw [] >>
  fs [pair_case_eq] >> fs [] >>
  qpat_x_assum
    `∀genv2 comp_map2 env_i12 s_i12 t2 gen2 idxs2.
      invariant interp g gen2 genv2 idxs2 s s_i12 ∧
      env_all_rel genv2 comp_map2 env env_i12 ∧
      env_gen_rel gen2 s.eval_state ∧
      v3 ≠ Rerr (Rabort Rtype_error) ⇒ _`
    mp_tac >>
  disch_then (drule_then (drule_then drule)) >>
  disch_then (qspec_then ‘t’ mp_tac) >>
  simp [] >>
  impl_tac >- ( strip_tac >> full_simp_tac(srw_ss())[] ) >>
  rw [] >>
  reverse (fs [result_case_eq]) >> rveq >> fs []
  >- (
    goal_assum (qsubterm_then `invariant _ _ _ _` mp_tac) >>
    fs [result_rel_cases] >> rveq >> fs [] >>
    every_case_tac >>
    simp [evaluate_def]
  ) >>
  imp_res_tac evalSemPropsTheory.evaluate_sing >>
  reverse (fs [option_case_eq, exp_or_val_case_eq, result_rel_eqns])
  >- (
    rveq >> fs [] >>
    fs [evaluate_def, do_if_def, do_log_def, bool_case_eq] >> rveq >> fs [] >>
    goal_assum (qsubterm_then `invariant _ _ _ _` mp_tac) >>
    fs [invariant_def, v_rel_Bool_eqn, Boolv_11] >>
    drule_then (fn t => simp [t]) evaluate_Bool >>
    simp [result_rel_eqns, v_rel_Bool_eqn]
  ) >>
  fs [] >> rveq >> fs [] >>
  drule_then drule env_all_rel_weak >>
  rw [] >>
  qpat_x_assum
    `∀genv2 comp_map2 env_i12 s_i12 t2 gen2 idxs2.
      invariant interp g gen2 genv2 idxs2 st' s_i12 ∧
      env_all_rel genv2 comp_map2 env env_i12 ∧
      env_gen_rel gen2 st'.eval_state ⇒ _`
    mp_tac >>
  disch_then (drule_then (drule_then drule)) >>
  disch_then (qspec_then ‘t’ mp_tac) >>
  rw [] >>
  goal_assum (qsubterm_then `invariant _ _ _ _` mp_tac) >>
  fs [evaluate_def, do_if_def, do_log_def, bool_case_eq] >> rveq >> fs [] >>
  fs [invariant_def, v_rel_Bool_eqn, Boolv_11] >>
  metis_tac trans_thms
QED

Resume compile_correct[If]:
  rw [] >> fs [pair_case_eq] >> fs [] >>
  qpat_x_assum
    `∀genv2 comp_map2 env_i12 s_i12 t2 gen2 idxs2.
      invariant interp g gen2 genv2 idxs2 s s_i12 ∧
      env_all_rel genv2 comp_map2 env env_i12 ∧
      env_gen_rel gen2 s.eval_state ∧
      _ ≠ Rerr (Rabort Rtype_error) ⇒ _`
    mp_tac >>
  disch_then (drule_then (drule_then drule)) >>
  disch_then (qspec_then ‘t’ mp_tac) >>
  simp [] >>
  (impl_tac >- (CCONTR_TAC >> fs [])) >>
  rw [] >>
  imp_res_tac result_rel_imp >> rveq >> fs [] >> rveq >> fs [result_rel_eqns] >>
  TRY (asm_exists_tac >> simp [] >> NO_TAC) >>
  fs [option_case_eq] >> fs [] >>
  drule_then drule env_all_rel_weak >>
  rw [] >>
  qpat_x_assum
    `∀genv2 comp_map2 env_i12 s_i12 t2 gen2 idxs2.
      invariant interp g gen2 genv2 idxs2 st' s_i12 ∧
      env_all_rel genv2 comp_map2 env env_i12 ∧
      env_gen_rel gen2 st'.eval_state ⇒ _`
    mp_tac >>
  disch_then (drule_then (drule_then drule)) >>
  disch_then (qspec_then ‘t’ mp_tac) >>
  rw [] >>
  imp_res_tac evalSemPropsTheory.evaluate_sing >>
  goal_assum (qsubterm_then `invariant _ _ _ _` mp_tac) >>
  fs [semanticPrimitivesTheory.do_if_def, bool_case_eq] >> rveq >> fs [] >>
  fs [invariant_def, do_if_def] >>
  rfs [v_rel_Bool_eqn, Boolv_11] >>
  metis_tac trans_thms
QED

Resume compile_correct[Mat]:
  rw [] \\ fs [pair_case_eq] \\ fs []
  \\ qpat_x_assum
    `∀genv2 comp_map2 env_i12 s_i12 t2 gen2 idxs2.
      invariant interp g gen2 genv2 idxs2 s s_i12 ∧
      env_all_rel genv2 comp_map2 env env_i12 ∧
      env_gen_rel gen2 s.eval_state ∧
      _ ≠ Rerr (Rabort Rtype_error) ⇒ _`
    mp_tac
  \\ disch_then (drule_then (drule_then drule))
  \\ disch_then (qspec_then ‘t’ mp_tac)
  \\ simp []
  \\ (impl_tac >- (CCONTR_TAC >> fs []))
  \\ rw []
  \\ imp_res_tac result_rel_imp \\ fs [] \\ rveq \\ fs [result_rel_eqns]
  \\ TRY (asm_exists_tac \\ simp [])
  \\ fs [bool_case_eq, Q.ISPEC `(a, b)` EQ_SYM_EQ]
  \\ imp_res_tac evalSemPropsTheory.evaluate_sing
  \\ fs [] \\ rveq \\ fs []
  \\ drule_then drule env_all_rel_weak
  \\ rw []
  \\ first_x_assum (drule_then (drule_then (drule_then drule)))
  \\ disch_then (qspec_then `bind_exn_v` mp_tac)
  \\ disch_then (qspec_then ‘t’ mp_tac)
  \\ DEP_REWRITE_TAC [GEN_ALL can_pmatch_all_compile_pes]
  \\ conj_tac >- metis_tac []
  \\ impl_tac >- (fs [invariant_def, v_rel_lems])
  \\ rw []
  \\ simp []
  \\ metis_tac trans_thms
QED

Resume compile_correct[Let]:
  rw [] \\ fs [pair_case_eq] \\ fs []
  \\ qpat_x_assum
    `∀genv2 comp_map2 env_i12 s_i12 t2 gen2 idxs2.
      invariant interp g gen2 genv2 idxs2 s s_i12 ∧
      env_all_rel genv2 comp_map2 env env_i12 ∧
      env_gen_rel gen2 s.eval_state ∧
      _ ≠ Rerr (Rabort Rtype_error) ⇒ _`
    mp_tac
  \\ disch_then (drule_then (drule_then drule))
  \\ simp [GSYM PULL_FORALL]
  \\ (impl_tac >- (CCONTR_TAC >> fs []))
  \\ rw []
  \\ rename [`Let opt_name _ _`]
  \\ namedCases_on `opt_name` ["", "binder"]
  >- (
    pop_assum (qspec_then `t` strip_assume_tac) >>
    simp [compile_exp_def, evaluate_def] >>
    reverse (imp_res_tac result_rel_imp >> fs [] >> rveq >> fs [result_rel_eqns])
    >- (asm_exists_tac >> simp [])
    >- (asm_exists_tac >> simp []) >>
    fs [namespaceTheory.nsOptBind_def, miscTheory.opt_bind_def] >>
    drule_then drule env_all_rel_weak >> rw [] >>
    qpat_x_assum
      `∀genv2 comp_map2 env_i12 s_i12 t2 gen2 idxs2.
        invariant interp g gen2 genv2 idxs2 st' s_i12 ∧
        env_all_rel genv2 comp_map2 _ env_i12 ∧
        env_gen_rel gen2 st'.eval_state ⇒ _`
      mp_tac >>
    disch_then (drule_then (drule_then drule)) >>
    disch_then (qspec_then `t` mp_tac) >> rw [] >>
    simp [opt_bind_lem, env_updated_lem] >>
    metis_tac trans_thms
  )
  >> pop_assum (qspec_then `binder::t` strip_assume_tac) >>
  simp [compile_exp_def, evaluate_def] >>
  reverse (imp_res_tac result_rel_imp >> fs [] >> rveq >> fs [result_rel_eqns])
  >- (asm_exists_tac >> simp [])
  >- (asm_exists_tac >> simp []) >>
  drule_then drule env_all_rel_weak >> rw [] >>
  imp_res_tac evaluate_sing >> fs [] >> rveq >> fs [] >>
  last_x_assum mp_tac >>
  disch_then (qsubterm_then `evaluate _ _ _` mp_tac) >>
  disch_then drule >>
  impl_tac
  >- (
    fs [env_all_rel_cases, namespaceTheory.nsOptBind_def,
        miscTheory.opt_bind_def] >>
    irule lookup_env_rel_bind >> simp []) >>
  rw [] >> simp [] >> metis_tac trans_thms
QED

Resume compile_correct[Letrec]:
  rw [] >> fs [pair_case_eq] >>
  fs [compile_funs_dom2, ELIM_UNCURRY, ETA_THM] >>
  first_x_assum match_mp_tac >> simp [] >>
  fs [env_all_rel_cases] >>
  qspecl_then [`genv`, `comp_map`, `env`, `env_i1`, `funs`, `t`] mp_tac
    (Q.INST [`ts` |-> `REPLICATE (LENGTH (funs : (mlstring # mlstring # ast$exp) list)) None`,
             `funs'` |-> `funs`]
      do_app_rec_help) >>
  simp [] >> strip_tac >>
  drule lookup_env_rel_bind_locals >>
  disch_then (qspecl_then
    [`REPLICATE (LENGTH funs) None`, `comp_map`, `env`, `env_i1.v`] mp_tac) >>
  simp [compile_funs_map, MAP_MAP_o, o_DEF, LAMBDA_PROD,
        semanticPrimitivesPropsTheory.build_rec_env_merge,
        flatPropsTheory.build_rec_env_merge] >>
  qspecl_then [`comp_map.v`, `MAP FST funs`] mp_tac
    (Q.GEN `comp_map`
      (Q.INST [`ts` |-> `[]`, `locals` |-> `[]`, `t` |-> `None`]
        msBindList_Local_bind_locals)) >>
  simp [EVAL ``bind_locals [] [] ns``, MAP_MAP_o, o_DEF, LAMBDA_PROD, FST_triple]
QED

Theorem env_all_rel_pattern[local]:
  env_all_rel genv comp_map env env_i1 ∧
  pmatch env.c refs p v [] = Match env1 ∧
  env_rel genv (alist_to_ns env1) env2 ⇒
  env_all_rel genv
    (comp_map with v :=
       msBindList (MAP (λx. (x,Local None x)) (pat_bindings p)) comp_map.v)
    (env with v := nsAppend (alist_to_ns env1) env.v)
    (env_i1 with v := env2 ++ env_i1.v)
Proof
  strip_tac \\
  fs [env_all_rel_cases] \\
  qspecl_then [`comp_map.v`, `pat_bindings p`] mp_tac
    (Q.GEN `comp_map`
      (Q.INST [`ts` |-> `[]`, `locals` |-> `[]`, `t` |-> `None`]
        msBindList_Local_bind_locals)) \\
  simp [EVAL ``bind_locals [] [] ns``] \\
  strip_tac \\ fs [] \\
  drule (CONJUNCT1 pmatch_extend) \\ strip_tac \\
  drule env_rel_dom \\ strip_tac \\ fs [] \\
  `LENGTH (pat_bindings p) = LENGTH env2` by metis_tac [LENGTH_MAP] \\
  drule lookup_env_rel_bind_locals \\
  disch_then (qspecl_then
    [`REPLICATE (LENGTH env2) None`, `comp_map`, `env`, `env_i1.v`] mp_tac) \\
  asm_rewrite_tac [LENGTH_REPLICATE]
QED

Resume compile_correct[pattern]:
  drule_then drule pmatch_invariant
  \\ disch_then (qspecl_then [`v_i1`, `v`, `p`, `comp_map`] mp_tac)
  \\ simp [] \\ strip_tac
  \\ imp_res_tac match_result_rel_imp \\ fs []
  >- (
    first_x_assum (drule_then (drule_then (drule_then drule)))
    \\ disch_then (qspecl_then [`err_v_i1`, `t`] mp_tac) \\ simp []
    \\ Cases_on `g'` \\ simp [compile_exp_def, evaluate_def])
  \\ fs [match_result_rel_def]
  \\ drule_all env_all_rel_pattern \\ strip_tac
  \\ Cases_on `g'` \\ fs [compile_exp_def, evaluate_def]
  \\ Cases_on `evaluate s (env with v := nsAppend (alist_to_ns env1) env.v) [x]`
  \\ rename1 `_ = (s1,gr)` \\ fs []
  \\ `gr ≠ Rerr (Rabort Rtype_error)` by (strip_tac \\ gvs [])
  \\ first_x_assum (drule_then drule) \\ simp []
  \\ disch_then (qspec_then `t` strip_assume_tac)
  \\ rename1 `result_rel _ genv1 gr gr1`
  \\ rename1 `s_rel genv1 s1 t1`
  \\ simp []
  \\ reverse (Cases_on `gr`)
  >- (
    Cases_on `gr1` \\ gvs [result_rel_cases]
    \\ qexists_tac `genv1` \\ gvs [])
  \\ fs [result_rel_eqns]
  \\ imp_res_tac evalSemPropsTheory.evaluate_sing \\ gvs []
  \\ rename1 `v_rel genv1 w w1`
  \\ drule_then drule env_all_rel_weak \\ simp [] \\ strip_tac
  \\ `genv_c_ok genv1.c` by imp_res_tac invariant_genv_c_ok
  \\ imp_res_tac v_rel_Bool_eqn
  \\ Cases_on `w = Boolv T` \\ gvs []
  >- (
    first_x_assum (drule_then (drule_then drule)) \\ simp []
    \\ disch_then (qspec_then `t` strip_assume_tac)
    \\ simp []
    \\ metis_tac trans_thms)
  \\ Cases_on `w = Boolv F` \\ gvs []
  \\ qpat_x_assum `_ = (s',r)` mp_tac
  \\ reverse IF_CASES_TAC >- (strip_tac \\ gvs [])
  \\ strip_tac \\ fs []
  \\ `env_all_rel genv1 comp_map env env_i1` by
       (qpat_x_assum `env_all_rel genv comp_map env env_i1` assume_tac
        \\ drule_then irule env_all_rel_weak \\ simp [])
  \\ `v_rel genv1 v v_i1 ∧ v_rel genv1 err_v err_v_i1` by
       metis_tac [v_rel_weak]
  \\ first_x_assum (drule_then (drule_then (drule_then drule))) \\ simp []
  \\ disch_then (qspecl_then [`err_v_i1`, `t`] mp_tac) \\ simp [] \\ strip_tac
  \\ DEP_REWRITE_TAC [GEN_ALL can_pmatch_all_compile_pes]
  \\ conj_tac >- metis_tac []
  \\ simp [Boolv_11]
  \\ metis_tac trans_thms
QED

Resume compile_correct[empty_decs]:
  (* no decs *)
  rw [] \\ asm_exists_tac \\ simp []
  \\ simp [v_rel_global_eqn, subglobals_refl,
      empty_env_def, env_domain_eq_def]
QED

Resume compile_correct[Dopen]:
  rpt disch_tac >>
  Cases_on `open_dec_env path env`
  >- fs [] >>
  drule_all open_env_invs >>
  strip_tac >>
  gvs [] >>
  qexistsl_tac [`s_i1`, `genv`] >>
  simp [flatSemTheory.evaluate_def, subglobals_refl]
QED

Theorem abort_compile_dec_result[local]:
  abort (combine_dec_result env r) = abort r
Proof
  Cases_on `r` \\ simp [combine_dec_result_def]
QED

Theorem invariant_env_gen_inv[local]:
  invariant interp g gen genv (idx,end_idx,os) s s_i1
  ==>
  env_gen_inv gen
Proof
  simp [invariant_def]
QED

Theorem compile_decs_future_rel:
  compile_decs t n next env envs ds = (n2, next2, env2, envs2, ds2) /\
  env_gen_future_rel interp envs2 eval_state /\
  env_gen_inv envs ==>
  env_gen_future_rel interp envs eval_state
Proof
  rw []
  \\ imp_res_tac compile_decs_generation
  \\ imp_res_tac compile_decs_env_gen_inv
  \\ fs [env_gen_future_rel_def]
  \\ every_case_tac
  \\ fs []
  \\ metis_tac [subspt_trans]
QED

Theorem env_gen_future_rel_forward:
  env_gen_future_rel interp envs eval_state /\
  orac_forward_rel interp eval_state eval_state2 ==>
  env_gen_future_rel interp envs eval_state2
Proof
  rw []
  \\ fs [env_gen_future_rel_def, orac_forward_rel_def,
    orac_config_envs_subspt_def]
  \\ every_case_tac
  \\ fs [OPTREL_SOME]
  \\ imp_res_tac subspt_lookup
  \\ simp []
QED

Resume compile_correct[cons_decs]:
  (* sequence of decs *)
  ‘compile_env_wf comp_map’
    by metis_tac [compile_env_wf_def, global_env_inv_ms_wf]
  \\ drule_all compile_decs_cons
  \\ strip_tac
  \\ ‘∀globals source_env.
        (global_env_inv globals comp_map' {} source_env ⇔
         global_env_inv globals (extend_env tail_exp decl_env) {} source_env) ∧
        (env_domain_eq comp_map' source_env ⇔
         env_domain_eq (extend_env tail_exp decl_env) source_env)’
    by (
      rpt gen_tac
      \\ irule compile_env_eq_transfer
      \\ simp [compile_env_wf_extend])
  \\ rw [] \\ fs [pair_case_eq]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ imp_res_tac compile_decs_idx_prev
  \\ first_x_assum (drule_then drule)
  \\ impl_tac >- (
    fs [invariant_def]
    \\ imp_res_tac compile_decs_env_gen_inv
    \\ imp_res_tac compile_decs_future_rel
    \\ rpt strip_tac \\ fs []
    \\ fsrw_tac [SATISFY_ss] [idx_prev_trans]
  )
  \\ rw []
  \\ simp [evaluate_decs_append]
  \\ reverse (fs [result_case_eq]) \\ rveq \\ fs [] \\ rveq \\ fs []
  >- (
    goal_assum (first_assum o mp_then (Pat `result_rel`) mp_tac)
    \\ rw []
    \\ fs []
    \\ drule_then irule invariant_idx_range_shrink_gen
    \\ imp_res_tac compile_decs_env_gen_inv
    \\ fs []
  )
  \\ fs [pair_case_eq] \\ fs []
  \\ drule_then drule global_env_inv_weak
  \\ rw []
  \\ first_x_assum (drule_then drule)
  \\ simp [global_env_inv_append]
  \\ imp_res_tac env_gen_future_rel_forward
  \\ imp_res_tac global_env_inv_ms_wf
  \\ (impl_tac >- (
    conj_tac
    >- (irule env_domain_eq_append \\ simp [])
    \\ rpt strip_tac \\ fs [combine_dec_result_def]
  ))
  \\ rw []
  \\ simp [abort_compile_dec_result]
  \\ simp [combine_dec_result_def, result_case_eq]
  \\ asm_exists_tac
  \\ rw [] \\ fs []
  \\ fsrw_tac [SATISFY_ss] trans_thms
  >- (
    imp_res_tac global_env_inv_ms_wf
    \\ imp_res_tac env_domain_eq_append
    \\ fs [extend_dec_env_def]
  )
  >- (
    mp_tac global_env_inv_append
    \\ simp [extend_dec_env_def]
    \\ disch_then irule
    \\ imp_res_tac global_env_inv_weak
    \\ simp []
  )
QED

Resume compile_correct[Dlet]:
  rename [‘simple_dlet p e’] >>
  reverse $ Cases_on ‘simple_dlet p e’
  >-
   (rename [‘simple_dlet p e = SOME p_’] >>
    PairCases_on ‘p_’ >> gvs [] >>
    pop_assum mp_tac >>
    simp [simple_dlet_def, AllCaseEqs()] >>
    strip_tac >> gvs [evalSemTheory.evaluate_def] >>
    qpat_x_assum ‘_ = (s',r)’ mp_tac >>
    simp [AllCaseEqs(),semanticPrimitivesTheory.pmatch_def] >>
    strip_tac >> gvs [] >>
    ‘∃t1 i1 k1. nsLookup (ms_to_ns comp_map.v) p_1 = SOME (Glob t1 i1 k1)’ by
      (gvs [v_rel_global_eqn] >> res_tac >> gvs []) >>
    gvs [flatSemTheory.evaluate_def] >>
    first_x_assum $ irule_at $ Pos hd >>
    simp [subglobals_refl] >>
    conj_tac >- simp [env_domain_eq_def] >>
    gvs [v_rel_global_eqn] >>
    gvs [nsLookup_nsBind_If] >>
    res_tac \\ gvs []) >>
  pop_assum $ full_simp_tac std_ss o single >>
  reverse $ Cases_on ‘inline_dlet p e’
  >- (
    qpat_x_assum ‘inline_dlet _ _ = SOME _’ mp_tac >>
    simp [inline_dlet_def, AllCaseEqs()] >> strip_tac >> gvs [] >>
    rename1 ‘exp_info e = InfoFun xs op ys’ >>
    ‘∃y b. e = Fun y b’ by (Cases_on ‘e’ >> gvs [exp_info_def, AllCaseEqs()]) >>
    gvs [] >>
    ‘evaluate s env [Fun y b] = (s, Rval [Closure env y b])’
      by simp [evalSemTheory.evaluate_def] >>
    drule evaluate_exp_info >> asm_rewrite_tac [] >> strip_tac >>
    gvs [evalSemTheory.evaluate_def, semanticPrimitivesTheory.pmatch_def] >>
    simp [flatSemTheory.evaluate_def] >>
    qexists_tac ‘genv’ >> simp [subglobals_refl] >>
    conj_tac >- simp [env_domain_eq_def] >>
    simp [v_rel_global_eqn, nsLookup_nsBind_If] >>
    rw [] >>
    imp_res_tac global_env_inv_ms_wf >>
    ‘inline_fun xs' op ys =
     compile_exp [] (comp_map with v := msBind y (Local None y) comp_map.v)
       (FOLDR Fun (App op (MAP (λy. Var (Short y)) ys)) xs')’
      by (
        imp_res_tac inline_op_props >>
        ‘compile_exps []
           (comp_map with v :=
              FOLDL (λv z. msBind z (Local None z) v)
                (msBind y (Local None y) comp_map.v) xs')
           (MAP (λy. Var (Short y)) ys) = MAP (Var_local None) ys’
          by (
            irule compile_exps_short_vars >> rw [] >>
            gvs [EVERY_MEM] >> first_x_assum drule >> strip_tac >>
            simp [nsLookup_FOLDL_Local,
                  mlstring_namespacePropsTheory.ms_wf_simps]) >>
        simp [compile_exp_FOLDR_Fun, inline_fun_def, compile_exp_def,
              dest_inline_def, compile_op_app_def, join_all_names_def,
              join_all_names_aux_def, mlstringTheory.concat_def]) >>
    pop_assum SUBST1_TAC >>
    simp [Once v_rel_cases] >>
    qexistsl_tac [‘comp_map’, ‘[]’, ‘None’] >> simp [] >>
    irule global_env_inv_lookup_env_rel >> simp []) >>
  qpat_x_assum ‘inline_dlet _ _ = NONE’
    (fn th => full_simp_tac std_ss [th] >> assume_tac th) >>
  rw [] >> fs [pair_case_eq] >> fs [] >>
  `env_all_rel genv comp_map env <|v := []|>` by (
    simp [env_all_rel_cases] >>
    irule global_env_inv_lookup_env_rel >> simp []) >>
  first_x_assum (drule_then drule) >>
  simp [] >>
  disch_then $ qspec_then ‘(REVERSE (pat_bindings p) ++ path)’ mp_tac >>
  (impl_tac >- (CCONTR_TAC >> fs [])) >>
  rw [] >>
  simp [] >>
  imp_res_tac not_abort_IMP_cases >> fs [result_rel_eqns] >>
  rveq >> fs [] >>
  simp [evaluate_def] >>
  TRY (asm_exists_tac >> simp [result_rel_eqns]) >>
  fs [] >>
  drule invariant_idx_range_shrink >>
  disch_then (qsubterm_then `(_, _, _)` mp_tac) >>
  simp [] >>
  (impl_tac >- simp [idx_prev_def]) >>
  rw [] >>
  imp_res_tac result_rel_imp >> fs [] >> rveq >> fs [result_rel_eqns] >>
  TRY (asm_exists_tac >> simp []) >>
  imp_res_tac evaluate_sing >>
  fs [] >> rveq >> fs [can_pmatch_all_def] >>
  drule_then drule env_all_rel_weak >>
  simp [] >> disch_tac >>
  drule_then drule pmatch_invariant >>
  disch_then (first_assum o mp_then (Pat `v_rel`) mp_tac) >>
  disch_then (qspecl_then [`p`, `comp_map`] mp_tac) >>
  simp [] >> disch_tac >>
  imp_res_tac invariant_genv_c_ok >>
  imp_res_tac match_result_rel_imp >> fs [] >>
  TRY (asm_exists_tac >> simp [result_rel_eqns, v_rel_lems]) >>
  fs [match_result_rel_def] >>
  drule (CONJUNCT1 pmatch_bindings) >>
  rw [] >>
  qpat_x_assum `invariant _ _ _ _ (_ with vidx := _, _, _) _ _` kall_tac >>
  drule invariant_make_varls >>
  disch_then (qsubterm_then `evaluate _ _ _` mp_tac) >>
  simp [] >>
  (impl_tac >- fs [idx_prev_def]) >>
  rw [] >>
  simp [] >>
  imp_res_tac invariant_IMP_s_rel >>
  asm_exists_tac >> simp [] >>
  qpat_x_assum ‘evaluate s env [e] = _’ (assume_tac o MATCH_MP evaluate_exp_info) >>
  conj_tac >- metis_tac [subglobals_trans] >>
  reverse (Cases_on ‘∃v. p = Pvar v’)
  >- (
    Cases_on ‘p’ >> fs [] >> (conj_tac
    >- (
      simp [env_domain_eq_def] >>
      simp [GSYM MAP_MAP_o, fst_alloc_defs, EXTENSION] >>
      rw [MEM_MAP] >>
      imp_res_tac env_rel_dom >>
      fs [] >>
      metis_tac [FST, MEM_MAP]
    ) >>
    first_x_assum irule >>
    metis_tac [env_rel_weak, SUBMAP_REFL])
  ) >>
  gvs [alloc_defs_def, astTheory.pat_bindings_def,
       semanticPrimitivesTheory.pmatch_def] >>
  conj_tac >- simp [env_domain_eq_def] >>
  qpat_x_assum ‘env_rel genv' _ _’ assume_tac >>
  drule_then (qspec_then ‘genv''’ mp_tac) env_rel_weak >>
  impl_tac >- simp [SUBMAP_REFL] >> strip_tac >>
  first_x_assum (qspec_then ‘[(FST x0, x)]’ mp_tac) >>
  impl_tac >- (fs [] >> EVAL_TAC >> fs []) >>
  ‘alist_to_ns [(FST x0,x)] = nsBind (FST x0) x nsEmpty’ by EVAL_TAC >>
  pop_assum SUBST1_TAC >>
  simp [Once v_rel_cases] >> strip_tac >>
  simp [Once v_rel_cases] >> rw [] >>
  gvs [nsLookup_nsBind_If, AllCaseEqs()] >>
  Cases_on ‘exp_info e’ >> gvs [inline_dlet_def]
QED

Resume compile_correct[Dletrec]:
  rpt disch_tac \\ fs [ELIM_UNCURRY, Q.ISPEC `FST` ETA_THM]
  \\ simp [compile_funs_dom2]
  \\ drule invariant_make_varls
  \\ disch_then (qsubterm_then `evaluate _ _ _` mp_tac)
  \\ simp []
  \\ impl_tac
  >- (
    simp [build_rec_env_merge, MAP_MAP_o, o_DEF, ELIM_UNCURRY, ETA_THM]
    \\ simp [compile_funs_dom2]
    \\ fs [idx_prev_def]
  )
  \\ rw []
  \\ simp []
  \\ imp_res_tac invariant_IMP_s_rel
  \\ asm_exists_tac
  \\ fs [build_rec_env_merge, MAP_MAP_o, o_DEF]
  \\ conj_tac
  >- (
    simp [env_domain_eq_def]
    \\ simp [semanticPrimitivesPropsTheory.build_rec_env_merge]
    \\ simp [GSYM MAP_MAP_o, fst_alloc_defs]
    \\ simp [MAP_MAP_o, o_DEF, ELIM_UNCURRY, MAP_REVERSE]
  )
  \\ simp [semanticPrimitivesPropsTheory.build_rec_env_merge]
  \\ fs [MAP_MAP_o, o_DEF, ELIM_UNCURRY, Q.ISPEC `FST` ETA_THM]
  \\ fs [compile_funs_dom2]
  \\ first_x_assum irule
  \\ simp [source_to_flatTheory.compile_funs_map, MAP_MAP_o]
  \\ simp [env_rel_LIST_REL, EVERY2_MAP]
  \\ irule EVERY2_refl
  \\ simp [FORALL_PROD]
  \\ simp [Once v_rel_cases]
  \\ rw [source_to_flatTheory.compile_funs_map, MAP_EQ_f, FORALL_PROD]
  \\ qexistsl_tac [`comp_map`, `path`, `MAP (K None) funs`]
  \\ simp [bind_locals_def, MAP2_MAP, ZIP_MAP, MAP_MAP_o, o_DEF]
  \\ irule global_env_inv_lookup_env_rel
  \\ simp []
  \\ drule_then irule global_env_inv_weak
  \\ simp []
QED

Resume compile_correct[Dtype]:
  rpt $ pop_assum mp_tac >>
  simp [markerTheory.Case_def] >>
  MAP_EVERY qid_spec_tac [`genv`, `idx`, `comp_map`, `env`, `s`, `s_i1`] >>
  Induct_on `tds`
  >- ( (* No tds *)
    rw [evaluate_def] >>
    simp [build_tdefs_def, v_rel_global_eqn, env_domain_eq_def] >>
    qexists_tac `genv` >>
    simp [subglobals_refl] >>
    fs [invariant_def, s_rel_cases] >>
    simp [Q.prove (`(n with tidx := n.tidx) = n`,
      simp [next_indices_component_equality])]
  ) >>
  strip_tac >>
  rename [`EVERY check_dup_ctors (td::tds)`] >>
  `?tvs tn ctors. td = (tvs, tn ,ctors)` by metis_tac [pair_CASES] >>
  rw [evaluate_def] >>
  pairarg_tac >>
  fs [] >>
  simp [evaluate_def] >>
  drule_then (drule_then drule) alloc_tags_invariant >>
  impl_tac
  >- (
    fs [check_dup_ctors_thm] >>
    fs [idx_prev_def]
  ) >>
  rw [] >>
  drule_then drule global_env_inv_weak >>
  rw [subglobals_refl] >>
  first_x_assum (drule_then drule) >>
  imp_res_tac invariant_IMP_s_rel >>
  fs [ADD1] >>
  rw [] >>
  simp [o_DEF, ADD1] >>
  qexists_tac ‘genv''’ >>
  (* goal_assum (first_assum o mp_then (Pat `invariant`) mp_tac) >> *)
  imp_res_tac global_env_inv_ms_wf >> fs [] >>
  simp [build_tdefs_def, Once nsAppend_foldl, FOLDL_msAppend_env,
        EVERY_alloc_tags_ms_wf] >>
  simp [GSYM extend_dec_env_v_empty, GSYM extend_env_v_empty] >>
  rw [] >> simp []
  >- (
    metis_tac [SUBMAP_TRANS]
  )
  >- (
    metis_tac [SUBMAP_TRANS]
  )
  >- (
    simp [build_tdefs_def, Once nsAppend_foldl, FOLDL_msAppend_env,
          EVERY_alloc_tags_ms_wf] >>
    simp [GSYM extend_dec_env_v_empty, GSYM extend_env_v_empty] >>
    irule env_domain_eq_append >>
    simp []
  )
  >- (
    simp [build_tdefs_def, Once nsAppend_foldl, FOLDL_msAppend_env,
          EVERY_alloc_tags_ms_wf] >>
    simp [GSYM extend_dec_env_v_empty, GSYM extend_env_v_empty] >>
    irule global_env_inv_append >>
    simp [] >>
    drule_then irule global_env_inv_weak >>
    simp []
  )
QED

Resume compile_correct[Dtabbrev]:
  rw [] >>
  asm_exists_tac >>
  fs [v_rel_global_eqn, empty_env_def, env_domain_eq_def, subglobals_refl]
QED

Resume compile_correct[Denv]:
  rw []
  \\ fs [option_case_eq, pair_case_eq]
  \\ fs [evalSemTheory.declare_env_def, option_case_eq, CaseEq "eval_state"]
  \\ rveq \\ fs []
  >>~- ([‘EvalDecs’],
    (* incorrect eval state type *)
    fs [invariant_def, orac_rel_def]
    \\ rfs [])
  >>~- ([‘EvalRun’],
    fs [invariant_def, orac_rel_def]
    \\ rfs [])
  >>~- ([‘EvalPending’],
    fs [invariant_def, orac_rel_def]
    \\ rfs [])
  \\ simp [evaluate_def, do_app_def, env_id_tuple_def]
  \\ rfs [invariant_def, fin_idx_match_def, src_orac_invs_def]
  \\ drule_then strip_assume_tac step_1
  \\ fs []
  \\ `idx.vidx < LENGTH s_i1.globals ∧ EL idx.vidx s_i1.globals = NONE`
    by (
    fs [s_rel_cases, idx_range_rel_def, idx_prev_def, genv_allocated_idxs_def]
    \\ rveq \\ fs []
    \\ qspecl_then [`(i,Idx_Var)`, `0`] drule ALL_DISJOINT_elem
    \\ simp [idx_block_def]
  )
  \\ csimp [env_domain_eq_def]
  \\ qmatch_goalsub_abbrev_tac `LUPDATE (SOME v)`
  \\ qexists_tac `genv with <| v := LUPDATE (SOME v) idx.vidx genv.v |>`
  \\ `subglobals genv.v (LUPDATE (SOME v) idx.vidx genv.v)`
    by (
    rw [subglobals_def, EL_LUPDATE]
    \\ rw [] \\ fs [IS_SOME_EXISTS] \\ fs []
    \\ rfs [invariant_def, s_rel_cases]
  )
  \\ simp [src_orac_next_cfg_def]
  \\ fs [EL_LUPDATE, invariant_def, s_rel_cases]
  \\ rfs []
  \\ rw []
  \\ TRY (fs [src_orac_step_invs_def, orac_rel_def, src_orac_gen_inv_def,
        orac_rel_inner_def]
    \\ rfs [src_orac_next_cfg_def]
    \\ fsrw_tac [SATISFY_ss] [] \\ NO_TAC)
  >- (
    drule_then irule LIST_REL_sv_rel_weak
    \\ simp []
  )
  >- (
    fs [idx_range_rel_def, src_orac_next_cfg_def, genv_allocated_idxs_def]
    \\ rfs []
    \\ drule_then irule (Q.SPECL [`0`, `3`] ALL_DISJOINT_MOVE)
    \\ simp [LUPDATE_compute]
    \\ qexists_tac `{(idx.vidx, Idx_Var)}`
    \\ simp [EXTENSION, idx_types_FORALL, FORALL_PROD]
    \\ fs [idx_block_def, EL_LUPDATE, bool_case_eq, idx_prev_def]
    \\ metis_tac []
  )
  >- (
    fs [src_orac_env_invs_def, env_gen_future_rel_def]
    \\ rfs [src_orac_next_cfg_def]
    \\ fs [env_gen_rel_def, oEL_THM]
    \\ rveq \\ fs []
    \\ fs [EL_LUPDATE, EL_APPEND_IF]
    \\ rw []
    \\ fs [EL_APPEND_IF]
    \\ rw []
    \\ TRY (res_tac \\ fs [] \\ drule_then irule global_env_inv_weak)
    \\ fs [subspt_lookup]
    \\ first_x_assum (qspec_then `id` mp_tac)
    \\ simp [lookup_insert]
    \\ rfs []
    \\ rw [miscTheory.EL_CONS_IF]
    \\ drule_then irule global_env_inv_weak
    \\ simp []
  )
  >- (
    fs [orac_rel_def]
    \\ qexists_tac `s_compiler`
    \\ fsrw_tac [SATISFY_ss] [orac_rel_inner_def]
  )
  >- (
    fs [eval_ref_inv_def]
    \\ Cases_on `s_i1.globals` \\ fs []
    \\ Cases_on `idx.vidx` \\ fs []
    \\ simp [LUPDATE_def]
  )
  >- (
    fs [env_gen_inv_def]
    \\ drule_then irule SUBSET_TRANS
    \\ simp [pred_setTheory.COUNT_MONO]
  )
  >- (
    simp [orac_forward_rel_def, eval_state_call_rel_def, EL_LUPDATE]
    \\ rfs [orac_config_envs_subspt_def, src_orac_next_cfg_def]
  )
  >- (
    fs [env_gen_rel_def, oEL_THM]
    \\ simp [EL_LUPDATE]
  )
  >- (
    simp [Once v_rel_cases]
    \\ fs [EL_LUPDATE, markerTheory.Abbrev_def, v_rel_eqns]
    \\ simp [nat_to_v_def, v_rel_eqns]
    \\ fs [oEL_THM]
    \\ rveq \\ fs []
    \\ fs [env_gen_rel_def]
  )
QED

Resume compile_correct[Dexn]:
  reverse (rw [evaluate_def]) >>
  fs [v_rel_eqns, invariant_def, s_rel_cases] >>
  qexists_tac `genv with c := FUNION genv.c
      (FEMPTY |+ (((idx.eidx,NONE),LENGTH ts), ExnStamp s.next_exn_stamp))` >>
  rfs [SUBMAP_FUNION_ID, subglobals_refl, env_domain_eq_def, UNION_COMM] >>
  rw []
  >- (
    drule_then irule LIST_REL_sv_rel_weak
    \\ simp [subglobals_refl, SUBMAP_FUNION_ID]
  )
  >- (
    drule_then irule genv_c_ok_extend >>
    simp [genv_c_order_ok_def, FLOOKUP_UPDATE] >>
    simp [semanticPrimitivesTheory.ctor_same_type_def, same_type_def] >>
    simp [ctor_same_type_def] >>
    CCONTR_TAC >> fs [idx_range_rel_def] >>
    rfs [FRANGE_FLOOKUP])
  >- (
    fs [genv_c_tys_ok_def]
  )
  >- (
    drule_then irule LIST_REL_sv_rel_weak
    \\ simp [subglobals_refl, SUBMAP_FUNION_ID]
  )
  >- (
    fs [idx_range_rel_def, FRANGE_FUNION, genv_allocated_idxs_def] >>
    rw [] >>
    TRY asm_exists_tac >>
    fs [FRANGE_FLOOKUP, FLOOKUP_FUNION, option_case_eq, FLOOKUP_UPDATE] >>
    drule_then irule (Q.SPECL [`0`, `3`] ALL_DISJOINT_MOVE) >>
    simp [LUPDATE_compute] >>
    qexists_tac `{(idx.eidx, Idx_Exn)}` >>
    simp [EXTENSION, FORALL_PROD, idx_types_FORALL, idx_block_def] >>
    fs [idx_prev_def] >>
    metis_tac []
  )
  >- (
    drule_then irule src_orac_invs_weak
    \\ simp [subglobals_refl, SUBMAP_FUNION_ID]
  )
  >- (
    gvs [v_rel_global_eqn]
    \\ simp [FLOOKUP_FUNION, option_case_eq, FLOOKUP_UPDATE]
    \\ CCONTR_TAC
    \\ fs [GSYM quantHeuristicsTheory.IS_SOME_EQ_NOT_NONE, IS_SOME_EXISTS]
    \\ rfs [FDOM_FLOOKUP]
    \\ res_tac >>
    rfs [] >>
    rveq >> fs [] >>
    fs [idx_range_rel_def, ALL_DISJOINT_DEF, genv_allocated_idxs_def] >>
    first_x_assum (qspecl_then [`0`, `3`] mp_tac) >>
    simp [EXTENSION] >>
    qexists_tac `(idx.eidx, Idx_Exn)` >>
    fs [idx_block_def, idx_prev_def] >>
    fs [FLOOKUP_DEF] >>
    asm_exists_tac >>
    simp []
  )
QED



Resume compile_correct[Dmod]:
  rw [] >> fs [pair_case_eq] >> fs [] >>
  rpt (pairarg_tac >> fs []) >>
  rw [] >>
  first_x_assum drule >>
  disch_then drule >>
  simp [] >>
  (impl_tac >- (strip_tac >> fs [])) >>
  rw [] >>
  rw [] >>
  qexists_tac `genv'` >>
  simp [case_eq_thms, PULL_EXISTS] >>
  imp_res_tac not_abort_IMP_cases >> fs [result_rel_eqns] >>
  rw []
  >- (
    fs [env_domain_eq_def, lift_env_def] >>
    rw [nsDom_nsLift, nsDomMod_nsLift])
  >- (
    rw [] >>
    fs [v_rel_global_eqn] >>
    rw [lift_env_def, nsLookup_nsLift] >>
    CASE_TAC >>
    rw [] >>
    fs [])
QED

Resume compile_correct[Dlocal]:
  rw [] >> fs [pair_case_eq] >> fs [] >>
  rpt (pairarg_tac >> fs []) >>
  rveq >> fs [] >>
  imp_res_tac compile_decs_idx_prev >>
  first_x_assum (drule_then drule) >>
  simp [] >>
  impl_tac >- (
    fs [invariant_def]
    \\ imp_res_tac compile_decs_env_gen_inv
    \\ imp_res_tac compile_decs_future_rel
    \\ rpt strip_tac \\ fs []
    \\ fsrw_tac [SATISFY_ss] [idx_prev_trans]
  ) >>
  rw [evaluate_decs_append] >>
  reverse (fs [case_eq_thms])
  >- ( (* err case *)
    fs [] >>
    rw [] >>
    asm_exists_tac >>
    rw [] >>
    fs [] >>
    drule_then irule invariant_idx_range_shrink_gen >>
    imp_res_tac compile_decs_env_gen_inv >>
    simp []
  ) >>
  (* result case *)
  rveq >>
  fs [] >>
  first_x_assum (drule_then drule) >>
  imp_res_tac env_gen_future_rel_forward >>
  impl_tac
  >- (
    conj_tac
    >- metis_tac [global_env_inv_append, global_env_inv_weak]
    \\ conj_tac
    >- (
      irule env_domain_eq_append \\ imp_res_tac global_env_inv_ms_wf
      \\ simp [])
    \\ metis_tac [global_env_inv_append, global_env_inv_weak]
  ) >>
  rw [] >>
  imp_res_tac evaluate_decs_append >>
  fs [] >>
  asm_exists_tac >>
  metis_tac trans_thms
QED

Finalise compile_correct;

Definition init_eval_state_ok_def:
  (init_eval_state_ok NONE = T) /\
  (init_eval_state_ok (SOME (EvalDecs _)) = F) /\
  (init_eval_state_ok (SOME (EvalRun _)) = F) /\
  (init_eval_state_ok (SOME (EvalPending _)) = F) /\
  (init_eval_state_ok (SOME (EvalOracle s)) <=>
    s.generation = 0 /\ s.envs = [[]])
End

Definition init_genv_ty_els_def:
  init_genv_ty_els = [
    (bool_id, [(false_tag, 0n, TypeStamp «False» bool_type_num 0);
        (true_tag, 0n, TypeStamp «True» bool_type_num 1)]);
    (list_id, REVERSE [(cons_tag, 2n, TypeStamp «::» list_type_num 1);
        (nil_tag, 0n, TypeStamp «[]» list_type_num 0)])]
End

Definition init_genv_els_def:
  init_genv_els = FLAT (MAP (\(id, xs).
        MAP (\(tag, arity, stamp). (((tag, SOME id), arity), stamp)) xs)
    init_genv_ty_els) ++ [
    (((div_tag, NONE), 0n), div_stamp);
    (((chr_tag, NONE), 0n), chr_stamp);
    (((subscript_tag, NONE), 0n), subscript_stamp);
    (((bind_tag, NONE), 0n), bind_stamp)]
End

Definition init_genv_def:
  init_genv = <| v := []; c := FEMPTY |++ init_genv_els;
    tys := FEMPTY |++ MAP (I ## MAP (I ## FST)) init_genv_ty_els |>
End

Theorem init_genv_ok:
  genv_c_ok init_genv.c
Proof
  simp [genv_c_ok_def] >> rpt (conj_tac >- EVAL_TAC) >>
  simp [init_genv_def, EVAL ``init_genv_els``, flookup_fupdate_list] >>
  rw [] >> full_simp_tac bool_ss [] >>
  rw [genv_c_order_ok_def, flookup_fupdate_list] >> EVAL_TAC >>
  rpt (FULL_CASE_TAC >> gvs [])
QED

Theorem init_genv_tys_ok:
  genv_c_tys_ok init_genv.c init_genv.tys
Proof
  EVAL_TAC \\ rw []
QED

Definition init_genv_next:
  init_genv_next = <|
    vidx := 0;
    tidx := SUC (MAX_LIST (MAP (\v. case SND v of TypeStamp _ i _ => i | _ => 0) init_genv_els));
    eidx := SUC (MAX_LIST (MAP (\v. case SND v of ExnStamp i => i | _ => 0) init_genv_els))
  |>
End

Definition init_global_env_inv_def:
  init_global_env_inv genv comp_map env <=>
  ms_wf comp_map.v /\ ms_wf comp_map.c /\
  env.v = nsEmpty /\
  (case env.c of Bind ns ms => ms = [] /\
    EVERY (\(x, (arity, stamp)). case nsLookup (ms_to_ns comp_map.c) (Short x) of
      NONE => F
    | SOME (cn, ty_gp) =>
        FLOOKUP genv.c ((cn, OPTION_MAP FST ty_gp), arity) = SOME stamp ∧
        (case ty_gp of NONE => T | SOME (ty_id, ctors) =>
            FLOOKUP genv.tys ty_id = SOME ctors)
    ) ns) /\
  env_domain_eq comp_map env
End

Theorem init_global_env_inv_imp:
  init_global_env_inv genv comp_map env ==>
  global_env_inv genv comp_map {} env
Proof
  rw [init_global_env_inv_def]
  \\ MAP_FIRST irule (CONJUNCTS v_rel_rules)
  \\ simp []
  \\ every_case_tac
  \\ Cases \\ simp [namespaceTheory.nsLookup_def]
  \\ rw []
  \\ imp_res_tac ALOOKUP_MEM
  \\ imp_res_tac EVERY_MEM
  \\ fs []
  \\ every_case_tac
  \\ fs []
QED

Definition precondition1_def:
  precondition1 interp g s1 env1 conf eval_conf prog ⇔
  src_orac_step_invs interp g s1.eval_state ∧
  orac_rel interp g s1.eval_state eval_conf ∧
  (case src_orac_next_cfg interp s1.eval_state of
    | NONE => T
    | SOME cfg => cfg = FST (compile_prog conf prog)) ∧
  conf.next.vidx = 0 ∧
  s1.refs = [] ∧
  init_global_env_inv init_genv conf.mod_env env1 ∧
  init_eval_state_ok s1.eval_state ∧
  idx_prev init_genv_next conf.next ∧
  EVERY (\(_, stamp). case stamp of TypeStamp cn t _ => t < s1.next_type_stamp
    | ExnStamp cn => cn < s1.next_exn_stamp) init_genv_els ∧
  conf.envs = empty_config.envs
End

Theorem precondition1_change_clock:
   precondition1 interp g s1 env1 conf eval_conf prog ⇒
   precondition1 interp g (s1 with clock := k) env1 conf eval_conf prog
Proof
  rw [precondition1_def]
QED

Theorem idx_block_union_final:
  idx_prev idx idx' ==>
  idx_block idx idx' ∪ idx_final_block idx' = idx_final_block idx
Proof
  simp [idx_prev_def, idx_block_def, idx_final_block_def, EXTENSION]
  \\ simp [FORALL_PROD, idx_types_FORALL]
QED

Theorem precondition_stamp_helper[local]:
  EVERY (\(_, stamp). case stamp of TypeStamp cn t _ => t < type_stamp
    | ExnStamp cn => cn < exn_stamp) init_genv_els ==>
  (∀cn t pos. t ≥ type_stamp ==> TypeStamp cn t pos ∉ FRANGE init_genv.c) ∧
  (∀cn. cn ≥ exn_stamp ==> ExnStamp cn ∉ FRANGE init_genv.c)
Proof
  rw [init_genv_def]
  \\ CCONTR_TAC
  \\ fs []
  \\ dxrule_then assume_tac (MATCH_MP SUBSET_IMP (SPEC_ALL FRANGE_FUPDATE_LIST_SUBSET))
  \\ fs [MEM_MAP, EXISTS_PROD, EVERY_MEM]
  \\ res_tac
  \\ fs []
QED

Theorem invariant_begin_alloc_blanks:
  precondition1 interp g s1 env1 cfg eval_conf prog /\
  cfg' = FST (compile_prog cfg prog) /\
  init_globs = SOME (Loc T 0) :: REPLICATE (cfg'.next.vidx - 1) NONE ==>
  invariant interp g
    <|next := 0; generation := cfg.envs.next; envs := LN|>
    (init_genv with v := init_globs)
    (cfg.next with vidx := 1, cfg'.next, {})
    s1
    (initial_state s1.ffi s1.clock eval_conf s1.ptr_eq_oracle with
               <|refs := [Refv (Conv NONE [])]; globals := init_globs |>)
Proof
  rw []
  \\ fs [precondition1_def, invariant_def]
  \\ simp [init_genv_ok, init_genv_tys_ok]
  \\ fs [compile_prog_def]
  \\ rfs []
  \\ rpt (pairarg_tac \\ fs [])
  \\ simp [EVAL ``(initial_state ffi clock ec pe).eval_config``,
    env_gen_inv_def, eval_ref_inv_def]
  \\ fs [empty_config_def]
  \\ imp_res_tac compile_decs_idx_prev
  \\ rw []
  >- (
    fs [s_rel_cases, initial_state_def]
  )
  >- (
    fs [idx_range_rel_def]
    \\ drule_then assume_tac precondition_stamp_helper
    \\ qexists_tac `next`
    \\ simp [idx_prev_refl]
    \\ conj_tac >- (
      every_case_tac \\ fs []
    )
    \\ Cases_on `next.vidx` \\ fs [idx_prev_def]
    \\ simp [init_genv_def]
    \\ fs [ALL_DISJOINT_CONS, idx_block_def, idx_final_block_def,
        genv_allocated_idxs_def]
    \\ fs [EVAL ``init_genv_els``, EVAL ``init_genv_ty_els``, FUPDATE_LIST_THM, DISJ_IMP_THM]
    \\ fs [DISJOINT_ALT, PULL_EXISTS, DISJ_IMP_THM, FORALL_AND_THM, EVAL ``init_genv_next``]
    \\ csimp [EL_CONS_IF, EL_REPLICATE]
  )
  >- (
    simp [src_orac_invs_def, src_orac_gen_inv_def, src_orac_env_invs_def]
    \\ every_case_tac \\ fs [init_eval_state_ok_def]
    \\ simp [env_store_inv_def]
    \\ imp_res_tac step_1 \\ fs []
  )
  >- (
    simp [fin_idx_match_def]
    \\ every_case_tac \\ fs []
    \\ imp_res_tac compile_decs_idx_prev
    \\ fs [idx_prev_def]
  )
QED

Theorem compile_prog_correct:
  precondition1 interp g s env cfg eval_conf ds ∧
  compile_prog cfg ds = (cfg', ds') ∧
  evaluate_decs s env ds = (s', r) ∧
  r <> Rerr (Rabort Rtype_error)
  ⇒
  ? s_i1 s_i1' genv' r_i1.
  s_i1 = initial_state s.ffi s.clock eval_conf s.ptr_eq_oracle ∧
  evaluate_decs s_i1 ds' = (s_i1', r_i1) ∧
  s_rel genv' s' s_i1' ∧
  (! res. r = Rval res ⇒ r_i1 = NONE) ∧
  (! err. r = Rerr err ⇒ ? err'. r_i1 = SOME (exn_error err') ∧ err' <> Rabort Rtype_error
        ∧ result_rel (\a (b : unit) (c : unit). T) genv' (Rerr err) (Rerr err'))
Proof
  simp [compile_prog_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rw []
  \\ fs [glob_alloc_def, alloc_env_ref_def, do_app_def, Unitv_def,
    evaluate_def, store_alloc_def]
  \\ fs [EVAL ``(initial_state _ _ _ _).globals``,
    EVAL ``(initial_state _ _ _ _).refs``]
  \\ drule invariant_begin_alloc_blanks
  \\ simp [compile_prog_def]
  \\ imp_res_tac compile_decs_idx_prev
  \\ fs [idx_prev_def, precondition1_def]
  \\ imp_res_tac init_global_env_inv_imp
  \\ Cases_on `next.vidx` \\ fs []
  \\ simp [LUPDATE_def]
  \\ rw []
  \\ drule_then drule (List.last (CONJUNCTS compile_correct))
  \\ rpt (disch_then drule)
  \\ simp [idx_prev_refl]
  \\ impl_tac >- (
    rw []
    >- (
      drule_then irule global_env_inv_weak
      \\ simp [subglobals_def, init_genv_def]
    )
    >- (
      fs [init_global_env_inv_def]
    )
    >- (
      simp [env_gen_rel_def]
      \\ every_case_tac \\ fs [init_eval_state_ok_def, empty_config_def]
    )
    >- (
      fs [env_gen_future_rel_def, init_eval_state_ok_def]
      \\ every_case_tac \\ fs []
      \\ simp [compile_prog_def]
      \\ imp_res_tac compile_decs_generation
      \\ fs []
    )
  )
  \\ rw []
  \\ simp []
  \\ asm_exists_tac
  \\ rw [] \\ fs []
  \\ fs [result_rel_cases]
  \\ rveq \\ fs []
QED

Theorem SND_eq[local]:
  SND x = y ⇔ ∃a. x = (a,y)
Proof
  Cases_on`x`\\rw[]
QED

Theorem compile_prog_semantics:
  precondition1 interp g s1 env1 conf eval_conf prog ⇒
   ¬semantics_determ s1 env1 prog Fail ⇒
   semantics_determ s1 env1 prog
      (semantics eval_conf s1.ffi s1.ptr_eq_oracle
          (SND (compile_prog conf prog)))
Proof
  rw[semantics_determ_def,SND_eq]
  \\ fs []
  \\ simp[flatSemTheory.semantics_def]
  \\ IF_CASES_TAC \\ fs[SND_eq]
  >- (
    fs[semantics_determ_def,SND_eq]
    \\ first_x_assum(qspec_then`k`mp_tac)
    \\ fs [PAIR_FST_SND_EQ, FST_SND_EQ_CASE]
    \\ fs[evaluate_prog_with_clock_def]
    \\ rpt (pairarg_tac \\ fs [])
    \\ spose_not_then strip_assume_tac \\ fs[]
    \\ rveq \\ fs []
    \\ drule_then (qspec_then `k` assume_tac) precondition1_change_clock
    \\ drule compile_prog_correct
    \\ simp []
    \\ rename [`r <> Rerr _`]
    \\ Cases_on `r` \\ fs []
  )
  \\ DEEP_INTRO_TAC some_intro \\ fs[]
  \\ conj_tac
  >- (
    rw[] \\ rw[semantics_determ_def]
    \\ fs[evaluate_prog_with_clock_def]
    \\ qexists_tac`k`
    \\ pairarg_tac \\ fs[]
    \\ rpt (first_x_assum (qspec_then `k` assume_tac))
    \\ drule_then (qspec_then `k` assume_tac) precondition1_change_clock
    \\ rfs []
    \\ drule compile_prog_correct
    \\ fs[FST_SND_EQ_CASE]
    \\ pairarg_tac \\ fs []
    \\ rw [] \\ fs []
    \\ TRY (fs [s_rel_cases] \\ NO_TAC)
    \\ every_case_tac \\ fs [result_rel_cases]
  )
  \\ rw[]
  \\ simp[semantics_determ_def]
  \\ conj_tac
  >- (
    rw[]
    \\ fs[evaluate_prog_with_clock_def]
    \\ pairarg_tac \\ fs[]
    \\ imp_res_tac precondition1_change_clock
    \\ first_x_assum(qspec_then`k`strip_assume_tac)
    \\ fs [FST_SND_EQ_CASE]
    \\ rpt (pairarg_tac \\ fs [])
    \\ drule_then drule compile_prog_correct
    \\ rpt (disch_then drule)
    \\ impl_keep_tac
      >- (first_x_assum(qspecl_then[`k`,`st'.ffi`]strip_assume_tac)
          \\ rfs [])
    \\ fs [initial_state_clock]
    \\ strip_tac
    \\ first_x_assum(qspec_then`k`mp_tac)
    \\ rveq \\ fs[]
    \\ every_case_tac \\ fs[]
    \\ CCONTR_TAC \\ fs[]
    \\ rveq
    \\ fs[result_rel_cases]
    \\ Cases_on`r`\\fs[])
  \\ qmatch_abbrev_tac`lprefix_lub l1 (build_lprefix_lub l2)`
  \\ `l2 = l1`
  by (
    unabbrev_all_tac
    \\ AP_THM_TAC
    \\ AP_TERM_TAC
    \\ simp[FUN_EQ_THM]
    \\ fs[evaluate_prog_with_clock_def]
    \\ gen_tac
    \\ pairarg_tac \\ fs[]
    \\ AP_TERM_TAC
    \\ imp_res_tac precondition1_change_clock
    \\ first_x_assum(qspec_then`k`strip_assume_tac)
    \\ fs [FST_SND_EQ_CASE]
    \\ rpt (pairarg_tac \\ fs [])
    \\ drule_then drule compile_prog_correct
    \\ rpt (disch_then drule)
    \\ fs[]
    \\ `r ≠ Rerr (Rabort Rtype_error)`
       by (first_x_assum(qspecl_then[`k`,`st'.ffi`]strip_assume_tac)
          \\ rfs [])
    \\ fs [initial_state_clock]
    \\ strip_tac
    \\ fs[]
    \\ rfs[invariant_def,s_rel_cases,initial_state_def])
  \\ fs[Abbr`l1`,Abbr`l2`]
  \\ match_mp_tac build_lprefix_lub_thm
  \\ Ho_Rewrite.ONCE_REWRITE_TAC[GSYM o_DEF]
  \\ REWRITE_TAC[IMAGE_COMPOSE]
  \\ match_mp_tac prefix_chain_lprefix_chain
  \\ simp[prefix_chain_def,PULL_EXISTS]
  \\ simp[evaluate_prog_with_clock_def]
  \\ qx_genl_tac[`k1`,`k2`]
  \\ pairarg_tac \\ fs[]
  \\ pairarg_tac \\ fs[]
  \\ metis_tac[evalSemPropsTheory.evaluate_decs_ffi_mono_clock,
               evaluatePropsTheory.io_events_mono_def,
               LESS_EQ_CASES,FST]
QED

(* - connect semantics theorems of flat-to-flat passes --------------------- *)

Theorem compile_flat_correct:
   flat_ticksProof$install_conf_rel ec1 ec /\
   flat_patternProof$install_conf_rel cfg ec ec2 /\
   EVERY no_exit prog /\
   semantics ec1 ffi pe prog <> Fail
   ==>
   semantics ec1 ffi pe prog =
   semantics ec2 ffi pe (compile_flat cfg prog)
Proof
  rw [compile_flat_def]
  \\ drule_then (qspecl_then [‘pe’, ‘ffi’, ‘prog’] assume_tac)
       flat_ticksProofTheory.remove_ticks_decs_semantics
  \\ metis_tac [flat_patternProofTheory.compile_decs_semantics,
                 flat_ticksProofTheory.remove_ticks_decs_no_exit]
QED

(* - source_to_flat does not generate join points -------------------------- *)

Theorem tick_n_no_exit[local,simp]:
  ∀n e. no_exit (tick_n n e) ⇔ no_exit e
Proof
  Induct \\ ONCE_REWRITE_TAC [tick_n_def] \\ rw []
QED

Theorem dest_calls_no_exit[local]:
  ∀n e as. dest_calls n e = SOME as ∧ no_exit e ⇒ EVERY no_exit as
Proof
  Induct \\ simp [Once dest_calls_def]
  \\ rpt strip_tac \\ gvs [oneline dest_call_def, AllCaseEqs()]
  \\ first_x_assum drule
  \\ gvs [SNOC_APPEND]
QED

Theorem inline_app_no_exit[local]:
  no_exit c ⇒ no_exit (inline_app p n c)
Proof
  strip_tac
  \\ simp [inline_app_def] \\ TOP_CASE_TAC \\ simp []
  \\ drule_all dest_calls_no_exit
  \\ TOP_CASE_TAC \\ gvs []
QED

Theorem compile_op_app_no_exit[local]:
  EVERY no_exit ces ⇒ no_exit (compile_op_app op ces)
Proof
  strip_tac
  \\ ‘∀b es. no_exit b ∧ EVERY no_exit es ⇒
             no_exit (FOLDR (Let None NONE) b es)’
    by (gen_tac \\ Induct \\ gvs [])
  \\ rw [compile_op_app_def]
  \\ rpt (TOP_CASE_TAC \\ gvs [])
  \\ gvs [EVERY_REVERSE]
QED

Theorem inline_fun_no_exit[local]:
  no_exit (inline_fun xs op ys)
Proof
  simp [inline_fun_def] \\ Induct_on ‘xs’ \\ simp [EVERY_MAP]
QED

Theorem compile_exp_no_exit:
  (∀tra env exp. no_exit (compile_exp tra env exp)) ∧
  (∀tra env exps. EVERY no_exit (compile_exps tra env exps)) ∧
  (∀tra env pes. EVERY no_exit (row_exps (compile_pes tra env pes))) ∧
  (∀tra env funs. EVERY no_exit (MAP (SND o SND) (compile_funs tra env funs)))
Proof
  ho_match_mp_tac compile_exp_ind
  \\ rpt conj_tac
  \\ rpt gen_tac
  \\ rpt disch_tac
  \\ fs [compile_exp_def, compile_var_res_def]
  \\ rpt (TOP_CASE_TAC \\ fs [])
  \\ simp [Bool_def, compile_var_def, inline_app_no_exit, compile_op_app_no_exit,
           inline_fun_no_exit]
QED

Theorem make_varls_no_exit[local]:
  ∀n t idx xs. no_exit (make_varls n t idx xs)
Proof
  ho_match_mp_tac make_varls_ind
  \\ rw [make_varls_def]
QED

Theorem compile_decs_acc_no_exit[local]:
  (∀t n next env envs d n' next' env' envs' decs'.
    source_to_flat$compile_dec t n next env envs d = (n', next', env', envs', decs')
     ⇒
     EVERY no_exit decs') ∧
  (∀t n next env envs decs acc n' next' env' envs' decs'.
    compile_decs_acc t n next env envs decs acc = (n', next', env', envs', decs')
     ⇒
     EVERY no_exit decs')
Proof
  ho_match_mp_tac compile_decs_acc_ind
  \\ rw [compile_decs_acc_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ gvs [AllCaseEqs()]
  \\ fs [compile_exp_no_exit, make_varls_no_exit]
  \\ fs [EVERY_MAP, EVERY_FILTER, MAP_FILTER]
  \\ simp [EVERY_MEM, MEM_MAPi, PULL_EXISTS, UNCURRY, env_id_tuple_def]
QED

Theorem compile_decs_no_exit[local]:
  source_to_flat$compile_decs t n next env envs decs = (n', next', env', envs', decs')
  ⇒
  EVERY no_exit decs'
Proof
  rw [compile_decs_def]
  \\ drule (cj 2 compile_decs_acc_no_exit)
  \\ simp []
QED

Theorem compile_prog_no_exit:
  EVERY no_exit (SND (compile_prog c p))
Proof
  rw [compile_prog_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ simp [glob_alloc_def, alloc_env_ref_def]
  \\ metis_tac [compile_decs_no_exit]
QED

Theorem inc_compile_prog_no_exit:
  EVERY no_exit (SND (inc_compile_prog env_id c p))
Proof
  rw [inc_compile_prog_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ simp [glob_alloc_def, store_env_id_def, env_id_tuple_def]
  \\ metis_tac [compile_decs_no_exit]
QED

Definition precondition_def:
  precondition interp s env cfg ec prog <=>
  ?ec1 ec2 g. precondition1 interp g s env cfg ec1 prog /\
    flat_ticksProof$install_conf_rel ec1 ec2 /\
    flat_patternProof$install_conf_rel cfg.pattern_cfg ec2 ec
End

Theorem compile_semantics:
   precondition interp s env cfg ec prog
 ⇒
   ¬semantics_determ s env prog Fail ⇒
   semantics_determ s env prog
      (semantics ec s.ffi s.ptr_eq_oracle (SND (compile cfg prog)))
Proof
  rw [compile_def]
  \\ pairarg_tac \\ fs []
  \\ fs [precondition_def]
  \\ imp_res_tac compile_prog_semantics \\ rfs []
  \\ ‘c'.pattern_cfg = cfg.pattern_cfg’
    by (fs [compile_prog_def] \\ rpt (pairarg_tac \\ fs []) \\ rveq \\ fs [])
  \\ ‘semantics ec1 s.ffi s.ptr_eq_oracle p' ≠ Fail’ by (strip_tac \\ fs [])
  \\ ‘EVERY no_exit p'’ by metis_tac [compile_prog_no_exit, SND]
  \\ drule_all compile_flat_correct
  \\ disch_then (assume_tac o GSYM) \\ fs []
QED

(* - esgc_free theorems for compile_exp ------------------------------------ *)

Theorem op_gbag_astOp_to_flatOp:
  op_gbag (astOp_to_flatOp op) = {||}
Proof
  Cases_on `op` \\ simp [astOp_to_flatOp_def, op_gbag_def]
QED

Theorem tick_n_esgc_free[local,simp]:
  ∀n e. set_globals (tick_n n e) = set_globals e ∧
        (esgc_free (tick_n n e) ⇔ esgc_free e)
Proof
  Induct \\ ONCE_REWRITE_TAC [tick_n_def] \\ rw []
QED

Theorem dest_calls_esgc_free[local]:
  ∀n e as.
    dest_calls n e = SOME as ∧ esgc_free e ∧ set_globals e = {||} ⇒
    EVERY esgc_free as ∧ elist_globals as = {||}
Proof
  Induct \\ simp [Once dest_calls_def]
  \\ rpt strip_tac \\ gvs [oneline dest_call_def, AllCaseEqs()]
  \\ first_x_assum drule
  \\ gvs [SNOC_APPEND, flatPropsTheory.elist_globals_append]
QED

Theorem inline_app_esgc_free[local]:
  esgc_free c ∧ set_globals c = {||} ⇒
  esgc_free (inline_app p n c) ∧ set_globals (inline_app p n c) = {||}
Proof
  strip_tac
  \\ simp [inline_app_def] \\ TOP_CASE_TAC \\ simp []
  \\ drule_all dest_calls_esgc_free
  \\ TOP_CASE_TAC \\ gvs [op_gbag_astOp_to_flatOp]
QED

Theorem inline_fun_esgc_free[local]:
  esgc_free (inline_fun xs op ys) ∧ set_globals (inline_fun xs op ys) = {||}
Proof
  ‘EVERY esgc_free (MAP (Var_local None) ys) ∧
   elist_globals (MAP (Var_local None) ys) = {||}’
    by (Induct_on ‘ys’ \\ simp [])
  \\ simp [inline_fun_def] \\ Induct_on ‘xs’ \\ simp [op_gbag_astOp_to_flatOp]
QED

Theorem compile_op_app_esgc_free[local]:
  EVERY esgc_free ces ∧ elist_globals ces = {||} ⇒
  esgc_free (compile_op_app op ces) ∧ set_globals (compile_op_app op ces) = {||}
Proof
  strip_tac
  \\ ‘∀b es. esgc_free b ∧ set_globals b = {||} ∧
             EVERY esgc_free es ∧ elist_globals es = {||} ⇒
             esgc_free (FOLDR (Let None NONE) b es) ∧
             set_globals (FOLDR (Let None NONE) b es) = {||}’
    by (gen_tac \\ Induct \\ gvs [op_gbag_def])
  \\ rw [compile_op_app_def]
  \\ rpt (TOP_CASE_TAC \\ gvs [])
  \\ gvs [op_gbag_def, op_gbag_astOp_to_flatOp, EVERY_REVERSE,
          flatPropsTheory.elist_globals_REVERSE]
QED

Theorem compile_exp_esgc_free:
   (!tra env exp.
      esgc_free (compile_exp tra env exp) /\
      set_globals (compile_exp tra env exp) = {||}) /\
   (!tra env exps.
      EVERY esgc_free (compile_exps tra env exps) /\
      elist_globals (compile_exps tra env exps) = {||}) /\
   (!tra env pes.
      EVERY esgc_free (row_exps (compile_pes tra env pes)) /\
      elist_globals (row_exps (compile_pes tra env pes)) = {||}) /\
   (!tra env funs.
      EVERY esgc_free (MAP (SND o SND) (compile_funs tra env funs)) /\
      elist_globals (MAP (SND o SND) (compile_funs tra env funs)) = {||})
Proof
  ho_match_mp_tac compile_exp_ind
  \\ rpt conj_tac
  \\ rpt gen_tac
  \\ rpt disch_tac
  \\ fs [compile_exp_def, compile_var_res_def]
  \\ rpt (TOP_CASE_TAC \\ fs [])
  \\ simp [op_gbag_def, Bool_def, op_gbag_astOp_to_flatOp, compile_var_def,
          inline_app_esgc_free, compile_op_app_esgc_free, inline_fun_esgc_free]
QED

(* - esgc_free theorems for compile_decs ----------------------------------- *)

Theorem set_globals_make_varls:
   ∀a b c d. flatProps$set_globals (make_varls a b c d) =
             LIST_TO_BAG (MAP ((+)c) (COUNT_LIST (LENGTH d)))
Proof
  recInduct source_to_flatTheory.make_varls_ind
  \\ rw[source_to_flatTheory.make_varls_def]
  >- EVAL_TAC
  >- ( EVAL_TAC \\ rw[] \\ rw[EL_BAG] )
  \\ simp[COUNT_LIST_def, MAP_MAP_o, ADD1, o_DEF, LIST_TO_BAG_def]
  \\ EVAL_TAC
  \\ AP_THM_TAC
  \\ simp[FUN_EQ_THM]
  \\ simp[BAG_INSERT_UNION]
QED

Theorem make_varls_esgc_free:
   !n t idx xs.
     esgc_free (make_varls n t idx xs)
Proof
  ho_match_mp_tac make_varls_ind
  \\ rw [make_varls_def]
QED

Theorem nsAll_extend_env:
   ms_wf e1.v /\ ms_wf e2.v /\
   nsAll P (ms_to_ns e1.v) /\ nsAll P (ms_to_ns e2.v) ==>
   nsAll P (ms_to_ns (extend_env e1 e2).v)
Proof
  rw [extend_env_def]
  \\ ‘nsAll P (nsAppend (ms_to_ns e1.v) (ms_to_ns e2.v))’ by simp [nsAll_nsAppend]
  \\ fs [namespaceTheory.nsAll_def]
QED

Theorem compile_decs_acc_esgc_free[local]:
  (!t n next env envs d n' next' env' envs' decs'.
    source_to_flat$compile_dec t n next env envs d = (n', next', env', envs', decs')
     ==>
     EVERY esgc_free decs') ∧
  (!t n next env envs decs acc n' next' env' envs' decs'.
    compile_decs_acc t n next env envs decs acc = (n', next', env', envs', decs')
     ==>
     EVERY esgc_free decs')
Proof
  ho_match_mp_tac compile_decs_acc_ind
  \\ rw [compile_decs_acc_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ gvs [AllCaseEqs()]
  \\ fs [compile_exp_esgc_free, make_varls_esgc_free]
  \\ fs [EVERY_MAP, EVERY_FILTER, MAP_FILTER]
  \\ simp [EVERY_MEM, MEM_MAPi, PULL_EXISTS, UNCURRY, env_id_tuple_def]
QED

Theorem compile_decs_esgc_free:
  !t n next env envs decs n' next' env' envs' decs'.
    compile_decs t n next env envs decs = (n', next', env', envs', decs')
     ==>
     EVERY esgc_free decs'
Proof
  rw [compile_decs_def]
  \\ drule (cj 2 compile_decs_acc_esgc_free)
  \\ simp []
QED

(* - the source_to_flat compiler produces things which are esgc_free ------- *)

Theorem compile_prog_esgc_free:
   compile_prog c p = (c1, p1)
   ==>
   EVERY esgc_free p1
Proof
  rw [compile_prog_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs [glob_alloc_def]
  \\ simp [alloc_env_ref_def]
  \\ metis_tac [compile_decs_esgc_free]
QED

Theorem compile_flat_esgc_free:
   compile_flat cfg ds = ds' /\
   EVERY esgc_free ds
   ==>
   EVERY esgc_free ds'
Proof
  rw [compile_flat_def, compile_def]
  \\ irule flat_patternProofTheory.compile_decs_esgc_free
  \\ simp [flat_ticksProofTheory.remove_ticks_decs_esgc_free]
QED

Theorem compile_esgc_free:
   EVERY esgc_free (SND (compile c p))
Proof
  rw [compile_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ metis_tac [compile_prog_esgc_free, compile_flat_esgc_free]
QED

Theorem inc_compile_prog_esgc_free:
   EVERY esgc_free (SND (inc_compile_prog env_id c p))
Proof
  rw [inc_compile_prog_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs [glob_alloc_def]
  \\ simp [store_env_id_def, env_id_tuple_def, FILTER_APPEND]
  \\ metis_tac [compile_decs_esgc_free]
QED

Theorem inc_compile_esgc_free:
   EVERY esgc_free (SND (inc_compile env_id c p))
Proof
  rw [inc_compile_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ metis_tac [compile_flat_esgc_free, inc_compile_prog_esgc_free, SND]
QED

Theorem compile_no_Mat:
  no_Mat_decs (SND (compile c prog))
Proof
  fs [compile_def, compile_prog_def, compile_flat_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ irule flat_patternProofTheory.compile_decs_no_Mat
QED

Theorem inc_compile_no_Mat:
  no_Mat_decs (SND (inc_compile env_id c prog))
Proof
  fs [inc_compile_def, inc_compile_prog_def, compile_flat_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ irule flat_patternProofTheory.compile_decs_no_Mat
QED

Definition num_bindings_def[simp]:
   (num_bindings (Dlet _ p e) =
     case simple_dlet p e of
     | SOME _ => 0
     | NONE => (case inline_dlet p e of
                | SOME _ => 0
                | NONE => LENGTH (pat_bindings p))) ∧
   (num_bindings (Dletrec _ f) = LENGTH f) ∧
   (num_bindings (Dmod _ ds) = SUM (MAP num_bindings ds)) ∧
   (num_bindings (Dlocal lds ds) = SUM (MAP num_bindings lds)
        + SUM (MAP num_bindings ds)) ∧
   (num_bindings (Denv _) = 1) ∧
   (num_bindings _ = 0)
Termination
  wf_rel_tac`measure dec_size`
End

Theorem compile_decs_acc_num_bindings[local]:
  (!t n next env envs d n' next' env' envs' decs'.
    source_to_flat$compile_dec t n next env envs d = (n', next', env', envs', decs') ⇒
     next.vidx ≤ next'.vidx ∧
     num_bindings d = next'.vidx - next.vidx) ∧
  (!t n next env envs decs acc n' next' env' envs' decs'.
    compile_decs_acc t n next env envs decs acc = (n', next', env', envs', decs') ⇒
     next.vidx ≤ next'.vidx ∧
     SUM (MAP num_bindings decs) = next'.vidx - next.vidx)
Proof
  ho_match_mp_tac compile_decs_acc_ind
  \\ rw [compile_decs_acc_def]
  \\ rw []
  \\ rpt (pairarg_tac \\ fs [])
  \\ gvs [AllCaseEqs()]
  \\ rw []
  \\ fsrw_tac [ETA_ss] []
  \\ DECIDE_TAC
QED

Theorem compile_decs_num_bindings:
  !t n next env envs decs n' next' env' envs' decs'.
    compile_decs t n next env envs decs = (n', next', env', envs', decs') ⇒
     next.vidx ≤ next'.vidx ∧
     SUM (MAP num_bindings decs) = next'.vidx - next.vidx
Proof
  rw [compile_decs_def]
  \\ drule (cj 2 compile_decs_acc_num_bindings)
  \\ simp []
QED

Theorem MAPi_SNOC: (* TODO: move *)
  !xs x f. MAPi f (SNOC x xs) = SNOC (f (LENGTH xs) x) (MAPi f xs)
Proof
  Induct \\ fs [SNOC,SNOC_APPEND]
QED

Theorem elist_globals_append_counts[local]:
  start ≤ middle ∧ a = middle - start ∧
  elist_globals xs = LIST_TO_BAG (MAP ((+) start) (COUNT_LIST a)) ∧
  elist_globals ys = LIST_TO_BAG (MAP ((+) middle) (COUNT_LIST b)) ⇒
  elist_globals (xs ++ ys) =
    LIST_TO_BAG (MAP ((+) start) (COUNT_LIST (a + b)))
Proof
  strip_tac
  \\ ‘middle = start + a’ by decide_tac
  \\ qpat_x_assum ‘a = middle - start’ kall_tac
  \\ simp [flatPropsTheory.elist_globals_append, COUNT_LIST_ADD, LIST_TO_BAG_APPEND,
           MAP_MAP_o, o_DEF, AC ADD_ASSOC ADD_COMM]
  \\ AP_TERM_TAC
  \\ simp [MAP_EQ_f, AC ADD_ASSOC ADD_COMM]
QED

Theorem compile_decs_acc_elist_globals[local]:
  (!t n next env envs d n' next' env' envs' decs'.
    source_to_flat$compile_dec t n next env envs d = (n', next', env', envs', decs') ⇒
    elist_globals decs' =
      LIST_TO_BAG (MAP ((+) next.vidx) (COUNT_LIST (num_bindings d)))) ∧
  (!t n next env envs decs acc n' next' env' envs' decs'.
    compile_decs_acc t n next env envs decs acc = (n', next', env', envs', decs') ⇒
    elist_globals decs' =
      LIST_TO_BAG (MAP ((+) next.vidx) (COUNT_LIST (SUM (MAP num_bindings decs)))))
Proof
  ho_match_mp_tac compile_decs_acc_ind
  \\ rw [compile_decs_acc_def, AllCaseEqs()]
  \\ rw [set_globals_make_varls]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rw [compile_exp_esgc_free, EVAL “COUNT_LIST 0”]
  \\ fs [FILTER_APPEND, Q.ISPEC ‘num_bindings’ ETA_THM]
  \\ simp [op_gbag_def, env_id_tuple_def, EVAL “COUNT_LIST 1”]
  \\ imp_res_tac (cj 1 compile_decs_acc_num_bindings)
  \\ imp_res_tac (cj 2 compile_decs_acc_num_bindings)
  \\ drule_all elist_globals_append_counts
  \\ disch_then SUBST1_TAC
  \\ rpt AP_TERM_TAC
  \\ decide_tac
QED

Theorem compile_decs_elist_globals:
  !t n next env envs decs n' next' env' envs' decs'.
    compile_decs t n next env envs decs = (n', next', env', envs', decs') ⇒
    elist_globals decs' =
      LIST_TO_BAG (MAP ((+) next.vidx) (COUNT_LIST (SUM (MAP num_bindings decs))))
Proof
  rw [compile_decs_def]
  \\ drule (cj 2 compile_decs_acc_elist_globals)
  \\ simp []
QED

Theorem compile_flat_sub_bag:
  elist_globals (compile_flat cfg p) <=
  elist_globals p
Proof
  fs [source_to_flatTheory.compile_flat_def]
  \\ metis_tac [
       flat_patternProofTheory.compile_decs_elist_globals,
       flat_ticksProofTheory.remove_ticks_decs_elist_globals,
       SUB_BAG_TRANS]
QED

Theorem compile_flat_BAG_ALL_DISTINCT[local] = MATCH_MP
    ( BAG_ALL_DISTINCT_SUB_BAG |> REWRITE_RULE [GSYM AND_IMP_INTRO] )
    compile_flat_sub_bag

Theorem compile_globals_BAG_ALL_DISTINCT:
  BAG_ALL_DISTINCT (elist_globals (SND (compile c prog)))
Proof
  rw []
  \\ fs [compile_def, compile_prog_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ irule compile_flat_BAG_ALL_DISTINCT
  \\ fs [glob_alloc_def, op_gbag_def, alloc_env_ref_def]
  \\ imp_res_tac compile_decs_elist_globals
  \\ simp [bagTheory.BAG_ALL_DISTINCT_BAG_UNION, bagTheory.BAG_DISJOINT_BAG_INSERT,
        containerTheory.IN_LIST_TO_BAG, MEM_MAP]
  \\ fs [LIST_TO_BAG_DISTINCT]
  \\ irule listTheory.ALL_DISTINCT_MAP_INJ
  \\ fs [all_distinct_count_list]
QED

Theorem inc_compile_globals_BAG_ALL_DISTINCT:
  BAG_ALL_DISTINCT (elist_globals (SND (inc_compile env_id c prog)))
Proof
  rw []
  \\ fs [inc_compile_def, inc_compile_prog_def]
  \\ rpt (pairarg_tac \\ full_simp_tac bool_ss [UNCURRY_DEF])
  \\ simp[]
  \\ irule compile_flat_BAG_ALL_DISTINCT
  \\ rw []
  \\ fs [glob_alloc_def, op_gbag_def, store_env_id_def, FILTER_APPEND,
        elist_globals_append, env_id_tuple_def]
  \\ imp_res_tac compile_decs_elist_globals
  \\ fs [LIST_TO_BAG_DISTINCT]
  \\ irule listTheory.ALL_DISTINCT_MAP_INJ
  \\ fs [all_distinct_count_list]
QED

Theorem SUB_BAG_IMP:
  (B1 <= B2) ==> x ⋲ B1 ==> x ⋲ B2
Proof
  rw []
  \\ imp_res_tac bagTheory.SUB_BAG_SET
  \\ imp_res_tac SUBSET_IMP
  \\ fs []
QED

(* not sure if this variant of the inc. compiler is the one we need *)
Theorem monotonic_globals_state_co_compile:
  compile conf prog = (conf',p) ∧ FST (FST (orac 0)) = conf' ∧
  is_state_oracle (\c (env_id, decs). inc_compile env_id c (f decs)) orac ⇒
  oracle_monotonic
    (IMAGE SUC ∘ SET_OF_BAG ∘ elist_globals ∘ SND) $<
    (0 INSERT IMAGE SUC (SET_OF_BAG (elist_globals p)))
    (state_co (\c (env_id, decs). inc_compile env_id c (f decs)) orac)
Proof
  rw []
  \\ irule (Q.ISPEC `\c. SUC c.next.vidx` oracle_monotonic_state)
  \\ fs [FORALL_PROD]
  \\ fs [compile_def, compile_prog_def, inc_compile_def, inc_compile_prog_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ conj_tac
  \\ rpt (disch_tac ORELSE gen_tac)
  \\ TRY (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
  \\ simp[PULL_EXISTS,PULL_FORALL] \\ rpt strip_tac
  \\ TRY(drule_at Any (MATCH_MP SUB_BAG_IMP (SPEC_ALL flat_patternProofTheory.compile_decs_elist_globals)) \\ strip_tac)
  \\ rpt (pairarg_tac \\ fs [])
  \\ gvs[]
  \\ imp_res_tac compile_decs_elist_globals
  \\ imp_res_tac compile_decs_num_bindings
  \\ fs []
  \\ rpt (disch_tac ORELSE gen_tac)
  \\ fs [glob_alloc_def, alloc_env_ref_def, flatPropsTheory.op_gbag_def]
  \\ TRY (drule (MATCH_MP SUB_BAG_IMP (compile_flat_sub_bag)))
  \\ fs [FILTER_APPEND, store_env_id_def, elist_globals_append,
        env_id_tuple_def, op_gbag_def]
  \\ rfs []
  \\ fs [Q.ISPEC `FST (FST _)` (Q.SPEC `x` EQ_SYM_EQ)]
  \\ rw [] \\ fs []
  \\ fs [IN_LIST_TO_BAG, MEM_MAP, MEM_COUNT_LIST]
QED
