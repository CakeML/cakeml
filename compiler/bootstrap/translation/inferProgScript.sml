(*
  Translate the compiler's type inferencer.
*)
Theory inferProg[no_sig_docs]
Ancestors
  ml_monadBase parserProg infer ml_translator semanticPrimitives
  inferProps
Libs
  preamble ml_translatorLib

val _ = temp_delsimps ["NORMEQ_CONV", "lift_disj_eq", "lift_imp_disj"]

val _ = translation_extends "parserProg";
val _ = ml_translatorLib.use_sub_check true;

val _ = ml_translatorLib.ml_prog_update (ml_progLib.open_module "inferProg");

(* translator setup *)

val RW = REWRITE_RULE
val RW1 = ONCE_REWRITE_RULE
fun list_dest f tm =
  let val (x,y) = f tm in list_dest f x @ list_dest f y end
  handle HOL_ERR _ => [tm];
val dest_fun_type = dom_rng
val mk_fun_type = curry op -->;
fun list_mk_fun_type [ty] = ty
  | list_mk_fun_type (ty1::tys) =
      mk_fun_type ty1 (list_mk_fun_type tys)
  | list_mk_fun_type _ = fail()

val _ = register_type ``:lexer_fun$symbol``;

val _ = add_preferred_thy "-";
val _ = add_preferred_thy "termination";

Theorem NOT_NIL_AND_LEMMA:
   (b <> [] /\ x) = if b = [] then F else x
Proof
  Cases_on `b` THEN FULL_SIMP_TAC std_ss []
QED

val extra_preprocessing = ref [MEMBER_INTRO,MAP];

fun def_of_const tm = let
  val res = dest_thy_const tm handle HOL_ERR _ =>
              failwith ("Unable to translate: " ^ term_to_string tm)
  val name = (#Name res)
  fun def_from_thy thy name =
    DB.fetch thy (name ^ "_pmatch") handle HOL_ERR _ =>
    DB.fetch thy (name ^ "_def") handle HOL_ERR _ =>
    DB.fetch thy (name ^ "_DEF") handle HOL_ERR _ =>
    DB.fetch thy name
  val def = def_from_thy "termination" name handle HOL_ERR _ =>
            def_from_thy "infer" name handle HOL_ERR _ =>
            def_from_thy (#Thy res) name handle HOL_ERR _ =>
            failwith ("Unable to find definition of " ^ name)
  val def = def |> RW (!extra_preprocessing)
                |> CONV_RULE (DEPTH_CONV BETA_CONV)
                |> SIMP_RULE bool_ss [IN_INSERT,NOT_IN_EMPTY]
                |> REWRITE_RULE [NOT_NIL_AND_LEMMA]
  in def end

val _ = (find_def_for_const := def_of_const);

(* type inference: t_walkstar and t_unify *)

Theorem PRECONDITION_INTRO[local]:
  (b ==> (x = y)) ==> (x = if PRECONDITION b then y else x)
Proof
  Cases_on `b` THEN SIMP_TAC std_ss [PRECONDITION_def]
QED

Theorem t_vwalk_ind:
   !P.
      (!s v.
        (!v1 u. FLOOKUP s v = SOME v1 /\ v1 = Infer_Tuvar u ==> P s u) ==>
        P s v) ==>
      (!s v. t_wfs s ==> P s v)
Proof
  NTAC 3 STRIP_TAC
  THEN Cases_on `t_wfs s` THEN FULL_SIMP_TAC std_ss []
  THEN HO_MATCH_MP_TAC (unifyTheory.t_vwalk_ind |> Q.SPEC `P (s:num |-> infer_t)`
       |> DISCH_ALL |> RW [AND_IMP_INTRO])
  THEN FULL_SIMP_TAC std_ss []
QED

val _ = cml_trans_pre "t_vwalk_pre"
  (unifyTheory.t_vwalk_eqn
    |> SIMP_RULE std_ss [PULL_FORALL] |> SPEC_ALL
    |> MATCH_MP PRECONDITION_INTRO);

Theorem t_vwalk_pre_def[allow_rebind] = Q.prove(`
  !s v. t_vwalk_pre s v <=> t_wfs s`,
  STRIP_TAC THEN reverse (Cases_on `t_wfs s`) THEN FULL_SIMP_TAC std_ss []
  THEN1 (ONCE_REWRITE_TAC [fetch "-" "t_vwalk_pre_def"]
         THEN FULL_SIMP_TAC std_ss [])
  THEN STRIP_TAC THEN POP_ASSUM (fn th => MP_TAC th THEN MP_TAC th)
  THEN Q.SPEC_TAC (`v`,`v`) THEN Q.SPEC_TAC (`s`,`s`)
  THEN HO_MATCH_MP_TAC t_vwalk_ind
  THEN REPEAT STRIP_TAC THEN FULL_SIMP_TAC std_ss []
  THEN ONCE_REWRITE_TAC [fetch "-" "t_vwalk_pre_def"]
  THEN FULL_SIMP_TAC std_ss [PULL_FORALL])
  |> update_precondition;

val _ = cml_trans_pre "t_walk_pre" unifyTheory.t_walk_eqn;

Theorem t_walkstar_ind:
   !P.
      (!s t.
         (!ts tc0 a. t_walk s t = Infer_Tapp ts tc0 /\ MEM a ts ==> P s a) ==>
         P s t) ==>
      !s t. t_wfs s ==> P s t
Proof
  METIS_TAC [unifyTheory.t_walkstar_ind]
QED

Theorem expand_lemma[local]:
  t_walkstar s = \x. t_walkstar s x
Proof
  SIMP_TAC std_ss [FUN_EQ_THM]
QED

val _ = cml_trans_pre "t_walkstar_pre"
  (unifyTheory.t_walkstar_eqn
    |> RW1 [expand_lemma] |> SIMP_RULE std_ss [PULL_FORALL]
    |> SPEC_ALL |> MATCH_MP PRECONDITION_INTRO)

Theorem t_walkstar_pre_def[allow_rebind] = Q.prove(`
  !s v. t_walkstar_pre s v <=> t_wfs s`,
  STRIP_TAC THEN reverse (Cases_on `t_wfs s`) THEN FULL_SIMP_TAC std_ss []
  THEN1 (ONCE_REWRITE_TAC [fetch "-" "t_walkstar_pre_def"]
         THEN FULL_SIMP_TAC std_ss [])
  THEN STRIP_TAC THEN POP_ASSUM (fn th => MP_TAC th THEN MP_TAC th)
  THEN Q.SPEC_TAC (`v`,`v`) THEN Q.SPEC_TAC (`s`,`s`)
  THEN HO_MATCH_MP_TAC t_walkstar_ind THEN REPEAT STRIP_TAC
  THEN ONCE_REWRITE_TAC [fetch "-" "t_walkstar_pre_def"]
  THEN FULL_SIMP_TAC std_ss [fetch "-" "t_walk_pre_def"]
  THEN METIS_TAC [])
  |> update_precondition;

Theorem t_oc_ind:
   !P.
      (!s t v.
        (!ts tt a. t_walk s t = Infer_Tapp ts tt /\ MEM a ts ==> P s a v) ==>
        P s t v) ==>
      (!s t v. t_wfs s ==> P (s:num |-> infer_t) (t:infer_t) (v:num))
Proof
  REPEAT STRIP_TAC THEN Q.SPEC_TAC (`t`,`t`)
  THEN IMP_RES_TAC unifyTheory.t_walkstar_ind
  THEN POP_ASSUM HO_MATCH_MP_TAC THEN METIS_TAC []
QED

Theorem EXISTS_LEMMA[local]:
  !xs P. EXISTS P xs = EXISTS I (MAP P xs)
Proof
  Induct THEN SRW_TAC [] []
QED

val _ = cml_trans_pre "t_oc_pre"
  (unifyTheory.t_oc_eqn
    |> SIMP_RULE std_ss [PULL_FORALL] |> SPEC_ALL
    |> RW1 [EXISTS_LEMMA] |> MATCH_MP PRECONDITION_INTRO)

val t_oc_pre_lemma = Q.prove(
  `!s t v. t_wfs s ==> t_wfs s ==> t_oc_pre s t v`,
  HO_MATCH_MP_TAC t_oc_ind THEN REPEAT STRIP_TAC
  THEN FULL_SIMP_TAC std_ss [AND_IMP_INTRO]
  THEN ONCE_REWRITE_TAC [fetch "-" "t_oc_pre_def"]
  THEN ASM_SIMP_TAC std_ss [fetch "-" "t_walk_pre_def",PULL_FORALL]
  THEN REPEAT STRIP_TAC THEN FULL_SIMP_TAC (srw_ss()) [])
  |> SIMP_RULE std_ss [];

Theorem t_oc_pre_def[allow_rebind] = Q.prove(`
  !s t v. t_oc_pre s t v <=> t_wfs s`,
  STRIP_TAC THEN Cases_on `t_wfs s`
  THEN FULL_SIMP_TAC std_ss [t_oc_pre_lemma]
  THEN ONCE_REWRITE_TAC [fetch "-" "t_oc_pre_def"]
  THEN FULL_SIMP_TAC std_ss [])
  |> update_precondition;

val _ = cml_trans_pre "t_ext_s_check_pre" unifyTheory.t_ext_s_check_eqn;

val t_unify_lemma = Q.prove(
  `t_wfs s ==>
    (t_unify s t1 t2 =
       case (t_walk s t1,t_walk s t2) of
       | (Infer_Tvar_db n1,Infer_Tvar_db n2) =>
           if n1 = n2 then SOME s else NONE
       | (Infer_Tvar_db n1,Infer_Tapp v23 v24) => NONE
       | (Infer_Tvar_db n1,Infer_Tuvar v25) =>
           t_ext_s_check s v25 (Infer_Tvar_db n1)
       | (Infer_Tapp ts1 tc1,Infer_Tvar_db v30) => NONE
       | (Infer_Tapp ts1 tc1,Infer_Tapp ts2 tc2) =>
           if tc1 = tc2 then ts_unify s ts1 ts2 else NONE
       | (Infer_Tapp ts1 tc1,Infer_Tuvar v33) =>
           t_ext_s_check s v33 (Infer_Tapp ts1 tc1)
       | (Infer_Tuvar v1,Infer_Tvar_db v42) =>
           t_ext_s_check s v1 (Infer_Tvar_db v42)
       | (Infer_Tuvar v1,Infer_Tapp v43 v44) =>
           t_ext_s_check s v1 (Infer_Tapp v43 v44)
       | (Infer_Tuvar v1,Infer_Tuvar v2) =>
           SOME (if v1 = v2 then s else s |+ (v1,Infer_Tuvar v2))) /\
    (ts_unify s ts1 ts2 =
       case (ts1,ts2) of
       | ([],[]) => SOME s
       | (t1::ts1,t2::ts2) => (case t_unify s t1 t2 of
                               | NONE => NONE
                               | SOME s' => ts_unify s' ts1 ts2)
       | _ => NONE)`,
  REPEAT STRIP_TAC
  THEN1 ASM_SIMP_TAC std_ss [unifyTheory.t_unify_eqn]
  THEN Cases_on `ts1` THEN Cases_on `ts2`
  THEN ASM_SIMP_TAC (srw_ss()) [unifyTheory.ts_unify_def])
  |> UNDISCH |> CONJUNCTS
  |> map (MATCH_MP PRECONDITION_INTRO o DISCH_ALL) |> LIST_CONJ

val _ = cml_trans_pre "t_unify_pre ts_unify_pre" t_unify_lemma

val t_unify_pre_rw = fetch "-" "t_unify_pre_def"

val t_unify_pre_lemma = Q.prove(
  `(!s t v. t_wfs s ==> t_wfs s ==> t_unify_pre s t v) /\
    (!s ts v. t_wfs s ==> t_wfs s ==> ts_unify_pre s ts v)`,
  HO_MATCH_MP_TAC unifyTheory.t_unify_ind THEN REPEAT STRIP_TAC
  THEN FULL_SIMP_TAC std_ss [AND_IMP_INTRO]
  THEN ONCE_REWRITE_TAC [fetch "-" "t_unify_pre_def"]
  THEN ASM_SIMP_TAC std_ss [fetch "-" "t_walk_pre_def",
         fetch "-" "t_ext_s_check_pre_def", PULL_FORALL]
  THEN REPEAT STRIP_TAC THEN FULL_SIMP_TAC (srw_ss()) []
  THEN METIS_TAC [unifyTheory.t_unify_unifier]) |> SIMP_RULE std_ss [];

Theorem t_unify_pre_def[allow_rebind] = Q.prove(`
  !s t v. t_unify_pre s t v <=> t_wfs s`,
  STRIP_TAC THEN Cases_on `t_wfs s`
  THEN FULL_SIMP_TAC std_ss [t_unify_pre_lemma]
  THEN ONCE_REWRITE_TAC [t_unify_pre_rw]
  THEN FULL_SIMP_TAC std_ss [])
  |> update_precondition;

Theorem ts_unify_pre_def[allow_rebind] = Q.prove(`
  !s t v. ts_unify_pre s t v <=> t_wfs s`,
  STRIP_TAC THEN Cases_on `t_wfs s`
  THEN FULL_SIMP_TAC std_ss [t_unify_pre_lemma]
  THEN ONCE_REWRITE_TAC [t_unify_pre_rw]
  THEN FULL_SIMP_TAC std_ss [])
  |> update_precondition;

val r = cml_trans alist_nub_def;
val r = cml_trans (oneline ns_nub_def);

val _ = (extra_preprocessing :=
  [MEMBER_INTRO, MAP, OPTION_BIND_THM, st_ex_bind_def, st_ex_ignore_bind_def,
   st_ex_return_def, failwith_def, guard_def, read_def, write_def]);

val _ = cml_trans (def_of_const ``id_to_string``)
val _ = cml_trans (def_of_const ``lookup_st_ex``)
val _ = cml_trans (def_of_const ``fresh_uvar``)
val _ = cml_trans (def_of_const ``n_fresh_uvar``)
val _ = cml_trans (def_of_const ``init_infer_state``)
val _ = cml_trans (def_of_const ``infer$init_state``)
val _ = cml_trans (def_of_const ``get_next_uvar``)
val _ = cml_trans (def_of_const ``infer_deBruijn_subst``)
val _ = cml_trans (def_of_const ``generalise``)
val _ = cml_trans (def_of_const ``infer_type_subst``)

Theorem pair_abs_hack[local]:
  (\(v2:mlstring,v1:infer_t). (v2,0,v1)) =
    (\v3. case v3 of (v2,v1) => (v2,0:num,v1))
Proof
  SIMP_TAC (srw_ss()) [FUN_EQ_THM,FORALL_PROD]
QED

fun fix_infer_induction_thm def = let
  val const = def |> SPEC_ALL |> CONJUNCTS |> hd |> SPEC_ALL |> concl
                  |> dest_eq |> fst |> repeat rator
  val cname = const |> dest_const |> fst
  val ind_name = cname ^ "_ind"
  val ind = fetch "infer" ind_name
  val s_var = mk_var("state", ``:infer$infer_st``)
  val cs = ind |> SPEC_ALL |> UNDISCH_ALL |> CONJUNCTS |> map concl
               |> map (fn tm => let val xs = list_dest dest_forall tm
                                    val vs = butlast xs
                                    val body = repeat rator (last xs)
                                    in (vs,body) end)
  fun list_dest_fun_type ty = let
    val (ty1,ty2) = dest_fun_type ty
    in ty1 :: list_dest_fun_type ty2 end handle HOL_ERR _ => [ty]
  fun new_P_inst (vs,P) = let
    val (Pname,ty) = dest_var P
    val tys = list_dest_fun_type ty
    val tys1 = butlast tys @ [type_of s_var, last tys]
    val Pnew = mk_var(Pname,list_mk_fun_type tys1)
    val tm = mk_forall(s_var,list_mk_comb(Pnew,vs @ [s_var]))
    in (Pnew,list_mk_abs(vs,tm)) end
  val ps = map new_P_inst cs
  val ind = ind |> SPECL (map snd ps) |> CONV_RULE (DEPTH_CONV BETA_CONV)
                |> GENL (map fst ps) |> PURE_REWRITE_RULE [pair_abs_hack]
  val _ = print ("Improved induction theorem: " ^ ind_name ^ "\n")
  val _ = save_thm(ind_name,ind)
  in () end handle HOL_ERR _ => ();

Theorem if_apply[local]:
  !b. (if b then x1 else x2) x = if b then x1 x else x2 x
Proof
  Cases THEN SRW_TAC [] []
QED

Theorem option_case_apply[local]:
  !oo. option_CASE oo x1 x2 x = option_CASE oo (x1 x) (\y. x2 y x)
Proof
  Cases THEN SRW_TAC [] []
QED

Theorem pr_CASE[local]:
  pair_CASE (x,y) f = f x y
Proof
  SRW_TAC [] []
QED

val op_apply =
  let
    val ty = ``:ast$op``
    val ty_def = {case_def = TypeBase.case_def_of ty, nchotomy = TypeBase.nchotomy_of ty}
    val rthm = Prim_rec.prove_case_rand_thm ty_def
    val f = concl rthm |> lhs |> rator
    val rthm2 = GEN f rthm
    val rthm3 = Q.ISPEC `\g. g (y : 'b)` rthm2
  in BETA_RULE rthm3 |> Q.GEN ‘x’ end;

Theorem list_apply[local]:
  !op. (list_CASE op x1 x2) y =
         (list_CASE op (x1 y) (\z1 z2. x2 z1 z2 y))
Proof
  Cases THEN SRW_TAC [] []
QED

(* Converts PMATCH case expressions applied to an argument, e.g.

     (case x of
       p1 => λ v1. b1 v1
     | p2 => λ v2. b2 v2
     | ....) a

into a case expression with the argument applied in each branch

     case x of
       p1 => b1 a
     | p2 => b2 a
     | ....

*)
fun pmatch_app_distrib_conv tm = let
    val (p, y) = dest_comb tm
    val _ = patternMatchesSyntax.dest_PMATCH p
  in patternMatchesLib.PMATCH_LIFT_CONV tm end

fun full_infer_def aggressive const = let
  val def = if aggressive then
              def_of_const const
              |> RW1 [FUN_EQ_THM]
              |> RW [op_apply,if_apply,option_case_apply,pr_CASE]
              |> SIMP_RULE (std_ss) [op_apply,if_apply,
                   option_case_apply,list_apply]
            else
              def_of_const const
              |> RW1 [FUN_EQ_THM]
              |> RW [op_apply,if_apply,option_case_apply]
              |> CONV_RULE (DEPTH_CONV PairRules.PBETA_CONV)
  val def = let
    val s_var = mk_var("state", ``:infer$infer_st``)
    val s = def |> SPEC_ALL |> CONJUNCTS |> hd |> SPEC_ALL |> concl
                |> dest_eq |> fst |> rand |> type_of
    val def = INST_TYPE (match_type s (type_of s_var)) def
    in def end handle HOL_ERR _ => def
  val () = fix_infer_induction_thm def
  in def end

val infer_def = full_infer_def false;
val aggr_infer_def = full_infer_def true;

val _ = cml_trans_pre "apply_subst_pre" (infer_def ``apply_subst``);
val _ = fetch "-" "apply_subst_pre_def" |> update_precondition;

val _ = cml_trans_pre "apply_subst_list_pre" (infer_def ``apply_subst_list``);
val _ = fetch "-" "apply_subst_list_pre_def" |> update_precondition;

val _ = cml_auto_trans infer_tTheory.is_tvars_def;
val _ = cml_trans infer_tTheory.get_tyname_def;

Theorem ty_var_name_eq:
  ty_var_name n =
    concat [«'»;
            if n < 26 then toString (CHR (n + ORD #"a")) else mlint$toString (&n)]
Proof
  rw [infer_tTheory.ty_var_name_def]
  \\ fs [mlstringTheory.concat_def,mlstringTheory.chr_to_str_def]
QED

val _ = cml_trans ty_var_name_eq;

val _ = cml_trans infer_tTheory.commas_def;
val _ = cml_trans infer_tTheory.add_parens_def;
val _ = cml_auto_trans infer_tTheory.inf_type_to_string_rec_def;
val _ = cml_trans infer_tTheory.inf_type_to_string_def;
val _ = cml_trans ns_to_alist_def;
val _ = cml_trans inf_env_to_types_string_def;

val _ = cml_trans get_uvars_def;
val _ = cml_trans uvar_index_def;
val _ = cml_trans rename_uvars_def;
val _ = cml_trans circular_def;
val _ = cml_auto_trans explain_mismatch_def;
val _ = cml_trans mismatch_def;

val _ = cml_trans_pre "add_constraint_pre" (infer_def ``add_constraint``);

val add_constraint_pre_def = definition"add_constraint_pre_def"

val _ = cml_trans_pre "add_constraints_pre" (infer_def ``add_constraints``);

Theorem add_constraint_pre_thm:
   ∀l x y z. t_wfs z.subst ⇒ add_constraint_pre l x y z
Proof
  rw[add_constraint_pre_def]
QED

Theorem add_constraints_pre_thm:
   ∀l x y z. t_wfs z.subst ⇒ add_constraints_pre l x y z
Proof
  recInduct add_constraints_ind
  \\ rw[Once(theorem"add_constraints_pre_def")]
  \\ rw[Once(theorem"add_constraints_pre_def")]
  \\ rw[add_constraint_pre_def]
  \\ first_x_assum match_mp_tac
  \\ fs[add_constraint_def]
  \\ every_case_tac \\ fs[] \\ rw[]
  \\ metis_tac[unifyTheory.t_unify_wfs]
QED

Theorem LET3_APP[local]:
  (let (a, b, c) = x in y a b c) z = (let (a, b, c) = x in y a b c z)
Proof
  simp [ELIM_UNCURRY]
QED

val def = infer_def ``constrain_op``
  |> SIMP_RULE bool_ss [LET3_APP, if_apply]
  |> CONV_RULE (DEPTH_CONV pmatch_app_distrib_conv)
  |> SIMP_RULE bool_ss [listTheory.MAP_ID]

val r = cml_auto_trans_pre "constrain_op_pre" def

Theorem MAP_type_name_subst_ms[local]:
    MAP (type_name_subst_ms tenvT) ts =
    MAP (\x. type_name_subst_ms tenvT x) ts
Proof
  CONV_TAC (DEPTH_CONV ETA_CONV) \\ simp []
QED

Theorem lemma[local]:
    MAP (\(x,y). foo x y) = MAP (\z. foo (FST z) (SND z))
Proof
  AP_TERM_TAC \\ fs [FUN_EQ_THM,FORALL_PROD]
QED

val _ = cml_auto_trans (build_ctor_tenv_ms_def
         |> REWRITE_RULE [MAP_type_name_subst_ms]
                    |> SIMP_RULE std_ss [lemma]);

Theorem EVERY_INTRO[local]:
  (!x::set s. P x) = EVERY P s
Proof
  SIMP_TAC std_ss [res_quanTheory.RES_FORALL,EVERY_MEM]
QED

Theorem EVERY_EQ_EVERY[local]:
  !xs. EVERY P xs = EVERY I (MAP P xs)
Proof
  Induct THEN SRW_TAC [] []
QED

val _ = cml_trans (infer_def ``check_freevars``
                   |> RW1 [EVERY_EQ_EVERY])

val _ = cml_trans (infer_def ``check_dup_ctors``
                   |> SIMP_RULE std_ss [EVERY_INTRO,LET_DEF])

val _ = cml_auto_trans (infer_def ``check_ctor_tenv``)

val _ = cml_trans (infer_def ``is_value``
            |> RW1 [prove(``~b <=> (b = F)``,SIMP_TAC std_ss [])]
            |> RW1 [EVERY_EQ_EVERY])

val infer_p_lemma = infer_def ``infer_p``

val inter_p_lemma1 = prove(
  ``(infer_p l ienv p x =
       case p of (Plit (Char s)) => infer_p l ienv (Plit (Char s)) x
               | pat => infer_p l ienv pat x) /\
    (infer_ps l ienv ps x =
       case ps of [] => infer_ps l ienv [] x
               | pat => infer_ps l ienv pat x)``,
  every_case_tac \\ fs [])
  |> REWRITE_RULE [infer_p_lemma];

val infer_p_ind = theorem "infer_p_ind";

val res = cml_auto_trans_pre "infer_p_pre infer_ps_pre" inter_p_lemma1;

val infer_p_pre_def = theorem"infer_p_pre_def";

Theorem infer_p_pre_thm:
   (!l cenv p st. t_wfs st.subst ⇒ infer_p_pre l cenv p st) ∧
   (!l cenv ps st. t_wfs st.subst ⇒ infer_ps_pre l cenv ps st)
Proof
  ho_match_mp_tac infer_p_ind >>
  rw [] >>
  rw [Once infer_p_pre_def] >>
  fs [success_eqns, rich_listTheory.LENGTH_COUNT_LIST] >>
  rw [add_constraint_pre_def] >>
  TRY(qmatch_goalsub_rename_tac`FST pp` >> PairCases_on`pp`) >> fs[] >>
  TRY(match_mp_tac add_constraints_pre_thm >> fs[]) >>
  every_case_tac >> fs[] >> rw[] >>
  metis_tac[infer_p_wfs,PAIR]
QED

val _ = cml_trans (infer_def ``ienv_con_arity``);

val res = cml_trans_pre "infer_shape_pre infer_shapes_pre" (infer_def ``infer_shape``);

val infer_shape_pre_def = theorem "infer_shape_pre_def";

Theorem infer_shape_pre_thm:
  (!l ienv sa t st. t_wfs st.subst ⇒ infer_shape_pre l ienv sa t st) ∧
  (!l ienv sas ts st. t_wfs st.subst ⇒ infer_shapes_pre l ienv sas ts st)
Proof
  ho_match_mp_tac inferTheory.infer_shape_ind >> rw [] >>
  rw [Once infer_shape_pre_def] >>
  gvs [add_constraint_pre_thm, infer_p_pre_thm, n_fresh_uvar_success,
       fresh_uvar_def]
  >~ [`infer_p`] >- (
    rename1 `infer_p _ _ _ _ = (M_success pr, _)` >> PairCases_on `pr` >>
    imp_res_tac infer_p_wfs >> gvs [add_constraint_pre_thm]) >>
  imp_res_tac (cj 1 infer_shape_wfs) >>
  gvs [add_constraint_success] >>
  imp_res_tac unifyTheory.t_unify_wfs >> gvs []
QED

val infer_e_lemma = infer_def ``infer_e``;

val inter_e_lemma1 = prove(
  ``(infer_e l ienv x y =
       case x of (Lit (Char c)) => infer_e l ienv (Lit (Char c)) y
               | pat => infer_e l ienv pat y) /\
    (infer_es l ienv ps y =
       case ps of [] => infer_es l ienv [] y
               | pat => infer_es l ienv pat y) /\
    (infer_pes l ienv pes z1 z2 tt =
       case pes of [] => infer_pes l ienv [] z1 z2 tt
                | ((x1,x2)::xs) => infer_pes l ienv ((x1,x2)::xs) z1 z2 tt) /\
    (infer_funs l ienv funs y =
       case funs of [] => infer_funs l ienv [] y
               | ((x1,x2,x3)::xs) => infer_funs l ienv ((x1,x2,x3)::xs) y)``,
  every_case_tac \\ fs [])
  |> REWRITE_RULE [infer_e_lemma];

val infer_e_ind = theorem "infer_e_ind";

val res = cml_auto_trans_pre "infer_e_pre infer_es_pre infer_pes_pre infer_funs_pre" inter_e_lemma1;

val apply_subst_list_pre_def = definition"apply_subst_list_pre_def";
val apply_subst_pre_def = definition"apply_subst_pre_def";
val constrain_op_pre_def = definition"constrain_op_pre_def";
val infer_e_pre_def = theorem"infer_e_pre_def"
  |> SIMP_RULE std_ss [PULL_FORALL] |> SPEC_ALL

Theorem infer_e_pre_thm:
   (!l menv e st. t_wfs st.subst ⇒ infer_e_pre l menv e st) /\
   (!l menv es st. t_wfs st.subst ⇒ infer_es_pre l menv es st) /\
   (!l menv pes t1 t2 st. t_wfs st.subst ⇒ infer_pes_pre l menv pes t1 t2 st) /\
   (!l menv funs st. t_wfs st.subst ⇒ infer_funs_pre l menv funs st)
Proof
  ho_match_mp_tac infer_e_ind >>
  rw [] >>
  rw [Once infer_e_pre_def] >>
  TRY (irule add_constraint_pre_thm) >>
  TRY (irule add_constraints_pre_thm) >>
  fs [success_eqns, rich_listTheory.LENGTH_COUNT_LIST] >>
  rw [constrain_op_pre_def, apply_subst_pre_def, apply_subst_list_pre_def] >>
  fs [success_eqns, rich_listTheory.LENGTH_COUNT_LIST] >>
  TRY (irule add_constraint_pre_thm) >>
  TRY (irule add_constraints_pre_thm) >>
  TRY (imp_res_tac infer_e_wfs >>
       imp_res_tac unifyTheory.t_unify_wfs >>
       rw [infer_shape_pre_thm] >>
       NO_TAC)
  THEN1 (every_case_tac \\ fs[] \\ imp_res_tac infer_e_wfs >>
         imp_res_tac unifyTheory.t_unify_wfs >>
         imp_res_tac pure_add_constraints_wfs >>
         rw [])
  THEN1 (first_x_assum match_mp_tac
         \\ match_mp_tac pure_add_constraints_wfs
         \\ asm_exists_tac \\ rw[]
         \\ imp_res_tac infer_e_wfs \\ fs[])
  THEN1 (metis_tac [infer_p_pre_thm])
  THEN1 (fs [bool_case_eq] \\ rveq >>
         rename1 `SND x26` \\ PairCases_on `x26` >>
         imp_res_tac infer_p_wfs >>
         fs [])
  THEN1 (fs [bool_case_eq] \\ rveq >> fs [pair_abs_hack] >>
         first_x_assum match_mp_tac \\ fs [] >>
         rename1 `SND x26` \\ PairCases_on `x26` >> fs [] >>
         imp_res_tac infer_p_wfs >>
         imp_res_tac unifyTheory.t_unify_wfs >> fs [])
  THEN1 (fs [bool_case_eq] \\ rveq >> fs [pair_abs_hack] >>
         rename1 `SND x26` \\ PairCases_on `x26` >> fs [] >>
         imp_res_tac infer_p_wfs >>
         imp_res_tac infer_e_wfs >>
         imp_res_tac unifyTheory.t_unify_wfs >> fs [])
  THEN1 (fs [bool_case_eq] \\ rveq >> fs [pair_abs_hack] >>
         rename1 `SND x26` \\ PairCases_on `x26` >> fs [] >>
         imp_res_tac infer_p_wfs >>
         imp_res_tac infer_e_wfs >>
         imp_res_tac unifyTheory.t_unify_wfs >> fs [])
QED

(* the joint induction of infer_d and infer_ds_acc, for the translator *)
Theorem infer_d_trans_ind:
  ∀P0 P1.
    (∀ienv locs p e st. P0 ienv (Dlet locs p e) st) ∧
    (∀ienv locs funs st. P0 ienv (Dletrec locs funs) st) ∧
    (∀ienv locs tdefs st. P0 ienv (Dtype locs tdefs) st) ∧
    (∀ienv locs tvs tn t st. P0 ienv (Dtabbrev locs tvs tn t) st) ∧
    (∀ienv locs cn ts st. P0 ienv (Dexn locs cn ts) st) ∧
    (∀ienv locs path st. P0 ienv (Dopen locs path) st) ∧
    (∀ienv n st. P0 ienv (Denv n) st) ∧
    (∀ienv mn ds st. (∀acc st'. P1 ienv acc ds st') ⇒ P0 ienv (Dmod mn ds) st) ∧
    (∀ienv lds ds st.
       (∀ienv' acc st'. P1 (extend_dec_ienv ienv' ienv) acc ds st') ∧
       (∀acc st'. P1 ienv acc lds st') ⇒
       P0 ienv (Dlocal lds ds) st) ∧
    (∀ienv acc st. P1 ienv acc [] st) ∧
    (∀ienv acc d ds st.
       (∀ienv' acc' st'. P1 (extend_dec_ienv ienv' ienv) acc' ds st') ∧
       (∀st'. P0 ienv d st') ⇒
       P1 ienv acc (d::ds) st) ⇒
    (∀ienv d st. P0 ienv d st) ∧ (∀ienv acc ds st. P1 ienv acc ds st)
Proof
  rpt gen_tac \\ strip_tac
  \\ qspecl_then [‘λienv d. ∀st. P0 ienv d st’,
                  ‘λienv ds. ∀acc st. P1 ienv acc ds st’] mp_tac infer_d_ind
  \\ impl_tac >- (rw [] \\ metis_tac [])
  \\ rw []
QED

(* ns_copy with a variable argument, for the translator *)
Theorem ns_copy_eq[local] =
  CONJ (DefnBase.one_line_ify NONE
          (CONJUNCT1 mlstring_namespaceTheory.ns_copy_def))
       (CONJUNCT2 mlstring_namespaceTheory.ns_copy_def);

val _ = cml_trans ns_copy_eq;

val infer_d_acc_eqs = let
  fun head th = th |> SPEC_ALL |> concl |> lhs |> strip_comb |> fst
  val d_eqs = infer_def ``infer_d`` |> CONJUNCTS
              |> filter (fn th => same_const (head th) ``infer_d``)
  val acc_eqs = infer_def ``infer_ds_acc`` |> CONJUNCTS
  in LIST_CONJ (d_eqs @ acc_eqs) |> REWRITE_RULE [infer_ds_eq_infer_ds_acc] end

val _ = cml_auto_trans_pre "infer_d_pre infer_ds_acc_pre" infer_d_acc_eqs
val _ = print "Translated infer_d\n";

val infer_d_pre_def = fetch "-" "infer_d_pre_def";

Theorem generalise_list_length[local]:
  !min start s x.
    LENGTH x = LENGTH (SND (SND (generalise_list min start s (MAP f (MAP SND x)))))
Proof
  induct_on `x` >>
  srw_tac[] [generalise_def] >>
  srw_tac[] [] >>
  metis_tac [SND]
QED

Definition gen_d_ind_def:
  (gen_d_ind (Dmod n ds) = gen_ds_ind ds) /\
  (gen_d_ind (Dlocal lds ds) = (gen_ds_ind lds /\ gen_ds_ind ds)) /\
  (gen_d_ind _ = T) /\
  (gen_ds_ind [] = T) /\
  (gen_ds_ind (x::xs) = (gen_d_ind x /\ gen_ds_ind xs))
Termination
  WF_REL_TAC `measure (\x. case x of INL d => dec_size d
                                   | INR ds => list_size dec_size ds)`
End

val infer_p_wfs_dest = infer_p_wfs |> BODY_CONJUNCTS
    |> map (CONV_RULE (ONCE_DEPTH_CONV (REWR_CONV CONJ_COMM)))
val unify_t_wfs_dest = unifyTheory.t_unify_wfs
    |> CONV_RULE (ONCE_DEPTH_CONV (REWR_CONV CONJ_COMM))

Theorem infer_d_acc_pre_thm[local]:
   (!d ienv s. t_wfs s.subst ==> infer_d_pre ienv d s) /\
   (!ds ienv acc s. t_wfs s.subst ==> infer_ds_acc_pre ienv acc ds s)
Proof
  ho_match_mp_tac (fetch "-" "gen_d_ind_ind")
  \\ rpt conj_tac \\ rpt gen_tac \\ strip_tac >>
  once_rewrite_tac [infer_d_pre_def] >> rw [FORALL_PROD] >>
  fs [init_state_def, success_eqns] >>
  rw [apply_subst_list_pre_def] >>
  EVERY (map (TRY o irule) (List.concat (map BODY_CONJUNCTS
    [infer_e_pre_thm, infer_p_pre_thm, add_constraint_pre_thm,
        add_constraints_pre_thm]))) >>
  EVERY (map (TRY o drule) (infer_p_wfs_dest @ BODY_CONJUNCTS infer_e_wfs
    @ BODY_CONJUNCTS infer_d_wfs
    @ [unify_t_wfs_dest, pure_add_constraints_wfs])) >>
  fs [] >>
  first_x_assum irule >>
  gvs [infer_ds_acc_thm, st_ex_bind_def, st_ex_return_def, AllCaseEqs()] >>
  imp_res_tac infer_d_wfs
QED

val _ = cml_trans_pre "infer_ds_pre" (infer_ds_eq_infer_ds_acc |> RW1 [FUN_EQ_THM]);

Theorem infer_d_pre_thm:
   (!d ienv s. t_wfs s.subst ==> infer_d_pre ienv d s) /\
   (!ds ienv s. t_wfs s.subst ==> infer_ds_pre ienv ds s)
Proof
  rw [fetch "-" "infer_ds_pre_def", infer_d_acc_pre_thm]
QED

Theorem MEM_anub[local]:
  ∀e1M ls k v1.
  MEM (k,v1) (anub e1M ls) ⇒
  MEM (k,v1) e1M
Proof
  ho_match_mp_tac miscTheory.anub_ind>>rw[anub_def]>>metis_tac[]
QED

Definition nsSub_translate_def:
  nsSub_translate path R b1 b2 ⇔
  case b1 of (Bind e1V e1M) => case b2 of (Bind e2V e2M) =>
    EVERY (λ(k,v1).
      case ALOOKUP e2V k of
        NONE => F
      | SOME v2 => R (mk_id (REVERSE path) k) v1 v2) (anub e1V []) ∧
    EVERY (λ(k,v1).
      case ALOOKUP e2M k of
        NONE => F
      | SOME v2 => nsSub_translate (k::path) R v1 v2) (anub e1M [])
Termination
  wf_rel_tac `measure (\(p,r,env,_). namespace_size (\x.0) (\x.0) (\x.0) env)`
  >> rw[]
  >> imp_res_tac MEM_anub >> last_x_assum kall_tac
  >> Induct_on `e1M`
  >> rw [namespaceTheory.namespace_size_def]
  >> fs [namespaceTheory.namespace_size_def]
End

Theorem ALOOKUP_MEM_anub[local]:
    ∀ls acc k v.
    MEM (k,v) (anub ls acc) ⇔
    (ALOOKUP ls k = SOME v ∧ ¬MEM k acc)
Proof
    ho_match_mp_tac miscTheory.anub_ind>>rw[anub_def]>>IF_CASES_TAC>>fs[]>>
    metis_tac[]
QED

Theorem MEM_ALOOKUP[local]:
  ∀ls k. MEM k (MAP FST ls) ⇒ ∃v. ALOOKUP ls k = SOME v
Proof
  Induct>>fs[MEM_MAP,FORALL_PROD,EXISTS_PROD,PULL_EXISTS]>>rw[]>>
  metis_tac[]
QED

Theorem nsSub_thm[local]:
  ∀ls R e1 e2. nsSub_compute ls R e1 e2 ⇔ nsSub_translate ls R e1 e2
Proof
  ho_match_mp_tac (fetch "-" "nsSub_translate_ind")>>
  rw[]>>
  simp[Once nsSub_translate_def]>> every_case_tac>>
  simp[namespacePropsTheory.nsSub_compute_def]>>
  fs[PULL_FORALL,namespacePropsTheory.alistSub_def]>>
  fs[namespacePropsTheory.alist_rel_restr_thm]>> eq_tac>>rw[]
  >-
    (match_mp_tac EVERY_anub_suff>>rw[]>>every_case_tac>>
    imp_res_tac ALOOKUP_MEM>>fs[MEM_MAP,EXISTS_PROD,PULL_EXISTS]>>
    res_tac>>fs[]>>rfs[])
  >-
    (match_mp_tac EVERY_anub_suff>>rw[]>>every_case_tac>>
    imp_res_tac ALOOKUP_MEM>>fs[MEM_MAP,EXISTS_PROD,PULL_EXISTS]>>
    res_tac>>fs[]>>rfs[]>>
    fs[ALOOKUP_MEM_anub]>>
    metis_tac[])
  >>
    (fs[ALOOKUP_MEM_anub,EVERY_MEM,FORALL_PROD]>>
    imp_res_tac MEM_ALOOKUP>>fs[]>>
    res_tac>>fs[]>>every_case_tac>>fs[])
QED

val res = cml_auto_trans_pre "infertype_prog_pre" infertype_prog_def;

Theorem infertype_prog_pre_thm = Q.prove(`
  infertype_prog_pre x y`,
  fs [fetch "-" "infertype_prog_pre_def"]
  \\ match_mp_tac (CONJUNCT2 infer_d_pre_thm) \\ fs [])
  |> update_precondition;

val _ = ml_translatorLib.ml_prog_update (ml_progLib.close_module NONE);

val _ = (ml_translatorLib.clean_on_exit := true);
