(*
  Translation of the compiler passes from flatLang to BVL.
*)
Theory flat_to_bvl_cv[no_sig_docs]
Ancestors
  cv_std basis_cv source_cv backend backend_asm namespace_cv
  backend_types_cv
Libs
  preamble cv_transLib

val _ = cv_memLib.use_long_names := true;

Theorem list_mem[local,cv_inline] = listTheory.MEM;

(* flat_to_clos *)

val _ = cv_auto_trans_rec flat_to_closTheory.dest_pow2_def
  (WF_REL_TAC ‘measure cv_size’
   \\ rpt strip_tac
   \\ Cases_on ‘cv_n = cv$Num 0’
   \\ gvs [cvTheory.c2b_def]
   \\ Cases_on ‘cv_n’
   \\ gvs [cvTheory.cv_div_def]
   \\ intLib.ARITH_TAC);

val _ = cv_auto_trans flat_to_closTheory.compile_op_def

Definition flat_to_clos_compile_alt_def:
  (flat_to_clos_compile_alts m [] = []) /\
  (flat_to_clos_compile_alts m (x::xs) = flat_to_clos_compile_alt m x :: flat_to_clos_compile_alts m xs) /\
  (flat_to_clos_compile_alt m (flatLang$Raise t e) = (closLang$Raise t (flat_to_clos_compile_alt m (e)))) /\
  (flat_to_clos_compile_alt m (Lit t l) = (compile_lit t l)) /\
  (flat_to_clos_compile_alt m (Var_local t v) = (Var t (findi (SOME v) m))) /\
  (flat_to_clos_compile_alt m (Con t n es) =
     let tag = (case n of SOME (t,ty) => encode_ctor_tag t ty | _ => 0) in
       (SmartCons t tag (flat_to_clos_compile_alts m (REVERSE es)))) /\
  (flat_to_clos_compile_alt m (App t op es) =
     case dest_nop op es of
     | SOME e => flat_to_clos_compile_alt m e
     | NONE => (compile_op t op (flat_to_clos_compile_alts m (REVERSE es)))) /\
  (flat_to_clos_compile_alt m (Fun t v e) =
     (Fn t NONE NONE 1 (flat_to_clos_compile_alt (SOME v::m) (e)))) /\
  (flat_to_clos_compile_alt m (If t x1 x2 x3) =
     (If t (flat_to_clos_compile_alt m (x1))
           (flat_to_clos_compile_alt m (x2))
           (flat_to_clos_compile_alt m (x3)))) /\
  (flat_to_clos_compile_alt m (Let t vo e1 e2) =
     (Let t [flat_to_clos_compile_alt m (e1)] (flat_to_clos_compile_alt (vo::m) (e2)))) /\
  (flat_to_clos_compile_alt m (Mat t e pes) = (Op t (IntOp (Const 0)) [])) /\
  (flat_to_clos_compile_alt m (Handle t e pes) =
     case dest_pat pes of
     | SOME (v,h) => (Handle t (flat_to_clos_compile_alt m (e)) (flat_to_clos_compile_alt (SOME v::m) (h)))
     | _ => flat_to_clos_compile_alt m (e)) /\
  (flat_to_clos_compile_alt m (Letrec t funs e) =
     let new_m = MAP (\n. SOME (FST n)) funs ++ m in
       (Letrec (MAP (\n. join_strings t (FST n)) funs) NONE NONE
          (flat_to_clos_compile_lets_alt new_m funs)
          (flat_to_clos_compile_alt new_m (e)))) ∧
  (flat_to_clos_compile_alt m (flatLang$Tick t e) =
     closLang$Let t [flat_to_clos_compile_alt m e] (closLang$Tick t (Var t 0))) ∧
  (flat_to_clos_compile_alt m (flatLang$Join t xs rhs body) =
     closLang$Join t (LENGTH xs)
       (flat_to_clos_compile_alt (REVERSE (MAP SOME xs) ++ m) rhs)
       (flat_to_clos_compile_alt m body)) ∧
  (flat_to_clos_compile_alt m (flatLang$Exit t n es) =
     closLang$Exit t n (flat_to_clos_compile_alts m (REVERSE es))) ∧
  (flat_to_clos_compile_lets_alt m [] = []) /\
  (flat_to_clos_compile_lets_alt m ((f,v,x)::xs) = (1, flat_to_clos_compile_alt (SOME v :: m) x) :: flat_to_clos_compile_lets_alt m xs)
Termination
  WF_REL_TAC ‘measure $ λx.
             case x of
               INL (m, e) => list_size exp_size e
             | INR (INL (m,e)) => exp_size e
             | INR (INR (m,e)) => list_size (exp_size o SND o SND) e’ >>
  rw[list_size_pair_size_MAP_FST_SND] >>
  gvs[oneline flat_to_closTheory.dest_pat_def,AllCaseEqs(),
      oneline flat_to_closTheory.dest_nop_def,
      MAP_REVERSE,SUM_REVERSE,SUM_APPEND
     ]
End

val _ = cv_auto_trans flat_to_closTheory.dest_nop_def
val _ = cv_auto_trans flat_to_closTheory.dest_pat_def

val pre = cv_auto_trans_pre_rec "" flat_to_clos_compile_alt_def
  (wf_rel_tac ‘measure $ λx.
                           case x of
                             INL (m, e) => cv_size e
                           | INR (INL (m,e)) => cv_size e
                           | INR (INR (m,e)) => cv_size e’ >>
   cv_termination_tac
   >~ [‘cv_REVERSE’]
   >- (irule LESS_EQ_LESS_TRANS >>
       irule_at (Pos last) cv_REVERSE_size >>
       rw[])
   >~ [‘cv_REVERSE’]
   >- (irule LESS_EQ_LESS_TRANS >>
       irule_at (Pos last) cv_REVERSE_size >>
       rw[])
   >~ [‘cv_REVERSE’]
   >- (irule LESS_EQ_LESS_TRANS >>
       irule_at (Pos last) cv_REVERSE_size >>
       rw[]) >>
   gvs[fetch "-" "cv_flat_to_clos_dest_nop_def",
       fetch "-" "cv_flat_to_clos_dest_pat_def",
       AllCaseEqs()] >>
   simp[oneline cvTheory.cv_snd_def, oneline cvTheory.cv_fst_def] >>
   rpt(PURE_FULL_CASE_TAC >> gvs[]))

Theorem flat_to_clos_compile_alts_pre[cv_pre]:
  (∀m v. flat_to_clos_compile_alts_pre m v) ∧
  (∀m v. flat_to_clos_compile_alt_pre m v) ∧
  (∀m v. flat_to_clos_compile_lets_alt_pre m v)
Proof
  ho_match_mp_tac flat_to_clos_compile_alt_ind >>
  rw[] >> rw[Once pre]
QED

Theorem flat_to_clos_compile_alt_thm:
  (∀m xs. flat_to_clos_compile_alts m xs = compile m xs) ∧
  (∀m x. flat_to_clos_compile_alt m x = HD(compile m [x])) ∧
  (∀m xs. flat_to_clos_compile_lets_alt m xs =
         (MAP ( \ (f,v,x). (1, HD (compile (SOME v :: m) [x]))) xs))
Proof
  ho_match_mp_tac flat_to_clos_compile_alt_ind >>
  rw[flat_to_clos_compile_alt_def,flat_to_closTheory.compile_def]
  >- (Cases_on ‘xs’ >>
      gvs[flat_to_closTheory.compile_def,flat_to_closTheory.LENGTH_compile]) >>
  rpt(PURE_TOP_CASE_TAC >> gvs[])
QED

val _ = cv_trans $ GSYM $ cj 1 flat_to_clos_compile_alt_thm

val pre = cv_auto_trans_pre_rec "" closLangTheory.has_install_def
  (wf_rel_tac ‘measure $ λx. sum_CASE x cv_size cv_size’ >>
   cv_termination_tac >>
   irule LESS_EQ_LESS_TRANS >>
   irule_at (Pos last) cv_size_map_snd >>
   rw[oneline cvTheory.cv_snd_def] >>
   rpt(PURE_FULL_CASE_TAC >> gvs[]))

Theorem closLang_has_install_pre[cv_pre]:
  (∀v. closLang_has_install_pre v) ∧
  (∀v. closLang_has_install_list_pre v)
Proof
  ho_match_mp_tac closLangTheory.has_install_ind >>
  rw[] >> rw[Once pre]
QED

val _ = cv_auto_trans flat_to_closTheory.compile_prog_def

(* clos_mti *)

val _ = cv_trans (clos_mtiTheory.collect_args_def |> measure_args [2])

val _ = cv_trans (clos_mtiTheory.collect_apps_def |> measure_args [2])

Definition intro_multi_alt_def:
  (intro_multi_alt 0 max_app exp = (Var (SourceLoc 0 0 0 0) 0)) ∧
  (intro_multi_alt (SUC ck) max_app (closLang$Var t n) = (Var t n)) ∧
  (intro_multi_alt (SUC ck) max_app (If t e1 e2 e3) =
   (If t ((intro_multi_alt ck max_app (e1)))
         ((intro_multi_alt ck max_app (e2)))
         ((intro_multi_alt ck max_app (e3))))) ∧
  (intro_multi_alt (SUC ck) max_app (Let t es e) =
    (Let t (intro_multis_alt ck max_app es) ((intro_multi_alt ck max_app (e))))) ∧
  (intro_multi_alt (SUC ck) max_app (Raise t e) =
    (Raise t ((intro_multi_alt ck max_app (e))))) ∧
  (intro_multi_alt (SUC ck) max_app (Handle t e1 e2) =
    (Handle t ((intro_multi_alt ck max_app (e1))) ((intro_multi_alt ck max_app (e2))))) ∧
  (intro_multi_alt (SUC ck) max_app (Tick t e) =
    (Tick t ((intro_multi_alt ck max_app (e))))) ∧
  (intro_multi_alt (SUC ck) max_app (Call t ticks n es) =
    (Call t ticks n (intro_multis_alt ck max_app es))) ∧
  (intro_multi_alt (SUC ck) max_app (App t NONE e es) =
    let (es', e') = collect_apps max_app es e in
      (App t NONE ((intro_multi_alt ck max_app (e'))) (intro_multis_alt ck max_app es'))) ∧
  (intro_multi_alt (SUC ck) max_app (App t (SOME l) e es) =
    (App t (SOME l) ((intro_multi_alt ck max_app (e))) (intro_multis_alt ck max_app es))) ∧
  (intro_multi_alt (SUC ck) max_app (Fn t NONE NONE num_args e) =
    let (num_args', e') = collect_args max_app num_args e in
      (Fn t NONE NONE num_args' ((intro_multi_alt ck max_app (e'))))) ∧
  (intro_multi_alt (SUC ck) max_app (Fn t loc fvs num_args e) =
      (Fn t loc fvs num_args ((intro_multi_alt ck max_app (e))))) ∧
  (intro_multi_alt (SUC ck) max_app (Letrec t NONE NONE funs e) =
    (Letrec t NONE NONE (intro_multi_collect_alt ck max_app funs)
            ((intro_multi_alt ck max_app (e))))) ∧
  (intro_multi_alt (SUC ck) max_app (Letrec t (SOME loc) fvs funs e) =
     (Letrec t (SOME loc) fvs funs ((intro_multi_alt ck max_app (e))))) ∧
  (intro_multi_alt (SUC ck) max_app (Letrec t NONE (SOME fvs) funs e) =
     (Letrec t NONE (SOME fvs) funs ((intro_multi_alt ck max_app (e))))) ∧
  (intro_multi_alt (SUC ck) max_app (Op t op es) =
    (Op t op (intro_multis_alt ck max_app es))) ∧
  (intro_multi_alt (SUC ck) max_app (Join t n e1 e2) =
    (Join t n (intro_multi_alt ck max_app e1) (intro_multi_alt ck max_app e2))) ∧
  (intro_multi_alt (SUC ck) max_app (Exit t n es) =
    (Exit t n (intro_multis_alt ck max_app es))) ∧
  (intro_multis_alt 0 max_app _ = []) ∧
  (intro_multis_alt (SUC ck) max_app [] = []) ∧
  (intro_multis_alt (SUC ck) max_app (e1::es) =
    intro_multi_alt ck max_app e1 :: intro_multis_alt ck max_app es) ∧
  (intro_multi_collect_alt 0 max_app _ = []) ∧
  (intro_multi_collect_alt (SUC ck) max_app [] = []) ∧
  (intro_multi_collect_alt (SUC ck) max_app ((num_args,e)::fs) =
   let (num_args',e') = collect_args max_app num_args e in
     ((num_args', intro_multi_alt ck max_app e') :: intro_multi_collect_alt ck max_app fs))
Termination
  WF_REL_TAC `measure $ λx. case x of
                            | INL(n,_,_) => n
                            | INR(INL(n,_,_)) => n
                            | INR(INR(n,_,_)) => n`
End

Definition exp_size_alt_def:
  exp_size_alt (closLang$Var x y) = 1:num ∧
  exp_size_alt (If a b c d) = 1 + exp_size_alt b + exp_size_alt c + exp_size_alt d ∧
  exp_size_alt (Let a es e) = 1 + exp_size_alt e + exp_sizes_alt es ∧
  exp_size_alt (Handle a0 a1 a2) = 1 + exp_size_alt a1 + exp_size_alt a2 ∧
  exp_size_alt (Raise a0 a1) = 1 + exp_size_alt a1 ∧
  exp_size_alt (Tick a0 a1) = 1 + exp_size_alt a1 ∧
  exp_size_alt (Call a0 a1 a2 a3) = 1 + exp_sizes_alt a3 ∧
  exp_size_alt (App a0 a1 a2 a3) = 1 + exp_size_alt a2 + exp_sizes_alt a3 ∧
  exp_size_alt (Fn a0 a1 a2 a3 a4) = 1 + exp_size_alt a4 ∧
  exp_size_alt (Letrec a0 a1 a2 a3 a4) = 1 + exp_sizes_alt (MAP SND a3) + exp_size_alt a4 ∧
  exp_size_alt (Op a0 a1 a2) = 1 + exp_sizes_alt a2 ∧
  exp_size_alt (Join a0 a1 a2 a3) = 1 + exp_size_alt a2 + exp_size_alt a3 ∧
  exp_size_alt (Exit a0 a1 a2) = 1 + exp_sizes_alt a2 ∧
  exp_sizes_alt [] = 0 ∧
  exp_sizes_alt (x::xs) = 1 + exp_size_alt x + exp_sizes_alt xs
Termination
  WF_REL_TAC `measure $ λx. case x of
                              INL e => exp_size e
                            | INR es => list_size exp_size es` >>
  rw[list_size_pair_size_MAP_FST_SND]
End

val pre = cv_auto_trans_pre_rec "" exp_size_alt_def
  (WF_REL_TAC `measure $ λx. case x of
                              INL e => cv_size e
                            | INR es => cv_size es` >>
   cv_termination_tac >>
   irule LESS_EQ_LESS_TRANS >>
   irule_at (Pos last) cv_size_map_snd >>
   rw[oneline cvTheory.cv_snd_def] >>
   rpt(PURE_FULL_CASE_TAC >> gvs[]))

Theorem exp_size_alt_pre[cv_pre]:
  (∀v. exp_size_alt_pre v) ∧
  (∀v. exp_sizes_alt_pre v)
Proof
  ho_match_mp_tac exp_size_alt_ind >>
  rw[] >> rw[Once pre]
QED

Theorem exp_sizes_alt_cons:
  exp_sizes_alt (x::xs) = 1 + exp_size_alt x + exp_sizes_alt xs
Proof
  Cases_on ‘xs’ >> rw[exp_size_alt_def]
QED

Theorem exp_sizes_alt_append:
  ∀xs ys. exp_sizes_alt (xs ++ ys) = exp_sizes_alt xs + exp_sizes_alt ys
Proof
  Induct_on ‘xs’ >> rw[exp_sizes_alt_cons] >> rw[exp_size_alt_def]
QED

val pre = cv_auto_trans_pre "" intro_multi_alt_def

Theorem intro_multi_alt_pre[cv_pre]:
  (∀v0 max_app v. intro_multi_alt_pre v0 max_app v) ∧
  (∀v0 max_app v. intro_multis_alt_pre v0 max_app v) ∧
  (∀v0 max_app v. intro_multi_collect_alt_pre v0 max_app v)
Proof
  ho_match_mp_tac intro_multi_alt_ind >>
  rw[] >>
  rw[Once pre]
QED

Theorem exp_size_alt_pos[simp]:
  ∀e. exp_size_alt e = 0 ⇔ F
Proof
  Cases >> rw[exp_size_alt_def]
QED

Theorem exp_sizes_alt_pos[simp]:
  ∀es. exp_sizes_alt es = 0 ⇔ es = []
Proof
  Cases >> rw[exp_size_alt_def]
QED

Theorem collect_apps_size_alt:
  ∀max_app args e args' e'.
    collect_apps max_app args e = (args',e') ⇒
    exp_size_alt e' ≤ exp_size_alt e
Proof
  recInduct clos_mtiTheory.collect_apps_ind >>
  rw[exp_size_alt_def,clos_mtiTheory.collect_apps_def] >>
  gvs[exp_size_alt_def]
QED

Theorem collect_apps_sizes_alt:
  ∀max_app args e args' e'.
    collect_apps max_app args e = (args',e') ⇒
    exp_size_alt e' + exp_sizes_alt args' ≤ exp_size_alt e + exp_sizes_alt args
Proof
  recInduct clos_mtiTheory.collect_apps_ind >>
  rw[exp_size_alt_def,clos_mtiTheory.collect_apps_def] >>
  gvs[exp_size_alt_def,exp_sizes_alt_append]
QED

Theorem collect_args_size_alt:
  ∀max_app args e args' e'.
    collect_args max_app args e = (args',e') ⇒
    exp_size_alt e' ≤ exp_size_alt e
Proof
  recInduct clos_mtiTheory.collect_args_ind >>
  rw[exp_size_alt_def,clos_mtiTheory.collect_args_def] >>
  gvs[exp_size_alt_def]
QED

Theorem intro_multi_cons:
  ∀e es. intro_multi max_app (e::es) = HD(intro_multi max_app [e])::intro_multi max_app es
Proof
  Induct_on ‘es’ >> gvs[clos_mtiTheory.intro_multi_def,clos_mtiTheory.intro_multi_length]
QED

Theorem intro_multi_thm:
  (∀ck max_app e. exp_size_alt e ≤ ck ⇒ intro_multi_alt ck max_app e = HD(intro_multi max_app [e])) ∧
  (∀ck max_app es. exp_sizes_alt es ≤ ck ⇒ intro_multis_alt ck max_app es = intro_multi max_app es) ∧
  (∀ck max_app es. exp_sizes_alt(MAP SND es) ≤ ck ⇒ intro_multi_collect_alt ck max_app es =
                                           MAP (\(num_args, e).
                                                              let (num_args', e') = collect_args max_app num_args e in
                                                                (num_args', HD (intro_multi max_app [e'])))
                                               es)
Proof
  ho_match_mp_tac intro_multi_alt_ind >>
  rw[exp_size_alt_def,intro_multi_alt_def,clos_mtiTheory.intro_multi_def] >>
  rpt(pairarg_tac >> gvs[]) >>
  imp_res_tac collect_args_size_alt >>
  imp_res_tac collect_apps_sizes_alt >>
  gvs[] >>
  CONV_TAC $ RHS_CONV $ PURE_ONCE_REWRITE_CONV [intro_multi_cons] >>
  gvs[]
QED

Theorem intro_multi_alt_eq:
  intro_multi max_app es = intro_multis_alt (exp_sizes_alt es) max_app es
Proof
  irule $ GSYM $ cj 2 intro_multi_thm >>
  rw[]
QED

val _ = cv_trans intro_multi_alt_eq

val _ = cv_trans clos_mtiTheory.compile_def

(* clos_number *)

val pre = cv_trans_pre_rec "" clos_numberTheory.renumber_code_locs_def
  (wf_rel_tac ‘measure $ λx. sum_CASE x (cv_size o SND) (cv_size o SND)’ >>
   cv_termination_tac >>
   irule LESS_EQ_LESS_TRANS >>
   irule_at (Pos last) cv_size_map_snd >>
   rw[oneline cvTheory.cv_snd_def] >>
   rpt(PURE_FULL_CASE_TAC >> gvs[]))

Theorem clos_number_renumber_code_locs_list_pre[cv_pre]:
  (∀n v. clos_number_renumber_code_locs_list_pre n v) ∧
  (∀n v. clos_number_renumber_code_locs_pre n v)
Proof
  ho_match_mp_tac clos_numberTheory.renumber_code_locs_ind >>
  rw[] >> rw[Once pre]
QED

(* clos_known *)

Definition get_size_sc_aux_alt_def:
  (get_size_sc_aux_alt n (Var t v) = n - 1) /\
  (get_size_sc_aux_alt n (If t x1 x2 x3) =
     let n = n - 1 in if n = 0 then 0 else
     let n = get_size_sc_aux_alt n x1 in if n = 0 then 0 else
     let n = get_size_sc_aux_alt n x2 in if n = 0 then 0 else
       get_size_sc_aux_alt n x3) /\
  (get_size_sc_aux_alt n (Let t xs x2) =
     let n = n - 1 in if n = 0 then 0 else
     let n = get_size_sc_aux_alts n xs in if n = 0 then 0 else
       get_size_sc_aux_alt n x2) /\
  (get_size_sc_aux_alt n (Raise t x1) =
     let n = n - 1 in if n = 0 then 0 else
       get_size_sc_aux_alt n x1) /\
  (get_size_sc_aux_alt n (Handle t x1 x2) =
     let n = n - 1 in if n = 0 then 0 else
     let n = get_size_sc_aux_alt n x1 in if n = 0 then 0 else
       get_size_sc_aux_alt n x2) /\
  (get_size_sc_aux_alt n (Op t op xs) =
     let n = n - 1 in if n = 0 then 0 else
       get_size_sc_aux_alts n xs) /\
  (get_size_sc_aux_alt n (Tick t x) = get_size_sc_aux_alt n x) /\
  (get_size_sc_aux_alt n (Call t ticks dest xs) =
     let n = n - 1 in if n = 0 then 0 else
       get_size_sc_aux_alts n xs) /\
  (get_size_sc_aux_alt n (Fn t loc_opt ws_opt num_args x1) =
     let n = n - 1 in if n = 0 then 0 else
       get_size_sc_aux_alt n x1) /\
  (get_size_sc_aux_alt n (Letrec t loc_opt ws_opt fns x1) =
     let n = n - 1 in if n = 0 then 0 else
     let n = get_size_sc_aux_alts n (MAP SND fns) in if n = 0 then 0 else
       get_size_sc_aux_alt n x1) /\
  (get_size_sc_aux_alt n (App t loc_opt x1 xs) =
     let n = n - 1 in if n = 0 then 0 else
     let n = get_size_sc_aux_alt n x1 in if n = 0 then 0 else
       get_size_sc_aux_alts n xs) ∧
  (get_size_sc_aux_alt n (Join t k x1 x2) =
     let n = n - 1 in if n = 0 then 0 else
     let n = get_size_sc_aux_alt n x1 in if n = 0 then 0 else
       get_size_sc_aux_alt n x2) /\
  (get_size_sc_aux_alt n (Exit t k xs) =
     let n = n - 1 in if n = 0 then 0 else
       get_size_sc_aux_alts n xs) /\
  (get_size_sc_aux_alts n [] = n) /\
  (get_size_sc_aux_alts n (x::xs) =
     if n = 0n then n else
       let n = get_size_sc_aux_alt n x in if n = 0 then n else
         get_size_sc_aux_alts n xs)
Termination
  WF_REL_TAC `measure $ λx. sum_CASE x (exp_size o SND) (list_size exp_size o SND)`
  \\ rw[list_size_pair_size_MAP_FST_SND]
End

val pre = cv_auto_trans_pre_rec "" get_size_sc_aux_alt_def
  (WF_REL_TAC `measure $ λx. sum_CASE x (cv_size o SND) (cv_size o SND)` >>
   cv_termination_tac >>
   irule LESS_EQ_LESS_TRANS >>
   irule_at (Pos last) cv_size_map_snd >>
   rw[oneline cvTheory.cv_snd_def] >>
   rpt(PURE_FULL_CASE_TAC >> gvs[]))

Theorem get_size_sc_aux_alt_pre[cv_pre]:
  (∀n v. get_size_sc_aux_alt_pre n v) ∧
  (∀n v. get_size_sc_aux_alts_pre n v)
Proof
  ho_match_mp_tac get_size_sc_aux_alt_ind >>
  rw[] >> rw[Once pre]
QED

Theorem get_size_aux_sc_alt_thm:
  (∀n v. get_size_sc_aux_alt n v = get_size_sc_aux n [v]) ∧
  (∀n vs. get_size_sc_aux_alts n vs = get_size_sc_aux n vs)
Proof
  ho_match_mp_tac get_size_sc_aux_alt_ind >>
  rw[get_size_sc_aux_alt_def,clos_knownTheory.get_size_sc_aux_def] >>
  gvs[]
  >- gvs[clos_knownTheory.get_size_sc_aux_correct] >>
  Cases_on ‘vs’ >> gvs[clos_knownTheory.get_size_sc_aux_def]
QED

val _ = cv_trans $ GSYM $ cj 2 get_size_aux_sc_alt_thm

val _ = cv_trans clos_knownTheory.get_size_sc_def

Definition free_alt_def:
  (free_alt (closLang$Var t v) = ((closLang$Var t v), db_vars$Var v)) /\
  (free_alt (If t x1 x2 x3) =
     let (c1,l1) = free_alt (x1) in
     let (c2,l2) = free_alt (x2) in
     let (c3,l3) = free_alt (x3) in
       ((If t ( c1) ( c2) ( c3)),mk_Union l1 (mk_Union l2 l3))) /\
  (free_alt (Let t xs x2) =
     let (c1,l1) = free_alts xs in
     let (c2,l2) = free_alt (x2) in
       ((Let t c1 ( c2)),mk_Union l1 (Shift (LENGTH xs) l2))) /\
  (free_alt (Raise t x1) =
     let (c1,l1) = free_alt (x1) in
       ((Raise t ( c1)),l1)) /\
  (free_alt (Tick t x1) =
     let (c1,l1) = free_alt (x1) in
       ((Tick t ( c1)),l1)) /\
  (free_alt (Op t op xs) =
     let (c1,l1) = free_alts xs in
       ((Op t op c1),l1)) /\
  (free_alt (App t loc_opt x1 xs2) =
     let (c1,l1) = free_alt (x1) in
     let (c2,l2) = free_alts xs2 in
       ((App t loc_opt ( c1) c2),mk_Union l1 l2)) /\
  (free_alt (Fn t loc _ num_args x1) =
     let (c1,l1) = free_alt (x1) in
     let l2 = Shift num_args l1 in
       ((Fn t loc (SOME (vars_to_list l2)) num_args ( c1)),l2)) /\
  (free_alt (Letrec t loc _ fns x1) =
     let m = LENGTH fns in
     let res = free_let_alts m fns in
     let c1 = MAP FST res in
     let l1 = list_mk_Union (MAP SND res) in
     let (c2,l2) = free_alt (x1) in
       ((Letrec t loc (SOME (vars_to_list l1)) c1 ( c2)),
        mk_Union l1 (Shift (LENGTH fns) l2))) /\
  (free_alt (Handle t x1 x2) =
     let (c1,l1) = free_alt (x1) in
     let (c2,l2) = free_alt (x2) in
       ((Handle t ( c1) ( c2)),mk_Union l1 (Shift 1 l2))) /\
  (free_alt (Call t ticks dest xs) =
     let (c1,l1) = free_alts xs in
       ((Call t ticks dest c1),l1)) ∧
  (free_alt (Join t n x1 x2) =
     let (c1,l1) = free_alt x1 in
     let (c2,l2) = free_alt x2 in
       (Join t n c1 c2,mk_Union (Shift n l1) l2)) /\
  (free_alt (Exit t n xs) =
     let (c1,l1) = free_alts xs in
       (Exit t n c1,l1)) /\
  (free_alts [] = ([],Empty)) /\
  (free_alts ((x:closLang$exp)::xs) =
     let (c1,l1) = free_alt x in
     let (c2,l2) = free_alts xs in
       (c1::c2,mk_Union l1 l2)) ∧
  (free_let_alts m [] = []) /\
  (free_let_alts m ((n,x)::xs) =
   let (c,l) = free_alt (x)
   in
     ((n, c),Shift (n + m) l)::free_let_alts m xs)
Termination
  WF_REL_TAC `measure $ λa. case a of
                            | INL x => closLang$exp_size x
                            | INR(INL xs) => list_size exp_size xs
                            | INR(INR(_,xs)) => list_size exp_size (MAP SND xs)` >>
  rw[list_size_pair_size_MAP_FST_SND]
End

val pre = cv_auto_trans_pre "" (free_alt_def |> measure_args [0,0,1])

Theorem free_alt_pre[cv_pre]:
  (∀v. free_alt_pre v) ∧
  (∀v. free_alts_pre v) ∧
  (∀m v. free_let_alts_pre m v)
Proof
  ho_match_mp_tac free_alt_ind >>
  rw[] >> rw[Once pre]
QED

Theorem free_LENGTH_LEMMA[local]:
  !xs ys s1. free xs = (ys,s1) ⇒ LENGTH xs = LENGTH ys
Proof
  recInduct clos_knownTheory.free_ind \\ rpt strip_tac
  \\ gvs [clos_knownTheory.free_def,UNCURRY_eq_pair]
QED

Theorem free_alt_thm:
  (∀v. free_alt v = (λ(x,y). (HD x, y)) $ free [v]) ∧
  (∀v. free_alts v = free v) ∧
  (∀m v. free_let_alts m v =
         MAP (\(n,x). let (c,l) = free [x] in
                        ((n,HD c),Shift (n + m) l)) v)
Proof
  ho_match_mp_tac free_alt_ind >>
  rw[free_alt_def,clos_knownTheory.free_def] >>
  rpt(pairarg_tac >> gvs[]) >>
  imp_res_tac free_LENGTH_LEMMA >>
  gvs[LENGTH_EQ_1] >>
  rename1 ‘free (_::xx)’ >> Cases_on ‘xx’ >> gvs[] >>
  gvs[clos_knownTheory.free_def]
QED

val _ = cv_trans $ GSYM $ cj 2 free_alt_thm

val _ = cv_auto_trans clos_knownTheory.closed_def

Definition contains_closures_alt_def:
  (contains_closures_alt (closLang$Var t v) = F) /\
  (contains_closures_alt (If t x1 x2 x3) =
     if contains_closures_alt (x1) then T else
     if contains_closures_alt (x2) then T else
       contains_closures_alt (x3)) /\
  (contains_closures_alt (Let t xs x2) =
     if contains_closures_alts xs then T else
       contains_closures_alt (x2)) /\
  (contains_closures_alt (Raise t x1) = contains_closures_alt (x1)) /\
  (contains_closures_alt (Handle t x1 x2) =
     if contains_closures_alt (x1) then T else
       contains_closures_alt (x2)) /\
  (contains_closures_alt (Op t op xs) = contains_closures_alts xs) /\
  (contains_closures_alt (Tick t x) = contains_closures_alt (x)) /\
  (contains_closures_alt (Call t ticks dest xs) = contains_closures_alts xs) /\
  (contains_closures_alt (Fn t loc_opt ws_opt num_args x1) = T) /\
  (contains_closures_alt (Letrec t loc_opt ws_opt fns x1) = T) /\
  (contains_closures_alt (App t loc_opt x1 xs) =
     if contains_closures_alt (x1) then T else
       contains_closures_alts xs) ∧
  (contains_closures_alt (Join t n x1 x2) =
     if contains_closures_alt x1 then T else
       contains_closures_alt x2) /\
  (contains_closures_alt (Exit t n xs) = contains_closures_alts xs) /\
  (contains_closures_alts [] = F) /\
  (contains_closures_alts (x::xs) =
    if contains_closures_alt x then T else
      contains_closures_alts xs)
End

val pre = cv_auto_trans_pre "" contains_closures_alt_def

Theorem contains_closures_alt_pre[cv_pre]:
  (∀v. contains_closures_alt_pre v) ∧
  (∀v. contains_closures_alts_pre v)
Proof
  ho_match_mp_tac contains_closures_alt_ind >> rw[] >> rw[Once pre]
QED

Theorem contains_closures_cons:
  ∀v vs. contains_closures(v::vs) = (contains_closures [v] ∨ contains_closures vs)
Proof
  Induct_on ‘vs’ >>
  gvs[clos_knownTheory.contains_closures_def]
QED

Theorem contains_closures_alt_thm:
  (∀v. contains_closures_alt v = contains_closures [v]) ∧
  (∀v. contains_closures_alts v = contains_closures v)
Proof
  ho_match_mp_tac contains_closures_alt_ind >>
  rw[contains_closures_alt_def,clos_knownTheory.contains_closures_def] >>
  metis_tac[contains_closures_cons]
QED

val _ = cv_trans $ GSYM $ cj 2 contains_closures_alt_thm

Definition merge_alt_def:
  (merge_alt Impossible y = y) ∧
  (merge_alt x Impossible = x) ∧
  (merge_alt (Tuple tg1 xs) (Tuple tg2 ys) =
     if LENGTH xs = LENGTH ys ∧ tg1 = tg2 then Tuple tg1 (merge_alts xs ys)
     else Other) ∧
  (merge_alt (ClosNoInline m1 n1) (ClosNoInline m2 n2) =
     if m1 = m2 ∧ n1 = n2
       then ClosNoInline m1 n1 else Other) ∧
  (merge_alt (Clos m1 n1 e1 s1) (Clos m2 n2 e2 s2) =
     if m1 = m2 ∧ n1 = n2 /\ e1 = e2 /\ s1 = s2
       then Clos m1 n1 e1 s1 else Other) ∧
  (merge_alt (Int i) (Int j) = if i = j then Int i else Other) ∧
  (merge_alt _ _ = Other) ∧
  (merge_alts (x::xs) (y::ys) =
   merge_alt x y::merge_alts xs ys) ∧
  (merge_alts _ _ = [])
End

val pre = cv_auto_trans_pre "" merge_alt_def

Theorem merge_alt_pre[cv_pre]:
  (∀v0 v. merge_alt_pre v0 v) ∧
  (∀v0 v. merge_alts_pre v0 v)
Proof
  ho_match_mp_tac merge_alt_ind >>
  rw[] >> rw[Once pre]
QED

Theorem merge_alt_thm:
  (∀v0 v. merge_alt v0 v = merge v0 v) ∧
  (∀v0 v. merge_alts v0 v = MAP2 merge v0 v)
Proof
  ho_match_mp_tac merge_alt_ind >>
  rw[merge_alt_def,clos_knownTheory.merge_def]
QED

val _ = cv_trans $ GSYM $ cj 1 merge_alt_thm

val pre = cv_trans_pre "" clos_knownTheory.known_op_def

Theorem clos_known_known_op_pre[cv_pre]:
  ∀v as g. clos_known_known_op_pre v as g
Proof
  ho_match_mp_tac clos_knownTheory.known_op_ind >>
  rw[] >> rw[Once pre] >>
  intLib.COOPER_TAC
QED

val _ = cv_trans clos_knownTheory.clos_approx_def

val _ = cv_trans clos_knownTheory.clos_gen_noinline_def

val _ = cv_trans clos_knownTheory.isGlobal_def

val _ = cv_trans clos_knownTheory.gO_destApx_def

val _ = cv_trans backend_commonTheory.mk_cons_def;
val _ = cv_trans clos_knownTheory.mk_Ticks_def

Definition pure_alt_def:
  (pure_alt (Var _ _) ⇔ T)
    ∧
  (pure_alt (If _ e1 e2 e3) ⇔ pure_alt e1 ∧ pure_alt e2 ∧ pure_alt e3)
    ∧
  (pure_alt (Let _ es e2) ⇔ pure_alts es ∧ pure_alt e2)
    ∧
  (pure_alt (Raise _ _) ⇔ F)
    ∧
  (pure_alt (Handle _ e1 e2) ⇔ pure_alt e1)
    ∧
  (pure_alt (Tick _ _) ⇔ F)
    ∧
  (pure_alt (Call _ _ _ _) ⇔ F)
    ∧
  (pure_alt (App _ _ _ _) ⇔ F)
    ∧
  (pure_alt (Fn _ _ _ _ _) ⇔ T)
    ∧
  (pure_alt (Letrec _ _ _ _ x) ⇔ pure_alt x)
    ∧
  (pure_alt (Op _ opn es) ⇔ pure_alts es ∧ pure_op opn)
    ∧
  (pure_alt (Join _ _ _ _) ⇔ F)
    ∧
  (pure_alt (Exit _ _ _) ⇔ F)
    ∧
  (pure_alts [] = T)
    ∧
  (pure_alts (x::xs) ⇔ pure_alt x ∧ pure_alts xs)
End

val pre = cv_auto_trans_pre "" pure_alt_def

Theorem pure_alt_pre[cv_pre]:
  (∀v. pure_alt_pre v) ∧
  (∀v. pure_alts_pre v)
Proof
  ho_match_mp_tac pure_alt_ind >>
  rw[] >> rw[Once pre]
QED

Theorem pure_alt_thm:
  (∀v. pure_alt v = pure v) ∧
  (∀v. pure_alts v = EVERY pure v)
Proof
  ho_match_mp_tac pure_alt_ind >> rw[pure_alt_def,closLangTheory.pure_def] >>
  metis_tac[]
QED

val _ = cv_trans $ GSYM $ cj 1 pure_alt_thm

Definition decide_inline_alt_def:
  decide_inline_alt c fapx app_lopt app_arity =
    case fapx of
      | ClosNoInline loc arity =>
          if app_lopt = NONE /\ app_arity = arity
            then inlD_Annotate loc
            else inlD_Nothing
      | Clos loc arity body body_size =>
          if app_lopt = NONE /\ app_arity = arity then
            (if body_size < c * (1 + app_arity) /\
                ~contains_closures [body] /\
                closed (Fn «» NONE NONE app_arity body)
                (* Consider moving these checks to the point where Clos approximations
                   are created, and bake them into the val_approx_val relation. *)
               then inlD_LetInline body
               else inlD_Annotate loc)
          else inlD_Nothing
      | _ => inlD_Nothing
End

val _ = cv_auto_trans decide_inline_alt_def

Theorem decide_inline_alt_thm:
  decide_inline c fapx app_lopt app_arity = decide_inline_alt c.inline_factor fapx app_lopt app_arity
Proof
  rw[clos_knownTheory.decide_inline_def,decide_inline_alt_def]
QED

Theorem decide_inline_alt_LetInline:
   !c fapx lopt arity body.
     decide_inline_alt c fapx lopt arity = inlD_LetInline body ==> 0 < c
Proof
  rpt strip_tac
  \\ Cases_on `fapx` \\ fs [decide_inline_alt_def, bool_case_eq]
  \\ spose_not_then assume_tac \\ fs []
QED

Definition known_alt_def:
  (known_alt inl_factor inl_max (Var t v) vs g =
     (((Var t v,any_el v vs Other)),g)) /\
  (known_alt inl_factor inl_max (If t x1 x2 x3) vs g =
     let (ea1,g) = known_alt inl_factor inl_max (x1) vs g in
     let (ea2,g) = known_alt inl_factor inl_max (x2) vs g in
     let (ea3,g) = known_alt inl_factor inl_max (x3) vs g in
     let (e1,a1) = ea1 in
     let (e2,a2) = ea2 in
     let (e3,a3) = ea3 in
       (((If t e1 e2 e3), merge a2 a3),g)) /\
  (known_alt inl_factor inl_max (Let t xs x2) vs g =
     let (ea1,g) = known_alts inl_factor inl_max xs vs g in
     let (ea2,g) = known_alt inl_factor inl_max (x2) (MAP SND ea1 ++ vs) g in
     let (e2,a2) = ea2 in
       (((Let t (MAP FST ea1) e2, a2)),g)) /\
  (known_alt inl_factor inl_max (Raise t x1) vs g =
     let (ea1,g) = known_alt inl_factor inl_max (x1) vs g in
     let (e1,a1) = ea1 in
       (((Raise t e1,Impossible)),g)) /\
  (known_alt inl_factor inl_max (Tick t x1) vs g =
     let (ea1,g) = known_alt inl_factor inl_max (x1) vs g in
     let (e1,a1) = ea1 in
       (((Tick t e1,a1)),g)) /\
  (known_alt inl_factor inl_max (Handle t x1 x2) vs g =
     let (ea1,g) = known_alt inl_factor inl_max (x1) vs g in
     let (ea2,g) = known_alt inl_factor inl_max (x2) (Other::vs) g in
     let (e1,a1) = ea1 in
     let (e2,a2) = ea2 in
       (((Handle t e1 e2,merge a1 a2)),g)) /\
  (known_alt inl_factor inl_max (Call t ticks dest xs) vs g =
     let (ea1,g) = known_alts inl_factor inl_max xs vs g in
       (((Call t ticks dest (MAP FST ea1),Other)),g)) /\
  (known_alt inl_factor inl_max (Op t op xs) vs g =
     let (ea1,g) = known_alts inl_factor inl_max xs vs g in
     let (a,g) = known_op op (REVERSE (MAP SND ea1)) g in
     let e =
         (if isGlobal op then
           case gO_destApx a of
             | gO_None => SmartOp t op (MAP FST ea1)
             | gO_Int i => Op t (IntOp (Const i)) (MAP FST ea1)
             | gO_NullTuple tag => Op t (BlockOp (Cons tag)) (MAP FST ea1)
          else SmartOp t op (MAP FST ea1))
     in
       (((e,a)),g)) /\
  (known_alt inl_factor inl_max (App t loc_opt x xs) vs g =
     let (ea2,g) = known_alts inl_factor inl_max xs vs g in
     let (ea1,g) = known_alt inl_factor inl_max (x) vs g in
     let (e1,a1) = ea1
     in
       case decide_inline_alt inl_factor a1 loc_opt (LENGTH xs) of
         | inlD_Nothing => (((App t loc_opt e1 (MAP FST ea2), Other)), g)
         | inlD_Annotate new_loc => (((App t (SOME new_loc) e1 (MAP FST ea2), Other)), g)
         | inlD_LetInline body =>
             let (eabody,_) = known_alt (inl_factor DIV 2) inl_max (body) (MAP SND ea2) g in
             let (ebody, abody) = eabody in
               if pure x then
                 (* We don't have to evaluate x *)
                 (((Let (t§0) (MAP FST ea2)
                              (mk_Ticks t 1 (LENGTH xs) ebody), abody)), g)
               else
                 (* We need to evaluate x for its side-effects,
                    but we must do so after evaluating the args. *)
                 (((Let (t§0) (SNOC e1 (MAP FST ea2))
                              (mk_Ticks t 1 (LENGTH xs) ebody), abody)), g)) /\
  (known_alt inl_factor inl_max (Fn t loc_opt ws_opt num_args x1) vs g =
     let (ea1,g) = known_alt inl_factor inl_max (x1) (REPLICATE num_args Other ++ vs) g in
     let (body,a1) = ea1 in
       (((Fn t loc_opt NONE num_args body,
          case loc_opt of
            | SOME loc => clos_approx inl_max loc num_args x1
            | NONE => Other)), g)) /\
  (known_alt inl_factor inl_max (Letrec t loc_opt _ fns x1) vs g =
     let clos = case loc_opt of
                   NONE => REPLICATE (LENGTH fns) Other
                |  SOME loc => clos_gen_noinline loc 0 fns in
     (* The following ignores SetGlobal within fns, but it shouldn't
        appear there, and missing it just means this opt will do less. *)
     let new_fns = known_let_alts clos vs inl_factor inl_max g fns in
     let (ea1,g) = known_alt inl_factor inl_max (x1) (clos ++ vs) g in
     let (e1,a1) = ea1 in
       (((Letrec t loc_opt NONE new_fns e1,a1)),g)) ∧
  (known_alt inl_factor inl_max (Join t n x1 x2) vs g =
     let (ea2,g) = known_alt inl_factor inl_max x2 vs g in
     let (ea1,g) = known_alt inl_factor inl_max x1
                     (REPLICATE n Other ++ vs) g in
     let (e1,a1) = ea1 in
     let (e2,a2) = ea2 in
       ((Join t n e1 e2,merge a2 a1),g)) /\
  (known_alt inl_factor inl_max (Exit t n xs) vs g =
     let (ea1,g) = known_alts inl_factor inl_max xs vs g in
       ((Exit t n (MAP FST ea1),Impossible),g)) /\
  (known_alts inl_factor inl_max [] vs (g:val_approx spt) = ([],g)) /\
  (known_alts inl_factor inl_max ((x:closLang$exp)::xs) vs g =
     let (eas1,g) = known_alt inl_factor inl_max (x) vs g in
     let (eas2,g) = known_alts inl_factor inl_max (xs) vs g in
       (eas1::eas2,g)) ∧
  (known_let_alts _ _ _ _ _ [] = []) ∧
  (known_let_alts clos vs inl_factor inl_max g ((num_args,x)::xs) =
   let
     new_vs = REPLICATE num_args Other ++ clos ++ vs;
     res = known_alt inl_factor inl_max x new_vs g
   in
     (num_args,FST (FST res))::known_let_alts clos vs inl_factor inl_max g xs)
Termination
  wf_rel_tac `inv_image (measure I LEX measure I)
                        (λx. case x of
                               INL (c,_,x,vs,g) => (c, closLang$exp_size x)
                             | INR(INL (c,_,xs,vs,g)) => (c, list_size closLang$exp_size xs)
                             | INR(INR (clos,vs,c,_,g,xs)) => (c, list_size (pair_size (λx. x) exp_size) xs))`
  \\ rw[clos_knownTheory.dec_inline_factor_def]
  \\ imp_res_tac decide_inline_alt_LetInline \\ fs []
End

val _ = cv_trans clos_opTheory.const_exp_def;

val pre = cv_auto_trans_pre_rec "" clos_opTheory.lift_exps_def
  (fn x =>
     (wf_rel_tac ‘measure $ λx. cv_size(FST x)’ >>
      cv_termination_tac >>
      gvs[fetch "-" "cv_dest_Op_dest_Cons_def",AllCaseEqs(),
          cvTheory.c2b_def,cvTheory.cv_lt_def0,
          cvTheory.b2c_if,
          oneline cvTheory.cv_ispair_def,
          fetch "-" "cv_clos_op_dest_Cons_def"
         ] >>
      gvs[oneline cvTheory.cv_fst_def,
          oneline cvTheory.cv_snd_def,
          AllCaseEqs()])
     x)

Theorem clos_op_lift_exps_pre[cv_pre]:
  ∀v n binds. clos_op_lift_exps_pre v n binds
Proof
  ho_match_mp_tac clos_opTheory.lift_exps_ind >>
  rw[] >> rw[Once pre]
QED

Definition eq_pure_list_alt:
  eq_pure_list_alt (SUC ck) [(x,y)] =
   (case eq_direct x y of
    | SOME z => List [z]
    | NONE =>
      case dest_Op clos_op$dest_Cons x, dest_Op clos_op$dest_Cons y of
      | (NONE, NONE) => List [Op None (BlockOp Equal) [x;y]]
      | (SOME (t1,xs), SOME (t2,ys)) =>
           if t1 ≠ t2 ∨ LENGTH xs ≠ LENGTH ys then List [MakeBool F]
           else eq_pure_list_alt ck (ZIP (REVERSE xs, REVERSE ys))
      | (SOME (t1,xs), NONE) =>
           Append (List [Op None (BlockOp (TagLenEq t1 (LENGTH xs))) [y]])
                  (eq_pure_list_alt ck (MAPi (λi x. (x, Op None (BlockOp (ElemAt i)) [y])) (REVERSE xs)))
      | (NONE, SOME (t1,ys)) => eq_pure_list_alt ck [(y,x)]) ∧
  eq_pure_list_alt (SUC ck) (xy::xys) = Append (eq_pure_list_alt ck [xy]) (eq_pure_list_alt ck xys) ∧
  eq_pure_list_alt _ _ = Nil
End

val _ = cv_auto_trans_pre "" eq_pure_list_alt

Theorem eq_pure_list_alt_pre[cv_pre]:
  ∀v0 v. eq_pure_list_alt_pre v0 v
Proof
  ho_match_mp_tac eq_pure_list_alt_ind >> rw[] >>
  rw[Once $ fetch "-" "eq_pure_list_alt_pre_cases"] >>
  rw[] >>
  gvs[cv_stdTheory.MAPi_eq_list_mapi]
QED

Theorem SUM_MAP_const[local] =
  SUM_MAP_PLUS
        |> CONV_RULE SWAP_FORALL_CONV
        |> Q.SPEC ‘K x’
        |> SIMP_RULE std_ss [MAP_K_REPLICATE,SUM_REPLICATE];

Theorem eq_pure_list_alt_thm:
  ∀ck xs. SUM (MAP (λ(x,y). 1 + cons_measure x + cons_measure y +
                             if cons_measure x < cons_measure y then 1 else 0) xs) ≤ ck ⇒ eq_pure_list_alt ck xs = eq_pure_list xs
Proof
  recInduct eq_pure_list_alt_ind >> rpt strip_tac >>
  gvs[] >>
  rw[eq_pure_list_alt,Once clos_opTheory.eq_pure_list_def] >>
  rpt(IF_CASES_TAC ORELSE PURE_FULL_CASE_TAC >> gvs[GSYM cv_stdTheory.MAPi_eq_list_mapi]) >>
  imp_res_tac clos_opTheory.cons_measure_lemma >>
  gvs[UNCURRY_eq_pair] >>
  rpt(pairarg_tac >> gvs[])
  >- (first_x_assum irule >>
      gvs[o_DEF] >>
      gvs[clos_opTheory.cons_measure_lemma,MAP_REVERSE,SUM_REVERSE,SUM_MAP_const])
  >- (first_x_assum irule >>
      gvs[GSYM REVERSE_ZIP,MAP_REVERSE,SUM_REVERSE] >>
      rename1 ‘ZIP (xs, ys)’ >>
      qmatch_goalsub_abbrev_tac ‘MAP f _’ >>
      irule LESS_EQ_TRANS >>
      Q.SUBGOAL_THEN
        ‘SUM (MAP f (ZIP (xs, ys)))
         ≤ SUM(MAP (λx. cons_measure x + 1) xs) + SUM(MAP (λx. cons_measure x + 1) ys)’
        $ irule_at $ Pos hd >>
      unabbrev_all_tac
      >- (qpat_x_assum ‘LENGTH _ = LENGTH _’ mp_tac >>
          rpt $ pop_assum kall_tac >>
          MAP_EVERY qid_spec_tac [‘ys’,‘xs’] >>
          Induct >>
          Cases_on ‘ys’ >>
          rw[] >>
          first_x_assum drule >>
          gvs[]) >>
      gvs[SUM_MAP_const])
  >- (first_x_assum irule >>
      gvs[GSYM REVERSE_ZIP,MAP_REVERSE,SUM_REVERSE] >>
      rename1 ‘ZIP (xs, ys)’ >>
      qmatch_goalsub_abbrev_tac ‘MAP f _’ >>
      irule LESS_EQ_TRANS >>
      Q.SUBGOAL_THEN
        ‘SUM (MAP f (ZIP (xs, ys)))
         ≤ SUM(MAP (λx. cons_measure x + 1) xs) + SUM(MAP (λx. cons_measure x + 1) ys)’
        $ irule_at $ Pos hd >>
      unabbrev_all_tac
      >- (qpat_x_assum ‘LENGTH _ = LENGTH _’ mp_tac >>
          rpt $ pop_assum kall_tac >>
          MAP_EVERY qid_spec_tac [‘ys’,‘xs’] >>
          Induct >>
          Cases_on ‘ys’ >>
          rw[] >>
          first_x_assum drule >>
          gvs[]) >>
      gvs[SUM_MAP_const])
QED

Theorem eq_pure_list_alt_eq:
  ∀xs. eq_pure_list xs = eq_pure_list_alt
                         (SUM (MAP (λ(x,y). 1 + cons_measure x + cons_measure y +
                                            if cons_measure x < cons_measure y then 1 else 0) xs)) xs
Proof
  strip_tac >> irule $ GSYM eq_pure_list_alt_thm >> rw[]
QED

Definition cons_measure_alt_def:
  cons_measure_alt x =
  (case dest_Op clos_op$dest_Cons x of
   | NONE => 0
   | SOME (_,xs) => cons_measures_alt xs + LENGTH xs + 1) ∧
  cons_measures_alt [] = 0 ∧
  cons_measures_alt (x::xs) = cons_measure_alt x + cons_measures_alt xs
Termination
  WF_REL_TAC ‘measure $ λx. sum_CASE x exp_size (list_size exp_size)’ >>
  gvs[oneline clos_opTheory.dest_Op_def,AllCaseEqs(),PULL_EXISTS,
      oneline clos_opTheory.dest_Cons_def]
End

val pre = cv_trans_pre_rec "" cons_measure_alt_def
  (wf_rel_tac ‘measure $ λx. sum_CASE x cv_size cv_size’ >>
   cv_termination_tac >>
   gvs[fetch "-" "cv_dest_Op_dest_Cons_def",AllCaseEqs(),
       cvTheory.c2b_def,cvTheory.cv_lt_def0,
       cvTheory.b2c_if,
       oneline cvTheory.cv_ispair_def,
       fetch "-" "cv_clos_op_dest_Cons_def"
      ] >>
   gvs[oneline cvTheory.cv_fst_def,
       oneline cvTheory.cv_snd_def,
       AllCaseEqs()])

Theorem cons_measure_alt_pre[cv_pre]:
  (∀x. cons_measure_alt_pre x) ∧
  (∀v. cons_measures_alt_pre v)
Proof
  ho_match_mp_tac cons_measure_alt_ind >>
  rw[] >> rw[Once pre]
QED

Theorem cons_measure_pmatch_elim[local] = clos_opTheory.cons_measure_def
                                        |> CONV_RULE $ QUANT_CONV $ RHS_CONV $ patternMatchesLib.PMATCH_ELIM_CONV;

Theorem cons_measure_alt_thm:
  (∀x. cons_measure_alt x = cons_measure x) ∧
  (∀v. cons_measures_alt v = SUM(MAP cons_measure v))
Proof
  ho_match_mp_tac cons_measure_alt_ind >> rw[]
  >- (PURE_ONCE_REWRITE_TAC [cons_measure_pmatch_elim, cons_measure_alt_def] >>
      gvs[oneline clos_opTheory.dest_Op_def] >>
      rpt(PURE_TOP_CASE_TAC >> gvs[]) >>
      gvs[AllCaseEqs()] >> metis_tac[]) >>
  gvs[cons_measure_alt_def]
QED

val _ = cv_auto_trans $ GSYM $ cj 1 cons_measure_alt_thm

val _ = cv_auto_trans (eq_pure_list_alt_eq |> PURE_REWRITE_RULE  [GSYM cons_measure_alt_thm])

val _ = cv_auto_trans clos_opTheory.int_op_def;

Theorem cv_mul_zero:
  cv_mul (cv$Num 0) x = cv$Num 0
Proof
  Cases_on ‘x’ \\ gvs []
QED

Theorem cv_lt_zero:
  cv_lt x (cv$Num 0) = cv$Num 0
Proof
  Cases_on ‘x’ \\ gvs []
QED

Theorem cv_lt_eq_SUC[local]:
  cv_lt x y = cv$Num(SUC k) ⇔
  k = 0 ∧ ∃n m. x = cv$Num n ∧ y = cv$Num m ∧ n < m
Proof
  Cases_on ‘x’ >> gvs[cvTheory.cv_lt_def0] >>
  PURE_TOP_CASE_TAC >> gvs[oneline cvTheory.b2c_def] >>
  rw[]
QED

(* why doesn't online cvTheory.cv_mul_def achieve this?*)
Theorem cv_mul_oneline:
  cv_mul x y =
  case (x,y) of
    (cv$Num m, cv$Num n) => cv$Num(m*n)
  | _ => cv$Num 0
Proof
  Cases_on ‘x’ >> Cases_on ‘y’ >> gvs[]
QED

Theorem cv_add_oneline:
  cv_add x y =
  case (x,y) of
    (cv$Num m, cv$Num n) => cv$Num(m+n)
  | (cv$Num m, _) => cv$Num m
  | (_, cv$Num n) => cv$Num n
  | _ => cv$Num 0
Proof
  Cases_on ‘x’ >> Cases_on ‘y’ >> gvs[]
QED

val pre = cv_auto_trans_pre_rec "" known_alt_def
  (wf_rel_tac `inv_image (measure I LEX measure I)
              (λx. case x of
                     INL (c,_,x,vs,g) => (cv_size c, cv_size x)
                   | INR(INL (c,_,xs,vs,g)) => (cv_size c, cv_size xs)
                   | INR(INR (clos,vs,c,_,g,xs)) => (cv_size c, cv_size xs))` >>
   cv_termination_tac >>
   gvs[cvTheory.c2b_def,oneline cvTheory.cv_ispair_def,AllCaseEqs(),
       fetch "-" "cv_decide_inline_alt_def",
       cvTheory.cv_eq_def,
       cvTheory.cv_lt_def0,
       oneline cvTheory.b2c_def
      ] >>
   simp[oneline cvTheory.cv_snd_def, oneline cvTheory.cv_fst_def] >>
   rpt(PURE_FULL_CASE_TAC >> gvs[]) >>
   gvs[cv_mul_zero, cv_lt_zero,cv_lt_eq_SUC] >>
   gvs[cv_mul_oneline,AllCaseEqs(),cv_add_oneline]
   >- intLib.COOPER_TAC >>
   rename1 ‘m DIV 2’ >>
   ‘m ≠ 0’ by(strip_tac >> gvs[]) >>
   gvs[])

Theorem known_alt_pre[cv_pre]:
  (∀inl_factor inl_max v vs g. known_alt_pre inl_factor inl_max v vs g) ∧
  (∀inl_factor inl_max v vs g. known_alts_pre inl_factor inl_max v vs g) ∧
  (∀v1 v2 v3 v4 v5 v. known_let_alts_pre v1 v2 v3 v4 v5 v)
Proof
  ho_match_mp_tac known_alt_ind >> rw[] >> rw[Once pre]
QED

Theorem known_alt_thm:
  (∀inf inm v vs g c.
    inf = c.inline_factor ∧ inm = c.inline_max_body_size ⇒
    known_alt c.inline_factor c.inline_max_body_size v vs g =
    (λ(x,y). (HD x, y)) (known c [v] vs g)) ∧
  (∀inf inm v vs g c.
    inf = c.inline_factor ∧ inm = c.inline_max_body_size ⇒
    known_alts c.inline_factor c.inline_max_body_size v vs g =
    known c v vs g) ∧
  (∀clos vs inf inm g fns c.
    inf = c.inline_factor ∧ inm = c.inline_max_body_size ⇒
    known_let_alts clos vs c.inline_factor c.inline_max_body_size g fns =
    MAP (λ(num_args,x).
           let new_vs = REPLICATE num_args Other ++ clos ++ vs in
             let res = known c [x] new_vs g in
               (num_args,FST (HD (FST res)))) fns)
Proof
  ho_match_mp_tac known_alt_ind >>
  rw[known_alt_def,clos_knownTheory.known_def] >>
  rpt(pairarg_tac ORELSE IF_CASES_TAC  ORELSE PURE_FULL_CASE_TAC >> gvs[decide_inline_alt_thm])
  >- (imp_res_tac clos_knownTheory.known_sing_EQ_E >> gvs[] >>
      gvs[UNCURRY_eq_pair,PULL_EXISTS,PULL_FORALL] >>
      gvs[clos_knownTheory.dec_inline_factor_def] >>
      rpt $ first_x_assum $ qspec_then ‘c with inline_factor := c.inline_factor DIV 2’ strip_assume_tac >> gvs[])
  >- (imp_res_tac clos_knownTheory.known_sing_EQ_E >> gvs[] >>
      gvs[UNCURRY_eq_pair,PULL_EXISTS,PULL_FORALL] >>
      gvs[clos_knownTheory.dec_inline_factor_def] >>
      rpt $ first_x_assum $ qspec_then ‘c with inline_factor := c.inline_factor DIV 2’ strip_assume_tac >> gvs[])
  >- (imp_res_tac clos_knownTheory.known_sing_EQ_E >> gvs[] >>
      gvs[UNCURRY_eq_pair,PULL_EXISTS,PULL_FORALL] >>
      gvs[clos_knownTheory.dec_inline_factor_def] >>
      imp_res_tac clos_knownTheory.known_LENGTH_EQ_E >>
      rename1 ‘known _ (_::vvs)’ >>
      Cases_on ‘vvs’ >>
      gvs[clos_knownTheory.known_def])
QED

val _ = cv_auto_trans $
  resolve_then.gen_resolve_then Any EQ_REFL (cj 2 known_alt_thm)
  (fn thm => resolve_then.gen_resolve_then Any EQ_REFL thm GSYM)

val pre = cv_auto_trans_pre "" (clos_fvsTheory.remove_fvs_sing_def |> measure_args [1,1,2])

Theorem clos_fvs_remove_fvs_sing_pre[cv_pre]:
  (∀fvs v. clos_fvs_remove_fvs_sing_pre fvs v) ∧
  (∀fvs v. clos_fvs_remove_fvs_list_pre fvs v) ∧
  (∀m fvs v. clos_fvs_remove_fvs_let_pre m fvs v)
Proof
  ho_match_mp_tac clos_fvsTheory.remove_fvs_sing_ind >> rw[] >> rw[Once pre]
QED

val _ = cv_trans $ cj 2 clos_fvsTheory.remove_fvs_sing_eq

val _ = cv_auto_trans clos_fvsTheory.compile_def

val pre = cv_auto_trans_pre "" clos_ticksTheory.remove_ticks_sing_def

Theorem clos_ticks_remove_ticks_sing_pre[cv_pre]:
  (∀v. clos_ticks_remove_ticks_sing_pre v) ∧
  (∀v. clos_ticks_remove_ticks_list_pre v) ∧
  (∀v. clos_ticks_remove_ticks_let_pre v)
Proof
  ho_match_mp_tac clos_ticksTheory.remove_ticks_sing_ind >> rw[] >> rw[Once pre]
QED

val _ = cv_trans $ cj 2 clos_ticksTheory.remove_ticks_sing_eq

val pre = cv_auto_trans_pre "" clos_letopTheory.let_op_sing_def

Theorem clos_letop_let_op_sing_pre[cv_pre]:
  (∀v. clos_letop_let_op_sing_pre v) ∧
  (∀v. clos_letop_let_op_list_pre v) ∧
  (∀v. clos_letop_let_op_let_pre v)
Proof
  ho_match_mp_tac clos_letopTheory.let_op_sing_ind >>
  rw[] >> rw[Once pre]
QED

val _ = cv_trans $ cj 2 clos_letopTheory.let_op_sing_eq

val _ = cv_trans clos_knownTheory.compile_def

(* clos_call *)

(* TODO: free_def is duplicated between clos_known and clos_call; it
   should probably be moved to a common ancestor theory *)
Theorem free_eq_free:
  ∀xs. clos_known$free xs = clos_call$free xs
Proof
  recInduct clos_knownTheory.free_ind >>
  rw[clos_knownTheory.free_def,clos_callTheory.free_def] >>
  rpt(pairarg_tac >> gvs[]) >>
  rpt conj_tac
  >- (ntac 2 AP_TERM_TAC >>
      rw[MAP_MAP_o] >>
      rw[MAP_EQ_f] >>
      rpt(pairarg_tac >> gvs[]) >>
      res_tac >> gvs[])
  >- (rw[MAP_MAP_o] >>
      rw[MAP_EQ_f] >>
      rpt(pairarg_tac >> gvs[]) >>
      res_tac >> gvs[])
  >- (AP_THM_TAC >>
      ntac 2 AP_TERM_TAC >>
      rw[MAP_MAP_o] >>
      rw[MAP_EQ_f] >>
      rpt(pairarg_tac >> gvs[]) >>
      res_tac >> gvs[])
QED

val _ = cv_trans $ GSYM free_eq_free

val pre = cv_auto_trans_pre_rec "" (clos_callTheory.calls_sing_def |> PURE_REWRITE_RULE [LIST_REL_EVERY_ZIP])
  (wf_rel_tac `measure $ λx. case x of INL (e,_) => cv_size e
                                    | INR (es,_) => cv_size es` >>
   cv_termination_tac >>
   irule LESS_EQ_LESS_TRANS >>
   irule_at (Pos last) cv_size_map_snd >>
   rw[oneline cvTheory.cv_snd_def] >>
   rpt(PURE_FULL_CASE_TAC >> gvs[]))

Theorem clos_call_calls_sing_pre[cv_pre]:
  (∀v g. clos_call_calls_sing_pre v g) ∧
  (∀v g. clos_call_calls_sing_list_pre v g)
Proof
  ho_match_mp_tac clos_callTheory.calls_sing_ind >>
  rw[] >> rw[Once pre] >> gvs[]
  >- (first_x_assum match_mp_tac >>
      gvs[LIST_REL_EVERY_ZIP] >>
      gvs[EVERY_MEM] >>
      rw[] >>
      res_tac >>
      rpt(pairarg_tac >> fs[])) >>
  first_x_assum match_mp_tac >>
  gvs[LIST_REL_EVERY_ZIP] >>
  rw[] >> res_tac >>
  fs[EXISTS_MEM] >>
  first_x_assum $ irule_at $ Pos hd >>
  rpt(pairarg_tac >> fs[])
QED

val _ = cv_trans $ cj 2 clos_callTheory.calls_sing_eq

val _ = cv_trans clos_callTheory.compile_def

(* clos_annotate *)

val pre = cv_auto_trans_pre "" (clos_annotateTheory.shift_sing_def |> measure_args [0,0,3]);
Theorem clos_annotate_shift_sing_pre[cv_pre]:
  (∀v m l i. clos_annotate_shift_sing_pre v m l i) ∧
  (∀v m l i. clos_annotate_shift_list_pre v m l i) ∧
  (∀fns_len k new_i v. clos_annotate_shift_letrec_pre fns_len k new_i v)
Proof
  ho_match_mp_tac clos_annotateTheory.shift_sing_ind
  \\ rpt strip_tac \\ simp [Once pre] \\ gvs []
QED

val pre = cv_auto_trans_pre "" (clos_annotateTheory.alt_free_sing_def |> measure_args [0,0,1]);
Theorem clos_annotate_alt_free_sing_pre[cv_pre]:
  (∀v. clos_annotate_alt_free_sing_pre v) ∧
  (∀v. clos_annotate_alt_free_list_pre v) ∧
  (∀m v. clos_annotate_alt_free_letrec_pre m v)
Proof
  ho_match_mp_tac clos_annotateTheory.alt_free_sing_ind
  \\ rpt strip_tac \\ simp [Once pre] \\ gvs []
QED

val _ = cv_trans clos_annotateTheory.annotate_sing_def;
val _ = cv_auto_trans clos_annotateTheory.compile_eq;

(* compile_common from clos_to_bvl *)

val _ = cv_trans clos_to_bvlTheory.chain_exps_def;
val _ = cv_auto_trans clos_to_bvlTheory.compile_common_def;

(* bvl_jump *)

val _ = cv_auto_trans_rec bvl_jumpTheory.JumpList_def
   (WF_REL_TAC ‘measure $ cv_right_depth o SND’
    \\ rpt strip_tac
    \\ Cases_on ‘cv_LENGTH cv_xs’ \\ gvs []
    \\ Cases_on ‘m = 0’ \\ gvs []
    \\ Cases_on ‘m = 1’ \\ gvs [cv_LENGTH_right_depth]
    \\ DEP_REWRITE_TAC [cv_right_depth_cv_TAKE,cv_right_depth_cv_DROP]
    \\ gvs [DIV_LE_X,DIV_LT_X,X_LT_DIV]);

(* clos_to_bvl *)

val _ = cv_auto_trans clos_to_bvlTheory.init_globals_def;
val _ = cv_auto_trans clos_to_bvlTheory.init_code_def;

val pre = cv_auto_trans_pre "" clos_to_bvlTheory.recc_Lets_def;
Theorem clos_to_bvl_recc_Lets_pre[cv_pre]:
  ∀n nargs k rest.
    clos_to_bvl_recc_Lets_pre n nargs k rest ⇔ k ≤ LENGTH nargs
Proof
  Induct_on ‘k’ \\ gvs [] \\ simp [Once pre] \\ Cases \\ gvs []
QED

val _ = cv_trans clos_to_bvlTheory.recc_Let0_def;

val pre = cv_auto_trans_pre "" clos_to_bvlTheory.build_recc_lets_def;
Theorem clos_to_bvl_build_recc_lets_pre[cv_pre]:
  ∀nargs vs n1 fns_l c3.
    clos_to_bvl_build_recc_lets_pre nargs vs n1 fns_l c3
    ⇔
    nargs ≠ [] ∧ fns_l ≤ LENGTH nargs
Proof
  gvs [pre] \\ Cases using SNOC_CASES \\ gvs [REVERSE_SNOC]
QED

val pre = cv_auto_trans_pre "" clos_to_bvlTheory.add_parts_def;
Theorem clos_to_bvl_add_parts_pre[cv_pre,local]:
  (∀v n aux acc. clos_to_bvl_add_parts_pre v n aux acc) ∧
  (∀v n aux acc. clos_to_bvl_add_parts_list_pre v n aux acc)
Proof
  ho_match_mp_tac clos_to_bvlTheory.add_parts_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val pre = cv_auto_trans_pre_rec "" clos_to_bvlTheory.compile_exp_sing_def
  (WF_REL_TAC ‘measure $ λx. case x of
                             | INL (_,e,_) => cv_size e
                             | INR (_,e,_) => cv_size e’
   \\ cv_termination_tac
   \\ irule LESS_EQ_LESS_TRANS
   \\ irule_at Any cv_size_map_snd \\ gvs []);

Theorem clos_to_bvl_compile_exp_sing_pre[cv_pre]:
  (∀max_app v aux. clos_to_bvl_compile_exp_sing_pre max_app v aux) ∧
  (∀max_app v aux. clos_to_bvl_compile_exp_list_pre max_app v aux)
Proof
  ho_match_mp_tac clos_to_bvlTheory.compile_exp_sing_ind
  \\ rpt strip_tac \\ simp [Once pre]
  \\ rpt strip_tac \\ gvs [cv_stdTheory.genlist_eq_GENLIST]
QED

val _ = cv_auto_trans clos_to_bvlTheory.compile_prog_eq;

val _ = cv_trans clos_to_bvlTheory.code_split_def;

val _ = cv_trans_rec clos_to_bvlTheory.code_merge_def
  (WF_REL_TAC ‘measure $ λ(x,y). cv_size x + cv_size y’
   \\ cv_termination_tac) ;

Theorem cv_clos_to_bvl_code_split_imp:
  ∀x y z r1 r2.
    cv_clos_to_bvl_code_split x y z = cv$Pair r1 r2 ∧
    cv_size y ≠ 0  ∧ cv_size z ≠ 0 ⇒
    cv_size r1 < cv_size x + cv_size y + cv_size z ∧
    cv_size r2 < cv_size x + cv_size y + cv_size z
Proof
  Induct
  \\ simp [Once $ fetch "-" "cv_clos_to_bvl_code_split_def"]
  \\ rw [] \\ res_tac \\ gvs []
QED

val pre = cv_trans_pre_rec "" clos_to_bvlTheory.code_sort_def
  (WF_REL_TAC ‘measure cv_size’
   \\ cv_termination_tac
   \\ imp_res_tac cv_clos_to_bvl_code_split_imp \\ gvs []);

Theorem clos_to_bvl_code_sort_pre[cv_pre]:
  ∀v. clos_to_bvl_code_sort_pre v
Proof
  ho_match_mp_tac clos_to_bvlTheory.code_sort_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val _ = cv_auto_trans clos_to_bvlTheory.compile_def;
