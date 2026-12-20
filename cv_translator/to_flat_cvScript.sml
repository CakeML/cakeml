(*
  Translation of the compiler passes from source to flatLang.
*)
Theory to_flat_cv[no_sig_docs]
Ancestors
  cv_std basis_cv source_cv backend backend_asm namespace_cv
  backend_types_cv
Libs
  preamble cv_transLib

val _ = cv_memLib.use_long_names := true;

Theorem list_mem[local,cv_inline] = listTheory.MEM;

(* source_let *)

val _ = cv_trans source_letTheory.dest_Letrec_def;
val _ = cv_trans source_letTheory.dest_Let_def;
val _ = cv_trans source_letTheory.lift_let_def;
val _ = cv_trans source_letTheory.lift_lets_def;

val pre = cv_trans_pre "" source_letTheory.compile_decs_def;
Theorem source_let_compile_decs_pre[cv_pre]:
  ∀v. source_let_compile_decs_pre v
Proof
  ho_match_mp_tac source_letTheory.compile_decs_ind
  \\ rw [] \\ simp [Once pre]
QED

(* source_dce *)

val _ = cv_trans astTheory.pat_bindings_def;

(* first-order versions of no_Open and free_vars, which cv_trans can handle *)

Definition no_Open_alt_def:
  no_Open_alt (Raise e) = no_Open_alt e ∧
  no_Open_alt (Handle e pes) = (no_Open_alt e ∧ no_Open_pes pes) ∧
  no_Open_alt (ast$Lit l) = T ∧
  no_Open_alt (Con cn es) = no_Open_list es ∧
  no_Open_alt (Var v) = T ∧
  no_Open_alt (Fun x e) = no_Open_alt e ∧
  no_Open_alt (App op es) = no_Open_list es ∧
  no_Open_alt (Log lop e1 e2) = (no_Open_alt e1 ∧ no_Open_alt e2) ∧
  no_Open_alt (If e1 e2 e3) =
    (no_Open_alt e1 ∧ no_Open_alt e2 ∧ no_Open_alt e3) ∧
  no_Open_alt (Mat e pes) = (no_Open_alt e ∧ no_Open_pes pes) ∧
  no_Open_alt (Let xo e1 e2) = (no_Open_alt e1 ∧ no_Open_alt e2) ∧
  no_Open_alt (Letrec funs e) = (no_Open_alt e ∧ no_Open_funs funs) ∧
  no_Open_alt (Tannot e t) = no_Open_alt e ∧
  no_Open_alt (Lannot e l) = no_Open_alt e ∧
  no_Open_alt (Open path e) = F ∧
  no_Open_alt (Assert e sa) = no_Open_alt e ∧
  no_Open_list [] = T ∧
  no_Open_list (e::es) = (no_Open_alt e ∧ no_Open_list es) ∧
  no_Open_pes [] = T ∧
  no_Open_pes ((p,e)::pes) = (no_Open_alt e ∧ no_Open_pes pes) ∧
  no_Open_funs [] = T ∧
  no_Open_funs ((f,x,e)::funs) = (no_Open_alt e ∧ no_Open_funs funs)
Termination
  wf_rel_tac ‘measure (λx. case x of
                           | INL e => exp_size e
                           | INR (INL es) => list_size exp_size es
                           | INR (INR (INL pes)) =>
                               list_size (pair_size pat_size exp_size) pes
                           | INR (INR (INR funs)) =>
                               list_size (pair_size mlstring_size
                                 (pair_size mlstring_size exp_size)) funs)’
End

Theorem no_Open_alt_thm:
  (∀e. no_Open_alt e = no_Open e) ∧
  (∀es. no_Open_list es = EVERY no_Open es) ∧
  (∀pes. no_Open_pes pes = EVERY (λ(p,e). no_Open e) pes) ∧
  (∀funs. no_Open_funs funs = EVERY (λ(f,x,e). no_Open e) funs)
Proof
  ‘no_Open = every_exp (λx. ¬is_Open x)’
    by simp [FUN_EQ_THM, source_dceTheory.no_Open_def]
  \\ ho_match_mp_tac no_Open_alt_ind
  \\ rw [no_Open_alt_def, source_dceTheory.is_Open_def, SF ETA_ss]
QED

val pre = cv_auto_trans_pre "" (no_Open_alt_def |> measure_args [0,0,0,0]);

Theorem no_Open_alt_pre[cv_pre,local]:
  (∀v. no_Open_alt_pre v) ∧
  (∀v. no_Open_list_pre v) ∧
  (∀v. no_Open_pes_pre v) ∧
  (∀v. no_Open_funs_pre v)
Proof
  ho_match_mp_tac no_Open_alt_ind \\ rw [] \\ simp [Once pre]
QED

val _ = cv_auto_trans (source_dceTheory.open_free_dec_def
                         |> PURE_REWRITE_RULE [GSYM no_Open_alt_thm]);

val _ = cv_trans (source_dceTheory.total_pat_def |> measure_args [0,0]);
val pre = cv_auto_trans_pre ""
  (source_dceTheory.pure_exp_def |> measure_args [0,0,0]);

Theorem source_dce_pure_exp_pre[cv_pre,local]:
  (∀v. source_dce_pure_exp_pre v) ∧
  (∀v. source_dce_pure_exp_list_pre v) ∧
  (∀v. source_dce_pure_exp_pes_pre v)
Proof
  ho_match_mp_tac source_dceTheory.pure_exp_ind \\ rw [] \\ simp [Once pre]
QED

val _ = cv_auto_trans source_dceTheory.can_remove_def;
val _ = cv_trans (source_dceTheory.prune_pat_def |> measure_args [1,1]);
val _ = cv_trans source_dceTheory.prune_dec_def;

val pre = cv_auto_trans_pre "" source_dceTheory.add_name_def;

Theorem source_dce_add_name_pre[cv_pre]:
  ∀v0 v. source_dce_add_name_pre v0 v
Proof
  qsuff_tac ‘∀v v0. source_dce_add_name_pre v0 v’ >- simp []
  \\ Induct \\ rw [] \\ simp [Once pre]
QED

val _ = cv_auto_trans source_dceTheory.delete_names_def;

Definition free_vars_id_def:
  free_vars_id locals acc (Short n) =
    (if MEM n locals then acc else add_name acc (Short n)) ∧
  free_vars_id locals acc (Long m id) = add_name acc (Long m id)
End

Definition opt_cons_def:
  opt_cons NONE l = l ∧
  opt_cons (SOME x) l = x :: l
End

Definition fun_names_def:
  fun_names [] = [] ∧
  fun_names ((f,x,e:ast$exp)::funs) = f :: fun_names funs
End

Theorem fun_names_thm[local]:
  ∀funs. fun_names funs = MAP FST funs
Proof
  Induct \\ simp [fun_names_def, FORALL_PROD]
QED

Definition free_vars_alt_def:
  free_vars_alt locals acc (Raise e) = free_vars_alt locals acc e ∧
  free_vars_alt locals acc (Handle e pes) =
    free_vars_alt_pes locals (free_vars_alt locals acc e) pes ∧
  free_vars_alt locals acc (ast$Lit l) = acc ∧
  free_vars_alt locals acc (Con cn es) = free_vars_alt_list locals acc es ∧
  free_vars_alt locals acc (Var id) = free_vars_id locals acc id ∧
  free_vars_alt locals acc (Fun x e) = free_vars_alt (x::locals) acc e ∧
  free_vars_alt locals acc (App op es) = free_vars_alt_list locals acc es ∧
  free_vars_alt locals acc (Log lop e1 e2) =
    free_vars_alt locals (free_vars_alt locals acc e1) e2 ∧
  free_vars_alt locals acc (If e1 e2 e3) =
    free_vars_alt locals
      (free_vars_alt locals (free_vars_alt locals acc e1) e2) e3 ∧
  free_vars_alt locals acc (Mat e pes) =
    free_vars_alt_pes locals (free_vars_alt locals acc e) pes ∧
  free_vars_alt locals acc (Let xo e1 e2) =
    free_vars_alt (opt_cons xo locals) (free_vars_alt locals acc e1) e2 ∧
  free_vars_alt locals acc (Letrec funs e) =
    free_vars_alt_funs (fun_names funs ++ locals)
      (free_vars_alt (fun_names funs ++ locals) acc e) funs ∧
  free_vars_alt locals acc (Tannot e t) = free_vars_alt locals acc e ∧
  free_vars_alt locals acc (Lannot e l) = free_vars_alt locals acc e ∧
  free_vars_alt locals acc (Open path e) = free_vars_alt locals acc e ∧
  free_vars_alt locals acc (Assert e sa) = free_vars_alt locals acc e ∧
  free_vars_alt_list locals acc [] = acc ∧
  free_vars_alt_list locals acc (e::es) =
    free_vars_alt_list locals (free_vars_alt locals acc e) es ∧
  free_vars_alt_pes locals acc [] = acc ∧
  free_vars_alt_pes locals acc ((p,e)::pes) =
    free_vars_alt_pes locals
      (free_vars_alt (pat_bindings p ++ locals) acc e) pes ∧
  free_vars_alt_funs locals acc [] = acc ∧
  free_vars_alt_funs locals acc ((f,x,e)::funs) =
    free_vars_alt_funs locals (free_vars_alt (x::locals) acc e) funs
Termination
  wf_rel_tac ‘measure (λx. case x of
                           | INL (_,_,e) => exp_size e
                           | INR (INL (_,_,es)) => list_size exp_size es
                           | INR (INR (INL (_,_,pes))) =>
                               list_size (pair_size pat_size exp_size) pes
                           | INR (INR (INR (_,_,funs))) =>
                               list_size (pair_size mlstring_size
                                 (pair_size mlstring_size exp_size)) funs)’
End

Theorem free_vars_alt_thm:
  (∀locals acc e. free_vars_alt locals acc e = free_vars locals acc e) ∧
  (∀locals acc es. free_vars_alt_list locals acc es =
                   free_vars_list locals acc es) ∧
  (∀locals acc pes. free_vars_alt_pes locals acc pes =
                    free_vars_pes locals acc pes) ∧
  (∀locals acc funs. free_vars_alt_funs locals acc funs =
                     free_vars_funs locals acc funs)
Proof
  ho_match_mp_tac free_vars_alt_ind
  \\ rw [free_vars_alt_def, source_dceTheory.free_vars_def]
  \\ gvs [fun_names_thm]
  >~ [‘free_vars_id _ _ id’] >-
   (Cases_on ‘id’ \\ simp [free_vars_id_def, source_dceTheory.free_vars_def])
  >~ [‘opt_cons xo _’] >-
   (Cases_on ‘xo’ \\ gvs [opt_cons_def, source_dceTheory.free_vars_def])
QED

val _ = cv_auto_trans free_vars_id_def;
val _ = cv_trans opt_cons_def;
val _ = cv_trans fun_names_def;

val pre = cv_auto_trans_pre "" (free_vars_alt_def |> measure_args [2,2,2,2]);

Theorem free_vars_alt_pre[cv_pre,local]:
  (∀locals acc v. free_vars_alt_pre locals acc v) ∧
  (∀locals acc v. free_vars_alt_list_pre locals acc v) ∧
  (∀locals acc v. free_vars_alt_pes_pre locals acc v) ∧
  (∀locals acc v. free_vars_alt_funs_pre locals acc v)
Proof
  ho_match_mp_tac free_vars_alt_ind \\ rw [] \\ rw [Once pre]
QED

val _ = cv_auto_trans (source_dceTheory.free_vars_dec_def
                         |> PURE_REWRITE_RULE [GSYM free_vars_alt_thm]);
val _ = cv_auto_trans source_dceTheory.update_names_def;
val _ = cv_auto_trans (source_dceTheory.union_names_def |> measure_args [0,0]);

val pre = cv_auto_trans_pre ""
            (source_dceTheory.dce_decs_def |> measure_args [1,1]);

Theorem source_dce_dce_decs_pre[cv_pre]:
  (∀used v. source_dce_dce_decs_pre used v) ∧
  (∀used v. source_dce_dce_dec_pre used v)
Proof
  ho_match_mp_tac source_dceTheory.dce_decs_ind
  \\ rw [] \\ rw [Once pre] \\ gvs []
QED

val _ = cv_trans (source_dceTheory.has_Denv_dec_def |> measure_args [0,0]);
val _ = cv_trans source_dceTheory.compile_decs_def;

(* source_lift_consts *)

(* cv-friendly forms of the definitions in source_lift_consts *)

Theorem maps_disjoint_FCARD[local]:
  maps_disjoint fvs bound ⇔ FCARD (FINTER fvs bound) = 0
Proof
  simp [source_lift_constsTheory.maps_disjoint_def, FCARD_0_FEMPTY, FINTER_def,
        source_lift_constsTheory.str_empty_def]
  \\ metis_tac []
QED

Theorem bump_explode[local]:
  bump x n = if "constant_" ≼ explode x then MAX n (LENGTH (explode x) + 1) else n
Proof
  Cases_on ‘x’ \\ simp [source_lift_constsTheory.bump_def, mlstringTheory.isprefix_thm]
QED

Definition every_tree_value_def:
  every_tree_value [] = T ∧
  every_tree_value (t::ts) = (tree_value t ∧ every_tree_value ts)
End

Definition fupdate_pairs_def:
  fupdate_pairs m [] = m ∧
  fupdate_pairs m ((k,v)::kvs) = fupdate_pairs (m |+ (k,v)) kvs
End

Definition fun_params_def:
  fun_params [] = [] ∧
  fun_params ((f,x,e:ast$exp)::funs) = x :: fun_params funs
End

Definition fun_heads_def:
  fun_heads [] = [] ∧
  fun_heads ((f,x,e:ast$exp)::funs) = (f,x) :: fun_heads funs
End

Definition pes_pats_def:
  pes_pats [] = [] ∧
  pes_pats ((p,e:ast$exp)::pes) = p :: pes_pats pes
End

Theorem lift_consts_list_thms[local]:
  (∀ts. every_tree_value ts = EVERY tree_value ts) ∧
  (∀kvs m. fupdate_pairs m kvs = m |++ kvs) ∧
  (∀funs. fun_params funs = MAP (FST o SND) funs) ∧
  (∀funs. fun_heads funs = MAP (λ(f,x,e). (f,x)) funs) ∧
  (∀pes. pes_pats pes = MAP FST pes)
Proof
  rpt conj_tac \\ Induct
  \\ simp [every_tree_value_def, fupdate_pairs_def, fun_params_def,
           fun_heads_def, pes_pats_def, FUPDATE_LIST_THM, FORALL_PROD]
QED

(* lift_exp calls lower_exp on the same tree. Inlining lift_exp at each call
   site gives a block whose recursive calls are all on smaller trees. *)

Definition lift_now_def:
  lift_now mode bound t ⇔
    tree_value t ∧
    (mode = LiftValues ∨ (mode = LiftFunctions ∧ is_Fun (tree_exp t))) ∧
    maps_disjoint (tree_fvs t) bound ∧ ¬is_trivial (tree_exp t)
End

Definition pick_mode_def:
  pick_mode mode bound t = if lift_now mode bound t then LiftFunctions else mode
End

Definition lift_finish_def:
  lift_finish b r = if b then (case r of (e,st) => emit_value e st) else r
End

Theorem lift_exp_unfold[local]:
  lift_exp mode bound ren st t =
    lift_finish (lift_now mode bound t)
      (lower_exp (pick_mode mode bound t) bound ren st t)
Proof
  Cases_on ‘t’
  \\ simp [Once source_lift_constsTheory.lift_exp_def, lift_now_def,
           pick_mode_def, lift_finish_def, source_lift_constsTheory.tree_exp_def,
           source_lift_constsTheory.tree_fvs_def,
           source_lift_constsTheory.tree_value_def]
  \\ IF_CASES_TAC \\ simp [] \\ pairarg_tac \\ simp []
QED

Definition lower_alt_def:
  (lower_alt mode bound ren st (Lift (Con cn es) fvs value children) =
     let (es,st) = lifts_alt mode bound ren st children in
       (Con cn es,st)) ∧
  (lower_alt mode bound ren st (Lift (Fun x e) fvs value [body]) =
     let bound = bound |+ (x,()) in
     let ren = fdomsub ren x in
     let (e,st) =
       if is_Fun (tree_exp body) then lower_alt LiftValues bound ren st body
       else lift_finish (lift_now LiftValues bound body)
              (lower_alt (pick_mode LiftValues bound body) bound ren st body) in
       (Fun x e,st)) ∧
  (lower_alt mode bound ren st
     (Lift (ast$Letrec funs e) fvs value (body::children)) =
     let names = fun_names funs in
       if mode ≠ KeepValue ∧ maps_disjoint fvs bound then
         let (names1,st) = choose_names bound names st in
         let ren = fupdate_pairs ren (ZIP (names,names1)) in
         let bound = delete_all names bound in
         let (funs1,st) = funs_alt (bind_all names bound) ren st
           (ZIP (names1,fun_params funs)) children in
         let st = emit_dec (Dletrec NoLocs funs1) st in
           lift_finish (lift_now mode bound body)
             (lower_alt (pick_mode mode bound body) bound ren st body)
       else
         let bound = bind_all names bound in
         let ren = delete_all names ren in
         let (funs1,st) = funs_alt bound ren st (fun_heads funs) children in
         let (e,st) = lift_finish (lift_now mode bound body)
                        (lower_alt (pick_mode mode bound body) bound ren st body) in
           (Letrec funs1 e,st)) ∧
  (lower_alt mode bound ren st (Lift (Var v) fvs value children) =
     (Var (rename_var ren v),st)) ∧
  (lower_alt mode bound ren st (Lift (ast$App op es) fvs value children) =
     let mode = if allow_lift op es then mode else KeepValue in
     let (es,st) = lifts_alt mode bound ren st children in
       (App op es,st)) ∧
  (lower_alt mode bound ren st (Lift (Log lop e1 e2) fvs value [a;b]) =
     let (e1,st) = lift_finish (lift_now mode bound a)
                     (lower_alt (pick_mode mode bound a) bound ren st a) in
     let (e2,st) = lift_finish (lift_now mode bound b)
                     (lower_alt (pick_mode mode bound b) bound ren st b) in
       (Log lop e1 e2,st)) ∧
  (lower_alt mode bound ren st (Lift (If e1 e2 e3) fvs value [a;b;c]) =
     let (e1,st) = lift_finish (lift_now mode bound a)
                     (lower_alt (pick_mode mode bound a) bound ren st a) in
     let (e2,st) = lift_finish (lift_now mode bound b)
                     (lower_alt (pick_mode mode bound b) bound ren st b) in
     let (e3,st) = lift_finish (lift_now mode bound c)
                     (lower_alt (pick_mode mode bound c) bound ren st c) in
       (If e1 e2 e3,st)) ∧
  (lower_alt mode bound ren st (Lift (Let (SOME x) e1 e2) fvs value [a;b]) =
     let rhs = tree_exp a in
     let rhs_fvs = tree_fvs a in
       if mode ≠ KeepValue ∧ is_Fun rhs ∧ maps_disjoint rhs_fvs bound then
         let (e1,st) = lower_alt mode bound ren st a in
         let (y,st) = choose_name bound x st in
         let st = emit_dec (Dlet NoLocs (Pvar y) e1) st in
           lift_finish (lift_now mode (fdomsub bound x) b)
             (lower_alt (pick_mode mode (fdomsub bound x) b) (fdomsub bound x)
                (ren |+ (x,y)) st b)
       else
         let (e1,st) = lift_finish (lift_now mode bound a)
                         (lower_alt (pick_mode mode bound a) bound ren st a) in
         let (e2,st) = lift_finish (lift_now mode (bound |+ (x,())) b)
                         (lower_alt (pick_mode mode (bound |+ (x,())) b)
                            (bound |+ (x,())) (fdomsub ren x) st b) in
           (Let (SOME x) e1 e2,st)) ∧
  (lower_alt mode bound ren st (Lift (Let NONE e1 e2) fvs value [a;b]) =
     let (e1,st) = lift_finish (lift_now mode bound a)
                     (lower_alt (pick_mode mode bound a) bound ren st a) in
     let (e2,st) = lift_finish (lift_now mode bound b)
                     (lower_alt (pick_mode mode bound b) bound ren st b) in
       (Let NONE e1 e2,st)) ∧
  (lower_alt mode bound ren st (Lift (Raise e) fvs value [a]) =
     let (e,st) = lift_finish (lift_now mode bound a)
                    (lower_alt (pick_mode mode bound a) bound ren st a) in
       (Raise e,st)) ∧
  (lower_alt mode bound ren st (Lift (Assert e sa) fvs value [a]) =
     lift_finish (lift_now mode bound a)
       (lower_alt (pick_mode mode bound a) bound ren st a)) ∧
  (lower_alt mode bound ren st (Lift (Mat e pes) fvs value (a::bs)) =
     let (e,st) = lift_finish (lift_now mode bound a)
                    (lower_alt (pick_mode mode bound a) bound ren st a) in
     let (pes,st) = pes_alt mode bound ren st (pes_pats pes) bs in
       (Mat e pes,st)) ∧
  (lower_alt mode bound ren st (Lift (Handle e pes) fvs value (a::bs)) =
     let (e,st) = lift_finish (lift_now mode bound a)
                    (lower_alt (pick_mode mode bound a) bound ren st a) in
     let (pes,st) = pes_alt mode bound ren st (pes_pats pes) bs in
       (Handle e pes,st)) ∧
  (lower_alt mode bound ren st (Lift e fvs value children) = (e,st)) ∧
  (lifts_alt mode bound ren st [] = ([],st)) ∧
  (lifts_alt mode bound ren st (a::bs) =
     let (e,st) = lift_finish (lift_now mode bound a)
                    (lower_alt (pick_mode mode bound a) bound ren st a) in
     let (es,st) = lifts_alt mode bound ren st bs in
       (e::es,st)) ∧
  (pes_alt mode bound ren st [] children = ([],st)) ∧
  (pes_alt mode bound ren st (p::ps) [] = ([],st)) ∧
  (pes_alt mode bound ren st (p::ps) (a::bs) =
     let names = pat_bindings p in
     let bound1 = bind_all names bound in
     let (e,st) = lift_finish (lift_now mode bound1 a)
                    (lower_alt (pick_mode mode bound1 a) bound1
                       (delete_all names ren) st a) in
     let (pes,st) = pes_alt mode bound ren st ps bs in
       ((p,e)::pes,st)) ∧
  (funs_alt bound ren st [] children = ([],st)) ∧
  (funs_alt bound ren st (f::fs) [] = ([],st)) ∧
  (funs_alt bound ren st ((f,x)::fs) (a::bs) =
     let bound1 = bound |+ (x,()) in
     let ren1 = fdomsub ren x in
     let (e,st) =
       if is_Fun (tree_exp a) then lower_alt LiftValues bound1 ren1 st a
       else lift_finish (lift_now LiftValues bound1 a)
              (lower_alt (pick_mode LiftValues bound1 a) bound1 ren1 st a) in
     let (funs,st) = funs_alt bound ren st fs bs in
       ((f,x,e)::funs,st))
Termination
  WF_REL_TAC ‘measure $ λinput. case input of
    | INL (mode,bound,ren,st,a) => lift_tree_size a
    | INR (INL (mode,bound,ren,st,bs)) => list_size lift_tree_size bs
    | INR (INR (INL (mode,bound,ren,st,ps,bs))) => list_size lift_tree_size bs
    | INR (INR (INR (bound,ren,st,fs,bs))) => list_size lift_tree_size bs’
End

Theorem lower_alt_thm:
  (∀mode bound ren st t.
     lower_alt mode bound ren st t = lower_exp mode bound ren st t) ∧
  (∀mode bound ren st bs.
     lifts_alt mode bound ren st bs = lift_exps mode bound ren st bs) ∧
  (∀mode bound ren st ps bs.
     pes_alt mode bound ren st ps bs = lift_pes mode bound ren st ps bs) ∧
  (∀bound ren st fs bs.
     funs_alt bound ren st fs bs = lift_funs bound ren st fs bs)
Proof
  ho_match_mp_tac lower_alt_ind \\ rpt strip_tac
  \\ fs [lift_consts_list_thms, fun_names_thm]
  \\ simp [Once lower_alt_def, Once source_lift_constsTheory.lift_exp_def,
           lift_exp_unfold, lift_consts_list_thms, fun_names_thm]
  \\ rpt (IF_CASES_TAC \\ gvs []) \\ rpt (pairarg_tac \\ gvs [])
QED

val _ = cv_trans maps_disjoint_FCARD;
val _ = cv_trans source_lift_constsTheory.str_empty_def;
val _ = cv_trans bump_explode;
val _ = cv_trans source_lift_constsTheory.bump_all_def;
val _ = cv_trans (source_lift_constsTheory.bump_pat_def |> measure_args [1,1]);
val _ = cv_trans source_lift_constsTheory.delete_all_def;
val _ = cv_trans source_lift_constsTheory.bind_all_def;
val _ = cv_trans source_lift_constsTheory.tree_exp_def;
val _ = cv_trans source_lift_constsTheory.tree_fvs_def;
val _ = cv_trans source_lift_constsTheory.tree_value_def;
val _ = cv_trans source_lift_constsTheory.is_Fun_def;
val _ = cv_trans every_tree_value_def;

val pre = cv_trans_pre "" (source_lift_constsTheory.annotate_exp_def
                            |> PURE_REWRITE_RULE [GSYM lift_consts_list_thms,
                                                  GSYM fun_names_thm]
                            |> measure_args [1,1,1,1]);

Theorem source_lift_consts_annotate_exp_pre[cv_pre]:
  (∀t v. source_lift_consts_annotate_exp_pre t v) ∧
  (∀t v. source_lift_consts_annotate_exps_pre t v) ∧
  (∀t v. source_lift_consts_annotate_pes_pre t v) ∧
  (∀t v. source_lift_consts_annotate_funs_pre t v)
Proof
  ho_match_mp_tac source_lift_constsTheory.annotate_exp_ind
  \\ rw [] \\ rw [Once pre] \\ gvs [fun_names_thm]
QED

Theorem is_trivial_alt[local]:
  is_trivial e =
    case e of
    | Con _ es => NULL es
    | Lit (IntLit i) => -2147483648 < i ∧ i < 2147483648
    | Lit (Char c) => T
    | Lit (Word8 b) => T
    | _ => F
Proof
  Cases_on ‘e’ \\ simp [source_lift_constsTheory.is_trivial_def]
  \\ every_case_tac \\ simp []
QED

val _ = cv_trans is_trivial_alt;
val _ = cv_trans source_lift_constsTheory.make_name_def;
val _ = cv_trans source_lift_constsTheory.is_shift_name_def;
val _ = cv_trans source_lift_constsTheory.is_word64_lit_def;
val _ = cv_trans source_lift_constsTheory.is_shift_call_def;
val _ = cv_trans source_lift_constsTheory.is_lit_shift_def;
val _ = cv_trans source_lift_constsTheory.is_eq_name_def;
val _ = cv_trans source_lift_constsTheory.is_const_exp_def;
val _ = cv_trans source_lift_constsTheory.is_eq_call_def;
val _ = cv_trans source_lift_constsTheory.is_const_eq_def;
val _ = cv_trans source_lift_constsTheory.allow_lift_def;
val _ = cv_trans source_lift_constsTheory.choose_name_def;
val _ = cv_trans source_lift_constsTheory.choose_names_def;
val _ = cv_trans source_lift_constsTheory.emit_dec_def;
val _ = cv_trans source_lift_constsTheory.emit_value_def;
val _ = cv_trans source_lift_constsTheory.rename_var_def;
val _ = cv_trans (fupdate_pairs_def
                    |> INST_TYPE [alpha |-> “:mlstring”, beta |-> “:mlstring”]);
val _ = cv_trans fun_params_def;
val _ = cv_trans fun_heads_def;
val _ = cv_trans pes_pats_def;
val _ = cv_trans lift_now_def;
val _ = cv_trans pick_mode_def;
val _ = cv_trans lift_finish_def;

val pre = cv_trans_pre "" (lower_alt_def |> measure_args [4,4,5,4]);

Theorem lower_alt_pre[cv_pre]:
  (∀mode bound ren st v. lower_alt_pre mode bound ren st v) ∧
  (∀mode bound ren st v. lifts_alt_pre mode bound ren st v) ∧
  (∀mode bound ren st ps v. pes_alt_pre mode bound ren st ps v) ∧
  (∀bound ren st fs v. funs_alt_pre bound ren st fs v)
Proof
  ho_match_mp_tac lower_alt_ind \\ rw [] \\ rw [Once pre] \\ gvs []
QED

val _ = cv_trans source_lift_constsTheory.make_local_def;
val pre = cv_trans_pre "" (source_lift_constsTheory.compile_dec_def
                            |> PURE_REWRITE_RULE [GSYM no_Open_alt_thm,
                                                  GSYM fun_names_thm,
                                                  GSYM lift_consts_list_thms,
                                                  GSYM lower_alt_thm]
                            |> measure_args [0,0]);

Theorem source_lift_consts_compile_dec_pre[cv_pre]:
  (∀v. source_lift_consts_compile_dec_pre v) ∧
  (∀v. source_lift_consts_compile_decs_pre v)
Proof
  ho_match_mp_tac source_lift_constsTheory.compile_dec_ind
  \\ rw [] \\ rw [Once pre]
QED

(* source_eval_init *)

(* cv_trans cannot translate character patterns *)
Theorem sei_rename_alt[local]:
  source_eval_init$rename n =
    if (case explode n of [] => F | c::_ => c = #"$")
    then implode (#"$" :: explode n) else n
Proof
  rw [source_eval_initTheory.rename_def] \\ every_case_tac \\ gvs []
QED

val _ = cv_trans sei_rename_alt;
val _ = cv_trans source_eval_initTheory.rename_id_def;

Definition sei_compile_pat_alt_def:
  sei_compile_pat_alt Pany = Pany ∧
  sei_compile_pat_alt (Pvar n) = Pvar (source_eval_init$rename n) ∧
  sei_compile_pat_alt (Plit l) = Plit l ∧
  sei_compile_pat_alt (Pcon cn ps) = Pcon cn (sei_compile_pats_alt ps) ∧
  sei_compile_pat_alt (Pref p) = Pref (sei_compile_pat_alt p) ∧
  sei_compile_pat_alt (Pas p n) =
    Pas (sei_compile_pat_alt p) (source_eval_init$rename n) ∧
  sei_compile_pat_alt (Ptannot p t) = Ptannot (sei_compile_pat_alt p) t ∧
  sei_compile_pats_alt [] = [] ∧
  sei_compile_pats_alt (p::ps) =
    sei_compile_pat_alt p :: sei_compile_pats_alt ps
End

Theorem sei_compile_pat_alt_thm:
  (∀p. sei_compile_pat_alt p = source_eval_init$compile_pat p) ∧
  (∀ps. sei_compile_pats_alt ps = MAP source_eval_init$compile_pat ps)
Proof
  ho_match_mp_tac sei_compile_pat_alt_ind
  \\ rw [sei_compile_pat_alt_def, source_eval_initTheory.compile_pat_def]
QED

val _ = cv_trans sei_compile_pat_alt_def;

Definition sei_rename_opt_def:
  sei_rename_opt NONE = NONE ∧
  sei_rename_opt (SOME n) = SOME (source_eval_init$rename n)
End

Theorem sei_rename_opt_thm[local]:
  sei_rename_opt xo = OPTION_MAP source_eval_init$rename xo
Proof
  Cases_on ‘xo’ \\ simp [sei_rename_opt_def]
QED

val _ = cv_trans sei_rename_opt_def;

Definition sei_is_eval_def:
  sei_is_eval op = (case op of Eval => T | _ => F)
End

Definition sei_app_def:
  sei_app op ces =
    if sei_is_eval op then
      (case ces of
       | [c] => App Opapp [Var (Short «$init»); c]
       | [c1; c2] => App Opapp [Var (Short «$eval»); Con NONE [c1; c2]]
       | _ => App op ces)
    else App op ces
End

Theorem sei_is_eval_thm[local]:
  sei_is_eval op ⇔ op = Eval
Proof
  Cases_on ‘op’ \\ simp [sei_is_eval_def]
QED

val _ = cv_trans sei_is_eval_def;
val _ = cv_trans sei_app_def;

Definition sei_compile_exp_alt_def:
  sei_compile_exp_alt (Raise e) = Raise (sei_compile_exp_alt e) ∧
  sei_compile_exp_alt (Handle e pes) =
    Handle (sei_compile_exp_alt e) (sei_compile_pes_alt pes) ∧
  sei_compile_exp_alt (ast$Lit l) = ast$Lit l ∧
  sei_compile_exp_alt (Con cn es) = Con cn (sei_compile_exps_alt es) ∧
  sei_compile_exp_alt (Var id) = Var (source_eval_init$rename_id id) ∧
  sei_compile_exp_alt (Fun n e) =
    Fun (source_eval_init$rename n) (sei_compile_exp_alt e) ∧
  sei_compile_exp_alt (App op es) = sei_app op (sei_compile_exps_alt es) ∧
  sei_compile_exp_alt (Log lop e1 e2) =
    Log lop (sei_compile_exp_alt e1) (sei_compile_exp_alt e2) ∧
  sei_compile_exp_alt (If e1 e2 e3) =
    If (sei_compile_exp_alt e1) (sei_compile_exp_alt e2)
       (sei_compile_exp_alt e3) ∧
  sei_compile_exp_alt (Mat e pes) =
    Mat (sei_compile_exp_alt e) (sei_compile_pes_alt pes) ∧
  sei_compile_exp_alt (Let xo e1 e2) =
    Let (sei_rename_opt xo) (sei_compile_exp_alt e1)
        (sei_compile_exp_alt e2) ∧
  sei_compile_exp_alt (Letrec funs e) =
    Letrec (sei_compile_funs_alt funs) (sei_compile_exp_alt e) ∧
  sei_compile_exp_alt (Tannot e t) = sei_compile_exp_alt e ∧
  sei_compile_exp_alt (Lannot e l) = sei_compile_exp_alt e ∧
  sei_compile_exp_alt (Open path e) = Open path (sei_compile_exp_alt e) ∧
  sei_compile_exp_alt (Assert e sa) = Assert (sei_compile_exp_alt e) sa ∧
  sei_compile_exps_alt [] = [] ∧
  sei_compile_exps_alt (e::es) =
    sei_compile_exp_alt e :: sei_compile_exps_alt es ∧
  sei_compile_pes_alt [] = [] ∧
  sei_compile_pes_alt ((p,e)::pes) =
    (source_eval_init$compile_pat p, sei_compile_exp_alt e) ::
    sei_compile_pes_alt pes ∧
  sei_compile_funs_alt [] = [] ∧
  sei_compile_funs_alt ((f,x,e)::funs) =
    (source_eval_init$rename f, source_eval_init$rename x,
     sei_compile_exp_alt e) :: sei_compile_funs_alt funs
Termination
  wf_rel_tac ‘measure (λx. case x of
                           | INL e => exp_size e
                           | INR (INL es) => list_size exp_size es
                           | INR (INR (INL pes)) =>
                               list_size (pair_size pat_size exp_size) pes
                           | INR (INR (INR funs)) =>
                               list_size (pair_size mlstring_size
                                 (pair_size mlstring_size exp_size)) funs)’
End

Theorem sei_compile_exp_alt_thm:
  (∀e. sei_compile_exp_alt e = source_eval_init$compile_exp e) ∧
  (∀es. sei_compile_exps_alt es = MAP source_eval_init$compile_exp es) ∧
  (∀pes. sei_compile_pes_alt pes =
         MAP (λ(p,e). (source_eval_init$compile_pat p,
                       source_eval_init$compile_exp e)) pes) ∧
  (∀funs. sei_compile_funs_alt funs =
          MAP (λ(f,x,e). (source_eval_init$rename f, source_eval_init$rename x,
                          source_eval_init$compile_exp e)) funs)
Proof
  ho_match_mp_tac sei_compile_exp_alt_ind
  \\ rw [sei_compile_exp_alt_def, source_eval_initTheory.compile_exp_def,
         sei_rename_opt_thm, sei_app_def, sei_is_eval_thm]
  \\ every_case_tac \\ gvs []
QED

val pre = cv_trans_pre "" (sei_compile_exp_alt_def
                  |> REWRITE_RULE [GSYM (cj 1 sei_compile_pat_alt_thm)]);

Theorem sei_compile_exp_alt_pre[cv_pre,local]:
  (∀v. sei_compile_exp_alt_pre v) ∧
  (∀v. sei_compile_exps_alt_pre v) ∧
  (∀v. sei_compile_pes_alt_pre v) ∧
  (∀v. sei_compile_funs_alt_pre v)
Proof
  ho_match_mp_tac sei_compile_exp_alt_ind \\ rw [] \\ simp [Once pre]
QED

Definition sei_compile_dec_alt_def:
  sei_compile_dec_alt (Dlet locs p e) =
    Dlet locs (sei_compile_pat_alt p) (sei_compile_exp_alt e) ∧
  sei_compile_dec_alt (Dletrec locs funs) =
    Dletrec locs (sei_compile_funs_alt funs) ∧
  sei_compile_dec_alt (Dtype locs tds) = Dtype locs tds ∧
  sei_compile_dec_alt (Dtabbrev locs tvs tn t) = Dtabbrev locs tvs tn t ∧
  sei_compile_dec_alt (Dexn locs cn ts) = Dexn locs cn ts ∧
  sei_compile_dec_alt (Dmod mn ds) = Dmod mn (sei_compile_decs_alt ds) ∧
  sei_compile_dec_alt (Dlocal lds ds) =
    Dlocal (sei_compile_decs_alt lds) (sei_compile_decs_alt ds) ∧
  sei_compile_dec_alt (Denv n) = Denv (source_eval_init$rename n) ∧
  sei_compile_dec_alt (Dopen locs path) = Dopen locs path ∧
  sei_compile_decs_alt [] = [] ∧
  sei_compile_decs_alt (d::ds) = sei_compile_dec_alt d :: sei_compile_decs_alt ds
End

Theorem sei_compile_dec_alt_thm:
  (∀d. sei_compile_dec_alt d = source_eval_init$compile_dec d) ∧
  (∀ds. sei_compile_decs_alt ds = MAP source_eval_init$compile_dec ds)
Proof
  ho_match_mp_tac sei_compile_dec_alt_ind
  \\ rw [sei_compile_dec_alt_def, source_eval_initTheory.compile_dec_def,
         sei_compile_pat_alt_thm, sei_compile_exp_alt_thm]
QED

val _ = cv_trans sei_compile_dec_alt_def;

val _ = cv_trans source_eval_initTheory.init_body_def;
val _ = cv_trans source_eval_initTheory.eval_fail_def;
val _ = cv_trans source_eval_initTheory.eval_body_def;
val _ = cv_trans source_eval_initTheory.prelude_def;
val _ = cv_trans (source_eval_initTheory.compile_decs_def
                  |> REWRITE_RULE [GSYM (cj 2 sei_compile_dec_alt_thm)]);

(* source_to_source *)

val _ = cv_trans source_to_sourceTheory.compile_def;

(* source_to_flat *)
val _ = cv_auto_trans source_to_flatTheory.empty_env_def;
val _ = cv_trans flatLangTheory.pat_bindings_def;
val _ = cv_trans OPTION_JOIN_DEF;
val _ = cv_trans source_to_flatTheory.type_group_id_type_def;

Definition compile_pat_alt_def:
  (compile_pat_alt env (ast$Pvar v) = flatLang$Pvar v) ∧
  (compile_pat_alt env Pany = Pany) ∧
  (compile_pat_alt env (Plit l) = Plit l) ∧
  (compile_pat_alt env (ast$Pcon id ps) =
    flatLang$Pcon
      (OPTION_JOIN (OPTION_MAP (msLookup env.c) id))
      (compile_pats_alt env ps)) ∧
  (compile_pat_alt env (Pref p) = Pref (compile_pat_alt env p)) ∧
  (compile_pat_alt env (Pas p i) = Pas (compile_pat_alt env p) i) ∧
  (compile_pat_alt env (Ptannot p t) = compile_pat_alt env p) ∧
  (compile_pats_alt env [] = []) ∧
  (compile_pats_alt env (p::ps) = compile_pat_alt env p::compile_pats_alt env ps)
End

val _ = cv_auto_trans (compile_pat_alt_def |> PURE_REWRITE_RULE [oneline OPTION_MAP_DEF,o_THM]);

Theorem compile_pat_alt_thm:
  (∀env v. compile_pat_alt env v = compile_pat env v) ∧
  (∀env v. compile_pats_alt env v = MAP (compile_pat env) v)
Proof
  ho_match_mp_tac compile_pat_alt_ind >>
  rw[compile_pat_alt_def,source_to_flatTheory.compile_pat_def,SF ETA_ss] (* HOL#2098 *)
QED

val _ = cv_trans $ GSYM $ cj 1 compile_pat_alt_thm;

val pre = cv_auto_trans_pre ""
             (source_to_flatTheory.compile_exp_acc_def
                |> PURE_REWRITE_RULE [oneline OPTION_MAP_DEF,o_THM]
                |> measure_args [2,2,2,2]);

Theorem source_to_flat_compile_exp_acc_pre[cv_pre,local]:
  (∀t env v cs. source_to_flat_compile_exp_acc_pre t env v cs) ∧
  (∀t env v. source_to_flat_compile_exps_acc_pre t env v) ∧
  (∀t env v. source_to_flat_compile_pes_acc_pre t env v) ∧
  (∀t env v. source_to_flat_compile_funs_acc_pre t env v)
Proof
  ho_match_mp_tac source_to_flatTheory.compile_exp_acc_ind >>
  rw[] >>
  rw[Once pre] >>
  PURE_TOP_CASE_TAC >> gvs[source_to_flatTheory.environment_fn_updates]
QED

(* compile_exp and friends run as compile_exp_acc (compile_exp_acc_thm) *)
val _ = cv_trans $ GSYM source_to_flatTheory.compile_exp_acc_nil;
val _ = cv_trans $ GSYM $ cj 2 source_to_flatTheory.compile_exp_acc_thm;
val _ = cv_trans $ GSYM $ cj 3 source_to_flatTheory.compile_exp_acc_thm;
val _ = cv_trans $ GSYM $ cj 4 source_to_flatTheory.compile_exp_acc_thm;

Definition make_varls_alt_def:
  (make_varls_alt idx [] = Con None NONE []) ∧
  (make_varls_alt idx [x] = App None (GlobalVarInit idx) [Var_local None x]) ∧
  (make_varls_alt idx (x::xs) =
      Let None NONE (App None (GlobalVarInit idx) [Var_local None x])
        (make_varls_alt (idx + 1) xs):flatLang$exp)
End

val _ = cv_trans make_varls_alt_def

Theorem make_varls_alt_thm:
  ∀n tra idx xs. make_varls n tra idx xs = make_varls_alt idx xs
Proof
  ho_match_mp_tac source_to_flatTheory.make_varls_ind >>
  rw[source_to_flatTheory.make_varls_def,make_varls_alt_def]
QED

val _ = cv_trans make_varls_alt_thm

val _ = cv_auto_trans source_to_flatTheory.alloc_tags_def;

Definition compile_decs_alt_def:
  (compile_dec_alt (t:mlstring list) n next env envs (ast$Dlet locs p e) =
     case simple_dlet p e of
     | SOME (pv,v) =>
         (case msLookup env.v v of
          | SOME (Glob t i k) =>
                 (n, next, <| v := msSing pv (Glob t i k); c := msEmpty |>, envs, [])
          | _ => (n, next, <| v := msEmpty; c := msEmpty |>, envs, []))
     | NONE =>
         let n' = n + 4 in
         let xs = REVERSE (pat_bindings p) in
         let e' = compile_exp (xs++t) env e in
         let l = LENGTH xs in
         let n'' = n' + l in
           (n'', (next with vidx := next.vidx + l),
            <| v := alist_to_ms (case (p, alloc_defs n' next.vidx xs) of
                                 | (Pvar _, [(x, Glob t i _)]) =>
                                     [(x, Glob t i (exp_info e))]
                                 | (_, defs) => defs);
               c := msEmpty |>,
            envs,
            [(Mat None e'
              [(compile_pat env p, make_varls 0 None next.vidx xs)])])) ∧
  (compile_dec_alt t n next env envs (ast$Dletrec locs funs) =
     let fun_names = MAP FST funs in
     let new_env = msBindList (MAP (\x. (x, Local None x)) fun_names) env.v in
     let flat_funs = compile_funs t (env with v := new_env) funs in
     let n' = n + 1 in
     let env' = <| v := alist_to_ms (alloc_defs n' next.vidx (REVERSE fun_names));
                   c := msEmpty |> in
       (n' + LENGTH funs, (next with vidx := next.vidx + LENGTH funs),
        env', envs,
        [ (flatLang$Letrec (join_all_names t) flat_funs
           (make_varls 0 None next.vidx (REVERSE fun_names)))])) /\
  (compile_dec_alt t n next env envs (Dtype locs type_def) =
    let new_env = MAPi (\tid (_,_,constrs). alloc_tags (next.tidx + tid) constrs) type_def in
     (n, (next with tidx := next.tidx + LENGTH type_def),
      <| v := msEmpty;
         c := FOLDL (\ns (l,cids). msAppend l ns) msEmpty new_env |>,
      envs,[])) ∧
  (compile_dec_alt _ n next env envs (Dtabbrev locs tvs tn t) =
     (n, next, empty_env, envs, [])) ∧
  (compile_dec_alt t n next env envs (Dexn locs cn ts) =
     (n, (next with eidx := next.eidx + 1),
      <| v := msEmpty; c := msSing cn (next.eidx, NONE) |>,
      envs,[])) ∧
  (compile_dec_alt t n next env envs (Dopen locs path) =
     case open_compile_env path env of
     | NONE => (n, next, empty_env, envs, [])
     | SOME opened => (n, next, opened, envs, [])) ∧
  (compile_dec_alt t n next env envs (Dmod mn ds) =
     let (n', next', new_env, envs', ds') = compile_decs_alt (mn::t) n next env envs ds in
       (n', next', (lift_env mn new_env), envs', ds')) ∧
  (compile_dec_alt t n next env envs (Dlocal lds ds) =
     let (n', next1, new_env1, envs', lds') = compile_decs_alt t n next env envs lds in
     let (n'', next2, new_env2, envs'', ds') = compile_decs_alt t n' next1
        (extend_env new_env1 env) envs' ds
     in (n'', next2, new_env2, envs'', lds'++ds')) ∧
  (compile_dec_alt t n next env envs (Denv nenv) =
     (n + 1, next with vidx := next.vidx + 1,
        <| v := msSing nenv (Glob None next.vidx NoInfo); c := msEmpty |>,
        envs with <| next := envs.next + 1;
            envs := insert envs.next env envs.envs |>,
        [(App None (GlobalVarInit next.vidx)
            [env_id_tuple envs.generation envs.next])])) ∧
  (compile_decs_alt t n next env envs [] =
    (n, next, empty_env, envs, [])) ∧
  (compile_decs_alt t n next env envs (d::ds) =
     let (n', next1, new_env1, envs1, d') = compile_dec_alt t n next env envs d in
     let (n'', next2, new_env2, envs2, ds') =
       compile_decs_alt t n' next1 (extend_env new_env1 env) envs1 ds
     in
       (n'', next2, extend_env new_env2 new_env1, envs2, d'++ds'))
End

Theorem compile_decs_cons:
  compile_decs t n next env envs (d::ds) =
     let (n', next1, new_env1, envs1, d') = compile_decs t n next env envs [d] in
     let (n'', next2, new_env2, envs2, ds') =
       compile_decs t n' next1 (extend_env new_env1 env) envs1 ds
     in
       (n'', next2, extend_env new_env2 new_env1, envs2, d'++ds')
Proof
  rw[Once $ oneline source_to_flatTheory.compile_decs_def] >>
  rpt(PURE_TOP_CASE_TAC >> gvs[source_to_flatTheory.compile_decs_def]) >>
  gvs[source_to_flatTheory.extend_env_def,source_to_flatTheory.empty_env_def,
      UNCURRY_eq_pair,PULL_EXISTS]
  >~ [‘(opened:environment) = <|c := opened.c; v := opened.v|>’]
  >- rw[source_to_flatTheory.environment_component_equality]
  >>
  qmatch_goalsub_abbrev_tac ‘$= a1’ >> PairCases_on ‘a1’ >>
  pop_assum $ assume_tac o GSYM >>
  gvs[markerTheory.Abbrev_def] >>
  rw[source_to_flatTheory.environment_component_equality] >>
  qmatch_goalsub_abbrev_tac ‘$= a1’ >> PairCases_on ‘a1’ >>
  pop_assum $ assume_tac o GSYM >>
  gvs[markerTheory.Abbrev_def] >>
  rw[source_to_flatTheory.environment_component_equality]
QED

Theorem compile_decs_thm:
  ∀t n next env envs xs.
  compile_decs t n next env envs xs = compile_decs_alt t n next env envs xs
Proof
  ho_match_mp_tac source_to_flatTheory.compile_decs_ind >>
  PURE_ONCE_REWRITE_TAC[compile_decs_cons] >>
  rw[source_to_flatTheory.compile_decs_def, compile_decs_alt_def,
     source_to_flatTheory.extend_env_def,
     source_to_flatTheory.empty_env_def, UNCURRY_eq_pair, PULL_EXISTS,
     source_to_flatTheory.lift_env_def]
  >- (rpt (TOP_CASE_TAC \\ gvs []))
  >- metis_tac[FST,SND,PAIR]
  >- metis_tac[FST,SND,PAIR]
  >- metis_tac[FST,SND,PAIR] >>
  res_tac >>
  simp[compile_decs_cons,UNCURRY_eq_pair,PULL_EXISTS,source_to_flatTheory.extend_env_def]
QED

val pre = cv_auto_trans_pre "" (measure_args [5,5] compile_decs_alt_def);

Theorem compile_dec_alt_pre[cv_pre,local]:
  (∀t n next env envs v. compile_dec_alt_pre t n next env envs v) ∧
  (∀t n next env envs v. compile_decs_alt_pre t n next env envs v)
Proof
  ho_match_mp_tac compile_decs_alt_ind \\ rw [] \\ rw [Once pre]
QED

val _ = cv_trans compile_decs_thm

val _ = cv_auto_trans source_to_flatTheory.compile_prog_def

(* flat_pattern *)

Definition compile_pat_bindings_clocked_def:
  compile_pat_bindings_clocked _ _ _ [] exp = (LN, exp) /\
  compile_pat_bindings_clocked 0 _ _ m  exp = (LN, exp) /\
  compile_pat_bindings_clocked (SUC ck) t i ((Pany, _, _) :: m) exp =
    compile_pat_bindings_clocked ck t i m exp /\
  compile_pat_bindings_clocked (SUC ck) t i ((Pvar s, k, x) :: m) exp = (
    let (spt, exp2) = compile_pat_bindings_clocked ck t i m exp in
    (insert k () spt, Let t (SOME s) x exp2)) /\
  compile_pat_bindings_clocked (SUC ck) t i ((Plit _, _, _) :: m) exp =
    compile_pat_bindings_clocked ck t i m exp /\
  compile_pat_bindings_clocked (SUC ck) t i ((Pcon _ ps, k, x) :: m) exp = (
    let j_nms = MAP (\(j, p). let k = i + 1 + j in
        let nm = enc_num_to_name k in
        ((j, nm), (p, k, Var_local t nm))) (enumerate 0 ps) in
    let (spt, exp2) = compile_pat_bindings_clocked ck t (i + 2 + LENGTH ps)
        (MAP SND j_nms ++ m) exp in
    let j_nms_used = FILTER (\(_, (_, k, _)). IS_SOME (lookup k spt)) j_nms in
    let exp3 = FOLDR (\((j, nm), _) exp.
        flatLang$Let t (SOME nm) (App t (El j) [x]) exp) exp2 j_nms_used in
    let spt2 = if NULL j_nms_used then spt else insert k () spt in
    (spt2, exp3)) /\
  compile_pat_bindings_clocked (SUC ck) t i ((Pas p v, k, x) :: m) exp = (
    let nm = enc_num_to_name (i + 1) in
    let (spt, exp2) = compile_pat_bindings_clocked ck t (i + 2)
                      ((p, i + 1, Var_local t nm) :: m) exp in
    (insert k () spt, Let t (SOME v) x
                            (Let t (SOME nm) (Var_local t v) exp2))) /\
  compile_pat_bindings_clocked (SUC ck) t i ((Pref p, k, x) :: m) exp = (
    let nm = enc_num_to_name (i + 1) in
    let (spt, exp2) = compile_pat_bindings_clocked ck t (i + 2)
        ((p, i + 1, Var_local t nm) :: m) exp in
    (insert k () spt, Let t (SOME nm) (App t (El 0) [x]) exp2))
End

val pre = cv_auto_trans_pre "" (compile_pat_bindings_clocked_def
                               |> PURE_REWRITE_RULE[ELIM_UNCURRY])

Theorem compile_pat_bindings_clocked_pre[cv_pre,local]:
  ∀v0 v1 v2 v exp. compile_pat_bindings_clocked_pre v0 v1 v2 v exp
Proof
  ho_match_mp_tac compile_pat_bindings_clocked_ind >>
  rw[] >>
  rw[Once $ fetch "-" "compile_pat_bindings_clocked_pre_cases"] >>
  gvs[ELIM_UNCURRY]
QED

Theorem compile_pat_bindings_thm:
  ∀n t i m exp.
  SUM (MAP (pat_size o FST) m) + LENGTH m ≤ n ⇒
  compile_pat_bindings_clocked n t i m exp = compile_pat_bindings t i m exp
Proof
  ho_match_mp_tac compile_pat_bindings_clocked_ind >>
  rw[compile_pat_bindings_clocked_def,flat_patternTheory.compile_pat_bindings_def,
     UNCURRY_eq_pair,PULL_EXISTS
    ]
  >- metis_tac[FST,SND,PAIR]
  >> (PRED_ASSUM is_imp mp_tac >>
      impl_tac
      >- (gvs[list_size_SUM_MAP,SUM_APPEND,
              LENGTH_enumerate, MAP_enumerate_MAPi, flat_patternTheory.MAPi_eq_MAP,
              ADD1,o_DEF,MAP_MAP_o]) >>
      strip_tac >>
      gvs[] >>
      metis_tac[FST,SND,PAIR])
QED

Theorem compile_pat_bindings_clocked_eq:
  compile_pat_bindings t i m exp = compile_pat_bindings_clocked (SUM (MAP (pat_size o FST) m) + LENGTH m) t i m exp
Proof
 irule $ GSYM compile_pat_bindings_thm >> rw[]
QED

Definition pat_size_alt_def:
  pat_size_alt flatLang$Pany = 0 ∧
  pat_size_alt (Pvar s) = 1 + mlstring_size s ∧
  pat_size_alt (Plit l) = 1 + lit_size l ∧
  pat_size_alt (Pcon c ps) =
    1 + (option_size
           (pair_size (λx. x)
              (option_size
                 (pair_size (λx. x) (list_size (pair_size (λx. x) (λx. x))))))
           c + pat_sizes_alt ps) ∧
  pat_size_alt (Pas p s) = 1 + (pat_size_alt p + mlstring_size s) ∧
  pat_size_alt (Pref p) = 1 + pat_size_alt p ∧
  pat_sizes_alt [] = 0 ∧
  pat_sizes_alt (p::ps) = 1 + (pat_size_alt p + pat_sizes_alt ps)
End

Theorem pat_size_alt_thm:
  (∀p. pat_size_alt p = pat_size p) ∧
  (∀ps. pat_sizes_alt ps = list_size pat_size ps)
Proof
  ho_match_mp_tac pat_size_alt_ind >> rw[pat_size_alt_def]
QED

val _ = cv_auto_trans pat_size_alt_def;

val _ = cv_trans $ GSYM $ cj 1 pat_size_alt_thm;

val _ = cv_auto_trans compile_pat_bindings_clocked_eq

Definition naive_pattern_match_clocked_def:
  naive_pattern_match_clocked 0 t xs = Bool t T /\
  naive_pattern_match_clocked (SUC ck) t [] = Bool t T /\
  naive_pattern_match_clocked (SUC ck) t ((flatLang$Pany, _) :: mats) = naive_pattern_match_clocked ck t mats
  /\
  naive_pattern_match_clocked (SUC ck) t ((Pvar _, _) :: mats) = naive_pattern_match_clocked ck t mats /\
  naive_pattern_match_clocked (SUC ck) t ((Plit l, v) :: mats) = SmartIf t
    (App t (Src Equality) [v; Lit t l]) (naive_pattern_match_clocked ck t mats) (Bool t F) /\
  naive_pattern_match_clocked (SUC ck) t ((Pcon NONE ps, v) :: mats) =
    naive_pattern_match_clocked ck t (MAPi (\i p. (p, App t (El i) [v])) ps ++ mats) /\
  naive_pattern_match_clocked (SUC ck) t ((Pas p i, v) :: mats) =
    naive_pattern_match_clocked ck t ((p, v) :: mats) /\
  naive_pattern_match_clocked (SUC ck) t ((Pcon (SOME stmp) ps, v) :: mats) =
    SmartIf t (App t (TagLenEq (encode_ctor_tag (FST stmp) (OPTION_MAP FST (SND stmp))) (LENGTH ps)) [v])
      (naive_pattern_match_clocked ck t (MAPi (\i p. (p, App t (El i) [v])) ps ++ mats))
      (Bool t F)
  /\
  naive_pattern_match_clocked (SUC ck) t ((Pref p, v) :: mats) =
    naive_pattern_match_clocked ck t ((p, App t (El 0) [v]) :: mats)
End

val pre = cv_auto_trans_pre "" naive_pattern_match_clocked_def

Theorem naive_pattern_match_clocked_pre[cv_pre]:
  ∀v0 t v. naive_pattern_match_clocked_pre v0 t v
Proof
  ho_match_mp_tac naive_pattern_match_clocked_ind >>
  rw[] >> rw[Once $ fetch "-" "naive_pattern_match_clocked_pre_cases"] >>
  gvs[MAPi_eq_list_mapi]
QED

Theorem naive_pattern_match_clocked_thm:
  ∀ck t xs. SUM (MAP (pat_size o FST) xs) + LENGTH xs ≤ ck ⇒
  naive_pattern_match_clocked ck t xs = naive_pattern_match t xs
Proof
  ho_match_mp_tac naive_pattern_match_clocked_ind >>
  rw[naive_pattern_match_clocked_def,flat_patternTheory.naive_pattern_match_def] >>
  (PRED_ASSUM is_imp mp_tac >>
   impl_tac
   >- (gvs[list_size_SUM_MAP,SUM_APPEND,
           LENGTH_enumerate, MAP_enumerate_MAPi, flat_patternTheory.MAPi_eq_MAP,
           ADD1,o_DEF,MAP_MAP_o]) >>
   strip_tac >>
   gvs[] >>
   metis_tac[FST,SND,PAIR])
QED

Theorem naive_pattern_matched_clocked_eq:
  naive_pattern_match t xs = naive_pattern_match_clocked (SUM (MAP (pat_size o FST) xs) + LENGTH xs) t xs
Proof
  irule $ GSYM naive_pattern_match_clocked_thm >> rw[]
QED

val _ = cv_auto_trans naive_pattern_matched_clocked_eq

Definition encode_pat_alt_def:
  encode_pat_alt (flatLang$Pany) = pattern_semantics$Any /\
  encode_pat_alt (Plit l) = Lit l /\
  encode_pat_alt (Pvar _) = Any /\
  encode_pat_alt (flatLang$Pcon stmp ps) = Cons
    (case stmp of NONE => NONE
      | SOME (i, NONE) => SOME (encode_ctor_tag i NONE, NONE)
      | SOME (i, SOME (ty, ctors)) =>
          SOME (encode_ctor_tag i (SOME ty),
            SOME (MAP (\(tag,arity). (encode_ctor_tag tag (SOME ty),arity)) ctors)))
    (encode_pats_alt ps) /\
  encode_pat_alt (Pas p v) = encode_pat_alt p /\
  encode_pat_alt (Pref p) = Ref (encode_pat_alt p) ∧
  encode_pats_alt [] = [] ∧
  encode_pats_alt (x::xs) = encode_pat_alt x::encode_pats_alt xs
End

Theorem encode_pat_alt_thm:
  (∀p. encode_pat_alt p = encode_pat p) ∧
  (∀ps. encode_pats_alt ps = MAP encode_pat ps)
Proof
  ho_match_mp_tac encode_pat_alt_ind >>
  rw[encode_pat_alt_def,flat_patternTheory.encode_pat_def]
QED

val _ = cv_auto_trans encode_pat_alt_def

val _ = cv_trans $ GSYM $ cj 1 encode_pat_alt_thm

val _ = cv_trans pattern_exhTheory.mk_refs_def;
val _ = cv_trans pattern_exhTheory.mk_conses_def;
val _ = cv_trans pattern_exhTheory.add_head_def;
val _ = cv_trans pattern_exhTheory.mk_prods_def;
val _ = cv_trans pattern_exhTheory.expand_def;

val _ = cv_auto_trans pattern_exhTheory.exh_rows_eq;

val _ = cv_auto_trans pattern_compTheory.pat_to_guard_def

val _ = cv_auto_trans flat_patternTheory.compile_pats_def

val _ = cv_trans_rec flat_patternTheory.sum_string_ords_def
  (wf_rel_tac ‘measure $ λ(x,y). cv_size(cv_mlstring_strlen y) - cv_size x’ >>
   cv_termination_tac >>
   gvs[cvTheory.c2b_def,oneline cvTheory.cv_lt_def0,AllCaseEqs(),
       oneline cvTheory.b2c_def])

val pre = cv_trans_pre "" flat_patternTheory.dec_name_to_num_def

Theorem flat_pattern_dec_name_to_num_pre[cv_pre]:
  ∀name. flat_pattern_dec_name_to_num_pre name
Proof
  rw[fetch "-" "flat_pattern_dec_name_to_num_pre_cases"] >>
  Cases_on ‘name’ >> gvs[]
QED

Definition compile_exp_alt_def:
  (compile_exp_alt cfg (Var_local t vid) =
    (dec_name_to_num vid, F, Var_local t vid)) /\
  (compile_exp_alt cfg (Raise t x) =
    let (i, sg, y) = compile_exp_alt cfg x in
    (i, sg, Raise t y)) /\
  (compile_exp_alt cfg (Handle t x ps) =
    let (i, sgx, y) = compile_exp_alt cfg x in
    let (j, sgp, ps2) = compile_match_alt cfg ps in
    let k = MAX i j + 2 in
    let nm = enc_num_to_name k in
    let v = Var_local t nm in
    let r = Raise t v in
    let exp = compile_pats cfg sgp t k v r ps2 in
    (k, sgx \/ sgp, Handle t y [(Pvar nm, exp)])) /\
  (compile_exp_alt cfg (Con t ts xs) =
    let (i, sg, ys) = compile_exp_alts_alt cfg (REVERSE xs) in
    (i, sg, Con t ts (REVERSE ys))) /\
  (compile_exp_alt cfg (Fun t vs x) =
    let (i, sg, y) = compile_exp_alt cfg x in
    (i, sg, Fun t vs y)) /\
  (compile_exp_alt cfg (App t op xs) =
    let (i, sg, ys) = compile_exp_alts_alt cfg (REVERSE xs) in
    (i, sg \/ op_sets_globals op, App t op (REVERSE ys))) /\
  (compile_exp_alt cfg (Mat t x ps) =
    let (i, sgx, y) = compile_exp_alt cfg x in
    let (j, sgp, ps2) = compile_match_alt cfg ps in
    let k = MAX i j + 2 in
    let nm = enc_num_to_name k in
    let v = Var_local t nm in
    let r = Raise t (Con t (SOME (bind_tag, NONE)) []) in
    let exp = compile_pats cfg sgp t k v r ps2 in
    (k, sgx \/ sgp, Let t (SOME nm) y exp)) /\
  (compile_exp_alt cfg (Let t v x1 x2) =
    let (i, sg1, y1) = compile_exp_alt cfg x1 in
    let (j, sg2, y2) = compile_exp_alt cfg x2 in
    let k = (case v of NONE => 0 | SOME vid => dec_name_to_num vid) in
    (MAX i (MAX j k), sg1 \/ sg2, Let t v y1 y2)) /\
  (compile_exp_alt cfg (flatLang$Letrec t fs x) =
    let ys = compile_letexps_alt cfg fs in
    let (i, sgx, y) = compile_exp_alt cfg x in
    let j = MAX_LIST (MAP (\(_,_,(j,_,_)). j) ys) in
    let sgfs = EXISTS (\(_,_,(_,sg,_)). sg) ys in
    let fs2 = MAP (\(a, b, (_, _, exp)). (a, b, exp)) ys in
    (MAX i j, sgfs \/ sgx, flatLang$Letrec t fs2 y)) /\
  (compile_exp_alt cfg (If t x1 x2 x3) =
    let (i, sg1, y1) = compile_exp_alt cfg x1 in
    let (j, sg2, y2) = compile_exp_alt cfg x2 in
    let (k, sg3, y3) = compile_exp_alt cfg x3 in
    (MAX i (MAX j k), sg1 \/ sg2 \/ sg3, SmartIf t y1 y2 y3)) /\
  (compile_exp_alt cfg (flatLang$Tick t x) =
    let (i, sg, y) = compile_exp_alt cfg x in
    (i, sg, flatLang$Tick t y)) /\
  (compile_exp_alt cfg exp = (0, F, exp)) /\
  (compile_exp_alts_alt cfg [] = (0, F, [])) /\
  (compile_exp_alts_alt cfg (x::xs) =
    let (i, sgx, y) = compile_exp_alt cfg x in
    let (j, sgy, ys) = compile_exp_alts_alt cfg xs in
    (MAX i j, sgx \/ sgy, y :: ys)) /\
  (compile_letexps_alt cfg [] = []) ∧
  (compile_letexps_alt cfg ((a,b,c)::xs) =
   (a,b,compile_exp_alt cfg c)::compile_letexps_alt cfg xs) ∧
  (compile_match_alt cfg [] = (0, F, [])) /\
  (compile_match_alt cfg ((p, x)::ps) =
    let (i, sgx, y) = compile_exp_alt cfg x in
    let j = max_dec_name (pat_bindings p) in
    let (k, sgp, ps2) = compile_match_alt cfg ps in
    (MAX i (MAX j k), sgx \/ sgp, ((p, y) :: ps2)))
End

val pre = cv_auto_trans_pre_rec "" compile_exp_alt_def
  (WF_REL_TAC `measure (\x. case x of INL (_, x) => cv_size x
                                   | INR (INL (_, xs)) => cv_size xs
                                   | INR (INR (INL (_, ps))) => cv_size ps
                                   | INR (INR (INR (_, ps))) => cv_size ps)` >>
   cv_termination_tac >>
   irule LESS_EQ_LESS_TRANS >>
   irule_at (Pos last) cv_REVERSE_size >>
   rw[])

Theorem compile_exp_alt_pre[cv_pre]:
  (∀cfg v. compile_exp_alt_pre cfg v) ∧
  (∀cfg v. compile_exp_alts_alt_pre cfg v) ∧
  (∀cfg v. compile_letexps_alt_pre cfg v) ∧
  (∀cfg v. compile_match_alt_pre cfg v)
Proof
  ho_match_mp_tac compile_exp_alt_ind >>
  rw[] >>
  rw[Once $ fetch "-" "compile_exp_alt_pre_cases"]
QED

Theorem compile_exp_alt_thm:
  (∀cfg exp. compile_exp_alt cfg exp = compile_exp cfg exp) ∧
  (∀cfg xs. compile_exp_alts_alt cfg xs = compile_exps cfg xs) /\
  (∀cfg xs. compile_letexps_alt cfg xs = MAP (λ(x,y,z). (x,y,compile_exp cfg z)) xs) ∧
  (∀cfg xs. compile_match_alt cfg xs = compile_match cfg xs)
Proof
  ho_match_mp_tac compile_exp_alt_ind >>
  rw[compile_exp_alt_def,flat_patternTheory.compile_exp_def] >>
  rpt(pairarg_tac >> gvs[])
QED

val _ = cv_trans $ GSYM $ cj 1 compile_exp_alt_thm

val _ = cv_trans flat_patternTheory.compile_dec_def

Definition spt_fold_union_def:
  (spt_fold_union acc LN = acc) ∧
  (spt_fold_union acc (LS a) = sptree$union a acc) ∧
  (spt_fold_union acc (BN t1 t2) = spt_fold_union (spt_fold_union acc t1) t2) ∧
  (spt_fold_union acc (BS t1 a t2) = spt_fold_union (union a $ spt_fold_union acc t1) t2)
End

Theorem spt_fold_union_thm:
  ∀acc t. spt_fold_union acc t = spt_fold union acc t
Proof
  Induct_on ‘t’ >> rw[spt_fold_def,spt_fold_union_def]
QED

val _ = cv_trans spt_fold_union_def

val pre = cv_auto_trans_pre "" (spt_closureTheory.closure_spt_def |> PURE_REWRITE_RULE[GSYM spt_fold_union_thm])

Theorem spt_closure_closure_spt_pre[cv_pre]:
  ∀reachable tree. spt_closure_closure_spt_pre reachable tree
Proof
  ho_match_mp_tac spt_closureTheory.closure_spt_ind >>
  rw[] >> rw[Once pre] >>
  gvs[spt_fold_union_thm]
QED

val pre = cv_trans_pre "" flat_ticksTheory.remove_ticks_exp_def;

Theorem flat_ticks_remove_ticks_exp_pre[cv_pre,local]:
  (∀v. flat_ticks_remove_ticks_exp_pre v) ∧
  (∀v. flat_ticks_remove_ticks_exps_pre v) ∧
  (∀v. flat_ticks_remove_ticks_pes_pre v) ∧
  (∀v. flat_ticks_remove_ticks_funs_pre v)
Proof
  ho_match_mp_tac flat_ticksTheory.remove_ticks_exp_ind \\ rw [] \\ simp [Once pre]
QED

val _ = cv_trans flat_ticksTheory.remove_ticks_decs_def;

val _ = cv_auto_trans backendTheory.to_flat_def;
