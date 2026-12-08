(*
   The top-level printing adjustment, as called by the REPL.
*)
Theory printTweaks
Ancestors
  ml_monadBase addPrintVals typeDecToPP infer mlstring_namespaceProps
Libs
  BasicProvers dep_rewrite[qualified]

Definition print_failure_message_def:
  print_failure_message (s:mlstring) =
  Dlet NoLocs Pany (App Opapp [Var (Short «print_pp»);
        (App Opapp [Var (Long «PrettyPrinter» (Short «failure_message»));
            Lit (StrLit s)])])
End

Definition add_err_message_def:
  add_err_message s decs_ext st =
  (* something's gone wrong, try to add a message *)
  let (ienv, inf_st) = st in
  let pmsg = [print_failure_message s] in
  case infer_ds ienv pmsg inf_st of
  | (M_success msg_ienv, inf_st2) =>
        (pmsg ++ decs_ext, (extend_dec_ienv msg_ienv ienv, inf_st2))
  (* if even that fails, skip it *)
  | (M_failure _, _) => (decs_ext, (ienv, inf_st))
End

Definition add_print_from_opts_def:
  add_print_from_opts nm [] (decs_ext, st) =
  add_err_message («exhausted print options for » ^ nm) decs_ext st /\
  add_print_from_opts nm (print_opt :: xs) (decs_ext, st) =
  let (ienv, inf_st) = st in
  case infer_ds ienv [print_opt] inf_st of
  | (M_success ienv2, inf_st2) =>
        (print_opt :: decs_ext, (extend_dec_ienv ienv2 ienv, inf_st2))
  | (M_failure x, _) =>
  let (decs_ext, st) = add_err_message
        («adding val pretty-print: » ^ SND x) decs_ext st in
  add_print_from_opts nm xs (decs_ext, st)
End

(* really just FOLDR but the translator can't get that right *)
Definition add_prints_from_opts_def:
  add_prints_from_opts [] decs_plus_st = decs_plus_st /\
  add_prints_from_opts ((nm, opts) :: xs) decs_plus_st =
  add_prints_from_opts xs (add_print_from_opts nm opts decs_plus_st)
End

Definition add_print_features_def:
  add_print_features st decs =
  let (tn, ienv, next_id) = st in
  let decs2 = add_pp_decs tn.pp_fixes decs in
  case infer_ds ienv decs2 (init_infer_state <| next_id := next_id |>) of
  (M_success decs_ienv, inf_st) =>
  let (prints, tn2) = val_prints tn ienv decs_ienv in
  let ienv2 = extend_dec_ienv decs_ienv ienv in
  let (print_decs_ext, i_st) = add_prints_from_opts prints ([], (ienv2, inf_st)) in
  (M_success (decs2 ++ REVERSE print_decs_ext, (tn2, i_st)))
  | (M_failure x, _) =>
  (* maybe the default pretty-printer decs are the problem *)
  (case infer_ds ienv decs (init_infer_state <| next_id := next_id |>) of
  (M_success ienv3, inf_st3) =>
  let (decs_ext, i_st) = add_err_message («adding type pp funs: » ^ SND x)
        [] (extend_dec_ienv ienv3 ienv, inf_st3) in
  (M_success (decs ++ REVERSE decs_ext, (tn, i_st)))
  | (M_failure x, _) => M_failure x
  )
End

Definition read_next_dec_def:
  read_next_dec =
    [Dlet NoLocs Pany
       (App Opapp
          [App Opderef [Var (Long «Repl» (Short «readNextString»))];
           Con NONE []])]
End

Definition add_print_then_read_def:
  add_print_then_read types decs =
    case add_print_features types decs of
    | M_failure x => M_failure x
    | M_success (new_decs,(tn,ienv,inf_st)) =>
        case infer_ds ienv read_next_dec inf_st of
        | (M_success read_ienv, inf_st2) =>
            (M_success (new_decs ++ read_next_dec,
                      (tn,extend_dec_ienv read_ienv ienv, inf_st2.next_id)))
        | (M_failure x, _) => M_failure x
End

Theorem eq_inf_x[local] =
  ``(v1 with inf_v := v2.inf_v) = v2`` |> REWRITE_CONV [inf_env_component_equality]
    |> GSYM |> MATCH_MP EQ_IMPLIES

Theorem infer_ds_append:
  !xs ys ienv st. infer_ds ienv (xs ++ ys) st =
  (case infer_ds ienv xs st of
    (M_failure x, y) => (M_failure x, y)
  | (M_success ienv2, st2) =>
  (case infer_ds (extend_dec_ienv ienv2 ienv) ys st2 of
    (M_failure x, y) => (M_failure x, y)
  | (M_success ienv3, st3) => (M_success (extend_dec_ienv ienv3 ienv2), st3)
  ))
Proof
  Induct
  >- (
    rw [infer_d_def, st_ex_return_def, extend_dec_ienv_def, msAppendL_units]
    \\ simp [eq_inf_x]
    \\ every_case_tac \\ simp []
  )
  >- (
    rw [infer_d_def, st_ex_return_def, st_ex_bind_def]
    \\ fs [extend_dec_ienv_def, msAppendL_assoc]
    \\ every_case_tac \\ fs [msAppendL_assoc]
  )
QED

Theorem add_err_message_infer:
  add_err_message s decs_ext (extend_dec_ienv ienv init_ienv, inf_st) =
    (decs_ext2, st2) /\
  infer_ds init_ienv (REVERSE decs_ext) init_inf_st = (M_success ienv, inf_st) ==>
  ?ienv_res inf_st2 ienv2.
  st2 = (ienv_res, inf_st2) /\
  infer_ds init_ienv (REVERSE decs_ext2) init_inf_st = (M_success ienv2, inf_st2) /\
  ienv_res = extend_dec_ienv ienv2 init_ienv
Proof
  simp [add_err_message_def]
  \\ every_case_tac
  \\ rw []
  \\ simp [infer_ds_append]
  \\ simp [extend_dec_ienv_def, msAppendL_assoc]
QED

Theorem add_print_from_opts_infer:
  !opts decs_ext ienv inf_st decs_ext2 ienv_res inf_st2.
  add_print_from_opts nm opts (decs_ext, (extend_dec_ienv ienv init_ienv, inf_st)) =
    (decs_ext2, st2) /\
  infer_ds init_ienv (REVERSE decs_ext) init_inf_st = (M_success ienv, inf_st) ==>
  ?ienv_res inf_st2 ienv2.
  st2 = (ienv_res, inf_st2) /\
  infer_ds init_ienv (REVERSE decs_ext2) init_inf_st = (M_success ienv2, inf_st2) /\
  ienv_res = extend_dec_ienv ienv2 init_ienv
Proof
  Induct
  \\ rw [add_print_from_opts_def]
  >- (
    drule_then drule add_err_message_infer
    \\ rw [] \\ simp []
  )
  \\ every_case_tac
  >- (
    gvs []
    \\ simp [infer_ds_append]
    \\ simp [extend_dec_ienv_def, msAppendL_assoc]
  )
  >- (
    rpt (pairarg_tac \\ fs [])
    \\ drule_then drule add_err_message_infer
    \\ rw []
    \\ first_x_assum (drule_then drule)
    \\ simp []
  )
QED

Theorem add_prints_from_opts_infer[local]:
  !opts decs_ext ienv inf_st decs_ext2 st2 ienv_res inf_st2.
  add_prints_from_opts opts
    (decs_ext, (extend_dec_ienv ienv init_ienv, inf_st)) =
    (decs_ext2, st2) /\
  infer_ds init_ienv (REVERSE decs_ext) init_inf_st = (M_success ienv, inf_st) ==>
  ?ienv_res inf_st2 ienv2.
  st2 = (ienv_res, inf_st2) /\
  infer_ds init_ienv (REVERSE decs_ext2) init_inf_st = (M_success ienv2, inf_st2) /\
  ienv_res = extend_dec_ienv ienv2 init_ienv
Proof
  Induct \\ simp [pairTheory.FORALL_PROD, add_prints_from_opts_def] \\ rw [] \\ simp []
  \\ qmatch_asmsub_abbrev_tac `add_prints_from_opts _ tup`
  \\ Cases_on `tup`
  \\ gvs [markerTheory.Abbrev_def, Q.ISPEC `(_, _)` EQ_SYM_EQ]
  \\ drule_then drule add_print_from_opts_infer
  \\ rw []
  \\ first_x_assum (drule_then drule)
  \\ rw []
  \\ simp []
QED

Theorem extend_none[local]:
  extend_dec_ienv <|inf_v := nsEmpty; inf_c := nsEmpty; inf_t := nsEmpty;
                    mv := msEmpty; mc := msEmpty; mt := msEmpty|> ienv = ienv
Proof
  simp [extend_dec_ienv_def, inf_env_component_equality, msAppendL_units]
QED

Theorem add_err_message_infer2[local] = add_err_message_infer
    |> Q.GENL [`decs_ext`, `ienv`, `inf_st`] |> Q.SPEC `[]`
    |> SIMP_RULE (srw_ss ()) [infer_d_def, st_ex_return_def, extend_none]

Theorem add_prints_from_opts_infer2[local] =
    Q.SPECL [`xs`, `[]`] add_prints_from_opts_infer
    |> SIMP_RULE (srw_ss ()) [infer_d_def, st_ex_return_def, extend_none]

Theorem add_print_features_succ:
  add_print_features st decs = (M_success (decs2, st2)) ==>
  ?tn ienv next_id tn2 ienv2 inf_st2.
  st = (tn, ienv, next_id) /\ st2 = (tn2, extend_dec_ienv ienv2 ienv, inf_st2) /\
  infer_ds ienv decs2 (init_infer_state <| next_id := next_id |>) = (M_success ienv2, inf_st2)
Proof
  fs [add_print_features_def]
  \\ rpt (pairarg_tac \\ fs [])
  \\ simp [pairTheory.pair_case_eq, exc_case_eq]
  \\ rw []
  \\ rpt (pairarg_tac \\ fs [])
  \\ gvs []
  \\ (drule add_prints_from_opts_infer2 ORELSE drule add_err_message_infer2)
  \\ rw []
  \\ simp [infer_ds_append]
  \\ simp [extend_dec_ienv_def, msAppendL_assoc]
QED

Theorem add_print_then_read_succ:
  add_print_then_read st decs = (M_success (decs2, st2)) ==>
  ?tn ienv next_id tn2 ienv2 inf_st2.
  st = (tn, ienv, next_id) /\ st2 = (tn2, extend_dec_ienv ienv2 ienv, inf_st2.next_id) /\
  infer_ds ienv decs2 (init_infer_state <| next_id := next_id |>) = (M_success ienv2, inf_st2)
Proof
  fs [add_print_then_read_def,AllCaseEqs()]
  \\ rw []
  \\ drule add_print_features_succ
  \\ strip_tac
  \\ gvs []
  \\ simp [infer_ds_append]
  \\ simp [extend_dec_ienv_def, msAppendL_assoc]
QED

(* preservation of inference invariants will be needed in translation *)
Theorem print_features_infer_st_invs:
  (! env ds st x st2. infer_ds env ds st = (M_success x, st2) /\ P st ==> P st2) ==>
  (! s ds env inf_st x y.
    printTweaks$add_err_message s ds (env, inf_st) = (x, y) /\ P inf_st ==>
        P (SND y))
  /\
  (! opts nm ds env inf_st x y.
  printTweaks$add_print_from_opts nm opts (ds, (env, inf_st)) = (x, y) /\ P inf_st ==>
    P (SND y))
  /\
  (! xs ds env inf_st x y.
  printTweaks$add_prints_from_opts xs (ds, (env, inf_st)) = (x, y) /\ P inf_st ==>
    P (SND y))
  /\
  (! st ds x. printTweaks$add_print_features st ds = M_success x /\
    P (init_infer_state <| next_id := SND (SND st) |>) ==> P (SND (SND (SND x)))
  )
Proof
  disch_tac
  \\ rpt conj_asm1_tac
  >- (
    rw [add_err_message_def]
    \\ every_case_tac
    \\ gvs []
    \\ res_tac
  )
  >- (
    Induct
    \\ simp [pairTheory.FORALL_PROD, add_print_from_opts_def]
    \\ rw [exc_case_eq, pairTheory.pair_case_eq]
    \\ rpt (pairarg_tac \\ fs [])
    \\ TRY (qmatch_asmsub_abbrev_tac `add_print_from_opts _ _ (_, tup) = _`
      \\ Cases_on `tup`)
    \\ res_tac \\ fs []
  )
  >- (
    Induct
    \\ simp [pairTheory.FORALL_PROD, add_prints_from_opts_def]
    \\ rw [exc_case_eq, pairTheory.pair_case_eq]
    \\ qmatch_asmsub_abbrev_tac `add_prints_from_opts _ tup`
    \\ PairCases_on `tup`
    \\ gvs [markerTheory.Abbrev_def, Q.ISPEC `(_, _)` EQ_SYM_EQ]
    \\ res_tac \\ fs []
  )
  >- (
    simp [pairTheory.FORALL_PROD, add_print_features_def]
    \\ rw [exc_case_eq, pairTheory.pair_case_eq]
    \\ rpt (pairarg_tac \\ fs [])
    \\ gvs []
    \\ res_tac
    \\ fs []
  )
QED
