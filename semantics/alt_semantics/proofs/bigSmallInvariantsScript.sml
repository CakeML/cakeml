(*
  Invariants used in the proof relating the big-step and small-step
  version of the CakeML source semantics.
*)
Theory bigSmallInvariants
Ancestors
  namespace ast semanticPrimitives smallStep bigStep

val _ = numLib.temp_prefer_num();

(* ------ Auxiliary relations for proving big/small step equivalence ------ *)

Inductive evaluate_ctxt:
  evaluate_ctxt ck env s (Craise ()) v (s, Rerr (Rraise v)) ∧

  evaluate_ctxt ck env s (Chandle () pes) v (s, Rval v) ∧

  (evaluate_list ck env s1 es (s2, Rval vs2) ∧
   do_opapp (REVERSE vs2 ++ [v] ++ vs1) = SOME (env',e) ∧
   (ck ⇒ s2.clock ≠ 0) ∧
   (op = Opapp) ∧
   evaluate ck env' (if ck then s2 with clock := s2.clock - 1 else s2) e bv
      ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v bv) ∧

  (evaluate_list T env s1 es (s2, Rval vs2) ∧
   do_opapp (REVERSE vs2 ++ [v] ++ vs1) = SOME (env',e) ∧
   s2.clock = 0 ∧
   (op = Opapp)
      ⇒ evaluate_ctxt T env s1 (Capp op vs1 () es) v
          (s2, Rerr (Rabort Rtimeout_error))) ∧

  (evaluate_list ck env s1 es (s2, Rval vs2) ∧
   (do_opapp (REVERSE vs2 ++ [v] ++ vs1) = NONE) ∧
   (op = Opapp)
      ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v
          (s2, Rerr (Rabort Rtype_error))) ∧

  ((op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op ≠ PtrEq ∧ op ≠ Eval) ∧
   evaluate_list ck env s1 es (s2, Rval vs2) ∧
   do_app (s2.refs,s2.ffi) op (REVERSE vs2 ++ [v] ++ vs1) =
    SOME ((new_refs, new_ffi) ,res)
      ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v
          (s2 with <| ffi := new_ffi; refs := new_refs |>, res)) ∧

  (op = ThunkOp ForceThunk ∧
   evaluate_list ck env s1 es (s2, Rval vs2) ∧
   (dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = BadRef ∨
    dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = NotThunk ∨
    (dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = IsThunk NotEvaluated f ∧
     do_opapp [f; Conv NONE []] = NONE))
    ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v
        (s2, Rerr (Rabort Rtype_error))) ∧

  (op = ThunkOp ForceThunk ∧
   evaluate_list ck env s1 es (s2, Rval vs2) ∧
   dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = IsThunk Evaluated v'
    ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s2, Rval v')) ∧

  (op = ThunkOp ForceThunk ∧
   evaluate_list T env s1 es (s2, Rval vs2) ∧
   dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = IsThunk NotEvaluated f ∧
   do_opapp [f; Conv NONE []] = SOME env_e ∧
   s2.clock = 0
    ⇒ evaluate_ctxt T env s1 (Capp op vs1 () es) v
        (s2, Rerr (Rabort Rtimeout_error))) ∧

  (op = ThunkOp ForceThunk ∧
   evaluate_list ck env s1 es (s2, Rval vs2) ∧
   dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = IsThunk NotEvaluated f ∧
   do_opapp [f; Conv NONE []] = SOME (env', e) ∧
   (ck ⇒ s2.clock ≠ 0) ∧
   evaluate ck env' (if ck then (s2 with clock := s2.clock - 1) else s2) e (s3, Rerr err)
    ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v
        (s3, Rerr err)) ∧

  (op = ThunkOp ForceThunk ∧
   evaluate_list ck env s1 es (s2, Rval vs2) ∧
   dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = IsThunk NotEvaluated f ∧
   do_opapp [f; Conv NONE []] = SOME (env', e) ∧
   (ck ⇒ s2.clock ≠ 0) ∧
   evaluate ck env' (if ck then (s2 with clock := s2.clock - 1) else s2) e (s3, Rval v') ∧
   update_thunk (REVERSE vs2 ++ [v] ++ vs1) s3.refs [v'] = NONE
    ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v
        (s3, Rerr (Rabort Rtype_error))) ∧

  (op = ThunkOp ForceThunk ∧
   evaluate_list ck env s1 es (s2, Rval vs2) ∧
   dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = IsThunk NotEvaluated f ∧
   do_opapp [f; Conv NONE []] = SOME (env', e) ∧
   (ck ⇒ s2.clock ≠ 0) ∧
   evaluate ck env' (if ck then (s2 with clock := s2.clock - 1) else s2) e (s3, Rval v') ∧
   update_thunk (REVERSE vs2 ++ [v] ++ vs1) s3.refs [v'] = SOME refs
    ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v
        (s3 with refs := refs, Rval v')) ∧

  (dest_thunk [v] s1.refs = BadRef ∨
   dest_thunk [v] s1.refs = IsThunk a b ∨
   (dest_thunk [v] s1.refs = NotThunk ∧
    store_assign loc (Thunk Evaluated v) s1.refs = NONE)
    ⇒ evaluate_ctxt ck env s1 (Cforce loc) v (s1, Rerr (Rabort Rtype_error))) ∧

  (dest_thunk [v] s1.refs = NotThunk ∧
   store_assign loc (Thunk Evaluated v) s1.refs = SOME refs
    ⇒ evaluate_ctxt ck env s1 (Cforce loc) v (s1 with refs := refs, Rval v)) ∧

  (op = PtrEq ∧
   evaluate_list ck env s1 es (s2, Rval vs2) ∧
   REVERSE vs2 ++ [v] ++ vs1 = [v1; v2] ∧
   do_eq v1 v2 = Eq_val beq
      ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v
          (s2 with ptr_eq_oracle := (0 =+ shift_seq 1 (s2.ptr_eq_oracle 0)) s2.ptr_eq_oracle,
           Rval (Boolv (beq ∧ s2.ptr_eq_oracle 0 0)))) ∧

  (op = PtrEq ∧
   evaluate_list ck env s1 es (s2, Rval vs2) ∧
   REVERSE vs2 ++ [v] ++ vs1 = [v1; v2] ∧
   do_eq v1 v2 = Eq_type_error
      ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v
          (s2, Rerr (Rabort Rtype_error))) ∧

  (op = PtrEq ∧
   evaluate_list ck env s1 es (s2, Rval vs2) ∧
   LENGTH (REVERSE vs2 ++ [v] ++ vs1) ≠ 2
      ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v
          (s2, Rerr (Rabort Rtype_error))) ∧

  ((op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op ≠ PtrEq) ∧
   evaluate_list ck env s1 es (s2, Rval vs2) ∧
   do_app (s2.refs, s2.ffi) op (REVERSE vs2 ++ [v] ++ vs1) = NONE
      ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v
                      (s2, Rerr (Rabort Rtype_error))) ∧

  (evaluate_list ck env s es (s', Rerr err)
      ⇒ evaluate_ctxt ck env s (Capp op vs () es) v (s', Rerr err)) ∧

  (do_log lop v e2 = SOME (Exp e') ∧
   evaluate ck env s e' bv
      ⇒ evaluate_ctxt ck env s (Clog lop () e2) v bv) ∧

  (do_log lop v e2 = SOME (Val v')
      ⇒ evaluate_ctxt ck env s (Clog lop () e2) v (s, Rval v')) ∧


  (do_log lop v e2 = NONE
      ⇒ evaluate_ctxt ck env s (Clog lop () e2) v (s, Rerr (Rabort Rtype_error))) ∧

  (do_if v e2 e3 = SOME e' ∧
   evaluate ck env s e' bv
      ⇒ evaluate_ctxt ck env s (Cif () e2 e3) v bv) ∧

  (do_if v e2 e3 = NONE
      ⇒ evaluate_ctxt ck env s (Cif () e2 e3) v (s, Rerr (Rabort Rtype_error))) ∧

  (evaluate_match ck env s v pes err_v bv
      ⇒ evaluate_ctxt ck env s (Cmat () pes err_v) v bv) ∧

  (evaluate_match ck env s v pes err_v bv ∧
   can_pmatch_all env.c s.refs (MAP FST pes) v
      ⇒ evaluate_ctxt ck env s (Cmat_check () pes err_v) v bv) ∧


  (¬can_pmatch_all env.c s.refs (MAP FST pes) v
      ⇒ evaluate_ctxt ck env s (Cmat_check () pes err_v) v
          (s, Rerr (Rabort Rtype_error))) ∧

  (evaluate ck (env with v := nsAppend (alist_to_ns binds) env.v) s e bv
      ⇒ evaluate_ctxt ck env s (Cguard () binds e pes mv err_v) (Boolv T) bv) ∧

  (can_pmatch_all env.c s.refs (MAP FST pes) mv ∧
   evaluate_match ck env s mv pes err_v bv
      ⇒ evaluate_ctxt ck env s (Cguard () binds e pes mv err_v) (Boolv F) bv) ∧

  (v ≠ Boolv T ∧
   (v = Boolv F ⇒ ¬can_pmatch_all env.c s.refs (MAP FST pes) mv)
      ⇒ evaluate_ctxt ck env s (Cguard () binds e pes mv err_v) v
          (s, Rerr (Rabort Rtype_error))) ∧

  (evaluate ck (env with <| v := (nsOptBind n v env.v) |>) s e2 bv
      ⇒ evaluate_ctxt ck env s (Clet n () e2) v bv) ∧

  (do_con_check env.c cn (LENGTH vs + LENGTH es + 1) ∧
   build_conv env.c cn (REVERSE vs' ++ [v] ++ vs) = SOME v' ∧
   evaluate_list ck env s1 es (s2, Rval vs')
      ⇒ evaluate_ctxt ck env s1 (Ccon cn vs () es) v (s2, Rval v')) ∧

  (¬do_con_check env.c cn (LENGTH vs + LENGTH es + 1)
      ⇒ evaluate_ctxt ck env s (Ccon cn vs () es) v (s, Rerr (Rabort Rtype_error))) ∧

  (do_con_check env.c cn (LENGTH vs + LENGTH es + 1) ∧
   evaluate_list ck env s es (s', Rerr err)
      ⇒ evaluate_ctxt ck env s (Ccon cn vs () es) v (s', Rerr err)) ∧

  evaluate_ctxt ck env s (Ctannot () t) v (s, Rval v) ∧

  evaluate_ctxt ck env s (Clannot () l) v (s, Rval v) ∧

  (check_shape env.c sa v
     ⇒ evaluate_ctxt ck env s (Cassert () sa) v (s, Rval v)) ∧

  (¬check_shape env.c sa v
     ⇒ evaluate_ctxt ck env s (Cassert () sa) v
         (s, Rerr (Rabort Rtype_error)))
End

Inductive evaluate_ctxts:
  evaluate_ctxts ck s [] res (s, res) ∧

  (evaluate_ctxt ck env s1 c v (s2, res) ∧
   evaluate_ctxts ck s2 cs res bv
      ⇒ evaluate_ctxts ck s1 ((c,env)::cs) (Rval v) bv) ∧

  (evaluate_ctxts ck s cs (Rerr err) bv ∧
  ((∀pes. c ≠ Chandle () pes) ∨ (∀v. err ≠ Rraise v))
      ⇒ evaluate_ctxts ck s ((c,env)::cs) (Rerr err) bv) ∧

  (¬can_pmatch_all env.c s.refs (MAP FST pes) v ∧
   evaluate_ctxts ck s cs (Rerr (Rabort Rtype_error)) res2
      ⇒ evaluate_ctxts ck s ((Chandle () pes,env)::cs) (Rerr (Rraise v)) res2) ∧

  (evaluate_match ck env s v pes v (s', res1) ∧
   can_pmatch_all env.c s.refs (MAP FST pes) v ∧
   evaluate_ctxts ck s' cs res1 res2
      ⇒ evaluate_ctxts ck s ((Chandle () pes,env)::cs) (Rerr (Rraise v)) res2)
End

Inductive evaluate_state:
  (evaluate ck env (s:'a state with clock := clk) e (st:'a state, res) ∧
  evaluate_ctxts ck st c res bv
      ⇒ evaluate_state ck (env, s, Exp e, c) bv) ∧

  (evaluate_ctxts ck (s with clock := clk) c (Rval v) bv
      ⇒ evaluate_state ck (env, s, Val v, c) bv) ∧

  (evaluate_ctxts ck (s with clock := clk) c (Rerr (Rraise v)) bv
      ⇒ evaluate_state ck (env, s, Exn v, c) bv)
End

Definition lift_dec_result_def:
  lift_dec_result mn (Rval env) = Rval (lift_dec_env mn env) ∧
  lift_dec_result mn (Rerr r) = Rerr r
End

Inductive evaluate_dec_ctxt:
  (evaluate_decs ck (env' +++ env +++ benv) s ds (s',r)
    ⇒ evaluate_dec_ctxt ck benv s (Cdmod mn env ds) env'
        (s', lift_dec_result mn (combine_dec_result (env' +++ env) r))) ∧

  (evaluate_decs ck (env' +++ lenv +++ benv) s lds (ls, Rerr err)
    ⇒ evaluate_dec_ctxt ck benv s (CdlocalL lenv lds gds) env' (ls, Rerr err)) ∧

  (evaluate_decs ck (env' +++ lenv +++ benv) s lds (ls, Rval lenv') ∧
   evaluate_decs ck (lenv' +++ env' +++ lenv +++ benv) ls gds (gs, r)
    ⇒ evaluate_dec_ctxt ck benv s (CdlocalL lenv lds gds) env' (gs, r)) ∧

  (evaluate_decs ck (env' +++ genv +++ lenv +++ benv) s gds (gs, r)
    ⇒ evaluate_dec_ctxt ck benv s (CdlocalG lenv genv gds) env'
        (gs, combine_dec_result (env' +++ genv) r))
End

Inductive evaluate_dec_ctxts:
  evaluate_dec_ctxts ck benv s [] r (s, r) ∧

  (evaluate_dec_ctxt ck (collapse_env benv cs) s1 c env (s2, r) ∧
   evaluate_dec_ctxts ck benv s2 cs r res
    ⇒ evaluate_dec_ctxts ck benv s1 (c::cs) (Rval env) res) ∧

  (evaluate_dec_ctxts ck benv s cs (Rerr err) (s, Rerr err))
End

Inductive evaluate_dec_state:
  (evaluate_dec_ctxts ck benv (st with clock := clk) dcs (Rval env) res
    ⇒ evaluate_dec_state ck benv (st, Env env, dcs) res) ∧

  (evaluate_dec ck (collapse_env benv dcs) (st with clock := clk) d (st',r) ∧
   evaluate_dec_ctxts ck benv st' dcs r res
    ⇒ evaluate_dec_state ck benv (st, Decl d, dcs) res) ∧

  (evaluate_state ck (env, st, ev, cs) (st', Rerr err)
    ⇒ evaluate_dec_state ck benv (st, ExpVal env ev cs locs pat, dcs) (st', Rerr err)) ∧

  (evaluate_state ck (env, st, ev, cs) (st', Rval v) ∧
   (ALL_DISTINCT (pat_bindings pats) ⇒
      pmatch (collapse_env benv dcs).c st'.refs pats v [] = Match_type_error)
    ⇒ evaluate_dec_state ck benv (st, ExpVal env ev cs locs pats, dcs)
        (st', Rerr (Rabort Rtype_error))) ∧

  (evaluate_state ck (env, st, ev, cs) (st', Rval v) ∧
   ALL_DISTINCT (pat_bindings pats) ∧
   pmatch (collapse_env benv dcs).c st'.refs pats v [] = No_match
    ⇒ evaluate_dec_state ck benv (st, ExpVal env ev cs locs pats, dcs)
        (st', Rerr (Rraise bind_exn_v))) ∧

  (evaluate_state ck (env, st, ev, cs) (st', Rval v) ∧
   ALL_DISTINCT (pat_bindings pats) ∧
   pmatch (collapse_env benv dcs).c st'.refs pats v [] = Match new_vals ∧
   evaluate_dec_ctxts ck benv st' dcs
    (Rval <| v := alist_to_ns new_vals; c := nsEmpty |>) res
    ⇒ evaluate_dec_state ck benv (st, ExpVal env ev cs locs pats, dcs) res)
End


