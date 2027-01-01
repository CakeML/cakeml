(*
  The formal semantics of BVI
*)
Theory bviSem
Ancestors
  bvi bvlSem[qualified]
Libs
  preamble

val _ = temp_delsimps ["lift_disj_eq", "lift_imp_disj"]

Overload num_stubs[local] = ``bvl_num_stubs``

Datatype:
  exn_or_ret = Exn bvlSem$v          (* exception *)
             | Ret (bvlSem$v list)   (* multi-value return *)
             | Jump num (bvlSem$v list) (* jump to an enclosing Join *)
End

Type bvi_result = “: (bvlSem$v list, exn_or_ret) semanticPrimitives$result ”

Datatype:
  state =
    <| refs    : num |-> bvlSem$v ref
     ; clock   : num
     ; arch_width : asm$arch_width
     ; global  : num option
     ; compile : 'c -> (num # num # bvi$exp # metadata) list -> (mlstring # word64 list # 'c) option
     ; compile_oracle : num -> 'c # (num # num # bvi$exp # metadata) list
     ; code    : (num # bvi$exp # metadata) num_map
     ; ffi     : 'ffi ffi_state
     ; ptr_eq_oracle : num -> num -> bool |>
End

Definition dec_clock_def:
  dec_clock x s = s with clock := s.clock - x
End

Theorem LESS_EQ_dec_clock[local]:
  r.clock <= (dec_clock x s).clock ==> r.clock <= s.clock
Proof
  SRW_TAC [] [dec_clock_def] \\ DECIDE_TAC
QED

Definition bvi_to_bvl_def:
  (bvi_to_bvl:('c,'ffi) bviSem$state->('c,'ffi) bvlSem$state) s =
    <| refs := s.refs
     ; clock := s.clock
     ; code := map (K ARB) s.code
     ; ffi := s.ffi
     ; ptr_eq_oracle := s.ptr_eq_oracle |>
End

Definition bvl_to_bvi_def:
  (bvl_to_bvi:('c,'ffi) bvlSem$state->('c,'ffi) bviSem$state->('c,'ffi) bviSem$state) s t =
    t with <| refs := s.refs
            ; clock := s.clock
            ; ffi := s.ffi
            ; ptr_eq_oracle := s.ptr_eq_oracle |>
End

Definition finalise_cons_def:
  (finalise_cons (RefPtr b ptr) refs =
    case FLOOKUP refs ptr of
    | SOME (MutBlock tag finalised l c r) =>
        if ~finalised then
          (case finalise_cons c (refs \\ ptr) of
           | SOME (c',refs') => SOME (Block tag (l ++ [c'] ++ r),refs'⟨ptr ↦ MutBlock tag T l c r⟩)
           | NONE => NONE)
        else NONE
    | SOME res => SOME (RefPtr b ptr,refs)
    | NONE => NONE) ∧
  (finalise_cons v refs = SOME (v,refs))
Termination
  wf_rel_tac ‘measure $ CARD o FDOM o SND’
  >> simp [finite_mapTheory.FDOM_DOMSUB, FLOOKUP_DEF]
  >> rw []
  >> Cases_on ‘CARD (FDOM refs)’
  >> rw []
  >- fs[finite_setTheory.fCARD_EQ0]
  >> simp []
End

val s = ``(s:('c,'ffi) bviSem$state)``;

Definition do_app_aux_def:
  do_app_aux op (vs:bvlSem$v list) ^s =
    case (op,vs) of
    | (IntOp (Smallnum smallop),[Number i; Number j]) =>
        (case backendProps$arch_smallnum_app s.arch_width smallop i j of
         | NONE => NONE
         | SOME (INL n) => SOME (SOME (Number n,s))
         | SOME (INR b) => SOME (SOME (Boolv b,s)))
    | (IntOp (IsSmallnum allow_neg),xs) =>
        (case xs of
         | [Number i] => SOME (SOME
             (Boolv (is_smallnum s.arch_width i /\ (allow_neg \/ 0 <= i)),s))
         | _ => NONE)
    | (IntOp (Const i),xs) =>
      if small_enough_int i /\ NULL xs then
        SOME (SOME (Number i, s))
      else NONE
    | (Label l,xs) => (case xs of
                       | [] => if l IN domain s.code then
                                 SOME (SOME (CodePtr l, s))
                               else NONE
                       | _ => NONE)
    | (GlobOp GlobalsPtr,xs) =>
        (case xs of
         | [] => (case s.global of
                  | SOME p => SOME (SOME (RefPtr T p, s))
                  | NONE => NONE)
         | _ => NONE)
    | (GlobOp SetGlobalsPtr,xs) =>
        (case xs of
         | [RefPtr T p] => SOME (SOME (Unit, s with global := SOME p))
         | _ => NONE)
    | (GlobOp (Global n), xs) =>
        (case xs of
         | [] => (case s.global of
                   | SOME ptr =>
                       (case FLOOKUP s.refs ptr of
                        | SOME (ValueArray xs) =>
                            (if n < LENGTH xs
                             then SOME (SOME (EL n xs, s))
                             else NONE)
                        | _ => NONE)
                   | NONE => NONE)
         | _ => NONE)
    | (GlobOp (SetGlobal n), xs) =>
        (case xs of
         | [x] => (case s.global of
                   | SOME ptr =>
                       (case FLOOKUP s.refs ptr of
                        | SOME (ValueArray xs) =>
                            (if n < LENGTH xs
                             then SOME (SOME (Unit, s with refs := s.refs |+
                                               (ptr, ValueArray (LUPDATE x n xs)) ))
                             else NONE)
                        | _ => NONE)
                   | NONE => NONE)
         | _ => NONE)
    | (BlockOp (FromList n), xs) =>
        (case xs of
         | [len;lv] =>
            (case v_to_list lv of
             | SOME vs => if len = Number (& (LENGTH vs))
                          then SOME (SOME (Block n vs, s))
                          else NONE
             | _ => NONE)
         | _ => NONE)
    | (MemOp (RefByte f), xs) =>
        (case xs of
          | [Number i; Number b] =>
            if 0 ≤ i ∧ (∃w:word8. b = & (w2n w)) then
              let ptr = (LEAST ptr. ¬(ptr IN FDOM s.refs)) in
                SOME (SOME (RefPtr T ptr, s with refs := s.refs |+
                  (ptr, ByteArray f (REPLICATE (Num i) (i2w b)))))
            else NONE
          | _ => NONE)
    | (MemOp (MutCons tag i),xs) =>
        (let ptr = (LEAST ptr. ~(ptr IN FDOM s.refs)) in
           if i >= LENGTH xs then NONE else
             let l = TAKE i xs in
             let c = EL i xs in
             let r = DROP (i+1) xs in
             let b = MutBlock tag F l c r in
               SOME (SOME (RefPtr F ptr, (s with refs := s.refs |+ (ptr,b)))))
    | (MemOp UpdateCons,[RefPtr _ ptr; Number i; x]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (MutBlock tag finalised l c r) =>
             if i ≠ & LENGTH l ∨ finalised then NONE else
               SOME (SOME (Unit, s with refs := s.refs |+ (ptr,MutBlock tag F l x r)))
         | _ => NONE)
    | (MemOp FinaliseCons,[x]) =>
        (case finalise_cons x s.refs of
         | SOME (v,refs') => SOME (SOME (v,s with refs := refs'))
         | NONE => NONE)
    | (GlobOp AllocGlobal, _) => NONE
    | (MemOp FromListByte, _) => NONE
    | (MemOp ToListByte, _) => NONE
    | (MemOp ConcatByteVec, _) => NONE
    | _ => SOME NONE
End

Definition do_install_def:
  do_install vs ^s =
      (case vs of
       | [v1;v2;vl2] =>
           (case (v_to_mlstring s.refs v1, v_to_words v2) of
            | (SOME bytes, SOME data) =>
               if vl2 <> Number (& LENGTH data)
               then Rerr(Rabort Rtype_error) else
               let (cfg,progs) = s.compile_oracle 0 in
               let new_oracle = shift_seq 1 s.compile_oracle in
                 if DISJOINT (domain s.code) (set (MAP FST progs)) ∧
                    ALL_DISTINCT (MAP FST progs) then
                 (case s.compile cfg progs, progs of
                  | SOME (bytes',data',cfg'), (k,_)::_ =>
                      if bytes = bytes' ∧ data = data' ∧ FST(new_oracle 0) = cfg' then
                        let s' =
                          s with <|
                             code := union s.code (fromAList progs)
                           ; compile_oracle := new_oracle
                           ; ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle |>
                        in
                          Rval (CodePtr k, s')
                      else Rerr(Rabort Rtype_error)
                  | _ => Rerr(Rabort Rtype_error))
                  else Rerr(Rabort Rtype_error)
            | _ => Rerr(Rabort Rtype_error))
       | _ => Rerr(Rabort Rtype_error))
End

Definition do_app_def:
  do_app op vs ^s =
    if op = Install then do_install vs s else
    case do_app_aux op vs s of
    | NONE => Rerr(Rabort Rtype_error)
    | SOME (SOME (v,t)) => Rval (v,t)
    | SOME NONE => (case bvlSem$do_app op vs (bvi_to_bvl s) of
                    | Rval (v,t) => Rval (v, bvl_to_bvi t s)
                    | Rerr (Rabort a) => Rerr (Rabort a)
                    | Rerr (Rraise v) => Rerr (Rabort Rtype_error : exn_or_ret error_result))
End

Datatype:
  dest_thunk_ret
    = BadRef
    | NotThunk
    | IsThunk thunk_mode v
End

Definition dest_thunk_def:
  dest_thunk (RefPtr b ptr) refs =
    (case FLOOKUP refs ptr of
     | NONE => BadRef
     | SOME (Thunk Evaluated v) =>
         if b then BadRef else IsThunk Evaluated v
     | SOME (Thunk NotEvaluated v) =>
         if b then BadRef else IsThunk NotEvaluated v
     | SOME _ => NotThunk) ∧
  dest_thunk vs refs = NotThunk
End


(* The evaluation is defined as a clocked functional version of
   a conventional big-step operational semantics. *)

Definition fix_clock_def:
  fix_clock s (res,s1) = (res,s1 with clock := MIN s.clock s1.clock)
End

Theorem fix_clock_IMP[local]:
  fix_clock s x = (res,s1) ==> s1.clock <= s.clock
Proof
  Cases_on `x` \\ fs [fix_clock_def] \\ rw [] \\ fs []
QED

(* The semantics of expression evaluation is defined next. For
   convenience of subsequent proofs, the evaluation function is
   defined to evaluate a list of bvi_exp expressions. *)

Definition evaluate_def:
  (evaluate ([],env,s) = (Rval [] : bvi_result,s)) /\
  (evaluate (x::y::xs,env,s) =
     case fix_clock s (evaluate ([x],env,s)) of
     | (Rval v1,s1) =>
         (case evaluate (y::xs,env,s1) of
          | (Rval vs,s2) => (Rval (HD v1::vs),s2)
          | res => res)
     | res => res) /\
  (evaluate ([Var n],env,s) =
     if n < LENGTH env then (Rval [EL n env],s) else (Rerr(Rabort Rtype_error),s)) /\
  (evaluate ([If x1 x2 x3],env,s) =
     case fix_clock s (evaluate ([x1],env,s)) of
     | (Rval vs,s1) =>
          if Boolv T = HD vs then evaluate([x2],env,s1) else
          if Boolv F = HD vs then evaluate([x3],env,s1) else
            (Rerr(Rabort Rtype_error),s1)
     | res => res) /\
  (evaluate ([Let xs x2],env,s) =
     case fix_clock s (evaluate (xs,env,s)) of
     | (Rval vs,s1) => evaluate ([x2],vs++env,s1)
     | res => res) /\
  (evaluate ([Raise x1],env,s) =
     case evaluate ([x1],env,s) of
     | (Rval vs,s) => (Rerr(Rraise (Exn (HD vs))),s)
     | res => res) /\
  (evaluate ([Return xs],env,s) =
     case evaluate (xs,env,s) of
     | (Rval vs,s) => (Rerr(Rraise (Ret vs)),s)
     | res => res) /\
  (evaluate ([Op op xs],env,s) =
     case fix_clock s (evaluate (xs,env,s)) of
     | (Rval vs,s) =>
         (case do_app op (REVERSE vs) s of
          | Rerr e => (Rerr e,s)
          | Rval (v,s) => (Rval [v],s))
     | res => res) /\
  (evaluate ([Tick x],env,s) =
     if s.clock = 0 then (Rerr(Rabort Rtimeout_error),s) else
       evaluate ([x],env,dec_clock 1 s)) /\
  (evaluate ([Force force_loc n],env,s) =
     if ~(n < LENGTH env) then (Rerr(Rabort Rtype_error),s) else
       let thunk_v = EL n env in
         case dest_thunk thunk_v s.refs of
         | BadRef => (Rerr (Rabort Rtype_error),s)
         | NotThunk => (Rerr (Rabort Rtype_error),s)
         | IsThunk Evaluated v => (Rval [v],s)
         | IsThunk NotEvaluated f =>
             (case find_code (SOME force_loc) [thunk_v; f] s.code of
              | NONE => (Rerr(Rabort Rtype_error),s)
              | SOME (args,exp) =>
                  if s.clock = 0 then
                    (Rerr(Rabort Rtimeout_error),s with clock := 0)
                  else
                    (case evaluate ([exp],args,dec_clock 1 s) of
                     | (Rerr(Rraise (Ret _)),s1) => (Rerr(Rabort Rtype_error),s1)
                     | (Rerr(Rraise (Jump _ _)),s1) => (Rerr(Rabort Rtype_error),s1)
                     | res => res))) /\
  (evaluate ([Call ticks dest xs handler],env,s1) =
     if IS_NONE dest /\ IS_SOME handler then (Rerr(Rabort Rtype_error),s1) else
     case fix_clock s1 (evaluate (xs,env,s1)) of
     | (Rval vs,s) =>
         (case find_code dest vs s.code of
          | NONE => (Rerr(Rabort Rtype_error),s)
          | SOME (args,exp) =>
              if (s.clock < ticks + 1) then (Rerr(Rabort Rtimeout_error),s with clock := 0) else
                case fix_clock (dec_clock (ticks+1) s) (evaluate ([exp],args,dec_clock (ticks+1) s)) of
                | (Rerr(Rraise (Exn v)),s) =>
                     (case handler of
                      | SOME x =>
                          (case evaluate ([x],v::env,s) of
                           | (Rerr(Rraise (Ret _)),s1) => (Rerr(Rabort Rtype_error),s1)
                           | res => res)
                      | NONE => (Rerr(Rraise (Exn v)),s))
                | (Rerr(Rraise _),s) => (Rerr(Rabort Rtype_error),s)
                | res => res)
     | res => res) ∧
  (evaluate ([LetCall rets ticks dest xs y],env,s1) =
     case fix_clock s1 (evaluate (xs,env,s1)) of
     | (Rval vs,s) =>
         (case find_code (SOME dest) vs s.code of
          | NONE => (Rerr(Rabort Rtype_error),s)
          | SOME (args,exp) =>
              if (s.clock < ticks + 1) then (Rerr(Rabort Rtimeout_error),s with clock := 0) else
                case fix_clock (dec_clock (ticks+1) s) (evaluate ([exp],args,dec_clock (ticks+1) s)) of
                | (Rval _,s) => (Rerr(Rabort Rtype_error),s)
                | (Rerr(Rraise (Ret ret_vs)),s) =>
                    if LENGTH ret_vs = rets then evaluate ([y],ret_vs ++ env,s)
                    else (Rerr(Rabort Rtype_error),s)
                | (Rerr(Rraise (Jump _ _)),s) => (Rerr(Rabort Rtype_error),s)
                | res => res)
     | res => res) ∧
  (evaluate ([Join n rhs body],env,s1) =
     case fix_clock s1 (evaluate ([body],env,s1)) of
     | (Rerr(Rraise (Jump k vs)),s) =>
         if k ≠ 0 then (Rerr(Rraise (Jump (k-1) vs)),s)
         else if LENGTH vs = n then evaluate ([rhs],vs ++ env,s)
         else (Rerr(Rabort Rtype_error),s)
     | res => res) ∧
  (evaluate ([Exit n xs],env,s) =
     case evaluate (xs,env,s) of
     | (Rval vs,s) => (Rerr(Rraise (Jump n vs)),s)
     | res => res)
Termination
  WF_REL_TAC `(inv_image (measure I LEX measure (list_size exp_size))
                          (\(xs,env,s). (s.clock,xs)))`
  >> rpt strip_tac
  >> simp[dec_clock_def]
  >> imp_res_tac fix_clock_IMP
  >> imp_res_tac LESS_EQ_dec_clock
  >> rw[]
End

val evaluate_ind = theorem"evaluate_ind";

(* We prove that the clock never increases. *)

Theorem do_app_const:
   (bviSem$do_app op args s1 = Rval (res,s2)) ==>
    (s2.clock = s1.clock)
Proof
  SIMP_TAC std_ss [do_app_def,do_install_def]
  \\ IF_CASES_TAC
  THEN1 (ntac 2 (every_case_tac \\ fs [UNCURRY]) \\ rw [] \\ fs [])
  \\ Cases_on `do_app_aux op args s1` \\ fs []
  \\ Cases_on `x` \\ fs [] THEN1
   (every_case_tac \\ fs []
    \\ IMP_RES_TAC bvlSemTheory.do_app_const
    \\ SRW_TAC [] [bvl_to_bvi_def,bvi_to_bvl_def] \\ fs [])
  \\ Cases_on `x'` \\ fs []
  \\ fs [do_app_aux_def]
  \\ BasicProvers.EVERY_CASE_TAC
  \\ fs [LET_DEF] \\ SRW_TAC [] [] \\ fs []
QED

Theorem evaluate_clock:
  ∀xs env s1 vs s2.
    (bviSem$evaluate (xs,env,s1) = (vs,s2)) ==> s2.clock <= s1.clock
Proof
  recInduct evaluate_ind >> rw[evaluate_def] >>
  every_case_tac >> fs[dec_clock_def] >> rw[] >> rfs[] >>
  imp_res_tac fix_clock_IMP >>
  imp_res_tac do_app_const >> fs[]
QED

Theorem fix_clock_evaluate:
   fix_clock s (evaluate (xs,env,s)) = evaluate (xs,env,s)
Proof
  Cases_on `evaluate(xs,env,s)` \\ fs [fix_clock_def]
  \\ imp_res_tac evaluate_clock
  \\ fs [MIN_DEF,theorem "state_component_equality"]
QED


(* Finally, we remove fix_clock from the induction and definition theorems. *)

Theorem evaluate_def[compute,allow_rebind] =
  REWRITE_RULE [fix_clock_evaluate] evaluate_def;

Theorem evaluate_ind[allow_rebind] =
  REWRITE_RULE [fix_clock_evaluate] evaluate_ind;

(* observational semantics *)

Definition initial_state_def:
  initial_state ffi code co cc pe aw k = <|
    clock := k;
    arch_width := aw;
    ffi := ffi;
    code := code;
    compile := cc;
    compile_oracle := co;
    refs := FEMPTY;
    global := NONE;
    ptr_eq_oracle := pe |>
End

Definition semantics_def:
  semantics init_ffi code co cc pe aw start =
  let es = [bvi$Call 0 (SOME start) [] NONE] in
  let init = initial_state init_ffi code co cc pe aw in
    if ∃k e. FST (evaluate (es,[],init k)) = Rerr e ∧ e ≠ Rabort Rtimeout_error
       ∧ (!f. e ≠ Rabort (Rffi_error f))
      then Fail
    else
    case some res.
      ∃k s r outcome.
        evaluate (es,[],init k) = (r,s) ∧
        (case r of
         | Rerr (Rabort (Rffi_error e)) => outcome = FFI_outcome e
         | Rval _ => outcome = Success
         | _ => F) ∧
        res = Terminate outcome s.ffi.io_events
    of SOME res => res
     | NONE =>
       Diverge
         (build_lprefix_lub
           (IMAGE (λk. fromList (SND
              (evaluate (es,[],init k))).ffi.io_events) UNIV))
End

(* clean up *)

val _ = map delete_binding ["evaluate_AUX_def", "evaluate_primitive_def"];
