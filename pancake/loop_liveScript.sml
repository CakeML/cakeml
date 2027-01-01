(*
  Liveness analysis for loopLang.
*)
Theory loop_live
Ancestors
  loopLang loop_call
Libs
  preamble


Definition vars_of_exp_def:
  vars_of_exp (loopLang$Var v) l = l |+ (v,()) ∧
  vars_of_exp (Const _) l = l ∧
  vars_of_exp (BaseAddr) l = l ∧
  vars_of_exp (TopAddr) l = l ∧
  vars_of_exp (Lookup _) l = l ∧
  vars_of_exp (Load a) l = vars_of_exp a l ∧
  vars_of_exp (Op x vs) l = vars_of_exp_list vs l ∧
  vars_of_exp (Shift _ x y) l = vars_of_exp x (vars_of_exp y l) ∧
  vars_of_exp_list xs l =
    (case xs of [] => l
     | (x::xs) => vars_of_exp x (vars_of_exp_list xs l))
Termination
  WF_REL_TAC ‘measure (λx. case x of INL (x,_) => exp_size x
                                   | INR (x,_) => list_size (exp_size) x)’
End

Theorem size_mk_BN:
  ∀t1 t2. size (mk_BN t1 t2) = size (BN t1 t2)
Proof
  Cases \\ Cases \\ fs [mk_BN_def,size_def]
QED

Theorem size_mk_BS:
  ∀t1 t2 x. size (mk_BS t1 x t2) = size (BS t1 x t2)
Proof
  Cases \\ Cases \\ fs [mk_BS_def,size_def]
QED

Theorem size_inter:
  ∀l1 l2. size (inter l1 l2) <= size l1
Proof
  Induct \\ fs [inter_def]
  \\ Cases_on ‘l2’ \\ fs [size_mk_BN,size_mk_BS]
  \\ rewrite_tac [ADD_ASSOC,DECIDE “m+1≤n+1 ⇔ m ≤ n:num”]
  \\ metis_tac [DECIDE “n1 ≤ m1 ∧ n2 ≤ m2 ⇒ n1+n2 ≤ m1+m2:num ∧  n1+n2 ≤ m1+m2+1”]
QED


Definition arith_vars:
  arith_vars (LLongMul r1 r2 r3 r4) l =
  (l \\ r2 \\ r1) |+ (r4,()) |+ (r3,()) ∧
  arith_vars (LDiv r1 r2 r3) l = (l \\ r1) |+ (r3,()) |+ (r2,()) ∧
  arith_vars (LLongDiv r1 r2 r3 r4 r5) l =
  (l \\ r2 \\ r1) |+ (r5,()) |+ (r4,()) |+ (r3,())
End

(* This optimisation shrinks all cutsets and also deletes assignments
   to unused variables. The Loop case is the interesting one: an
   auxiliary function is used to find a fixed-point. *)

Definition shrink_def:
  (shrink (lt:((num |-> unit) # (num |-> unit)) list) (Seq p1 p2) l =
     let (p2,l) = shrink lt p2 l in
     let (p1,l) = shrink lt p1 l in
       (Seq p1 p2, l)) /\
  (shrink lt (Loop live_in body live_out) l =
     let l2 = FINTER live_out l in
     let bex = FUNION live_in l2 in
       case fixedpoint lt live_in FEMPTY l2 body of
       | SOME (body,l0) =>
           (let l = FINTER live_in l0 in (Loop l body l2, l))
       | NONE => let (b,_) = shrink ((live_in,l2)::lt) body bex in
                   (Loop live_in b l2, live_in)) /\
  (shrink lt (If x1 x2 x3 p1 p2 l1) l =
     let l = FINTER l l1 in
     let (p1,l1) = shrink lt p1 l in
     let (p2,l2) = shrink lt p2 l in
     let l3 = (case x3 of Reg r => FEMPTY |+ (r,()) | _ => FEMPTY) in
       (If x1 x2 x3 p1 p2 l, FUNION l3 (FUNION l1 l2) |+ (x2,()))) /\
  (shrink lt (Mark p1) l = shrink lt p1 l) /\
  (shrink lt (Break n) l =
     (Break n, case oEL n lt of SOME (_, brk) => brk | NONE => FEMPTY)) /\
  (shrink lt (Continue n) l =
     (Continue n, case oEL n lt of SOME (cont, _) => cont | NONE => FEMPTY)) /\
  (shrink lt Fail l = (Fail,FEMPTY)) /\
  (shrink lt Skip l = (Skip,l)) /\
  (shrink lt (Return vs) l = (Return vs, fmap_list_insert vs FEMPTY)) /\
  (shrink lt (Raise v) l = (Raise v, FEMPTY |+ (v,()))) /\
  (shrink lt (Arith arith) l =
   (Arith arith, arith_vars arith l)
  ) ∧
  (* TODO: should we also do DCE for Primitive here, like the Assign case
     below does? *)
  (shrink b (Primitive lhss pop rhss) l =
   (Primitive lhss pop rhss, fmap_list_insert rhss (fmap_list_delete lhss l))) ∧
  (shrink lt (LocValue n m) l =
     case FLOOKUP l n of
     | NONE => (Skip,l)
     | SOME _ => (LocValue n m, l \\ n)) ∧
  (shrink lt (Assign n x) l =
     case FLOOKUP l n of
     | NONE => (Skip,l)
     | SOME _ => (Assign n x, vars_of_exp x (l \\ n))) ∧
  (shrink lt (ShMem op r ad) l =
   (ShMem op r ad, (*case lookup r l of
                     NONE => l
                   | _ => if is_load op
                          then vars_of_exp ad (insert r () l)
                          else l)*)
  vars_of_exp ad (l |+ (r,())))) ∧
  (shrink lt (Store e n) l =
    (Store e n, vars_of_exp e (l |+ (n,())))) ∧
  (shrink lt (SetGlobal name e) l =
    (SetGlobal name e, vars_of_exp e l)) ∧
  (shrink lt (Call ret dest args handler) l =
     let a = fmap_list_insert args FEMPTY in
     case ret of
     | NONE => (Call NONE dest args NONE, FUNION a l)
     | SOME (ns,l1) =>
        case handler of
        | NONE => let l3 = (fmap_list_delete ns (FINTER l l1)) in
                    (Call (SOME (ns,l3)) dest args NONE, FUNION a l3)
        | SOME (e,h,r,live_out) =>
            let (r,l2) = shrink lt r l in
            let (h,l3) = shrink lt h l in
            let l1 = FINTER l1 (FUNION (fmap_list_delete ns l2) (l3 \\ e)) in
              (Call (SOME (ns,l1)) dest args (SOME (e,h,r,FINTER l live_out)),
               FUNION a l1)) ∧
  (shrink lt (FFI n r1 r2 r3 r4 l1) l =
   (FFI n r1 r2 r3 r4 (FINTER l1 l),
      FINTER l1 l |+ (r4,()) |+ (r3,()) |+ (r2,()) |+ (r1,()))) ∧
  (shrink lt (Load32 x y) l =
    (Load32 x y, (l \\ y) |+ (x,()))) ∧
  (shrink lt (LoadByte x y) l =
    (LoadByte x y, (l \\ y) |+ (x,()))) ∧
  (shrink lt (Store32 x y) l =
    (Store32 x y, l |+ (y,()) |+ (x,()))) ∧
  (shrink lt (StoreByte x y) l =
    (StoreByte x y, l |+ (y,()) |+ (x,()))) ∧
  (shrink lt prog l = (prog,l)) /\

  (fixedpoint lt live_in l1 l2 body =
     let (b,l0) = shrink ((FINTER live_in l1,l2)::lt) body (FUNION live_in l2) in
     let l0' = FINTER live_in l0 in
       if fmap_to_spt l0' = fmap_to_spt l1 then (* fixed point found! *) SOME (b,l0) else
       if size (fmap_to_spt l0') ≤ size (fmap_to_spt l1) then (* no progress made, not possible *) NONE else
         fixedpoint lt live_in l0' l2 body)
Termination
  WF_REL_TAC `inv_image (measure I LEX measure I LEX measure I)
               (λx. case x of
                    | INL (_,c,_) => (prog_size c, 0:num, 0)
                    | INR (_,live_in,l1,l2,body) =>
                        (prog_size body, 1,
                         size (fmap_to_spt live_in) - size (fmap_to_spt l1)))`
  \\ rw []
  \\ fs [GSYM NOT_LESS]
  \\ qsuff_tac ‘size (fmap_to_spt l1) < size (fmap_to_spt live_in)’ \\ fs []
  \\ match_mp_tac LESS_LESS_EQ_TRANS
  \\ asm_exists_tac \\ fs [fmap_to_spt_FINTER,size_inter]
End

Theorem exp_ind = vars_of_exp_ind
  |> Q.SPECL [‘λx l. P x’,‘λx l. Q x’]
  |> SIMP_RULE std_ss []
  |> Q.GENL [‘P’,‘Q’];

Theorem fixedpoint_thm:
  ∀lt live_in l1 l2 (body:loopLang$prog) l0 b.
    fixedpoint lt live_in l1 l2 body = SOME (b, l0) ⇒
    shrink ((FINTER live_in l0, l2)::lt) body (FUNION live_in l2) = (b, l0)
Proof
  qmatch_abbrev_tac ‘entire_goal’
  \\ qsuff_tac
    ‘(∀lt (prog:loopLang$prog) l d. shrink lt prog l = d ⇒ T) ∧ entire_goal’
  THEN1 fs []
  \\ unabbrev_all_tac
  \\ ho_match_mp_tac shrink_ind \\ fs [] \\ rw []
  \\ pop_assum mp_tac \\ once_rewrite_tac [shrink_def]
  \\ fs [] \\ pairarg_tac \\ fs []
  \\ fs [CaseEq"bool"] \\ rw [] \\ fs []
  \\ ‘FINTER live_in (FINTER live_in l0) = FINTER live_in l0’ by
    (simp [fmap_unit_eq,EXTENSION] \\ metis_tac [])
  \\ fs []
QED

Definition mark_all_def:
  (mark_all (Seq p1 p2) =
     let (p1,t1) = mark_all p1 in
     let (p2,t2) = mark_all p2 in
     let t3 = (t1 /\ t2) in
       (if t3 then Mark (Seq p1 p2) else Seq p1 p2, t3)) /\
  (mark_all (Loop l1 body l2) =
     let (body,t1) = mark_all body in
       (Loop l1 body l2, F)) /\
  (mark_all (If x1 x2 x3 p1 p2 l1) =
     let (p1,t1) = mark_all p1 in
     let (p2,t2) = mark_all p2 in
     let p3 = If x1 x2 x3 p1 p2 l1 in
     let t3 = (t1 /\ t2) in
       (if t3 then Mark p3 else p3, t3)) /\
  (mark_all (Mark p1) = mark_all p1) /\
  (mark_all (Call ret dest args handler) =
     case handler of
     | NONE => (Mark (Call ret dest args handler), T)
     | SOME (ns,p1,p2,l) =>
         let (p1,t1) = mark_all p1 in
         let (p2,t2) = mark_all p2 in
         let t3 = (t1 ∧ t2) in
         let p3 = Call ret dest args (SOME (ns,p1,p2,l)) in
           (if t3 then Mark p3 else p3, t3)) /\
  (mark_all prog = (Mark prog,T))
End

Definition comp_def:
  comp prog = FST (mark_all (FST (shrink [] prog FEMPTY)))
End

Definition optimise_def:
  optimise prog = (comp o FST o loop_call$comp LN) prog
End
