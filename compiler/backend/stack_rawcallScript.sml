(*
  This compiler phase introduces calls past the stack allocation code
  that is present at almost every start of function. A call past stack
  allocation is called a RawCall. RawCalls are introduced to shortcut
  some bookkeeping during tail-calls to known locations, i.e
  `Call NONE (INL dest) ..`.
*)
Theory stack_rawcall
Ancestors
  stackLang data_to_word
Libs
  preamble

val _ = patternMatchesSyntax.temp_enable_pmatch();

(* collect stack allocation information *)

Definition seq_stack_alloc_def:
  seq_stack_alloc (p: stackLang$prog) =
    case p of Seq (StackAlloc k) _ => SOME k | _ => NONE
End

Theorem seq_stack_alloc_pmatch:
  seq_stack_alloc (p: stackLang$prog) =
    pmatch p of Seq (StackAlloc k) _ => SOME k | _ => NONE
Proof
  CONV_TAC(patternMatchesLib.PMATCH_LIFT_BOOL_CONV true) \\ rw []
  \\ rw[Once seq_stack_alloc_def,pairTheory.ELIM_UNCURRY] \\ every_case_tac \\ fs[]
QED

Definition collect_info_def:
  (collect_info [] f = f) /\
  (collect_info ((n,b:stackLang$prog,md)::xs) f =
     collect_info xs (case seq_stack_alloc b of
                      | NONE => f
                      | SOME k => insert n k f))
End

(* optimise based on stack allocation information *)

Definition dest_case_def:
  dest_case (p1: stackLang$prog) (p2: stackLang$prog) =
    case p1 of
    | StackFree k => (case p2 of Call NONE (INL d) NONE live => SOME (k,d,live) | _ => NONE)
    | _ => NONE
End

Theorem dest_case_pmatch:
  dest_case (p1: stackLang$prog) (p2: stackLang$prog) =
    pmatch p1 of
    | StackFree k => (pmatch p2 of Call NONE (INL d) NONE live => SOME (k,d,live) | _ => NONE)
    | _ => NONE
Proof
  CONV_TAC(patternMatchesLib.PMATCH_LIFT_BOOL_CONV true) \\ rw []
  \\ rw[Once dest_case_def,pairTheory.ELIM_UNCURRY] \\ every_case_tac \\ fs[]
QED

Definition comp_seq_def:
  comp_seq (p1:stackLang$prog) (p2:stackLang$prog) i (default:stackLang$prog) =
  case dest_case p1 p2 of
  | SOME (k,dest,live) =>
      (case lookup dest i of
       | NONE => default
       | SOME l =>
           if l = k then RawCall dest live else
           if l < k then Seq (StackFree (k - l)) (RawCall dest live) else
               Seq Tick (Seq (StackAlloc (l - k)) (RawCall dest live)))
  | _ => default
End

local
val q = `
  comp i (p:stackLang$prog) =
    case p of
    | Seq p1 p2 => comp_seq p1 p2 i (Seq (comp i p1) (comp i p2))
    | If c r ri p1 p2 => If c r ri (comp i p1) (comp i p2)
    | Loop p1 => Loop (comp i p1)
    | Call (SOME (p1,lr,l1,l2)) dest NONE live =>
        Call (SOME (comp i p1,lr,l1,l2)) dest NONE live
    | Call (SOME (p1,lr,l1,l2)) dest (SOME (p2,k1,k2)) live =>
        Call (SOME (comp i p1,lr,l1,l2)) dest (SOME (comp i p2,k1,k2)) live
    | _ => p`
in
val comp_def = Define q;
Theorem comp_pmatch = Q.prove(
  `∀i p.` @
    (map (fn QUOTE s => Portable.replace_string {from="case",to="pmatch"} s |> QUOTE
         | aq => aq) q),
  rpt strip_tac
  \\ CONV_TAC(patternMatchesLib.PMATCH_LIFT_BOOL_CONV true) \\ rw []
  \\ rw[Once comp_def,pairTheory.ELIM_UNCURRY] \\ every_case_tac \\ fs[]
  \\ rename [`NONE = opt`] \\ Cases_on `opt` \\ fs [] \\ metis_tac [PAIR]);
end

Definition comp_top_def:
  comp_top i (p: stackLang$prog) =
    case p of Seq p1 p2 => Seq (comp i p1) (comp i p2) | _ => comp i p
End

Theorem comp_top_pmatch:
  comp_top i (p: stackLang$prog) =
    pmatch p of Seq p1 p2 => Seq (comp i p1) (comp i p2) | _ => comp i p
Proof
  CONV_TAC(patternMatchesLib.PMATCH_LIFT_BOOL_CONV true) \\ rw []
  \\ rw[Once comp_top_def,pairTheory.ELIM_UNCURRY] \\ every_case_tac \\ fs[]
QED

Definition compile_def:
  compile prog =
    let i = collect_info prog LN in
      MAP (\(n,b:stackLang$prog,md). (n,comp_top i b,md)) prog
End
