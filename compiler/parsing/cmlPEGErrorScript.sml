(*
  Definitions that explain why the CakeML PEG fails on a list of tokens. They
  are only used once the parser has failed: the PEG is then run again, while
  keeping track of the failure that is furthest into the input.
*)
Theory cmlPEGError
Ancestors
  cmlPEG pegexec peg location tokens gram While
Libs
  preamble

(* One step of the loop in coreloop_def *)
Definition coreloop_step_def:
  coreloop_step G = ^(coreloop_def |> SPEC_ALL |> concl |> rhs |> rand)
End

(* If state s is about to fail to match a token, then this records, in fur,
   the remaining input and the test that failed; only the tests that failed
   furthest into the input are kept *)
Definition update_furthest_def:
  update_furthest s fur =
    case s of
    | pegexec$EV (tok P f) i r eo errs k fk =>
        if (case i of [] => F | h::t => P (FST h)) then fur else
          (case fur of
           | NONE => SOME (i,[P])
           | SOME (j,Ps) =>
               if sloc i = sloc j then SOME (j,P::Ps) else
               if locsle (sloc j) (sloc i) then SOME (i,[P]) else fur)
    | _ => fur
End

Definition is_running_def:
  is_running s =
    case s of
    | Result r => F
    | Looped => F
    | _ => T
End

(* The same loop as in coreloop_def, but with calls to update_furthest *)
Definition furthest_loop_def[nocompute]:
  furthest_loop s fur =
    case OWHILE (λ(s,fur). is_running s)
                (λ(s,fur). (coreloop_step cmlPEG s, update_furthest s fur))
                (s,fur) of
    | SOME (s,fur) => fur
    | NONE => NONE
End

Theorem furthest_loop_compute[compute]:
  furthest_loop s fur =
    if is_running s then
      furthest_loop (coreloop_step cmlPEG s) (update_furthest s fur)
    else fur
Proof
  rw [furthest_loop_def] >> simp [Once OWHILE_THM]
QED

(* Returns the remaining input at the furthest failure, and all the tests
   that failed there *)
Definition furthest_failure_def:
  furthest_failure n toks =
    furthest_loop (pegexec$EV (pnt n) toks [] NONE [] done failed) NONE
End

(* ----------------------------------------------------------------------
    Turning a failure into an error message
   ---------------------------------------------------------------------- *)

Definition path_to_string_def:
  path_to_string End = "" ∧
  path_to_string (Mod m p) = explode m ++ "." ++ path_to_string p
End

Definition describe_token_def:
  describe_token t =
    case t of
    | HashT => "'#'"
    | LparT => "'('"
    | RparT => "')'"
    | StarT => "'*'"
    | CommaT => "','"
    | ArrowT => "'->'"
    | DotsT => "'...'"
    | ColonT => "':'"
    | SealT => "':>'"
    | SemicolonT => "';'"
    | EqualsT => "'='"
    | DarrowT => "'=>'"
    | LbrackT => "'['"
    | RbrackT => "']'"
    | UnderbarT => "'_'"
    | LbraceT => "'{'"
    | BarT => "'|'"
    | RbraceT => "'}'"
    | AndT => "'and'"
    | AndalsoT => "'andalso'"
    | AsT => "'as'"
    | CaseT => "'case'"
    | DatatypeT => "'datatype'"
    | ElseT => "'else'"
    | EndT => "'end'"
    | EqtypeT => "'eqtype'"
    | ExceptionT => "'exception'"
    | FnT => "'fn'"
    | FunT => "'fun'"
    | HandleT => "'handle'"
    | IfT => "'if'"
    | InT => "'in'"
    | IncludeT => "'include'"
    | LetT => "'let'"
    | LocalT => "'local'"
    | OfT => "'of'"
    | OpT => "'op'"
    | OpenT => "'open'"
    | OrelseT => "'orelse'"
    | RaiseT => "'raise'"
    | RecT => "'rec'"
    | SharingT => "'sharing'"
    | SigT => "'sig'"
    | SignatureT => "'signature'"
    | StructT => "'struct'"
    | StructureT => "'structure'"
    | ThenT => "'then'"
    | TypeT => "'type'"
    | ValT => "'val'"
    | WhereT => "'where'"
    | WithT => "'with'"
    | WithtypeT => "'withtype'"
    | IntT i => "integer literal"
    | WordT n => "word literal"
    | DoubleT w => "double literal"
    | StringT s => "string literal"
    | CharT c => "character literal"
    | TyvarT s => "type variable " ++ explode s
    | AlphaT s => "'" ++ explode s ++ "'"
    | SymbolT s => "'" ++ explode s ++ "'"
    | LongidT p s => "'" ++ path_to_string p ++ explode s ++ "'"
    | FFIT s => "FFI name"
    | _ => "token"
End

(* Describes what the failed tests Ps would have accepted. A complete
   expression can always be followed by an argument or an infix operator:
   these are not mentioned. *)
Definition expected_def:
  expected Ps =
    let ok = (λt. EXISTS (λP. P t) Ps) in
      MAP describe_token
        (FILTER ok [OfT; ThenT; ElseT; InT; EndT; StructT; SigT; DarrowT;
                    RparT; RbrackT; CommaT; SemicolonT; BarT; AndT]) ++
      (if ok AndalsoT then [] (* after a complete expression *) else
       if ok StarT ∧ ¬ok ArrowT then (* after op *)
         ["an identifier"; "an operator"]
       else
         MAP describe_token (FILTER ok [SealT; ColonT; EqualsT]) ++
         (if ok UnderbarT then ["a pattern"] else
          if ok (IntT 0) then ["an expression"] else
          if ok (TyvarT «'a») then ["a type"] else
          if ok StarT then [] (* after a complete type *) else
          if ok (AlphaT «x») then ["an identifier"] else
          if ok (AlphaT «X») then ["a constructor name"] else [])) ++
      (if ok ValT then ["a declaration"] else [])
End

Definition or_list_def:
  or_list [] = "" ∧
  or_list [x] = x ∧
  or_list [x;y] = x ++ " or " ++ y ∧
  or_list (x::xs) = x ++ ", " ++ or_list xs
End

Definition error_message_def:
  error_message i Ps =
    let exp = expected Ps in
    let suffix = if NULL exp then "" else "; expected " ++ or_list exp in
      case i of
      | [] => "unexpected end of input" ++ suffix
      | ((t,l)::_) =>
          case t of
          | LexErrorT s => explode s
          | _ => "unexpected " ++ describe_token t ++ suffix
End

(* If the parser f for non-terminal n fails, then this improves the error *)
Definition explain_failure_def:
  explain_failure n f toks =
    case f toks of
    | Success rest x eo => Success rest x eo
    | Failure l e =>
        case furthest_failure n toks of
        | NONE => Failure l e
        | SOME (i,Ps) => Failure (sloc i) (error_message i Ps)
End

(* only the information inside a Failure can change *)
Theorem explain_failure_cases:
  ∀n f toks.
    ∃h. explain_failure n f toks =
        case f toks of
        | Success rest x eo => Success rest x eo
        | Failure l e => Failure (FST (h l e)) (SND (h l e))
Proof
  rpt gen_tac >>
  qexists ‘λl e. case furthest_failure n toks of
                 | NONE => (l,e)
                 | SOME (i,Ps) => (sloc i, error_message i Ps)’ >>
  rw [explain_failure_def] >> rpt CASE_TAC >> simp []
QED

(* ----------------------------------------------------------------------
    The loop in furthest_failure terminates
   ---------------------------------------------------------------------- *)

Theorem FST_FUNPOW_furthest[local]:
  ∀k s fur.
    FST (FUNPOW (λ(s,fur). (coreloop_step G s, update_furthest s fur)) k
           (s,fur)) =
    FUNPOW (coreloop_step G) k s
Proof
  Induct >> simp [FUNPOW]
QED

Theorem coreloop_SOME[local]:
  coreloop G s = SOME r ⇒ ∃k. FUNPOW (coreloop_step G) k s = r
Proof
  rewrite_tac [coreloop_def, GSYM coreloop_step_def, OWHILE_def] >>
  rw [] >> irule_at Any EQ_REFL
QED

Theorem coreloop_step_stops[local]:
  ∃k. ¬is_running (FUNPOW (coreloop_step cmlPEG) k
                     (pegexec$EV (pnt n) toks [] NONE [] done failed))
Proof
  Cases_on ‘mkNT n ∉ FDOM cmlPEG.rules’
  >- (
    qexists ‘1’ >>
    simp [coreloop_step_def, pnt_def, is_running_def]) >>
  ‘nt (mkNT n) I ∈ Gexprs cmlPEG’
    by (Cases_on ‘n’ >> gvs [FDOM_cmlPEG]) >>
  ‘∃r. peg_eval cmlPEG (toks,nt (mkNT n) I) r’
    by simp [peg_eval_total] >>
  drule pegexec >>
  rewrite_tac [peg_exec_def] >>
  CASE_TAC >> strip_tac >> gvs [GSYM pnt_def] >>
  drule coreloop_SOME >> strip_tac >>
  qexists ‘k’ >> asm_rewrite_tac [] >> simp [is_running_def]
QED

Theorem furthest_failure_total:
  ∀n toks.
    ∃x. OWHILE (λ(s,fur). is_running s)
               (λ(s,fur). (coreloop_step cmlPEG s, update_furthest s fur))
               (pegexec$EV (pnt n) toks [] NONE [] done failed, NONE) = SOME x
Proof
  rpt gen_tac >>
  strip_assume_tac coreloop_step_stops >>
  simp [OWHILE_def, UNCURRY, FST_FUNPOW_furthest] >>
  rw [] >> metis_tac []
QED

(* ----------------------------------------------------------------------
    Evaluation of furthest_failure with EVAL
   ---------------------------------------------------------------------- *)

Theorem cmlPEG_rules_compute[compute] =
  LIST_CONJ (cmlpeg_rules_applied :: CONJUNCTS FDOM_cmlPEG_nts)
