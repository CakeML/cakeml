(*
  The pattern-match compiler: it removes Mat and all non-trivial patterns.

  - every pattern match is turned into a match on a variable
  - the patterns of the rows are turned into formulas over atomic tests
  - the rows are compiled to a decision tree of atomic tests; the outcome of
    each test simplifies the formulas in the two subtrees, which means that
    no test is repeated and that exhaustive matches have no default case
  - the decision tree is turned into nested Ifs, where the variable bindings
    of each row become let-bindings
  - large right-hand sides that are reached from several places in the tree
    become join points, i.e. they are placed in a Join and reached by Exit
  - a guard that is false jumps to a join point which tries later rows
*)
Theory flat_pattern
Ancestors
  flatLang
Libs
  preamble


Datatype:
  config =
  <| pat_heuristic : num |>
End

Definition init_config_def:
  init_config ph = <| pat_heuristic := ph |>
End

Definition sum_string_ords_def:
  sum_string_ords i str = if i < strlen str
    then (ORD (strsub str i) - 35) + sum_string_ords (i + 1) str
    else 0
Termination
  WF_REL_TAC `measure (\(i, str). strlen str - i)`
End

Definition dec_name_to_num_def:
  dec_name_to_num name = if strlen name < 2 then 0
    else if strsub name 0 = #"." /\ strsub name 1 = #"."
    then sum_string_ords 2 name else 0
End

Definition enc_num_to_name_aux_def:
  enc_num_to_name_aux i xs = if i < 90 then #"." :: #"." :: CHR (i + 35) :: xs
    else enc_num_to_name_aux (i - 90) (CHR 125 :: xs)
End

Definition enc_num_to_name_def:
  enc_num_to_name i = mlstring$implode (enc_num_to_name_aux i [])
End

Theorem MAPi_eq_MAP:
  MAPi (\n x. f x) xs = MAP f xs
Proof
  Induct_on `xs` \\ simp [o_DEF]
QED

Definition compile_pat_bindings_def:
  compile_pat_bindings _ _ [] exp = (LN, exp) /\
  compile_pat_bindings t i ((Pany, _, _) :: m) exp =
    compile_pat_bindings t i m exp /\
  compile_pat_bindings t i ((Pvar s, k, x) :: m) exp = (
    let (spt, exp2) = compile_pat_bindings t i m exp in
    (insert k () spt, Let t (SOME s) x exp2)) /\
  compile_pat_bindings t i ((Plit _, _, _) :: m) exp =
    compile_pat_bindings t i m exp /\
  compile_pat_bindings t i ((Pcon _ ps, k, x) :: m) exp = (
    let j_nms = MAP (\(j, p). let k = i + 1 + j in
        let nm = enc_num_to_name k in
        ((j, nm), (p, k, Var_local t nm))) (enumerate 0 ps) in
    let (spt, exp2) = compile_pat_bindings t (i + 2 + LENGTH ps)
        (MAP SND j_nms ++ m) exp in
    let j_nms_used = FILTER (\(_, (_, k, _)). IS_SOME (lookup k spt)) j_nms in
    let exp3 = FOLDR (\((j, nm), _) exp.
        flatLang$Let t (SOME nm) (App t (El j) [x]) exp) exp2 j_nms_used in
    let spt2 = if NULL j_nms_used then spt else insert k () spt in
    (spt2, exp3)) /\
  (* or-patterns that bind variables have been removed by alts below *)
  compile_pat_bindings t i ((Por _ _, _, _) :: m) exp =
    compile_pat_bindings t i m exp /\
  compile_pat_bindings t i ((Pas p v, k, x) :: m) exp = (
    let nm = enc_num_to_name (i + 1) in
    let (spt, exp2) = compile_pat_bindings t (i + 2)
                      ((p, i + 1, Var_local t nm) :: m) exp in
    (insert k () spt, Let t (SOME v) x
                            (Let t (SOME nm) (Var_local t v) exp2))) /\
  compile_pat_bindings t i ((Pref p, k, x) :: m) exp = (
    let nm = enc_num_to_name (i + 1) in
    let (spt, exp2) = compile_pat_bindings t (i + 2)
        ((p, i + 1, Var_local t nm) :: m) exp in
    (insert k () spt, Let t (SOME nm) (App t (El 0) [x]) exp2))
Termination
  WF_REL_TAC `measure (\(t, i, m, exp). SUM (MAP (pat_size o FST) m) + LENGTH m)`
  \\ rw [MAP_MAP_o, o_DEF, UNCURRY, SUM_APPEND, list_size_SUM_MAP]
  \\ simp [LENGTH_enumerate, MAP_enumerate_MAPi, MAPi_eq_MAP]
End

Definition compile_pat_rhs_def:
  compile_pat_rhs t i v (p, exp) =
  SND (compile_pat_bindings t (i + 1) [(p, i, v)] exp)
End

(* Each alternative of an or-pattern that binds variables is treated as a
   pattern of its own; other or-patterns only affect the tests. *)

Definition cons_all_def:
  cons_all [] yss = [] ∧
  cons_all (x::xs) yss = MAP (CONS x) yss ++ cons_all xs yss
End

Definition alts_def:
  alts Pany = [Pany] ∧
  alts (Pvar v) = [Pvar v] ∧
  alts (Plit l) = [Plit l] ∧
  alts (Pcon stmp ps) = MAP (Pcon stmp) (alts_list ps) ∧
  alts (Pas p v) = MAP (λp. Pas p v) (alts p) ∧
  alts (Pref p) = MAP Pref (alts p) ∧
  alts (Por p1 p2) =
    (if NULL (pat_bindings p1) then [Por p1 p2] else alts p1 ++ alts p2) ∧
  alts_list [] = [[]] ∧
  alts_list (p::ps) = cons_all (alts p) (alts_list ps)
End

(* Atomic tests. The last component of TagT consists of the tags and lengths
   that the value might have (NONE means: anything). *)

Datatype:
  test = TagT num (num option) num ((num # num) list option)
       | LitT ast$lit
End

(* A position is a path to a part of the matched value, last step first. *)

Datatype:
  form = fTT | fFF | fAt (num list) test | fAnd form form | fOr form form
End

Definition is_TT_def:
  is_TT fTT = T ∧
  is_TT _ = F
End

Definition is_FF_def:
  is_FF fFF = T ∧
  is_FF _ = F
End

Definition mk_and_def:
  mk_and a b =
    if is_FF a ∨ is_FF b then fFF else
    if is_TT a then b else
    if is_TT b then a else fAnd a b
End

Definition mk_or_def:
  mk_or a b =
    if is_TT a ∨ is_TT b then fTT else
    if is_FF a then b else
    if is_FF b then a else fOr a b
End

Definition all_same_def:
  all_same (x:num # num) [] = T ∧
  all_same x (y::ys) = (x = y ∧ all_same x ys)
End

Definition mk_tag_def:
  mk_tag pos tag ty len sibs =
    case sibs of
    | NONE => fAt pos (TagT tag ty len NONE)
    | SOME xs => if all_same (tag,len) xs then fTT
                 else fAt pos (TagT tag ty len (SOME xs))
End

Definition form_def:
  form pos Pany = fTT ∧
  form pos (Pvar v) = fTT ∧
  form pos (Plit l) = fAt pos (LitT l) ∧
  form pos (Pcon stmp ps) =
    (case stmp of
     | NONE => form_list pos 0 ps
     | SOME (tag,NONE) =>
         mk_and (mk_tag pos tag NONE (LENGTH ps) NONE) (form_list pos 0 ps)
     | SOME (tag,SOME (ty,ctors)) =>
         mk_and (mk_tag pos tag (SOME ty) (LENGTH ps) (SOME ctors))
                (form_list pos 0 ps)) ∧
  form pos (Pas p v) = form pos p ∧
  form pos (Por p1 p2) = mk_or (form pos p1) (form pos p2) ∧
  form pos (Pref p) = form (0::pos) p ∧
  form_list pos n [] = fTT ∧
  form_list pos n (p::ps) = mk_and (form (n::pos) p) (form_list pos (n+1) ps)
End

(* simplify a formula when the outcome b of a test is known *)

Definition remove_pair_def:
  remove_pair (x:num # num) [] = [] ∧
  remove_pair x (y::ys) =
    if x = y then remove_pair x ys else y :: remove_pair x ys
End

Definition assume_test_def:
  assume_test b pos (TagT tag _ len _) (TagT tag2 ty2 len2 sibs2) =
    (if tag = tag2 ∧ len = len2 then (if b then fTT else fFF) else
     if b then fFF else
       case sibs2 of
       | NONE => fAt pos (TagT tag2 ty2 len2 NONE)
       | SOME xs => mk_tag pos tag2 ty2 len2 (SOME (remove_pair (tag,len) xs))) ∧
  assume_test b pos (LitT l) (LitT l2) =
    (if l = l2 then (if b then fTT else fFF) else
     if b then fFF else fAt pos (LitT l2)) ∧
  assume_test b pos _ test = fAt pos test
End

Definition assume_def:
  assume b pos test fTT = fTT ∧
  assume b pos test fFF = fFF ∧
  assume b pos test (fAt pos2 test2) =
    (if pos = pos2 then assume_test b pos test test2 else fAt pos2 test2) ∧
  assume b pos test (fAnd f1 f2) =
    mk_and (assume b pos test f1) (assume b pos test f2) ∧
  assume b pos test (fOr f1 f2) =
    mk_or (assume b pos test f1) (assume b pos test f2)
End

(* A test for a constructor without arguments is cheaper than a test for a
   constructor with arguments; use it if only the two of them are possible. *)

Definition cheap_test_def:
  cheap_test (TagT tag ty len (SOME [(t1,l1);(t2,l2)])) =
    (if len = 0 then TagT tag ty len (SOME [(t1,l1);(t2,l2)]) else
     if l1 = 0 then TagT t1 ty l1 (SOME [(t1,l1);(t2,l2)]) else
     if l2 = 0 then TagT t2 ty l2 (SOME [(t1,l1);(t2,l2)]) else
       TagT tag ty len (SOME [(t1,l1);(t2,l2)])) ∧
  cheap_test test = test
End

Definition first_test_def:
  first_test (fAt pos test) = SOME (pos, cheap_test test) ∧
  first_test (fAnd f1 f2) = first_test f1 ∧
  first_test (fOr f1 f2) = first_test f1 ∧
  first_test _ = NONE
End

(* A leaf consists of the index of a row and a variant of its pattern. The
   test is always atomic, except in trees made by seq below. In dTry, the
   subtree is for the case when the guard of the row is false. *)

Datatype:
  dtree = dLeaf num pat
        | dFail
        | dTry num pat dtree
        | dTest form dtree dtree
End

(* input: formula, whether the row has a guard, index of row, pattern *)

Definition assume_rows_def:
  assume_rows b pos test [] = [] ∧
  assume_rows b pos test ((f,g:bool,n:num,p:pat)::rows) =
    (assume b pos test f,g,n,p) :: assume_rows b pos test rows
End

Definition drop_row_def:
  drop_row n [] = [] ∧
  drop_row n ((f:form,g:bool,m:num,p:pat)::rows) =
    if n = m then drop_row n rows else (f,g,m,p) :: drop_row n rows
End

Theorem LENGTH_drop_row:
  ∀rows n. LENGTH (drop_row n rows) ≤ LENGTH rows
Proof
  Induct \\ simp [drop_row_def, FORALL_PROD]
  \\ rw [] \\ simp [] \\ irule LESS_EQ_TRANS
  \\ first_x_assum $ irule_at Any \\ simp []
QED

(* The fuel bounds the size of the tree. The result is NONE if it runs out. *)

Definition comp_def:
  comp (fuel:num) [] = SOME (dFail, fuel) ∧
  comp fuel ((f,g,n,p)::rows) =
    if fuel = 0 then NONE else
    if is_FF f then comp fuel rows else
    if is_TT f then
      if g then
        case comp (fuel - 1) (drop_row n rows) of
        | NONE => NONE
        | SOME (d,k) => SOME (dTry n p d, k)
      else SOME (dLeaf n p, fuel - 1)
    else
      case first_test f of
      | NONE => NONE
      | SOME (pos,test) =>
          case comp (fuel - 1) (assume_rows T pos test ((f,g,n,p)::rows)) of
          | NONE => NONE
          | SOME (d1,k) =>
            case comp (MIN k (fuel - 1))
                      (assume_rows F pos test ((f,g,n,p)::rows)) of
            | NONE => NONE
            | SOME (d2,k) => SOME (dTest (fAt pos test) d1 d2, k)
Termination
  WF_REL_TAC ‘inv_image ($< LEX $<) (λ(fuel,rows). (fuel,LENGTH rows))’ \\ rw []
End

(* used if the fuel runs out; only for rows without guards *)

Definition seq_def:
  seq [] = dFail ∧
  seq ((f,g:bool,n,p)::rows) =
    if is_FF f then seq rows else
    if is_TT f then dLeaf n p else dTest f (dLeaf n p) (seq rows)
End

Definition uses_def:
  uses n (dLeaf m p) = (if n = m then 1 else 0:num) ∧
  uses n dFail = 0 ∧
  uses n (dTry m p d) = (if n = m then 1 else 0) + uses n d ∧
  uses n (dTest f d1 d2) = uses n d1 + uses n d2
End

(* turning tests and formulas into code *)

Definition path_exp_def:
  path_exp t v [] = v ∧
  path_exp t v (n::pos) = App t (El n) [path_exp t v pos]
End

Definition test_exp_def:
  test_exp t (TagT tag ty len _) v =
    App t (TagLenEq (encode_ctor_tag tag ty) len) [v] ∧
  test_exp t (LitT l) v = App t (Src Equality) [v; Lit t l]
End

Definition form_exp_def:
  form_exp t v fTT = Bool t T ∧
  form_exp t v fFF = Bool t F ∧
  form_exp t v (fAt pos test) = test_exp t test (path_exp t v pos) ∧
  form_exp t v (fAnd f1 f2) =
    SmartIf t (form_exp t v f1) (form_exp t v f2) (Bool t F) ∧
  form_exp t v (fOr f1 f2) =
    SmartIf t (form_exp t v f1) (Bool t T) (form_exp t v f2)
End

(* expressions that are so small that it is better to copy them than to
   jump to a shared copy; these do not contain any Exit *)

Definition atom_exp_def:
  atom_exp (Var_local _ _) = T ∧
  atom_exp (Lit _ l) = (case l of StrLit _ => F | _ => T) ∧
  atom_exp (Con _ _ es) = NULL es ∧
  atom_exp (App _ (GlobalVarLookup _) es) = NULL es ∧
  atom_exp _ = F
End

Definition small_exp_def:
  small_exp (Con _ _ es) = (LENGTH es < 3 ∧ EVERY atom_exp es) ∧
  small_exp (App _ op es) =
    (LENGTH es < 3 ∧ EVERY atom_exp es ∧
     case op of GlobalVarInit _ => F | _ => T) ∧
  small_exp e = atom_exp e
End

(* What to do if no row applies: fail is either SOME code, or NONE if the code
   is at a join point outside of the n join points that surround this place. *)

Definition fail_exp_def:
  fail_exp t fail n =
    case fail of
    | SOME e => e
    | NONE => Exit t n []
End

(* If late is true, then the guard is a part of the right-hand side. This can
   only be used if there are no rows after a row that has a guard. *)

Definition body_exp_def:
  body_exp t late fail n g e =
    case g of
    | NONE => e
    | SOME ge => if late then If t ge e (fail_exp t fail n) else e
End

(* decide which right-hand sides to share; k is the next join point *)

Definition share_rows_def:
  share_rows late d n k [] = [] ∧
  share_rows late d n k ((p:pat,g:exp option,e)::rows) =
    if (small_exp e ∧ (IS_NONE g ∨ ~late)) ∨ uses n d < 2 then
      (NONE,p,g,e) :: share_rows late d (n+1) k rows
    else
      (SOME (k:num),p,g,e) :: share_rows late d (n+1) (k+1) rows
End

Definition count_shared_def:
  count_shared [] = 0:num ∧
  count_shared ((k:num option,r:pat # exp option # exp)::rows) =
    (case k of NONE => 0 | SOME _ => 1) + count_shared rows
End

Definition leaf_exp_def:
  leaf_exp t late fail m n rows j =
    case oEL n rows of
    | NONE => Con t NONE []
    | SOME (NONE,p,g,e) => body_exp t late fail (m + j) g e
    | SOME (SOME k,p,g,e) =>
        Exit t (k + j) (MAP (Var_local t) (pat_bindings p))
End

Definition guard_exp_def:
  guard_exp t rows n =
    case oEL n rows of
    | SOME (k:num option,p:pat,SOME ge,e:exp) => ge
    | _ => Con t NONE []
End

Definition tree_exp_def:
  tree_exp t i v late fail m rows (dLeaf n p) =
    compile_pat_rhs t i v (p, leaf_exp t late fail m n rows 0) ∧
  tree_exp t i v late fail m rows dFail = fail_exp t fail m ∧
  tree_exp t i v late fail m rows (dTry n p d) =
    Join t [] (tree_exp t i v late fail m rows d)
      (compile_pat_rhs t i v
         (p, If t (guard_exp t rows n)
                  (leaf_exp t late fail m n rows 1)
                  (Exit t 0 []))) ∧
  tree_exp t i v late fail m rows (dTest f d1 d2) =
    SmartIf t (form_exp t v f)
      (tree_exp t i v late fail m rows d1)
      (tree_exp t i v late fail m rows d2)
End

(* places join points around the code x; m is the number of join points *)

Definition joins_exp_def:
  joins_exp t late fail m [] x = x ∧
  joins_exp t late fail m ((k,p,g,e)::rows) x =
    case k of
    | NONE => joins_exp t late fail m rows x
    | SOME k =>
        joins_exp t late fail m rows
          (Join t (pat_bindings p) (body_exp t late fail (m - k - 1) g e) x)
End

Definition rows_exp_def:
  rows_exp t i v late fail rows d =
    let rows1 = share_rows late d 0 0 rows in
    let m = count_shared rows1 in
      joins_exp t late fail m rows1 (tree_exp t i v late fail m rows1 d)
End

Definition add_alts_def:
  add_alts g n [] rows = rows ∧
  add_alts g n (p::ps) rows = (form [] p,g,n,p) :: add_alts g n ps rows
End

Definition expand_rows_def:
  expand_rows late n [] = [] ∧
  expand_rows late n ((p,g:exp option,e:exp)::rows) =
    add_alts (IS_SOME g ∧ ~late) n (alts p) (expand_rows late (n+1:num) rows)
End

Definition rows_fuel_def:
  rows_fuel rows = 50 + 8 * LENGTH rows
End

(* compiles rows where only the last row is allowed to have a guard *)

Definition late_exp_def:
  late_exp t i v fail rows =
    let xs = expand_rows T 0 rows in
      rows_exp t i v T fail rows
        (case comp (rows_fuel xs) xs of
         | NONE => seq xs
         | SOME (d,_) => d)
End

Definition split_rows_def:
  split_rows [] = [] ∧
  split_rows ((p:pat,g:exp option,e:exp)::rows) =
    case split_rows rows of
    | [] => [[(p,g,e)]]
    | (rs::rss) => if IS_SOME g then [(p,g,e)]::rs::rss
                   else ((p,g,e)::rs)::rss
End

Definition split_exp_def:
  split_exp t i v e [] = e ∧
  split_exp t i v e (rows::rest) =
    if NULL rest then late_exp t i v (SOME e) rows else
      Join t [] (split_exp t i v e rest) (late_exp t i v NONE rows)
End

Definition no_ref_def:
  no_ref Pany = T ∧
  no_ref (Pvar v) = T ∧
  no_ref (Plit l) = T ∧
  no_ref (Pcon stmp ps) = no_ref_list ps ∧
  no_ref (Pas p v) = no_ref p ∧
  no_ref (Pref p) = F ∧
  no_ref (Por p1 p2) = (no_ref p1 ∧ no_ref p2) ∧
  no_ref_list [] = T ∧
  no_ref_list (p::ps) = (no_ref p ∧ no_ref_list ps)
End

Definition has_guard_def:
  has_guard [] = F ∧
  has_guard ((p:pat,g:exp option,e:exp)::rows) = (IS_SOME g ∨ has_guard rows)
End

Definition no_ref_rows_def:
  no_ref_rows [] = T ∧
  no_ref_rows ((p,g:exp option,e:exp)::rows) = (no_ref p ∧ no_ref_rows rows)
End

(* checks that no large guard is copied *)
Definition guards_ok_def:
  guards_ok d n [] = T ∧
  guards_ok d n ((p:pat,g,e:exp)::rows) =
    ((case g of NONE => T | SOME ge => small_exp ge ∨ uses n d < 2) ∧
     guards_ok d (n+1) rows)
End

(* All rows can be compiled to one tree if no guard can have an effect on the
   outcome of the pattern matching, i.e. if there are no reference patterns.
   Otherwise, there is one tree for each guard. *)

Definition match_exp_def:
  match_exp t i v sg e rows =
    let split = split_exp t i v e (split_rows rows) in
      if sg ∨ ~has_guard rows ∨ ~no_ref_rows rows then split else
        let xs = expand_rows F 0 rows in
          case comp (rows_fuel xs) xs of
          | NONE => split
          | SOME (d,_) =>
              if guards_ok d 0 rows
              then rows_exp t i v F (SOME e) rows d
              else split
End

Definition compile_rows_def:
  compile_rows (cfg : config) sg t i v e rows = match_exp t i v sg e rows
End

(* Conditionals with conditions that are made from andalso and orelse. Such
   conditions are themselves conditionals where one branch is a constant. *)

Definition dest_bool_def:
  dest_bool e =
    case e of
    | Con _ (SOME (tag, SOME id)) [] =>
        if id = bool_id then
          if tag = backend_common$true_tag then SOME T
          else if tag = backend_common$false_tag then SOME F
          else NONE
        else NONE
    | _ => NONE
End

(* upper bounds for how often the branches are used *)
Definition cond_uses_def:
  cond_uses (If t a b c) =
    (case dest_bool b of
     | SOME b1 =>
       (case dest_bool c of
        | SOME c1 =>
            let (m,n) = cond_uses a in
              ((if b1 then m else 0) + (if c1 then n else 0),
               (if b1 then 0 else m) + (if c1 then 0 else n))
        | NONE =>
            let (m,n) = cond_uses a in
            let (k,l) = cond_uses c in
              ((if b1 then m else 0) + n * k, (if b1 then 0 else m) + n * l))
     | NONE =>
       (case dest_bool c of
        | SOME c1 =>
            let (m,n) = cond_uses a in
            let (k,l) = cond_uses b in
              ((if c1 then n else 0) + m * k, (if c1 then 0 else n) + m * l)
        | NONE => (1,1))) ∧
  cond_uses _ = (1:num,1:num)
End

(* adjusts an expression for being placed inside one more Join *)
Definition shift_exit_def:
  shift_exit e =
    case e of
    | Exit t n [] => SOME (Exit t (n+1) [])
    | _ => if small_exp e then SOME e else NONE
End

Definition push_if_def:
  push_if t (If t1 a b c) x y =
    (case dest_bool b of
     | SOME b1 =>
       (let z = if b1 then x else y in
        case dest_bool c of
        | SOME c1 => push_if t a z (if c1 then x else y)
        | NONE =>
          let w = push_if t c x y in
            if SND (cond_uses a) < 2 then push_if t a z w else
              case shift_exit z of
              | NONE => If t (If t1 a b c) x y
              | SOME z => Join t [] w (push_if t a z (Exit t 0 [])))
     | NONE =>
       (case dest_bool c of
        | NONE => If t (If t1 a b c) x y
        | SOME c1 =>
          let z = if c1 then x else y in
          let w = push_if t b x y in
            if FST (cond_uses a) < 2 then push_if t a w z else
              case shift_exit z of
              | NONE => If t (If t1 a b c) x y
              | SOME z => Join t [] w (push_if t a (Exit t 0 []) z))) ∧
  push_if t e x y = SmartIf t e x y
End

(* here sg is true if GlobalVarInit might be present *)
Definition cond_exp_def:
  cond_exp t sg c x y =
    if sg then SmartIf t c x y else
      let (m,n) = cond_uses c in
        if m < 2 ∨ small_exp x then
          if n < 2 ∨ small_exp y then
            push_if t c x y
          else
            Join t [] y (push_if t c x (Exit t 0 []))
        else
          if n < 2 ∨ small_exp y then
            Join t [] x (push_if t c (Exit t 0 []) y)
          else
            Join t [] y (Join t [] x (push_if t c (Exit t 0 []) (Exit t 1 [])))
End

Definition max_dec_name_def:
  max_dec_name [] = 0 /\
  max_dec_name (nm :: nms) = MAX (dec_name_to_num nm) (max_dec_name nms)
End

Definition op_sets_globals_def:
  op_sets_globals (GlobalVarInit n) = T /\
  op_sets_globals _ = F
End

Theorem op_sets_globals_EX:
  op_sets_globals op = (?n. op = GlobalVarInit n)
Proof
  Cases_on `op` \\ simp [op_sets_globals_def]
QED

Definition compile_exp_def:
  (compile_exp cfg (Var_local t vid) =
    (dec_name_to_num vid, F, Var_local t vid)) /\
  (compile_exp cfg (Raise t x) =
    let (i, sg, y) = compile_exp cfg x in
    (i, sg, Raise t y)) /\
  (compile_exp cfg (Handle t x ps) =
    let (i, sgx, y) = compile_exp cfg x in
    let (j, sgp, ps2) = compile_match cfg ps in
    let k = MAX i j + 2 in
    let nm = enc_num_to_name k in
    let v = Var_local t nm in
    let r = Raise t v in
    let exp = compile_rows cfg sgp t (k + 2) v r ps2 in
    (k, sgx \/ sgp, Handle t y [(Pvar nm, NONE, exp)])) /\
  (compile_exp cfg (Con t ts xs) =
    let (i, sg, ys) = compile_exps cfg (REVERSE xs) in
    (i, sg, Con t ts (REVERSE ys))) /\
  (compile_exp cfg (Fun t vs x) =
    let (i, sg, y) = compile_exp cfg x in
    (i, sg, Fun t vs y)) /\
  (compile_exp cfg (App t op xs) =
    let (i, sg, ys) = compile_exps cfg (REVERSE xs) in
    (i, sg \/ op_sets_globals op, App t op (REVERSE ys))) /\
  (compile_exp cfg (Mat t x ps) =
    let (i, sgx, y) = compile_exp cfg x in
    let (j, sgp, ps2) = compile_match cfg ps in
    let k = MAX i j + 2 in
    let nm = enc_num_to_name k in
    let v = Var_local t nm in
    let r = Raise t (Con t (SOME (bind_tag, NONE)) []) in
    let exp = compile_rows cfg sgp t (k + 2) v r ps2 in
    (k, sgx \/ sgp, Let t (SOME nm) y exp)) /\
  (compile_exp cfg (Let t v x1 x2) =
    let (i, sg1, y1) = compile_exp cfg x1 in
    let (j, sg2, y2) = compile_exp cfg x2 in
    let k = (case v of NONE => 0 | SOME vid => dec_name_to_num vid) in
    (MAX i (MAX j k), sg1 \/ sg2, Let t v y1 y2)) /\
  (compile_exp cfg (flatLang$Letrec t fs x) =
    let ys = MAP (\(a,b,c). (a, b, compile_exp cfg c)) fs in
    let (i, sgx, y) = compile_exp cfg x in
    let j = MAX_LIST (MAP (\(_,_,(j,_,_)). j) ys) in
    let sgfs = EXISTS (\(_,_,(_,sg,_)). sg) ys in
    let fs2 = MAP (\(a, b, (_, _, exp)). (a, b, exp)) ys in
    (MAX i j, sgfs \/ sgx, flatLang$Letrec t fs2 y)) /\
  (compile_exp cfg (If t x1 x2 x3) =
    let (i, sg1, y1) = compile_exp cfg x1 in
    let (j, sg2, y2) = compile_exp cfg x2 in
    let (k, sg3, y3) = compile_exp cfg x3 in
    let sg = (sg1 \/ sg2 \/ sg3) in
    (MAX i (MAX j k), sg, cond_exp t sg y1 y2 y3)) /\
  (compile_exp cfg (flatLang$Tick t x) =
    let (i, sg, y) = compile_exp cfg x in
    (i, sg, flatLang$Tick t y)) /\
  (compile_exp cfg (Join t vs x1 x2) =
    let (i, sg1, y1) = compile_exp cfg x1 in
    let (j, sg2, y2) = compile_exp cfg x2 in
    (MAX i j, sg1 \/ sg2, Join t vs y1 y2)) /\
  (compile_exp cfg (Exit t n xs) =
    let (i, sg, ys) = compile_exps cfg xs in
    (i, sg, Exit t n ys)) /\
  (compile_exp cfg exp = (0, F, exp)) /\
  (compile_exps cfg [] = (0, F, [])) /\
  (compile_exps cfg (x::xs) =
    let (i, sgx, y) = compile_exp cfg x in
    let (j, sgy, ys) = compile_exps cfg xs in
    (MAX i j, sgx \/ sgy, y :: ys)) /\
  (compile_match cfg [] = (0, F, [])) /\
  (compile_match cfg ((p, NONE, x)::ps) =
    let (i, sgx, y) = compile_exp cfg x in
    let j = max_dec_name (pat_bindings p) in
    let (k, sgp, ps2) = compile_match cfg ps in
    (MAX i (MAX j k), sgx \/ sgp, ((p, NONE, y) :: ps2))) /\
  (compile_match cfg ((p, SOME g, x)::ps) =
    let (h, sgg, g1) = compile_exp cfg g in
    let (i, sgx, y) = compile_exp cfg x in
    let j = max_dec_name (pat_bindings p) in
    let (k, sgp, ps2) = compile_match cfg ps in
    (MAX h (MAX i (MAX j k)), sgg \/ sgx \/ sgp, ((p, SOME g1, y) :: ps2)))
End

Theorem LENGTH_compile_exps_IMP:
  (!cfg x. let v = compile_exp cfg x in T) /\
  (!cfg xs i sg ys. compile_exps cfg xs = (i, sg, ys) ==>
    LENGTH ys = LENGTH xs) /\
  (!cfg ps i sg ps2. compile_match cfg ps = (i, sg, ps2) ==>
    LENGTH ps2 = LENGTH ps)
Proof
  ho_match_mp_tac compile_exp_ind \\ rw [compile_exp_def] \\ fs []
  \\ rpt (pairarg_tac \\ fs [])
  \\ rveq \\ fs []
QED

Theorem LENGTH_SND_compile_exps:
  LENGTH (SND (SND (compile_exps cfg xs))) = LENGTH xs /\
  LENGTH (SND (SND (compile_match cfg ps))) = LENGTH ps
Proof
  Cases_on `SND (compile_exps cfg xs)` \\ Cases_on `SND (compile_match cfg ps)`
  \\ Cases_on `compile_exps cfg xs` \\ Cases_on `compile_match cfg ps`
  \\ rfs []
  \\ imp_res_tac LENGTH_compile_exps_IMP \\ simp []
QED

Definition compile_dec_def:
  compile_dec cfg exp = SND (SND (compile_exp cfg exp))
End
