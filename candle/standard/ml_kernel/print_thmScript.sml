(*
  Defines functions for turning a ctxt & thm to a string and back
*)
Theory print_thm
Ancestors
  holKernel mlstring mlint mlsexp
Libs
  preamble

(* encoding into v *)

Definition ty_to_v_def:
  ty_to_v (Tyvar s) = Expr [Atom «Tyvar»; Atom s] ∧
  ty_to_v (Tyapp s tys) = Expr (Atom «Tyapp» :: Atom s :: (MAP ty_to_v tys))
End

Definition term_to_v_def:
  term_to_v (Var s ty) = Expr [Atom «Var»; Atom s; ty_to_v ty] ∧
  term_to_v (Const s ty) = Expr [Atom «Const»; Atom s; ty_to_v ty] ∧
  term_to_v (Comb f x) = Expr [Atom «Comb»; term_to_v f; term_to_v x] ∧
  term_to_v (Abs f x) = Expr [Atom «Abs»; term_to_v f; term_to_v x]
End

Definition thm_to_v_def:
  thm_to_v (Sequent ts t) =
    Expr [Atom «Sequent»; Expr (MAP term_to_v ts); term_to_v t]
End

Definition update_to_v_def:
  update_to_v (ConstSpec xs t) =
    Expr [Atom «ConstSpec»;
          Expr (MAP (λ(s,t). Expr [Atom s; term_to_v t]) xs);
          term_to_v t] ∧
  update_to_v (TypeDefn s1 t s2 s3) =
    Expr [Atom «TypeDefn»;
          Atom s1; term_to_v t; Atom s2; Atom s3] ∧
  update_to_v (NewType s n) =
    Expr [Atom «NewType»; Atom s; Atom (mlint$num_to_str n)] ∧
  update_to_v (NewConst s ty) =
    Expr [Atom «NewConst»; Atom s; ty_to_v ty] ∧
  update_to_v (NewAxiom t) =
    Expr [Atom «NewAxiom»; term_to_v t]
End

(* human-readable comments, in HOL Light's ASCII syntax without types *)

Definition is_binder_def:
  is_binder s ⇔ s = «!» ∨ s = «?» ∨ s = «?!» ∨ s = «@»
End

Definition infix_prec_def:
  infix_prec s =
    if s = «==>» then 4n else if s = «\\/» then 6 else if s = «/\\» then 8
    else if s = «=» then 12 else if s = «,» then 14 else 0
End

Definition name_text_def:
  name_text s =
    if infix_prec s ≠ 0 ∨ is_binder s ∨ s = «~» then «(» ^ s ^ «)» else s
End

Definition paren_def:
  paren b (s:mlstring) = if b then «(» ^ s ^ «)» else s
End

Definition infix_text_def:
  infix_text op = if op = «,» then «, » else « » ^ op ^ « »
End

Definition term_to_text_def:
  term_to_text p (Var s ty) = s ∧
  term_to_text p (Const s ty) = name_text s ∧
  term_to_text p (Abs v b) =
    paren (0 < p) («\\» ^ term_to_text 30 v ^ binder_text «\\» b) ∧
  term_to_text p (Comb (Const c ty) (Abs (Var v vty) b)) =
    (if is_binder c then paren (0 < p) (c ^ v ^ binder_text c b)
     else paren (20 < p) (name_text c ^ « » ^
                          term_to_text 21 (Abs (Var v vty) b))) ∧
  term_to_text p (Comb (Const c ty) x) =
    (if c = «~» then paren (15 < p) («~» ^ term_to_text 15 x)
     else paren (20 < p) (name_text c ^ « » ^ term_to_text 21 x)) ∧
  term_to_text p (Comb (Comb (Const op ty) l) r) =
    (let k = infix_prec op in
       if k ≠ 0 then
         paren (k < p) (term_to_text (k + 1) l ^ infix_text op ^ term_to_text k r)
       else
         paren (20 < p) (term_to_text 20 (Comb (Const op ty) l) ^ « » ^
                         term_to_text 21 r)) ∧
  term_to_text p (Comb f x) =
    paren (20 < p) (term_to_text 20 f ^ « » ^ term_to_text 21 x) ∧
  binder_text c (Abs (Var v ty) b) =
    (if c = «\\» then « » ^ v ^ binder_text c b
     else «. » ^ term_to_text 0 (Abs (Var v ty) b)) ∧
  binder_text c (Comb (Const d ty) (Abs (Var v vty) b)) =
    (if c = d then « » ^ v ^ binder_text c b
     else «. » ^ term_to_text 0 (Comb (Const d ty) (Abs (Var v vty) b))) ∧
  binder_text c t = «. » ^ term_to_text 0 t
Termination
  WF_REL_TAC ‘inv_image ($< LEX $<)
    (λx. case x of INL (p,t) => (term_size t, 0n) | INR (c,t) => (term_size t, 1n))’
End

Definition commas_def:
  commas [] = «» ∧
  commas [s] = s ∧
  commas (s::ss) = s ^ «,» ^ commas ss
End

Definition type_to_text_def:
  type_to_text p (Tyvar s) = s ∧
  type_to_text p (Tyapp s tys) =
    case tys of
    | [] => s
    | [a] => type_to_text 1 a ^ « » ^ s
    | [a; b] =>
        if s = «fun» then
          paren (0 < p) (type_to_text 1 a ^ « -> » ^ type_to_text 0 b)
        else «(» ^ type_to_text 0 a ^ «,» ^ type_to_text 0 b ^ «) » ^ s
    | _ => «(» ^ commas (MAP (type_to_text 0) tys) ^ «) » ^ s
Termination
  WF_REL_TAC ‘measure (type_size o SND)’ \\ rpt strip_tac \\ gvs []
  \\ drule_then (qspec_then ‘type_size’ mp_tac) MEM_list_size_lt \\ simp []
End

Definition type_decl_text_def:
  type_decl_text s params =
    case params of
    | [] => s
    | [a] => a ^ « » ^ s
    | _ => «(» ^ commas params ^ «) » ^ s
End

Definition type_params_def:
  type_params 0 = [] ∧
  type_params (SUC n) =
    type_params n ++
    [if n < 26 then implode [CHR (65 + n)] else «A» ^ mlint$num_to_str n]
End

Definition hyps_text_def:
  hyps_text [] = [] ∧
  hyps_text [h] = [term_to_text 0 h] ∧
  hyps_text (h::hs) = (term_to_text 0 h ^ «,») :: hyps_text hs
End

Definition thm_to_text_def:
  thm_to_text (Sequent hs c) = hyps_text hs ++ [«|- » ^ term_to_text 0 c]
End

Definition is_def_def:
  is_def [(n,t)] (Comb (Comb (Const e ty) (Var m mty)) r) =
    (e = «=» ∧ m = n ∧ r = t) ∧
  is_def eqs p = F
End

Definition set_text_def:
  set_text (Abs (Var x ty) b) = «{» ^ x ^ « | » ^ term_to_text 0 b ^ «}» ∧
  set_text p = term_to_text 0 p
End

Definition update_to_text_def:
  update_to_text (NewType s n) = [«type » ^ type_decl_text s (type_params n)] ∧
  update_to_text (NewConst s ty) =
    [«const » ^ name_text s ^ « : » ^ type_to_text 0 ty] ∧
  update_to_text (NewAxiom p) = [«axiom » ^ term_to_text 0 p] ∧
  update_to_text (ConstSpec eqs p) =
    (let eqs_text =
           commas (MAP (λ(n,t). name_text n ^ « = » ^ term_to_text 0 t) eqs) in
       if is_def eqs p then [«define » ^ eqs_text]
       else [«specify » ^ eqs_text; «  giving » ^ term_to_text 0 p]) ∧
  update_to_text (TypeDefn s p abs rep) =
    [«typedef » ^
     type_decl_text s (MAP implode (sort string_le
                                      (MAP explode (type_vars_in_term p)))) ^
     « = » ^ set_text p;
     «  with bijections » ^ abs ^ « and » ^ rep]
End

(* Greedy wrapping at spaces; continuation lines are indented. *)
Definition wrap_words_def:
  wrap_words line [] = [line] ∧
  wrap_words line (w::ws) =
    if strlen line + 1 + strlen w ≤ 78 then wrap_words (line ^ « » ^ w) ws
    else line :: wrap_words («    » ^ w) ws
End

Definition wrap_def:
  wrap s =
    case fields (λc. c = #" ") s of
    | [] => [«»]
    | (w::ws) => wrap_words w ws
End

Definition one_line_def:
  one_line s = implode (MAP (λc. if c = #"\n" then #" " else c) (explode s))
End

Definition comment_def:
  comment ls =
    concat (MAP (λl. «# » ^ one_line l ^ «\n») (FLAT (MAP wrap ls)))
End

(* decoding from v *)

Definition v_to_str_def[simp]:
  v_to_str (Atom s) = s
End

Definition v_to_ty_def:
  v_to_ty (Expr xs) =
    if HD xs = Atom «Tyvar» then
      Tyvar (v_to_str (EL 1 xs))
    else if LENGTH xs < 2 then ARB else
      Tyapp (v_to_str (EL 1 xs)) (MAP v_to_ty (TL (TL xs)))
Termination
  WF_REL_TAC ‘measure sexp_size’
  \\ Cases \\ simp []
  \\ Cases_on ‘t’ \\ simp [] \\ rw []
  \\ drule MEM_list_size_lt
  \\ disch_then $ qspec_then ‘sexp_size’ mp_tac \\ fs []
End

Definition v_to_term_def:
  v_to_term (Expr xs) =
    if LENGTH xs < 3 then ARB
    else if HD xs = Atom «Comb» then
      Comb (v_to_term (EL 1 xs)) (v_to_term (EL 2 xs))
    else if HD xs = Atom «Abs» then
      Abs (v_to_term (EL 1 xs)) (v_to_term (EL 2 xs))
    else if HD xs = Atom «Var» then
      Var (v_to_str (EL 1 xs)) (v_to_ty (EL 2 xs))
    else
      Const (v_to_str (EL 1 xs)) (v_to_ty (EL 2 xs))
Termination
  WF_REL_TAC  ‘measure sexp_size’ \\ rw []
  \\ rpt (rename [‘LENGTH xs’] \\ Cases_on ‘xs’ \\ gvs [])
End

Definition v_to_thm_def:
  v_to_thm (Expr xs) =
    Sequent
      (case EL 1 xs of Expr ys => MAP v_to_term ys)
      (v_to_term (EL 2 xs))
End

Definition v_to_update_def:
  v_to_update (Expr xs) =
    if HD xs = Atom «ConstSpec» then
      ConstSpec
        (case EL 1 xs of Expr ys =>
           MAP (λy. case y of Expr zs =>
                     (v_to_str (EL 0 zs), v_to_term (EL 1 zs))) ys)
        (v_to_term (EL 2 xs))
    else if HD xs = Atom «TypeDefn» then
      TypeDefn (v_to_str (EL 1 xs))
               (v_to_term (EL 2 xs))
               (v_to_str (EL 3 xs))
               (v_to_str (EL 4 xs))
    else if HD xs = Atom «NewType» then
      NewType (v_to_str (EL 1 xs)) (THE (fromNatString (v_to_str (EL 2 xs))))
    else if HD xs = Atom «NewConst» then
      NewConst (v_to_str (EL 1 xs)) (v_to_ty (EL 2 xs))
    else
      NewAxiom (v_to_term (EL 1 xs))
End

Theorem ty_to_v_thm[simp]:
  ∀ty. v_to_ty (ty_to_v ty) = ty
Proof
  ho_match_mp_tac holSyntaxTheory.type_induction \\ rw []
  \\ simp [ty_to_v_def,v_to_ty_def]
  \\ fs [MAP_MAP_o,miscTheory.MAP_EQ_ID]
QED

Theorem term_to_v_thm[simp]:
  ∀t. v_to_term (term_to_v t) = t
Proof
  Induct \\ simp [term_to_v_def,Once v_to_term_def]
QED

Theorem thm_to_v_thm[simp]:
  ∀th. v_to_thm (thm_to_v th) = th
Proof
  Cases
  \\ simp [thm_to_v_def,Once v_to_thm_def]
  \\ fs [MAP_MAP_o,miscTheory.MAP_EQ_ID]
QED

Theorem update_to_v_update[simp]:
  ∀u. v_to_update (update_to_v u) = u
Proof
  Cases
  \\ simp [update_to_v_def,Once v_to_update_def]
  \\ fs [MAP_MAP_o,miscTheory.MAP_EQ_ID,FORALL_PROD]
QED

(* main definition *)

Definition thm_to_string_def:
  thm_to_string (ctxt:update list) (th:thm) =
    concat
      ([comment [«The following is a theorem of higher-order logic»]; «\n»;
        comment (thm_to_text th); sexp_to_string (thm_to_v th); «\n\n»;
        comment [«which is proved in the following context»]] ++
       FLAT (MAP (λdef. [«\n»; comment (update_to_text def);
                         sexp_to_string (update_to_v def); «\n»]) ctxt))
End

(* it has an inverse: a comment runs from # to the end of the line *)

Definition skip_comments_def:
  skip_comments [] = [] ∧
  skip_comments (c::cs) =
    if isSpace c then skip_comments cs
    else if c = #"#" then skip_comments (DROP 1 (dropWhile (λc. c ≠ #"\n") cs))
    else c::cs
Termination
  WF_REL_TAC ‘measure LENGTH’ \\ rw []
  \\ irule LESS_EQ_LESS_TRANS \\ irule_at Any LENGTH_dropWhile_LESS_EQ \\ simp []
End

Theorem skip_comments_length[local]:
  ∀cs. LENGTH (skip_comments cs) ≤ LENGTH cs
Proof
  ho_match_mp_tac skip_comments_ind \\ rw [skip_comments_def]
  \\ qspecl_then [‘λc. c ≠ #"\n"’,‘cs’] assume_tac LENGTH_dropWhile_LESS_EQ
  \\ fs []
QED

Definition char_list_to_defs_def:
  char_list_to_defs input =
    case mlsexp$parse (skip_comments input) of
    | INL _ => []
    | INR (x,rest) => v_to_update x :: char_list_to_defs rest
Termination
  WF_REL_TAC ‘measure LENGTH’ \\ rw []
  \\ drule parse_IMP_LENGTH_LESS
  \\ qspec_then ‘input’ assume_tac skip_comments_length \\ simp []
End

Definition string_to_thm_def:
  string_to_thm s =
    let (th_v, rest) = OUTR $ mlsexp$parse (skip_comments (explode s)) in
      (char_list_to_defs rest, v_to_thm th_v)
End

Theorem to_explode[local]:
  (case s of strlit t => t) = explode s
Proof
  Cases_on ‘s’ \\ simp []
QED

Theorem explode_concat[local]:
  explode (concat l) = FLAT (MAP explode l)
Proof
  simp [concat_def, to_explode, SF ETA_ss]
QED

Theorem skip_comments_lines[local]:
  ∀L rest. EVERY (EVERY (λc. c ≠ #"\n")) L ⇒
    skip_comments (FLAT (MAP (λxs. #"#" :: xs ++ [#"\n"]) L) ++ rest) =
    skip_comments rest
Proof
  Induct \\ rw []
  \\ rewrite_tac [GSYM APPEND_ASSOC, APPEND]
  \\ once_rewrite_tac [skip_comments_def]
  \\ DEP_REWRITE_TAC [dropWhile_APPEND_EVERY]
  \\ gvs [isSpace_def]
QED

Theorem explode_comment[local]:
  explode (comment ls) =
  FLAT (MAP (λxs. #"#" :: xs ++ [#"\n"])
          (MAP (λl. #" " :: explode (one_line l)) (FLAT (MAP wrap ls))))
Proof
  simp [comment_def, explode_concat, MAP_MAP_o, o_DEF]
QED

Theorem skip_comments_comment[local]:
  skip_comments (explode (comment ls) ++ rest) = skip_comments rest
Proof
  rewrite_tac [explode_comment] \\ irule skip_comments_lines
  \\ simp [EVERY_MAP, EVERY_MEM, MEM_MAP, one_line_def, bool_case_eq]
QED

Theorem skip_comments_sexp[local]:
  skip_comments (explode (sexp_to_string (thm_to_v th)) ++ rest) =
  explode (sexp_to_string (thm_to_v th)) ++ rest ∧
  skip_comments (explode (sexp_to_string (update_to_v u)) ++ rest) =
  explode (sexp_to_string (update_to_v u)) ++ rest
Proof
  Cases_on ‘th’ \\ Cases_on ‘u’
  \\ simp [thm_to_v_def, update_to_v_def, sexp_to_string_def,
           sexp_to_app_list_def, append_thm, explode_concat,
           skip_comments_def, isSpace_def]
QED

Theorem skip_comments_newline[local]:
  skip_comments (#"\n" :: cs) = skip_comments cs
Proof
  simp [skip_comments_def, isSpace_def]
QED

Theorem parse_sexp_newline[local]:
  parse (explode (sexp_to_string x) ++ #"\n" :: r) = INR (x, #"\n" :: r)
Proof
  irule parse_sexp_to_string \\ simp [isSpace_def]
QED

Theorem char_list_to_defs_skip[local]:
  skip_comments a = skip_comments b ⇒
  char_list_to_defs a = char_list_to_defs b
Proof
  rw [] \\ once_rewrite_tac [char_list_to_defs_def] \\ simp []
QED

Theorem char_list_to_defs_newline[local]:
  char_list_to_defs (#"\n" :: cs) = char_list_to_defs cs
Proof
  irule char_list_to_defs_skip \\ rewrite_tac [skip_comments_newline]
QED

Theorem char_list_to_defs_comment[local]:
  char_list_to_defs (explode (comment ls) ++ r) = char_list_to_defs r
Proof
  irule char_list_to_defs_skip \\ rewrite_tac [skip_comments_comment]
QED

Theorem char_list_to_defs_update[local]:
  char_list_to_defs (explode (sexp_to_string (update_to_v u)) ++ #"\n" :: r) =
  u :: char_list_to_defs r
Proof
  CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [char_list_to_defs_def]))
  \\ rewrite_tac [skip_comments_sexp, parse_sexp_newline]
  \\ simp [char_list_to_defs_newline]
QED

Theorem char_list_to_defs_ctxt[local]:
  ∀ctxt.
    char_list_to_defs
      (explode (concat (FLAT (MAP (λdef. [«\n»; comment (update_to_text def);
                                         sexp_to_string (update_to_v def);
                                         «\n»]) ctxt)))) = ctxt
Proof
  Induct >- EVAL_TAC
  \\ simp [concat_cons, char_list_to_defs_newline]
  \\ rewrite_tac [GSYM APPEND_ASSOC, APPEND, char_list_to_defs_comment,
                  char_list_to_defs_update]
  \\ asm_rewrite_tac []
QED

Theorem string_to_thm_thm_to_string:
  string_to_thm (thm_to_string ctxt th) = (ctxt,th)
Proof
  rewrite_tac [string_to_thm_def, thm_to_string_def, APPEND, concat_cons,
               explode_strcat, explode_thm, GSYM APPEND_ASSOC]
  \\ rewrite_tac [skip_comments_comment, skip_comments_newline,
                  skip_comments_sexp, parse_sexp_newline]
  \\ simp [char_list_to_defs_newline, char_list_to_defs_comment,
           char_list_to_defs_ctxt]
QED

Theorem thm_to_string_injective:
  thm_to_string ctxt1 th1 = thm_to_string ctxt2 th2 ⇒
  ctxt1 = ctxt2 ∧ th1 = th2
Proof
  metis_tac [string_to_thm_thm_to_string,PAIR_EQ]
QED

local

val bool_ty = “Tyapp «bool» []”
val fun_ty = “Tyapp «fun» [^bool_ty; ^bool_ty]”
val p = “Var «p» ^bool_ty”
val id = “Abs ^p ^p”
val eq = “Const «=» ^fun_ty”
val t = “Var «T» ^bool_ty”

Overload Eq = “λl r. Comb (Comb ^eq l) r”

val up =
  “ConstSpec [(«T», Eq ^id ^id)]
     (Eq ^t (Eq ^id ^id))”

in

val _ =
  EVAL “thm_to_string [^up]
     (Sequent [] (Const «T» ^bool_ty))”
  |> concl |> rand |> rand |> stringSyntax.fromHOLstring |> print;

end
