(*
  This is the compiler phase that translates the CakeML source
  language into flatLang.

  The translator to flatLang keeps two mappings, one mapping module
  paths to indices into the genv, and the other mapping module paths
  to constructor ids.  All variable references are replaced with
  global references to the genv index if they are in the
  mappings. This includes top-level letrec names which are all put
  into the mapping before translating any of the let rec functions.
  This enables the semantics of let rec to just create Closures rather
  than Recclosures.
*)
Theory source_to_flat
Ancestors
  ast flat_ticks flat_pattern mlstring_namespace
Libs
  preamble

val _ = numLib.temp_prefer_num();
val _ = temp_tight_equality ();

(* what is known about the value of a global variable; InfoFun xs op ys is
   fn x1 => … => fn xn => op ys around a floating-point op: such a global is
   never stored, each use is compiled to the function itself *)
Datatype:
  glob_info = NoInfo | InfoLit lit | InfoPrim num ast$op
            | InfoFun (mlstring list) ast$op (mlstring list)
End

Datatype:
  var_name = Glob tra num glob_info | Local tra mlstring
End

Datatype:
  environment =
    <| c : (ctor_id#type_group_id) mlstring_namespace;
       v : var_name mlstring_namespace; |>
End

Datatype:
  environment_generation_store =
    <| next : num;
       generation : num;
       envs : environment sptree$num_map |>
End

Datatype:
  environment_store =
    <| next : num;
       env_gens : (environment sptree$num_map) sptree$num_map |>
End

Definition compile_var_def:
  compile_var t (Glob _ i _) = App t (GlobalVarLookup i) [] /\
  compile_var t (Local _ s) = Var_local t s
End

Definition astOp_to_flatOp_def:
  astOp_to_flatOp (op : ast$op) : flatLang$op =
  case op of
  | Opderef => flatLang$El 0
  | _ => flatLang$Src op
End

(* the compiled form of a wrapper fn x1 => … => fn xn => op ys *)
Definition inline_fun_def:
  inline_fun xs op ys =
    FOLDR (Fun «»)
      (flatLang$App None (astOp_to_flatOp op) (MAP (Var_local None) ys)) xs
End

(* the compiled form of a variable, from the result of looking it up *)
Definition compile_var_res_def:
  compile_var_res r =
    case r of
    | NONE => Var_local None «» (* Can't happen *)
    | SOME (Glob _ _ (InfoLit l)) => Lit None l
    | SOME (Glob _ _ (InfoFun xs op ys)) => inline_fun xs op ys
    | SOME x => compile_var None x
End

Definition compile_pat_def:
  (compile_pat env (ast$Pvar v) = flatLang$Pvar v) ∧
  (compile_pat env Pany = Pany) ∧
  (compile_pat env (Plit l) = Plit l) ∧
  (compile_pat env (ast$Pcon id ps) =
    flatLang$Pcon
      (OPTION_JOIN (OPTION_MAP (msLookup env.c) id))
      (MAP (compile_pat env) ps)) ∧
  (compile_pat env (Pref p) = Pref (compile_pat env p)) ∧
  (compile_pat env (Pas p i) = Pas (compile_pat env p) i) ∧
  (compile_pat env (Por p1 p2) =
    Por (compile_pat env p1) (compile_pat env p2)) ∧
  (compile_pat env (Ptannot p t) = compile_pat env p)
Termination
  WF_REL_TAC `measure (pat_size o SND)`
End

Definition type_group_id_type_def:
  type_group_id_type NONE = NONE /\
  type_group_id_type (SOME (cn, NONE)) = SOME (cn, NONE) /\
  type_group_id_type (SOME (cn, (SOME (ty_id, ctors)))) = SOME (cn, SOME ty_id)
End

Theorem type_group_id_type_MAP:
  type_group_id_type = OPTION_MAP (I ## OPTION_MAP FST)
Proof
  simp [FUN_EQ_THM]
  \\ ho_match_mp_tac type_group_id_type_ind
  \\ simp [type_group_id_type_def]
QED

Definition str_sep_def:
  str_sep = «_»
End

Definition join_all_names_aux_def:
  join_all_names_aux [] ys = ys ∧
  join_all_names_aux (x::xs) ys =
    case ys of [] => join_all_names_aux xs (x::ys)
    | _ => join_all_names_aux xs (x::str_sep::ys)
End

Definition join_all_names_def:
  join_all_names xs =
    case xs of
    | [x] => x
    | _ => concat (join_all_names_aux xs [])
End

Definition extend_env_def:
  extend_env e1 e2 =
    <| v := msAppend e1.v e2.v; c := msAppend e1.c e2.c |>
End

Definition open_compile_env_def:
  open_compile_env path (env:environment) =
    case msOpen path env.v of
    | NONE => NONE
    | SOME env_v =>
      case msOpen path env.c of
      | NONE => NONE
      | SOME env_c => SOME <|v := env_v; c := env_c|>
End

(* the ops that a target might not support: data_to_word reports them *)
Definition fp_op_def:
  fp_op op =
    case op of
    | Arith _ ty => ty = Float64T
    | Test _ ty => ty = Float64T
    | _ => F
End

Definition inline_op_def:
  inline_op op ⇔
    op ≠ Opapp ∧ op ≠ Eval ∧ op ≠ ThunkOp ForceThunk ∧
    op ≠ AallocEmpty ∧ op ≠ Env_id
End

(* the largest arity of an inlined primitive wrapper: the largest number of
   operands of a primitive (5: CopyStrAw8, CopyAw8Aw8, CopyVecArr and
   CopyArrArr in semanticPrimitives$do_app), plus one *)
Definition max_wrapper_arity_def:
  max_wrapper_arity = 6n
End

(* the parameters and body of nested functions fn x1 => … => fn xn => body *)
Definition dest_funs_def:
  dest_funs (Fun x e) = (let (xs, b) = dest_funs e in (x::xs, b)) ∧
  dest_funs e = ([], e)
End

(* the names of a list of short variables *)
Definition dest_short_vars_def:
  dest_short_vars [] = SOME [] ∧
  dest_short_vars (Var (Short x) :: es) =
    OPTION_MAP (CONS x) (dest_short_vars es) ∧
  dest_short_vars _ = NONE
End

(* small numeric literals, and wrappers fn x1 => … => fn xn => op x1 … xn
   around primitives, e.g. + ; a wrapper around a floating-point op may
   take its arguments in any order *)
Definition exp_info_def:
  exp_info (e:ast$exp) =
    case e of
    | Lit l =>
        (case l of
         | IntLit i => if small_enough_int i then InfoLit (IntLit i) else NoInfo
         | Word8 w => InfoLit (Word8 w)
         | _ => NoInfo)
    | Fun _ _ =>
        (case dest_funs e of
         | (xs, App op args) =>
             (case dest_short_vars args of
              | NONE => NoInfo
              | SOME ys =>
                  let n = LENGTH xs in
                    if n ≤ max_wrapper_arity ∧ ALL_DISTINCT xs ∧ inline_op op
                    then
                      if fp_op op then
                        if EVERY (λy. MEM y xs) ys then InfoFun xs op ys
                        else NoInfo
                      else if ys = xs then InfoPrim n op else NoInfo
                    else NoInfo)
         | _ => NoInfo)
    | _ => NoInfo
End

(* the arity and primitive of a wrapper whose full calls are inlined *)
Definition prim_info_def:
  prim_info k =
    case k of
    | InfoPrim n p => SOME (n, p)
    | InfoFun xs p ys => if ys = xs then SOME (LENGTH xs, p) else NONE
    | _ => NONE
End

Theorem dest_funs_FOLDR:
  ∀e xs b. dest_funs e = (xs, b) ⇒ e = FOLDR Fun b xs
Proof
  ho_match_mp_tac dest_funs_ind \\ rw [dest_funs_def]
  \\ pairarg_tac \\ gvs []
QED

Theorem dest_short_vars_SOME:
  ∀args xs. dest_short_vars args = SOME xs ⇔ args = MAP (λx. Var (Short x)) xs
Proof
  Induct \\ Cases_on ‘xs’ \\ simp [dest_short_vars_def]
  \\ rw [] \\ simp [Once (oneline dest_short_vars_def)]
  \\ rpt (TOP_CASE_TAC \\ gvs [])
  \\ eq_tac \\ rw []
QED

(* evaluates e, then consumes n ticks, as the calls of a wrapper would *)
Definition tick_n_def:
  tick_n (n:num) e = if n = 0 then e else flatLang$Tick None (tick_n (n - 1) e)
End

(* c is a wrapper of arity n applied to n - k arguments *)
Definition dest_prim_call_def:
  (dest_prim_call (env:environment) k (Var f) =
     case msLookup env.v f of
     | SOME (Glob _ _ info) =>
         (case prim_info info of
          | SOME (n, p) => if n = k then SOME (p, n) else NONE
          | NONE => NONE)
     | _ => NONE) ∧
  (dest_prim_call env k (App op cs) =
     case cs of
     | [c; _] =>
         if op = Opapp ∧ k < max_wrapper_arity then dest_prim_call env (k + 1) c
         else NONE
     | _ => NONE) ∧
  (dest_prim_call env k _ = NONE)
End

(* fully applied calls of known primitive wrappers: the primitive and arity *)
Definition dest_inline_def:
  dest_inline env op es =
    if op = Opapp then
      case es of
      | [c; _] => dest_prim_call env 1 c
      | _ => NONE
    else NONE
End

Definition dest_call_def:
  (dest_call (flatLang$App _ _ [f; x]) = SOME (f, x)) ∧
  (dest_call _ = NONE)
End

(* the arguments, innermost first, of n nested compiled calls *)
Definition dest_calls_def:
  dest_calls (n:num) e =
    if n = 0 then SOME [] else
    case dest_call e of
    | NONE => NONE
    | SOME (f, x) => OPTION_MAP (SNOC x) (dest_calls (n - 1) f)
End

(* turns c, the compiled call of a primitive wrapper of arity n, into the
   primitive *)
Definition inline_app_def:
  inline_app p (n:num) c =
    case dest_calls n c of
    | SOME (a::as) => App None (astOp_to_flatOp p) (tick_n n a :: as)
    | _ => c
End

(* the compiled application of op to the compiled arguments ces *)
Definition compile_op_app_def:
  compile_op_app op ces =
    if op = AallocEmpty then
      FOLDR (Let None NONE) (flatLang$App None (Src Aalloc) [Lit None (IntLit (&0));
                                                       Lit None (IntLit (&0))])
        (REVERSE ces)
    else
    if op = Eval then
      flatLang$Mat None (Con None NONE ces)
        [(Pcon NONE [Pany; Pany; Pany; Pany; Pvar «bytes»; Pvar «words»], NONE,
            flatLang$Let None NONE (flatLang$App None (Src Eval)
                    (MAP (Var_local None) [«bytes»; «words»]))
                (Let None (SOME «r») (App None (GlobalVarLookup 0) [])
                    (flatLang$App None (El 0) [Var_local None «r»])))]
    else
    if op = Env_id then
      (case ces of
       | [c] => c
       (* possible only if one of the arguments raises an exception *)
       | _ => App None (El 0) ces)
    else
      flatLang$App None (astOp_to_flatOp op) ces
End

Definition compile_exp_def:
  (compile_exp (t:mlstring list) (env:environment) (Raise e) =
    Raise None (compile_exp t env e)) ∧
  (compile_exp t env (Handle e pes) =
    Handle None (compile_exp t env e) (compile_pes t env pes)) ∧
  (compile_exp t env (ast$Lit l) = flatLang$Lit None l) ∧
  (compile_exp t env (Con cn es) =
    Con None (OPTION_JOIN (OPTION_MAP (type_group_id_type o msLookup env.c) cn))
          (compile_exps t env es)) ∧
  (compile_exp t env (Var x) = compile_var_res (msLookup env.v x)) ∧
  (compile_exp t env (Fun x e) =
    Fun (join_all_names t) x
      (compile_exp t (env with v := msBind x (Local None x) env.v) e)) ∧
  (compile_exp t env (ast$App op es) =
    let c = compile_op_app op (compile_exps t env es) in
      case dest_inline env op es of
      | SOME (p, n) => inline_app p n c
      | NONE => c) ∧
  (compile_exp t env (Log lop e1 e2) =
      case lop of
      | Andalso =>
        If None
           (compile_exp t env e1)
           (compile_exp t env e2)
           (Bool None F)
      | Orelse =>
        If None
           (compile_exp t env e1)
           (Bool None T)
           (compile_exp t env e2)) ∧
  (compile_exp t env (If e1 e2 e3) =
    If None
       (compile_exp t env e1)
       (compile_exp t env e2)
       (compile_exp t env e3)) ∧
  (compile_exp t env (Mat e pes) =
    Mat None (compile_exp t env e) (compile_pes t env pes)) ∧
  (compile_exp t env (Let (SOME x) e1 e2) =
      Let None (SOME x) (compile_exp (x::t) env e1)
        (compile_exp t (env with v := msBind x (Local None x) env.v) e2)) ∧
  (compile_exp t env (Let NONE e1 e2) =
    Let None NONE (compile_exp t env e1) (compile_exp t env e2)) ∧
  (compile_exp t env (ast$Letrec funs e) =
    let fun_names = MAP FST funs in
    let new_env = msBindList (MAP (\x. (x, Local None x)) fun_names) env.v in
      flatLang$Letrec (join_all_names t) (compile_funs t (env with v := new_env) funs)
               (compile_exp t (env with v := new_env) e)) ∧
  (compile_exp t env (Tannot e _) = compile_exp t env e) ∧
  (* When encountering a Lannot, we update the trace we are passing *)
  (compile_exp t env (Lannot e _) = compile_exp t env e) ∧
  (* Assert can only raise a type error, so it compiles as its body *)
  (compile_exp t env (Assert e _) = compile_exp t env e) ∧
  (compile_exp t env (Open path e) =
    case open_compile_env path env of
    | NONE => Var_local None «» (* Unreachable for a well-typed open. *)
    | SOME opened => compile_exp t (extend_env opened env) e) ∧
  (compile_exps t env [] = []) ∧
  (compile_exps t env (e::es) =
     compile_exp t env e :: compile_exps t env es) ∧
  (compile_pes t env [] = []) ∧
  (compile_pes t env ((p,NONE,e)::pes) =
    let pts = MAP (\x. (x, Local None x)) (pat_bindings p) in
    let env1 = (env with v := msBindList pts env.v) in
    (compile_pat env p, NONE, compile_exp t env1 e)
    :: compile_pes t env pes) ∧
  (compile_pes t env ((p,SOME g,e)::pes) =
    let pts = MAP (\x. (x, Local None x)) (pat_bindings p) in
    let env1 = (env with v := msBindList pts env.v) in
    (compile_pat env p, SOME (compile_exp t env1 g), compile_exp t env1 e)
    :: compile_pes t env pes) ∧
  (compile_funs t env [] = []) ∧
  (compile_funs t env ((f,x,e)::funs) =
    (f,x,compile_exp (f::t) (env with v := msBind x (Local None x) env.v) e) ::
    compile_funs t env funs)
Termination
  WF_REL_TAC `inv_image $< (\x. case x of INL (t,x,e) => exp_size e
   | INR (INL (t,x,es)) => list_size exp_size es
   | INR (INR (INL (t,x,pes))) =>
       list_size (pair_size pat_size
                   (pair_size (option_size exp_size) exp_size)) pes
   | INR (INR (INR (t,x,funs))) =>
       list_size (pair_size mlstring_size
                  (pair_size mlstring_size exp_size)) funs)`
End

Theorem compile_exps_append:
   !env es es'.
    compile_exps t env (es ++ es') =
    compile_exps t env es ++ compile_exps t env es'
Proof
  Induct_on `es` >>
  fs [compile_exp_def]
QED

Theorem compile_exps_reverse:
   !env es.
    compile_exps t env (REVERSE es) = REVERSE (compile_exps t env es)
Proof
  Induct_on `es` >>
  rw [compile_exp_def, compile_exps_append]
QED

Theorem compile_exps_SNOC:
  compile_exps t env (SNOC e es) = SNOC (compile_exp t env e) (compile_exps t env es)
Proof
  simp [SNOC_APPEND, compile_exps_append, compile_exp_def]
QED

Theorem compile_exps_length:
  ∀es. LENGTH (compile_exps t env es) = LENGTH es
Proof
  Induct \\ simp [compile_exp_def]
QED

Theorem compile_funs_map:
   !env funs.
    compile_funs t env funs =
      MAP (\(f,x,e). (f,x,compile_exp
        (f::t) (env with v := msBind x (Local None x) env.v) e)) funs
Proof
  induct_on `funs` >>
  rw [compile_exp_def] >>
  PairCases_on `h` >>
  rw [compile_exp_def]
QED

Theorem compile_funs_dom:
   !funs.
    (MAP (λ(x,y,z). x) funs)
    =
    (MAP (λ(x,y,z). x) (compile_funs t env funs))
Proof
   induct_on `funs` >>
   rw [compile_exp_def] >>
   PairCases_on `h` >>
   rw [compile_exp_def]
QED

(* An implementation of compile_exp that looks up the head of each application
   spine once (compile_exp_acc_thm below proves it equal to compile_exp). *)

(* h applied to the arguments as, innermost first *)
Definition app_spine_def:
  app_spine h [] = h ∧
  app_spine h (a::as) = app_spine (flatLang$App None (Src Opapp) [h; a]) as
End

(* app_spine h as, with a primitive wrapper of arity n inlined *)
Definition prim_spine_def:
  prim_spine r h as =
    case (r, as) of
    | (SOME (Glob _ _ info), a::rest) =>
        (case prim_info info of
         | SOME (n, p) =>
             if 0 < n ∧ n ≤ max_wrapper_arity ∧ n ≤ LENGTH as then
               app_spine (App None (astOp_to_flatOp p) (tick_n n a :: TAKE (n - 1) rest))
                 (DROP (n - 1) rest)
             else app_spine h as
         | NONE => app_spine h as)
    | _ => app_spine h as
End

(* e applied to the compiled arguments cs, innermost first *)
Definition compile_exp_acc_def:
  (compile_exp_acc t env (Raise e) cs =
    app_spine (Raise None (compile_exp_acc t env e [])) cs) ∧
  (compile_exp_acc t env (Handle e pes) cs =
    app_spine (Handle None (compile_exp_acc t env e []) (compile_pes_acc t env pes)) cs) ∧
  (compile_exp_acc t env (ast$Lit l) cs = app_spine (flatLang$Lit None l) cs) ∧
  (compile_exp_acc t env (Con cn es) cs =
    app_spine
      (Con None (OPTION_JOIN (OPTION_MAP (type_group_id_type o msLookup env.c) cn))
         (compile_exps_acc t env es)) cs) ∧
  (compile_exp_acc t env (Var x) cs =
    let r = msLookup env.v x in prim_spine r (compile_var_res r) cs) ∧
  (compile_exp_acc t env (Fun x e) cs =
    app_spine
      (Fun (join_all_names t) x
         (compile_exp_acc t (env with v := msBind x (Local None x) env.v) e [])) cs) ∧
  (compile_exp_acc t env (ast$App op es) cs =
    if op = Opapp then
      (case es of
       | [c; x] => compile_exp_acc t env c (compile_exp_acc t env x [] :: cs)
       | _ => app_spine (compile_op_app op (compile_exps_acc t env es)) cs)
    else app_spine (compile_op_app op (compile_exps_acc t env es)) cs) ∧
  (compile_exp_acc t env (Log lop e1 e2) cs =
    app_spine
      (case lop of
       | Andalso =>
         If None
            (compile_exp_acc t env e1 [])
            (compile_exp_acc t env e2 [])
            (Bool None F)
       | Orelse =>
         If None
            (compile_exp_acc t env e1 [])
            (Bool None T)
            (compile_exp_acc t env e2 [])) cs) ∧
  (compile_exp_acc t env (If e1 e2 e3) cs =
    app_spine
      (If None
         (compile_exp_acc t env e1 [])
         (compile_exp_acc t env e2 [])
         (compile_exp_acc t env e3 [])) cs) ∧
  (compile_exp_acc t env (Mat e pes) cs =
    app_spine (Mat None (compile_exp_acc t env e []) (compile_pes_acc t env pes)) cs) ∧
  (compile_exp_acc t env (Let (SOME x) e1 e2) cs =
    app_spine
      (Let None (SOME x) (compile_exp_acc (x::t) env e1 [])
         (compile_exp_acc t (env with v := msBind x (Local None x) env.v) e2 [])) cs) ∧
  (compile_exp_acc t env (Let NONE e1 e2) cs =
    app_spine
      (Let None NONE (compile_exp_acc t env e1 []) (compile_exp_acc t env e2 [])) cs) ∧
  (compile_exp_acc t env (ast$Letrec funs e) cs =
    let fun_names = MAP FST funs in
    let new_env = msBindList (MAP (\x. (x, Local None x)) fun_names) env.v in
      app_spine
        (flatLang$Letrec (join_all_names t)
           (compile_funs_acc t (env with v := new_env) funs)
           (compile_exp_acc t (env with v := new_env) e [])) cs) ∧
  (* source_lift_consts removes type and location annotations before this
     pass, except in declarations containing Open; arguments are not passed
     through an annotation (compile_exp does not inline through one) *)
  (compile_exp_acc t env (Tannot e _) cs = app_spine (compile_exp_acc t env e []) cs) ∧
  (compile_exp_acc t env (Lannot e _) cs = app_spine (compile_exp_acc t env e []) cs) ∧
  (* Assert compiles as its body; arguments are not passed through it
     (compile_exp does not inline through it) *)
  (compile_exp_acc t env (Assert e _) cs = app_spine (compile_exp_acc t env e []) cs) ∧
  (* a call head under Open is looked up in the opened environment; arguments
     are not passed through Open (compile_exp does not inline through it) *)
  (compile_exp_acc t env (Open path e) cs =
    app_spine
      (case open_compile_env path env of
       | NONE => Var_local None «»
       | SOME opened => compile_exp_acc t (extend_env opened env) e []) cs) ∧
  (compile_exps_acc t env [] = []) ∧
  (compile_exps_acc t env (e::es) =
     compile_exp_acc t env e [] :: compile_exps_acc t env es) ∧
  (compile_pes_acc t env [] = []) ∧
  (compile_pes_acc t env ((p,NONE,e)::pes) =
    let pts = MAP (\x. (x, Local None x)) (pat_bindings p) in
    let env1 = (env with v := msBindList pts env.v) in
    (compile_pat env p, NONE, compile_exp_acc t env1 e [])
    :: compile_pes_acc t env pes) ∧
  (compile_pes_acc t env ((p,SOME g,e)::pes) =
    let pts = MAP (\x. (x, Local None x)) (pat_bindings p) in
    let env1 = (env with v := msBindList pts env.v) in
    (compile_pat env p, SOME (compile_exp_acc t env1 g []),
     compile_exp_acc t env1 e [])
    :: compile_pes_acc t env pes) ∧
  (compile_funs_acc t env [] = []) ∧
  (compile_funs_acc t env ((f,x,e)::funs) =
    (f,x,compile_exp_acc (f::t) (env with v := msBind x (Local None x) env.v) e []) ::
    compile_funs_acc t env funs)
Termination
  WF_REL_TAC `inv_image $< (\x. case x of INL (t,x,e,cs) => exp_size e
   | INR (INL (t,x,es)) => list_size exp_size es
   | INR (INR (INL (t,x,pes))) =>
       list_size (pair_size pat_size
                   (pair_size (option_size exp_size) exp_size)) pes
   | INR (INR (INR (t,x,funs))) =>
       list_size (pair_size mlstring_size
                  (pair_size mlstring_size exp_size)) funs)`
End

Theorem app_spine_SNOC:
  ∀as h a. app_spine h (SNOC a as) = App None (Src Opapp) [app_spine h as; a]
Proof
  Induct \\ simp [app_spine_def]
QED

Theorem dest_prim_call_spine_Var:
  ∀as k.
    dest_prim_call env k (FOLDL (λg a. App Opapp [g; a]) (Var f) as) =
    if as = [] ∨ k + LENGTH as ≤ max_wrapper_arity then
      (case msLookup env.v f of
       | SOME (Glob _ _ info) =>
           (case prim_info info of
            | SOME (n, p) => if n = k + LENGTH as then SOME (p, n) else NONE
            | NONE => NONE)
       | _ => NONE)
    else NONE
Proof
  ho_match_mp_tac SNOC_INDUCT \\ conj_tac
  >- simp [dest_prim_call_def]
  \\ rpt strip_tac
  \\ simp [FOLDL_SNOC, dest_prim_call_def]
  \\ rw [] \\ gvs [ADD1]
QED

Theorem dest_prim_call_spine_other:
  ∀as k.
    (∀f. c ≠ Var f) ∧ (∀c1 y. c ≠ App Opapp [c1; y]) ⇒
    dest_prim_call env k (FOLDL (λg a. App Opapp [g; a]) c as) = NONE
Proof
  ho_match_mp_tac SNOC_INDUCT \\ rw []
  >- (Cases_on ‘c’ \\ gvs [dest_prim_call_def]
      \\ rpt TOP_CASE_TAC \\ gvs [])
  \\ simp [FOLDL_SNOC, dest_prim_call_def]
QED

Theorem dest_calls_app_spine:
  ∀as h. dest_calls (LENGTH as) (app_spine h as) = SOME as
Proof
  ho_match_mp_tac SNOC_INDUCT \\ rw []
  >- simp [Once dest_calls_def]
  \\ simp [app_spine_SNOC, Once dest_calls_def, dest_call_def]
QED

Theorem inline_app_spine:
  n = LENGTH as + 1 ⇒
  inline_app p n (app_spine h (a::as)) =
  App None (astOp_to_flatOp p) (tick_n n a :: as)
Proof
  rw [inline_app_def]
  \\ ‘dest_calls (LENGTH (a::as)) (app_spine h (a::as)) = SOME (a::as)’
    by rewrite_tac [dest_calls_app_spine]
  \\ gvs [ADD1]
QED

Theorem prim_spine_SNOC:
  prim_spine r h (SNOC a as) =
  case r of
  | SOME (Glob _ _ info) =>
      (case prim_info info of
       | SOME (n, p) =>
           if n = LENGTH as + 1 ∧ n ≤ max_wrapper_arity then
             inline_app p n (App None (Src Opapp) [prim_spine r h as; a])
           else App None (Src Opapp) [prim_spine r h as; a]
       | NONE => App None (Src Opapp) [prim_spine r h as; a])
  | _ => App None (Src Opapp) [prim_spine r h as; a]
Proof
  rpt TOP_CASE_TAC
  \\ gvs [prim_spine_def, app_spine_SNOC]
  >~ [‘inline_app _ (LENGTH as + 1)’] >- (
    Cases_on ‘as’
    \\ gvs [GSYM app_spine_SNOC, inline_app_spine]
    \\ simp [app_spine_def, TAKE_LENGTH_ID_rwt, DROP_LENGTH_NIL_rwt])
  \\ Cases_on ‘as’ \\ gvs [SNOC_APPEND]
  \\ rw [] \\ gvs [TAKE_APPEND1, DROP_APPEND1, REWRITE_RULE [SNOC_APPEND] app_spine_SNOC]
QED

Theorem compile_exp_spine_Var:
  ∀as.
    compile_exp t env (FOLDL (λg a. App Opapp [g; a]) (Var f) as) =
    prim_spine (msLookup env.v f) (compile_var_res (msLookup env.v f))
      (compile_exps t env as)
Proof
  ho_match_mp_tac SNOC_INDUCT \\ rw []
  >- (simp [compile_exp_def, prim_spine_def, compile_var_res_def, app_spine_def]
      \\ rpt TOP_CASE_TAC \\ gvs [])
  \\ simp [FOLDL_SNOC, Once compile_exp_def, dest_inline_def, dest_prim_call_spine_Var,
           compile_exps_SNOC, prim_spine_SNOC, compile_exps_length]
  \\ Cases_on ‘msLookup env.v f’
  \\ gvs [compile_exp_def, compile_op_app_def, astOp_to_flatOp_def,
          max_wrapper_arity_def]
  \\ rpt TOP_CASE_TAC \\ gvs []
QED

Theorem compile_exp_spine_other:
  ∀as.
    (∀f. c ≠ Var f) ∧ (∀c1 y. c ≠ App Opapp [c1; y]) ⇒
    compile_exp t env (FOLDL (λg a. App Opapp [g; a]) c as) =
    app_spine (compile_exp t env c) (compile_exps t env as)
Proof
  ho_match_mp_tac SNOC_INDUCT \\ rw []
  >- simp [compile_exp_def, app_spine_def]
  \\ simp [FOLDL_SNOC, Once compile_exp_def, dest_inline_def,
           dest_prim_call_spine_other, compile_exps_SNOC]
  \\ gvs [app_spine_SNOC, compile_exp_def, compile_op_app_def,
          astOp_to_flatOp_def]
QED

Theorem compile_exps_eq_nil:
  (compile_exps t env as = [] ⇔ as = []) ∧
  ([] = compile_exps t env as ⇔ as = [])
Proof
  Cases_on ‘as’ \\ simp [compile_exp_def]
QED

Theorem compile_exp_acc_spine[local]:
  (∀t env e cs as.
     cs = compile_exps t env as ⇒
     compile_exp_acc t env e cs =
     compile_exp t env (FOLDL (λg a. App Opapp [g; a]) e as)) ∧
  (∀t env es. compile_exps_acc t env es = compile_exps t env es) ∧
  (∀t env pes. compile_pes_acc t env pes = compile_pes t env pes) ∧
  (∀t env funs. compile_funs_acc t env funs = compile_funs t env funs)
Proof
  ho_match_mp_tac compile_exp_acc_ind \\ rpt strip_tac
  \\ gvs [compile_exp_acc_def, compile_exps_eq_nil, compile_exp_spine_Var,
          compile_exp_spine_other]
  \\ gvs [compile_exp_def]
  >~ [‘open_compile_env path env’] >- (TOP_CASE_TAC \\ gvs [])
  >~ [‘Andalso’] >- (Cases_on ‘lop’ \\ gvs [])
  \\ Cases_on ‘∃c x. op = Opapp ∧ es = [c; x]’
  >- (
    gvs []
    \\ qpat_x_assum ‘∀l. _ ⇒ compile_exp_acc t env c _ = _’
         (qspec_then ‘x::as’ mp_tac)
    \\ simp [compile_exp_def])
  \\ ‘∀c1 y. App op es ≠ App Opapp [c1; y]’ by gvs []
  \\ simp [compile_exp_spine_other, Once compile_exp_def, dest_inline_def]
  \\ rpt TOP_CASE_TAC \\ gvs [compile_exp_acc_def, compile_exp_def]
QED

Theorem compile_exp_acc_thm:
  (∀t env e as.
     compile_exp_acc t env e (compile_exps t env as) =
     compile_exp t env (FOLDL (λg a. App Opapp [g; a]) e as)) ∧
  (∀t env es. compile_exps_acc t env es = compile_exps t env es) ∧
  (∀t env pes. compile_pes_acc t env pes = compile_pes t env pes) ∧
  (∀t env funs. compile_funs_acc t env funs = compile_funs t env funs)
Proof
  rw [compile_exp_acc_spine]
  \\ irule (cj 1 compile_exp_acc_spine) \\ simp []
QED

Theorem compile_exp_acc_nil:
  ∀t env e. compile_exp_acc t env e [] = compile_exp t env e
Proof
  rpt gen_tac
  \\ qspecl_then [‘t’, ‘env’, ‘e’, ‘[]’] mp_tac (CONJUNCT1 compile_exp_acc_thm)
  \\ simp [compile_exp_def]
QED

Definition om_tra_def:
  om_tra = Cons orphan_trace 1
End

Definition alloc_defs_def:
  (alloc_defs n next [] = []) ∧
  (alloc_defs n next (x::xs) =
    (x, Glob om_tra next NoInfo) :: alloc_defs (n + 1) (next + 1) xs)
End

Theorem fst_alloc_defs:
   !n next l. MAP FST (alloc_defs n next l) = l
Proof
  induct_on `l` >>
  rw [alloc_defs_def]
QED

Theorem alloc_defs_append:
   !m n l1 l2.
     alloc_defs m n (l1++l2) =
     alloc_defs m n l1 ++ alloc_defs (m + LENGTH l1) (n + LENGTH l1) l2
Proof
  induct_on `l1` >>
  srw_tac [ARITH_ss] [alloc_defs_def, arithmeticTheory.ADD1]
QED

Definition make_varls_def:
  (make_varls n t idx [] = Con None NONE []) ∧
  (make_varls n t idx [x] = App None (GlobalVarInit idx) [Var_local None x])
  /\
  (make_varls n (t:tra) idx (x::xs) =
      Let None NONE (App None (GlobalVarInit idx) [Var_local None x])
        (make_varls (n+1) None (idx + 1) xs):flatLang$exp)
End

Definition empty_env_def:
  empty_env = <| v := msEmpty; c := msEmpty |>
End


Definition lift_env_def:
  lift_env mn e = <| v := msLift mn e.v; c := msLift mn e.c |>
End


Datatype:
  next_indices = <| vidx : num; tidx : num; eidx : num |>
End

Definition lookup_inc_def:
  lookup_inc i t =
    case sptree$lookup i t of
    | NONE => (0, sptree$insert i 1 t)
    | SOME n => (n, sptree$insert i (n+1) t)
End

Definition alloc_tags1_def:
  (alloc_tags1 [] = ([], LN, [])) ∧
  (alloc_tags1 ((cn, ts) :: ctors) =
    let (con_tags, cids, tag_list) = alloc_tags1 ctors in
    let arity = LENGTH ts in
    let (tag, new_cids) = lookup_inc (if arity = 0 then 0 else 1) cids in
      ((cn, tag) :: con_tags, new_cids, (tag, arity) :: tag_list))
End

Definition alloc_tags_def:
  alloc_tags tid ctors =
    let (con_tags, cid_spt, tag_list) = alloc_tags1 (REVERSE ctors) in
    let data = SOME (tid, REVERSE tag_list) in
    (alist_to_ms (MAP (λ(cn, tag). (cn, (tag, data))) con_tags), cid_spt)
End

Definition env_id_tuple_def:
  env_id_tuple gen id = Con None NONE
    [Lit None (IntLit (& gen)); Lit None (IntLit (& id))]
End

Definition simple_dlet_def:
  simple_dlet p e =
    case p of
    | ast$Pvar pv => (case e of ast$Ident v => SOME (pv,v) | _ => NONE)
    | _ => NONE
End

(* the name bound by the declaration of a wrapper that is never stored *)
Definition inline_dlet_def:
  inline_dlet p e =
    case (p, exp_info e) of
    | (ast$Pvar x, InfoFun _ _ _) => SOME x
    | _ => NONE
End

(* env includes the enclosing scope. exports holds only the bindings
   exported by declarations already compiled in this list. *)
Definition compile_decs_acc_def:
  (compile_dec (t:mlstring list) n next env envs (ast$Dlet locs p e) =
     case simple_dlet p e of
     | SOME (pv,v) =>
         (case msLookup env.v v of
          | SOME (Glob t i k) =>
                 (n, next, <| v := msSing pv (Glob t i k); c := msEmpty |>, envs, [])
          | _ => (n, next, <| v := msEmpty; c := msEmpty |>, envs, []))
     | NONE =>
     case inline_dlet p e of
     | SOME x =>
         (n, next, <| v := msSing x (Glob om_tra next.vidx (exp_info e));
                      c := msEmpty |>, envs, [])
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
            [Mat None e'
               [(compile_pat env p, NONE, make_varls 0 None next.vidx xs)]])) ∧
  (compile_dec t n next env envs (ast$Dletrec locs funs) =
     let fun_names = MAP FST funs in
     let new_env = msBindList (MAP (\x. (x, Local None x)) fun_names) env.v in
     let flat_funs = compile_funs t (env with v := new_env) funs in
     let n' = n + 1 in
     let env' = <| v := alist_to_ms (alloc_defs n' next.vidx (REVERSE fun_names));
                   c := msEmpty |> in
       (n' + LENGTH funs, (next with vidx := next.vidx + LENGTH funs),
        env', envs,
        [(flatLang$Letrec (join_all_names t) flat_funs
           (make_varls 0 None next.vidx (REVERSE fun_names)))])) /\
  (compile_dec t n next env envs (Dtype locs type_def) =
    let new_env = MAPi (\tid (_,_,constrs). alloc_tags (next.tidx + tid) constrs) type_def in
     (n, (next with tidx := next.tidx + LENGTH type_def),
      <| v := msEmpty;
         c := FOLDL (\ns (l,cids). msAppend l ns) msEmpty new_env |>,
      envs,
      [])) ∧
  (compile_dec _ n next env envs (Dtabbrev locs tvs tn t) =
     (n, next, empty_env, envs, [])) ∧
  (compile_dec t n next env envs (Dexn locs cn ts) =
     (n, (next with eidx := next.eidx + 1),
      <| v := msEmpty; c := msSing cn (next.eidx, NONE) |>,
      envs,
      [])) ∧
  (compile_dec t n next env envs (Dopen locs path) =
     case open_compile_env path env of
     | NONE => (n, next, empty_env, envs, [])
     | SOME opened => (n, next, opened, envs, [])) ∧
  (compile_dec t n next env envs (Dmod mn ds) =
     let (n', next', new_env, envs', ds') = compile_decs_acc (mn::t) n next env envs ds empty_env in
       (n', next', (lift_env mn new_env), envs', ds')) ∧
  (compile_dec t n next env envs (Dlocal lds ds) =
     let (n', next1, new_env1, envs', lds') = compile_decs_acc t n next env envs lds empty_env in
     let (n'', next2, new_env2, envs'', ds') = compile_decs_acc t n' next1
        (extend_env new_env1 env) envs' ds empty_env
     in (n'', next2, new_env2, envs'', lds'++ds')) ∧
  (compile_dec t n next env envs (Denv nenv) =
     (n + 1, next with vidx := next.vidx + 1,
        <| v := msSing nenv (Glob None next.vidx NoInfo); c := msEmpty |>,
        envs with <| next := envs.next + 1;
            envs := insert envs.next env envs.envs |>,
        [(App None (GlobalVarInit next.vidx)
            [env_id_tuple envs.generation envs.next])])) ∧
  (compile_decs_acc t n next env envs [] exports =
    (n, next, exports, envs, [])) ∧
  (compile_decs_acc t n next env envs [d] exports =
     let (n', next1, delta, envs1, d') = compile_dec t n next env envs d in
       (n', next1, extend_env delta exports, envs1, d')) ∧
  (compile_decs_acc t n next env envs (d1::d2::ds) exports =
     let (n', next1, delta, envs1, d') = compile_dec t n next env envs d1 in
     let (n'', next2, exports', envs2, ds') =
       compile_decs_acc t n' next1 (extend_env delta env) envs1 (d2::ds)
         (extend_env delta exports)
     in (n'', next2, exports', envs2, d'++ds'))
Termination
  WF_REL_TAC ‘measure (λargs. case args of
    INL (_,_,_,_,_,d) => ast$dec_size d
  | INR (_,_,_,_,_,ds,_) => list_size ast$dec_size ds)’
End

Definition compile_decs_def:
  compile_decs t n next env envs ds =
    compile_decs_acc t n next env envs ds empty_env
End

Theorem compile_decs_nil:
  compile_decs t n next env envs [] = (n, next, empty_env, envs, [])
Proof
  simp [compile_decs_def, compile_decs_acc_def]
QED

Theorem compile_decs_single:
  compile_decs t n next env envs [d] = compile_dec t n next env envs d
Proof
  simp [compile_decs_def, compile_decs_acc_def]
  \\ pairarg_tac
  \\ simp [extend_env_def, empty_env_def, theorem "environment_component_equality"]
QED

Datatype:
  config = <| next : next_indices
            ; mod_env : environment
            ; pattern_cfg : flat_pattern$config
            ; envs : environment_store
            |>
End

Definition empty_config_def:
  empty_config =
    <| next := <| vidx := 0; tidx := 0; eidx := 0 |>;
        mod_env := empty_env;
        pattern_cfg := flat_pattern$init_config 0;
        envs := <| next := 0; env_gens := LN |>
    |>
End

Definition compile_flat_def:
  compile_flat pcfg p = MAP (flat_pattern$compile_dec pcfg) (flat_ticks$remove_ticks_decs p)
End

Definition glob_alloc_def:
  glob_alloc next c =
      (Let om_tra NONE
        (App om_tra
          (GlobalVarAlloc (next.vidx - c.next.vidx)) [])
        (flatLang$Con om_tra NONE []))
End

Definition alloc_env_ref_def:
  alloc_env_ref = (App None (GlobalVarInit 0)
    [App None (Src Opref) [Con None NONE []]])
End

Definition compile_prog_def:
  compile_prog c p =
    let next = c.next with <| vidx := c.next.vidx + 1 |> in
    let envs = <| next := 0; generation := c.envs.next; envs := LN |> in
    let (_,next,e,gen,p') = compile_decs [] 1n next c.mod_env envs p in
    let envs2 = <| next := c.envs.next + 1;
        env_gens := insert c.envs.next gen.envs c.envs.env_gens |> in
    (c with <| next := next; envs := envs2; mod_env := e |>,
        glob_alloc next c :: alloc_env_ref :: p')
End

Definition lookup_env_id_def:
  lookup_env_id env_id envs = case lookup (FST env_id) envs.env_gens of
  | NONE => empty_env
  | SOME gen => (case lookup (SND env_id) gen of
    | NONE => empty_env
    | SOME env => env
  )
End

Definition store_env_id_def:
  store_env_id gen id =
    Let None (SOME «r») (flatLang$App None (GlobalVarLookup 0) [])
      (App None (Src Opassign) [Var_local None «r»; env_id_tuple gen id])
End

Definition inc_compile_prog_def:
  inc_compile_prog env_id c p =
    let env = lookup_env_id env_id c.envs in
    let envs = <| next := 0; generation := c.envs.next; envs := LN |> in
    let (_,next,e,gen,p') = compile_decs [] 1n c.next env envs p in
    let gen_envs = insert gen.next (extend_env e env) gen.envs in
    let envs2 = <| next := c.envs.next + 1;
        env_gens := insert c.envs.next gen_envs c.envs.env_gens |> in
    (c with <| next := next; envs := envs2 |>,
        glob_alloc next c :: p' ++ [store_env_id gen.generation gen.next])
End

Definition compile_def:
  compile c p =
    let (c', p') = compile_prog c p in
    let p' = compile_flat c'.pattern_cfg p' in
      (c', p')
End

Definition inc_compile_def:
  inc_compile env_id c p =
    let (c', p') = inc_compile_prog env_id c p in
    let p' = compile_flat c'.pattern_cfg p' in
      (c', p')
End
