(*
  Define the Candle kernel as shallowly embedded functions in HOL
  using a monadic style in order to conveniently pass around state and
  propagate exceptions.
*)
Theory holKernel
Libs
  preamble ml_monadBaseLib
Ancestors
  mlstring mllist ml_translator holSyntax holSyntaxExtra ml_monadBase

val _ = patternMatchesSyntax.temp_enable_pmatch();
val _ = monadsyntax.temp_add_monadsyntax()
val _ = monadsyntax.temp_enable_monad "st_ex";

val _ = hide "state";

(* type/term equality *)

Definition type_eq_def:
  (type_eq t1 t2 =
    if ptr_eq t1 t2 then T else
      case t1 of
      | Tyvar x1 => (case t2 of Tyvar x2 => (x1: mlstring) = x2 | _ => F)
      | Tyapp x1 a1 =>
          case t2 of
          | Tyapp x2 a2 => (x1: mlstring) = x2 ∧ type_list_eq a1 a2
          | _ => F) ∧
  (type_list_eq ts1 ts2 =
    if ptr_eq ts1 ts2 then T else
      case ts1 of
      | [] => (case ts2 of [] => T | _ => F)
      | t1::ts1 =>
          case ts2 of
          | t2::ts2 => type_eq t1 t2 ∧ type_list_eq ts1 ts2
          | _ => F)
End

Theorem type_eq_thm:
  (∀x y. type_eq x y ⇔ x = y) ∧ (∀xs ys. type_list_eq xs ys ⇔ xs = ys)
Proof
  ho_match_mp_tac type_eq_ind >> rw []
  >> once_rewrite_tac [type_eq_def]
  >> gvs [ptr_eq_def]
  >> CASE_TAC >> gvs []
  >> CASE_TAC >> gvs []
  >> metis_tac []
QED

Definition term_eq_def:
  term_eq t1 t2 =
    if ptr_eq t1 t2 then T else
      case t1 of
      | Var x1 ty1 =>
          (case t2 of
           | Var x2 ty2 => (x1: mlstring) = x2 ∧ type_eq ty1 ty2
           | _ => F)
      | Const x1 ty1 =>
          (case t2 of
           | Const x2 ty2 => (x1: mlstring) = x2 ∧ type_eq ty1 ty2
           | _ => F)
      | Comb s1 u1 =>
          (case t2 of
           | Comb s2 u2 => term_eq s1 s2 ∧ term_eq u1 u2
           | _ => F)
      | Abs s1 u1 =>
          case t2 of
          | Abs s2 u2 => term_eq s1 s2 ∧ term_eq u1 u2
          | _ => F
End

Theorem term_eq_thm:
  ∀x y. term_eq x y ⇔ x = y
Proof
  recInduct term_eq_ind >> rw []
  >> once_rewrite_tac [term_eq_def]
  >> gvs [ptr_eq_def]
  >> CASE_TAC >> gvs []
  >> CASE_TAC >> gvs [type_eq_thm]
  >> metis_tac []
QED

(* specialised list membership *)

Definition mlstring_mem_def:
  (mlstring_mem (x:mlstring) [] = F) ∧
  (mlstring_mem x (y::ys) = ((x = y) ∨ mlstring_mem x ys))
End

Theorem mlstring_mem_thm:
  ∀xs. mlstring_mem x xs ⇔ MEM x xs
Proof
  Induct >> simp [mlstring_mem_def]
QED

Definition term_mem_def:
  (term_mem x [] = F) ∧
  (term_mem x (y::ys) = (term_eq x y ∨ term_mem x ys))
End

Theorem term_mem_thm:
  ∀xs. term_mem x xs ⇔ MEM x xs
Proof
  Induct >> simp [term_mem_def, term_eq_thm]
QED

(* term list-as-set operations *)

Definition term_list_subtract_def:
  term_list_subtract l1 l2 = FILTER (\t. ~(term_mem t l2)) l1
End

Theorem term_list_subtract_thm:
  term_list_subtract = SUBTRACT_LIST
Proof
  simp [FUN_EQ_THM, term_list_subtract_def, SUBTRACT_LIST_def, term_mem_thm]
QED

Definition term_list_insert_def:
  term_list_insert x l = if term_mem x l then l else x::l
End

Theorem term_list_insert_thm:
  term_list_insert = INSERT_LIST
Proof
  simp [FUN_EQ_THM, term_list_insert_def, INSERT_LIST_def, term_mem_thm]
QED

Definition term_list_union_def:
  term_list_union l1 l2 = itlist term_list_insert l1 l2
End

Theorem term_list_union_thm:
  term_list_union l1 l2 = UNION_LIST l1 l2
Proof
  simp [term_list_union_def, UNION_LIST_def, term_list_insert_thm]
QED

(* mlstring list-as-set operations *)

Definition mlstring_list_insert_def:
  mlstring_list_insert x l = if mlstring_mem x l then l else x::l
End

Theorem mlstring_list_insert_thm:
  mlstring_list_insert = INSERT_LIST
Proof
  simp [FUN_EQ_THM, mlstring_list_insert_def, INSERT_LIST_def, mlstring_mem_thm]
QED

Definition mlstring_list_union_def:
  mlstring_list_union l1 l2 = itlist mlstring_list_insert l1 l2
End

Theorem mlstring_list_union_thm:
  mlstring_list_union = UNION_LIST
Proof
  simp [FUN_EQ_THM, mlstring_list_union_def, UNION_LIST_def,
        mlstring_list_insert_thm]
QED

Definition mlstring_list_subset_def:
  mlstring_list_subset l1 l2 = EVERY (\t. mlstring_mem t l2) l1
End

(* type/term comparison *)

Definition type_cmp_def:
  (type_cmp t1 t2 =
     if ptr_eq t1 t2 then Equal else
     case (t1,t2) of
     | (Tyvar x1,Tyvar x2) => mlstring$compare x1 x2
     | (Tyvar x1,Tyapp _ _) => Less
     | (Tyapp x1 a1,Tyvar _) => Greater
     | (Tyapp x1 a1,Tyapp x2 a2) =>
         case mlstring$compare x1 x2 of
         | Equal => type_list_cmp a1 a2
         | other => other) /\
  (type_list_cmp ts1 ts2 =
     if ptr_eq ts1 ts2 then Equal else
     case (ts1,ts2) of
     | ([],[]) => Equal
     | ([],t2::ts2) => Less
     | (t1::ts1,[]) => Greater
     | (t1::ts1,t2::ts2) =>
         (case type_cmp t1 t2 of
          | Equal => type_list_cmp ts1 ts2
          | other => other))
End

Definition term_cmp_def:
  term_cmp t1 t2 =
    if ptr_eq t1 t2 then Equal else
     case (t1,t2) of
       (Var x1 ty1,Var x2 ty2) =>
         (case mlstring$compare x1 x2 of
            Less => Less
          | Equal => type_cmp ty1 ty2
          | Greater => Greater)
     | (Var x1 ty1,Const v52 v53) => Less
     | (Var x1 ty1,Comb v54 v55) => Less
     | (Var x1 ty1,Abs v56 v57) => Less
     | (Const x1' ty1',Var v66 v67) => Greater
     | (Const x1' ty1',Const x2' ty2') =>
         (case mlstring$compare x1' x2' of
            Less => Less
          | Equal => type_cmp ty1' ty2'
          | Greater => Greater)
     | (Const x1' ty1',Comb v70 v71) => Less
     | (Const x1' ty1',Abs v72 v73) => Less
     | (Comb s1 t1,Var v82 v83) => Greater
     | (Comb s1 t1,Const v84 v85) => Greater
     | (Comb s1 t1,Comb s2 t2) =>
         (case term_cmp s1 s2 of
            Less => Less
          | Equal => term_cmp t1 t2
          | Greater => Greater)
     | (Comb s1 t1,Abs v88 v89) => Less
     | (Abs s1' t1',Var v98 v99) => Greater
     | (Abs s1' t1',Const v100 v101) => Greater
     | (Abs s1' t1',Comb v102 v103) => Greater
     | (Abs s1' t1',Abs s2' t2') =>
         case term_cmp s1' s2' of
           Less => Less
         | Equal => term_cmp t1' t2'
         | Greater => Greater
End

(* we reuse the datatypes of types and terms from the inference system *)

val type_size_def = holSyntaxTheory.type_size_def

(*
  type thm = Sequent of (term list * term)
*)

Datatype:
  thm = Sequent (term list) term
End

(*
  We define a record that holds the state, i.e.

  let the_type_constants = ref ["bool",0; "fun",2]x

  let the_term_constants =
     ref [("=", mk_fun_ty aty (mk_fun_ty aty bool_ty))]

  let the_axioms = ref ([]:thm list)

  The context is the global theory context tracked by the inference system, and
  subsumes the above references. But we use them instead for efficiency (and to
  be close to HOL Light).

  The oracle field is not a reference: it is the logical model of the source
  pointer-equality oracle, used by same_ptr (see ml_monad_oracleLib).
*)

Datatype:
  hol_refs = <| the_type_constants : (mlstring # num) list ;
                the_term_constants : (mlstring # type) list ;
                the_axioms : thm list ;
                the_context : update list ;
                oracle : num -> bool |>
End

Overload same_ptr =
  “Mptr_eq hol_refs_oracle (λoracle s. s with oracle := oracle)”

(* the state-exception monad *)

Datatype:
  hol_exn = Failure mlstring | Clash term
End

Type M = ``: (hol_refs, 'a, hol_exn) M``

(* deref/ref functions *)

val _ = define_monad_access_funs ``:hol_refs``;

(* failwith *)

val _ = define_monad_exception_functions ``:hol_exn`` ``:hol_refs``;
Overload failwith[local] = ``raise_Failure``
Overload raise_clash[local] = ``raise_Clash``
Overload handle_clash[local] = ``handle_Clash``

(* others *)

Definition try_def:
  try f x msg = (f x otherwise failwith msg)
End

(* define failing lookup function *)

Definition assoc_def:
  assoc s l =
    case l of
      [] => failwith «not in list»
    | ((x:mlstring,y:'b)::xs) => if s = x then do return y od else assoc s xs
End

Definition map_def:
  map f l =
    case l of
      [] => return []
    | (h::t) => do h <- f h ;
                   t <- map f t ;
                   return (h::t) od
End

(*
Definition app_def:
  app f l =
    pmatch l of
      [] => return ()
    | (h::t) => do f h ; app f t od
End

Definition first_def:
  first p l =
    pmatch l of
      [] => NONE
    | (h::t) => if p h then SOME h else first p t
End
*)

Definition forall_def:
  forall p l =
    case l of
      [] => return T
    | (h::t) => do ok <- p h ;
                   if ok then forall p t else return F od
End

(*
  let types() = !the_type_constants
*)

Definition types_def:
  types () = get_the_type_constants
End

(*
  let get_type_arity s = assoc s (!the_type_constants)
*)

Definition get_type_arity_def:
  get_type_arity s =
    do l <- get_the_type_constants ; assoc s l od
End

(*
  let new_type(name,arity) =
    if can get_type_arity name then
      failwith ("new_type: type "^name^" has already been declared")
    else the_type_constants := (name,arity)::(!the_type_constants)
*)

Definition add_def_def:
  add_def d = do defs <- get_the_context ;
                 set_the_context (d::defs) od
End

Definition add_type_def:
  add_type (name,arity) =
    do ok <- can get_type_arity name ;
       if ok then failwith («new_type: » ^ name ^ « has already been declared»)
             else do ts <- get_the_type_constants ;
                     set_the_type_constants ((name,arity)::ts) od od
End

Definition new_type_def:
  new_type (name,arity) =
    do add_type (name,arity);
       add_def (NewType name arity) od
End

(*
  let mk_type(tyop,args) =
    let arity = try get_type_arity tyop with Failure _ ->
      failwith ("mk_type: type "^tyop^" has not been defined") in
    if arity = length args then
      Tyapp(tyop,args)
    else failwith ("mk_type: wrong number of arguments to "^tyop)
*)

Definition mk_type_def:
  mk_type (tyop,args) =
    do arity <- try get_type_arity tyop
         («mk_type: type » ^ tyop ^ « has not been defined»);
       if (arity:num) = LENGTH args then
         return (Tyapp tyop args)
       else failwith («mk_type: wrong number of arguments to » ^ tyop)
    od
End

(*
  let mk_vartype v = Tyvar(v)
*)

Definition mk_vartype_def:
  mk_vartype v = Tyvar v
End

(*
  let dest_type =
    function
        (Tyapp (s,ty)) -> s,ty
      | (Tyvar _) -> failwith "dest_type: type variable not a constructor"
*)

Definition dest_type_def:
  dest_type t =
    case t of
      Tyapp s ty => do return (s,ty) od
    | Tyvar _ => do failwith «dest_type: type variable not a constructor» od
End

(*
  let dest_vartype =
    function
        (Tyapp(_,_)) -> failwith "dest_vartype: type constructor not a variable"
      | (Tyvar s) -> s
*)

Definition dest_vartype_def:
  dest_vartype t =
    case t of
      Tyapp _ _ => do failwith «dest_vartype: type constructor not a variable» od
    | Tyvar s => do return s od
End

(*
  let is_type = can dest_type
*)

Definition is_type_def:
  is_type t = case t of Tyapp s ty => T | _ => F
End

(*
  let is_vartype = can dest_vartype

  We optimise this by making it perform the pattern match directly.
*)

Definition is_vartype_def:
  is_vartype t = case t of Tyvar _ => T | _ => F
End

(*
  let rec tyvars =
      function
          (Tyapp(_,args)) -> itlist (union o tyvars) args []
        | (Tyvar v as tv) -> [tv]
*)

Definition tyvars_def:
  tyvars x =
    case x of (Tyapp _ args) => itlist mlstring_list_union (MAP tyvars args) []
            | (Tyvar tv) => [tv]
Termination
  WF_REL_TAC `measure (type_size)` THEN Induct_on `args`
  THEN FULL_SIMP_TAC (srw_ss()) [type_size_def]
  THEN REPEAT STRIP_TAC THEN FULL_SIMP_TAC std_ss [] THEN RES_TAC
  THEN REPEAT (POP_ASSUM (MP_TAC o SPEC_ALL)) THEN REPEAT STRIP_TAC
  THEN DECIDE_TAC
End

(*
  let rec type_subst i ty =
    match ty with
      Tyapp(tycon,args) ->
          let args' = qmap (type_subst i) args in
          if args' == args then ty else Tyapp(tycon,args')
      | _ -> rev_assocd ty i ty
*)


Definition rev_assocd_type_def:
  rev_assocd_type a l d =
    case l of
      [] => d
    | ((x,y)::l) => if type_eq y a then x else rev_assocd_type a l d
End

Definition rev_assocd_term_def:
  rev_assocd_term a l d =
    case l of
      [] => d
    | ((x,y)::l) => if term_eq y a then x else rev_assocd_term a l d
End

Definition type_subst_def:
  (type_subst i ty =
     case ty of
       Tyapp tycon args =>
          let args' = qmap_type_subst i args in
          if ptr_eq args' args then ty else Tyapp tycon args'
     | _ => rev_assocd_type ty i ty) ∧
  (qmap_type_subst i l =
     case l of
     | h::t => let h' = type_subst i h and t' = qmap_type_subst i t in
               if ptr_eq h' h ∧ ptr_eq t' t then l else h'::t'
     | _ => l)
End

(*
  let bool_ty = mk_type("bool",[]);;
  let mk_fun_ty ty1 ty2 = mk_type("fun",[ty1; ty2]);;
  let aty = mk_vartype "A";;
  let bty = mk_vartype "B";;
*)

Definition bool_ty_def:
  bool_ty = Tyapp «bool» []
End

Definition mk_fun_ty_def:
  mk_fun_ty ty1 ty2 = Tyapp «fun» [ty1; ty2]
End

Definition aty_def:
  aty = Tyvar «A»
End

Definition bty_def:
  bty = Tyvar «B»
End

(*
  let constants() = !the_term_constants
*)

Definition constants_def:
  constants () = get_the_term_constants
End

(*
  let get_const_type s = assoc s (!the_term_constants)
*)

Definition get_const_type_def:
  get_const_type s =
    do l <- get_the_term_constants ; assoc s l od
End

(*
  let rec type_of tm =
    match tm with
      Var(_,ty) -> ty
    | Const(_,ty) -> ty
    | Comb(s,_) -> hd(tl(snd(dest_type(type_of s))))
    | Abs(Var(_,ty),t) -> mk_fun_ty ty (type_of t)
*)

Definition type_of_def:
  type_of tm =
    case tm of
      Var _ ty => return ty
    | Const _ ty => return ty
    | Comb s _ => do ty <- type_of s ;
                     x <- dest_type ty ;
                     case x of (_,_::ty1::_) => return ty1
                             | _ => failwith «match»
                  od
    | Abs (Var _ ty) t => do x <- type_of t; return (mk_fun_ty ty x) od
    | _ => failwith «match»
End


(* alphavars and raconv do not appear to be part of HOL Light's fusion.ml
   (anymore?). My understanding is that they are equality versions of the
   ternary comparisons ordav and orda, respectively. *)

Definition alphavars_def:
  (alphavars [] x1 x2 ⇔ term_eq x1 x2) ∧
  (alphavars ((t1,t2)::env) x1 x2 ⇔
     if term_eq x1 t1 then term_eq x2 t2
     else if term_eq x2 t2 then F
     else alphavars env x1 x2)
End

Definition raconv_def:
  raconv env tm1 tm2 =
    if ptr_eq tm1 tm2 ∧ EVERY (λ(x,y). term_eq x y) env then T else
    case (tm1,tm2) of
      (Var _ _, Var _ _) => alphavars env tm1 tm2
    | (Const _ _, Const _ _) => (term_eq tm1 tm2)
    | (Comb s1 t1, Comb s2 t2) => raconv env s1 s2 /\ raconv env t1 t2
    | (Abs v1 t1, Abs v2 t2) =>
       (case (v1,v2) of
          (Var n1 ty1, Var n2 ty2) => (type_eq ty1 ty2) /\
                                      raconv ((v1,v2)::env) t1 t2
        | _ => F)
    | _ => F
End

Definition aconv_def:
  aconv tm1 tm2 = raconv [] tm1 tm2
End

(*
  let is_var = function (Var(_,_)) -> true | _ -> false
  let is_const = function (Const(_,_)) -> true | _ -> false
  let is_abs = function (Abs(_,_)) -> true | _ -> false
  let is_comb = function (Comb(_,_)) -> true | _ -> false
*)

Definition is_var_def:
  is_var x = case x of (Var _ _) => T | _ => F
End
Definition is_const_def:
  is_const x = case x of (Const _ _) => T | _ => F
End
Definition is_abs_def:
  is_abs x = case x of (Abs _ _) => T | _ => F
End
Definition is_comb_def:
  is_comb x = case x of (Comb _ _) => T | _ => F
End

(*
  let mk_var(v,ty) = Var(v,ty)
*)

Definition mk_var_def:
  mk_var(v,ty) = Var v ty
End

(*
  let mk_const(name,theta) =
    let uty = try get_const_type name with Failure _ ->
      failwith "mk_const: not a constant name" in
    Const(name,type_subst theta uty)
*)

Definition mk_const_def:
  mk_const(name,theta) =
    do uty <- try get_const_type name
         «mk_const: not a constant name» ;
       return (Const name (type_subst theta uty))
    od
End

(*
  let mk_abs(bvar,bod) =
    match bvar with
      Var(_,_) -> Abs(bvar,bod)
    | _ -> failwith "mk_abs: not a variable"
*)

Definition mk_abs_def:
  mk_abs(bvar,bod) =
    case bvar of
      Var n ty => return (Abs bvar bod)
    | _ => failwith «mk_abs: not a variable»
End

(*
  let mk_comb(f,a) =
    match type_of f with
      Tyapp("fun",[ty;_]) when ty = type_of a -> Comb(f,a)
    | _ -> failwith "mk_comb: types do not agree"
*)

Definition mk_comb_def:
  mk_comb(f,a) =
    do tyf <- type_of f ;
       tya <- type_of a ;
       case tyf of
         Tyapp «fun» [ty;_] => if type_eq tya ty then return (Comb f a) else
                                 failwith «mk_comb: types do not agree»
       | _ => failwith «mk_comb: types do not agree»
    od
End

(*
  let dest_var =
    function (Var(s,ty)) -> s,ty | _ -> failwith "dest_var: not a variable"

  let dest_const =
    function (Const(s,ty)) -> s,ty | _ -> failwith "dest_const: not a constant"

  let dest_comb =
    function (Comb(f,x)) -> f,x | _ -> failwith "dest_comb: not a combination"

  let dest_abs =
    function (Abs(v,b)) -> v,b | _ -> failwith "dest_abs: not an abstraction"
*)

Definition dest_var_def:
  dest_var tm = case tm of Var s ty => return (s,ty)
                         | _ => failwith «dest_var: not a variable»
End

Definition dest_const_def:
  dest_const tm = case tm of Const s ty => return (s,ty)
                           | _ => failwith «dest_const: not a constant»
End

Definition dest_comb_def:
  dest_comb tm = case tm of Comb f x => return (f,x)
                          | _ => failwith «dest_comb: not a combination»
End

Definition dest_abs_def:
  dest_abs tm = case tm of Abs v b => return (v,b)
                         | _ => failwith «dest_abs: not an abstraction»
End

(*
  let rec frees tm =
    match tm with
      Var(_,_) -> [tm]
    | Const(_,_) -> []
    | Abs(bv,bod) -> subtract (frees bod) [bv]
    | Comb(s,t) -> union (frees s) (frees t)
*)

Definition frees_def:
  frees tm =
    case tm of
      Var _ _ => [tm]
    | Const _ _ => []
    | Abs bv bod => term_list_subtract (frees bod) [bv]
    | Comb s t => term_list_union (frees s) (frees t)
End

(*
  let freesl tml = itlist (union o frees) tml []
*)

Definition freesl_def:
  freesl tml = itlist (term_list_union o frees) tml []
End

(*
  let rec freesin acc tm =
    match tm with
      Var(_,_) -> mem tm acc
    | Const(_,_) -> true
    | Abs(bv,bod) -> freesin (bv::acc) bod
    | Comb(s,t) -> freesin acc s & freesin acc t
*)

Definition freesin_def:
  freesin acc tm =
    case tm of
      Var _ _ => term_mem tm acc
    | Const _ _ => T
    | Abs bv bod => freesin (bv::acc) bod
    | Comb s t => freesin acc s /\ freesin acc t
End

(*
  let rec vfree_in v tm =
    match tm with
      Abs(bv,bod) -> v <> bv & vfree_in v bod
    | Comb(s,t) -> vfree_in v s or vfree_in v t
    | _ -> tm = v
*)

Definition vfree_in_def:
  vfree_in v tm =
    case tm of
      Abs bv bod => ~term_eq v bv /\ vfree_in v bod
    | Comb s t => vfree_in v s \/ vfree_in v t
    | _ => term_eq tm v
End

Theorem vfree_in_thm:
   !name ty y. (VFREE_IN (Var name ty) y = vfree_in (Var name ty) y)
Proof
  ntac 2 gen_tac >> Induct >> simp[VFREE_IN_def,Once vfree_in_def,term_eq_thm] >>
  simp[Once vfree_in_def,SimpRHS] >>
  BasicProvers.CASE_TAC >>
  simp[Q.SPECL[`Var x1 ty1`,`Var x2 ty2`]vfree_in_def, term_eq_thm] >>
  simp[Q.SPECL[`Var x1 ty1`,`Const x2 ty2`]vfree_in_def, term_eq_thm] >>
  simp[Q.SPECL[`Var x1 ty1`,`Comb x2 ty2`]vfree_in_def] >>
  simp[Q.SPECL[`Var x1 ty1`,`Abs x2 ty2`]vfree_in_def, term_eq_thm] >>
  METIS_TAC[]
QED

(*
  let rec type_vars_in_term tm =
    match tm with
      Var(_,ty)        -> tyvars ty
    | Const(_,ty)      -> tyvars ty
    | Comb(s,t)        -> union (type_vars_in_term s) (type_vars_in_term t)
    | Abs(Var(_,ty),t) -> union (tyvars ty) (type_vars_in_term t)

  The Abs pmatch is modified slightly.
*)

Definition type_vars_in_term_def:
  type_vars_in_term tm =
    case tm of
      Var _ ty   => tyvars ty
    | Const _ ty => tyvars ty
    | Comb s t   => mlstring_list_union (type_vars_in_term s) (type_vars_in_term t)
    | Abs v t    => mlstring_list_union (type_vars_in_term v) (type_vars_in_term t)
End

(*
  let rec variant avoid v =
    if not(exists (vfree_in v) avoid) then v else
    match v with
      Var(s,ty) -> variant avoid (Var(s^"'",ty))
    | _ -> failwith "variant: not a variable"

  This function requires a non-trivial terminiation proof. We make
  this a non-failing function to make it pure.
*)

Definition variant_def:
  variant avoid v =
    if EXISTS (vfree_in v) avoid then
    case v of
       Var s ty => variant avoid (Var(s ^ «'») ty)
    | _ => v else v
Termination
  WF_REL_TAC `measure (\(avoid,v).
     let n = SUM_SET (BIGUNION (set (MAP (λa. {strlen x + 1 | ∃ty. VFREE_IN (Var x ty) a}) avoid))) in
       n - (case v of Var x ty => strlen x | _ => 0))` >>
   gen_tac >> Cases >> srw_tac[][strlen_def,strcat_thm] >>
   qsuff_tac`STRLEN s' < n` >- simp[] >>
   simp[Abbr`n`] >> fs[GSYM vfree_in_thm,EXISTS_MEM] >>
   match_mp_tac SUM_SET_IN_LT >>
   qexists_tac`STRLEN s' + 1` >> simp[MEM_MAP,PULL_EXISTS] >>
   map_every qexists_tac[`e`,`strlit s'`,`ty`] >> simp[] >> rw[] >>
   qmatch_abbrev_tac`FINITE s` >>
   `s = IMAGE (λ(x,ty). strlen x + 1) {(x,ty) | VFREE_IN (Var x ty) a}` by (
     simp[Abbr`s`,pred_setTheory.EXTENSION,PULL_EXISTS,strlen_def] ) >>
   pop_assum SUBST1_TAC >>
   match_mp_tac pred_setTheory.IMAGE_FINITE >>
   simp[]
End

Theorem EXISTS_IMP[local]:
  !xs p. EXISTS p xs ==> ?x. MEM x xs /\ p x
Proof
  Induct THEN SIMP_TAC (srw_ss()) [EXISTS_DEF] THEN METIS_TAC []
QED

Theorem MEM_term_list_subtract[local]:
  !y z x. MEM x (term_list_subtract y z) = (MEM x y /\ ~MEM x z)
Proof
  simp [term_list_subtract_def,MEM_FILTER, term_mem_thm] >> metis_tac []
QED

Theorem vfree_in_IMP[local]:
  !(t:term) x v. vfree_in (Var v ty) x ==> MEM (Var v ty) (frees x)
Proof
  HO_MATCH_MP_TAC (SIMP_RULE std_ss [] (vfree_in_ind))
  THEN REPEAT STRIP_TAC THEN Cases_on `x` THEN POP_ASSUM MP_TAC
  THEN ONCE_REWRITE_TAC [vfree_in_def,frees_def]
  THEN FULL_SIMP_TAC (srw_ss()) [term_eq_thm, term_list_union_thm]
  THEN FULL_SIMP_TAC (srw_ss()) [MEM_UNION_LIST,MEM_term_list_subtract]
  THEN REPEAT STRIP_TAC THEN RES_TAC THEN ASM_SIMP_TAC std_ss []
QED

(*
  let vsubst =
    let rec vsubst ilist tm =
      match tm with
        Var(_,_) -> rev_assocd tm ilist tm
      | Const(_,_) -> tm
      | Comb(s,t) -> let s' = vsubst ilist s and t' = vsubst ilist t in
                     if s' == s & t' == t then tm else Comb(s',t')
      | Abs(v,s) -> let ilist' = filter (fun (t,x) -> x <> v) ilist in
                    if ilist' = [] then tm else
                    let s' = vsubst ilist' s in
                    if s' == s then tm else
                    if exists (fun (t,x) -> vfree_in v t & vfree_in x s) ilist'
                    then let v' = variant [s'] v in
                         Abs(v',vsubst ((v',v)::ilist') s)
                    else Abs(v,s') in
    fun theta ->
      if theta = [] then (fun tm -> tm) else
      if forall (fun (t,x) -> type_of t = snd(dest_var x)) theta
      then vsubst theta else failwith "vsubst: Bad substitution list"
*)

Definition vsubst_aux_def:
  vsubst_aux ilist tm =
    case tm of
      Var _ _ => rev_assocd_term tm ilist tm
    | Const _ _ => tm
    | Comb s t => let s' = vsubst_aux ilist s in
                  let t' = vsubst_aux ilist t in
                    if ptr_eq s' s ∧ ptr_eq t' t then tm else Comb s' t'
    | Abs v s  => if ~is_var v then tm else
                  let ilist' = FILTER (\(t,x). ~term_eq x v) ilist in
                  if ilist' = [] then tm else
                  if EXISTS (\(t,x). vfree_in v t /\ vfree_in x s) ilist'
                  then
                    (* computes the free variables of vsubst_aux ilist' s *)
                    let avoid = MAP (λtm. rev_assocd_term tm ilist' tm)
                                    (frees s) in
                    let v' = variant avoid v in
                         Abs v' (vsubst_aux ((v',v)::ilist') s)
                  else let s' = vsubst_aux ilist' s in
                    if ptr_eq s' s then tm else Abs v s'
End

Definition vsubst_def:
  vsubst theta tm =
    if theta = [] then return tm else
    do ok <- forall (\(t,x). do ty <- type_of t ;
                                vty <- dest_var x ;
                                return (type_eq ty (SND vty)) od) theta ;
       if ok
       then return (vsubst_aux theta tm)
       else failwith «vsubst: Bad substitution list» od
End

(*
  let inst =
    let rec inst env tyin tm =
      match tm with
        Var(n,ty)   -> let ty' = type_subst tyin ty in
                       let tm' = if ty' == ty then tm else Var(n,ty') in
                       if rev_assocd tm' env tm = tm then tm'
                       else raise (Clash tm')
      | Const(c,ty) -> let ty' = type_subst tyin ty in
                       if ty' == ty then tm else Const(c,ty')
      | Comb(f,x)   -> let f' = inst env tyin f and x' = inst env tyin x in
                       if f' == f & x' == x then tm else Comb(f',x')
      | Abs(y,t)    -> let y' = inst [] tyin y in
                       let env' = (y,y')::env in
                       try let t' = inst env' tyin t in
                           if y' == y & t' == t then tm else Abs(y',t')
                       with (Clash(w') as ex) ->
                       if w' <> y' then raise ex else
                       let ifrees = map (inst [] tyin) (frees t) in
                       let y'' = variant ifrees y' in
                       let z = Var(fst(dest_var y''),snd(dest_var y)) in
                       inst env tyin (Abs(z,vsubst[z,y] t)) in
      fun tyin -> if tyin = [] then fun tm -> tm else inst [] tyin
*)

Definition my_term_size_def:
  (my_term_size (Var _ _) = 1:num) /\
  (my_term_size (Const _ _) = 1) /\
  (my_term_size (Comb s1 s2) = 1 + my_term_size s1 + my_term_size s2) /\
  (my_term_size (Abs s1 s2) = 1 + my_term_size s1 + my_term_size s2)
End

Theorem my_term_size_variant[local]:
  !avoid t. my_term_size (variant avoid t) = my_term_size t
Proof
  HO_MATCH_MP_TAC (variant_ind) THEN REPEAT STRIP_TAC
  THEN ONCE_REWRITE_TAC [variant_def]
  THEN Cases_on `t` THEN FULL_SIMP_TAC (srw_ss()) []
  THEN SRW_TAC [] [] THEN RES_TAC
  THEN FULL_SIMP_TAC std_ss [my_term_size_def]
QED

Theorem is_var_variant[local]:
  !avoid t. is_var (variant avoid t) = is_var t
Proof
  HO_MATCH_MP_TAC (variant_ind) THEN REPEAT STRIP_TAC
  THEN ONCE_REWRITE_TAC [variant_def]
  THEN Cases_on `t` THEN FULL_SIMP_TAC (srw_ss()) []
  THEN SRW_TAC [] [] THEN RES_TAC
  THEN FULL_SIMP_TAC (srw_ss()) [my_term_size_def,fetch "-" "is_var_def"]
QED

val my_term_size_vsubst_aux = Q.prove(
  `!t xs. EVERY (\x. is_var (FST x)) xs ==>
           (my_term_size (vsubst_aux xs t) = my_term_size t)`,
  Induct THEN1
   (FULL_SIMP_TAC (srw_ss()) [my_term_size_def,Once (fetch "-" "vsubst_aux_def")]
    THEN Induct_on `xs` THEN1 (EVAL_TAC THEN SRW_TAC [] [my_term_size_def])
    THEN Cases
    THEN ASM_SIMP_TAC (srw_ss()) [EVERY_DEF,Once (fetch "-" "rev_assocd_term_def")]
    THEN FULL_SIMP_TAC (srw_ss()) []
    THEN Cases THEN SRW_TAC [] [] THEN Cases_on `q`
    THEN FULL_SIMP_TAC (srw_ss()) [fetch "-" "is_var_def",my_term_size_def])
  THEN ASM_SIMP_TAC (srw_ss()) [my_term_size_def,
         Once (fetch "-" "vsubst_aux_def"),LET_DEF]
  THEN reverse (SRW_TAC [] [my_term_size_def])
  THEN1 (Q.PAT_X_ASSUM `!bbbb. xx ==> bbb` MATCH_MP_TAC
         THEN FULL_SIMP_TAC (srw_ss()) [EVERY_MEM,FILTER,MEM_FILTER])
  THEN Cases_on `is_var t` THEN FULL_SIMP_TAC std_ss [my_term_size_variant]
  THEN Q.PAT_X_ASSUM `!bbbb. xx ==> bbb` MATCH_MP_TAC
  THEN FULL_SIMP_TAC (srw_ss()) [EVERY_MEM,FILTER,MEM_FILTER,is_var_variant])
  |> Q.SPECL [`t`,`[(Var v ty,x)]`]
  |> SIMP_RULE (srw_ss()) [EVERY_DEF,fetch "-" "is_var_def"]

Theorem ZERO_LT_term_size[local]:
  !t. 0 < my_term_size t
Proof
  Cases THEN EVAL_TAC THEN DECIDE_TAC
QED

Definition inst_aux_def:
  (inst_aux (env:(term # term) list) tyin tm) =
    case tm of
      Var n ty   => let ty' = type_subst tyin ty in
                    let tm' = if ptr_eq ty' ty then tm else Var n ty' in
                    if term_eq (rev_assocd_term tm' env tm) tm then return tm'
                    else raise_clash tm'
    | Const c ty => let ty' = type_subst tyin ty in
                    if ptr_eq ty' ty then return tm else return (Const c ty')
    | Comb f x   => do f' <- inst_aux env tyin f ;
                       x' <- inst_aux env tyin x ;
                       if (ptr_eq f f') ∧ (ptr_eq x x')
                       then return tm
                       else return (Comb f' x') od
    | Abs y t    => do (y':term) <- inst_aux [] tyin y ;
                       env' <- return ((y,y')::env) ;
                       handle_clash
                        (do t' <- inst_aux env' tyin t ;
                            if ptr_eq y y' ∧ ptr_eq t t'
                              then return tm
                              else return (Abs y' t') od)
                        (\w'.
                         if ~term_eq w' y' then raise_clash w' else
                         do temp <- inst_aux [] tyin t ;
                            y' <- return (variant (frees temp) y') ;
                            (v1,ty') <- dest_var y' ;
                            (v2,ty) <- dest_var y ;
                            t' <- inst_aux ((Var v1 ty,Var v1 ty')::env) tyin
                                    (vsubst_aux [(Var v1 ty,y)] t) ;
                            return (Abs y' t') od)
                    od
Termination
  WF_REL_TAC `measure (\(env,tyin,tm). my_term_size tm)`
   THEN SIMP_TAC (srw_ss()) [my_term_size_def]
   THEN REPEAT STRIP_TAC
   THEN FULL_SIMP_TAC std_ss [my_term_size_vsubst_aux]
   THEN DECIDE_TAC
End

Definition inst_def:
  inst tyin tm = if tyin = [] then return tm else inst_aux [] tyin tm
End

(*
  let rator tm =
    match tm with
      Comb(l,r) -> l
    | _ -> failwith "rator: Not a combination";;

  let rand tm =
    match tm with
      Comb(l,r) -> r
    | _ -> failwith "rand: Not a combination";;
*)

Definition rator_def:
  rator tm =
    case tm of
      Comb l r => return l
    | _ => failwith «rator: Not a combination»
End

Definition rand_def:
  rand tm =
    case tm of
      Comb l r => return r
    | _ => failwith «rand: Not a combination»
End

(*
  let safe_mk_eq l r =
    let ty = type_of l in
    Comb(Comb(Const("=",Tyapp("fun",[ty;Tyapp("fun",[ty;bool_ty])])),l),r)
*)
Definition safe_mk_eq_def:
  safe_mk_eq l r =
  do
    ty <- type_of l;
    return (Comb (Comb (Const «=» (Tyapp «fun» [ty; Tyapp «fun» [ty;bool_ty]])) l) r)
  od
End

(*
  let mk_eq =
    let eq = mk_const("=",[]) in
    fun (l,r) ->
      try let ty = type_of l in
          let eq_tm = inst [ty,aty] eq in
          mk_comb(mk_comb(eq_tm,l),r)
      with Failure _ -> failwith "mk_eq";;
*)

Definition mk_eq_def:
  mk_eq (l,r) =
    try (\(l,r).
           do ty <- type_of l ;
              eq <- mk_const(«=»,[]) ;
              eq_tm <- inst [(ty,aty)] eq ;
              t <- mk_comb(eq_tm,l) ;
              t <- mk_comb(t,r) ;
              return t
           od) (l,r) «mk_eq»
End

(*
  let dest_eq tm =
    match tm with
      Comb(Comb(Const("=",_),l),r) -> l,r
    | _ -> failwith "dest_eq";;

  let is_eq tm =
    match tm with
      Comb(Comb(Const("=",_),_),_) -> true
    | _ -> false;;
*)

Definition dest_eq_def:
  dest_eq tm =
    case tm of
      Comb (Comb (Const «=» _) l) r => return (l,r)
    | _ => failwith «dest_eq»
End

Definition is_eq_def:
  is_eq tm =
    case tm of
      Comb (Comb (Const «=» _) l) r => T
    | _ => F
End

Definition ordav_def:
  (ordav [] x1 x2 ⇔ term_cmp x1 x2) ∧
  (ordav ((t1,t2)::env) x1 x2 ⇔
    if term_eq x1 t1 then
      if term_eq x2 t2 then EQUAL
      else LESS
    else if term_eq x2 t2 then GREATER
    else ordav env x1 x2)
End

(*
  let rec orda env tm1 tm2 =
    if tm1 == tm2 && forall (fun (x,y) -> x = y) env then 0 else
    match (tm1,tm2) with
      Var(x1,ty1),Var(x2,ty2) -> ordav env tm1 tm2
    | Const(x1,ty1),Const(x2,ty2) -> compare tm1 tm2
    | Comb(s1,t1),Comb(s2,t2) ->
          let c = orda env s1 s2 in if c <> 0 then c else orda env t1 t2
    | Abs(Var(_,ty1) as x1,t1),Abs(Var(_,ty2) as x2,t2) ->
          let c = compare ty1 ty2 in
          if c <> 0 then c else orda ((x1,x2)::env) t1 t2
    | Const(_,_),_ -> -1
    | _,Const(_,_) -> 1
    | Var(_,_),_ -> -1
    | _,Var(_,_) -> 1
    | Comb(_,_),_ -> -1
    | _,Comb(_,_) -> 1
*)

Definition orda_def:
  orda env t1 t2 =
    if ptr_eq t1 t2 ∧ EVERY (λ(x,y). term_eq x y) env then EQUAL else
      case (t1,t2) of
      | (Var _ _, Var _ _) => ordav env t1 t2
      | (Const _ _, Const _ _) => term_cmp t1 t2
      | (Comb s1 t1, Comb s2 t2) =>
        (let c = orda env s1 s2 in
           if c ≠ EQUAL then c else orda env t1 t2)
      | (Abs s1 t1, Abs s2 t2) =>
        (let c = type_cmp (typeof s1) (typeof s2) in
           if c ≠ EQUAL then c else orda ((s1,s2)::env) t1 t2)
      | (Var _ _, _) => LESS
      | (_, Var _ _) => GREATER
      | (Const _ _, _) => LESS
      | (_, Const _ _) => GREATER
      | (Comb _ _, _) => LESS
      | (_, Comb _ _) => GREATER
End

Definition term_union_def:
  term_union l1 l2 =
    case (l1,l2) of
    | ([],l2) => l2
    | (l1,[]) => l1
    | (h1::t1,h2::t2) =>
      let c = orda [] h1 h2 in
      if c = EQUAL then h1::(term_union t1 t2)
      else if c = LESS then h1::(term_union t1 l2)
      else h2::(term_union l1 t2)
End

Definition term_remove_def:
  term_remove t l =
  case l of
  | [] => l
  | (s::ss) =>
    let c = orda [] t s in
    if c = GREATER then
      (let ss' = term_remove t ss in
       if ptr_eq ss' ss then l else s::ss')
    else if c = EQUAL then ss else l
End

(*
  let dest_thm (Sequent(asl,c)) = (asl,c)

  let hyp (Sequent(asl,c)) = asl

  let concl (Sequent(asl,c)) = c
*)

Definition dest_thm_def:
  dest_thm (Sequent asl c) = (asl,c)
End
Definition hyp_def:
  hyp (Sequent asl c) = asl
End
Definition concl_def:
  concl (Sequent asl c) = c
End

(*
  let REFL tm =
    Sequent([],safe_mk_eq tm tm)
*)

Definition REFL_def:
  REFL tm = do eq <- safe_mk_eq tm tm; return (Sequent [] eq) od
End

(*
  let TRANS (Sequent(asl1,c1)) (Sequent(asl2,c2)) =
    match (c1,c2) with
      Comb((Comb(Const("=",_),_) as eql),m1),Comb(Comb(Const("=",_),m2),r)
        when alphaorder m1 m2 = 0 -> Sequent(term_union asl1 asl2,Comb(eql,r))
    | _ -> failwith "TRANS"
*)

val _ = PmatchHeuristics.with_classic_heuristic Define `
  TRANS (Sequent asl1 c1) (Sequent asl2 c2) =
    case (c1,c2) of
      (Comb eql m1, Comb (Comb (Const «=» _) m2) r) =>
        (case eql of
           (Comb (Const «=» _) l) =>
            if aconv m1 m2 then return (Sequent (term_union asl1 asl2) (Comb eql r))
            else failwith «TRANS»
         | _ => failwith «TRANS»)
    | _ => failwith «TRANS»`

(* some in-kernel but derivable rules (TRANS is also in this category) *)

Definition SYM_def:
  SYM (Sequent asl eq) =
    case eq of
      Comb (Comb (Const «=» t) l) r =>
        return (Sequent asl (Comb (Comb (Const «=» t) r) l))
    | _ => failwith «SYM»
End

Definition PROVE_HYP_def:
  PROVE_HYP (Sequent asl1 c1) (Sequent asl2 c2) =
    return (Sequent (term_union asl2 (term_remove c2 asl1)) c1)
End

Definition list_to_hypset_def:
  (list_to_hypset [] a = a) ∧
  (list_to_hypset (h::hs) a =
   list_to_hypset hs (term_union [h] a))
End

Definition ALPHA_THM_def:
  ALPHA_THM (Sequent h c) (h',c') =
  if aconv c c' then
    let h' = list_to_hypset h' [] in
    if EVERY (λx. EXISTS (aconv x) h') h then
      do
        tys <- map type_of h';
        if EVERY (λty. type_eq ty bool_ty) tys then
          return (Sequent h' c')
        else failwith «ALPHA_THM»
      od
    else failwith «ALPHA_THM»
  else failwith «ALPHA_THM»
End

(* -- *)

(*
  let MK_COMB(Sequent(asl1,c1),Sequent(asl2,c2)) =
     match (c1,c2) with
       Comb(Comb(Const("=",_),l1),r1),Comb(Comb(Const("=",_),l2),r2) ->
        (match type_of r1 with
           Tyapp("fun",[ty;_]) when compare ty (type_of r2) = 0
             -> Sequent(term_union asl1 asl2,
                        safe_mk_eq (Comb(l1,l2)) (Comb(r1,r2)))
         | _ -> failwith "MK_COMB: types do not agree")
     | _ -> failwith "MK_COMB: not both equations"
*)

val _ = PmatchHeuristics.with_classic_heuristic Define `
  MK_COMB (Sequent asl1 c1,Sequent asl2 c2) =
   case (c1,c2) of
     (Comb (Comb (Const «=» _) l1) r1, Comb (Comb (Const «=» _) l2) r2) =>
       do r1_ty <- type_of r1;
          (case r1_ty of
             Tyapp «fun» [ty;_] =>
               do
                 r2_ty <- type_of r2;
                 if type_eq r2_ty ty then
                   do
                     eq <- safe_mk_eq (Comb l1 l2) (Comb r1 r2);
                     return (Sequent (term_union asl1 asl2) eq)
                   od
                 else failwith «MK_COMB: types do not agree»
               od
           | _ => failwith «MK_COMB: types do not agree»)
       od
   | _ => failwith «MK_COMB: not both equations»`

(*
  let ABS v (Sequent(asl,c)) =
    match (v,c) with
      Var(_,_),Comb(Comb(Const("=",_),l),r) when not(exists (vfree_in v) asl)
         -> Sequent(asl,safe_mk_eq (Abs(v,l)) (Abs(v,r)))
    | _ -> failwith "ABS";;
*)

Definition ABS_def:
  ABS v (Sequent asl c) =
    case (v,c) of
      (Var _ _, Comb (Comb (Const «=» _) l) r) =>
        if EXISTS (vfree_in v) asl
        then failwith «ABS: variable is free in assumptions»
        else do eq <- safe_mk_eq (Abs v l) (Abs v r) ;
                return (Sequent asl eq) od
    | _ => failwith «ABS: not an equation»
End

(*
  let BETA tm =
    match tm with
      Comb(Abs(v,bod),arg) when compare arg v = 0
        -> Sequent([],safe_mk_eq tm bod)
    | _ -> failwith "BETA: not a trivial beta-redex"
*)

Definition BETA_def:
  BETA tm =
    case tm of
      Comb (Abs v bod) arg =>
        if term_eq arg v then do eq <- safe_mk_eq tm bod ; return (Sequent [] eq) od
        else failwith «BETA: not a trivial beta-redex»
    | _ => failwith «BETA: not a trivial beta-redex»
End

(*
  let ASSUME tm =
    if type_of tm = bool_ty then Sequent([tm],tm)
    else failwith "ASSUME: not a proposition"
*)

Definition ASSUME_def:
  ASSUME tm =
    do ty <- type_of tm ;
       if type_eq ty bool_ty then return (Sequent [tm] tm)
       else failwith «ASSUME: not a proposition» od
End

(*
  let EQ_MP (Sequent(asl1,eq)) (Sequent(asl2,c)) =
    match eq with
      Comb(Comb(Const("=",_),l),r) when aconv l c
        -> Sequent(term_union asl1 asl2,r)
    | _ -> failwith "EQ_MP"
*)

Definition EQ_MP_def:
  EQ_MP (Sequent asl1 eq) (Sequent asl2 c) =
    case eq of
      Comb (Comb (Const «=» _) l) r =>
        if aconv l c then return (Sequent (term_union asl1 asl2) r)
                     else failwith «EQ_MP»
    | _ => failwith «EQ_MP»
End

(*
  let DEDUCT_ANTISYM_RULE (Sequent(asl1,c1)) (Sequent(asl2,c2)) =
    let asl1' = term_remove c2 asl1 and asl2' = term_remove c1 asl2 in
    Sequent(term_union asl1' asl2',safe_mk_eq c1 c2)
*)

Definition DEDUCT_ANTISYM_RULE_def:
  DEDUCT_ANTISYM_RULE (Sequent asl1 c1) (Sequent asl2 c2) =
    let asl1' = term_remove c2 asl1 in
    let asl2' = term_remove c1 asl2 in
      do eq <- safe_mk_eq c1 c2 ;
         return (Sequent (term_union asl1' asl2') eq) od
End

Definition term_image_def:
  term_image f l =
  case l of
    [] => return l
  | (h::t) => do h' <- f h ;
                 t' <- term_image f t ;
                 return ( if ptr_eq h' h ∧ ptr_eq t' t then l
                          else term_union [h'] t' ) od
End

(*
  let INST_TYPE theta (Sequent(asl,c)) =
    let inst_fun = inst theta in
    Sequent(map inst_fun asl,inst_fun c)
*)

Definition INST_TYPE_def:
  INST_TYPE theta (Sequent asl c) =
    let inst_fun = inst theta in
      do l <- term_image inst_fun asl ;
         x <- inst_fun c ;
         return (Sequent l x) od
End

(*
  let INST theta (Sequent(asl,c)) =
    let inst_fun = vsubst theta in
    Sequent(map inst_fun asl,inst_fun c)
*)

Definition INST_def:
  INST theta (Sequent asl c) =
    let inst_fun = vsubst theta in
      do l <- term_image inst_fun asl ;
         x <- inst_fun c ;
         return (Sequent l x) od
End

(*
  let axioms() = !the_axioms
*)

Definition axioms_def:
  axioms () = get_the_axioms
End

(*
  let new_axiom tm =
    if fst(dest_type(type_of tm)) = "bool" then
      let th = Sequent([],tm) in
       (the_axioms := th::(!the_axioms); th)
    else failwith "new_axiom: Not a proposition"
*)

Definition new_axiom_def:
  new_axiom tm =
    do ty <- type_of tm ;
       if type_eq ty bool_ty then
         do th <- return (Sequent [] tm) ;
            ax <- get_the_axioms ;
            set_the_axioms (th :: ax) ;
            add_def (NewAxiom tm) ;
            return th od
       else
         failwith «new_axiom: Not a proposition»
    od
End

Definition first_dup_def:
  first_dup ls acc =
  case ls of
  | [] => NONE
  | (h::t) =>
    if mlstring_mem h acc then SOME h else first_dup t (h::acc)
End

Definition add_constants_def:
  add_constants ls =
    do cs <- get_the_term_constants ;
       case first_dup (MAP FST ls) (MAP FST cs) of
       | SOME name => failwith («add_constants: » ^ name ^ « appears twice or has already been declared»)
       | NONE => set_the_term_constants (ls++cs) od
End

Definition new_specification_def:
  new_specification (Sequent eqs p) =
    do eqs <-
         map (\e. do (l,r) <- dest_eq e;
                     (s,ty) <- dest_var l;
                     if ~(freesin [] r) then
                       failwith («new_specification: witness for » ^ s ^ « not closed»)
                     else if ~(mlstring_list_subset (type_vars_in_term r) (tyvars ty)) then
                       failwith («new_specification: type variables for » ^ s ^ « not contained in the type»)
                     else return ((s,ty),r) od) eqs ;
       let vars = MAP FST eqs in
       if ~(freesin (MAP (UNCURRY Var) vars) p) then
         failwith «new_specification: specification not closed by the definitions»
       else do
         add_constants vars ;
         add_def (ConstSpec (MAP (\((s,ty),r). (s,r)) eqs) p) ;
         let ilist = MAP (\(s,ty). (Const s ty, Var s ty)) vars in
         let p = vsubst_aux ilist p in
         return (Sequent [] p) od od
End

(*
  let new_constant(name,ty) =
    if can get_const_type name then
      failwith ("new_constant: constant "^name^" has already been declared")
    else the_term_constants := (name,ty)::(!the_term_constants)
*)

Definition new_constant_def:
  new_constant (name,ty) =
    do add_constants [(name,ty)] ;
       add_def (NewConst name ty) od
End

Definition new_basic_definition_def:
  new_basic_definition tm = do th <- ASSUME tm ; new_specification th od
End

(*
  let new_basic_definition tm =
    let l,r = dest_eq tm in
    let cname,ty = dest_var l in
    if not(freesin [] r) then failwith "new_definition: term not closed" else
    if not (subset (type_vars_in_term r) (tyvars ty))
    then failwith "new_definition: Type variables not reflected in constant"
    else
      let c = new_constant(cname,ty); mk_const(cname,[]) in
      Sequent([],mk_eq(c,r))
*)

(*

Definition new_basic_definition_def:
  new_basic_definition tm =
    do (l,r) <- dest_eq tm ;
       (cname,ty) <- dest_var l ;
       if ~(freesin [] r) then failwith "new_definition: term not closed" else
       if ~(subset (type_vars_in_term r) (tyvars ty))
       then failwith "new_definition: Type variables not reflected in constant"
       else do
         new_constant(cname,ty) ;
         add_def (Constdef cname r) ;
         c <- mk_const(cname,[]) ;
         eq <- mk_eq(c,r) ;
         return (Sequent [] eq)
       od od
End
*)

(*
  let new_basic_type_definition tyname (absname,repname) (Sequent(asl,c)) =
    if exists (can get_const_type) [absname; repname] then
      failwith "new_basic_type_definition: Constant(s) already in use" else
    if not (asl = []) then
      failwith "new_basic_type_definition: Assumptions in theorem" else
    let P,x = try dest_comb c
              with Failure _ ->
                failwith "new_basic_type_definition: Not a combination" in
    if not(freesin [] P) then
      failwith "new_basic_type_definition: Predicate is not closed" else
    let tyvars = sort (<=) (type_vars_in_term P) in
    let _ = try new_type(tyname,length tyvars)
            with Failure _ ->
                failwith "new_basic_type_definition: Type already defined" in
    let aty = mk_type(tyname,tyvars)
    and rty = type_of x in
    let abs = new_constant(absname,mk_fun_ty rty aty); mk_const(absname,[])
    and rep = new_constant(repname,mk_fun_ty aty rty); mk_const(repname,[]) in
    let a = mk_var("a",aty) and r = mk_var("r",rty) in
    Sequent([],mk_eq(mk_comb(abs,mk_comb(rep,a)),a)),
    Sequent([],mk_eq(mk_comb(P,r),mk_eq(mk_comb(rep,mk_comb(abs,r)),r)))
*)

Definition new_basic_type_definition_def:
  new_basic_type_definition (tyname, absname, repname, thm) =
    case thm of (Sequent asl c) =>
    do ok0 <- can get_type_arity tyname ;
       ok1 <- can get_const_type absname ;
       ok2 <- can get_const_type repname ;
    if ok0 then failwith «new_basic_type_definition: Type already defined» else
    if ok1 \/ ok2 then failwith «new_basic_type_definition: Constant(s) already in use» else
    if (absname:mlstring) = repname then failwith «new_basic_type_definition: Constants must be distinct» else
    if asl ≠ [] then
      failwith «new_basic_type_definition: Assumptions in theorem» else
    do (P,x) <- try dest_comb c «new_basic_type_definition: Not a combination» ;
    if ~(freesin [] P) then
      failwith «new_basic_type_definition: Predicate is not closed» else
    let tyvars = MAP Tyvar (MAP implode (sort string_le (MAP explode (type_vars_in_term P)))) in
    do rty <- type_of x ;
       add_type (tyname, LENGTH tyvars) ;
       aty <- mk_type(tyname,tyvars) ;
       add_constants[(absname,mk_fun_ty rty aty);(repname,mk_fun_ty aty rty)] ;
       add_def (TypeDefn tyname P absname repname) ;
       rep <- mk_const(repname,[]) ;
       abs <- mk_const(absname,[]) ;
       a <- return (mk_var(«a»,aty)) ;
       r <- return (mk_var(«r»,rty)) ;
       x1 <- mk_comb(rep,a) ;
       eq1 <- safe_mk_eq (Comb abs x1) a ;
       y1 <- mk_comb(abs,r) ;
       y2 <- mk_comb(rep,y1) ;
       eq2 <- safe_mk_eq y2 r ;
       eq3 <- safe_mk_eq (Comb P r) eq2 ;
       return (Sequent [] eq1, Sequent [] eq3) od od od
End

Definition context_def:
  context () = get_the_context
End
