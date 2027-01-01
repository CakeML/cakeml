(*
  Definitions of semantic primitives (e.g., values, and functions for doing
  primitive operations) used in the semantics.
*)
Theory semanticPrimitives
Ancestors
  misc ast machine_ieee namespace ffi fpSem mlstring int_bitwise

val _ = numLib.temp_prefer_num();

(* Constructors and exceptions need unique identities, which we represent by stamps. *)
Datatype:
 stamp =
  (* Arguments: constructor name, unique type number, and zero-based constructor
     position in the datatype definition (needed for polymorphic compare).
     Constructor names must be unique within the type. *)
    TypeStamp conN num num
  | ExnStamp num
End

Datatype:
  sem_env =
  <| v : (modN, varN, 'v) namespace
   (* Lexical mapping of constructor idents to arity, stamp pairs *)
   ; c : (modN, conN, (num # stamp)) namespace
   |>
End

(* Value forms *)
Datatype:
 v =
    Litv lit
  (* Constructor application. Can be a tuple or a given constructor of a given type *)
  | Conv (stamp option) (v list)
  (* Function closures
     The environment is used for the free variables in the function *)
  | Closure (v sem_env) varN exp
  (* Function closure for recursive functions
   * See Closure and Letrec above
   * The last variable name indicates which function from the mutually
   * recursive bundle this closure value represents *)
  | Recclosure (v sem_env) ((varN # varN # exp) list) varN
  | Loc bool (* = is allowed *) num (* address *)
  | Vectorv (v list)
  (* Environment value for Eval, and its numeric identifier *)
  | Env (v sem_env) (num # num)
End

Type env_ctor = ``: (modN, conN, (num # stamp)) namespace``
Type env_val = ``: (modN, varN, v) namespace``

Definition bind_stamp_def:
  bind_stamp = ExnStamp 0
End
Definition chr_stamp_def:
  chr_stamp = ExnStamp 1
End
Definition div_stamp_def:
  div_stamp = ExnStamp 2
End
Definition subscript_stamp_def:
  subscript_stamp = ExnStamp 3
End

Definition bind_exn_v_def:
  bind_exn_v = Conv (SOME bind_stamp) []
End
Definition chr_exn_v_def:
  chr_exn_v = Conv (SOME chr_stamp) []
End
Definition div_exn_v_def:
  div_exn_v = Conv (SOME div_stamp) []
End
Definition sub_exn_v_def:
  sub_exn_v = Conv (SOME subscript_stamp) []
End

Definition bool_type_num_def:
  bool_type_num   = 0
End
Definition list_type_num_def:
  list_type_num   = 1
End
Definition option_type_num_def:
  option_type_num = 2
End
Definition lit_type_num_def:
  lit_type_num    = 3
End
Definition id_type_num_def:
  id_type_num     = 4
End
Definition ast_t_type_num_def:
  ast_t_type_num  = 5
End
Definition pat_type_num_def:
  pat_type_num    = 6
End
Definition lop_type_num_def:
  lop_type_num    = 7
End
Definition opn_type_num_def:
  opn_type_num    = 8
End
Definition opb_type_num_def:
  opb_type_num    = 9
End
Definition opw_type_num_def:
  opw_type_num    = 10
End
Definition shift_type_num_def:
  shift_type_num  = 11
End
Definition word_size_type_num_def:
  word_size_type_num = 12
End
Definition fp_uop_type_num_def:
  fp_uop_type_num = 13
End
Definition fp_bop_type_num_def:
  fp_bop_type_num = 14
End
Definition fp_top_type_num_def:
  fp_top_type_num = 15
End
Definition fp_cmp_type_num_def:
  fp_cmp_type_num = 16
End

Definition op_type_num_def:
  op_type_num     = 20
End
Definition locn_type_num_def:
  locn_type_num   = 21
End
Definition locs_type_num_def:
  locs_type_num   = 22
End
Definition exp_type_num_def:
  exp_type_num    = 24
End
Definition dec_type_num_def:
  dec_type_num    = 25
End

(* The result of evaluation *)
Datatype:
  abort =
     Rtype_error
   | Rtimeout_error
   | Rffi_error final_event
End

Datatype:
  error_result =
     Rraise 'a (* Should only be a value of type exn *)
   | Rabort abort
End

Datatype:
  result =
     Rval 'a
   | Rerr ('b error_result)
End

(* Stores *)
Datatype:
 store_v =
  (* A ref cell *)
    Refv 'a
  (* A byte array *)
  | W8array (word8 list)
  (* An array of values *)
  | Varray ('a list)
  (* Thunk *)
  | Thunk thunk_mode 'a
End

Definition store_v_same_type_def:
  store_v_same_type v1 v2 =
    case (v1:'a store_v, v2:'a store_v) of
    | (Refv _,    Refv _   ) => T
    | (W8array _, W8array _) => T
    | (Varray _,  Varray _ ) => T
    | (Thunk NotEvaluated _, Thunk _ _) => T
    | _ => F
End

(* The nth item in the list is the value at location n *)
Type store = “:('a store_v) list”

Definition empty_store_def:
  empty_store = []:α store_v list
End

Definition store_lookup_def:
  store_lookup l (st:('a store_v) list) =
    if l < LENGTH st then SOME (EL l st) else NONE
End

Definition store_alloc_def:
  store_alloc (v:'a store_v) st = (st ++ [v],LENGTH st)
End

Definition store_assign_def:
  store_assign n (v:'a store_v) st =
    if n < LENGTH st ∧ store_v_same_type (EL n st) v then
      SOME (LUPDATE v n st)
    else NONE
End

(* The eval state of the source semantics. A one-argument call
   Eval (st,cl) initialises Eval: it is accepted once, when init_ok st cl
   holds, and cl is kept as closure. The compiler proofs instantiate
   init_ok so that cl must implement the compiler and st must be its
   initial state. A two-argument call Eval (env,decs) succeeds or fails as
   decided by the eval oracle of the state (see below), where failure
   covers both a compiler that rejects decs and a missing initialisation.
   On success, it evaluates decs in env and returns the pair
   (Env env' id', ""), where env' is the resulting environment, and the
   call is added to history. On failure, it returns (Env env id, msg)
   without evaluating anything, where msg is the error message that the
   eval oracle gives (see eval_error_msg), but it may consume entries of
   the pointer equality oracle (the compiled code runs the compiler
   closure, which may use pointer equality). *)
Datatype:
  source_eval_state =
  <|
    decode_decs : v -> (dec list) option ;
    env_id_counter : (num # num # num) ;
    init_ok : v -> v -> bool ;
    initialised : bool ;
    (* the compiler closure given at initialisation *)
    closure : v ;
    (* the env id and declarations of every successful two-argument
       call to Eval, oldest first *)
    history : ((num # num) # v) list
  |>
End

Datatype:
  state =
  <| clock : num
   ; refs  : v store
   ; ffi : 'ffi ffi_state
   ; next_type_stamp : num
   ; next_exn_stamp : num
   ; eval_state : source_eval_state option
   (* oracle deciding whether each successive PtrEq returns the result of
      structural equality (T) or is attenuated to false (F); indexed first by
      install epoch, which advances at every successful Eval, and then by
      position within that epoch. *)
   ; ptr_eq_oracle : num -> num -> bool
   (* oracle deciding whether a two-argument call to Eval succeeds (NONE)
      or fails with an error message (SOME msg), given whether Eval has
      been initialised, the history of successful calls and the env id and
      declarations of this call. Like a compiler, it gives the same answer
      to the same call. It also gives the number of pointer equality oracle
      entries that a failing call consumes, as a function of the compiler
      closure, the store and the pointer equality oracle. *)
   ; eval_oracle : bool # ((num # num) # v) list # ((num # num) # v) ->
                   mlstring option #
                   (v -> v store -> (num -> num -> bool) -> num)
   |>
End

(* the message that a failed two-argument call to Eval returns for the
   error message msg: never empty, since the empty message signals
   success *)
Definition eval_error_msg_def:
  eval_error_msg (msg:mlstring) =
    if msg = «» then «Compiler error» else msg
End

Theorem eval_error_msg_not_empty[simp]:
  eval_error_msg msg ≠ «» ∧ «» ≠ eval_error_msg msg
Proof
  rw [eval_error_msg_def]
QED

(* Other primitives *)
(* Check that a constructor is properly applied *)
Definition do_con_check_def:
  do_con_check (cenv:((mlstring),(mlstring),(num#stamp))namespace) n_opt l ⇔
    case n_opt of
      NONE => T
    | SOME n => case nsLookup cenv n of NONE => F | SOME (l',v2) => l = l'
End

Definition one_con_check_def[simp]:
  one_con_check envc (Con cn es) = do_con_check envc cn (LENGTH es) ∧
  one_con_check envc _ = T
End

(* Constructor prechecks also inspect unevaluated function bodies, but must
   follow the lexical constructor environment through each local open. *)
Definition check_exp_constructors_def:
  check_exp_constructors envc (Raise e) = check_exp_constructors envc e ∧
  check_exp_constructors envc (Handle e pes) =
    (check_exp_constructors envc e ∧
     EVERY (λ(p,g,e). OPTION_ALL (check_exp_constructors envc) g ∧
                    check_exp_constructors envc e) pes) ∧
  check_exp_constructors envc (Lit l) = T ∧
  check_exp_constructors envc (Con cn es) =
    (do_con_check envc cn (LENGTH es) ∧
     EVERY (check_exp_constructors envc) es) ∧
  check_exp_constructors envc (Var n) = T ∧
  check_exp_constructors envc (Fun n e) = check_exp_constructors envc e ∧
  check_exp_constructors envc (App op es) =
    EVERY (check_exp_constructors envc) es ∧
  check_exp_constructors envc (Log op e1 e2) =
    (check_exp_constructors envc e1 ∧ check_exp_constructors envc e2) ∧
  check_exp_constructors envc (If e1 e2 e3) =
    (check_exp_constructors envc e1 ∧ check_exp_constructors envc e2 ∧
     check_exp_constructors envc e3) ∧
  check_exp_constructors envc (Mat e pes) =
    (check_exp_constructors envc e ∧
     EVERY (λ(p,g,e). OPTION_ALL (check_exp_constructors envc) g ∧
                    check_exp_constructors envc e) pes) ∧
  check_exp_constructors envc (Let n e1 e2) =
    (check_exp_constructors envc e1 ∧ check_exp_constructors envc e2) ∧
  check_exp_constructors envc (Letrec funs e) =
    (EVERY (λ(f,n,e). check_exp_constructors envc e) funs ∧
     check_exp_constructors envc e) ∧
  check_exp_constructors envc (Tannot e t) = check_exp_constructors envc e ∧
  check_exp_constructors envc (Lannot e l) = check_exp_constructors envc e ∧
  check_exp_constructors envc (Open path e) =
    (case nsOpen path envc of
       NONE => F
     | SOME opened => check_exp_constructors (nsAppend opened envc) e) ∧
  check_exp_constructors envc (Assert e sa) = check_exp_constructors envc e
End

Theorem check_exp_constructors_open:
  check_exp_constructors envc (Open path e) ⇔
  ∃opened. nsOpen path envc = SOME opened ∧
    check_exp_constructors (nsAppend opened envc) e
Proof
  Cases_on `nsOpen path envc` >> simp [check_exp_constructors_def]
QED

Definition build_conv_def:
  build_conv (envC:((mlstring),(mlstring),(num#stamp))namespace) cn vs =
  case cn of
    NONE => SOME (Conv NONE vs)
  | SOME id =>
      case nsLookup envC id of
        NONE => NONE
      | SOME (len,stamp) => SOME (Conv (SOME stamp) vs)
End

Definition lit_same_type_def:
  lit_same_type l1 l2 ⇔
     case (l1,l2) of
     | (IntLit _, IntLit _) => T
     | (Char   _, Char   _) => T
     | (StrLit _, StrLit _) => T
     | (Word8  _, Word8  _) => T
     | (Word64 _, Word64 _) => T
     | (Float64 _, Float64 _) => T
     | _ => F
End

Datatype:
  match_result =
     No_match
   | Match_type_error
   | Match 'a
End

Definition same_type_def:
  (same_type (TypeStamp v0 n1 pos1) (TypeStamp v1 n2 pos2) ⇔ n1 = n2) ∧
  (same_type (ExnStamp v2) (ExnStamp v3) ⇔ T) ∧
  (same_type _ _ ⇔ F)
End

Definition same_ctor_def:
  same_ctor stamp1 stamp2 ⇔ stamp1 = (stamp2:stamp)
End

Definition ctor_same_type_def:
  ctor_same_type c1 c2 ⇔
   case (c1,c2) of
     (NONE,NONE) => T
   | (SOME stamp1,SOME stamp2) => same_type stamp1 stamp2
   | _ => F
End

Definition Boolv_def:
  Boolv b =
    if b then Conv (SOME (TypeStamp «True» bool_type_num 1)) []
         else Conv (SOME (TypeStamp «False» bool_type_num 0)) []
End

(* The bindings for the given names, in the order of the names. This is used for
 * or patterns, where the two sides can bind the same names in different orders *)
Definition reorder_bindings_def:
  reorder_bindings names binds = MAP (λn. (n, THE (ALOOKUP binds n))) names
End

(* A big-step pattern matcher.  If the value matches the pattern, return an
 * environment with the pattern variables bound to the corresponding sub-terms
 * of the value; this environment extends the environment given as an argument.
 * No_match is returned when there is no match, but any constructors
 * encountered in determining the match failure are applied to the correct
 * number of arguments, and constructors in corresponding positions in the
 * pattern and value come from the same type.  Match_type_error is returned
 * when one of these conditions is violated *)
Definition pmatch_def:
  pmatch envC s Pany v' env = Match env ∧
  pmatch envC s (Pvar x) v' env = Match ((x,v')::env) ∧
  pmatch envC s (Plit l) (Litv l') env =
  (if l = l' then Match env
   else if lit_same_type l l' then No_match
   else Match_type_error) ∧
  pmatch envC s (Pcon (SOME n) ps) (Conv (SOME stamp') vs) env =
  (case nsLookup envC n of
     NONE => Match_type_error
   | SOME (l,stamp) =>
       if same_type stamp stamp' ∧ LENGTH ps = l then
         if same_ctor stamp stamp' then
           if LENGTH vs = l then pmatch_list envC s ps vs env
           else Match_type_error
         else No_match
       else Match_type_error) ∧
  pmatch envC s (Pcon NONE ps) (Conv NONE vs) env =
  (if LENGTH ps = LENGTH vs then pmatch_list envC s ps vs env
   else Match_type_error) ∧
  pmatch envC s (Pref p) (Loc _ lnum) env =
  (case store_lookup lnum s of
     NONE => Match_type_error
   | SOME (Refv v) => pmatch envC s p v env
   | SOME _ => Match_type_error) ∧
  pmatch envC s (Pas p i) v env = pmatch envC s p v ((i,v)::env) ∧
  pmatch envC s (Por p1 p2) v env =
  (if PERM (pat_bindings p1) (pat_bindings p2) then
     case (pmatch envC s p1 v env, pmatch envC s p2 v []) of
       (Match_type_error, _) => Match_type_error
     | (_, Match_type_error) => Match_type_error
     | (Match env', _) => Match env'
     | (No_match, No_match) => No_match
     | (No_match, Match binds) =>
         Match (reorder_bindings (pat_bindings p1) binds ++ env)
   else Match_type_error) ∧
  pmatch envC s (Ptannot p t) v env = pmatch envC s p v env ∧
  pmatch envC s _ _ env = Match_type_error ∧
  pmatch_list envC s [] [] env = Match env ∧
  pmatch_list envC s (p::ps) (v::vs) env =
  (case pmatch envC s p v env of
     No_match =>
       (case pmatch_list envC s ps vs env of
          No_match => No_match
        | Match_type_error => Match_type_error
        | Match v1 => No_match)
   | Match_type_error => Match_type_error
   | Match env' => pmatch_list envC s ps vs env') ∧
  pmatch_list envC s _ _ env = Match_type_error
Termination
  WF_REL_TAC
  `inv_image $< (λx. case x of INL (s,a,p,b,c) => pat_size p
                            | INR (s,a,ps,b,c) => list_size pat_size ps)`
End

Definition can_pmatch_all_def:
  (can_pmatch_all envC refs [] v ⇔ T) ∧
  (can_pmatch_all envC refs (p::ps) v ⇔
     if pmatch envC refs p v [] = Match_type_error then F
     else can_pmatch_all envC refs ps v)
End

(* Bind each function of a mutually recursive set of functions to its closure *)
Definition build_rec_env_def:
  (build_rec_env:(varN#varN#exp)list ->(v)sem_env ->((mlstring),(mlstring),(v))namespace
                 ->((mlstring),(mlstring),(v))namespace) funs cl_env add_to_env =
  FOLDR (λ(f,x,e) env'. nsBind f (Recclosure cl_env funs f) env')
        add_to_env funs
End

(* Lookup in the list of mutually recursive functions *)
Definition find_recfun_def:
  (find_recfun:mlstring ->(mlstring#'a#'b)list ->('a#'b)option) n funs =
  case funs of
    [] => NONE
  | (f,x,e)::funs' => if f = n then SOME (x,e) else find_recfun n funs'
End

Datatype:
  eq_result =
     Eq_val bool
   | Eq_type_error
End

Definition do_eq_def:
  do_eq (Litv l1) (Litv l2) =
    (if lit_same_type l1 l2 then Eq_val (l1 = l2) else Eq_type_error) ∧
  do_eq (Loc b1 l1) (Loc b2 l2) =
    (if b1 ∧ b2 then Eq_val (l1 = l2) else Eq_type_error) ∧
  do_eq (Conv cn1 vs1) (Conv cn2 vs2) =
    (if cn1 = cn2 ∧ LENGTH vs1 = LENGTH vs2 then do_eq_list vs1 vs2
     else if ctor_same_type cn1 cn2 then Eq_val F
     else Eq_type_error) ∧
  do_eq (Vectorv vs1) (Vectorv vs2) =
    (if LENGTH vs1 = LENGTH vs2 then do_eq_list vs1 vs2 else Eq_val F) ∧
  do_eq (Closure v0 v3 v4) (Closure v5 v6 v7) = Eq_val T ∧
  do_eq (Closure v8 v9 v10) (Recclosure v11 v12 v13) = Eq_val T ∧
  do_eq (Recclosure v14 v15 v16) (Closure v17 v18 v19) = Eq_val T ∧
  do_eq (Recclosure v20 v21 v22) (Recclosure v23 v24 v25) = Eq_val T ∧
  do_eq (Env v26 (gen1,id1)) (Env v27 (gen2,id2)) =
    Eq_val (gen1 = gen2 ∧ id1 = id2) ∧
  do_eq _ _ = Eq_type_error ∧
  do_eq_list [] [] = Eq_val T ∧
  do_eq_list (v1::vs1) (v2::vs2) =
    (case do_eq v1 v2 of
       Eq_val r => if ¬r then Eq_val F else do_eq_list vs1 vs2
     | Eq_type_error => Eq_type_error) ∧
  do_eq_list _ _ = Eq_val F
Termination
  WF_REL_TAC `inv_image $< (λx. case x of INL (v1,v2) => v_size v1
                                        | INR (vs1,vs2) => list_size v_size vs1)`
  >> Cases_on ‘compress_bool v1’ >> gs[Boolv_def, listTheory.list_size_def]
End

Datatype:
  cmp_result =
     Cmp_val int
   | Cmp_type_error
End

Definition compare_int_def:
  compare_int (i:int) j = if i < j then -1 else if j < i then 1 else 0
End

Definition compare_lit_def:
  compare_lit (IntLit i) (IntLit j) = Cmp_val (compare_int i j) ∧
  compare_lit (Char c) (Char d) = Cmp_val (compare_int (&ORD c) (&ORD d)) ∧
  compare_lit (StrLit s) (StrLit t) =
    Cmp_val (if mlstring_lt s t then -1 else if mlstring_lt t s then 1 else 0) ∧
  compare_lit (Word8 w) (Word8 v) = Cmp_val (compare_int (&w2n w) (&w2n v)) ∧
  compare_lit (Word64 w) (Word64 v) = Cmp_val (compare_int (&w2n w) (&w2n v)) ∧
  compare_lit (Float64 w) (Float64 v) = Cmp_val (compare_int (&w2n w) (&w2n v)) ∧
  compare_lit _ _ = Cmp_type_error
End

(* Called only after checking that the constructors belong to the same type. *)
Definition compare_stamp_def:
  compare_stamp (SOME (TypeStamp cn1 ty1 pos1)) (SOME (TypeStamp cn2 ty2 pos2)) =
    (if ty1 ≠ ty2 then Cmp_type_error
     else Cmp_val (if pos1 = pos2 ∧ cn1 ≠ cn2 then 1
                   else compare_int (&pos1) (&pos2))) ∧
  compare_stamp (SOME (ExnStamp n1)) (SOME (ExnStamp n2)) =
    Cmp_val (if n1 = n2 then 0 else 1) ∧
  compare_stamp NONE NONE = Cmp_val 0 ∧
  compare_stamp _ _ = Cmp_type_error
End

(* The checks and short-circuiting follow do_eq. Locations return 0 when equal
   and 1 otherwise, without exposing their allocation order. All closures
   compare equal. Environments compare their identifiers lexicographically. *)
Definition do_compare_def:
  do_compare (Litv l1) (Litv l2) = compare_lit l1 l2 ∧
  do_compare (Loc b1 l1) (Loc b2 l2) =
    (if b1 ∧ b2 then Cmp_val (if l1 = l2 then 0 else 1) else Cmp_type_error) ∧
  do_compare (Conv cn1 vs1) (Conv cn2 vs2) =
    (if ¬ctor_same_type cn1 cn2 then Cmp_type_error
     else if cn1 = cn2 then
       if LENGTH vs1 = LENGTH vs2 then do_compare_list vs1 vs2
       else Cmp_val (compare_int (&LENGTH vs1) (&LENGTH vs2))
     else if ctor_same_type cn1 (SOME (ExnStamp 0)) then Cmp_val 1
     else if NULL vs1 ∧ ¬NULL vs2 then Cmp_val (-1)
     else if ¬NULL vs1 ∧ NULL vs2 then Cmp_val 1
     else compare_stamp cn1 cn2) ∧
  do_compare (Vectorv vs1) (Vectorv vs2) =
    (if LENGTH vs1 = LENGTH vs2 then do_compare_list vs1 vs2
     else Cmp_val (compare_int (&LENGTH vs1) (&LENGTH vs2))) ∧
  do_compare (Closure env1 n1 e1) (Closure env2 n2 e2) = Cmp_val 0 ∧
  do_compare (Closure env1 n1 e1) (Recclosure env2 funs2 n2) = Cmp_val 0 ∧
  do_compare (Recclosure env1 funs1 n1) (Closure env2 n2 e2) = Cmp_val 0 ∧
  do_compare (Recclosure env1 funs1 n1) (Recclosure env2 funs2 n2) = Cmp_val 0 ∧
  do_compare (Env env1 (gen1,id1)) (Env env2 (gen2,id2)) =
    Cmp_val (if gen1 = gen2 then compare_int (&id1) (&id2)
             else compare_int (&gen1) (&gen2)) ∧
  do_compare _ _ = Cmp_type_error ∧
  do_compare_list [] [] = Cmp_val 0 ∧
  do_compare_list [] (_::ys) = Cmp_val (-1) ∧
  do_compare_list (_::xs) [] = Cmp_val 1 ∧
  do_compare_list (x::xs) (y::ys) =
    (case do_compare x y of
       Cmp_val n => if n = 0 then do_compare_list xs ys else Cmp_val n
     | Cmp_type_error => Cmp_type_error)
Termination
  WF_REL_TAC `inv_image $< (λx. case x of INL (v1,v2) => v_size v1
                                        | INR (vs1,vs2) => list_size v_size vs1)`
End

Theorem compare_int_eq_zero:
  compare_int i j = 0 ⇔ i = j
Proof
  rw [compare_int_def] >> intLib.ARITH_TAC
QED

Theorem compare_lit_eq:
  ∀l1 l2.
    (case compare_lit l1 l2 of
       Cmp_val n => Eq_val (n = 0)
     | Cmp_type_error => Eq_type_error) =
    if lit_same_type l1 l2 then Eq_val (l1 = l2) else Eq_type_error
Proof
  Cases >> Cases >>
  simp [compare_lit_def, lit_same_type_def, compare_int_eq_zero, stringTheory.ORD_11] >>
  rw [] >> metis_tac [mlstring_lt_nonrefl, mlstring_lt_cases]
QED

Theorem compare_stamp_eq[local]:
  ∀cn1 cn2.
    (case compare_stamp cn1 cn2 of
       Cmp_val n => Eq_val (n = 0)
     | Cmp_type_error => Eq_type_error) =
    if ctor_same_type cn1 cn2 then Eq_val (cn1 = cn2) else Eq_type_error
Proof
  Cases >> Cases >> simp [ctor_same_type_def, compare_stamp_def] >>
  rename1 `compare_stamp (SOME stamp1) (SOME stamp2)` >>
  Cases_on `stamp1` >> Cases_on `stamp2` >>
  simp [compare_stamp_def, same_type_def, compare_int_eq_zero] >>
  rw [] >> simp [compare_int_eq_zero] >> metis_tac []
QED

Theorem do_compare_eq:
  (∀v1 v2.
    (case do_compare v1 v2 of
       Cmp_val n => Eq_val (n = 0)
     | Cmp_type_error => Eq_type_error) = do_eq v1 v2) ∧
  (∀vs1 vs2.
    (case do_compare_list vs1 vs2 of
       Cmp_val n => Eq_val (n = 0)
     | Cmp_type_error => Eq_type_error) = do_eq_list vs1 vs2)
Proof
  `∀cn. ctor_same_type cn cn` by (
    qx_gen_tac `cn` >> Cases_on `cn` >> simp [ctor_same_type_def] >>
    rename1 `same_type stamp stamp` >> Cases_on `stamp` >> simp [same_type_def]) >>
  ho_match_mp_tac do_compare_ind >>
  simp [do_compare_def, do_eq_def, compare_lit_eq, compare_stamp_eq,
        compare_int_eq_zero] >>
  rw [] >>
  fs [compare_int_eq_zero, compare_stamp_eq]
  >~ [`¬ctor_same_type cn cn`] >- metis_tac [] >>
  Cases_on `do_compare v1 v2` >> gvs [] >>
  IF_CASES_TAC >> gvs []
QED

Theorem do_compare_eq_iff:
  ∀v1 v2.
    (do_eq v1 v2 = Eq_type_error ⇔ do_compare v1 v2 = Cmp_type_error) ∧
    (do_eq v1 v2 = Eq_val T ⇔ do_compare v1 v2 = Cmp_val 0)
Proof
  qx_genl_tac [`v1`,`v2`] >>
  mp_tac (GSYM (Q.SPECL [`v1`,`v2`] (CONJUNCT1 do_compare_eq))) >>
  Cases_on `do_compare v1 v2` >> rw []
QED

(* Do an application *)
Definition do_opapp_def:
  do_opapp vs =
     case vs of
     | [Closure env n e; v] => SOME (env with v := nsBind n v env.v,e)
     | [Recclosure env' funs n'; v] =>
       if ALL_DISTINCT (MAP (λ(f,x,e). f) funs) then
         case find_recfun n' funs of
           NONE => NONE
         | SOME (n,e) =>
           SOME
             (env' with v := nsBind n v (build_rec_env funs env' env'.v),e)
       else NONE
     | _ => NONE
End

(* If a value represents a list, get that list. Otherwise return Nothing *)
Definition v_to_list_def:
  v_to_list (Conv (SOME stamp) []) =
    (if stamp = TypeStamp «[]» list_type_num 0 then SOME [] else NONE) ∧
  v_to_list (Conv (SOME stamp) [v1; v2]) =
    (if stamp = TypeStamp «::» list_type_num 1 then
       case v_to_list v2 of NONE => NONE | SOME vs => SOME (v1::vs)
     else NONE) ∧
  v_to_list _ = NONE
End

Definition list_to_v_def:
  list_to_v [] = Conv (SOME (TypeStamp «[]» list_type_num 0)) [] ∧
  list_to_v (x::xs) = Conv (SOME (TypeStamp «::» list_type_num 1)) [x; list_to_v xs]
End

Definition v_to_char_list_def:
  v_to_char_list (Conv (SOME stamp) []) =
    (if stamp = TypeStamp «[]» list_type_num 0 then SOME "" else NONE) ∧
  v_to_char_list (Conv (SOME stamp) [Litv (Char c); v]) =
    (if stamp = TypeStamp «::» list_type_num 1 then
       case v_to_char_list v of NONE => NONE | SOME cs => SOME (STRING c cs)
     else NONE) ∧
  v_to_char_list _ = NONE
End

Definition vs_to_string_def:
  vs_to_string [] = SOME «»  ∧
  vs_to_string (Litv (StrLit s1)::vs) =
    (case vs_to_string vs of NONE => NONE | SOME s2 => SOME (strcat s1 s2)) ∧
  vs_to_string (_::v1) = NONE
End

Definition maybe_to_v_def:
  maybe_to_v NONE = Conv (SOME (TypeStamp «None» option_type_num 0)) [] ∧
  maybe_to_v (SOME v) = Conv (SOME (TypeStamp «Some» option_type_num 1)) [v]
End

Definition v_to_id_def:
  v_to_id (Conv (SOME stamp) [Litv (StrLit s)]) =
     (if stamp = TypeStamp «Short» id_type_num 0 then
        SOME (Short s)
      else NONE) ∧
  v_to_id (Conv (SOME stamp) [Litv (StrLit s); v]) =
     (if stamp = TypeStamp «Long» id_type_num 1 then
        case v_to_id v of NONE => NONE | SOME id => SOME (Long s id)
      else NONE) ∧
  v_to_id _ = NONE
End

Definition nat_to_v_def:
  nat_to_v n = Litv (IntLit (&n))
End

Definition maybe_all_list_def:
  maybe_all_list v =
    case v of
      [] => SOME []
    | NONE::vs => NONE
    | SOME x::vs =>
        case maybe_all_list vs of NONE => NONE | SOME xs => SOME (x::xs)
End

Definition v_to_word64_def:
  v_to_word64 v =
    case v of
    | Litv (Word64 w) => SOME w
    | _ => NONE
End

Definition v_to_word64_list_def:
  v_to_word64_list v =
    case v_to_list v of
    | NONE => NONE
    | SOME xs => maybe_all_list (MAP v_to_word64 xs)
End

Definition v_to_mlstring_def:
  v_to_mlstring v =
    case v of
    | Litv (StrLit s) => SOME s
    | _ => NONE
End

Definition declare_env_def:
  declare_env (es:source_eval_state option) env =
    case es of
    | NONE => NONE
    | SOME s =>
      (case s.env_id_counter of
         (cur_gen,next_id,next_gen) =>
           SOME
             (Env env (cur_gen,next_id),
              SOME
                (s with
                 env_id_counter := (cur_gen,next_id + 1,next_gen))))
End

(* values that contain neither code nor references *)
Definition data_v_def:
  (data_v v ⇔
     case v of
     | Litv _ => T
     | Conv v_ vs => data_v_list vs
     | Vectorv vs => data_v_list vs
     | _ => F) ∧
  (data_v_list [] ⇔ T) ∧
  (data_v_list (v::vs) ⇔ data_v v ∧ data_v_list vs)
Termination
  WF_REL_TAC `measure (λx. case x of INL v => v_size v
                                   | INR vs => list_size v_size vs)`
End

(* get the declarations to be evaluated by a two-argument call to Eval *)
Definition do_eval_def:
  do_eval vs (es:source_eval_state option) =
    case es of
    | NONE => NONE
    | SOME s =>
      case vs of
      | [Env env id; decs_v] =>
        (case s.decode_decs decs_v of
           NONE => NONE
         | SOME decs =>
           if data_v decs_v then
             (case s.env_id_counter of
                (cur_gen,next_id,next_gen) =>
                  SOME (env,decs,
                        SOME (s with <| env_id_counter :=
                                          (next_gen,0,next_gen + 1);
                                        history :=
                                          s.history ++ [(id,decs_v)] |>)))
           else NONE)
      | _ => NONE
End

(* a one-argument call to Eval initialises Eval *)
Definition do_eval_init_def:
  do_eval_init vs (es:source_eval_state option) =
    case es of
    | NONE => NONE
    | SOME s =>
      case vs of
      | [Conv NONE [st_v; cl]] =>
          if ¬s.initialised ∧ s.init_ok st_v cl
          then SOME (s with <| initialised := T; closure := cl |>) else NONE
      | _ => NONE
End

(* conclude an Eval generation *)

Definition reset_env_generation_def:
  reset_env_generation (prior_es:source_eval_state option) es =
    case (prior_es,es) of
    | (SOME prior_s',SOME s') =>
      (case (prior_s'.env_id_counter,s'.env_id_counter) of
         ((cur_gen,next_id,v5),v6,v8,next_gen) =>
           SOME (s' with env_id_counter := (cur_gen,next_id,next_gen)))
    | _ => es
End

Definition copy_array_def:
  copy_array (src,srcoff) len d =
    if
      srcoff < 0 ∨ len < 0 ∨ LENGTH src < Num (ABS (I (srcoff + len)))
    then
      NONE
    else
      (let
         copied =
           TAKE (Num (ABS (I len))) (DROP (Num (ABS (I srcoff))) src)
       in
         case d of
           NONE => SOME copied
         | SOME (dst,dstoff) =>
           if dstoff < 0 ∨ LENGTH dst < Num (ABS (I (dstoff + len))) then
             NONE
           else
             SOME
               (TAKE (Num (ABS (I dstoff))) dst ⧺ copied ⧺
                DROP (Num (ABS (I (dstoff + len)))) dst))
End

Definition ws_to_chars_def:
  ws_to_chars (ws:word8 list) = MAP (λw. CHR (w2n w)) ws
End

Definition chars_to_ws_def:
  chars_to_ws cs = MAP (λc. i2w (&ORD c)) cs :word8 list
End

(*

Definition opn_lookup_def:
  opn_lookup n =
    case n of
    | Plus => $+
    | Minus => $-
    | Times => $*
    | Divide => $/
    | Modulo => $%
End

Definition opb_lookup_def:
  opb_lookup n =
    case n of Lt => $< | Gt => $> | Leq => $<= | Geq => ($>= : int -> int -> bool)
End

Definition opw8_lookup_def:
  opw8_lookup op =
    case op of
    | Andw => word_and
    | Orw => word_or
    | Xor => word_xor
    | Add => word_add
    | Sub => word_sub : word8 -> word8 -> word8
End

Definition opw64_lookup_def:
  opw64_lookup op =
    case op of
    | Andw => word_and
    | Orw => word_or
    | Xor => word_xor
    | Add => word_add
    | Sub => word_sub : word64 -> word64 -> word64
End

*)

Definition shift8_lookup_def:
  shift8_lookup sh =
    case sh of
    |  Lsl => word_lsl
    | Lsr => word_lsr
    | Asr => word_asr
    | Ror => word_ror : word8 -> num -> word8
End

Definition shift64_lookup_def:
  shift64_lookup sh =
    case sh of
    | Lsl => word_lsl
    | Lsr => word_lsr
    | Asr => word_asr
    | Ror => word_ror : word64 -> num -> word64
End

Datatype:
  exp_or_val = Exp exp | Val v
End

Type store_ffi = “: 'v store # 'ffi ffi_state”

Overload w64lit[local] = “λw. Litv (Word64 w)”
Overload f64lit[local] = “λw. Litv (Float64 w)”

Definition xor_bytes_def:
  xor_bytes [] bs2 = SOME (bs2:word8 list) ∧
  xor_bytes bs1 [] = NONE ∧
  xor_bytes (b1::bs1) (b2::bs2) =
    case xor_bytes bs1 bs2 of
    | NONE => NONE
    | SOME rest => SOME (word_xor b1 b2 :: rest)
End

(* With `dest_thunk` we check 3 things:
     - The values contain exactly one reference
     - The reference is valid
     - The reference points to a thunk
   We distinguish between `BadRef` and `NotThunk` instead of returning an option
   with `NONE` for both, because we want `update_thunk` to succeed when
   `dest_thunk` fails but only when the reference actually exists and points to
   something other than a thunk. *)
Datatype:
  dest_thunk_ret
    = BadRef
    | NotThunk
    | IsThunk thunk_mode v
End

Definition dest_thunk_def:
  dest_thunk [Loc b n] st =
    (case store_lookup n st of
     | NONE => BadRef
     | SOME (Thunk Evaluated v) =>
         if b then BadRef else IsThunk Evaluated v
     | SOME (Thunk NotEvaluated v) =>
         if b then BadRef else IsThunk NotEvaluated v
     | SOME _ => NotThunk) ∧
  dest_thunk vs st = NotThunk
End

Definition update_thunk_def:
  update_thunk [Loc F n] st [v] =
    (case dest_thunk [v] st of
     | NotThunk => store_assign n (Thunk Evaluated v) st
     | _ => NONE) ∧
  update_thunk _ st _ = NONE
End

Definition bad_thunk_update_def:
  bad_thunk_update m v st ⇔
    m = Evaluated ∧ dest_thunk [v] st ≠ NotThunk
End

Definition thunk_op_def:
  thunk_op (s: v store_v list, t: 'ffi ffi_state) th_op vs =
    case (th_op,vs) of
    | (AllocThunk m, [v]) =>
        (if bad_thunk_update m v s then NONE else
         let (s',n) = store_alloc (Thunk m v) s in
           SOME ((s',t), Rval (Loc F n)))
    | (UpdateThunk m, [Loc F lnum; v]) =>
        (if bad_thunk_update m v s then NONE else
         case store_assign lnum (Thunk m v) s of
         | SOME s' => SOME ((s',t), Rval (Conv NONE []))
         | NONE => NONE)
    | _ => NONE
End

Definition check_type_def:
  check_type BoolT v = (v = Boolv T ∨ v = Boolv F) ∧
  check_type IntT v = (∃i. v = Litv (IntLit i)) ∧
  check_type CharT v = (∃c. v = Litv (Char c)) ∧
  check_type StrT v = (∃s. v = Litv (StrLit s)) ∧
  check_type (WordT W8) v = (∃w. v = Litv (Word8 w)) ∧
  check_type (WordT W64) v = (∃w. v = Litv (Word64 w)) ∧
  check_type Float64T v = (∃w. v = Litv (Float64 w))
End

(* The arity of a constructor; unknown constructors get 0, which does not
   matter since a pattern with an unknown constructor is a type error. *)
Definition con_arity_def:
  con_arity envC cn =
    case nsLookup envC cn of
    | NONE => 0
    | SOME (n:num,stamp:stamp) => n
End

(* Checks a shape assertion; a false result means a type error. ConsA behaves
   like matching against the constructor pattern applied to wildcards,
   followed by a catch-all wildcard; such patterns never inspect the store. *)
Definition check_shape_def:
  check_shape envC AnyA v = T ∧
  check_shape envC (PrimA ty) v = check_type ty v ∧
  check_shape envC (ConsA cn) v =
    (pmatch envC [] (Pcon (SOME cn) (REPLICATE (con_arity envC cn) Pany)) v [] ≠
     Match_type_error) ∧
  check_shape envC (TupleA sas) v =
    (case v of
     | Conv NONE vs => check_shapes envC sas vs
     | _ => F) ∧
  check_shape envC (ListA sa) v =
    (case v_to_list v of
     | NONE => F
     | SOME vs => EVERY (check_shape envC sa) vs) ∧
  check_shapes envC [] [] = T ∧
  check_shapes envC (sa::sas) (v::vs) =
    (check_shape envC sa v ∧ check_shapes envC sas vs) ∧
  check_shapes envC _ _ = F
End

Definition dest_Litv_def[simp]:
  dest_Litv (Litv v) = SOME v ∧
  dest_Litv _ = NONE
End

Definition the_Litv_IntLit_def[simp]:
  the_Litv_IntLit (Litv (IntLit i)) = i
End

Definition the_Litv_Word8_def[simp]:
  the_Litv_Word8 (Litv (Word8 w)) = w
End

Definition the_Litv_Word64_def[simp]:
  the_Litv_Word64 (Litv (Word64 w)) = w
End

Definition the_Litv_Float64_def[simp]:
  the_Litv_Float64 (Litv (Float64 w)) = w
End

Definition the_Litv_Char_def[simp]:
  the_Litv_Char (Litv (Char c)) = c
End

Definition the_Boolv_def[simp]:
  the_Boolv v = (v = Boolv T)
End

Definition num_cmp_def[simp]:
  num_cmp Lt  i j = (i <  j:num) ∧
  num_cmp Leq i j = (i <= j) ∧
  num_cmp Gt  i j = (i >  j) ∧
  num_cmp Geq i j = (i >= j)
End

Definition int_cmp_def[simp]:
  int_cmp Lt  i j = (i <  j:int) ∧
  int_cmp Leq i j = (i <= j) ∧
  int_cmp Gt  i j = (i >  j) ∧
  int_cmp Geq i j = (i >= j)
End

Definition str_cmp_def[simp]:
  str_cmp F Lt  i j = mlstring$mlstring_lt i j ∧
  str_cmp F Leq i j = mlstring$mlstring_le i j ∧
  str_cmp F Gt  i j = mlstring$mlstring_gt i j ∧
  str_cmp F Geq i j = mlstring$mlstring_ge i j ∧
  str_cmp T Lt  i j = mlstring$fast_lt i j ∧
  str_cmp T Leq i j = mlstring$fast_le i j ∧
  str_cmp T Gt  i j = mlstring$fast_gt i j ∧
  str_cmp T Geq i j = mlstring$fast_ge i j
End

Definition do_test_def: (* TODO: extend with more cases *)
  do_test Equal ty v1 v2 =
    (if check_type ty v1 ∧ check_type ty v2 then
       (if ty = Float64T
        then Eq_val (fp64_equal (the_Litv_Float64 v1) (the_Litv_Float64 v2))
        else do_eq v1 v2)
     else Eq_type_error) ∧
  do_test (Compare cmp) ty v1 v2 =
    (case (ty, dest_Litv v1, dest_Litv v2) of
     | (IntT,     SOME (IntLit i),  SOME (IntLit j))  => Eq_val (int_cmp cmp i j)
     | (CharT,    SOME (Char c),    SOME (Char d))    => Eq_val (num_cmp cmp (ORD c) (ORD d))
     | (WordT W8, SOME (Word8 w),   SOME (Word8 v))   => Eq_val (num_cmp cmp (w2n w) (w2n v))
     | (Float64T, SOME (Float64 w), SOME (Float64 v)) => Eq_val (fp_cmp cmp w v)
     | (StrT,     SOME (StrLit s),  SOME (StrLit t))  => Eq_val (str_cmp F cmp s t)
     | _ => Eq_type_error) ∧
  do_test (AltCompare cmp) ty v1 v2 =
    (case (ty, dest_Litv v1, dest_Litv v2) of
     | (StrT,     SOME (StrLit s),  SOME (StrLit t))  => Eq_val (str_cmp T cmp s t)
     | _ => Eq_type_error)
End

Definition do_arith_def:
  (do_arith a Float64T vals =
     case (a, MAP the_Litv_Float64 vals) of
     | (Absolute, [v1])   => SOME (INR $ Litv $ Float64 $ fp64_abs v1)
     | (Neg,  [v1])       => SOME (INR $ Litv $ Float64 $ fp64_negate v1)
     | (Sqrt, [v1])       => SOME (INR $ Litv $ Float64 $ fix_NaN $ fp64_sqrt roundTiesToEven v1)
     | (Add,  [v1;v2])    => SOME (INR $ Litv $ Float64 $ fix_NaN $ fp64_add roundTiesToEven v1 v2)
     | (Sub,  [v1;v2])    => SOME (INR $ Litv $ Float64 $ fix_NaN $ fp64_sub roundTiesToEven v1 v2)
     | (Mul,  [v1;v2])    => SOME (INR $ Litv $ Float64 $ fix_NaN $ fp64_mul roundTiesToEven v1 v2)
     | (Div _, [v1;v2])   => SOME (INR $ Litv $ Float64 $ fix_NaN $ fp64_div roundTiesToEven v1 v2)
     | (FMA,  [v1;v2;v3]) => SOME (INR $ Litv $ Float64 $ fix_NaN $ fp64_mul_add roundTiesToEven v2 v3 v1)
     | _ => NONE) ∧
  (do_arith a IntT vals =
     case (a, MAP the_Litv_IntLit vals) of
     | (Add,  [v1;v2]) => SOME (INR $ Litv $ IntLit $ v1 + v2)
     | (Sub,  [v1;v2]) => SOME (INR $ Litv $ IntLit $ v1 - v2)
     | (Mul,  [v1;v2]) => SOME (INR $ Litv $ IntLit $ v1 * v2)
     | (Div RoundDown,   [v1;v2]) => SOME (if v2 = 0 then INL div_exn_v else
                                           INR (Litv $ IntLit $ v1 / v2))
     | (Mod RoundDown,   [v1;v2]) => SOME (if v2 = 0 then INL div_exn_v else
                                           INR (Litv $ IntLit $ v1 % v2))
     | (Div TowardsZero, [v1;v2]) => SOME (if v2 = 0 then INL div_exn_v else
                                           INR (Litv $ IntLit $ v1 quot v2))
     | (Mod TowardsZero, [v1;v2]) => SOME (if v2 = 0 then INL div_exn_v else
                                           INR (Litv $ IntLit $ v1 rem v2))
     | (And,  [v1;v2]) => SOME (INR $ Litv $ IntLit $ int_and v1 v2)
     | (Or,   [v1;v2]) => SOME (INR $ Litv $ IntLit $ int_or  v1 v2)
     | (Xor,  [v1;v2]) => SOME (INR $ Litv $ IntLit $ int_xor v1 v2)
     | (Shift Lsl, [v1;v2]) => SOME (INR $ Litv $ IntLit $ int_shift v1 v2)
     | _ => NONE) ∧
  (do_arith a (WordT W8) vals =
     case (a, MAP the_Litv_Word8 vals) of
     | (Add, [v1;v2]) => SOME (INR $ Litv $ Word8 $ word_add v1 v2)
     | (Sub, [v1;v2]) => SOME (INR $ Litv $ Word8 $ word_sub v1 v2)
     | (And, [v1;v2]) => SOME (INR $ Litv $ Word8 $ word_and v1 v2)
     | (Or,  [v1;v2]) => SOME (INR $ Litv $ Word8 $ word_or v1 v2)
     | (Xor, [v1;v2]) => SOME (INR $ Litv $ Word8 $ word_xor v1 v2)
     | (Shift sh, [v1;v2]) =>
         SOME (INR $ Litv $ Word8 $ shift8_lookup sh v1 (w2n v2))
     | _ => NONE) ∧
  (do_arith a (WordT W64) vals =
     case (a, MAP the_Litv_Word64 vals) of
     | (Add, [v1;v2]) => SOME (INR $ Litv $ Word64 $ word_add v1 v2)
     | (Sub, [v1;v2]) => SOME (INR $ Litv $ Word64 $ word_sub v1 v2)
     | (And, [v1;v2]) => SOME (INR $ Litv $ Word64 $ word_and v1 v2)
     | (Or,  [v1;v2]) => SOME (INR $ Litv $ Word64 $ word_or v1 v2)
     | (Xor, [v1;v2]) => SOME (INR $ Litv $ Word64 $ word_xor v1 v2)
     | (Shift sh, [v1;v2]) =>
         SOME (INR $ Litv $ Word64 $ shift64_lookup sh v1 (w2n v2))
     | _ => NONE) ∧
  (do_arith a BoolT vals =
     case (a, vals) of
     | (Not, [v1]) => SOME (INR $ Boolv (¬ (the_Boolv v1)))
     | _ => NONE) ∧
  (do_arith a _ vals = NONE)
End

(* The default bound is the 32-bit smallnum range. *)
Definition index_in_bounds_def:
  index_in_bounds NONE (i:int) =
    (-(2 ** 30) <= i /\ i < 2 ** 30) /\
  index_in_bounds (SOME limit) i =
    (-&limit <= i /\ i <= &limit)
End

Definition index_witness_length_def:
  index_witness_length s (Vectorv vs) = SOME (256 * LENGTH vs) /\
  index_witness_length s (Litv (StrLit str)) = SOME (32 * strlen str) /\
  index_witness_length s (Loc _ n) =
    (case store_lookup n s of
       SOME (Varray vs) => SOME (256 * LENGTH vs)
     | SOME (W8array ws) => SOME (32 * LENGTH ws)
     | _ => NONE) /\
  index_witness_length s v = NONE
End

Definition unsafe_index_bound_def:
  unsafe_index_bound s [] = SOME NONE /\
  unsafe_index_bound s [witness] =
    OPTION_MAP SOME (index_witness_length s witness) /\
  unsafe_index_bound s _ = NONE
End

Definition do_unsafe_index_arith_def:
  do_unsafe_index_arith s a vs =
    case vs of
      Litv (IntLit i1) :: Litv (IntLit i2) :: witnesses =>
        (case unsafe_index_bound s witnesses of
           NONE => NONE
         | SOME bound =>
             if index_in_bounds bound i1 /\ index_in_bounds bound i2 then
               case do_arith a IntT [Litv (IntLit i1); Litv (IntLit i2)] of
                 SOME (INR (Litv (IntLit result))) =>
                   if index_in_bounds bound result then
                     SOME (INR (Litv (IntLit result))) else NONE
               | SOME (INL exn) => SOME (INL exn)
               | _ => NONE
             else NONE)
    | _ => NONE
End

Definition do_unsafe_index_test_def:
  do_unsafe_index_test s test vs =
    case vs of
      Litv (IntLit i1) :: Litv (IntLit i2) :: witnesses =>
        (case unsafe_index_bound s witnesses of
           NONE => NONE
         | SOME bound =>
             if index_in_bounds bound i1 /\ index_in_bounds bound i2 then
               case do_test test IntT (Litv (IntLit i1)) (Litv (IntLit i2)) of
                 Eq_val result => SOME result
               | Eq_type_error => NONE
             else NONE)
    | _ => NONE
End

Definition do_conversion_def:
  (* Word to Int conversions *)
  (do_conversion v (WordT W8) IntT =
     SOME (INR $ Litv $ IntLit $ & (w2n (the_Litv_Word8 v)))) ∧
  (do_conversion v (WordT W64) IntT =
     SOME (INR $ Litv $ IntLit $ & (w2n (the_Litv_Word64 v)))) ∧
  (* Int to Word conversions *)
  (do_conversion v IntT (WordT W8) =
     SOME (INR $ Litv $ Word8 $ i2w (the_Litv_IntLit v))) ∧
  (do_conversion v IntT (WordT W64) =
     SOME (INR $ Litv $ Word64 $ i2w (the_Litv_IntLit v))) ∧
  (* Char/Int conversions *)
  (do_conversion v CharT IntT =
     SOME (INR $ Litv $ IntLit $ & (ORD (the_Litv_Char v)))) ∧
  (do_conversion v IntT CharT =
     let i = the_Litv_IntLit v in
       if i < 0 ∨ i > 255 then SOME (INL chr_exn_v)
       else SOME (INR $ Litv $ Char $ CHR (Num (ABS i)))) ∧
  (* Char/Word8 conversions *)
  (do_conversion v CharT (WordT W8) =
     SOME (INR $ Litv $ Word8 $ char_to_word8 (the_Litv_Char v))) ∧
  (do_conversion v (WordT W8) CharT =
     SOME (INR $ Litv $ Char $ word8_to_char (the_Litv_Word8 v))) ∧
  (* Float64/Word64 conversions (bit reinterpretation) *)
  (do_conversion v Float64T (WordT W64) =
     SOME (INR $ Litv $ Word64 $ the_Litv_Float64 v)) ∧
  (do_conversion v (WordT W64) Float64T =
     SOME (INR $ Litv $ Float64 $ the_Litv_Word64 v)) ∧
  (do_conversion _ _ _ = NONE)
End

Definition do_app_def:
  do_app (s: v store_v list, t: 'ffi ffi_state) op vs =
    case (op, vs) of
      (ListAppend, [x1; x2]) =>
      (case (v_to_list x1, v_to_list x2) of
          (SOME xs, SOME ys) => SOME ((s,t), Rval (list_to_v (xs ++ ys)))
        | _ => NONE
      )
    | (Equality, [v1; v2]) =>
        (case do_eq v1 v2 of
            Eq_type_error => NONE
          | Eq_val b => SOME ((s,t), Rval (Boolv b))
        )
    | (PolyCompare, [v1; v2]) =>
        (case do_compare v1 v2 of
            Cmp_type_error => NONE
          | Cmp_val n => SOME ((s,t), Rval (Litv (IntLit n)))
        )
    | (Opassign, [Loc b lnum; v]) =>
        (case store_assign lnum (Refv v) s of
            SOME s' => SOME ((s',t), Rval (Conv NONE []))
          | NONE => NONE
        )
    | (Opref, [v]) =>
        let (s',n) = (store_alloc (Refv v) s) in
          SOME ((s',t), Rval (Loc T n))
    | (Opderef, [Loc b n]) =>
        (case store_lookup n s of
            SOME (Refv v) => SOME ((s,t),Rval v)
          | _ => NONE
        )
    | (Aw8alloc, [Litv (IntLit n); Litv (Word8 w)]) =>
        if n <( 0 : int) then
          SOME ((s,t), Rerr (Rraise sub_exn_v))
        else
          let (s',lnum) =
            (store_alloc (W8array (REPLICATE (Num (ABS (I n))) w)) s)
          in
            SOME ((s',t), Rval (Loc T lnum))
    | (Aw8sub, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
            SOME (W8array ws) =>
              if i <( 0 : int) then
                SOME ((s,t), Rerr (Rraise sub_exn_v))
              else
                let n = (Num (ABS (I i))) in
                  if n >= LENGTH ws then
                    SOME ((s,t), Rerr (Rraise sub_exn_v))
                  else
                    SOME ((s,t), Rval (Litv (Word8 (EL n ws))))
          | _ => NONE
        )
    | (Aw8sub_unsafe, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
            SOME (W8array ws) =>
              if i <( 0 : int) then
                NONE
              else
                let n = (Num (ABS (I i))) in
                  if n >= LENGTH ws then
                    NONE
                  else
                    SOME ((s,t), Rval (Litv (Word8 (EL n ws))))
          | _ => NONE
        )
    | (Aw8ScanEq, [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w); Loc _ lnum]) =>
        (case store_lookup lnum s of
            SOME (W8array ws) =>
              if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws then
                SOME ((s,t), Rval (Litv (IntLit
                  (&(if Num end ≤ Num start then Num end else Num start +
                    LENGTH (FST (SPLITP (\x. x = w)
                      (DROP (Num start) (TAKE (Num end) ws)))))))))
              else SOME ((s,t), Rerr (Rraise sub_exn_v))
          | _ => NONE
        )
    | (Aw8ScanNeq, [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w); Loc _ lnum]) =>
        (case store_lookup lnum s of
            SOME (W8array ws) =>
              if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws then
                SOME ((s,t), Rval (Litv (IntLit
                  (&(if Num end ≤ Num start then Num end else Num start +
                    LENGTH (FST (SPLITP (\x. x ≠ w)
                      (DROP (Num start) (TAKE (Num end) ws)))))))))
              else SOME ((s,t), Rerr (Rraise sub_exn_v))
          | _ => NONE
        )
    | (Aw8length, [Loc _ n]) =>
        (case store_lookup n s of
            SOME (W8array ws) =>
              SOME ((s,t),Rval (Litv(IntLit(int_of_num(LENGTH ws)))))
          | _ => NONE
         )
    | (Aw8update, [Loc _ lnum; Litv(IntLit i); Litv(Word8 w)]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if i <( 0 : int) then
              SOME ((s,t), Rerr (Rraise sub_exn_v))
            else
              let n = (Num (ABS (I i))) in
                if n >= LENGTH ws then
                  SOME ((s,t), Rerr (Rraise sub_exn_v))
                else
                  (case store_assign lnum (W8array (LUPDATE w n ws)) s of
                      NONE => NONE
                    | SOME s' => SOME ((s',t), Rval (Conv NONE []))
                  )
        | _ => NONE
      )
    | (Aw8update_unsafe, [Loc _ lnum; Litv(IntLit i); Litv(Word8 w)]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if i <( 0 : int) then
              NONE
            else
              let n = (Num (ABS (I i))) in
                if n >= LENGTH ws then
                  NONE
                else
                  (case store_assign lnum (W8array (LUPDATE w n ws)) s of
                      NONE => NONE
                    | SOME s' => SOME ((s',t), Rval (Conv NONE []))
                  )
        | _ => NONE
      )
    | (Aw8subBit, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if 0 ≤ i ∧ i < 8 * &LENGTH ws then
              SOME ((s,t), Rval (Boolv ((EL (Num i DIV 8) ws) ' (Num i MOD 8))))
            else SOME ((s,t), Rerr (Rraise sub_exn_v))
        | _ => NONE
      )
    | (Aw8updateBit, [Loc _ lnum; Litv (IntLit i); v]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if ¬(v = Boolv T ∨ v = Boolv F) then NONE else
            if 0 ≤ i ∧ i < 8 * &LENGTH ws then
              (case store_assign lnum
                      (W8array (LUPDATE (((Num i MOD 8) :+ (v = Boolv T))
                                         (EL (Num i DIV 8) ws))
                                        (Num i DIV 8) ws)) s of
                  NONE => NONE
                | SOME s' => SOME ((s',t), Rval (Conv NONE []))
              )
            else SOME ((s,t), Rerr (Rraise sub_exn_v))
        | _ => NONE
      )
    | (Aw8subBit_unsafe, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if 0 ≤ i ∧ i < 8 * &LENGTH ws then
              SOME ((s,t), Rval (Boolv ((EL (Num i DIV 8) ws) ' (Num i MOD 8))))
            else NONE
        | _ => NONE
      )
    | (Aw8updateBit_unsafe, [Loc _ lnum; Litv (IntLit i); v]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if 0 ≤ i ∧ i < 8 * &LENGTH ws ∧ (v = Boolv T ∨ v = Boolv F) then
              (case store_assign lnum
                      (W8array (LUPDATE (((Num i MOD 8) :+ (v = Boolv T))
                                         (EL (Num i DIV 8) ws))
                                        (Num i DIV 8) ws)) s of
                  NONE => NONE
                | SOME s' => SOME ((s',t), Rval (Conv NONE []))
              )
            else NONE
        | _ => NONE
      )
    | (CopyStrStr, [Litv(StrLit str);Litv(IntLit off);Litv(IntLit len)]) =>
        SOME ((s,t),
        (case copy_array (explode str,off) len NONE of
          NONE => Rerr (Rraise sub_exn_v)
        | SOME cs => Rval (Litv(StrLit(implode(cs))))
        ))
    | (CopyStrAw8, [Litv(StrLit str);Litv(IntLit off);Litv(IntLit len);
                    Loc _ dst;Litv(IntLit dstoff)]) =>
        (case store_lookup dst s of
          SOME (W8array ws) =>
            (case copy_array (explode str,off) len (SOME(ws_to_chars ws,dstoff)) of
              NONE => SOME ((s,t), Rerr (Rraise sub_exn_v))
            | SOME cs =>
              (case store_assign dst (W8array (chars_to_ws cs)) s of
                SOME s' =>  SOME ((s',t), Rval (Conv NONE []))
              | _ => NONE
              )
            )
        | _ => NONE
        )
    | (CopyAw8Str, [Loc _ src;Litv(IntLit off);Litv(IntLit len)]) =>
      (case store_lookup src s of
        SOME (W8array ws) =>
        SOME ((s,t),
              (case copy_array (ws,off) len NONE of
                 NONE => Rerr (Rraise sub_exn_v)
               | SOME ws => Rval (Litv(StrLit(implode(ws_to_chars ws))))
              ))
       | _ => NONE
      )
    | (CopyAw8Aw8, [Loc _ src;Litv(IntLit off);Litv(IntLit len);
                    Loc _ dst;Litv(IntLit dstoff)]) =>
      (case (store_lookup src s, store_lookup dst s) of
        (SOME (W8array ws), SOME (W8array ds)) =>
          (case copy_array (ws,off) len (SOME(ds,dstoff)) of
            NONE => SOME ((s,t), Rerr (Rraise sub_exn_v))
          | SOME ws =>
              (case store_assign dst (W8array ws) s of
                SOME s' => SOME ((s',t), Rval (Conv NONE []))
              | _ => NONE
              )
          )
      | _ => NONE
      )
    | (CopyVecVec, [Vectorv vs;Litv(IntLit off);Litv(IntLit len)]) =>
        SOME ((s,t),
        (case copy_array (vs,off) len NONE of
          NONE => Rerr (Rraise sub_exn_v)
        | SOME cs => Rval (Vectorv cs)
        ))
    | (CopyVecArr, [Vectorv vs;Litv(IntLit off);Litv(IntLit len);
                    Loc _ dst;Litv(IntLit dstoff)]) =>
        (case store_lookup dst s of
          SOME (Varray ws) =>
            (case copy_array (vs,off) len (SOME(ws,dstoff)) of
              NONE => SOME ((s,t), Rerr (Rraise sub_exn_v))
            | SOME cs =>
              (case store_assign dst (Varray cs) s of
                SOME s' =>  SOME ((s',t), Rval (Conv NONE []))
              | _ => NONE
              )
            )
        | _ => NONE
        )
    | (CopyArrVec, [Loc _ src;Litv(IntLit off);Litv(IntLit len)]) =>
      (case store_lookup src s of
        SOME (Varray ws) =>
        SOME ((s,t),
              (case copy_array (ws,off) len NONE of
                 NONE => Rerr (Rraise sub_exn_v)
               | SOME ws => Rval (Vectorv ws)
              ))
       | _ => NONE
      )
    | (CopyArrArr, [Loc _ src;Litv(IntLit off);Litv(IntLit len);
                    Loc _ dst;Litv(IntLit dstoff)]) =>
      (case (store_lookup src s, store_lookup dst s) of
        (SOME (Varray ws), SOME (Varray ds)) =>
          (case copy_array (ws,off) len (SOME(ds,dstoff)) of
            NONE => SOME ((s,t), Rerr (Rraise sub_exn_v))
          | SOME ws =>
              (case store_assign dst (Varray ws) s of
                SOME s' => SOME ((s',t), Rval (Conv NONE []))
              | _ => NONE
              )
          )
      | _ => NONE
      )
    | (XorAw8Str_unsafe, [Loc _ dst; Litv (StrLit str_arg)]) =>
        (case store_lookup dst s of
          SOME (W8array bs) =>
            (case xor_bytes (MAP (n2w o ORD) (explode str_arg)) bs of
             | NONE => NONE
             | SOME new_bs =>
                case store_assign dst (W8array new_bs) s of
                | NONE => NONE
                | SOME s' => SOME ((s',t), Rval (Conv NONE [])))
        | _ => NONE
        )
    | (Implode, [v]) =>
          (case v_to_char_list v of
            SOME ls =>
              SOME ((s,t), Rval (Litv (StrLit (implode ls))))
          | NONE => NONE
          )
    | (Explode, [v]) =>
          (case v of
            Litv (StrLit str) =>
              SOME ((s,t), Rval (list_to_v (MAP (\ c .  Litv (Char c)) (explode str))))
          | _ => NONE
          )
    | (Strsub, [Litv (StrLit str); Litv (IntLit i)]) =>
        if i <( 0 : int) then
          SOME ((s,t), Rerr (Rraise sub_exn_v))
        else
          let n = (Num (ABS (I i))) in
            if n >= strlen str then
              SOME ((s,t), Rerr (Rraise sub_exn_v))
            else
              SOME ((s,t), Rval (Litv (Char (EL n (explode str)))))
    | (Strsub_unsafe, [Litv (StrLit str); Litv (IntLit i)]) =>
        if (0:int) ≤ i ∧ Num i < strlen str then
          SOME ((s,t), Rval (Litv (Char (EL (Num i) (explode str)))))
        else
          NONE
    | (StrScanEq, [Litv (IntLit start); Litv (IntLit end); Litv (Char c); Litv (StrLit str)]) =>
        if 0 ≤ start ∧ start ≤ &strlen str ∧ 0 ≤ end ∧ end ≤ &strlen str then
          SOME ((s,t), Rval (Litv (IntLit (&scan_eq (Num start) (Num end) c str))))
        else SOME ((s,t), Rerr (Rraise sub_exn_v))
    | (StrScanNeq, [Litv (IntLit start); Litv (IntLit end); Litv (Char c); Litv (StrLit str)]) =>
        if 0 ≤ start ∧ start ≤ &strlen str ∧ 0 ≤ end ∧ end ≤ &strlen str then
          SOME ((s,t), Rval (Litv (IntLit (&scan_neq (Num start) (Num end) c str))))
        else SOME ((s,t), Rerr (Rraise sub_exn_v))
    | (Strlen, [Litv (StrLit str)]) =>
        SOME ((s,t), Rval (Litv(IntLit(int_of_num(strlen str)))))
    | (Strcat, [v]) =>
        (case v_to_list v of
          SOME vs =>
            (case vs_to_string vs of
              SOME str =>
                SOME ((s,t), Rval (Litv(StrLit str)))
            | _ => NONE
            )
        | _ => NONE
        )
    | (VfromList, [v]) =>
          (case v_to_list v of
              SOME vs =>
                SOME ((s,t), Rval (Vectorv vs))
            | NONE => NONE
          )
    | (Vsub_unsafe, [Vectorv vs; Litv (IntLit i)]) =>
        if (0:int) ≤ i ∧ Num i < LENGTH vs then
          SOME ((s,t), Rval (EL (Num i) vs))
        else
          NONE
    | (Vsub, [Vectorv vs; Litv (IntLit i)]) =>
        if i <( 0 : int) then
          SOME ((s,t), Rerr (Rraise sub_exn_v))
        else
          let n = (Num (ABS (I i))) in
            if n >= LENGTH vs then
              SOME ((s,t), Rerr (Rraise sub_exn_v))
            else
              SOME ((s,t), Rval (EL n vs))
    | (Vlength, [Vectorv vs]) =>
        SOME ((s,t), Rval (Litv (IntLit (int_of_num (LENGTH vs)))))
    | (Aalloc, [Litv (IntLit n); v]) =>
        if n <( 0 : int) then
          SOME ((s,t), Rerr (Rraise sub_exn_v))
        else
          let (s',lnum) =
            (store_alloc (Varray (REPLICATE (Num (ABS (I n))) v)) s)
          in
            SOME ((s',t), Rval (Loc T lnum))
    | (AallocEmpty, [Conv NONE []]) =>
        let (s',lnum) = (store_alloc (Varray []) s) in
          SOME ((s',t), Rval (Loc T lnum))
    | (AallocFixed, vs) =>
        let (s',lnum) =
          (store_alloc (Varray vs) s)
        in
          SOME ((s',t), Rval (Loc T lnum))
    | (Asub, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
            SOME (Varray vs) =>
              if i <( 0 : int) then
                SOME ((s,t), Rerr (Rraise sub_exn_v))
              else
                let n = (Num (ABS (I i))) in
                  if n >= LENGTH vs then
                    SOME ((s,t), Rerr (Rraise sub_exn_v))
                  else
                    SOME ((s,t), Rval (EL n vs))
          | _ => NONE
        )
    | (Asub_unsafe, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
            SOME (Varray vs) =>
              if i <( 0 : int) then
                NONE
              else
                let n = (Num (ABS (I i))) in
                  if n >= LENGTH vs then
                    NONE
                  else
                    SOME ((s,t), Rval (EL n vs))
          | _ => NONE
        )
    | (Alength, [Loc _ n]) =>
        (case store_lookup n s of
            SOME (Varray ws) =>
              SOME ((s,t),Rval (Litv(IntLit(int_of_num(LENGTH ws)))))
          | _ => NONE
         )
    | (Aupdate, [Loc _ lnum; Litv (IntLit i); v]) =>
        (case store_lookup lnum s of
          SOME (Varray vs) =>
            if i <( 0 : int) then
              SOME ((s,t), Rerr (Rraise sub_exn_v))
            else
              let n = (Num (ABS (I i))) in
                if n >= LENGTH vs then
                  SOME ((s,t), Rerr (Rraise sub_exn_v))
                else
                  (case store_assign lnum (Varray (LUPDATE v n vs)) s of
                      NONE => NONE
                    | SOME s' => SOME ((s',t), Rval (Conv NONE []))
                  )
        | _ => NONE
      )
    | (Aupdate_unsafe, [Loc _ lnum; Litv (IntLit i); v]) =>
        (case store_lookup lnum s of
          SOME (Varray vs) =>
            if i <( 0 : int) then
              NONE
            else
              let n = (Num (ABS (I i))) in
                if n >= LENGTH vs then
                  NONE
                else
                  (case store_assign lnum (Varray (LUPDATE v n vs)) s of
                      NONE => NONE
                    | SOME s' => SOME ((s',t), Rval (Conv NONE []))
                  )
        | _ => NONE
      )
    | (ConfigGC, [Litv (IntLit i); Litv (IntLit j)]) =>
        SOME ((s,t), Rval (Conv NONE []))
    | (FFI n, [Litv(StrLit conf); Loc _ lnum]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            (case call_FFI t (ExtCall n) (MAP (n2w o ORD) (explode conf)) ws of
              FFI_return t' ws' =>
               (case store_assign lnum (W8array ws') s of
                 SOME s' => SOME ((s', t'), Rval (Conv NONE []))
               | NONE => NONE
               )
            | FFI_final outcome =>
               SOME ((s, t), Rerr (Rabort (Rffi_error outcome)))
            )
        | _ => NONE
        )
    | (Env_id, [Env env (gen, id)]) => SOME ((s, t),
            Rval (Conv NONE [nat_to_v gen; nat_to_v id]))
    | (Env_id, [Conv NONE [gen; id]]) => SOME ((s, t),
            Rval (Conv NONE [gen; id]))
    | (ThunkOp th_op, vs) => thunk_op (s,t) th_op vs
    | (Arith a ty, vs) =>
        (if EVERY (check_type ty) vs then
           (case do_arith a ty vs of
            | SOME (INR res) => SOME ((s, t), Rval res)
            | SOME (INL exn) => SOME ((s, t), Rerr (Rraise exn))
            | NONE           => NONE)
         else NONE)
    | (UnsafeIndexArith a, vs) =>
        (case do_unsafe_index_arith s a vs of
           SOME (INR res) => SOME ((s,t), Rval res)
         | SOME (INL exn) => SOME ((s,t), Rerr (Rraise exn))
         | NONE => NONE)
    | (UnsafeIndexTest test, vs) =>
        (case do_unsafe_index_test s test vs of
           SOME result => SOME ((s,t), Rval (Boolv result))
         | NONE => NONE)
    | (FromTo ty1 ty2, [v]) =>
        (if check_type ty1 v then
           (case do_conversion v ty1 ty2 of
            | SOME (INR res) => SOME ((s, t), Rval res)
            | SOME (INL exn) => SOME ((s, t), Rerr (Rraise exn))
            | NONE           => NONE)
         else NONE)
    | (Test test test_ty, [v1; v2]) =>
        (case do_test test test_ty v1 v2 of
            Eq_type_error => NONE
          | Eq_val b => SOME ((s,t), Rval (Boolv b))
        )
    | _ => NONE
End

(* Do a logical operation *)
Definition do_log_def:
  do_log l v e =
    if l = Andalso ∧ v = Boolv T ∨ l = Orelse ∧ v = Boolv F then SOME (Exp e)
    else if l = Andalso ∧ v = Boolv F ∨ l = Orelse ∧ v = Boolv T then SOME (Val v)
    else NONE
End

(* Do an if-then-else *)
Definition do_if_def:
  do_if v e1 e2 =
    if v = Boolv T then SOME e1 else if v = Boolv F then SOME e2 else NONE
End

(* Semantic helpers for definitions *)

Definition build_constrs_def:
  build_constrs stamp condefs =
    MAPi (λpos (conN,ts). (conN,LENGTH ts,TypeStamp conN stamp pos)) condefs
End

(* Build a constructor environment for the type definition tds *)
Definition build_tdefs_def:
  build_tdefs next_stamp ([]:(tvarN list # mlstring # (mlstring # ast_t list) list) list) =
    ((alist_to_ns []):((mlstring),(mlstring),(num#stamp))namespace) ∧
  build_tdefs next_stamp ((tvs,tn,condefs)::tds) =
    nsAppend (build_tdefs (next_stamp + 1) tds)
      (alist_to_ns (REVERSE (build_constrs next_stamp condefs)))
End

(* Checks that no constructor is defined twice in a type *)
Definition check_dup_ctors_def:
  check_dup_ctors ((tvs,tn,condefs):(tvarN)list#mlstring#(mlstring#(ast_t)list)list) ⇔
    ALL_DISTINCT
      (let x2 = [] in
         FOLDR (λ(n,ts) x2. if T then n::x2 else x2) x2 condefs)
End

Definition combine_dec_result_def:
  combine_dec_result env (r:((v sem_env),'a)result) =
    case r of
    | Rval env' => Rval <|v := nsAppend env'.v env.v; c := nsAppend env'.c env.c|>
    | Rerr e => Rerr e
End

Definition extend_dec_env_def:
  extend_dec_env new_env (env: v sem_env) =
    <|c := nsAppend new_env.c env.c; v := nsAppend new_env.v env.v|>
End

(* Select a module's contents as a declaration delta.  In particular, this
   does not append env: evaluate_decs performs that extension exactly once. *)
Definition open_dec_env_def:
  open_dec_env path (env:v sem_env) =
    case nsOpen path env.v of
    | NONE => NONE
    | SOME env_v =>
      case nsOpen path env.c of
      | NONE => NONE
      | SOME env_c => SOME <|v := env_v; c := env_c|>
End

val _ = set_fixity "+++" (Infixl 480);
Overload "+++" = “extend_dec_env”;
