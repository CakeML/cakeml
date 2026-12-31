(*
  The HOL to CakeML translator itself.
  The main entry points are cml_trans and cml_trans_pre, and their variants
  cml_auto_trans and cml_auto_trans_pre, which translate the definitions of
  constants that have not been translated yet, cml_trans_ho_pre etc., which
  also give function-typed parameters preconditions, and cml_abs_trans etc.
  for abstract translations.

  Sections: utilities; translator settings; the translator's state
  (certificate theorems and program, type information); names of CakeML
  identifiers; timing; saving and loading the state; registering datatypes;
  PMATCH; builtin operations; preprocessing of definitions; hol2deep, which
  translates terms; preconditions; the main translation routines; declaring
  translated functions; CakeML signatures; the entry points; concretisation
  of abstract translations.
*)
structure ml_translatorLib :> ml_translatorLib =
struct

open HolKernel boolLib bossLib BasicProvers;

open astTheory semanticPrimitivesTheory namespaceTheory;
open evaluateTheory astSyntax semanticPrimitivesSyntax;
local open stringLib in end
open ml_translatorTheory ml_translatorSyntax intLib;
open arithmeticTheory listTheory combinTheory pairTheory pairLib;
open integerTheory intLib ml_optimiseTheory ml_pmatchTheory;
open mlstringLib mlstringSyntax mlvectorSyntax packLib ml_progTheory ml_progLib
open ml_translatorStateLib
local open integer_wordSyntax permLib comparisonTheory in end

(******************************************************************************

  Utilities and frequently used terms

******************************************************************************)

val ERR = mk_HOL_ERR "ml_translatorLib";

val RW = REWRITE_RULE;
val RW1 = ONCE_REWRITE_RULE;

val match_term = quick_match_term;

fun allowing_rebind f = HOLFlags.trace ("Theory.allow_rebinds", 1) f

local

  structure Parse = struct
    open Parse
     val (Type,Term) =
         parse_from_grammars $ valOf $ grammarDB {thyname="ml_translator"}
  end
  open Parse
  val prim_exn_list = let
    val tm = primSemEnvTheory.prim_sem_env_eq |> concl |> rand |> rand |> rand
    val (xs,ty) = ``^tm.c`` |> SIMP_CONV (srw_ss()) []
                     |> concl |> rand |> rator |> rand |> listSyntax.dest_list
    val ys = filter (semanticPrimitivesSyntax.is_ExnStamp o rand o rand) xs
  in listSyntax.mk_list(ys, ty) end

  val term_alist =
   [("find_recfun",``find_recfun name funs : ('a # 'b) option``),
     ("eq type",``EqualityType (a:'a->v->bool)``),
     ("lookup_cons",``lookup_cons s e = SOME x``),
     ("nsLookup",``nsLookup (e:('a,'b,v) namespace) s = SOME (x:v)``),
         (*TODO: Should this be e or e.v?*)
     ("eq remove",``!b x. Eq b x = (b:'a->v->bool)``),
     ("n = 0",``(n = (0:num))``),
     ("0 = n",``(0 = (n:num))``),
     ("bind",``(Con(SOME(Short«Bind»)) [])``),
     ("eq arrow",“ml_translator$Arrow (Eq (a:'a->v->bool) x) (b:'b->v->bool)”),
     ("arrow eq",``Arrow (Eq a (x:'a)) (b:'b->v->bool)``),
     ("precond = T",``!b. PRECONDITION b = T``),
     ("WF",``WF:('a -> 'a -> bool) -> bool``),
     ("not eq",``~(x = y:'a)``),
     ("lookup_cons eq",``lookup_cons n env = x``),
     ("Eval Var",``Eval env (Var n) (a (y:'a))``),
     ("PMATCH_ROW_T",``(PMATCH_ROW (f1:'a->'b) (K T) f3):'b -> 'c option``),
     ("PMATCH",``PMATCH x (l :('a -> 'b option) list)``),
     ("evaluate_pat",``evaluate (_ : α semanticPrimitives$state) _ _``),
     ("PreImp_Eval",``PreImp _ (Eval _ _ _)``),
     ("nsLookup_pat",``nsLookup (env:(α,β,γ) namespace) name``),
     ("pmatch_eq_Match_type_error",``pmatch _ _ _ _ _ = Match_type_error``),
     ("remove lookup_cons",``!x1 x2 x3. (lookup_cons x1 x2 = SOME x3) = T``),
     ("prim_exn_list",prim_exn_list),
     ("list-type-char",``LIST_TYPE CHAR``),
     ("OPTION_TYPE_SIMP",``!OPTION_TYPE x. CONTAINER OPTION_TYPE
              (\y v. if x = SOME y then p y v else ARB) x =
           (OPTION_TYPE (p:('a -> v -> bool)) x):v->bool``)]
in

  val get_term = fn s => assoc s term_alist
end (* local *)
fun primCases_on tm = Cases_on [ANTIQUOTE tm]

exception UnableToTranslate of term;
exception UnsupportedType of hol_type;
exception NotFoundVThm of term;

fun reraise fname message r = raise (ERR fname (message ^ ": " ^ message_of r))

fun auto_prove_asms ctxt name ((asms,goal),tac) = let
  val (rest,validation) = tac (asms,goal) ctxt
    handle HOL_ERR r => reraise "auto_prove_asms" "tactic failure" r
  in if length rest = 0 then validation [] else let
  in failwith ("auto_prove_asms failed for " ^ name) end end

fun auto_prove ctxt proof_name (goal,tac:tactic) = let
  val (rest,validation) = tac ([],goal) ctxt
    handle HOL_ERR r => reraise "auto_prove" "tactic failure" r
      | Empty => raise (ERR "auto_prove" "tactic raised Empty")
  in if length rest = 0 then validation [] else let
  in failwith("auto_prove failed for " ^ proof_name) end end

val no_locs = prim_mk_const {Name = "NoLocs", Thy = "ast"}
val word8 = wordsSyntax.mk_int_word_type 8
val word = wordsSyntax.mk_word_type alpha
val venvironment = mk_environment v_ty
fun Dtype ls = astSyntax.mk_Dtype
                (no_locs,
                listSyntax.mk_list(ls,listSyntax.dest_list_type
                                        (#1(dom_rng(#2(dom_rng(type_of astSyntax.Dtype_tm)))))))
fun Dtabbrev name ty = astSyntax.mk_Dtabbrev
                (no_locs,listSyntax.mk_nil mlstringSyntax.mlstring_ty, name, ty)

fun Atapp ls x = astSyntax.mk_Atapp(listSyntax.mk_list(ls,astSyntax.ast_t_ty),x)
fun mk_store_v ty = mk_thy_type{Thy="semanticPrimitives",Tyop="store_v",Args=[ty]}
val v_store_v = mk_store_v v_ty
val refs_ty = listSyntax.mk_list_type v_store_v
val refs = mk_var("refs",refs_ty)
val refs' = mk_var("refs'",refs_ty)
val v = mk_var("v",v_ty)
val env_tm = mk_var("env",venvironment)
val cl_env_tm = mk_var("cl_env",venvironment)
val state_refs_tm = prim_mk_const{Name=TypeBasePure.mk_recordtype_fieldsel {fieldname="refs",tyname="state"},Thy="semanticPrimitives"}
val state_ptr_eq_oracle_tm = prim_mk_const{Name=TypeBasePure.mk_recordtype_fieldsel {fieldname="ptr_eq_oracle",tyname="state"},Thy="semanticPrimitives"}

fun D th = let
  val th = th |> DISCH_ALL |> PURE_REWRITE_RULE [AND_IMP_INTRO]
  in if is_imp (concl th) then th else DISCH T th end

fun is_const_str str = can prim_mk_const {Thy=current_theory(), Name=str};

fun find_const_name str = let
  fun aux n = let
    val s = str ^ "_" ^ int_to_string n
    in if is_const_str s then aux (n+1) else s end
  in if is_const_str str then aux 0 else str end

fun remove_Eq_from_v_thm th = let
  val pat = get_term "arrow eq"
  val tms = find_terms (can (match_term pat)) (concl th)
  val vs = tms |> map (rand o rand o rator)
  fun try_each f [] th = th
    | try_each f (x::xs) th = try_each f xs (f x th handle HOL_ERR _ => th)
  fun foo v th = let
    val th = th |> GEN v
                |> HO_MATCH_MP FUN_FORALL_INTRO
                |> SIMP_RULE std_ss [FUN_QUANT_SIMP]
    in th end
  in try_each foo vs th end

fun normalise_assums th =
  th |> DISCH_ALL |> PURE_REWRITE_RULE[GSYM AND_IMP_INTRO] |> UNDISCH_ALL

fun dest_args tm =
  let val (x,y) = dest_comb tm in dest_args x @ [y] end
  handle HOL_ERR _ => []

fun list_dest f tm =
  let val (x,y) = f tm in list_dest f x @ list_dest f y end
  handle HOL_ERR _ => [tm];

fun dest_fun_type ty = let
  val (name,args) = dest_type ty
  in if name = "fun" then (el 1 args, el 2 args) else failwith("not fun type") end

fun mk_fun_type ty1 ty2 = mk_type("fun",[ty1,ty2])

fun list_mk_fun_type [ty] = ty
  | list_mk_fun_type (ty1::tys) =
      mk_fun_type ty1 (list_mk_fun_type tys)
  | list_mk_fun_type _ = fail()

fun domain ty = ty |> dest_fun_type |> fst;
fun codomain ty = ty |> dest_fun_type |> snd;

fun every [] = true
  | every (x::xs) = x andalso every xs

fun comma [] = ""
  | comma [x] = x
  | comma (x::xs) = x ^ ", " ^ comma xs

fun force_thm_the (SOME x) = x | force_thm_the NONE = TRUTH

fun the (SOME x) = x | the _ = failwith("the of NONE")

(* like total, but only HOL_ERR gives NONE: other exceptions propagate *)
fun total_hol_err f x = SOME (f x) handle HOL_ERR _ => NONE

(* the innermost subterm whose translation raised an error, and the error's
   message: recorded as the error passes through hol2deep (the outer
   subterms see the same message), and printed if the translation fails *)
val failed_subterm = ref (NONE : (term * string) option);

fun note_failed_subterm tm e =
  case e of
    HOL_ERR r => let
      val msg = message_of r
      in case !failed_subterm of
           SOME (_, m) => if m <> "" andalso String.isSubstring m msg then ()
                          else failed_subterm := SOME (tm, msg)
         | NONE => failed_subterm := SOME (tm, msg) end
  | _ => ()

fun reset_failed_subterm () = failed_subterm := NONE

(* prints the subterm whose translation raised e, if it is known *)
fun print_failed_subterm e =
  case (e, !failed_subterm) of
    (HOL_ERR r, SOME (t, m)) =>
      if String.isSubstring m (message_of r) then
        print ("The error arose in the translation of:\n\n  " ^
               term_to_string t ^ "\n\n")
      else ()
  | _ => ()

fun clean_lowercase s = let
  fun f c = if #"a" <= c andalso c <= #"z" then implode [c] else
            if #"A" <= c andalso c <= #"Z" then implode [chr (ord c + 32)] else
            if #"0" <= c andalso c <= #"9" then implode [c] else
            if c = #"," then "pair" else
            if mem c [#"_",#"'"] then implode [c] else ""
  in String.translate f s end;

fun clean_uppercase s = let
  fun f c = if #"a" <= c andalso c <= #"z" then implode [chr (ord c - 32)] else
            if #"A" <= c andalso c <= #"Z" then implode [c] else
            if #"0" <= c andalso c <= #"9" then implode [c] else
            if c = #"," then "PAIR" else
            if mem c [#"_",#"'"] then implode [c] else ""
  in String.translate f s end;

val quietDefine = (* quiet version of Define -- by Anthony Fox *)
  Lib.with_flag (Feedback.emit_WARNING, false) $
  Lib.with_flag (Feedback.emit_ERR, false) $
  Lib.with_flag (Feedback.emit_MESG, false) $
  HOLFlags.trace ("Definition.auto_tgoal", 0) $
  allowing_rebind $
    TotalDefn.Define

(******************************************************************************

  Translator settings (not saved in the theory)

******************************************************************************)

local
  val use_string_type_ref = ref false;
  val use_sub_check_ref = ref false; (* whether to default to checked num - *)
  val finalise_function = ref (I:unit -> unit);
in
  fun use_string_type b =
    (use_string_type_ref := b;
     if b then print "Translator now treats `char list` as a CakeML string.\n"
     else print "Translator now treats `char list` as a list of characters in CakeML.\n");
  fun use_hol_string_type () = !use_string_type_ref
  fun use_sub_check b =
    (use_sub_check_ref := b;
     if b then print "Translator now uses checked subtraction on num.\n"
     else print "Translator now generates preconditions for subtraction on num.\n");
  fun sub_check () = !use_sub_check_ref
  fun sub_generates_precondition () = not (sub_check ())
  fun add_finalise_function f = let
    val old_f = !finalise_function
    in (finalise_function := (fn () => (old_f (); f ()))) end
  fun run_finalise_function () = (!finalise_function) ()
end

(******************************************************************************

  State: certificate theorems, constructor names and the CakeML program

******************************************************************************)

val clean_on_exit = ref false;

(* assumptions of the form produced by lookup_abs_v_thm, i.e.
     !x1 ... xn. PRECONDITION (...) ==> Eval env (Var name) ... *)
fun is_abs_assum tm = let
  val tm1 = snd (strip_forall tm)
  val tm2 = snd (dest_imp tm1) handle HOL_ERR _ => tm1
  in is_Eval tm2 end;

(* make the qualified identifier for some item, where "base" is its base name
   (parameter of Short) in its local scope, mods is the module scope it was
   defined in, and curr_mods is the current module scope. *)
fun mk_qualified_relative_name curr_mods mods base = let
    val base_nm = astSyntax.mk_Short base
    fun drop_same (x :: xs) (y :: ys) = if x = y then drop_same xs ys
        else (x :: xs)
      | drop_same xs _ = xs
    val rel_mods = drop_same mods curr_mods
    val mks = mlstringSyntax.mk_mlstring
    fun mk_name [] b = b
      | mk_name (m :: ms) b = astSyntax.mk_Long (mks m, mk_name ms b)
  in mk_name rel_mods base_nm end

local
  type v_thm = string (* name: "name" *) *
               string (* ML name: "mlname" *) *
               term (* HOL term: name *) *
               thm (* certificate:
                       (concrete mode)
                         |- A name name_v
                       (abstract mode)
                         |- Eval env (Var (Short "mlname")) (A name) *) *
               thm (* precond definition: |- T or |- name_pre ... = ... or user-provided *) *
               string list (* module scope *)
  val empty_v_thms = table_empty
    {pattern = (fn ((_,_,tm,_,_,_):v_thm) => tm),
     name = (fn ((_,ml_name,_,_,_,_):v_thm) => ml_name)}
  val empty_eval_thms = [] : (string (* name *) *
                              term (* HOL term *) *
                              thm (* certificate: Eval env exp (P tm) *)) list
  val empty_cons_names = ilist_empty String.compare fst
                 : (string, string  *       (* %%thy%%type%%ctor *)
                            (term *         (* constructor name  *)
                             string list)   (* module scope *)) ilist
  val empty_type_mods = ilist_empty String.compare fst
                 : (string, string *        (* type name *)
                            string list     (* module scope *)) ilist
  val v_thms = ref empty_v_thms
  val eval_thms = ref empty_eval_thms
  val prog_state = ref ml_progLib.init_state
  val cons_name_state = ref empty_cons_names
  val type_mod_state = ref empty_type_mods
  (* the state that the translation in this theory started from *)
  val base_state =
    ref (empty_eval_thms, ml_progLib.init_state, empty_cons_names, empty_type_mods)
  (* strict abstract mode, where the program must not be updated *)
  val strict_abs_mode = ref false
in
  fun get_ml_name (_:string,nm:string,_:term,_:thm,_:thm,_:string list) = nm
  fun get_const (_:string,_:string,tm:term,_:thm,_:thm,_:string list) = tm
  fun get_name (name:string,_:string,_:term,_:thm,_:thm,_:string list) = name
  fun get_cert (_:string,_:string,_:term,th:thm,_:thm,_:string list) = th
  fun get_scope (_:string,_:string,_:term,_:thm,_:thm,mods:string list) = mods
  fun get_pre (_:string,_:string,_:term,_:thm,th:thm,_:string list) = th
  fun is_abs_v_thm (_,_,_,th,_,_) = is_Eval (concl th)
  fun v_thms_reset () =
    (v_thms := empty_v_thms;
     eval_thms := empty_eval_thms;
     prog_state := ml_progLib.init_state);
  fun set_strict_abs_mode b = (strict_abs_mode := b)
  fun check_not_strict_abs name msg =
    if !strict_abs_mode then raise ERR name
      ("not possible in strict abstract mode, i.e. after a call to " ^
       "abs_translation_extends: " ^ msg)
    else ()
  fun ml_prog_update f =
    (check_not_strict_abs "ml_prog_update" "the CakeML program cannot be \
       \updated (use cml_abs_trans instead of cml_trans, and translate types \
       \in one of the extended theories)";
     prog_state := f (!prog_state));
  fun get_ml_prog_state () = (!prog_state)
  fun get_curr_env () = get_env (!prog_state);
  fun get_curr_state () = get_state (!prog_state);
  fun get_curr_v_defs () = get_v_defs (!prog_state);
  fun get_curr_modules () = get_open_modules (!prog_state);
  fun add_v_thms (name,ml_name,th,pre_def) = let
    val thc = th |> concl
    val (tm,th) =
      if is_Eval thc then
        (thc |> rand |> rand,
         normalise_assums th)
      else (thc |> rator |> rand,th)
    val modules = get_curr_modules ()
    val _ = if Teq (concl pre_def) then () else
            (print ("\nWARNING: " ^ml_name^" has a precondition.\n\n"))
    in (v_thms := table_add (name,ml_name,tm,th,pre_def,modules) (!v_thms)) end;
  fun filter_v_thm_entries f = let
    val ids = table_entries (!v_thms) |> filter (not o f) |> map fst
    val _ = (v_thms := foldl (fn (id,t) => table_delete id t) (!v_thms) ids)
    in length ids end
  fun is_changed_v_thm id = table_changed id (!v_thms)
  (* replaces the certificate of an entry; this happens when the entry is
     concretised, which makes it a part of the current module *)
  fun replace_v_thm id th = let
    val (name,ml_name,tm,_,pre,_) = table_lookup id (!v_thms)
    val entry = (name,ml_name,tm,th,pre,get_curr_modules ())
    in v_thms := table_update id entry (!v_thms) end
  fun add_user_proved_v_thm th = let
    val th = UNDISCH_ALL th
    val v = th |> concl |> rand
    val _ = (type_of v = v_ty) orelse failwith("add_user_proved_v_thm not a v thm")
    val tm = th |> concl |> rator |> rand
    val (name,ml_name,_,_,_,module_name) = first (fn (name,ml_name,tm,th,_,_) =>
          aconv (th |> concl |> rand) v) (table_items (!v_thms))
    in (v_thms := table_add (name,ml_name,tm,th,TRUTH,module_name) (!v_thms); th) end;
  fun delete_v_thm id = (v_thms := table_delete id (!v_thms))
  fun get_v_thm_entries const = table_match const (!v_thms)
  fun get_v_thm_entries_named ml_name = table_named ml_name (!v_thms)
  fun get_v_thm_entries_for_head tm = table_same_head tm (!v_thms)
  fun get_v_thm_entry const =
    case get_v_thm_entries const of
      (x::_) => x
    | [] => raise ERR "get_v_thm_entry" "not found"
  val get_bare_v_thm = snd o get_v_thm_entry
  fun get_qualified_name mods base = mk_qualified_relative_name
    (get_curr_modules ()) mods base
  fun inst_v_thm (name,ml_name,c,th,pre,m) = let
    val th = th |> SPEC_ALL |> UNDISCH_ALL
    val iden = get_qualified_name m (mlstringSyntax.mk_mlstring ml_name)
    val th = MATCH_MP Eval_Var_general th
        |> SPEC iden |> UNDISCH_ALL
    in th end
  fun lookup_v_thm const = inst_v_thm (get_bare_v_thm const)
  (* Parallel translations can use the same ML name for different constants.
     This check fails if the given entry is hidden by such a constant. *)
  fun check_not_shadowed (id,(_,ml_name,c,_,_,m)) =
    case List.find (fn (_,(_,_,_,_,_,m1)) => m1 = m) (table_named ml_name (!v_thms)) of
      NONE => ()
    | SOME (id1,(_,_,c1,_,_,_)) =>
        if id = id1 orelse same_const c c1 then () else let
          fun full_name tm = let val (thy,name) = head_const tm in thy ^ "$" ^ name end
          val msg = "The abstract translation of " ^ full_name c ^
            " is hidden by the translation of " ^ full_name c1 ^
            ", because both use the ML name " ^ ml_name ^
            ". Use next_ml_names to pick a different ML name for one of them."
          in print ("\nERROR: " ^ msg ^ "\n\n"); raise ERR "lookup_abs_v_thm" msg end
  fun lookup_abs_v_thm const =
    let
      val entry = get_v_thm_entry const handle HOL_ERR _ => raise NotFoundVThm const
      val (name,ml_name,c,th,pre,m) = snd entry
      val cth = concl th
      val _ = is_Eval cth orelse raise NotFoundVThm const
      val _ = check_not_shadowed entry
      val tm =
        let
          val precond = first is_PRECONDITION (hyp th)
        in
          th |> DISCH precond |> concl
          |> curry list_mk_forall (free_vars precond)
        end handle HOL_ERR _ => th |> concl
      val code = rand(rator cth)
      (* Short is correct here because concretise puts all declarations in
         the same module *)
      val tm =
        subst [code |-> mk_Ident(mk_Short (mlstringSyntax.mk_mlstring ml_name))] tm
    in
      ASSUME tm |> SPEC_ALL |> UNDISCH_ALL
    end
  fun lookup_eval_thm const = let
    val (name,c,th) = (first (fn c => can (match_term (#2 c)) const) (!eval_thms))
    in th |> SPEC_ALL |> UNDISCH_ALL end
  fun update_precondition new_pre = let
    (* only entries with assumptions can have preconditions *)
    fun update_aux (id,(name,ml_name,tm,th,pre,module)) = if null (hyp th) then () else let
      val th1 = D th
      val (new_pre,th1) =
        (if is_imp (concl (SPEC_ALL new_pre))
         then (* case: new_pre holds under a condition *)
           (((MATCH_MP IMP_EQ_T (MP (D new_pre) TRUTH)
             handle HOL_ERR _ => new_pre)
             |> PURE_REWRITE_RULE [GSYM CONJ_ASSOC]),
            PURE_REWRITE_RULE [GSYM CONJ_ASSOC] th1)
        else (new_pre,th1))
      val th2 = PURE_REWRITE_RULE [new_pre,PRECONDITION_T] th1
      in if aconv (concl th1) (concl th2)
         then () else
           let
             val th2 = REWRITE_RULE [] th2
             val th = remove_Eq_from_v_thm th2
             val thm_name = name ^ "_v_thm"
             val _ = print ("Updating " ^ thm_name ^ "\n")
             val _ = allowing_rebind save_thm(thm_name,th)
             val new_pre = if can (find_term is_PRECONDITION) (concl (SPEC_ALL th))
                           then new_pre else TRUTH
             val th = th |> UNDISCH_ALL
             val th = if is_Eval (concl th) then normalise_assums th else th
             val entry = (name,ml_name,tm,th,new_pre,module)
           in v_thms := table_update id entry (!v_thms) end
      end
    val _ = List.app update_aux (table_entries (!v_thms))
    in new_pre end
  fun add_eval_thm th = let
    val tm = concl (th |> SPEC_ALL |> UNDISCH_ALL)
    val const = tm |> rand |> rand
    val n = term_to_string const
    val _ = (eval_thms := (n,const,th)::(!eval_thms))
    in th end;
  fun check_no_ind_assum tm th = if null (hyp th) then () else let
    val hs = th |> DISCH_ALL |> REWRITE_RULE [GSYM AND_IMP_INTRO]
                |> UNDISCH_ALL |> hyp
    in if can (first is_forall) (filter (not o is_abs_assum) hs) then let
         val str = "User must prove skipped induction theorem for " ^
                   term_to_string tm
         in print ("\nERROR: " ^ str ^ "\n\n") ; failwith str end
       else ()
    end
  (* pack/unpack: only what has changed since base_state was set *)
  local
    val pack_cons = pack_pair pack_string (pack_pair pack_term (pack_list pack_string))
    val unpack_cons =
      unpack_pair unpack_string (unpack_pair unpack_term (unpack_list unpack_string))
    val pack_mod = pack_pair pack_string (pack_list pack_string)
    val unpack_mod = unpack_pair unpack_string (unpack_list unpack_string)
    val pack_eval = pack_triple pack_string pack_term pack_thm
    val unpack_eval = unpack_triple unpack_string unpack_term unpack_thm
    val pack_v =
      pack_6tuple pack_string pack_string pack_term pack_thm pack_thm (pack_list pack_string)
      o (fn (x as (_,_,tm,th,_,_)) => (check_no_ind_assum tm th; x))
    val unpack_v = unpack_6tuple unpack_string unpack_string unpack_term
                                 unpack_thm unpack_thm (unpack_list unpack_string)
  in
    fun pack_v_thms () = let
      val (evals0,_,cons0,mods0) = !base_state
      in pack_4tuple (pack_table_delta pack_v) (pack_list_delta pack_eval)
           (pack_ilist_delta pack_cons) (pack_ilist_delta pack_mod)
           (!v_thms, (evals0,!eval_thms), (cons0,!cons_name_state),
            (mods0,!type_mod_state)) end
    fun unpack_v_thms data = let
      val (x1,x2,x3,x4) = unpack_4tuple
        (unpack_table_delta unpack_v (!v_thms))
        (unpack_list_delta unpack_eval (!eval_thms))
        (unpack_ilist_delta unpack_cons (!cons_name_state))
        (unpack_ilist_delta unpack_mod (!type_mod_state)) data
      val _ = v_thms := x1
      val _ = eval_thms := x2
      val _ = cons_name_state := x3
      val _ = type_mod_state := x4
      in () end
  end
  fun is_prog_changed () =
    not (Portable.pointer_eq (get_thm_raw (#2 (!base_state)), get_thm_raw (!prog_state)))
  fun get_new_top_names () =
    ml_progLib.get_new_top_names (#2 (!base_state)) (!prog_state)
  (* NONE is returned if the program has not been changed *)
  fun pack_prog_state () =
    if not (is_prog_changed ()) then NONE else let
      val cleaner = if !clean_on_exit then ml_progLib.clean_state else I
      in SOME (pack_ml_prog_state (#2 (!base_state)) (cleaner (!prog_state))) end
  fun unpack_prog_state data =
    (prog_state := unpack_ml_prog_state (!prog_state) data)
  fun set_v_thms_base () =
    (v_thms := table_start (!v_thms);
     base_state := (!eval_thms, !prog_state, !cons_name_state, !type_mod_state))
  fun is_used_ml_name name = not (null (table_named name (!v_thms)))
  fun get_abs_v_thm_entries () =
    table_entries (!v_thms) |> filter (is_abs_v_thm o snd)
  fun is_older_v_thm id1 id2 = table_older (!v_thms) id1 id2
  fun type_mods_reset () = type_mod_state := empty_type_mods
  fun lookup_type_mod tyname =
    case ilist_find tyname (!type_mod_state) of
      ((_,mods)::_) => SOME mods
    | [] => NONE
  (* TODO not sure we'll ever encounter duplicate type names - they should
   *      be entered with their full name. *)
  fun enter_type_mod tyname =
    let
      val mods = get_curr_modules ()
      val _ = lookup_type_mod tyname = NONE orelse
              failwith ("duplicate type: " ^ tyname)
    in
      case mods of
        [] => ()
      | _ => type_mod_state := ilist_cons (tyname,mods) (!type_mod_state)
    end
  fun cons_names_reset () = cons_name_state := empty_cons_names
  fun mk_cons_name tm =
    let
      val (_, ty) = strip_fun (type_of tm)
      val info = Option.valOf (TypeBase.fetch ty)
      val (thyn, tyn) = TypeBasePure.ty_name_of info
      val name = term_to_string tm
    in
      (* separating with underscores is more prone to name clashes *)
      String.concat ["%%", thyn, "%%", tyn, "%%", name, "%%"]
    end
  fun lookup_cons_name key =
    case ilist_find key (!cons_name_state) of
      ((_,x)::_) => x
    | [] => raise ERR "lookup_cons_name" ("not found: " ^ key)
  fun enter_cons_name (tm, v_tm) =
    let
      val key   = mk_cons_name tm
      val mods = get_curr_modules ()
      val (v_tm', mods') = lookup_cons_name key
                            handle HOL_ERR _ => (v_tm, mods)
    in
      if aconv v_tm' v_tm andalso mods = mods' then
        key before cons_name_state := ilist_cons (key, (v_tm, mods)) (!cons_name_state)
      else
        raise ERR "enter_cons_name"
                ("already entered with different value: " ^ term_to_string v_tm)
    end
end

(*
 * Returns the 'full' identifier for the type. What this is depends on where the
 * type was registered. For types that are not in scope (i.e. outside of the
 * current module) we give a Long name, otherwise the name is short.
 *)
fun full_id n =
  case lookup_type_mod (mlstringSyntax.dest_mlstring n) of
    NONE => astSyntax.mk_Short n
  | SOME type_mod => get_qualified_name type_mod n;

(******************************************************************************

  State: type information

******************************************************************************)

fun get_ty_case_const ty = let
  val th = TypeBase.case_def_of ty
  val case_const = th |> SPEC_ALL |> CONJUNCTS |> hd |> SPEC_ALL
                      |> concl |> dest_eq |> fst |> repeat rator
  in case_const end

fun name_of_type ty = let
  val case_const = get_ty_case_const ty
  val name = case_const |> dest_const |> fst |> explode |> rev
                        |> funpow 5 tl |> rev |> implode
  in name end;

val basic_theories =
   ["alist", "arithmetic", "bag", "bitstring", "bit", "bool",
    "combin", "container", "divides", "fcp", "finite_map", "float",
    "fmaptree", "frac", "gcdset", "gcd", "ind_type", "integer_word",
    "integer", "integral", "list", "llist", "marker", "machine_ieee",
    "measure", "numeral_bit", "numeral", "numpair", "numposrep", "num",
    "one", "operator", "option", "pair", "path", "patricia_casts",
    "patricia", "poly", "poset", "powser", "pred_set", "prelim",
    "prim_rec", "quote", "quotient_list", "quotient_option",
    "quotient_pair", "quotient_pred_set", "quotient_sum", "quotient",
    "rat", "real_sigma", "realax", "real", "relation", "res_quan",
    "rich_list", "ringNorm", "ring", "sat", "semi_ring", "seq",
    "set_relation", "sorting", "state_option", "state_transformer",
    "string_num", "string", "sum_num", "sum", "topology", "transc",
    "update", "util_prob", "while", "words"]

val use_full_type_names = ref true;

fun full_name_of_type ty =
  if !use_full_type_names then let
    val case_const = get_ty_case_const ty
    val thy_name = case_const |> dest_thy_const |> #Thy
    val thy_name = if mem thy_name basic_theories then "" else thy_name ^ "_"
    in thy_name ^ name_of_type ty end
  else name_of_type ty;

(* ty must be a word type and dim ≤ 64 *)
fun word_ty_ok ty =
  if wordsSyntax.is_word_type ty then
    let val fcp_dim = wordsSyntax.dest_word_type ty in
      if fcpSyntax.is_numeric_type fcp_dim then
        let val dim = fcpSyntax.dest_int_numeric_type fcp_dim in
          dim <= 64
        end
      else
        false
    end
  else false;

(* why the translator cannot translate the type ty, if it knows a reason;
   only called when a translation has failed *)
fun unsupported_type_reason ty =
  if wordsSyntax.is_word_type ty andalso not (word_ty_ok ty) then
    SOME (if fcpSyntax.is_numeric_type (wordsSyntax.dest_word_type ty) then
            "words are supported only up to 64 bits, i.e. word1 to word64"
          else
            "words are supported only at a fixed width of at most 64 bits; " ^
            "instantiate the width, e.g. with INST_TYPE [alpha |-> ``:64``]")
  else case total dest_thy_type ty of
    NONE => NONE
  | SOME {Thy, Tyop, ...} =>
    if Thy = "realax" andalso Tyop = "real" then
      SOME ("real numbers are supported, as rationals, once basis/RatProg " ^
            "is loaded: translation_extends a theory that extends RatProg, " ^
            "e.g. one built on the basis")
    else if Thy = "finite_map" andalso Tyop = "fmap" then
      SOME ("finite maps are supported only once the key type has been " ^
            "given a total order with MapProgLib.add_fmap_for_cmp or, for " ^
            "the key types num and int, once ml_sptreeLib.add_num_fmap or " ^
            "ml_sptreeLib.add_int_fmap has been called; see " ^
            "translator/other-examples/example_fmapProgScript.sml")
    else if Thy = "fcp" andalso Tyop = "cart" then
      SOME ("finite Cartesian products (fcp) are supported only as words; " ^
            "use lists or vectors instead")
    else if not (can TypeBase.axiom_of ty) then
      SOME ("it is not a datatype, and only datatypes can be registered " ^
            "automatically; other types need a refinement invariant, " ^
            "registered with add_type_inv")
    else NONE

(* the type as it is written in a sentence, i.e. without the leading colon *)
fun type_in_text ty = let
  val s = type_to_string ty
  in if String.isPrefix ":" s then String.extract (s, 1, NONE) else s end

fun unsupported_type_error ty =
  ERR "cml_trans" ("cannot translate the type " ^ type_in_text ty ^
    (case unsupported_type_reason ty of
       SOME reason => ": " ^ reason
     | NONE => ", which has not been registered (see register_type)"))

val mlstring_ty = mlstringSyntax.mlstring_ty;

local
  val prim_exn_list = get_term "prim_exn_list"
  val xs = listSyntax.dest_list prim_exn_list |> fst
  val ys = map dest_pair xs |>
           map (fn (x,y) => (mlstringSyntax.dest_mlstring x,
                             numSyntax.int_of_term (y |> rator |> rand), y))
in
  fun get_primitive_exception name = let
    val (_,arity,value) = first (fn (n,_,_) => n = name) ys
    in (arity,value) end
  fun is_primitive_exception name = can get_primitive_exception name
end;

val float64_ty = mk_thy_type{Args = [fcpSyntax.mk_int_numeric_type 52,
                                     fcpSyntax.mk_int_numeric_type 11],
                             Thy = "binary_ieee",
                             Tyop = "float"}

val default_eq_lemmas = CONJUNCTS EqualityType_NUM_BOOL
    @ CONJUNCTS IsTypeRep_NUM_BOOL
    @ [IsTypeRep_PAIR, IsTypeRep_LIST, IsTypeRep_VECTOR]

local
  (* these are indexed on the outermost type operator *)
  val empty_type_mappings = ilist_empty compare_name (head_type o fst)
                          : (name, hol_type * hol_type) ilist
  val empty_other_types = ilist_empty compare_name (head_type o fst)
                          : (name, hol_type * term) ilist
  val empty_type_memory = ilist_empty compare_name (fn (ty,_,_,_) => head_type ty)
                          : (name, hol_type * thm * (term * thm) list * thm) ilist
  (* lemmas of the form .. ==> EqualityType inv and .. ==> IsTypeRep f inv are
     indexed on the outermost constant of inv *)
  fun eq_lemma_key th =
    th |> concl |> strip_imp |> snd |> rand |> head_const handle HOL_ERR _ => ("","")
  val init_eq_lemmas = ilist_set default_eq_lemmas (ilist_empty compare_name eq_lemma_key)
  val type_mappings = ref empty_type_mappings
  val other_types = ref empty_other_types
  val preprocessor_rws = ref ([]:thm list)
  val type_memory = ref empty_type_memory
  val all_eq_lemmas = ref init_eq_lemmas
  fun get_type_state () =
    (!type_mappings,!other_types,!preprocessor_rws,!type_memory,!all_eq_lemmas)
  (* the state that the translation in this theory started from *)
  val base_state = ref (get_type_state ())
  (* cached: the rewrites from basic_preprocessor_rws and preprocessor_rws *)
  val basic_preprocessor_rws = [ADD1,boolTheory.literal_case_DEF,num_case_thm]
  fun mk_preprocessor_rewrites rws =
    (rws, Rewrite.add_rewrites Rewrite.empty_rewrites (basic_preprocessor_rws @ rws))
  val preprocessor_rewrites = ref (mk_preprocessor_rewrites [])
in
  fun type_reset () =
    (type_mappings := empty_type_mappings;
     other_types := empty_other_types;
     preprocessor_rws := [];
     type_memory := empty_type_memory;
     all_eq_lemmas := init_eq_lemmas)
  fun find_type_mapping ty =
    first (fn (t,_) => can (match_type t) ty) (ilist_find (head_type ty) (!type_mappings))
  fun free_typevars ty =
    if can dest_vartype ty then [ty] else let
    val (name,tt) = dest_type ty
    in Lib.flatten (map free_typevars tt) end
    handle HOL_ERR _ => []
  fun add_new_type_mapping ty target_ty =
    (type_mappings := ilist_cons (ty,target_ty) (!type_mappings))
  fun string_tl s = s |> explode |> tl |> implode
  fun prim_type name = Atapp [] (astSyntax.mk_Short(mlstringSyntax.mk_mlstring name))
  val bool_ast_t = prim_type "bool"
  val int_ast_t = prim_type "int"
  val char_ast_t = prim_type "char"
  val word8_ast_t = prim_type "word8"
  val word64_ast_t = prim_type "word64"
  val string_ast_t = prim_type "string"
  val double_ast_t = prim_type "double"

  val one_ast_t = mk_Attup(listSyntax.mk_list([],ast_t_ty))
  fun type2t ty =
    if ty = bool then bool_ast_t else
    if word_ty_ok ty then
      (*dim ≤ 64 guaranteeed*)
      let val dim = (fcpSyntax.dest_int_numeric_type o wordsSyntax.dest_word_type) ty in
        if dim <= 8 then word8_ast_t else word64_ast_t
      end else
    if ty = intSyntax.int_ty then int_ast_t else
    if ty = numSyntax.num then int_ast_t else
    if ty = stringSyntax.char_ty then char_ast_t else
    if ty = oneSyntax.one_ty then one_ast_t else
    if use_hol_string_type() andalso ty = stringSyntax.string_ty then string_ast_t else
    if ty = mlstring_ty then string_ast_t else
    if ty = float64_ty then double_ast_t else
    if can dest_vartype ty then
      astSyntax.mk_Atvar(mlstringSyntax.mk_mlstring (dest_vartype ty))
    else let
      val (lhs,rhs) = find_type_mapping ty
      val i = match_type lhs ty
      val xs = free_typevars rhs
      val i = filter (fn {redex = a, residue = _} => mem a xs) i
      val tm = type2t rhs
      val s = map (fn {redex = a, residue = b} => type2t a |-> type2t b) i
      in subst s tm end handle HOL_ERR _ =>
    let
      val (x,tt) = dest_type ty
      val name = if x = "fun" then "fun" else
                 if x = "prod" then "prod" else
                   full_name_of_type ty
      val tt = map type2t tt
      val name_tm = mlstringSyntax.mk_mlstring name
      in if name = "fun"  then mk_Atfun(el 1 tt, el 2 tt) else
         if name = "prod" then mk_Attup(listSyntax.mk_list(tt,astSyntax.ast_t_ty)) else
         if name = "list" then Atapp tt (astSyntax.mk_Short(name_tm))
                          else Atapp tt (full_id name_tm) end
  val HOL_STRING_TYPE =
    HOL_STRING_TYPE_def |> SPEC_ALL |> concl |> dest_eq |> fst |> repeat rator
  fun inst_type_inv (ty,inv) ty0 = let
    val i = match_type ty ty0
    val ii = map (fn {redex = x, residue = y} => (x,y)) i
    val ss = map (fn (x,y) => (inst i (get_type_inv x) |-> get_type_inv y)) ii
    in subst ss (inst i inv) end
  and list_inst_type_inv ty0 [] = fail()
    | list_inst_type_inv ty0 ((ty,inv)::xs) =
        inst_type_inv (ty,inv) ty0 handle HOL_ERR _ =>
        list_inst_type_inv ty0 xs
  and get_type_inv ty =
    if is_vartype ty then let
      val name = dest_vartype ty |> explode |> tl |> implode
      in mk_var(name,ty --> (v_ty --> bool)) end else
    if can dest_fun_type ty then let
      val (t1,t2) = dest_fun_type ty
      in mk_Arrow(get_type_inv t1,get_type_inv t2)
      end else
    if ty = bool then BOOL else
    if wordsSyntax.is_word_type ty andalso word_ty_ok ty then
      let val dim = wordsSyntax.dest_word_type ty in
        inst [alpha|->dim] WORD
      end else
    if ty = numSyntax.num then NUM else
    if ty = intSyntax.int_ty then ml_translatorSyntax.INT else
    if ty = stringSyntax.char_ty then CHAR else
    if use_hol_string_type() andalso ty = stringSyntax.string_ty then HOL_STRING_TYPE else
    if ty = mlstringSyntax.mlstring_ty then STRING_TYPE else
    if ty = float64_ty then FLOAT64 else
    if is_vector_type ty then let
      val inv = get_type_inv (dest_vector_type ty)
      in VECTOR_TYPE_def |> ISPEC inv |> SPEC_ALL
         |> concl |> dest_eq |> fst |> rator |> rator end
    else
      list_inst_type_inv ty (ilist_find (head_type ty) (!other_types))
      handle HOL_ERR _ => raise UnsupportedType ty
  fun new_type_inv ty inv = (other_types := ilist_cons (ty,inv) (!other_types))
  fun add_type_inv tm target_ty = let
    val ty = fst (dest_fun_type (type_of tm))
    val _ = add_new_type_mapping ty target_ty
    in new_type_inv ty tm end
  (* returns a test for whether a type currently has a refinement invariant *)
  fun get_is_user_supplied_type () = let
    val tys = !other_types
    in fn ty => exists (fn (ty1,_) => can (match_type ty1) ty)
                  (ilist_find (head_type ty) tys) end
  fun add_eq_lemma eq_lemma =
    if Teq (concl eq_lemma) then () else
      (all_eq_lemmas := ilist_cons eq_lemma (!all_eq_lemmas))
  fun add_type_thms (rws1,rws2,res,tr_lemmas) = let
    val _ = map (fn (ty,eq_lemma,inv_def,conses,case_lemma,ts) => add_eq_lemma eq_lemma) res
    val _ = map add_eq_lemma tr_lemmas
    val _ = (type_memory := foldr (fn ((ty,eq_lemma,inv_def,conses,case_lemma,ts),mem) =>
                              ilist_cons (ty,inv_def,conses,case_lemma) mem) (!type_memory) res)
    val _ = (preprocessor_rws := rws2 @ (!preprocessor_rws))
    in () end
  fun ignore_type ty = (type_memory := ilist_cons (ty,TRUTH,[],TRUTH) (!type_memory));
  fun lookup_type_thms ty =
    first (fn (ty1,_,_,_) => can (match_type ty1) ty)
      (ilist_find (head_type ty) (!type_memory))
  fun eq_lemmas () = ilist_items (!all_eq_lemmas)
  (* the lemmas with a conclusion about the given refinement invariant *)
  fun eq_lemmas_for inv = ilist_find (head_const inv) (!all_eq_lemmas)
  (* the lemmas that are relevant for proving something about the constants in tm *)
  fun relevant_eq_lemmas tm = let
    val consts = map head_const o find_terms is_const
    fun close [] seen = seen
      | close (c::cs) seen =
          if HOLset.member (seen,c) then close cs seen else let
            val new = ilist_find c (!all_eq_lemmas)
                      |> map (flatten o map consts o fst o strip_imp o concl) |> flatten
            in close (new @ cs) (HOLset.add (seen,c)) end
    val seen = close (("","") :: consts tm) (HOLset.empty compare_name)
    in filter (fn th => HOLset.member (seen,eq_lemma_key th)) (eq_lemmas ()) end
  fun PREPROCESSOR_REWRITE_RULE th = let
    val _ = if Portable.pointer_eq (fst (!preprocessor_rewrites), !preprocessor_rws) then ()
            else preprocessor_rewrites := mk_preprocessor_rewrites (!preprocessor_rws)
    in Rewrite.GEN_REWRITE_RULE TOP_DEPTH_CONV (snd (!preprocessor_rewrites)) [] th end
  (* pack/unpack: only what has changed since base_state was set *)
  local
    val pack_conses = pack_list (pack_pair pack_term pack_thm)
    val unpack_conses = unpack_list (unpack_pair unpack_term unpack_thm)
  in
    fun pack_types () = let
      val (t1,t2,t3,t4,t5) = !base_state
      val (x1,x2,x3,x4,x5) = get_type_state ()
      in pack_5tuple
           (pack_ilist_delta (pack_pair pack_type pack_type))
           (pack_ilist_delta (pack_pair pack_type pack_term))
           (pack_list_delta pack_thm)
           (pack_ilist_delta (pack_4tuple pack_type pack_thm pack_conses pack_thm))
           (pack_ilist_delta pack_thm)
           ((t1,x1),(t2,x2),(t3,x3),(t4,x4),(t5,x5)) end
    fun unpack_types data = let
      val (t1,t2,t3,t4,t5) = get_type_state ()
      val (x1,x2,x3,x4,x5) = unpack_5tuple
        (unpack_ilist_delta (unpack_pair unpack_type unpack_type) t1)
        (unpack_ilist_delta (unpack_pair unpack_type unpack_term) t2)
        (unpack_list_delta unpack_thm t3)
        (unpack_ilist_delta (unpack_4tuple unpack_type unpack_thm unpack_conses unpack_thm) t4)
        (unpack_ilist_delta unpack_thm t5) data
      val _ = (type_mappings := x1)
      val _ = (other_types := x2)
      val _ = (preprocessor_rws := x3)
      val _ = (type_memory := x4)
      val _ = (all_eq_lemmas := x5)
      in () end
  end
  fun set_types_base () = (base_state := get_type_state ())
  (* registering a type records the invariants of its types before they are
     defined; restoring the state undoes a registration that failed *)
  val saved_type_state = get_type_state
  fun restore_type_state (x1,x2,x3,x4,x5) =
    (type_mappings := x1; other_types := x2; preprocessor_rws := x3;
     type_memory := x4; all_eq_lemmas := x5)
end


(******************************************************************************

  Names of CakeML identifiers

******************************************************************************)

val sml_keywords_and_predefined = ["o", "+", "-", "*", "div", "mod",
  "<", ">", "<=", ">=", "ref", "and", "andalso", "case", "datatype",
  "else", "end", "eqtype", "exception", "fn", "fun", "handle", "if",
  "in", "include", "let", "local", "of", "op", "open", "orelse",
  "raise", "rec", "sharing", "sig", "signature", "struct",
  "structure", "then", "type", "val", "where", "while", "with",
  "withtype"]

fun get_unique_name str = let
  fun is_used name = is_used_ml_name name orelse mem name sml_keywords_and_predefined
  fun find_name str n = let
    val new_name = str ^ "_" ^ (int_to_string n)
    in if is_used new_name then find_name str (n+1) else new_name end
  fun find_new_name str =
    if is_used str then find_name str 1 else str
  val initial_name = clean_lowercase str
  val initial_name = if size initial_name = 0 then "f" else initial_name
  in find_new_name initial_name end

(******************************************************************************

  Timing

******************************************************************************)

val trace_timing_to = ref (NONE : string option)

fun timing_message msg = case ! trace_timing_to of
  SOME fname => let
    val f = TextIO.openAppend fname
  in TextIO.output (f, "  ++ " ^ msg ^ "\n");
    TextIO.closeOut f
  end | NONE => ()

fun start_timing nm = case ! trace_timing_to of
  SOME fname => let
    val time = Portable.timestamp ()
    val f = TextIO.openAppend fname
    val time_s = Portable.time_to_string time
  in TextIO.output (f, time_s ^ ": began " ^ nm ^ "\n");
    TextIO.closeOut f;
    SOME (fname, nm, time)
  end | NONE => NONE

fun end_timing t = case t of
  SOME (fname, nm, start_time) => let
    val time = Portable.timestamp ()
    val f = TextIO.openAppend fname
    val time_s = Portable.time_to_string time
    val dur_s = Portable.time_to_string (time - start_time)
  in TextIO.output (f, time_s ^ ": finished " ^ nm ^ "\n");
    TextIO.output (f, "  -- duration of " ^ nm ^ ": " ^ dur_s ^ "\n");
    TextIO.closeOut f
  end | NONE => ()

fun do_timing nm f x = let
    val start = start_timing nm
    val r = f x
  in end_timing start; r end

(******************************************************************************

  Saving and loading the translator state

******************************************************************************)

fun check_uptodate_term t =
  if ThyDataSexp.uptodate t then () else (* let
    val t = find_term (fn tm => is_const tm
      andalso not (Theory.uptodate_term tm)) tm
    val _ = print "\n\nFound out-of-date term: "
    val _ = print_term t
    val _ = print "\n\n"
    in () *)
  raise mk_HOL_ERR "ml_translatorLib" "pack_state" "Out of date junk"




(* Each theory stores the names of the theories its translation extends and how
   it changed the state that those theories provide:
    - the list of theories that this theory extends,
    - changes to the CakeML program, if there were any, together with the name
      of the theory that made the previous change to the program,
    - information about types, and
    - certificate theorems and names.
   The state of the translator is recovered by applying these changes in order.
   Theories that did not change the program can be combined freely. *)

local
  val {export,segment_data,set} = ThyDataSexp.new {
    thydataty = "ml_translator",
    merge = fn {old, new} => new,
    load = fn _ => (), other_tds = fn (t,_) => SOME t}
  val extended_thys = ref ([]:string list)
  val last_prog_thy = ref (NONE:string option)
  fun reset_extended () = (extended_thys := []; last_prog_thy := NONE)
  fun set_base () = (set_types_base (); set_v_thms_base ())
  val pack_state = pack_4tuple (pack_list pack_string)
    (pack_option (pack_pair (pack_option pack_string) I)) I I
  val unpack_state = unpack_4tuple (unpack_list unpack_string)
    (unpack_option (unpack_pair (unpack_option unpack_string) I)) I I
  fun export_state () = let
    val prog_data = pack_prog_state () |> Option.map (fn p => (!last_prog_thy,p))
    val p = pack_state (!extended_thys, prog_data, pack_types (), pack_v_thms ())
    val _ = check_uptodate_term p
    in export p end
  fun load_state name data = let
    val (_,prog_data,types,v_thms) = unpack_state data
    val _ = case prog_data of NONE => () | SOME (prev,p) =>
      if prev = !last_prog_thy then
        (unpack_prog_state p; last_prog_thy := SOME name)
      else let
        fun thy_name NONE = "the initial program"
          | thy_name (SOME thy) = "the program of " ^ thy
        in raise ERR "translation_extends"
             ("Cannot combine these translations: " ^ name ^ " extends " ^
              thy_name prev ^ ", but " ^ thy_name (!last_prog_thy) ^
              " was expected. At most one of the extended theories can have a \
              \CakeML program that the others do not extend; use \
              \abs_translation_extends in theories that are to be combined.") end
    val _ = unpack_types types
    val _ = unpack_v_thms v_thms
    in () end
  fun reset_state () =
    (v_thms_reset (); type_reset (); type_mods_reset (); cons_names_reset ();
     reset_extended ())
  fun load_states names = let
    val seen = ref (HOLset.empty String.compare)
    fun load name = if HOLset.member (!seen,name) then () else let
      val _ = (seen := HOLset.add (!seen,name))
      val data = case segment_data {thyname=name} of
                   SOME data => data
                 | NONE => raise ERR "translation_extends"
                             ("No translator data in theory " ^ name)
      val _ = List.app load (#1 (unpack_state data))
      in load_state name data end
    in List.app load names end
  val finalised = ref false
in
  fun finalise_reset () =
    (finalised := false; set_strict_abs_mode false; reset_extended (); set_base ())
  fun finalise_translation () =
    if !finalised then () else let
      val _ = (finalised := true)
      val _ = run_finalise_function ()
      val _ = export_state ()
      in () end
  fun translation_extends_list names = let
    val str = String.concatWith ", " names
    val _ = print ("Loading translation: " ^ str ^ " ... ")
    val _ = set_strict_abs_mode false
    val _ = (reset_state (); load_states names)
            handle e => (reset_state (); raise e)
    val _ = (extended_thys := names)
    val _ = set_base ()
    val _ = print ("done.\n")
    in () end;
  fun translation_extends name = translation_extends_list [name]
  fun abs_translation_extends names =
    (translation_extends_list names; set_strict_abs_mode true)
  val _ = Theory.register_hook(
            "CakeML.ml_translator",
            (fn TheoryDelta.ExportTheory _ => finalise_translation() | _ => ()))

end

(******************************************************************************

  Registering datatypes

******************************************************************************)

fun type_of_cases_const ty = let
  val th = TypeBase.case_def_of ty
    handle HOL_ERR e => raise ERR "type_of_cases_const" (String.concat["For ",Parse.type_to_string ty,"\n",Feedback.format_ERR e])
  val ty = th |> SPEC_ALL |> CONJUNCTS |> hd |> SPEC_ALL
              |> concl |> dest_eq |> fst |> repeat rator |> type_of
  in ty end

fun remove_primes th = let
  fun last s = substring(s,size s-1,1)
  fun delete_last_prime s = if last s = "'" then substring(s,0,size(s)-1) else fail()
  fun foo [] ys i = i
    | foo (x::xs) ys i = let
      val name = (fst o dest_var) x
      val new_name = repeat delete_last_prime name
      in if name = new_name then foo xs (x::ys) i else let
        val new_var = mk_var(new_name,type_of x)
        in foo xs (new_var::ys) ((x |-> new_var) :: i) end end
  val i = foo (free_varsl (concl th :: hyp th)) [] []
  in INST i th end

fun get_nchotomy_of ctxt ty = let (* ensures that good variables names are used *)
  val case_th = TypeBase.nchotomy_of ty
  val ty0 = type_of (hd (SPEC_ALL case_th |> concl |> free_vars))
  val case_th = INST_TYPE (match_type ty0 ty) case_th
  val xs = map rand (find_terms is_eq (concl case_th))
  val x_var = mk_var("x",ty)
  fun mk_lines [] = []
    | mk_lines (x::xs) = let
    val k = length xs + 1
    fun rename [] = []
      | rename (x::xs) = let val n = int_to_string k ^ "_" ^
                                     int_to_string (length xs + 1)
                          in (x,mk_var("x" ^ n, type_of x),
                                mk_var("v" ^ n,v_ty)) end :: rename xs
    val vars = rev (rename (free_vars x))
    val new_x = subst (map (fn (x,y,z) => x |-> y) vars) x
    val tm = list_mk_exists(rev (free_vars new_x), mk_eq(x_var,new_x))
    in tm :: mk_lines xs end
  val goal = mk_forall(x_var,list_mk_disj (rev (mk_lines xs)))
  val lemma = auto_prove ctxt "get_nchotomy_of" (goal,
    STRIP_TAC \\ STRIP_ASSUME_TAC (ISPEC x_var case_th)
    \\ FULL_SIMP_TAC (srw_ss()) [])
  in lemma end

fun find_mutrec_types ty = let (* e.g. input ``:v`` gives [``:exp``,``:v``]  *)
  fun is_pair_ty ty = fst (dest_type ty) = "prod"
  val xs = TypeBase.axiom_of ty |> SPEC_ALL  |> concl |> strip_exists |> #1 |> map (#1 o dest_fun_type o type_of) |> (fn ls => filter (fn ty => intersect ((#2 o dest_type) ty) ls = []) ls)
  in if is_pair_ty ty then [ty] else if length xs = 0 then [ty] else xs end

(*

val type_name = name
val const_name = (repeat rator x |> dest_const |> fst)

*)

(*
  input: ``lookup_cons specific_name env_const = NONE``
  output: |- lookup_cons specific_name env_const = NONE <=> T
      or: |- lookup_cons specific_name env_const = NONE <=> F
  input: ``lookup_cons specific_name env_const = SOME stamp``
  output: |- lookup_cons specific_name env_const = SOME stamp <=> T
      or: |- lookup_cons specific_name env_const = SOME stamp <=> F
*)
val prove_lookup_cons_eq_fail = ref T;
(*
  val tm = !prove_lookup_cons_eq_fail
*)
fun prove_lookup_cons_eq tm =
  let
    (* the later steps are slow and rarely needed *)
    fun until_T_or_F [] tm = ALL_CONV tm
      | until_T_or_F (c::cs) tm =
          if aconv tm T orelse aconv tm F then ALL_CONV tm
          else (c THENC until_T_or_F cs) tm
    val res =
      tm |> QCONV (until_T_or_F
             [REWRITE_CONV [lookup_cons_def], TOP_DEPTH_CONV nsLookup_conv, EVAL,
              SIMP_CONV (srw_ss())
                [optionTheory.OPTION_CHOICE_EQ_NONE,empty_env_def],
              EVAL, nsLookup_conv, EVAL])
    val c = res |> concl |> rand
    val _ = not (null (free_vars tm)) orelse aconv c T orelse aconv c F orelse
              raise ERR "prove_lookup_cons_eq" "prove_lookup_cons_eq failed to reduce to F or T"
  in res end
  handle e => (prove_lookup_cons_eq_fail := tm; print_term tm; raise e);

fun tag_name type_name const_name =
  if (type_name = "LIST_TYPE") andalso (const_name = "NIL") then "nil" else
  if (type_name = "LIST_TYPE") andalso (const_name = "CONS") then "::" else
  let
    val x = clean_lowercase type_name
    val y = clean_lowercase const_name
    fun upper_case_hd s =
      clean_uppercase (implode [hd (explode s)]) ^ implode (tl (explode s))
    val name = if y = "" then upper_case_hd x else upper_case_hd y
    val write_cons_pat =
      write_cons_def |> SPEC_ALL |> concl |> dest_eq |> fst |> rator
    fun is_taken_name name =
      let
        val x =
          lookup_cons_def
          |> SPEC (mk_Short (mlstringSyntax.mk_mlstring name))
          |> SPEC (get_curr_env ()) |> concl |> dest_eq |> fst
        val n = optionSyntax.mk_none(type_of x |> dest_type |> snd |> hd)
        val tm = mk_eq(x,n)
        val lemma = prove_lookup_cons_eq tm
      in aconv (lemma |> concl |> rand) F end
    fun find_unique name n =
      if not (is_taken_name name) then name else let
        val new_name = name ^ "_" ^ int_to_string n
        in if not (is_taken_name new_name) then new_name else
           find_unique name (n+1) end
    in find_unique name 1 end;

fun derive_record_specific_thms ctxt ty = let
  val ty_name = name_of_type ty
  val access_funs =
    TypeBase.accessors_of ty
    |> map (rator o fst o dest_eq o concl o SPEC_ALL)
  val update_funs =
    TypeBase.updates_of ty
    |> map (rator o rator o fst o dest_eq o concl o SPEC_ALL)
  val thy_name = access_funs |> hd |>dest_thy_const |> #Thy
  val tm =
    DB.fetch thy_name (ty_name ^ "_11")
    |> SPEC_ALL |> concl |> dest_eq |> fst |> dest_eq |> fst
  val xs = dest_args tm
  val c = repeat rator tm
  val case_tm =
    DB.fetch thy_name (ty_name ^ "_case_cong")
    |> SPEC_ALL |> UNDISCH_ALL |> concl |> dest_eq |> fst |> repeat rator
  fun prove_accessor_eq (a,x) = let
    val v = mk_var("v",type_of tm)
    val f = foldr (fn (v,tm) => mk_abs(v,tm)) x xs
    val ty1 = case_tm |> type_of |> dest_type |> snd |> el 2
                                 |> dest_type |> snd |> hd
    val i = match_type ty1 (type_of f)
    val rhs = mk_comb(mk_comb(inst i case_tm,v),f)
    val lhs = mk_comb(a,v)
    val goal = mk_forall(v,mk_eq(lhs,rhs))
    val lemma = auto_prove ctxt "prove_accessor_eq" (goal,Cases THEN SRW_TAC [] [])
    in lemma end
  val a_lemmas = map prove_accessor_eq (zip access_funs xs)
  fun prove_updates_eq (a,x) = let
    val v = mk_var("v",type_of tm)
    val (t,ti) = type_of a |> dom_rng
    val ti = dom_rng ti |> #2
    val g = mk_var("g",t)
    val s = match_type (type_of tm) ti
    val tmi = Term.inst s tm
    val xi = Term.inst s x
    val f = foldr mk_abs (subst [xi|->mk_comb(g,x)] tmi) xs
    val ty1 = case_tm |> type_of |> dest_type |> snd |> el 2
                                 |> dest_type |> snd |> hd
    val i = match_type ty1 (type_of f)
    val rhs = mk_comb(mk_comb(inst i case_tm,v),f)
    val lhs = mk_comb(mk_comb(a,g),v)
    val goal = mk_forall(v,mk_forall(g,mk_eq(lhs,rhs)))
    val tac = Cases THEN SRW_TAC [] [DB.fetch thy_name (ty_name ^ "_fn_updates")]
    in auto_prove ctxt "prove_updates_eq" (goal,tac) end
  val b_lemmas = map prove_updates_eq (zip update_funs xs)
  val rtype = type_of tm
  val {Args,Thy,Tyop} = dest_thy_type rtype
  fun new_rtype() = let
    val Args = List.tabulate (length Args,fn _ => gen_tyvar())
    in mk_thy_type{Args=Args,Thy=Thy,Tyop=Tyop} end
  fun foldthis ((fupd,var),(rtype,y)) =
    let
      val (fty,updty) = fupd |> type_of |> dom_rng
      val (r1,r2) = dom_rng updty
      val s = match_type updty (rtype --> new_rtype())
              handle HOL_ERR _ => match_type updty (rtype --> rtype)
      val ifupd = inst s fupd
      val (g1,g2) = dom_rng (type_subst s fty)
      val (x,_) = dest_var var
      val x = mk_var(x,g2)
      val k = combinSyntax.mk_K_1 (x,g1)
    in (type_subst s r2,mk_comb(mk_comb(ifupd,k),y)) end
  val arb = mk_arb (new_rtype())
  val (_,tm2) = foldr foldthis (type_of arb,arb) (zip update_funs xs)
  val s = match_type (type_of tm2) rtype
  val tm2 = inst s tm2
  val goal = mk_eq(tm2,tm)
  val rw_lemma = auto_prove ctxt "rw_lemma" (goal,SRW_TAC []
    [DB.fetch thy_name (ty_name ^ "_component_equality")])
  val rw_lemmas =
    if length(TypeBase.fields_of ty) > 1
    then CONJ (DB.fetch thy_name (ty_name ^ "_fupdcanon")) rw_lemma
    else rw_lemma
  in (a_lemmas @ b_lemmas, [rw_lemmas]) end;

fun rename_bound_vars_rule prefix th = let
  val i = ref 0
  fun next_name orig = let
    val n = (i:= !i+1; prefix ^ int_to_string (!i))
    in if String.isSubstring " " orig then n else n ^ "_" ^ orig ^ "_" end
  fun next_var v = let
    val (name, ty) = dest_var v
    in mk_var(next_name name, ty) end
  fun next_alpha_conv tm = let
    val (v,_) = dest_abs tm
    val _ = not (String.isPrefix prefix (fst (dest_var v))) orelse fail()
    in ALPHA_CONV (next_var v) tm end handle HOL_ERR _ => NO_CONV tm
  in CONV_RULE (DEPTH_CONV next_alpha_conv) th end;

(*
  val ty = ``:'a + 'b``
  val tys = find_mutrec_types ty
  val is_exn_type = false
*)

fun tys_is_pair_type tys =
  (case tys of [ty] => can pairSyntax.dest_prod ty | _ => false)
fun tys_is_list_type tys =
  (case tys of [ty] => listSyntax.is_list_type ty | _ => false)
fun tys_is_unit_type tys =
  (case tys of [ty] => ty = oneSyntax.one_ty | _ => false)
fun tys_is_order_type tys =
  (case tys of [ty] => let val r = dest_thy_type ty in #Thy r = "toto" andalso #Tyop r = "cpn" end | _ => false)
val unit_tyname = mlstringSyntax.mk_mlstring "unit"
val order_tyname = mlstringSyntax.mk_mlstring "order"

fun guess_const_def tm = let
    val stuff = dest_thy_const tm
  in DB.fetch (#Thy stuff) (#Name stuff ^ "_def") end

val mlstring_EQ_CONV = REWR_CONV mlstringTheory.mlstring_11 THENC stringLib.string_EQ_CONV

local
fun mlstr_dest tm = mlstringSyntax.dest_mlstring tm |> explode |> map ord
in
val mlstr_all_distinct_conv = let open permLib comparisonTheory
  in ALL_DISTINCT_CONV (MATCH_MP good_cmp_Less_irrefl_trans mlstringTheory.good_cmp_compare)
    (fn x => fn y => list_compare Int.compare (mlstr_dest x, mlstr_dest y) = LESS)
    EVAL
  end
end
val num_all_distinct_conv = let open permLib comparisonTheory numSyntax
  in ALL_DISTINCT_CONV (MATCH_MP good_cmp_Less_irrefl_trans num_cmp_good)
    (fn x => fn y => int_of_term x < int_of_term y) EVAL
  end

fun get_type_n2typ_onto_thm typ = let
    val n2typ = TypeBase.simpls_of typ |> #rewrs
        |> List.mapPartial (total (fst o dest_eq o hd o strip_conj o concl))
        |> map (fst o strip_comb) |> filter is_const
        |> filter (String.isPrefix "num2" o fst o dest_const) |> hd
    val details = dest_thy_const n2typ
  in DB.fetch (#Thy details) (#Name details ^ "_ONTO") end

fun EqualityType_via_n2typ is_exn_type typ = let
    val TY = get_type_inv typ
    val ONTO_thm = get_type_n2typ_onto_thm typ
    val _ = print "Doing EqualityType proof via ONTO thm:"
    val _ = print_thm ONTO_thm
    val _ = print "\n"
    val eq_thm = if is_exn_type then EqualityType_from_ONTO_Exn
        else EqualityType_from_ONTO
    val thm = MATCH_MP eq_thm ONTO_thm |> ISPEC TY
    val genlist_tm = find_term listSyntax.is_genlist (concl thm)
    val genlist_eq = EVAL genlist_tm
    val stamps = concl genlist_eq |> rhs
      |> listSyntax.dest_list |> fst
      |> map (snd o dest_eq o snd o dest_abs)
      |> map (optionSyntax.dest_some o hd o snd o strip_comb)
    val stamp_list = map (hd o snd o strip_comb) stamps
      |> (fn xs => listSyntax.mk_list (xs, type_of (hd xs)))
    val thm2 = SPEC stamp_list thm
        |> (if is_exn_type then I else SPEC (#2 (dest_TypeStamp (hd stamps))))
        |> CONV_RULE (ONCE_DEPTH_CONV (REWR_CONV genlist_eq))
        |> CONV_RULE (DEPTH_CONV mlstr_all_distinct_conv)
        |> CONV_RULE (DEPTH_CONV num_all_distinct_conv)
  in SIMP_RULE list_ss [FUN_EQ_THM, indexedListsTheory.MAPi_def] thm2 end

fun matching_induction_of typ = let
    val ind = TypeBase.set_induction_of typ
    (* TypeBase's induction for a nested type has a single predicate; the
       callers need one predicate per type, nested instances included.
       operators_of reads the set functions, which the principle returned
       by induction_of may have had rewritten out of it. *)
    val ind = case Lib.total legacyInduction.operators_of ind of
                NONE => ind
              | SOME ops => legacyInduction.mutual_induction ops ind
    val ind_c = concl ind |> strip_forall |> snd |> dest_imp |> snd
    val var_tys = strip_conj ind_c |> map (type_of o fst o dest_forall)
    val matches = mapfilter (fn vty => match_type vty typ) var_tys
  in case matches of
      [] => failwith ("matching_induction_of: " ^ type_to_string typ)
    | _ => INST_TYPE (hd matches) ind
  end

val EqualityType_at = prim_mk_const{Thy="ml_translator",Name="EqualityType_at"}

fun mk_EqualityType_ind ctxt typ = let
    val ind = matching_induction_of typ
    val (ind_p, ind_c) = concl ind |> strip_forall |> snd |> dest_imp
    val proof_tys = strip_conj ind_c |> map (type_of o fst o dest_forall)
    val assum_tys = find_terms is_forall ind_p
        |> map (type_of o fst o dest_forall)
    val ex_assum_tys = subtract assum_tys proof_tys |> mk_set
    val ty_inv_defs = map get_type_inv proof_tys
        |> map (fst o strip_comb)
        |> filter is_const
        |> HOLset.fromList Term.compare |> HOLset.listItems
        |> map guess_const_def
    val ss = list_ss ++ simpLib.type_ssfrag v_ty ++ optionSimps.OPTION_ss
        ++ simpLib.type_ssfrag (pairSyntax.mk_prod (alpha, beta))
        ++ simpLib.type_ssfrag stamp_ty ++ stringSimps.STRING_ss
        ++ BasicProvers.thy_ssfrag "mlstring" ++ simpLib.type_ssfrag mlstringSyntax.mlstring_ty
    fun adj tm = if not (is_Conv tm) then snd (strip_comb tm)
        else dest_Conv tm |> snd |> listSyntax.dest_list |> fst
    fun inst_eq_at x ys = let
        val thm1 = GEN_ALL EqualityType_at_eq_Case_rearranged
            |> ISPECL [x, get_type_inv (type_of x)]
        val thm2 = ASSUME (lhs (concl thm1)) |> REWRITE_RULE [thm1, markerTheory.Case_def]
      in thm2 |> SPECL ys |> DISCH_ALL end
    fun insts [] oths = ALL_TAC
      | insts (x :: xs) oths = mp_tac (inst_eq_at x (map hd oths)) \\ insts xs (map tl oths)
    val fiddle_case_tac = FIRST_X_ASSUM (fn thm => let
        val xs = markerSyntax.dest_Case (concl thm) |> pairSyntax.spine_pair
        val ys = map adj xs
      in insts (hd ys) (tl ys) end)
    (* If each constructor of a type puts a different position k into the
       stamps TypeStamp s tn k of its values, then EqualityType_at_split_ctor
       restricts the comparison to values with the same constructor: the
       proof below then simplifies n instead of n * n cases for a type with
       n constructors. The other types are split into n * n cases. *)
    val inv_clauses = ty_inv_defs
        |> map (map SPEC_ALL o CONJUNCTS o SPEC_ALL) |> flatten
    (* explicit variables: a quotation would read a variable named like a
       constant of the current theory as that constant *)
    val tn_var = mk_var ("tn", numSyntax.num)
    val k_var = mk_var ("k", numSyntax.num)
    val stamp_pat =
      ``Conv (SOME (TypeStamp ^(mk_var ("s", mlstringSyntax.mlstring_ty))
                              ^tn_var ^k_var))
             ^(mk_var ("vs", listSyntax.mk_list_type v_ty))``
    fun split_for ty = let
      val cs = TypeBase.constructors_of ty
               |> map (fn c => inst (match_type
                     (snd (strip_fun (type_of c))) ty) c)
      val case_def = TypeBase.case_def_of ty
      fun stamp_of c = let
        fun is_for cl = same_const c (fst (strip_comb (rand (rator
                          (lhs (concl cl))))))
        val cl = first is_for inv_clauses
        val st = find_term (can (match_term stamp_pat)) (rhs (concl cl))
        val (i, _) = match_term stamp_pat st
        in (subst i tn_var, subst i k_var) end
      val stamps = map stamp_of cs
      val tn = fst (hd stamps)
      val ks = map snd stamps
      val _ = (all (aconv tn o fst) stamps andalso
               all numSyntax.is_numeral ks andalso
               length (op_mk_set aconv ks) = length ks) orelse fail()
      val z = mk_var ("z", ty)
      fun branch (c, k) = let
        val arg_tys = fst (strip_fun (type_of c))
        val args = map (fn (i, t) => mk_var ("a" ^ int_to_string i, t))
                     (zip (upto 1 (length arg_tys)) arg_tys)
        in list_mk_abs (args, k) end
      val pos = mk_abs (z, list_mk_icomb (TypeBase.case_const_of ty,
                             z :: map branch (zip cs ks)))
      val lemma = EqualityType_at_split_ctor |> INST_TYPE [alpha |-> ty]
      val (pre, _) = dest_imp (concl lemma)
      fun var_named s = first (fn v => fst (dest_var v) = s) (free_vars pre)
      val lemma = INST [var_named "TY" |-> get_type_inv ty,
                        var_named "tn" |-> tn, var_named "pos" |-> pos] lemma
      val shape = prove_in ctxt (fst (dest_imp (concl lemma)),
        Cases \\ BETA_TAC \\ REWRITE_TAC [case_def] \\ BETA_TAC
        \\ simp_tac ss (ty_inv_defs @ [PULL_EXISTS]))
      val split = MP lemma shape |> CONV_RULE (DEPTH_CONV BETA_CONV) |> GEN_ALL
      val pos_conv = PURE_REWRITE_CONV [case_def] THENC DEPTH_CONV BETA_CONV
                     THENC reduceLib.NEQ_CONV
      val split_tac =
        REWRITE_TAC [split, case_def] \\ BETA_TAC \\ Cases
        \\ CONV_TAC (STRIP_QUANT_CONV (LAND_CONV pos_conv))
        \\ REWRITE_TAC []
      in (ty, split_tac) end
    val split_tacs = mapfilter split_for proof_tys
    fun split_or_cases_tac (g as (_, w)) =
      case List.find (fn (ty, _) => ty = type_of (rand w)) split_tacs of
        SOME (_, split_tac) => split_tac g
      | NONE => (REWRITE_TAC [EqualityType_at_eq_Case_rearranged] \\ Cases) g
    val gl = map (ml_translatorSyntax.mk_EqualityType o get_type_inv) proof_tys
        |> list_mk_conj
    val assums = map (ml_translatorSyntax.mk_EqualityType o get_type_inv) ex_assum_tys
    val prop = mk_imp (list_mk_conj (T :: assums), gl)
    val thm = prove_in ctxt (prop,
        disch_tac
        \\ REWRITE_TAC [EqualityType_eq_at]
        \\ ho_match_mp_tac ind
        \\ rpt strip_tac
        \\ split_or_cases_tac
        \\ simp_tac ss (ty_inv_defs @ [PULL_EXISTS, types_match_def,
            semanticPrimitivesTheory.ctor_same_type_def,
            semanticPrimitivesTheory.lit_same_type_def,
            semanticPrimitivesTheory.same_type_def, no_closures_def])
        \\ TRY (simp_tac (bool_ss ++ simpLib.type_ssfrag typ) [] \\ NO_TAC)
        \\ rpt (gen_tac ORELSE disch_tac)
        \\ full_simp_tac ss []
        \\ rpt fiddle_case_tac
        \\ full_simp_tac ss [EqualityType_eq_at, markerTheory.Case_def]
        \\ simp_tac (bool_ss ++ simpLib.type_ssfrag typ) []
    )
  in (assums, thm) end
  handle
        (e as HOL_ERR _) => (Raise (wrap_exn "ml_translatorLib" "mk_EqualityType_ind" e))
      | Empty => (Raise (ERR "mk_EqualityType_ind" "Empty raised"));

fun mk_EqualityType_thm ctxt is_exn_type typ = let
    val final_goal = ml_translatorSyntax.mk_EqualityType (get_type_inv typ)
    val _ = print "Attempting proof of: "
    val _ = print_term final_goal
    val (assums, thm) = if can get_type_n2typ_onto_thm typ
          then ([], EqualityType_via_n2typ is_exn_type typ)
          else mk_EqualityType_ind ctxt typ
  in
    prove_in ctxt (list_mk_imp (assums, final_goal),
        rpt strip_tac \\ mp_tac thm \\ asm_simp_tac bool_ss [])
    before print ".. done EqualityType proof.\n"
  end handle Option.Option =>
    (print ".. cannot do EqualityType proof.\n"; TRUTH)
           | HOL_ERR _ =>
    (print ".. cannot do EqualityType proof.\n"; TRUTH)

fun fetch_v_fun_ex extra_tms extra_thms ty = case assoc1 ty extra_tms of
    SOME (_, v_fun) => (v_fun, [])
  | NONE => if is_vartype ty then let
    val s = dest_vartype ty
  in (mk_var ("t_" ^ s ^ "_v", ty --> v_ty), []) end
  else let
    val inv = get_type_inv ty
    val inv_head = fst (strip_comb inv)
    (* this special case solves the issue with HOL_STRING_TYPE *)
    val (_, tys) = if is_const inv then ("s", []) else dest_type ty
    fun last_arg_ty f = strip_fun (type_of f) |> fst |> List.last
    val f_opts = extra_thms @ eq_lemmas_for inv
        |> map (fn t => ((snd o strip_imp o concl) t, t))
        |> mapfilter (apfst ml_translatorSyntax.dest_IsTypeRep)
        |> filter (same_const inv_head o fst o strip_comb o snd o fst)
        |> map (apfst (fst o strip_comb o fst))
        (* different types can have invariants with the same head constant *)
        |> filter (fn (f,_) => can (match_type (last_arg_ty f)) ty)
        |> HOLset.fromList (pair_compare (Term.compare, K EQUAL)) |> HOLset.listItems
    val (f, arg_tys, thms) = case f_opts of
      [] => (DUMMY_TYPE_REP_v, [], [])
    | [(f, th)] => (f, tys , [th])
    | _ => failwith ("fetch_v_fun_ex: multiple options for " ^ type_to_string ty)
    val rec_xs = map (fetch_v_fun_ex extra_tms extra_thms) arg_tys
    val arg_funs = map fst rec_xs
    val m = match_type (last_arg_ty f) ty
  in (list_mk_comb (inst m f, arg_funs), thms @ List.concat (map snd rec_xs)) end

fun mk_v_app extras v = mk_comb (fetch_v_fun_ex extras [] (type_of v) |> fst, v);

val fetch_v_fun = fetch_v_fun_ex [] []

(* define a type->v function from the type's induction rule and type_inv *)
fun define_v_fun ctxt ty = let
    val main_ty = ty
    val ind = matching_induction_of ty
    val args = concl ind |> strip_forall |> snd |> dest_imp |> snd
        |> strip_conj |> map (fst o dest_forall)
    val param_tys = List.rev (type_vars_in_term (concl ind)) |> map (fst o fetch_v_fun)
    val ty_inv_defs = map (get_type_inv o type_of) args
        |> map (fst o strip_comb)
        |> filter is_const
        |> HOLset.fromList Term.compare |> HOLset.listItems
        |> map guess_const_def
    fun name ty = get_type_inv ty |> strip_comb |> fst |> dest_const |> fst
        |> Portable.replace_string {from = "_TYPE", to = "_v"}
    fun is_aux ty = exists (not o is_vartype) (snd (dest_type ty))
    fun aux_name i ty = if is_aux ty then name main_ty ^ "_aux_" ^ Int.toString i
        else name ty
    val ops = mapi (fn i => fn v => list_mk_comb (mk_var (aux_name i (type_of v),
        foldr (fn (h, t) => type_of h --> t) (type_of v --> v_ty) param_tys), param_tys)) args
    val op_tups = map (fn t => (fst (dom_rng (type_of t)), t)) ops
    val cases = concl ind |> strip_forall |> snd |> dest_imp |> fst
        |> strip_conj
        |> map (rand o snd o strip_forall o snd o strip_imp o snd o strip_forall)
    val inv_def_eqs = map (strip_conj o concl) ty_inv_defs |> List.concat
    fun case_eqn t = let
        val (c, xs) = strip_comb t
        val eq = first (can (find_term (same_const c)) o lhs o snd o strip_forall) inv_def_eqs
        val conv = find_term (is_Conv) eq
        val stamp = fst (dest_Conv conv)
      in mk_eq (mk_v_app op_tups t, mk_Conv (stamp,
            listSyntax.mk_list (map (mk_v_app op_tups) xs, v_ty))) end
    val def = map case_eqn cases |> list_mk_conj
    (* Define, not new_recursive_definition: the latter rejects recursion
       through the encoders of nested types. The encoders are the _v
       functions defined here, one per type; each calls the encoders of the
       types nested in it. *)
    val def_thm = Define [ANTIQUOTE def]
    val const_ops = def_thm |> concl |> strip_conj
        |> map (rator o fst o dest_eq o snd o strip_forall)
        |> HOLset.fromList Term.compare |> HOLset.listItems
    val const_op_tups = map (fn t => (fst (dom_rng (type_of t)), t))
        (const_ops @ param_tys)
    fun mk_is_tr ty = mk_IsTypeRep (fst (fetch_v_fun_ex const_op_tups [] ty), get_type_inv ty)
    val arg_tys = map type_of args
    val all_tys = map (find_terms is_var) cases
        |> List.concat |> map type_of
        |> HOLset.fromList Type.compare |> HOLset.listItems
    val other_tys = subtract all_tys arg_tys
    val prop = map (mk_is_tr o type_of) args |> list_mk_conj
    val asms = T :: map mk_is_tr other_tys |> list_mk_conj
    val thm = prove_in ctxt (mk_imp (asms, prop),
        REWRITE_TAC [IsTypeRep_def]
        \\ TRY disch_tac \\ ho_match_mp_tac ind
        \\ asm_simp_tac (list_ss ++ simpLib.type_ssfrag v_ty)
            ([def_thm] @ ty_inv_defs)
    )
  in filter (not o is_aux) (map type_of args)
        |> map (fn ty => mk_imp (asms, mk_is_tr ty))
        |> map (fn gl => prove_in ctxt (gl, disch_tac \\ mp_tac thm \\ asm_simp_tac bool_ss []))
  end

fun define_type_reps ctxt [] = []
  | define_type_reps ctxt (ty :: tys) = let
    val reps = define_type_reps ctxt tys
    val more = case fetch_v_fun_ex [] reps ty of
        (_, []) => define_v_fun ctxt ty
      | _ => []
  in more @ reps end;

fun EqualityType_cc dir tm = let
    val lemmas = map (REWRITE_RULE [AND_IMP_INTRO]) (relevant_eq_lemmas tm)
    val cc = ConseqConv.CONSEQ_REWRITE_CONV (lemmas, [], [])
  in cc dir tm end

fun EqualityType_rule prems ty = let
    val mk = ml_translatorSyntax.mk_EqualityType o get_type_inv
    val goal = if null prems then mk ty
        else mk_imp (list_mk_conj (map mk prems), mk ty)
  in prove (goal,
    ConseqConv.CONSEQ_CONV_TAC EqualityType_cc \\ full_simp_tac bool_ss [])
  end

(* A value binding gets a closed constant only when its type predicate pins the
   value uniquely; otherwise the value may vary with the pointer-equality
   oracle and the constant takes the oracle as an argument. *)
fun unique_value_thm inv_tm x_tm = let
  fun unique_inv inv =
    if same_const (fst (strip_comb inv))
         (prim_mk_const {Thy="ml_translator",Name="VECTOR_TYPE"}) then
      MATCH_MP VECTOR_TYPE_unique (unique_inv (rand inv))
    else MATCH_MP EqualityType_IMP_unique
      (prove (ml_translatorSyntax.mk_EqualityType inv,
         ConseqConv.CONSEQ_CONV_TAC EqualityType_cc
         \\ full_simp_tac bool_ss []))
  in SOME (ISPEC x_tm (unique_inv inv_tm)) end
  handle HOL_ERR _ => NONE

(* remove some known-true preconditions of proven eq-lemmas *)
fun EqualityType_cc_conv ctxt tm = let
    val th = EqualityType_cc ConseqConv.CONSEQ_CONV_STRENGTHEN_direction tm
  in if same_const T (fst (dest_imp (concl th)))
    then prove_in ctxt (mk_eq (tm, T), mp_tac th \\ simp_tac bool_ss [])
    else raise UNCHANGED
  end

fun simp_eq_lemma ctxt th = if not (is_imp (concl th)) then th
  else let
    val conv = Conv.EVERY_CONJ_CONV (TRY_CONV (EqualityType_cc_conv ctxt))
  in CONV_RULE (RATOR_CONV (RAND_CONV conv)) th end

fun define_ref_inv ctxt is_exn_type tys = let
  val is_pair_type = tys_is_pair_type tys
  val is_list_type = tys_is_list_type tys
  val is_unit_type = tys_is_unit_type tys
  val is_order_type = tys_is_order_type tys
  fun smart_full_name_of_type ty =
    if is_unit_type then "unit" else
    if is_order_type then "order" else
      full_name_of_type ty
  fun get_name ty = clean_uppercase (smart_full_name_of_type ty) ^ "_TYPE"
  val names = map get_name tys
  val name = hd names
  fun list_mk_type [] ret_ty = ret_ty
    | list_mk_type (x::xs) ret_ty = mk_type("fun",[type_of x,list_mk_type xs ret_ty])
  val cases_thms = map (SPEC_ALL o get_nchotomy_of ctxt) tys |> LIST_CONJ
                   |> rename_bound_vars_rule "x_" |> CONJUNCTS
  val all = zip names (zip tys cases_thms) |> map (fn (x,(y,z)) => (x,y,z))
  val cons_tags = let
    fun entries (_,ty,case_th) =
      map (fn x => let
             val c = repeat rator x |> dest_const |> fst
             val tag = if is_exn_type andalso is_primitive_exception c
                       then c else tag_name name c
             in (c,tag,smart_full_name_of_type ty) end)
          (map rand (find_terms is_eq (concl case_th)))
    val tags = List.concat (map entries all)
    fun check [] = ()
      | check ((c,tag,ty_name)::rest) =
          (case List.find (fn (_,t,_) => t = tag) rest of
             NONE => ()
           | SOME (c2,_,ty_name2) =>
               failwith ("name mangling maps the constructors " ^ c ^
                         " (of type " ^ ty_name ^ ") and " ^ c2 ^
                         " (of type " ^ ty_name2 ^
                         ") to the same ML constructor name " ^ tag ^
                         "; rename one of them");
           check rest)
    in check tags; map (fn (c,tag,_) => (c,tag)) tags end
  val tmp_v_var = genvar v_ty
  val real_v_var = mk_var("v",v_ty)
  fun mk_lhs (name,ty,case_th) = let
    (* find_terms visits constructors in reverse definition order. *)
    val xs = rev (map rand (find_terms is_eq (concl case_th)))
    val ty = type_of (hd (SPEC_ALL case_th |> concl |> free_vars))
    val vars = List.rev (type_vars ty)
    val ss = map get_type_inv vars
    val input = mk_var("input",ty)
    val ml_ty_name = smart_full_name_of_type ty
    val def_name = mk_var(name,list_mk_type (ss @ [input]) (v_ty --> bool))
    val lhs = foldl (fn (x,y) => mk_comb(y,x)) def_name (ss @ [input,tmp_v_var])
    in (ml_ty_name,xs,ty,lhs,input) end
  val ys = map mk_lhs all
  fun reg_type (_,_,ty,lhs,_) = new_type_inv ty (rator (rator lhs));
  val _ = map reg_type ys
  val opt_extra_rw = let
    val OPTION_TYPE = get_type_inv (type_of (optionSyntax.mk_none alpha)) |> rator
    val goal = get_term "OPTION_TYPE_SIMP" |> ASSUME |> ISPEC OPTION_TYPE |> concl
    val OPTION_TYPE_SIMP = auto_prove ctxt "OPTION_TYPE_SIMP" (goal,
      Cases \\ fs [CONTAINER_def,FUN_EQ_THM] \\ EVAL_TAC \\ simp [])
      |> Q.SPECL [`x`] |> SIMP_RULE std_ss [] |> GSYM
    in [OPTION_TYPE_SIMP] end handle HOL_ERR _ => []
  val rw_lemmas = LIST_CONJ ([LIST_TYPE_SIMP,PAIR_TYPE_SIMP] @ opt_extra_rw)
  val stamp = if is_exn_type then get_next_exn_stamp (get_ml_prog_state ())
                             else get_next_type_stamp (get_ml_prog_state ())
  fun get_def_tm () = let
    fun mk_lines ml_ty_name lhs ty [] input stamp pos = []
      | mk_lines ml_ty_name lhs ty (x::xs) input stamp pos = let
      val k = length xs + 1
      val cons_name = (repeat rator x |> dest_const |> fst)
      val tag = Lib.assoc cons_name cons_tags
      fun rename [] = []
        | rename (x::xs) = let val n = int_to_string k ^ "_" ^
                                       int_to_string (length xs + 1)
                           in (x,mk_var("v" ^ n,v_ty)) end :: rename xs
      val vars = rev (rename (free_vars x))
      val ty_list = mk_type("list",[ty])
      val list_ty = (ty --> v_ty --> bool) --> listSyntax.mk_list_type(ty) --> v_ty --> bool
      fun find_inv tm =
          (mk_comb(get_type_inv (type_of tm),tm))
      val ys = map (fn (y,z) => mk_comb(find_inv y,z)) vars
      val tm = if List.null ys then T else list_mk_conj ys
      val str = mlstringSyntax.mk_mlstring tag
      val str_ty_name = mlstringSyntax.mk_mlstring
            (if is_exn_type then tag else ml_ty_name)
      val vs = listSyntax.mk_list(map (fn (_,z) => z) vars,v_ty)
      fun attach_name tag tm = let
        val (x,y) = dest_comb tm
        in mk_comb(x,combinSyntax.mk_K(y,mlstringSyntax.mk_mlstring tag)) end
      val tag_tm = if is_exn_type then
                     (if is_primitive_exception tag then
                        let
                          val (arity,value) = get_primitive_exception tag
                        in if length vars = arity
                           then rand value |> attach_name tag |> optionSyntax.mk_some
                           else failwith ("Incorrect arity for primitive exn: " ^ tag)
                        end
                      else
                        semanticPrimitivesSyntax.mk_ExnStamp (numSyntax.term_of_int stamp)
                          |> attach_name tag |> optionSyntax.mk_some)
                   else
                     semanticPrimitivesSyntax.mk_TypeStamp
                       (str,numSyntax.term_of_int stamp,numSyntax.term_of_int pos)
                       |> optionSyntax.mk_some
      val tm = mk_conj(mk_eq(tmp_v_var,
                             mk_Conv(tag_tm, vs)),tm)
      val tm = list_mk_exists (map (fn (_,z) => z) vars, tm)
      val tm = subst [input |-> x] (mk_eq(lhs,tm))
      (* val vs = filter (fn x => x <> def_name) (free_vars tm) *)
      val ws = free_vars x
      in tm :: mk_lines ml_ty_name lhs ty xs input
                 (if is_exn_type andalso not (is_primitive_exception tag)
                  then stamp+1 else stamp) (pos+1) end
(*
val (ml_ty_name,x::xs,ty,lhs,input) = hd ys
*)
    fun mk_all_lines [] stamp = []
      | mk_all_lines ((ml_ty_name,xs,ty,lhs,input)::ys) stamp =
          mk_lines ml_ty_name lhs ty xs input stamp 0 @
          mk_all_lines ys (if is_exn_type then stamp+length xs else stamp+1)
    val zs = mk_all_lines ys stamp
    val def_tm = list_mk_conj zs
    val def_tm = QCONV (REWRITE_CONV [rw_lemmas]) def_tm |> concl |> rand
    in def_tm end
  val size_def = snd (TypeBase.size_of (hd tys))
  fun right_list_dest f tm =
    let val (x,y) = f tm
    in (right_list_dest f y) @ [x] end handle HOL_ERR _ => [tm]
  fun build_measure [] = fail()
    | build_measure [ty] = let
        val x = fst (TypeBase.size_of ty)
        (* Check the number of fcp vars -- not sure if this works for more than one *)
        val count_fcp = (length o (filter fcpSyntax.is_numeric_type) o snd o dest_type) ty
        val xs = tl (tl (right_list_dest dest_fun_type (type_of x)))
        val s = (x |> dest_const |> fst)
        val s1 = foldr (fn (_,s) => s ^ " (K 0)") s xs
        val s2 = foldr (fn (_,s) => s ^ " o SND") " o FST" (List.drop (xs,count_fcp))
        in s1 ^ s2  end
    | build_measure (t1::t2::ts) = let
        val s1 = build_measure [t1]
        val s2 = build_measure (t2::ts)
        in "\\x. sum_CASE x ("^s1^") ("^s2^")" end
  val MEM_pat = MEM |> CONJUNCT2 |> SPEC_ALL |> concl |> rand |> rand
  val tac =
    (WF_REL_TAC [QUOTE ("measure (" ^ build_measure tys ^ ")")]
     \\ REPEAT STRIP_TAC
     (*TODO: \\ IMP_RES_TAC v_size_lemmas*)
     \\ TRY DECIDE_TAC
     \\ TRY (PAT_X_ASSUM MEM_pat (fn th =>
              ASSUME_TAC th THEN Induct_on [ANTIQUOTE (rand (rand (concl th)))]))
     \\ FULL_SIMP_TAC std_ss [MEM,FORALL_PROD,size_def] \\ REPEAT STRIP_TAC
     \\ FULL_SIMP_TAC std_ss [] \\ RES_TAC \\ DECIDE_TAC)
(*
  Define [ANTIQUOTE def_tm]
*)
  val inv_def = if is_list_type then LIST_TYPE_def else
                if is_pair_type then PAIR_TYPE_def else
                if is_unit_type then UNIT_TYPE_def else
                 (tDefine name [ANTIQUOTE (get_def_tm ())] tac (*handle HOL_ERR _ =>
                  let
                    val d = Defn.mk_defn name (get_def_tm ())
                    val (def,ind) = Defn.tprove(d,tac)
                  in
                    def
                  end *))
  val clean_rule = CONV_RULE (DEPTH_CONV (fn tm =>
                   if not (is_abs tm) then NO_CONV tm else
                   if fst (dest_abs tm) ~~ tmp_v_var then ALPHA_CONV real_v_var tm
                   else NO_CONV tm))
  val inv_def = inv_def |> clean_rule
  val inv_def = CONV_RULE (DEPTH_CONV ETA_CONV) inv_def
  val inv_def = REWRITE_RULE [GSYM rw_lemmas] inv_def
  val _ = if is_list_type then inv_def else
          if is_pair_type then inv_def else
          if is_unit_type then inv_def else
            allowing_rebind save_thm(name ^ "_def[compute]",inv_def |> REWRITE_RULE [K_THM])
  val ind = fetch "-" (name ^ "_ind") |> clean_rule
            handle HOL_ERR _ => TypeBase.induction_of (hd tys) |> clean_rule
(*
  val inv_def = tDefine name [ANTIQUOTE def_tm] ALL_TAC
*)
  fun has_arg_with_type ty line =
    ((line |> SPEC_ALL |> concl |> dest_eq |> fst |> rator |> rand |> type_of) = ty)
  val inv_defs = map (fn ty => (ty,LIST_CONJ (filter (has_arg_with_type ty)
                                     (CONJUNCTS inv_def)))) tys
  (* register the new type invariants *)
  fun sub lhs th = subst [(lhs |> repeat rator) |->
    (th |> SPEC_ALL |> CONJUNCTS |> hd |> SPEC_ALL
        |> concl |> dest_eq |> fst |> repeat rator)] lhs
  val ys2 = map (fn ((_,th),(ml_ty_name,xs,ty,lhs,input)) =>
                   (ml_ty_name,xs,ty,sub lhs th,input)) (zip inv_defs ys)
  val _ = map reg_type ys2
  (* equality type and type rep *)
  val eq_lemmas = (map (fn ty => (ty, mk_EqualityType_thm ctxt is_exn_type ty
        |> simp_eq_lemma ctxt)) tys)
  val res = map (fn ((th,inv_def),(_,eq_lemma)) => (th,inv_def,eq_lemma))
                (zip inv_defs eq_lemmas)
  val type_rep_lemmas = filter (not o same_const T o concl o snd) eq_lemmas
      |> map fst |> define_type_reps ctxt |> map (simp_eq_lemma ctxt)
  in (name,res,type_rep_lemmas) end
  handle (e as HOL_ERR _) => raise (wrap_exn "ml_translatorLib" "define_ref_inv" e);

val (FILTER_ASSUM_TAC : (term -> bool) -> tactic) = let
  fun sing f [x] = f x
    | sing f _ = raise ERR "sing" "Bind Error"
  fun add_assum (x,th) = UNDISCH (DISCH x th)
  fun f p (asl,w) _ =
    ([(filter p asl,w)], sing (fn th =>
           (foldr add_assum th (filter (not o p) asl))))
  in f end;


fun avoid_v_subst ty = let
  val tyargs = (ty::find_mutrec_types ty) |> map (List.rev o type_vars) |> List.concat |> map dest_vartype
  fun prime_v v =
    if exists (curry op = v) tyargs then
      prime_v (v^"w")
    else
      v
  in
    if exists (curry op = "'v") tyargs then
      [mk_vartype "'v" |-> mk_vartype(prime_v "'w")]
    else
      []
  end;

fun derive_thms_for_type ctxt is_exn_type ty = let

  val start = start_timing "derive_thms_for_type"
  val tsubst = avoid_v_subst ty;
  val ty = type_subst tsubst ty;
  val (_,tyargs) = dest_type ty
  val (ty_pre,ret_ty_pre) = dest_fun_type (type_subst tsubst (type_of_cases_const ty))
  val (_,gen_tyargs) = dest_type ty_pre
  fun inst_fcp_types_rec (x::xs) (y::ys) ty =
    if is_vartype y andalso fcpSyntax.is_numeric_type x andalso fcpSyntax.dest_int_numeric_type x > 1
    then
      type_subst [y|->x] (inst_fcp_types_rec xs ys ty)
    else
      inst_fcp_types_rec xs ys ty
  |   inst_fcp_types_rec _ _ ty = ty
  (* Do not generalize fcp types *)
  val inst_fcp_types = inst_fcp_types_rec tyargs gen_tyargs
  val ty = inst_fcp_types ty_pre
  val ret_ty = inst_fcp_types ret_ty_pre
  val is_record = 0 < length(TypeBase.fields_of ty)
  val tys_pre = find_mutrec_types ty |> map (type_subst tsubst)
  val tys = map inst_fcp_types tys_pre
  val is_pair_type = tys_is_pair_type tys
  val is_list_type = tys_is_list_type tys
  val is_unit_type = tys_is_unit_type tys
  val is_order_type = tys_is_order_type tys
  val _ = map (fn ty => print ("Adding type " ^ type_to_string ty ^ "\n")) tys
  (* look up case theorems *)
  val case_thms = map (fn ty => (ty, get_nchotomy_of ctxt ty)) tys
  (* define coupling invariant for data refinement and prove EqualityType lemmas *)
  val (name,inv_defs,tr_lemmas) = define_ref_inv ctxt is_exn_type tys
  fun list_mk_type [] ret_ty = ret_ty
    | list_mk_type (x::xs) ret_ty = mk_type("fun",[type_of x,list_mk_type xs ret_ty])
  (* define a CakeML datatype declaration *)
  val (dtype,dtype_list) =
    if name = "UNIT_TYPE" then
      (Dtabbrev (mlstringSyntax.mk_mlstring "unit")
         (mk_Attup(listSyntax.mk_list([],astSyntax.ast_t_ty))),
       listSyntax.mk_nil(alpha)) else
    if name = "PAIR_TYPE" then (Dtype [],listSyntax.mk_nil(alpha)) else let
(*
val th = inv_defs |> map #2 |> hd
*)
    fun extract_dtype_part th = let
      val xs = CONJUNCTS th |> map (dest_eq o concl o SPEC_ALL)
      val ys = xs |>  map (fn (x,y) => (x |> rator |> rand,
                                        y |> list_dest dest_exists |> last
                                          |> list_dest dest_conj |> hd
                                          |> rand |> rator |> rand |> rand))
      (* TODO: assumes single level module only *)
      val tyname =
        if is_order_type then order_tyname else
        if is_unit_type then unit_tyname else
          ys |> hd |> fst |> type_of |> type2t |> rand
             |> repeat (snd o dest_Long) |> rand
      val ys = map (fn (x,y) => (if is_exn_type then y |> rand  |> rand
                                 else #1 (dest_TypeStamp y),
                                 x |> dest_args |> map (type2t o type_of))) ys
      fun mk_line (x,y) = pairSyntax.mk_pair(x,
                           listSyntax.mk_list(y,astSyntax.ast_t_ty))
      val lines = listSyntax.mk_list(map mk_line ys,
                                     pairSyntax.mk_prod(mlstringSyntax.mlstring_ty,
                                                        listSyntax.mk_list_type(astSyntax.ast_t_ty)))
      fun string_tl s = s |> explode |> tl |> implode
      val ts = th |> concl |> list_dest dest_conj |> hd
                  |> list_dest dest_forall |> last |> dest_eq |> fst
                  |> rator |> rand |> type_of |> dest_type |> snd
                  |> filter (not o fcpSyntax.is_numeric_type)
                  |> map (mlstringSyntax.mk_mlstring o (* string_tl o *) dest_vartype)
      val ts_tm = listSyntax.mk_list(ts,mlstringSyntax.mlstring_ty)
      val dtype = pairSyntax.list_mk_pair[ts_tm,tyname,lines]
      in dtype end
    val dtype_parts = inv_defs |> map #2 |> map extract_dtype_part
    val dtype_list = listSyntax.mk_list(dtype_parts,type_of (hd dtype_parts))
    in (astSyntax.mk_Dtype (no_locs,dtype_list),dtype_list) end
  fun is_prim_Dexn tm =
    is_primitive_exception (tm |> rator |> rand |> mlstringSyntax.dest_mlstring)
  val dexn_list = if not is_exn_type then []
                  else dtype |> rand |> rator |> rand |> rand |> rand
                             |> listSyntax.dest_list |> fst
                             |> map pairSyntax.dest_pair
                             |> map (fn (x,y) => astSyntax.mk_Dexn (no_locs,x,y))
                             |> filter (not o is_prim_Dexn)
  (* cons assumption *)
  fun mk_assum tm =
    if not is_exn_type then let
      val x = find_term is_TypeStamp (rhs tm)
      val (n,_,_) = dest_TypeStamp x
      val l = tm |> dest_eq |> fst |> rator |> rand |> list_dest dest_comb
                 |> tl |> length |> numSyntax.term_of_int
      val ctor = tm |> dest_eq |> fst |> rator |> rand |> repeat rator
      val cv = mk_var (enter_cons_name (ctor, n), ml_str_id_ty)
      in mk_eq(mk_lookup_cons(cv, env_tm),
               optionSyntax.mk_some(mk_pair(l,x))) end
    else let
      val x = find_term is_ExnStamp tm
      val n = dest_ExnStamp x
      val l = tm |> dest_eq |> fst |> rator |> rand |> list_dest dest_comb
                 |> tl |> length |> numSyntax.term_of_int
      val ctor = tm |> dest_eq |> fst |> rator |> rand |> repeat rator
      val cv = mk_var (enter_cons_name (ctor, rand n), ml_str_id_ty)
      in mk_eq(mk_lookup_cons(cv, env_tm),
               optionSyntax.mk_some(mk_pair(l,mk_ExnStamp (rand (rator n))))) end
  handle (e as HOL_ERR _) => raise (wrap_exn "ml_translatorLib" "mk_assum" e)

  val type_assum = if name = "PAIR_TYPE" orelse name = "UNIT_TYPE" then T
      else inv_defs |> map (fn (_,x,_) => CONJUNCTS x) |> Lib.flatten
               |> map (concl o SPEC_ALL)
               |> map mk_assum |> list_mk_conj
(*
  val ((ty,case_th),(_,inv_def,eq_lemma)) = hd (zip case_thms inv_defs)
  val inv_lhs = inv_def |> SPEC_ALL |> CONJUNCTS |> hd |> SPEC_ALL
                        |> concl |> dest_eq |> fst
  val x = inv_lhs |> rator |> rand
  val input = mk_var("input",type_of x)
  val inv_lhs = subst [x|->input] inv_lhs
*)
  (* prove lemma for case_of *)
  fun prove_case_of_lemma (ty,case_th,inv_lhs,inv_def) = let
    val start = start_timing ("prove_case_of_lemma for "
        ^ Parse.type_to_string ty)
    val cases_th = TypeBase.case_def_of ty |> INST_TYPE tsubst
    val (x1,x2) = cases_th |> CONJUNCTS |> hd |> concl |> repeat (snd o dest_forall)
                           |> dest_eq
    val case_const = x1 |> repeat rator
    val ty1 = case_const |> type_of |> domain
    val ty2 = x2 |> type_of
    val cases_th = INST_TYPE [ty2 |-> mk_vartype "'return_type"] cases_th
                   |> INST_TYPE (match_type ty1 ty)
    fun replace_match_exp f tm = let
      val (x,y) = dest_comb tm
      in if is_const x then mk_comb(x,f y) else mk_comb(replace_match_exp f x,y) end
    val cases_tm =
      cases_th |> CONJUNCTS |> hd |> concl |> repeat (snd o dest_forall)
               |> dest_eq |> fst |> replace_match_exp (fn tm => mk_arb (type_of tm))
    fun rename [] = []
      | rename (x::xs) = let val k = "f" ^ int_to_string (length xs + 1)
                         in (x,mk_var(k,type_of x)) :: rename xs end
    val vs = rev (rename (free_vars cases_tm))
    val cases_tm = subst (map (fn (x,y) => x |-> y) vs) cases_tm
    val exp = cases_tm |> replace_match_exp (fn tm => mk_var ("x",type_of tm))
    val input_var = filter (fn x => not (tmem x (free_vars cases_tm))) (free_vars exp) |> hd
    val ret_ty = type_of exp
    val xs = rev (map rand (find_terms is_eq (concl case_th)))
    fun add_nums [] = []
      | add_nums (x::xs) = (x,length xs+1) :: add_nums xs
    val ys = rev (add_nums (rev (zip (map snd vs) xs)))
    fun str_tl s = implode (tl (explode s))
    fun list_app x [] = x
      | list_app x (y::ys) = list_app (mk_comb(x,y)) ys
    val start_mk_vars = start_timing "mk_vars"
    fun mk_vars ((f,tm),n) = let
      val xs = rev (free_vars tm)
      val fxs = list_app f xs
      val pxs = list_app (mk_var("b" ^ int_to_string n,list_mk_type xs bool)) xs
      val xs = map (fn x => let val s = str_tl (fst (dest_var x)) in
                            (x,mk_var("n" ^ s,mlstringSyntax.mlstring_ty),
                               mk_var("v" ^ s,v_ty)) end) xs
      val exp = mk_var("exp" ^ int_to_string n, astSyntax.exp_ty)
      in (n,f,fxs,pxs,tm,exp,xs) end
    val ts = map mk_vars ys
    val _ = end_timing start_mk_vars
    (* patterns *)
(*
val (n,f,fxs,pxs,tm,exp,xs) = el 1 ts
*)
    val Mat_cases = Mat_cases_def |> SPEC_ALL |> concl |> rand
                    |> dest_eq |> fst |> repeat rator
    val patterns =
      if name = "PAIR_TYPE" orelse name = "UNIT_TYPE" then let
        val (n,f,fxs,pxs,tm,exp,xs) = hd ts
        val (inl,x) = Mat_cases_def |> SPEC_ALL |> concl |> dest_conj |> fst
                                    |> rator |> rand |> rand |> dest_comb
        val vars = listSyntax.mk_list(map (fn (x,n,v) => n) xs,mlstringSyntax.mlstring_ty)
        in mk_comb(Mat_cases,mk_comb(inl,mk_pair(vars,exp))) end
      else (* not pair or unit *) let
        val stamps = type_assum |> list_dest dest_conj |> map dest_eq
        fun get_stamp str =
          snd (first (fn (tm,_) => can (find_term (aconv str)) tm) stamps)
          |> rand |> rand
        val patterns = map (fn (n,f,fxs,pxs,tm,exp,xs) => let
          (*
          val cons_name = (repeat rator tm |> dest_const |> fst)
          val str = if is_exn_type andalso is_primitive_exception cons_name
                    then cons_name
                    else tag_name name cons_name
          val str = stringSyntax.fromMLstring str
          *)
          val cons_name = repeat rator tm
          val kv = mk_var (mk_cons_name cons_name, ml_str_id_ty)
          val vars = listSyntax.mk_list(map (fn (x,n,v) => n) xs,mlstringSyntax.mlstring_ty)
          in list_mk_pair([kv,vars,exp,get_stamp kv]) end) ts
        val (inr,x) = Mat_cases_def |> SPEC_ALL |> concl |> rand
                                    |> rator |> rand |> rand |> dest_comb
        val xty = type_of x |> dest_type |> snd |> hd
        in mk_comb(Mat_cases,mk_comb(inr,listSyntax.mk_list(patterns,xty))) end
    val ret_inv = get_type_inv ret_ty
    val exp_var = mk_var("exp", astSyntax.exp_ty)
    val result = mk_Eval(env_tm,
                         astSyntax.mk_Mat(exp_var, patterns),
                         mk_comb(ret_inv,exp))
    (* assums *)
    val vs = map (fn (n,f,fxs,pxs,tm,exp,xs) => map (fn (x,_,_) => x) xs) ts |> flatten
    val b0 = mk_var("b0",bool)
    val tm = b0::map (fn (n,f,fxs,pxs,tm,exp,xs) => mk_imp(mk_CONTAINER(mk_eq(input_var,tm)),pxs)) ts
             |> list_mk_conj
    val tm = list_mk_forall(vs,tm)
    val result = mk_imp(mk_TAG (oneSyntax.one_tm, tm),result)
    (* tags *)
    fun find_inv tm =
      if type_of tm = ty then (mk_comb(rator (rator inv_lhs),tm)) else
        (mk_comb(get_type_inv (type_of tm),tm))
    fun mk_hyp (n,f,fxs,pxs,tm,exp,xs) = let
      val env = foldr (fn ((x,n,v),y) => mk_write(n,v,y)) env_tm (rev xs)
      val tm = map (fn (x,n,v) => mk_comb(find_inv x,v)) xs @ [pxs]
      val tm = if List.null tm then T else list_mk_conj tm
      val tm = mk_imp(tm,mk_Eval (env, exp, mk_comb(ret_inv,fxs)))
      val vs = map (fn (x,_,_) => x) xs @ map (fn (_,_,v) => v) xs
      val tm = list_mk_forall(vs,tm)
      val n = numSyntax.term_of_int n
      val tm = mk_TAG(n,tm)
      in tm end;
    (* all_distincts *)
    fun mk_alld (n,f,fxs,pxs,tm,exp,xs) = let
      val tt = listSyntax.mk_list(map (fn (_,x,_) => x) xs,mlstringSyntax.mlstring_ty)
      val tt = listSyntax.mk_all_distinct tt
      in tt end
    val tt = list_mk_conj(map mk_alld ts) handle HOL_ERR _ => T
    (* goal *)
    val hyps = map mk_hyp ts
    val x = mk_comb(rator (rator inv_lhs),input_var)
    val ev = mk_Eval(env_tm,exp_var,x)
    val hyp0 = mk_TAG(numSyntax.zero_tm, mk_imp(b0, ev))
    val hyps = list_mk_conj(hyp0::hyps)
    val goal = mk_imp(type_assum,mk_imp(tt,mk_imp(hyps,result)))
    val Mat_lemma = ISPEC (rator x) IMP_Eval_Mat_cases |> SPEC input_var
    val is_simple_case = name = "PAIR_TYPE" orelse name = "UNIT_TYPE"
    (* In each case, the value has the stamp of one of the patterns: pick
       that pattern as the witness instead of letting the simplifier compare
       the stamp with the stamp of every pattern. *)
    fun pick_pattern_tac (g as (asl, w)) = let
      val (_, ps) = listSyntax.dest_mem (find_term listSyntax.is_mem w)
      val v = w |> strip_exists |> snd |> strip_conj |> hd |> lhs
      val v_eq = first (fn c => is_eq c andalso aconv (lhs c) v) asl
      val st = v_eq |> rhs |> rator |> rand |> rand
      val vals = v_eq |> rhs |> rand
      val p = first (fn p => aconv (last (pairSyntax.strip_pair p)) st)
                (fst (listSyntax.dest_list ps))
      val (name, vars, exp) = case pairSyntax.strip_pair p of
          [a, b, c, _] => (a, b, c) | _ => fail ()
      in (PAT_X_ASSUM v_eq SUBST_ALL_TAC
          \\ MAP_EVERY EXISTS_TAC [name, vals, st, vars, exp]
          \\ REWRITE_TAC [MEM]) g end
    (* The assumption about the cases is !xs. b0 /\ (C x = C1 xs ==> b1 xs)
       /\ ... for the value C x at hand: instantiate the conjunct for C
       instead of letting the simplifier decide C x = Ci xs for each i. *)
    fun case_hyp_tac (g as (asl, w)) = let
      fun from th = let
        fun try1 c =
          if aconv (concl c) w then c else let
            val (l, r) = dest_eq (fst (dest_imp (concl c)))
            val (s, _) = match_term r l
            val c' = MP (INST s c) (REFL l)
            in if aconv (concl c') w then c' else fail () end
        in tryfind try1 (CONJUNCTS (SPEC_ALL th)) end
      in FIRST_ASSUM (fn th => ACCEPT_TAC (from th)) g end
(*
  set_goal([],goal)
*)
    val case_lemma = auto_prove ctxt "case-of-proof" (goal,
      rpt strip_tac
      \\ match_mp_tac Mat_lemma
      \\ conj_tac THEN1
       (pop_assum mp_tac
        \\ PAT_X_ASSUM hyp0 mp_tac
        \\ rpt (pop_assum kall_tac)
        \\ simp_tac std_ss [TAG_def])
      \\ rewrite_tac [sumTheory.sum_case_def]
      \\ CONV_TAC (DEPTH_CONV BETA_CONV)
      \\ rewrite_tac [pair_case_def]
      \\ CONV_TAC (DEPTH_CONV BETA_CONV)
      \\ (if is_simple_case then all_tac else (conj_tac THEN1 EVAL_TAC))
      \\ conj_tac THEN1
       (asm_simp_tac std_ss [good_cons_env_def,EVERY_DEF,LENGTH,
          HD,LET_THM,pat_bindings_def,MAP]
        \\ once_rewrite_tac [GSYM ALL_DISTINCT_REVERSE]
        \\ asm_simp_tac std_ss [REVERSE_DEF,APPEND] \\ EVAL_TAC)
      \\ Cases_on `^input_var` \\ rewrite_tac [inv_def]
      \\ TRY (gen_tac \\ disch_then strip_assume_tac \\ pick_pattern_tac)
      \\ simp_tac std_ss [mlstringTheory.mlstring_11,v_11,MEM,stamp_11,CONS_11,ZIP,write_list_def,
           stringTheory.CHR_11,LENGTH,NOT_NIL_CONS,NOT_CONS_NIL,PULL_EXISTS]
      \\ simp_tac (srw_ss()) [cases_th]
      \\ rpt (pop_assum mp_tac) \\ rewrite_tac [TAG_def,CONTAINER_def]
      \\ rpt strip_tac
      \\ first_x_assum match_mp_tac
      (* the Eval assumptions of the other cases are not needed, and fs
         would simplify each of them in each case *)
      \\ POP_ASSUM_LIST (MAP_EVERY ASSUME_TAC o rev o
                         filter (not o can (find_term is_Eval) o concl))
      \\ rpt conj_tac
      \\ (FIRST_ASSUM ACCEPT_TAC ORELSE case_hyp_tac ORELSE fs []))
    val case_lemma = case_lemma |> PURE_REWRITE_RULE [TAG_def,Mat_cases_def,MAP]
                       |> CONV_RULE (DEPTH_CONV (PairRules.PBETA_CONV))
                       (* Pair beta-reduction exposes MAP Pvar on concrete lists. *)
                       |> PURE_REWRITE_RULE [MAP]
    val _ = end_timing start
    in (case_lemma,ts) end
    handle (e as HOL_ERR _) => raise (wrap_exn "ml_translatorLib" "prove_case_of_lemma" e);
(*
val (n,f,fxs,pxs,tm,exp,xs) = hd ts
val (n,f,fxs,pxs,tm,exp,xs) = el 2 ts
*)
  (* prove lemmas for constructors *)

  val ps_ty = Eval_Con_NONE |> SPEC_ALL
                            |> concl |> rand |> rator |> rand |> rand
                            |> rand |> type_of |> dest_type |> snd |> hd
  fun derive_cons ty inv_lhs inv_def (n,f,fxs,pxs,tm,exp,xs) = let
    val pat = tm
    fun str_tl s = implode (tl (explode s))
    val exps = map (fn (x,_,_) => (x,mk_var("exp" ^ str_tl (fst (dest_var x)), astSyntax.exp_ty))) xs
    val tag =
      if is_pair tm then
        "prod"
      else if oneSyntax.is_one tm then
        "()"
      else
        inv_def
        |> CONJUNCTS |> map (concl o SPEC_ALL)
        |> first (can (match_term tm) o rand o rator o fst o dest_eq)
        |> dest_eq |> fst |> rator |> rand |> repeat rator
        |> mk_cons_name
    val str =
      (tag |> lookup_cons_name |> fst
       handle HOL_ERR _ => stringLib.fromMLstring tag)
    val exps_tm = listSyntax.mk_list(map snd exps,astSyntax.exp_ty)
    val inv = inv_lhs |> rator |> rator
    val cv = mk_var (tag, ml_str_id_ty)
    val the_tag_name =
      if name = "PAIR_TYPE" then
        optionSyntax.mk_none(astSyntax.ml_str_id_ty)
      else if name = "UNIT_TYPE" then
        optionSyntax.mk_none(astSyntax.ml_str_id_ty)
      else
        optionSyntax.mk_some(cv)
      (* else optionSyntax.mk_some(full_id str) *)
    fun find_inv tm =
      if type_of tm = ty then (mk_comb(rator (rator inv_lhs),tm)) else
        (mk_comb(get_type_inv (type_of tm),tm))
    val ps = listSyntax.mk_list(
               map (fn (x,exp) => mk_pair(find_inv x, exp)) exps,ps_ty)
    val result = mk_Eval(env_tm,
                         astSyntax.mk_Con(the_tag_name, exps_tm),
                         mk_comb(inv,tm))
    val tms = map (fn (x,exp) => mk_Eval(env_tm,
                                         exp,
                                         find_inv x)) exps
    val tm = if List.null tms then T else list_mk_conj tms
    val cons_assum = type_assum
                     |> list_dest dest_conj
                     |> filter (fn tm => aconv
                           (tm |> rator |> rand |> rator |> rand) cv)
                     |> list_mk_conj
                     handle HOL_ERR _ => T
    val goal = mk_imp(cons_assum,mk_imp(tm,result))
    val lenxs = length xs
    val Eval_Con_lemma = (if name = "PAIR_TYPE" orelse name = "UNIT_TYPE"
                          then Eval_Con_NONE else Eval_Con)
                         |> SPEC ps |> REWRITE_RULE [MAP,SND]
    (* set_goal([],goal) *)
    val lemma = auto_prove ctxt "Eval_Con" (goal,
      rpt strip_tac \\ match_mp_tac Eval_Con_lemma
      \\ asm_simp_tac std_ss [LENGTH]
      \\ conj_tac THEN1 asm_simp_tac std_ss [EVERY_DEF]
      \\ simp [PULL_EXISTS]
      \\ simp_tac std_ss [inv_def] \\ simp [])
    in (pat,lemma) end
    handle (e as HOL_ERR _) => raise (wrap_exn "ml_translatorLib" "derive_cons" e);
(*
  val ((ty,case_th),(_,inv_def,eq_lemma)) = hd (zip case_thms inv_defs)
*)
  (* call the two functions above for each type *)
  fun make_calls ((ty,case_th),(_,inv_def,eq_lemma)) = let
    val inv_lhs = inv_def |> SPEC_ALL |> CONJUNCTS |> hd |> SPEC_ALL
                          |> concl |> dest_eq |> fst
    val x = inv_lhs |> rator |> rand
    val input = mk_var("input",type_of x)
    val inv_lhs = subst [x|->input] inv_lhs
    val (case_lemma,ts) = prove_case_of_lemma (ty,case_th,inv_lhs,inv_def)
    val conses = map (derive_cons ty inv_lhs inv_def) ts
    in (ty,eq_lemma,inv_def,conses,case_lemma,ts) end

  val res = map make_calls (zip case_thms inv_defs)
(*
  val dexn = hd dexn_list
*)
  val (rws1,rws2) = if not is_record then ([],[])
                    else derive_record_specific_thms ctxt (hd tys)
  val dprog =
    let
      val decs =
        (if mem name ["LIST_TYPE","PAIR_TYPE"] then []
         else if is_exn_type then dexn_list
         else [dtype])
    in
      listSyntax.mk_list(decs,dec_ty)
    end

  (* register type to belong to current module if all went well *)
  val name = ty |> full_name_of_type
  val add_str = "Adding type " ^ type_to_string ty
  val comma = concat o commafy
  val _ = case get_curr_modules () of
      [] => print (add_str ^ ".\n")
    | [m] => print (add_str ^ " to module " ^ m ^ ".\n")
    | ms => print (add_str ^ " to nested modules [" ^ comma ms ^ "].\n")
  val _ = enter_type_mod name
  val _ = end_timing start

  in (rws1,rws2,res,tr_lemmas,dprog) end
  handle (e as HOL_ERR _) =>
  raise wrap_exn "ml_translatorLib" "derive_thms_for_type" e;

local
  val translator = ref (fn th => I (th:thm))
  fun do_translate th = (!translator) th
  fun store_dprog dprog = ml_prog_update (add_prog dprog I)
  fun check_can_add_type name ty =
    check_not_strict_abs name
      ("the type " ^ type_to_string ty ^ " has not been translated. Translate \
       \it, i.e. register it, in a theory that this theory extends.")
  fun add_type ctxt ty = let
    val _ = check_can_add_type "register_type" ty
    val start = start_timing ("adding type " ^ Parse.type_to_string ty)
    val fcps = ((filter fcpSyntax.is_numeric_type) o snd o dest_type) ty
    val (rws1,rws2,res,tr_lemmas,dprog) = derive_thms_for_type ctxt false ty
    val (rws1,rws2) =
      if length fcps > 0 then
        let val insts = INST_TYPE [alpha|-> hd fcps,beta |-> hd fcps] in
          (map insts rws1,map insts rws2)
        end
      else (rws1,rws2)
    val _ = store_dprog dprog
    val _ = add_type_thms (rws1,rws2,res,tr_lemmas)
    val _ = map do_translate rws1
    val _ = end_timing start
    in res end
    handle (e as HOL_ERR _) =>
      if isSome (unsupported_type_reason ty) then raise unsupported_type_error ty
      else raise wrap_exn "ml_translatorLib" "add_type" e
  fun lookup_add_type ctxt ty =
    lookup_type_thms ty handle HOL_ERR _ => (add_type ctxt ty; lookup_type_thms ty)
  fun conses_of ty = let
    val (ty,inv_def,conses,case_lemma) = lookup_type_thms ty
    in conses end
in
  fun set_translator t = (translator := t)
  (* a failure to register a type ty1 that ty contains is reported as
     "cannot translate the type ty, which contains the type ty1: ..." *)
  fun register_type_main ty = let
    val saved = saved_type_state ()
    in ((lookup_add_type (Context.snapshot()) ty; ())
    handle UnsupportedType ty1 =>
      (register_type_main ty1
       handle e as HOL_ERR r => let
         val prefix = "cannot translate the type "
         val msg = message_of r
         in if String.isPrefix prefix msg then
              raise ERR "cml_trans" (prefix ^ type_in_text ty ^
                ", which contains the type " ^
                String.extract (msg, size prefix, NONE))
            else raise e end;
       register_type_main ty))
    handle e as HOL_ERR _ => (restore_type_state saved; raise e) end
  val register_type = allowing_rebind register_type_main
  val abs_register_type = register_type
  fun cons_for tm = let
    val ty = type_of tm
    val conses = conses_of ty
    val name = head_const tm
    val (pat,th) = first (fn (x,th) => head_const x = name andalso
                                       can (match_term x) tm) conses
    val i = snd (match_term pat tm)
    val ii = map (fn {redex = x, residue = y} => (x,y)) i
    val ss = map (fn (x,y) => (inst i (get_type_inv x) |-> get_type_inv y)) ii
    in INST ss (INST_TYPE i th) end
    handle HOL_ERR _ => raise (ERR "cons_for" "Not a constructor for a registered type.")
  fun case_of ty = let
    val (ty,inv_def,conses,case_lemma) = lookup_type_thms ty
    in (case_lemma) end
  fun store_eq_thm th = (add_eq_lemma th; th)
  fun register_exn_type ty = let
    val _ = check_can_add_type "register_exn_type" ty
    val start = start_timing ("adding exn type " ^ Parse.type_to_string ty)
    val (rws1,rws2,res,tr_lemmas,dprog) =
      derive_thms_for_type (Context.snapshot()) true ty
    val _ = store_dprog dprog
    val _ = do_timing "add_type_thms" add_type_thms (rws1,rws2,res,tr_lemmas)
    val _ = do_timing "map do_translate rws1" (map do_translate) rws1
    val _ = end_timing start
    in () end
  val abs_register_exn_type = register_exn_type
end

fun register_term_types register_type tm = let
  fun every_term f tm =
    ((if is_abs tm then every_term f (snd (dest_abs tm))
      else if is_comb tm then (every_term f (rand tm); every_term f (rator tm))
      else ()); f tm)
  val special_types = [numSyntax.num,intSyntax.int_ty,bool,stringSyntax.char_ty,
                       mlstringSyntax.mlstring_ty,mk_vector_type alpha,
                       wordsSyntax.mk_word_type alpha, float64_ty]
  val is_user_supplied_type = get_is_user_supplied_type ()
  fun ignore_type ty =
    if exists (fn ty1 => can (match_type ty1) ty) special_types then true else
    if is_user_supplied_type ty then true else
    if not (can dest_type ty) then true else
    if can (dest_fun_type) ty then true else
    if fcpSyntax.is_numeric_type ty andalso fcpSyntax.dest_int_numeric_type ty > 1 then true else false
  (* terms have many subterms but not many different types *)
  val seen = ref (HOLset.empty Type.compare)
  fun typeops ty =
    if HOLset.member (!seen,ty) then [] else let
    val _ = (seen := HOLset.add (!seen,ty))
    val (tname,targs) = dest_type ty
    in ty :: flatten (map typeops targs) end
    handle HOL_ERR _ => []
  (* on failure, the subterm shown is a variable that has the type in its
     type, if there is one, since that is usually where it comes from *)
  fun occurs_in ty ty2 =
    ty = ty2 orelse exists (occurs_in ty) (snd (dest_type ty2))
    handle HOL_ERR _ => false
  fun example ty t =
    find_term (fn v => is_var v andalso occurs_in ty (type_of v)) tm
    handle HOL_ERR _ => t
  fun register_term_type t = let
    val tys = typeops (type_of t) |> filter (not o ignore_type)
    fun reg ty = register_type ty
      handle e as HOL_ERR _ => (note_failed_subterm (example ty t) e; raise e)
    in List.app reg tys end
  in every_term register_term_type tm end;


(* th: the constructor theorem from cons_for tm; returns NONE for a
   HOL string literal, which hol2deep translates separately *)
fun inst_cons_thm th tm hol2deep = let
  val th = th |> UNDISCH
  val res = th |> UNDISCH_ALL |> concl |> rand |> rand
  fun args tm = let val (x,y) = dest_comb tm in args x @ [y] end
                handle HOL_ERR _ => []
  val xs = args res
  val ss = fst (match_term res tm)
  val ys = map (fn x => remove_primes (hol2deep (subst ss x))) xs
  val ys =
    let
      val refs = th |> concl |> dest_imp |> fst |> list_dest dest_conj |> map rand
      fun insert_HOL_STRING (y,r) =
        if can (match_term r) (rand (concl y)) then y else
          let val res = MATCH_MP Eval_HOL_STRING_INTRO y
              val _ = print "Warning: automatically added string IMPLODE "
              val _ = print "due to HOL_STRING_TYPE\n"
          in res end
    in map insert_HOL_STRING (zip ys refs) end handle HOL_ERR _ => ys
  val th1 = if length ys = 0 then TRUTH else LIST_CONJ ys
  in SOME (MATCH_MP th (UNDISCH_ALL th1))
     handle HOL_ERR _ =>
       if use_hol_string_type () andalso stringSyntax.is_string tm
       then NONE
       else raise UnableToTranslate tm end

val inst_case_thm_for_fail = ref T;
(* val tm = !inst_case_thm_for_fail *)

fun inst_case_thm_for tm = let
  val (_,_,names) = TypeBase.dest_case tm
  val names = map fst names
  val th = case_of ((repeat rator tm) |> type_of |> domain) |> UNDISCH
  val pat = th |> UNDISCH_ALL |> concl |> rand |> rand
  val (ss,i) = match_term pat tm
  val th = INST ss (INST_TYPE i th)
  val ii = map (fn {redex = x, residue = y} => (x,y)) i
  val ss = map (fn (x,y) => (inst i (get_type_inv x) |-> get_type_inv y)) ii
  val th = INST ss th
  val th = CONV_RULE (DEPTH_CONV BETA_CONV) th
  fun args tm = let val (x,y) = dest_comb tm in args x @ [y] end
                handle HOL_ERR _ => []
  val ns = map (fn n => (n,args n)) names
  fun rename_var prefix ty v =
    mk_var(prefix ^ implode (tl (explode (fst (dest_var v)))),ty)
  val ts = find_terms (can (match_term (mk_CONTAINER (mk_var("b", bool))))) (concl th)
           |> map (rand o rand)
           |> map (fn tm => (tm,map (fn x => (x,rename_var "n" mlstringSyntax.mlstring_ty x,
                                                rename_var "v" v_ty x))
                    (dest_args tm handle HOL_ERR _ => [])))
  val ns = map (fn (tm,xs) => let
      val aa = snd (first (fn (pat,_) => can (match_term tm) pat) ns)
      in zip aa xs end) ts |> flatten
  val ms = map (fn (b,(x,n,v)) => n |-> mlstringSyntax.mk_mlstring (fst (dest_var b))) ns
  val th = INST ms th
  val ks = map (fn (b,(x,n,v)) => (fst (dest_var x), fst (dest_var b))) ns @
           map (fn (b,(x,n,v)) => (fst (dest_var v), fst (dest_var b) ^ "{value}")) ns
  fun rename_bound_conv tm = let
    val (v,x) = dest_abs tm
    val (s,ty) = dest_var v
    val new_s = snd (first (fn (z,_) => z = s) ks)
    in ALPHA_CONV (mk_var(new_s,ty)) tm end handle HOL_ERR _ => NO_CONV tm
  val th = CONV_RULE (DEPTH_CONV rename_bound_conv) th
  val th = CONV_RULE ((RATOR_CONV o RAND_CONV) EVAL) th
  val th = MP th TRUTH
  in th end handle (e as HOL_ERR _) => (inst_case_thm_for_fail := tm; raise e);

val last_fail = ref T;
(*
  val tm = !last_fail
  val tm = hyps
  val tm = y
*)

(* th: the case theorem from inst_case_thm_for tm *)
fun inst_case_thm th tm hol2deep = let
  val th = CONV_RULE (RATOR_CONV (PURE_REWRITE_CONV [CONJ_ASSOC])) th
  val (hyps,rest) = dest_imp (concl th)
  fun list_dest_forall tm = let
    val (v,tm) = dest_forall tm
    val (vs,tm) = list_dest_forall tm
    in (v::vs,tm) end handle HOL_ERR _ => ([],tm)
  fun sat_hyp tm = let
    val (vs,x) = list_dest_forall tm
    val (x,y) = dest_imp x
    val z = y |> rand |> rand
    val lemma = hol2deep z
    val lemma = D lemma
    val new_env = y |> rator |> rator |> rand
    val lemma = INST [env_tm|->new_env] lemma
                |> PURE_REWRITE_RULE [lookup_cons_write]
    val (x1,x2) = dest_conj x handle HOL_ERR _ => (T,x)
    val (z1,z2) = dest_imp (concl lemma)
    (* the plain rewriting is there to leave little for SIMP_CONV to do *)
    val thz =
      QCONV (PURE_REWRITE_CONV [Eval_Var_SIMP,lookup_var_write] THENC
             DEPTH_CONV (mlstring_EQ_CONV) THENC
             REWRITE_CONV [ASSUME x1] THENC
             SIMP_CONV std_ss []) z1 |> DISCH x1
    val lemma = MATCH_MP sat_hyp_lemma (CONJ thz lemma)
    val bs = List.take(vs, length vs div 2)
    fun LIST_UNBETA_CONV [] = ALL_CONV
      | LIST_UNBETA_CONV (x::xs) =
          UNBETA_CONV x THENC RATOR_CONV (LIST_UNBETA_CONV xs)
    val lemma = CONV_RULE ((RATOR_CONV o RAND_CONV o RAND_CONV)
                  (LIST_UNBETA_CONV (rev bs))) lemma
    val lemma = GENL vs lemma
    val _ = can (match_term tm) (concl lemma) orelse failwith("sat_hyp failed")
    in lemma |> remove_primes end
      handle e => (last_fail := tm; Portable.reraise e)
  fun sat_hyps tm = if is_conj tm then let
    val (x,y) = dest_conj tm
    in CONJ (sat_hyps x) (sat_hyps y) end else sat_hyp tm
  val lemma = sat_hyps hyps
  val th = MATCH_MP th lemma
  val th = CONV_RULE (RATOR_CONV (DEPTH_CONV BETA_CONV THENC
                                  REWRITE_CONV [])) th
  val th = th |> UNDISCH_ALL
  in th end;

fun SIMP_EqualityType_ASSUMS th = let
  fun get_lemmas tm =
    eq_lemmas_for (rand tm) |> map (UNDISCH_ALL o RW [GSYM AND_IMP_INTRO])
  val th = th |> DISCH_ALL |> PURE_REWRITE_RULE [GSYM AND_IMP_INTRO] |> UNDISCH_ALL
  fun find_match [] tm = NONE
    | find_match (th1::xs) tm = let
        val (ss,i) = match_term (concl th1) tm
        in SOME (tm, INST ss (INST_TYPE i th1)) end
        handle HOL_ERR _ => find_match xs tm
  fun find_lemma [] = fail()
    | find_lemma (tm::hs) =
        if not (is_comb tm) then find_lemma hs else
          case find_match (get_lemmas tm) tm of
            NONE => find_lemma hs
          | SOME x => x
  fun remove_one th = let
    val (tm,lemma) = find_lemma (hyp th)
    val th = MP (DISCH tm th) lemma
    in remove_one th end handle HOL_ERR _ => th
  in remove_one th end;

(******************************************************************************

  Translation of PMATCH pattern matching

******************************************************************************)

val () = computeLib.add_funs [pat_bindings_def]

local
  val pmatch_pat = get_term "PMATCH"
  val pmatch_row_pat = get_term "PMATCH_ROW_T"
in
  fun dest_pmatch_row_K_T tm =
    if can (match_term pmatch_row_pat) tm then let
      val (ixy,z) = dest_comb tm
      val (ix,y) = dest_comb ixy
      val (i,x) = dest_comb ix
      in (x,z) end
    else failwith "not a PMATCH_ROW with K T"
  fun dest_pmatch_K_T tm =
    if can (match_term pmatch_pat) tm then let
      val (xy,z) = dest_comb tm
      val (x,y) = dest_comb xy
      in (y,map dest_pmatch_row_K_T (fst (listSyntax.dest_list z))) end
    else failwith "not a PMATCH"
  val is_pmatch = can (match_term pmatch_pat)
end

val lookup_cons_pat = get_term "lookup_cons eq"

(* Proves goals of the form EvalPatRel env a p pat. This splits only those
   variables that the pattern looks into and, for each case, computes pmatch. *)
local
  fun is_literal tm =
    numSyntax.is_numeral tm orelse intSyntax.is_int_literal tm orelse
    stringSyntax.is_char_literal tm orelse stringSyntax.is_string_literal tm orelse
    mlstringSyntax.is_mlstring_literal tm orelse wordsSyntax.is_word_literal tm
  (* finds the first variable in x that the pattern p looks into *)
  fun find_split (p,x) =
    if is_var p then NONE else
    if is_var x then SOME (p,x) else
      let val (f,ps) = strip_comb p
          val (g,xs) = strip_comb x
      in if same_const f g andalso length ps = length xs
         then find_first (ListPair.zip (ps,xs)) else NONE end
      handle HOL_ERR _ => NONE
  and find_first [] = NONE
    | find_first (y::ys) = case find_split y of NONE => find_first ys | r => r
  fun next_split w = let
    val eq = w |> dest_imp |> snd |> dest_cond |> #1 |> strip_exists |> snd
    in find_split (dest_eq eq) end handle HOL_ERR _ => NONE
  val rewrites = [pmatch_def,same_type_def,same_ctor_def,id_to_n_def,
    lit_same_type_def,INT_def,NUM_def,CHAR_def,STRING_TYPE_def,
    explode_eq,eq_explode]
  (* |- !a. $? ($= a) = T, for the form EVAL leaves ?x. a = x in *)
  val exists_eq_eta = let
    val a = mk_var("a",alpha)
    val x = mk_var("x",alpha)
    in EXISTS (mk_exists(x,mk_eq(a,x)),a) (REFL a)
       |> CONV_RULE (RAND_CONV ETA_CONV) |> EQT_INTRO |> GEN a end
  (* The leaf goal is an if-then-else whose condition compares constructors.
     The fast tactic decides the condition and then computes pmatch with EVAL,
     using the nsLookup assumptions about the constructor names. It is tried
     first since asm_simp_tac with srw_ss is slow on the large goals that
     tuple patterns produce. *)
  val fast_leaf_tac =
    CONV_TAC ((RATOR_CONV o RAND_CONV) EVAL)
    \\ rpt strip_tac
    \\ rpt var_eq_tac
    \\ CONV_TAC ((RATOR_CONV o RATOR_CONV o RAND_CONV) (SIMP_CONV (srw_ss()) []))
    \\ REWRITE_TAC [COND_CLAUSES]
    \\ rpt (CHANGED_TAC (ASM_REWRITE_TAC [exists_eq_eta] \\ CONV_TAC EVAL))
    \\ NO_TAC
  val leaf_tac =
    fast_leaf_tac ORELSE
    (CONV_TAC ((RATOR_CONV o RAND_CONV) EVAL)
     \\ rpt strip_tac
     \\ rpt var_eq_tac
     \\ asm_simp_tac (srw_ss()) rewrites
     \\ fs rewrites)
  fun split_tac (g as (_,w)) =
    (case next_split w of
       NONE => leaf_tac
     | SOME (p,x) =>
         if is_literal p then
           ASM_CASES_TAC (mk_eq(x,p)) THENL [var_eq_tac \\ split_tac, leaf_tac]
         else primCases_on x \\ split_tac) g
in
  fun prove_EvalPatRel_by_pmatch ctxt asms goal =
    auto_prove_asms ctxt "prove_EvalPatRel" ((asms,goal),
      match_mp_tac IMP_EvalPatRel
      \\ conj_tac THEN1 EVAL_TAC
      \\ full_simp_tac bool_ss [lookup_cons_def]
      \\ simp_tac std_ss [EXISTS_PROD]
      \\ rpt gen_tac
      \\ split_tac)
end

val prove_EvalPatRel_fail = ref T;
val goal = !prove_EvalPatRel_fail;

fun prove_EvalPatRel ctxt goal hol2deep = let
  val asms =
    goal |> rand |> dest_pabs |> snd |> hol2deep |> hyp
         |> filter (can (match_term lookup_cons_pat))
  val pat = get_term "not eq"
  fun badtype ty = Lib.mem ty [listSyntax.mk_list_type alpha,numSyntax.num, mlstringSyntax.mlstring_ty]
  fun tac (hs,gg) = let
    val find_neg = find_term (fn tm => can (match_term pat) tm andalso
                                       not(badtype(type_of(boolSyntax.rhs(dest_neg tm)))))
    val tm = find_neg (first (can find_neg) hs)
    in (primCases_on (tm |> rand |> rand) \\ fs []) (hs,gg) end
  fun tac2 (asms,concl) =
    (let
        val pmatch_asm = can (match_term (get_term "pmatch_eq_Match_type_error"))
        val v = List.find pmatch_asm asms |> valOf |> lhs |> rator |> rand
        val asm = List.find
                      (fn asm =>
                          (asm |> free_vars |> List.exists (term_eq v))
                          andalso
                          not(is_eq asm)
                      )
                      asms |> valOf
        val vname = asm |> rator |> rand |> dest_var |> fst
        val {Name,Thy,Ty} = asm |> strip_comb |> fst |> dest_thy_const
        val thm = fetch Thy (Name^"_def")
    in
        Cases_on [QUOTE vname]
                 >> rfs [thm]
                 >> rfs []
                 >> rfs [pmatch_def,same_ctor_def,id_to_n_def]
    end (asms,concl)) handle Option.Option =>
    raise(ERR "tac2" "No matching assumption found")
  (*
    set_goal(asms,goal)
  *)
  val th = prove_EvalPatRel_by_pmatch ctxt asms goal handle HOL_ERR _ =>
   auto_prove_asms ctxt "prove_EvalPatRel" ((asms,goal),
    simp[EvalPatRel_def,EXISTS_PROD] >>
    SRW_TAC [] [] \\ fs [] >>
    POP_ASSUM MP_TAC >>
    REPEAT tac
    \\ CONV_TAC ((RATOR_CONV o RAND_CONV) EVAL)
    \\ REPEAT STRIP_TAC \\ fs [] >>
    fs[Once evaluate_def] >>
    fs[(*lookup_cons_thm*) lookup_cons_def] >>
    simp[LIST_TYPE_def,pmatch_def,same_type_def,
         same_ctor_def,id_to_n_def,EXISTS_PROD,
         pat_bindings_def,lit_same_type_def] >>
    fs[Once evaluate_def] >>
    rw[] >> simp[Once evaluate_def] >>
    fs [build_conv_def,do_con_check_def] >>
    fs[LIST_TYPE_def,pmatch_def,same_type_def,
         same_ctor_def,id_to_n_def,EXISTS_PROD,
         pat_bindings_def,lit_same_type_def] >>
    fs [Once evaluate_def] >> every_case_tac >>
    rpt (CHANGED_TAC
          (rpt (CHANGED_TAC
                 (every_case_tac >> TRY(fs[] >> NO_TAC) >> tac2)) >>
                  fs [same_type_def,CaseEq"match_result",pmatch_def,
                      lit_same_type_def,CaseEq"bool",INT_def,NUM_def,CHAR_def,STRING_TYPE_def,explode_eq,eq_explode] >>
                  rpt var_eq_tac)))
  in th end handle HOL_ERR e =>
  (prove_EvalPatRel_fail := goal;
   failwith "prove_EvalPatRel failed");

val prove_EvalPatBind_fail = ref T;
val goal = !prove_EvalPatBind_fail;

(* The theorem |- tm[write n v env/env] = tm, for a term tm that consists of
   preconditions produced by hol2deep. *)
local
  val rewrites = [Eval_Var_SIMP,lookup_cons_write,lookup_var_write]
  val logical_consts = [boolSyntax.conjunction, boolSyntax.disjunction,
    boolSyntax.implication, boolSyntax.negation, boolSyntax.universal,
    boolSyntax.existential, prim_mk_const {Thy="ml_translator",Name="CONTAINER"},
    prim_mk_const {Thy="ml_translator",Name="PRECONDITION"},
    prim_mk_const {Thy="ml_translator",Name="PreImp"}]
in
  fun prove_write_irrelevant env_var new_env tm = let
    val known = ref (Redblackmap.mkDict Term.compare : (term, thm) Redblackmap.dict)
    fun prove_atom tm =
      case Redblackmap.peek (!known, tm) of
        SOME th => th
      | NONE => let
          val goal = mk_eq (subst [env_var |-> new_env] tm, tm)
          val th = EQT_ELIM (SIMP_CONV (srw_ss()) rewrites goal)
          val _ = (known := Redblackmap.insert (!known,tm,th))
          in th end
    fun prove tm =
      if not (free_in env_var tm) then REFL tm
      else if is_abs tm then
        ABS (bvar tm) (prove (body tm))
      else let
        val (f,xs) = strip_comb tm
        in if exists (same_const f) logical_consts
           then foldl (fn (x,th) => MK_COMB (th, prove x)) (REFL f) xs
           else prove_atom tm end
    in prove tm end
end

(* A case in a pattern match is proved to be correct without looking inside the
   code, the value or the preconditions of the case. These can be large and
   the tactics would simplify them several times. They are replaced by variables
   in the goal, and instantiated after the proof.

     vars      pattern variables
     rhs_fun   value of the case as a function of vars
     exp       code for the case
     names     names of the variables bound by the pattern
     th        vs |- conds ==> Eval env exp (... value ...)
     goal      is to be proved from th by prove, which is given: the new goal,
               variable for exp, new conds, new version of D th, and rewrites *)
fun prove_with_opaque_case env_var vars rhs_fun exp names th goal prove = let
  val ws = free_vars vars
  val conds = fst (dest_imp (concl th))
  val exp_var = genvar (type_of exp)
  val rhs_var = genvar (type_of rhs_fun)
  val conds_fun = list_mk_abs (env_var :: ws, conds)
  val conds_var = genvar (type_of conds_fun)
  (* theorem about the case *)
  val value = snd (dest_pabs rhs_fun)
  fun intro_rhs_fun tm =
    if aconv tm value then SYM (PairRules.PBETA_CONV (mk_comb (rhs_fun,vars)))
    else NO_CONV tm
  fun add_assum (v,th) = DISCH v th |> CONV_RULE (REWR_CONV AND_IMP_INTRO)
  val vs = hyp th
  val case_th = th |> CONV_RULE (RAND_CONV (RAND_CONV (ONCE_DEPTH_CONV intro_rhs_fun)))
                   |> (fn th => foldr add_assum th vs)
                   |> GENL (env_var :: ws)
  val new_conds = list_mk_comb (conds_var, env_var :: ws)
  val case_tm = list_mk_forall (env_var :: ws,
    mk_imp (foldr mk_conj new_conds vs,
            th |> concl |> rand
               |> subst [exp |-> exp_var, value |-> mk_comb (rhs_var,vars)]))
  (* the preconditions do not depend on the variables bound by the pattern *)
  val v = genvar v_ty
  fun write_th name = let
    val new_env = mk_write (name,v,env_var)
    val th = prove_write_irrelevant env_var new_env conds |> GENL (v :: env_var :: ws)
    val tm = mk_eq (list_mk_comb (conds_var, new_env :: ws), new_conds)
    in (list_mk_forall (v :: env_var :: ws, tm), th) end
  val write_ths = map write_th names
  (* proof *)
  val th1 = prove (subst [rhs_fun |-> rhs_var] goal) exp_var new_conds
                  (SPEC_ALL (ASSUME case_tm)) (map (ASSUME o fst) write_ths)
  val assums = (case_tm,case_th) :: write_ths
  val th2 = foldr (fn ((tm,_),th) => DISCH tm th) th1 assums
  (* instantiation, which makes beta-redexes where conds_var was applied *)
  fun beta_conv old_tm =
    if is_abs old_tm then ABS_CONV (beta_conv (body old_tm))
    else if is_comb old_tm then
      if aconv (repeat rator old_tm) conds_var then LIST_BETA_CONV
      else RATOR_CONV (beta_conv (rator old_tm)) THENC
           RAND_CONV (beta_conv (rand old_tm))
    else ALL_CONV
  val th3 = INST [exp_var |-> exp, rhs_var |-> rhs_fun, conds_var |-> conds_fun] th2
            |> CONV_RULE (beta_conv (concl th2))
  in foldl (fn ((_,th),th3) => MP th3 th) th3 assums end;

fun prove_EvalPatBind ctxt goal hol2deep = let
  val rhs_fun = repeat (snd o dest_forall) goal
                |> rand |> rand |> rand |> rator
  val (vars,rhs_tm) = dest_pabs rhs_fun
  val res = hol2deep rhs_tm
  val exp = res |> concl |> rator |> rand
  val th = D res
  val var_assum = get_term "Eval Var"
  val is_var_assum = can (match_term var_assum)
  val vs = find_terms is_var_assum (concl th |> rator)
  val vs' = filter (is_var o rand o rand) vs
  fun delete_var tm =
    if tmem tm vs' then MATCH_MP IMP_EQ_T (ASSUME tm) else NO_CONV tm
  val th = CONV_RULE (RATOR_CONV (DEPTH_CONV delete_var)) th
  val ws = free_vars vars
  val vs = filter (fn tm => not (tmem (rand (rand tm)) ws)) vs' |> op_mk_set aconv
  (* variables introduced by to_pattern *)
  val names = goal |> find_terms astSyntax.is_Pvar |> map rand |> op_mk_set aconv
  val prove = prove_EvalPatBind_aux ctxt vars vs
  in prove_with_opaque_case env_tm vars rhs_fun exp names th goal prove
     handle HOL_ERR _ =>
     prove goal exp (fst (dest_imp (concl th))) (D res) [] end
  handle HOL_ERR e =>
  (prove_EvalPatBind_fail := goal;
   failwith "prove_EvalPatBind failed")

and prove_EvalPatBind_aux ctxt vars vs goal exp conds res_th rewrites = let
  val p = PairRules.UNPBETA_CONV vars conds |> concl |> rand |> rator
  val p2 = goal |> dest_forall |> snd |> dest_forall |> snd
                |> dest_imp |> fst |> rand |> rator
  val new_goal = goal |> subst [mk_var("e",astSyntax.exp_ty)|->exp,p2 |-> p]
  val new_goal = foldr mk_imp new_goal vs
  val OPTION_TYPE_SIMP = let
    val OPTION_TYPE = get_type_inv (type_of (optionSyntax.mk_none alpha)) |> rator
    val goal = get_term "OPTION_TYPE_SIMP" |> ASSUME |> ISPEC OPTION_TYPE |> concl
    val OPTION_TYPE_SIMP = auto_prove ctxt "OPTION_TYPE_SIMP" (goal,
      Cases \\ fs [CONTAINER_def,FUN_EQ_THM] \\ EVAL_TAC \\ simp [])
      |> Q.SPECL [`x`] |> SIMP_RULE std_ss [] |> GSYM
    in OPTION_TYPE_SIMP end handle HOL_ERR _ => TRUTH
  fun tac (asms,goal) = let
    fun is_TYPE tm = let
      val (args,ret) = strip_fun(type_of tm)
    in not(null args) andalso ret = type_of T andalso last args = v_ty end
    fun types tm = let
      val (rator,rands) = strip_comb tm
    in
      if is_TYPE rator then
          rator :: List.concat(map types rands)
      else []
    end
    val relevant_asms = List.filter (is_TYPE o fst o strip_comb) asms
    val consts = map types relevant_asms |> List.concat |> filter is_const |> map dest_thy_const
    val thms = map (fn {Name,Thy,Ty} => [fetch Thy (Name^"_def")] handle _ => []) consts |> List.concat
  in
    REPEAT (POP_ASSUM MP_TAC)
    \\ NTAC (length vs) STRIP_TAC
    \\ CONV_TAC ((RATOR_CONV o RAND_CONV) EVAL)
    \\ REWRITE_TAC [GSYM PAIR_TYPE_SIMP, GSYM LIST_TYPE_SIMP, GSYM OPTION_TYPE_SIMP]
    \\ Ho_Rewrite.REWRITE_TAC [GSYM LIST_TYPE_SIMP']
    \\ REWRITE_TAC ([GSYM PAIR_TYPE_SIMP, GSYM LIST_TYPE_SIMP, GSYM OPTION_TYPE_SIMP]
                      |> map (REWRITE_RULE [CONTAINER_def]))
    \\ Ho_Rewrite.REWRITE_TAC ([GSYM LIST_TYPE_SIMP'] |> map (REWRITE_RULE [CONTAINER_def]))
    \\ fsrw_tac[]([Pmatch_def,PMATCH_option_case_rwt,LIST_TYPE_def,PAIR_TYPE_def]@thms)
    \\ TRY STRIP_TAC \\ fsrw_tac[][] \\ rev_full_simp_tac(srw_ss())[]
    \\ fsrw_tac[]([Pmatch_def,PMATCH_option_case_rwt,LIST_TYPE_def,PAIR_TYPE_def]@thms)
  end (asms,goal)
  fun find_equality_type_thm tm =
    first (can (C match_term tm) o rand o snd o strip_imp o concl) (eq_lemmas_for tm)
  fun tac2 (asms,concl) = (asms,concl) |>
    (if is_PRECONDITION concl then
      METIS_TAC []
    else if is_EqualityType concl then
      ACCEPT_TAC (find_equality_type_thm (rand concl))
    else if can(match_term (get_term "PreImp_Eval")) concl then
      METIS_TAC [CONTAINER_def]
    else ALL_TAC)
  fun tac3 (asms,concl) = (asms,concl) |>
    (if is_exists concl andalso
        can (match_term (get_term "evaluate_pat")) (snd(dest_abs(rand concl)))
     then
       fs[Once evaluate_def,Once Eval_def,INT_def]
       >> EVAL_TAC
     else ALL_TAC)
  (*
    set_goal([],new_goal)
  *)
  val th = auto_prove ctxt "prove_EvalPatBind" (new_goal,
    NTAC (length vs) STRIP_TAC \\ STRIP_TAC
    \\ full_simp_tac std_ss [FORALL_PROD] \\ REPEAT STRIP_TAC
    \\ (MATCH_MP_TAC res_th ORELSE
        MATCH_MP_TAC (res_th |> SIMP_RULE (std_ss) [FORALL_PROD]))
    \\ fsrw_tac[][]
    \\ fsrw_tac[][EvalPatBind_def,Pmatch_def]
    \\ tac
    \\ BasicProvers.EVERY_CASE_TAC \\ fsrw_tac[][]
    \\ rpt(CHANGED_TAC(SRW_TAC [] ([Eval_Var_SIMP,
             lookup_cons_write,lookup_var_write] @ rewrites)))
    \\ TRY (first_x_assum match_mp_tac >> METIS_TAC[])
    \\ TRY tac3
    \\ fsrw_tac[][GSYM FORALL_PROD,(*lookup_var_id_def,*)lookup_cons_def,LIST_TYPE_IF_ELIM]
    \\ TRY tac2 \\ TRY (fs[CONTAINER_def] >> NO_TAC)
    \\ TRY (EVAL_TAC >> NO_TAC)
    \\ metis_tac [CONTAINER_def])
  in UNDISCH_ALL th end;

fun to_pattern tm =
  if astSyntax.is_Ident tm then
    mk_Pvar(rand (rand tm))
  else if astSyntax.is_Con tm then
    let
      val (_,xs) = strip_comb tm
      val name = el 1 xs
      val args = el 2 xs
      val (args,_) = listSyntax.dest_list args
      val args = listSyntax.mk_list(map to_pattern args,pat_ty)
    in
      astSyntax.mk_Pcon(name, args)
    end
  else if is_Lit tm then mk_Plit (rand tm)
  (* can use this for translating pmatch pattern matches of Booleans
     but it requires assuming "true" and "false" are bound correctly
     in the constructor environment. this assumption probably needs to be added
     manually as necessary to asms in prove_EvalPatRel.
     (alternatively, hol2deep could translate T and F directly under that assumption?)
  else if aconv tm true_exp_tm then
    astSyntax.mk_Pcon(true_tid,listSyntax.mk_nil pat_ty)
  else if aconv tm false_exp_tm then
    astSyntax.mk_Pcon(false_tid,listSyntax.mk_nil pat_ty)
  *)
  else tm

val pmatch_hol2deep_fail = ref T;
val tm = !pmatch_hol2deep_fail;

fun pmatch_hol2deep ctxt tm hol2deep = let
  val (x,ts) = dest_pmatch_K_T tm
  val v = genvar (type_of x)
  val x_res = hol2deep x |> D
  val x_type = type_of x
  val x_inv = get_type_inv x_type
  val pmatch_type = type_of tm
  val pmatch_inv = get_type_inv pmatch_type
  val x_exp = x_res |> UNDISCH |> concl |> rator |> rand
  val nil_lemma = Eval_PMATCH_NIL
                  |> ISPECL [pmatch_inv,x_exp,v,x_inv]
  val cons_lemma = Eval_PMATCH
                   |> ISPECL [pmatch_inv,x_inv,x_exp,v]
  fun prove_hyp conv th =
    MP (CONV_RULE ((RATOR_CONV o RAND_CONV) conv) th) TRUTH
  val assm = nil_lemma |> concl |> dest_imp |> fst
  fun trans [] = nil_lemma
    | trans ((pat,rhs_tm)::xs) = let
    (*
    val ((pat,rhs_tm)::xs) = List.drop(ts,3)
    *)
    val th = trans xs
    val p = pat |> dest_pabs |> snd |> hol2deep
                |> concl |> rator |> rand |> to_pattern
    val lemma = cons_lemma |> GEN (mk_var("p",pat_ty)) |> ISPEC p
    val lemma = prove_hyp EVAL lemma
    val pat_var = lemma |> concl |> free_vars
                        |> first (fn v => fst (dest_var v) = "pat")
    val lemma = lemma |> GEN pat_var |> ISPEC pat
    val lemma = prove_hyp (SIMP_CONV (srw_ss()) [FORALL_PROD]) lemma
    val lemma = UNDISCH lemma
    val th0 = UNDISCH th |> CONJUNCT1
    val th = UNDISCH th |> CONJUNCT2
             |> CONV_RULE ((RATOR_CONV o RAND_CONV) (UNBETA_CONV v))
    val th = MATCH_MP lemma th
    val th = remove_primes th
    val goal = fst (dest_imp (concl th))
    val th = MP th (prove_EvalPatRel ctxt goal hol2deep)
    val th = remove_primes th
    val res_var = th |> concl |> free_vars
                     |> first (fn v => fst (dest_var v) = "res")
    val th = th |> GEN res_var |> ISPEC rhs_tm
    val goal = fst (dest_imp (concl th))
    val th = MATCH_MP th (prove_EvalPatBind ctxt goal hol2deep)
    val th = remove_primes th
    val th = MP th th0
    val th = CONV_RULE ((RAND_CONV o RATOR_CONV o RAND_CONV)
          (SIMP_CONV std_ss [FORALL_PROD,PMATCH_SIMP,
              patternMatchesTheory.PMATCH_ROW_COND_def])) th
    val th = DISCH assm th
    in th end
  val th = trans ts
  val th = MATCH_MP th (x_res |> UNDISCH)
  val th = UNDISCH_ALL (th |> CONJUNCT2)
  in th end handle HOL_ERR e =>
  (pmatch_hol2deep_fail := tm;
   failwith ("pmatch_hol2deep failed (" ^ message_of e ^ ")"));

local
  (* list_conv: applies c to every xi in a term such as [x1;x2;x3;x4] *)
  fun list_conv c tm =
    if listSyntax.is_cons tm then
      ((RATOR_CONV o RAND_CONV) c THENC
       RAND_CONV (list_conv c)) tm
    else if listSyntax.is_nil tm then ALL_CONV tm
    else NO_CONV tm
  (* K_T_intro_conv: attempts to reduce the term to K T *)
  fun K_T_intro_conv ctxt tm = let
    val goal = combinSyntax.mk_K(T,fst (dest_pabs tm)) |> rator
    val goal = mk_eq(tm,goal)
    val lemma = auto_prove ctxt "K_T_intro_conv" (goal, fs [FUN_EQ_THM,FORALL_PROD,TRUE_def])
    in lemma end handle HOL_ERR _ => NO_CONV tm
  val BINOP1_CONV = RATOR_CONV o RAND_CONV
  (* pabs_intro_conv: \x. case x of (x,y,z) => ... ---> \(x,y,z). ... *)
  fun pabs_intro_conv tm =
    (ABS_CONV (REWR_CONV ml_translatorTheory.pair_CASE_UNCURRY
     THENC (BINOP1_CONV (ABS_CONV pabs_intro_conv))) THENC ETA_CONV) tm
    handle HOL_ERR _ => ALL_CONV tm
  fun fix_pmatch_row_names ctxt tm = let
    val (x,y) = dest_pmatch_row_K_T tm
    val (x1,x2) = dest_pabs x
    val (y1,y2) = dest_pabs y
    val i = fst (match_term x1 y1)
    val goal = mk_eq(x,mk_pabs(y1,subst i x2))
    val lemma = auto_prove ctxt "fix_pmatch_row_names" (goal, fs [FUN_EQ_THM,FORALL_PROD])
    in ((RATOR_CONV o RATOR_CONV o RAND_CONV) (K lemma)) tm end
    handle HOL_ERR _ => (print_term tm; NO_CONV tm)
  fun pmatch_row_preprocess_conv ctxt tm =
    ((RATOR_CONV o RAND_CONV) (K_T_intro_conv ctxt) THENC
     RAND_CONV pabs_intro_conv THENC
     (RATOR_CONV o RATOR_CONV o RAND_CONV) pabs_intro_conv THENC
     fix_pmatch_row_names ctxt) tm
in
  fun pmatch_preprocess_conv ctxt tm =
    QCONV (RAND_CONV (list_conv (pmatch_row_preprocess_conv ctxt))) tm
    handle HOL_ERR _ => failwith "pmatch_preprocess_conv failed"
end

(******************************************************************************

  Builtin operations

******************************************************************************)

val smallnum_operations = ["add", "sub", "mul", "div", "mod", "lt", "le", "gt", "ge", "eq"];

fun smallnum_evals suffix =
  List.concat (map (fn (prefix, operations) =>
    map (fn name => DB.fetch "ml_translator" ("Eval_" ^ prefix ^ "_" ^ name ^ suffix))
      operations)
    [("smallnum", smallnum_operations @ ["shift_left", "shift_right"]),
     ("smallint", smallnum_operations)]);

val builtin_quadops =
  [Eval_scan_eq, Eval_scan_neq]
  |> map (fn th =>
      (th |> SPEC_ALL |> UNDISCH_ALL |> concl |> rand |> rand |> strip_comb |> fst, th))

val builtin_terops =
  ([Eval_substring,
    Eval_subvector,
    Eval_FLOAT_FMA] @ smallnum_evals "_vec" @ smallnum_evals "_str")
  |> map (fn th =>
      (th |> SPEC_ALL |> UNDISCH_ALL |> concl |> rand |> rand |> rator |> rator |> rator, th))

val builtin_binops =
  ([Eval_NUM_ADD,
   Eval_NUM_SUB,
   Eval_NUM_SUB_check,
   Eval_NUM_MULT,
   Eval_NUM_DIV,
   Eval_NUM_MOD,
   Eval_NUM_LESS,
   Eval_NUM_LESS_EQ,
   Eval_NUM_GREATER,
   Eval_NUM_GREATER_EQ,
   Eval_NUM_EQ,
   Eval_BOOL_EQ,
   Eval_char_lt,
   Eval_char_le,
   Eval_char_gt,
   Eval_char_ge,
   Eval_char_eq,
   Eval_str_eq,
   Eval_INT_ADD,
   Eval_INT_SUB,
   Eval_INT_MULT,
   Eval_INT_DIV,
   Eval_INT_MOD,
   Eval_INT_QUOT,
   Eval_INT_REM,
   Eval_INT_EQ,
   Eval_INT_LESS,
   Eval_INT_LESS_EQ,
   Eval_INT_GREATER,
   Eval_INT_GREATER_EQ,
   Eval_FLOAT_ADD,
   Eval_FLOAT_SUB,
   Eval_FLOAT_MULT,
   Eval_FLOAT_DIV,
   Eval_FLOAT_LESS,
   Eval_FLOAT_LESS_EQ,
   Eval_FLOAT_GREATER,
   Eval_FLOAT_GREATER_EQ,
   Eval_FLOAT_EQ,
   Eval_force_gc_to_run,
   Eval_force_unit_type,
   Eval_strsub,
   Eval_ListAppend,
   Eval_mlstring_lt,
   Eval_mlstring_le,
   Eval_mlstring_gt,
   Eval_mlstring_ge,
   Eval_fast_lt,
   Eval_fast_le,
   Eval_fast_gt,
   Eval_fast_ge,
   Eval_sub,
   Eval_sub_unsafe,
   Eval_strsub_unsafe,
   Eval_Implies,
   Eval_pure_seq] @ smallnum_evals "")
 |> map (fn th =>
      (th |> SPEC_ALL |> UNDISCH_ALL |> concl |> rand |> rand |> rator |> rator, th))

val builtin_monops =
  [Eval_implode,
   Eval_explode,
   Eval_strlen,
   Eval_concat,
   Eval_Bool_Not,
   Eval_int_negate,
   Eval_length,
   Eval_vector,
   Eval_int_of_num,
   Eval_num_of_int,
   Eval_FLOAT_ABS,
   Eval_FLOAT_SQRT,
   Eval_FLOAT_NEG,
   Eval_FP_fromWord,
   Eval_FP_toWord,
   Eval_empty_ffi,
   Eval_force_out_of_memory_error,
   Eval_char_to_word8,
   Eval_word8_to_char,
   Eval_Chr,
   Eval_Ord]
  |> map (fn th =>
      (th |> SPEC_ALL |> UNDISCH_ALL |> concl |> rand |> rand |> rator, th))

val builtin_hol_string_binops =
  [Eval_HOL_STRING_EL,
   Eval_HOL_STRING_CONS,
   Eval_HOL_STRING_APPEND]
  |> map (fn th =>
      (th |> SPEC_ALL |> UNDISCH_ALL |> concl |> rand |> rand |> rator |> rator, th))

val builtin_hol_string_monops =
  [Eval_HOL_STRING_LENGTH,
   Eval_HOL_STRING_IMPLODE,
   Eval_HOL_STRING_EXPLODE,
   Eval_HOL_STRING_HD,
   Eval_HOL_STRING_FLAT,
   Eval_implode_nop,
   Eval_HOL_STRING_explode]
  |> map (fn th =>
      (th |> SPEC_ALL |> UNDISCH_ALL |> concl |> rand |> rand |> rator, th))

val builtin_sub_check =
  [Eval_NUM_SUB_check']
 |> map (fn th =>
      (th |> SPEC_ALL |> UNDISCH_ALL |> concl |> rand |> rand |> rator |> rator, th))

(******************************************************************************

  Preprocessing of definitions

******************************************************************************)

(* The preprocessor -- returns (def,ind). Here def is the original
   definition stated as a single line:

     foo v1 v2 v3 ... vN = RHS

   where vi are variables. The second return value is an option type:
   if NONE then foo is not recursive, if SOME th then th is an
   induction theorem that matches the structure of foo. *)

local
  val preferred = ref ([]:string list);
in
  fun add_preferred_thy thy_name = (preferred := thy_name::(!preferred))
  fun fetch_from_thy thy name = let
    fun aux [] name = failwith ("cannot find theorem: " ^ name)
      | aux (thy::ts) name = fetch thy name handle HOL_ERR _ => aux ts name
    in aux ((!preferred) @ [thy]) name end
end


fun single_line_def def = let
  val lhs = def |> SPEC_ALL |> CONJUNCTS |> hd |> SPEC_ALL
                |> concl |> dest_eq |> fst
  val const = lhs |> repeat rator
  val oneline = DefnBase.one_line_ify NONE def
  fun wrap_precondition (h, th) =
    if is_PRECONDITION h then th else
      PROVE_HYP
        (ASSUME (mk_PRECONDITION h) |> REWRITE_RULE [PRECONDITION_def]) th
  val oneline = foldl wrap_precondition oneline (hyp oneline)
  (* Prefer saved function induction, including strengthened local theorems.
     Relation induction assumes the function itself in its conclusion and
     cannot establish evaluation for every argument. *)
  fun named_ind () = let
    val r = dest_thy_const const
    fun function_ind th = let
      val conclusion = th |> concl |> strip_forall |> snd |> dest_imp |> snd
      fun functional goal = let
        val (guards,result) = strip_imp (snd (strip_forall goal))
        in is_var (repeat rator result) andalso
           all (fn guard => not (same_const (repeat rator guard) const)) guards
        end
      val _ = all functional (strip_conj conclusion) orelse
              failwith "not function induction"
      in th end
    fun search [] = failwith "no saved function induction"
      | search (name::names) =
          function_ind (fetch_from_thy (#Thy r) name)
          handle HOL_ERR _ => search names
    in search (map (fn suffix => #Name r ^ suffix)
                   ["_trans_ind", "_ind", "_IND"]) end
  (* Reconstruct induction when no suitable saved theorem exists.
     Failed termination must not discard HOL's successful conversion. *)
  fun reconstruct_ind () = let
    val used_names = map (fst o dest_const) (constants "-") @
                     map fst (DB.thms "-")
    fun fresh_name name =
      if exists (String.isPrefix name) used_names then fresh_name (name ^ "_")
      else name
    val name = fresh_name "generated_definition"
    val v = mk_var(name,oneSyntax.one_ty --> type_of const)
    val lemma = def |> SPEC_ALL |> CONJUNCTS |> map SPEC_ALL |> LIST_CONJ
    val def_tm = subst [const |-> mk_comb(v,oneSyntax.one_tm)] (concl lemma)
    (* The API reports failed termination without exiting a batch build. *)
    fun define tm =
      case TotalDefn.std_apiDefine (name,tm) of
        Lib.PASS (defn,_) => defn
      | Lib.FAIL (_,e) => raise e
    val snapshot = constants "-"
    val defn = Pmatch.with_classic_heuristic
      (Theory.try_theory_extension define) def_tm
    val ind = Defn.ind_of defn
    val _ = DefnBase.delete_support defn (constants "-") snapshot
    val _ = delete_const name
    val _ = Theory.delete_binding (name ^ "_def")
    val ind = case ind of SOME th => th | NONE => failwith "no function induction"
    val tys = ind |> concl |> dest_forall |> fst |> type_of |> dest_type |> snd
    val predicate = mk_var("induction_predicate",el 2 tys)
    val ind = ind |> SPEC (mk_abs(mk_var("x",hd tys),predicate))
                  |> CONV_RULE (DEPTH_CONV BETA_CONV)
                  |> CONV_RULE (RAND_CONV (SIMP_CONV std_ss []))
                  |> GEN predicate
    in ind end
  val ind = SOME (named_ind ()) handle HOL_ERR _ =>
              if all is_var (dest_args lhs) then NONE else
                SOME (reconstruct_ind ()) handle HOL_ERR _ => NONE
  in (oneline,ind) end
  handle HOL_ERR _ =>
    failwith "Preprocessor failed: unable to reduce definition to single line."

fun remove_pair_abs ctxt def = let
  fun args tm = let val (x,y) = dest_comb tm in args x @ [y] end
                handle HOL_ERR _ => []
  val def = SPEC_ALL def
  fun delete_pair_arg def = let
    val (lhs,rhs) = def |> concl |> dest_eq
    val xs = args lhs
    val p = first pairSyntax.is_pair xs
    val v = hd (rev (free_vars p)) |> dest_var |> fst
    val v = mk_var(v,type_of p)
    val goal = mk_eq(subst [p|->v] lhs,mk_comb(pairSyntax.mk_pabs(p,rhs),v))
    val lemma = auto_prove ctxt "delete_pair_arg" (goal,
      SPEC_TAC (v,v) \\ FULL_SIMP_TAC std_ss [FORALL_PROD]
      \\ SIMP_TAC std_ss [Once def]);
    in delete_pair_arg lemma end handle HOL_ERR _ => def
  val def = delete_pair_arg def
  val def' = CONV_RULE (RAND_CONV (REWRITE_CONV [UNCURRY_SIMP] THENC
               (DEPTH_CONV PairRules.PBETA_CONV))) def
  in if Teq (concl def') then def else def' end

fun is_rec_def def = let
  val thms = def |> SPEC_ALL |> CONJUNCTS |> map SPEC_ALL
  val const = hd thms |> concl |> dest_eq |> fst |> repeat rator
  val rhss = thms |> map (snd o dest_eq o concl)
  in can (first (can (find_term (aconv const)))) rhss end

fun is_NONE NONE = true | is_NONE _ = false


fun find_ind_thm def = let
  val const = def |> SPEC_ALL |> CONJUNCTS |> hd |> SPEC_ALL |> concl
                  |> dest_eq |> fst |> repeat rator
  val r = dest_thy_const const
  val ind = fetch_from_thy (#Thy r) ((#Name r) ^ "_trans_ind")
            handle HOL_ERR _ =>
            fetch_from_thy (#Thy r) ((#Name r) ^ "_ind")
            handle HOL_ERR _ =>
            fetch_from_thy (#Thy r) ((#Name r) ^ "_IND")
            handle HOL_ERR _ =>
            fetch_from_thy (#Thy r) ("ConstMult_ind")
            handle HOL_ERR _ => TRUTH
  in ind end

fun split_let_and_conv ctxt tm = let
  val (xs,b) = pairSyntax.dest_anylet tm
  val _ = 1 < length xs orelse fail()
  val _ = map (fn (x,y) => if is_var x then () else fail()) xs
  val ys = map (fn (x,y) => (x,genvar(type_of x),y)) xs
  val b2 = subst (map (fn (x,y,_) => x |-> y) ys) b
  val tm2 = foldr (fn ((x,y,z),b) => pairSyntax.mk_anylet([(y,z)],b)) b2 ys
  val goal = mk_eq(tm,tm2)
  val lemma = auto_prove ctxt "split_let_and_conv" (goal, REWRITE_TAC [LET_THM] (* potentially bad *)
                          THEN CONV_TAC (DEPTH_CONV BETA_CONV)
                          THEN REWRITE_TAC [])
  in lemma end handle HOL_ERR _ => NO_CONV tm;

fun get_induction_for_def ctxt def = let
  val names = def |> SPEC_ALL |> CONJUNCTS |> map (fn x => x |>SPEC_ALL |> concl |> dest_eq |> fst |> repeat rator |> dest_thy_const) |> mk_set
  fun get_ind [] = raise ERR "get_ind" "Bind Error"
    | get_ind [res] =
      (fetch_from_thy (#Thy res) ((#Name res) ^ "_trans_ind") handle HOL_ERR _ =>
       (fetch_from_thy (#Thy res) ((#Name res) ^ "_ind") handle HOL_ERR _ =>
        (fetch_from_thy (#Thy res) ((#Name res) ^ "_IND"))))
    | get_ind (res::ths) = (get_ind [res]) handle HOL_ERR _ => get_ind ths
  in
    get_ind names
  end handle HOL_ERR _ => let
  fun mk_arg_vars xs = let
    fun mk_name n x =
      "v" ^ int_to_string n ^ "_" ^ fst (dest_var x) ^ "_"
      handle HOL_ERR _ => "v" ^ int_to_string n
    fun aux [] = []
      | aux (x::xs) = mk_var(mk_name (length xs + 1) x, type_of x) :: aux xs
    in (rev o aux o rev) xs end
  fun f tm = let
    val (lhs,rhs) = dest_eq tm
    val (const,args) = strip_comb lhs
    val vargs = mk_arg_vars args
    val args = pairSyntax.list_mk_pair args
    in (const,vargs,args,rhs) end
  val cs = def |> CONJUNCTS |> map (f o concl o SPEC_ALL)
  val cnames = map (fn (x,_,_,_) => x) cs |> op_mk_set aconv
  val cs = map (fn c => (c, map (fn (x,y,z,q) => (y,z,q))
                              (filter (fn (x,_,_,_) => aconv c x) cs))) cnames
           |> map (fn (c,x) => (c,hd (map (fn (x,y,z) => x) x),
                                map (fn (x,y,z) => (y,z)) x))
  fun split_at P [] = fail()
    | split_at P (x::xs) = if P x then ([],x,xs) else let
        val (x1,y1,z1) = split_at P xs
        in (x::x1,y1,z1) end
  fun find_pat_match (_,args,pats) = let
    val pat = hd pats |> fst
    val vs = pairSyntax.list_mk_pair args
    val ss = fst (match_term vs pat)
    val xs = map (subst ss) args
    in (split_at (not o is_var) xs) end
  val xs = map find_pat_match cs
  val ty = map (fn (_,x,_) => type_of x) xs |> hd
  val raw_ind = TypeBase.induction_of ty
  fun my_mk_var ty = mk_var("pat_var", ty)
  val index = ref 0
  fun goal_step (xs,t,ys) = let
    val v = my_mk_var (type_of t)
    val args = xs @ [v] @ ys
    val P = mk_var("P" ^ (int_to_string (!index)) ,
              list_mk_fun_type ((map type_of args) @ [bool]))
    val _ = (index := (!index) + 1)
    val prop = list_mk_comb(P,args)
    val goal = list_mk_forall(args,prop)
    val step = mk_abs(v,list_mk_forall(xs @ ys,prop))
    in (P,(goal,step)) end
  val res = map goal_step xs
  fun ISPEC_LIST [] th = th
    | ISPEC_LIST (x::xs) th = ISPEC_LIST xs (ISPEC x th)
  val ind = ISPEC_LIST (map (snd o snd) res) raw_ind
            |> CONV_RULE (DEPTH_CONV BETA_CONV)
  val goal1 = ind |> concl |> dest_imp |> snd
  val goal2 = list_mk_conj (map (fst o snd) res)
  val goal = mk_imp(goal1,goal2)
  val lemma = auto_prove ctxt "get_induction_for" (goal, REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [])
  val ind = MP lemma (ind |> UNDISCH_ALL) |> DISCH_ALL
            |> GENL (map fst res)
  in ind end handle HOL_ERR _ =>
  (* the saved induction is named after the definition, which need not be
     a function's name; the registry keyed by constant has it regardless.
     This is reached only when the name lookups and the TypeBase
     construction both fail. *)
  (case DefnBase.lookup_indn (def |> SPEC_ALL |> CONJUNCTS |> hd |> SPEC_ALL
                                  |> concl |> dest_eq |> fst |> repeat rator) of
     SOME (ind,_) => ind
   | NONE => failwith "unable to construct induction theorem from TypeBase info")

fun mutual_to_single_line_def ctxt def = let
  (* get induction theorem *)
  val ind = get_induction_for_def ctxt def
  (* collapse to one line per function *)
  fun mk_arg_vars xs = let
    fun mk_name n x =
      "v" ^ int_to_string n ^ "_" ^ fst (dest_var x) ^ "_"
      handle HOL_ERR _ => "v" ^ int_to_string n
    fun aux [] = []
      | aux (x::xs) = mk_var(mk_name (length xs + 1) x, type_of x) :: aux xs
    in (rev o aux o rev) xs end
  fun f tm = let
    val (lhs,rhs) = dest_eq tm
    val (const,args) = strip_comb lhs
    val vargs = mk_arg_vars args
    in (const,vargs,args,rhs) end
  val cs = def |> CONJUNCTS |> map (f o concl o SPEC_ALL)
  val cnames = map (fn (x,_,_,_) => x) cs |> op_mk_set aconv
  (* val _ = 1 < length cnames orelse failwith "not mutually recursive" *)
  val cs = map (fn c => (c, map (fn (x,y,z,q) => (y,z,q))
                              (filter (fn (x,_,_,_) => aconv c x) cs))) cnames
           |> map (fn (c,x) => (c,hd (map (fn (x,y,z) => x) x),
                                map (fn (x,y,z) => (y,z)) x))
  fun goal_line (c,_,[(args,body)]) = let
        val gg = mk_eq(list_mk_comb(c,args),body)
        in (list_mk_abs(args,gg),gg) end
    | goal_line (c,args,pats) = let
    fun transpose [] = []
      | transpose ([]::xs) = []
      | transpose xs = map hd xs :: transpose (map tl xs)
    val us = transpose (map fst pats) |> map (op_mk_set aconv)
    val ts = zip us args |> map (fn (x,y) => length x > 1)
    val pats = map (fn (ps,body) =>
      (pairSyntax.list_mk_pair (map snd (filter fst (zip ts ps))),body)) pats
    val rhs = TypeBase.mk_pattern_fn pats
    val rhs_x = filter fst (zip ts args) |> map snd |> pairSyntax.list_mk_pair
    val rhs = mk_comb(rhs,rhs_x)
    val ss = filter (not o fst) (zip ts (zip us args)) |> map snd
             |> map (fn (x,y) => y |-> hd x)
    val args = map (subst ss) args
    val gg = mk_eq(list_mk_comb(c,args),rhs)
    in (list_mk_abs(args,gg),gg) end
  val gs = map goal_line cs
  val target = map snd gs |> list_mk_conj
  in if concl def ~~ target then (def |> CONJUNCTS,SOME ind) else let
  val goals = map fst gs
  val lemma = ISPECL goals ind
  val goal = lemma |> concl |> dest_imp |> fst
  val _ = if can (find_term is_arb) (concl def) then true else
            not (can (find_term is_arb) goal) orelse
            failwith "mutual_to_single_line_def: requires precondition"
  val lemma1 = auto_prove ctxt "mutual_to_single_line_def" (goal,
    REPEAT STRIP_TAC THEN CONV_TAC (DEPTH_CONV BETA_CONV)
    THEN CONV_TAC (RATOR_CONV (PURE_ONCE_REWRITE_CONV [def]))
    THEN SIMP_TAC (srw_ss()) [])
  val def2 = MP lemma lemma1
             |> CONV_RULE (DEPTH_CONV BETA_CONV)
             |> CONJUNCTS |> map SPEC_ALL
  in (def2,SOME ind) end end handle HOL_ERR _ => let
  (* DefnBase.one_line_ify can return an all-variable clause
     before checking the remaining function names. *)
  val clauses = def |> SPEC_ALL |> CONJUNCTS
  fun head th = th |> SPEC_ALL |> concl |> dest_eq |> fst |> repeat rator
  val const = head (hd clauses)
  val _ = all (aconv const o head) clauses orelse
          failwith "Preprocessor failed: definition defines more than one function."
  val (def,ind) = single_line_def def
  in ([def],ind) end

(* fns: the functions being defined, each with the arity of its equations.
   Their partial applications are expanded as well, since match_rec_pattern
   recognises a recursive call only when fully applied. *)
fun AUTO_ETA_EXPAND_CONV fns = let (* K ($=) --> K (\x y. x = y) *)
  val must_eta_expand_ops =
    map fst builtin_quadops @
    map fst builtin_terops @
    map fst builtin_binops @
    map fst builtin_sub_check @
    map fst builtin_monops @
    map fst builtin_hol_string_binops @
    map fst builtin_hol_string_monops
  fun must_eta_expand tm =
    TypeBase.is_constructor tm orelse
    tmem tm must_eta_expand_ops orelse
    can (match_term boolSyntax.equality) tm orelse
    can (op_assoc aconv tm) fns
  fun full_arg_num tm = let
    fun n ty = n (snd (dest_fun_type ty)) + 1 handle HOL_ERR _ => 0
    in op_assoc aconv tm fns handle HOL_ERR _ => n (type_of tm) end
  fun FULL_ETA_CONV 0 tm = ALL_CONV tm
    | FULL_ETA_CONV k tm = let
    (* not a genvar, whose name would reach the generated code;
       rename_bound_vars_rule turns a spaced name into a plain vN *)
    val v = variant (free_vars tm)
              (mk_var(" variable ",fst (dest_fun_type (type_of tm))))
    val lemma = ETA_CONV (mk_abs(v,mk_comb(tm,v)))
    in ((K (SYM lemma)) THENC ABS_CONV (FULL_ETA_CONV (k-1))) tm end
  fun aux n tm =
    if is_const tm then
      if n < full_arg_num tm andalso must_eta_expand tm
      then FULL_ETA_CONV (full_arg_num tm) tm
      else ALL_CONV tm
    else if is_comb tm then let
      val (f,x) = dest_comb tm
      in (RATOR_CONV (aux (n+1)) THENC RAND_CONV (aux 0)) tm end
    else if is_abs tm then let
      val (v,body) = dest_abs tm
      in (ABS_CONV (aux 0)) tm end
    else if is_var tm then ALL_CONV tm
    else fail()
  in aux 0 end

fun force_eqns def = let
  fun f th = if is_eq (concl (SPEC_ALL th)) then th else
               GEN_ALL (MATCH_MP IMP_EQ_F (SPEC_ALL th)) handle HOL_ERR _ =>
               GEN_ALL (MATCH_MP IMP_EQ_T (SPEC_ALL th))
  in LIST_CONJ (map f (CONJUNCTS (SPEC_ALL def))) end

val use_mem_intro = ref false;

fun preprocess_def ctxt def = let
  val def = force_eqns def
  val is_rec = is_rec_def def
  val (defs,ind) = mutual_to_single_line_def ctxt def
  val fns = map (fn d => d |> SPEC_ALL |> concl |> dest_eq |> fst |> strip_comb
                           |> (fn (c,xs) => (c,length xs))) defs
  fun rephrase_def def = let
    val def = PURE_ONCE_REWRITE_RULE [GSYM TRUE_def, GSYM FALSE_def] def
    val def = remove_pair_abs ctxt def |> SPEC_ALL
    val def = rename_bound_vars_rule " variable " (GEN_ALL def) |> SPEC_ALL
    val def = CONV_RULE (DEPTH_CONV (split_let_and_conv ctxt)) def
    val def = if def |> SPEC_ALL |> concl |> dest_eq |> fst |> is_const
              then SPEC_ALL (RW1 [FUN_EQ_THM] def) else def
    val def = CONV_RULE (DEPTH_CONV mlstringLib.mlstring_case_conv) def
    val def = PREPROCESSOR_REWRITE_RULE def
    val def = CONV_RULE (AUTO_ETA_EXPAND_CONV fns THENC REDEPTH_CONV BETA_CONV) def
    val def = rename_bound_vars_rule "v" (GEN_ALL def) |> SPEC_ALL
    in def end;
  val defs = map rephrase_def defs
  val ind = if is_rec andalso is_NONE ind then SOME (find_ind_thm (hd defs)) else ind
  (* TODO: This performs e.g.special <| |> rewrites that are also applied to defs in the rephrase step to the induction theorem so that they match up *)
  fun rephrase_ind th = let
    val th = PREPROCESSOR_REWRITE_RULE th
    in th end;
  val ind = case ind of SOME ind => SOME (rephrase_ind ind) | NONE => ind
  fun option_apply f NONE = NONE | option_apply f (SOME x) = SOME (f x)
  val mem_intro_rule = PURE_REWRITE_RULE [MEMBER_INTRO]
  val (defs,ind) = if not (!use_mem_intro) then (defs,ind) else
                     (map mem_intro_rule defs, option_apply mem_intro_rule ind)
  in (is_rec,defs,ind) end;


(******************************************************************************

  hol2deep: helper functions

******************************************************************************)

fun dest_builtin_quadop tm = let
  val (pxxx,r4) = dest_comb tm
  val (pxx,r3) = dest_comb pxxx
  val (px,r2) = dest_comb pxx
  val (p,r1) = dest_comb px
  val (x,th) = first (fn (x,_) => can (match_term x) p) builtin_quadops
  val (ss,ii) = match_term x p
  val th = INST ss (INST_TYPE ii th)
  in (p,r1,r2,r3,r4,th) end handle HOL_ERR _ => failwith("Not a builtin operator")

fun dest_builtin_terop tm = let
  val (pxx,r3) = dest_comb tm
  val (px,r2) = dest_comb pxx
  val (p,r1) = dest_comb px
  val (x,th) = first (fn (x,_) => can (match_term x) p) builtin_terops
  val (ss,ii) = match_term x p
  val th = INST ss (INST_TYPE ii th)
  in (p,r1,r2,r3,th) end handle HOL_ERR _ => failwith("Not a builtin operator")

fun dest_builtin_binop tm = let
  val (px,r2) = dest_comb tm
  val (p,r1) = dest_comb px
  val thms =
    (if sub_check () then builtin_sub_check else []) @
    (if use_hol_string_type () then builtin_hol_string_binops else []) @ builtin_binops
  val (x,th) = first (fn (x,_) => can (match_term x) p) thms
  val (ss,ii) = match_term x p
  val th = INST ss (INST_TYPE ii th)
  in (p,r1,r2,th) end handle HOL_ERR _ => failwith("Not a builtin operator")

fun dest_builtin_monop tm = let
  val (p,r) = dest_comb tm
  val thms = (if use_hol_string_type () then builtin_hol_string_monops else [])
             @ builtin_monops
  val (x,th) = first (fn (x,_) => can (match_term x) p) thms
  val (ss,ii) = match_term x p
  val th = INST ss (INST_TYPE ii th)
  in (p,r,th) end handle HOL_ERR _ => failwith("Not a builtin operator")

(* Preconditions of function arguments. In the modes that allow
   preconditions, each parameter f of function type of the functions being
   translated gets a precondition f_pre, which takes all the arguments of f
   (by type). For f : 'a -> 'b -> 'c, the invariant of f is then

     FUN_FORALL x. Eq a x --> And b (f_pre x) --> c

   i.e. the precondition is checked at the last application (for one
   argument, it is And a f_pre --> c). This is the fn-pre form of an
   invariant, which other function-typed terms can also get, e.g. lambdas
   whose bodies have preconditions. The preconditions of the functions being
   translated take the f_pre as their first arguments. *)

val FUN_FORALL_const = prim_mk_const{Thy="ml_translator",Name="FUN_FORALL"}
val And_const = prim_mk_const{Thy="ml_translator",Name="And"}
val Eq_const = prim_mk_const{Thy="ml_translator",Name="Eq"}

fun is_FUN_FORALL tm =
  is_comb tm andalso same_const (rator tm) FUN_FORALL_const

fun dest_binop_of c tm =
  case strip_comb tm of
    (h,[x,y]) => if same_const h c then (x,y) else failwith "dest_binop_of"
  | _ => failwith "dest_binop_of"

val dest_And = dest_binop_of And_const
val dest_Eq = dest_binop_of Eq_const

(* the application of the precondition P to x, beta-reduced *)
fun app_pre P x = if is_abs P then beta_conv (mk_comb (P,x)) else mk_comb (P,x)

(* the fn-pre form of the invariant of a function whose arguments have the
   invariants arg_invs, whose result has the invariant res_inv and whose
   precondition is P *)
fun mk_fn_pre_inv_gen [a] res_inv P = mk_Arrow (mk_And (a,P), res_inv)
  | mk_fn_pre_inv_gen (a::rest) res_inv P = let
      val ty = a |> type_of |> dom_rng |> fst
      val avoid = free_varsl (P :: res_inv :: a :: rest)
      val x = variant avoid (mk_var ("x",ty))
      val body = mk_Arrow (mk_Eq (a,x),
                           mk_fn_pre_inv_gen rest res_inv (app_pre P x))
      in mk_icomb (FUN_FORALL_const, mk_abs (x,body)) end
  | mk_fn_pre_inv_gen [] _ _ = failwith "mk_fn_pre_inv_gen"

fun fn_pre_inv ty P = let
  val (args,res) = strip_fun ty
  in mk_fn_pre_inv_gen (map get_type_inv args) (get_type_inv res) P end

(* the precondition and the number of arguments of an invariant in fn-pre
   form *)
fun dest_fn_pre inv =
  if is_FUN_FORALL inv then let
    val (x,body) = dest_abs (rand inv)
    val (a,b) = dest_Arrow body
    val (_,y) = dest_Eq a
    val _ = aconv x y orelse failwith "dest_fn_pre"
    val (q,k) = dest_fn_pre b
    val P = if is_comb q andalso aconv (rand q) x andalso
               not (free_in x (rator q))
            then rator q else mk_abs (x,q)
    in (P,k+1) end
  else let
    val (a,_) = dest_Arrow inv
    val (_,P) = dest_And a
    in (P,1) end

(* the function-typed parameters of the functions being translated that have
   preconditions, with their precondition variables *)
local
  val fn_pres = ref ([] : (term * term) list)
in
  fun get_fn_pres () = !fn_pres
  fun set_fn_pres xs = (fn_pres := xs)
  fun fn_pre_of v =
    Option.map snd (List.find (fn (x,_) => aconv x v) (!fn_pres))
end

(* the invariant of a variable: in fn-pre form for parameters with
   preconditions *)
fun get_var_inv v =
  case fn_pre_of v of
    SOME P => fn_pre_inv (type_of v) P
  | NONE => get_type_inv (type_of v)

fun inst_Eval_env v th = let
  val thx = th
  val name = fst (dest_var v)
  val str = mlstringSyntax.mk_mlstring name
  val inv = get_var_inv v
  val assum = mk_Eval(env_tm,
                      astSyntax.mk_Ident(astSyntax.mk_Short(str)),
                        mk_comb(inv, v))
  val new_env = mk_write(str,mk_var("v",v_ty),env_tm)
  val old_env = new_env |> rand
  val c = PURE_REWRITE_CONV [Eval_Var_SIMP,lookup_var_write]
          THENC DEPTH_CONV (mlstring_EQ_CONV)
          THENC REWRITE_CONV []
  (* a precondition in the invariant, e.g. of a function argument, can
     mention the environment and the assumption about v *)
  val inv_conv = if free_in env_tm (rand (concl thx))
                 then (RAND_CONV o RAND_CONV) else K ALL_CONV
  val c = (RATOR_CONV o RAND_CONV) c THENC
          (RAND_CONV o RATOR_CONV o RAND_CONV) c THENC RAND_CONV (inv_conv c)
  val c1 = (RATOR_CONV o RAND_CONV) (REWRITE_CONV [ASSUME assum]) THENC
           inv_conv (REWRITE_CONV [ASSUME assum])
  val th = thx |> D |> CONV_RULE c1 |> DISCH assum
               |> INST [old_env|->new_env]
               |> PURE_REWRITE_RULE [lookup_cons_write,lookup_var_write,nsLookup_write]
               |> CONV_RULE c
  val new_assum = fst (dest_imp (concl th))
  val th1 = th |> UNDISCH_ALL
               |> CONV_RULE ((RAND_CONV o RAND_CONV) (UNBETA_CONV v))
               |> DISCH new_assum
  in th1 end;

fun FORCE_GEN v th1 = GEN v th1 handle HOL_ERR _ => let
  val hs = hyp th1
  val xs = filter (fn tm => tmem v (free_vars tm)) hs
  val th2 =  DISCH T th1
  val th3 = foldr (fn (tm,th) => ONCE_REWRITE_RULE [AND_IMP_INTRO] (DISCH tm th)) th2 xs
  val th4 = GEN v th3
  val th4 = HO_MATCH_MP PUSH_FORALL_INTO_IMP th4
  in UNDISCH th4 end

(*
  val (v,x) = dest_abs tm
  val th = hol2deep x
  val th = inst_Eval_env v th
*)

val apply_Eval_Fun_fail = (ref (T,TRUTH,true));
val (v, th, fix) = !apply_Eval_Fun_fail;

fun apply_Eval_Fun v th fix = let
  val th1 = inst_Eval_env v th
  val th2 = if fix then MATCH_MP Eval_Fun_Eq (GEN (mk_var("v",v_ty)) th1)
                   else MATCH_MP Eval_Fun (GEN (mk_var("v",v_ty)) (FORCE_GEN v th1))
  in th2 end handle (e as HOL_ERR _) =>
    (apply_Eval_Fun_fail := (v, th, fix);
    raise (wrap_exn "ml_translatorLib" "apply_Eval_Fun" e));

fun apply_Eval_Recclosure recc fname v th = let
  val vname = fst (dest_var v)
  val vname_str = mlstringSyntax.mk_mlstring vname
  val fname_str = mlstringSyntax.mk_mlstring fname
  val FORALL_CONV = RAND_CONV o ABS_CONV
  val lemma = ISPECL [recc,fname_str] Eval_Recclosure_ALT
              |> CONV_RULE ((FORALL_CONV o FORALL_CONV o
                             RATOR_CONV o RAND_CONV) EVAL)
  val pat = lemma |> concl |> find_term (can (match_term (get_term "find_recfun")))
  val lemma = SIMP_RULE std_ss [EVAL pat] lemma
  val inv = get_var_inv v
  val pat = Eval_def |> SPEC_ALL |> concl |> dest_eq |> fst |> rator |> rator
  val pat = lemma |> concl |> find_term (can (match_term pat))
  val new_env = pat |> rand
  val assum_eval = mk_Eval(env_tm,
                           astSyntax.mk_Ident(astSyntax.mk_Short(vname_str)),
                           mk_comb(inv, v))
  val assum = subst [env_tm|->new_env] assum_eval
  val thx = th |> UNDISCH_ALL |> REWRITE_RULE [GSYM SafeVar_def]
               |> DISCH_ALL |> DISCH assum (* |> SIMP_RULE bool_ss [] *)
               |> INST [env_tm|->new_env]
               |> PURE_REWRITE_RULE [Eval_Var_SIMP,
                                     lookup_var_write,lookup_cons_write]
               |> CONV_RULE (DEPTH_CONV (mlstring_EQ_CONV))
               |> REWRITE_RULE [SafeVar_def]
  val new_assum = fst (dest_imp (concl thx))
  val th1 = thx |> UNDISCH |> REWRITE_RULE [ASSUME new_assum]
                |> UNDISCH_ALL
                |> CONV_RULE ((RAND_CONV o RAND_CONV) (UNBETA_CONV v))
                |> DISCH new_assum
  val th2 = MATCH_MP lemma (INST [env_tm|->cl_env_tm] (GEN (mk_var("v",v_ty)) th1))
  val assum = ASSUME (fst (dest_imp (concl th2)))
  val th3 = D th2 |> REWRITE_RULE [assum]
                  |> REWRITE_RULE [Eval_Var_SIMP,
                       lookup_var_write,FOLDR,write_rec_def]
                  |> CONV_RULE (DEPTH_CONV PairRules.PBETA_CONV)
                  |> REWRITE_RULE [Eval_Var_SIMP,lookup_var_write,FOLDR]
                  |> CONV_RULE (DEPTH_CONV (mlstring_EQ_CONV))
                  |> REWRITE_RULE [SafeVar_def]
  val lemma = Eval_Eq_Recclosure |> UNDISCH
  val lemma_lhs = lemma |> concl |> dest_eq |> fst
  fun replace_conv tm = let
    val (i,t) = match_term lemma_lhs tm
    val th9 = INST i (INST_TYPE t lemma)
    val name = lemma_lhs |> inst t |> subst i |> rand |> rand
    in INST [mk_var("name",mlstringSyntax.mlstring_ty)|->name] th9 end handle HOL_ERR _ => NO_CONV tm
  val th4 = CONV_RULE (QCONV (DEPTH_CONV replace_conv)) th3
  in th4 end

fun move_Eval_conv tm =
  let
    val (_,tm1) = strip_forall tm
    val tm2 = #2 (dest_imp tm1) handle HOL_ERR _ => tm1
  in
    if is_Eval tm2 then
      MATCH_MP IMP_EQ_T (ASSUME tm)
    else NO_CONV tm
  end

(*
val th = D res
val be_quiet = true
*)

(* The environment env in nsLookup env.v name, nsLookup env.c name and
   lookup_cons name env. Nothing can be proved about these if env is a var. *)
fun lookup_env tm =
  if is_lookup_cons tm then rand tm else
    let val x = rand (rator tm)
    in if is_comb x andalso type_of (rand x) = type_of env_tm
       then rand x else x end;

(* constants of the recursive functions being translated: their recursive
   calls are not assumptions of abstract translations (see below) *)
val clean_assumptions_rec_consts = ref ([]:term list);

fun clean_assumptions_aux be_quiet th = let
  val start = start_timing "clean assumptions"
  val lhs1 = get_term "nsLookup_pat"
  val pattern1 = mk_eq(lhs1,mk_var("_",type_of lhs1))
  val lhs2 = lookup_cons_def (*lookup_cons_thm*) |> SPEC_ALL |> concl |> dest_eq |> fst
  val pattern2 = mk_eq(lhs2,mk_var("_",type_of lhs2))
  val lookup_assums = find_terms (fn tm => can (match_term pattern1) tm
                                    orelse can (match_term pattern2) tm) (concl th)
               |> filter (not o is_var o lookup_env o lhs)
  val lemmas = map prove_lookup_cons_eq lookup_assums
               |> filter (fn th => th |> concl |> rand |> is_const)
  val _ = case List.find (fn l => Feq (l |> concl |> rand)) lemmas of
      NONE => ()
    | SOME t => ((if be_quiet then () else
                    (print "clean_assumptions: false assumption\n\n";
                     print_thm t; print "\n\n")) ;
                 failwith ("clean_assumptions: false" ^ Parse.thm_to_string t))
  val th = REWRITE_RULE lemmas th
  (* lift EqualityType assumptions out *)
  val pattern = get_term "eq type"
  val eq_assums = find_terms (can (match_term pattern)) (concl th)
  val th = REWRITE_RULE (map ASSUME eq_assums) th
  (* lift lookup_cons out *)
  val pattern = get_term "lookup_cons"
  val lookup_cons_assums = find_terms (can (match_term pattern)) (concl th)
  val th = REWRITE_RULE (map ASSUME lookup_cons_assums) th
  (* lift nsLookup out *)
  val pattern = get_term "nsLookup"
  val nsLookup_assums = find_terms (can (match_term pattern)) (concl th)
  val th = REWRITE_RULE (map ASSUME nsLookup_assums) th
  (* lift out the assumptions of abstract translations, Eval env (Var n) P,
     which mention no variables other than environments and type invariants;
     the PreImpEval step below misses them when they sit under binders *)
  val th = let
    fun ok_var v = let val ty = type_of v
                   in ty = venvironment orelse
                      can (match_type (alpha --> v_ty --> bool)) ty end
    fun is_rec_call tm =
      exists (fn c => can (find_term (same_const c)) tm)
             (!clean_assumptions_rec_consts)
    fun is_closed_Eval tm =
      is_Eval tm andalso
      (let val (_,e,_) = dest_Eval tm
       in #Name (dest_thy_const (rator e)) = "Ident" end
       handle HOL_ERR _ => false) andalso
      all ok_var (free_vars tm) andalso not (is_rec_call tm)
    val abs_assums = concl th |> strip_imp_only |> fst
                     |> map (find_terms is_closed_Eval) |> flatten
    in if null abs_assums then th
       else REWRITE_RULE (map (EQT_INTRO o ASSUME) abs_assums) th end
  (* lift Eval out *)
  val th1 = th |> REWRITE_RULE [GSYM PreImpEval_def]
  val th2 = CONV_RULE (QCONV (LAND_CONV (ONCE_DEPTH_CONV move_Eval_conv))) th1
  val th = REWRITE_RULE [PreImpEval_def] th2
  val _ = end_timing start
  in th end;

fun clean_assumptions th = clean_assumptions_aux false th;
fun clean_assumptions_quietly th = clean_assumptions_aux true th;

(* names given by the user for the preconditions of the functions being
   translated; the default name of the precondition of f is f_pre *)
local
  val pre_names = ref ([] : (string * string) list)
in
  fun get_pre_names () = !pre_names
  fun set_pre_names names = (pre_names := names)
  fun pre_name_of fname =
    case List.find (fn (f,_) => f = fname) (!pre_names) of
      SOME (_,n) => n
    | NONE => fname ^ "_pre"
end

(* the precondition of fname applied to the arguments of lhs, preceded by the
   preconditions of its function-typed parameters *)
fun get_pre_var lhs fname = let
  fun list_mk_type [] ret_ty = ret_ty
    | list_mk_type (x::xs) ret_ty = mk_type("fun",[type_of x,list_mk_type xs ret_ty])
  val args = dest_args lhs
  val args = List.mapPartial fn_pre_of args @ args
  val ty = list_mk_type args bool
  val v = mk_var(pre_name_of fname,ty)
  in (foldl (fn (x,y) => mk_comb(y,x)) v args) end

local
  val rec_patterns = ref ([]:(term * string * string) list);
in
  fun install_rec_pattern lhs fname ml_fname =
    (rec_patterns := (lhs,fname,ml_fname)::(!rec_patterns))
  fun uninstall_rec_patterns () = (rec_patterns := [])
  fun match_rec_pattern tm = let
    val pats = (!rec_patterns)
    val (lhs,fname,ml_fname) = first (fn (pat,_,_) => can (match_term pat) tm) pats
    in (lhs,ml_fname,get_pre_var lhs fname) end
end

val check_inv_fail = ref T;

(* the error for a translation step (name) that derived a certificate for
   tm2 instead of tm: the callers of hol2deep may recover from it, so it is
   reported only if it reaches the user *)
fun check_inv_error name tm tm2 = let
  val show = HOLFlags.with_bflags [(Parse.show_types, true)] term_to_string
  in ERR "hol2deep" ("the translation step '" ^ name ^
       "' derived a certificate for the term\n\n" ^ show tm2 ^
       "\n\ninstead of\n\n" ^ show tm ^ "\n") end

fun check_inv name tm result = let
  val tm2 = result |> concl |> rand |> rand
  in if aconv tm2 tm then result else
       (check_inv_fail := tm; raise check_inv_error name tm tm2) end

fun MY_MATCH_MP th1 th2 = let
  val tm1 = fst (dest_imp (concl th1))
  val tm2 = concl th2
  val (s,i) = match_term tm1 tm2
  in MP (INST s (INST_TYPE i th1)) th2 end;

(* the arguments of Eq in the structure of an invariant, but not those
   inside the preconditions of And *)
fun inv_eq_args inv =
  case total dest_Eq inv of
    SOME (a,x) => x :: inv_eq_args a
  | NONE => (case total dest_And inv of
      SOME (a,_) => inv_eq_args a
    | NONE => if is_FUN_FORALL inv then inv_eq_args (body (rand inv))
              else case total dest_Arrow inv of
                SOME (a,b) => inv_eq_args a @ inv_eq_args b
              | NONE => [])

fun force_remove_fix thx = let
  (* the bound variables of FUN_FORALL are not to be generalised *)
  val fvs = free_vars (concl thx)
  val xs = inv_eq_args (thx |> concl |> rand |> rator)
           |> filter (fn x => tmem x fvs) |> op_mk_set aconv
  val s = SIMP_RULE std_ss [Eval_FUN_FORALL_EQ,FUN_QUANT_SIMP]
  val thx = foldr (fn (x,th) => s (FORCE_GEN x th)) thx xs
  in thx end;

fun rm_fix res = let
  val lemma = mk_thm([],get_term "eq remove")
  val tm2 = QCONV (REWRITE_CONV [lemma]) res |> concl |> dest_eq |> snd
  in tm2 end

val is_precond = is_PRECONDITION

(* the invariant of the certificate th: Eval env exp (inv tm) *)
fun inv_of th = th |> concl |> rand |> rator

val beta_norm_conv = QCONV (DEPTH_CONV BETA_CONV)

(* For k arguments, the generic theorems that relate the fn-pre form of the
   invariant of a function and its plain form a0 --> ... --> b:
     the fn-pre form with the precondition \x0 ... . T equals the plain form;
     Eval env e (fn-pre form with P) f ==> (!x0 ... . P x0 ...) ==>
     Eval env e (plain form f) *)
local
  val cache = ref ([] : (int * (thm * thm)) list)
  fun build k = let
    val idx = List.tabulate (k, fn i => i)
    fun nm s i = s ^ Int.toString i
    val tys = map (fn i => mk_vartype (nm "'a" i)) idx
    val rty = mk_vartype "'r"
    val invs = map (fn i => mk_var (nm "a" i, el (i+1) tys --> v_ty --> bool)) idx
    val res = mk_var ("b", rty --> v_ty --> bool)
    val xs = map (fn i => mk_var (nm "x" i, el (i+1) tys)) idx
    val P = mk_var ("P", list_mk_fun (tys, bool))
    val TP = list_mk_abs (xs, T)
    val plain = foldr mk_Arrow res invs
    val eqT = SIMP_CONV std_ss [And_T, FUN_QUANT_SIMP]
                (mk_fn_pre_inv_gen invs res TP)
    val _ = aconv (rhs (concl eqT)) plain orelse
            failwith "fn_pre_lemmas: unexpected plain form"
    val f = mk_var ("f", list_mk_fun (tys, rty))
    val e = mk_var ("e", astSyntax.exp_ty)
    val ev = mk_Eval (env_tm, e, mk_comb (mk_fn_pre_inv_gen invs res P, f))
    val allP = list_mk_forall (xs, list_mk_comb (P, xs))
    val PT = TAC_PROOF (([], mk_imp (allP, mk_eq (P, TP))),
               STRIP_TAC THEN SIMP_TAC std_ss [FUN_EQ_THM] THEN
               ASM_REWRITE_TAC [])
    val Pv = genvar (type_of P)
    val forced = SUBST [Pv |-> UNDISCH PT] (subst [P |-> Pv] ev) (ASSUME ev)
                 |> CONV_RULE (RAND_CONV (RATOR_CONV
                      (beta_norm_conv THENC REWR_CONV eqT)))
                 |> DISCH allP |> DISCH ev
    in (eqT, forced) end
in
  fun fn_pre_lemmas k =
    case List.find (fn (i,_) => i = k) (!cache) of
      SOME (_,r) => r
    | NONE => let val r = build k in cache := (k,r) :: !cache; r end
end

(* HO_MATCH_MP, but without the universal quantifiers it adds for the free
   variables of the result, and failing only with HOL_ERR *)
fun ho_match_mp th1 th2 = SPEC_ALL (HO_MATCH_MP th1 th2)
  handle e as HOL_ERR _ => raise e
       | Interrupt => raise Interrupt
       | _ => failwith "ho_match_mp: no match"

(* discharges the antecedent of th if it is trivially true, otherwise
   makes it an assumption *)
fun undisch_trivial th = let
  val ant = fst (dest_imp (concl th))
  val c = QCONV (REWRITE_CONV [PRECONDITION_def, CONTAINER_def])
  in if Teq (rhs (concl (c ant))) then MP th (EQT_ELIM (c ant))
     else UNDISCH th end

(* turns a certificate with an invariant in fn-pre form into one with the
   plain form: the precondition must then hold for all arguments *)
fun to_plain th =
  case total dest_fn_pre (inv_of th) of
    NONE => th
  | SOME (_,k) => ho_match_mp (snd (fn_pre_lemmas k)) th
                  |> CONV_RULE (LAND_CONV beta_norm_conv)
                  |> undisch_trivial

(* turns a certificate with a plain invariant (of at least k arguments) into
   one in fn-pre form for k arguments, with the precondition \x0 ... . T *)
fun to_fn_pre_T k th =
  CONV_RULE (RAND_CONV (RATOR_CONV (REWR_CONV (SYM (fst (fn_pre_lemmas k))))))
    th

(* the certificate thx with the invariant And a P, where thx has invariant a
   and P is applied to the term of thx *)
fun and_intro P thx =
  MATCH_MP Eval_And_intro thx |> ISPEC P
  |> CONV_RULE (LAND_CONV (RAND_CONV (TRY_CONV LIST_BETA_CONV)))
  |> undisch_trivial

(* specialises the invariant FUN_FORALL x. p x of th to p y *)
fun spec_fun_forall y th =
  if is_FUN_FORALL (inv_of th) then let
    (* the type variables of the lemma must not clash with those of y *)
    val lemma = Eval_FUN_FORALL_SPEC
    val lemma = INST_TYPE (map (fn a => a |-> gen_tyvar ())
                             (type_vars_in_term (concl lemma))) lemma
    in ho_match_mp (ISPEC y lemma) th end
    |> CONV_RULE (RAND_CONV (RATOR_CONV beta_norm_conv))
  else th

(* as MY_MATCH_MP, but with higher-order matching, which is needed for the
   preconditions in fn-pre forms of invariants; the preconditions of the
   parameters of the functions being translated are not instantiated *)
fun HO_MY_MATCH_MP th1 th2 = MY_MATCH_MP th1 th2 handle HOL_ERR _ => let
  val tm1 = fst (dest_imp (concl th1))
  val fixed = HOLset.fromList Term.compare (map snd (get_fn_pres ()))
  (* ho_match_term can fail with exceptions other than HOL_ERR *)
  val (s,i) = ho_match_term [] fixed tm1 (concl th2)
              handle Interrupt => raise Interrupt
                   | _ => failwith "HO_MY_MATCH_MP: no match"
  val th1 = INST s (INST_TYPE i th1)
  val ant = fst (dest_imp (concl th1))
  val e1 = beta_norm_conv ant
  val e2 = beta_norm_conv (concl th2)
  val _ = aconv (rhs (concl e1)) (rhs (concl e2)) orelse
          failwith "HO_MY_MATCH_MP: no match"
  val res = MP th1 (EQ_MP (TRANS e2 (SYM e1)) th2)
            |> CONV_RULE (RAND_CONV (RATOR_CONV beta_norm_conv))
  (* the instantiated preconditions are beta-reduced in the assumptions *)
  fun is_redex t = is_comb t andalso is_abs (rator t)
  fun norm_hyp (h,th) =
    if can (find_term is_redex) h then
      th |> DISCH h |> CONV_RULE (LAND_CONV beta_norm_conv) |> undisch_trivial
    else th
  in foldl norm_hyp res (hyp res) end

(* replaces the assumptions of th that are conjunctions by their conjuncts *)
fun split_conj_hyps th =
  case List.find is_conj (hyp th) of
    NONE => th
  | SOME h => let
      val (l,r) = dest_conj h
      in split_conj_hyps (PROVE_HYP (CONJ (ASSUME l) (ASSUME r)) th) end

(* the number of parameters with Eq invariants at the start of inv *)
fun count_Eq_args inv = let
  val (a,b) = dest_Arrow inv
  val _ = dest_Eq a
  in 1 + count_Eq_args b end handle HOL_ERR _ => 0

(* whether tm is a partial application of a previously translated function
   whose certificate has a precondition on its remaining parameters: the
   translation of such a term would keep those parameters (Eq invariants), so
   it is eta-expanded instead *)
fun needs_eta tm =
  can dom_rng (type_of tm) andalso
  (let
     val (h,args) = strip_comb tm
     val _ = is_const h orelse failwith "needs_eta"
     val th = get_cert (get_bare_v_thm h)
     val c = concl th
     val inv = if is_Eval c then inv_of th else c |> rator |> rator
   in not (null (hyp th)) andalso count_Eq_args inv > length args end
   handle HOL_ERR _ => false)

(* moves lambdas out of pair cases, e.g. a paired lambda \(a,b) (c,d). t,
   which is \x. case x of (a,b) => \y. case y of (c,d) => t, becomes
   \x y. case x of (a,b) => case y of (c,d) => t, so that a precondition of t
   can be given at the last argument *)
local
  val pair_case_tm = prim_mk_const {Thy="pair",Name="pair_CASE"}
  fun dest_pair_case tm = let
    val (c,args) = strip_comb tm
    in if same_const c pair_case_tm andalso length args = 2
       then (hd args, el 2 args) else failwith "dest_pair_case" end
  fun pull_conv tm = let
    val (p,f) = dest_pair_case tm
    val (a,f1) = dest_abs f
    val (b,f2) = dest_abs f1
    val (y,body) = dest_abs f2
    val y1 = variant (free_vars tm @ [a,b]) y
    val f' = mk_abs (a, mk_abs (b, subst [y |-> y1] body))
    val tm' = mk_abs (y1, mk_icomb (mk_icomb (pair_case_tm, p), f'))
    val th = (REWR_CONV pair_CASE_ABS THENC
              ABS_CONV (RAND_CONV (ABS_CONV (ABS_CONV LIST_BETA_CONV)))) tm
    in TRANS th (ALPHA (rhs (concl th)) tm') end
in
  fun pull_abs_conv tm =
    if is_abs tm then ABS_CONV pull_abs_conv tm
    else if can dest_pair_case tm andalso
            can (dest_abs o snd o dest_abs) (rand tm) then
      (RAND_CONV (ABS_CONV (ABS_CONV pull_abs_conv)) THENC
       (fn tm => if can pull_conv tm
                 then (pull_conv THENC ABS_CONV pull_abs_conv) tm
                 else ALL_CONV tm)) tm
    else ALL_CONV tm
end

(* the precondition variables of the certificate th of a previously
   translated function, and its Eq parameters: these are renamed to fresh
   variables, so that they do not clash with the variables of the current
   translation *)
fun rename_v_thm_vars th = let
  val c = concl th
  val fvs = free_vars c
  val eq_args = find_terms (can dest_Eq) c |> map rand
  val pres = find_terms (can dest_And) c
             |> map (fn t => repeat rator (snd (dest_And t)))
  val vs = op_mk_set aconv (filter (fn v => is_var v andalso tmem v fvs)
                                   (eq_args @ pres))
  in INST (map (fn v => v |-> genvar (type_of v)) vs) th end

(* the invariant inv without And and FUN_FORALL, for matching invariants in
   fn-pre form against plain invariants *)
fun erase_fn_pre tm =
  if is_FUN_FORALL tm then erase_fn_pre (snd (dest_abs (rand tm))) else
  case total dest_And tm of
    SOME (a,_) => erase_fn_pre a
  | NONE => if is_comb tm then
              mk_comb (erase_fn_pre (rator tm), erase_fn_pre (rand tm))
            else tm

fun is_word_literal tm =
  if wordsSyntax.is_word_type (type_of tm) andalso
     wordsSyntax.is_n2w tm
  then numSyntax.is_numeral (rand tm)
  else false

val Num_ABS_pat = Eval_Num_ABS |> concl |> rand |> rand |> rand
val PtrEq_pat = Eval_PtrEq |> concl |> rand |> rand |> rand |> rand
                         |> dest_cond |> #1

fun starts_with_ptr_eq tm =
  if is_conj tm then starts_with_ptr_eq (fst (dest_conj tm))
  else can (match_term PtrEq_pat) tm

fun discharge_ptr_eq_pre th = let
  val th = CONV_RULE ((RATOR_CONV o RAND_CONV) (REWRITE_CONV [ptr_eq_def])) th
  val cond = th |> concl |> dest_imp |> fst
  in MP th (EQT_ELIM (QCONV (SIMP_CONV (srw_ss()) []) cond))
     handle HOL_ERR _ =>
       th |> CONV_RULE ((RATOR_CONV o RAND_CONV)
               (REWR_CONV (GSYM (SPEC_ALL PRECONDITION_def))))
          |> UNDISCH
  end

val int_of_num_o_pat = Eval_int_of_num_o |> concl |> rand |> rand |> rand
val o_int_of_num_pat = Eval_o_int_of_num |> concl |> rand |> rand |> rand

fun dest_word_binop tm =
  if wordsSyntax.is_word_and tm then Eval_word_and else
  if wordsSyntax.is_word_add tm then Eval_word_add else
  if wordsSyntax.is_word_or  tm then Eval_word_or  else
  if wordsSyntax.is_word_xor tm then Eval_word_xor else
  if wordsSyntax.is_word_sub tm then Eval_word_sub else
  if wordsSyntax.is_word_lo tm  then Eval_word_lo else
  if wordsSyntax.is_word_ls tm  then Eval_word_ls else
  if wordsSyntax.is_word_hi tm  then Eval_word_hi else
  if wordsSyntax.is_word_hs tm  then Eval_word_hs else
  if is_eq tm                   then Eval_word_eq else
    failwith("not a word binop")

(* Reduce encoded shift counts to concrete word literals in generated code. *)
val word_shift_rewrites =
  [shift_count8_def, shift_count64_def, shift_distinct,
   word_size_distinct, ONCE_REWRITE_RULE [EQ_SYM_EQ] word_size_distinct];

(* Simplifies the code in the conclusion of a lemma about a word operation, and
   the lemma's preconditions, i.e. the assumptions that are not about Eval *)
fun word_lemma_conv tm =
  if is_imp_only tm then let
    val is_pre = not (can (find_term is_Eval) (fst (dest_imp_only tm)))
    in ((if is_pre then LAND_CONV wordsLib.WORD_CONV else ALL_CONV)
        THENC RAND_CONV word_lemma_conv) tm end
  else RATOR_CONV wordsLib.WORD_CONV tm;

(* The lemmas about word operations are simplified for specific word sizes and
   shift amounts. This is done once, before the lemmas are used, because
   simplification of the results would traverse all of the generated code. *)
local
  val compare = pair_compare (String.compare,
                  pair_compare (list_compare Type.compare, list_compare Term.compare))
  val cache = ref (Redblackmap.mkDict compare
                   : (string * (hol_type list * term list), thm) Redblackmap.dict)
in
  fun get_word_lemma name dims args mk_lemma = let
    val key = (name,(dims,args))
    in case Redblackmap.peek (!cache,key) of
         SOME th => th
       | NONE => let
           val th = mk_lemma ()
           val _ = (cache := Redblackmap.insert (!cache,key,th))
           in th end end
end

fun dest_word_shift tm =
  if wordsSyntax.is_word_lsl tm then Eval_word_lsl else
  if wordsSyntax.is_word_lsr tm then Eval_word_lsr else
  if wordsSyntax.is_word_asr tm then Eval_word_asr else
  if wordsSyntax.is_word_ror tm then Eval_word_ror else
    failwith("not a word shift")

fun dest_word_shift_bv tm =
  if wordsSyntax.is_word_lsl_bv tm then Eval_word_lsl_bv else
  if wordsSyntax.is_word_lsr_bv tm then Eval_word_lsr_bv else
  if wordsSyntax.is_word_asr_bv tm then Eval_word_asr_bv else
    failwith("not a variable-length word shift")

(*
val tm = rhs
val tm = rhs_tm
val tm = ``case v3 of (v2,v1) => QSORT v7 v2 ++ [v6] ++ QSORT v7 v1``
val tm = sortingTheory.PARTITION_DEF |> SPEC_ALL |> concl |> rhs
val tm = def |> SPEC_ALL |> concl |> rand
*)

(* slightly more generous than binary_ieeeSyntax.dest_floating_point which
   insists on the record fields in the exp-sign-signif order *)
fun is_float_literal tm =
    let val (ty, alist) = TypeBase.dest_record tm
        val _ = ty = float64_ty orelse raise ERR "" ""
        val _ = Listsort.sort String.compare (map #1 alist) =
                ["Exponent", "Sign", "Significand"] orelse raise ERR "" ""
    in
      List.all (wordsSyntax.is_word_literal o #2) alist
    end handle HOL_ERR _ => false

(* Runtime shape assertions: assert_shape sa x is translated to Assert exp sa.
   The proof obligation, that the refinement invariant of x guarantees the shape,
   is proved by recursion on the shape for AnyA, PrimA, TupleA (pairs) and
   ListA over the basic refinement invariants. *)
val assert_shape_tm = prim_mk_const {Thy = "ml_translator", Name = "assert_shape"}

fun is_assert_shape tm = let
  val (f, args) = strip_comb tm
  in same_const f assert_shape_tm andalso length args = 2 end
  handle HOL_ERR _ => false

val check_shape_base_lemmas =
  [check_shape_AnyA, INT_check_shape, NUM_check_shape, BOOL_check_shape,
   CHAR_check_shape, STRING_TYPE_check_shape]

fun id_name tm =
  if is_comb tm andalso is_comb (rator tm) then id_name (rand tm) (* Long *)
  else rand tm (* Short *)

(* returns a theorem !x v. inv x v ==> check_shape c dsa v, where dsa is sa
   with constructor names replaced by the translator's constructor names; the
   theorem may have lookup_cons hypotheses, like translated constructors *)
fun prove_check_shape c inv sa = let
  val (f, args) = strip_comb sa
  val name = fst (dest_const f) handle HOL_ERR _ => ""
  in
    if name = "ListA" then let
      val (th, dsa) = prove_check_shape c (rand inv) (hd args)
      in (MATCH_MP LIST_TYPE_check_shape th, mk_comb (f, dsa)) end
    else if name = "TupleA" then let
      val (sas, sa_ty) = listSyntax.dest_list (hd args)
      val (_, invs) = strip_comb inv
      val _ = (length sas = 2 andalso length invs = 2) orelse failwith "TupleA"
      val (th1, dsa1) = prove_check_shape c (el 1 invs) (el 1 sas)
      val (th2, dsa2) = prove_check_shape c (el 2 invs) (el 2 sas)
      in (MATCH_MP (MATCH_MP PAIR_TYPE_check_shape th1) th2,
          mk_comb (f, listSyntax.mk_list ([dsa1, dsa2], sa_ty))) end
    else if name = "ConsA" then let
      val cn = el 1 args
      val cname = id_name cn
      val ty = fst (dom_rng (type_of inv))
      val (_, inv_def, conses, _) = lookup_type_thms ty
      val assums = conses
        |> map (fn (_, th) => list_dest dest_conj (fst (dest_imp (concl th))))
        |> List.concat |> filter is_eq
      (* the CakeML name may differ from the HOL constructor's name, which
         the translator records in the name of the constructor variable *)
      val hol_suffix = "%%" ^ mlstringSyntax.dest_mlstring cname ^ "%%"
      fun matches tm = let
        val (_, stamp) = pairSyntax.dest_pair (rand (rhs tm))
        val (sname, _, _) = dest_TypeStamp stamp
        val vname = fst (dest_var (tm |> lhs |> rator |> rand))
                    handle HOL_ERR _ => ""
        in aconv sname cname orelse String.isSuffix hol_suffix vname end
        handle HOL_ERR _ => false
      val assum = first matches assums
      val cv = assum |> lhs |> rator |> rand
      val dsa = mk_comb (f, cv)
      val goal = ``!x v. ^inv x v ==> check_shape ^c ^dsa v``
      val th = TAC_PROOF (([assum], goal),
        rpt strip_tac
        \\ fs [lookup_cons_def]
        \\ irule check_shape_ConsA
        \\ first_assum (irule_at Any)
        \\ Cases_on `x` \\ fs [inv_def]
        \\ simp [semanticPrimitivesTheory.same_type_def,
                 semanticPrimitivesTheory.same_ctor_def])
      in (th, dsa) end
    else let
      val goal = ``!x v. ^inv x v ==> check_shape ^c ^sa v``
      in (TAC_PROOF (([], goal), METIS_TAC check_shape_base_lemmas), sa) end
  end handle HOL_ERR _ =>
    failwith ("assert_shape: unable to prove that the refinement invariant " ^
              term_to_string inv ^ " guarantees the shape " ^ term_to_string sa)

(******************************************************************************

  hol2deep: the translation of terms

******************************************************************************)

(* allow: whether the result may have an invariant in fn-pre form; this is
   the case for function applications and their arguments *)
fun hol2deep ctxt tm = hol2deep_allow false ctxt tm

and hol2deep_allow allow ctxt tm = (
  (* variables *)
  if is_var tm then let
    val (name,ty) = dest_var tm
    val inv = get_var_inv tm
    val str = mlstringSyntax.mk_mlstring name
    val result = ASSUME (mk_Eval(env_tm,
                       astSyntax.mk_Ident(astSyntax.mk_Short(str)),
                       mk_comb(inv,tm)))
    val result = if allow then result else to_plain result
    in check_inv "var" tm result end else
  (* constants *)
  if tm ~~ oneSyntax.one_tm then Eval_Val_UNIT else
  if numSyntax.is_numeral tm then SPEC tm Eval_Val_NUM else
  if intSyntax.is_int_literal tm then SPEC tm Eval_Val_INT else
  if is_word_literal tm andalso word_ty_ok (type_of tm) then let
    val dim = wordsSyntax.dim_of tm
    val result = SPEC tm (INST_TYPE [alpha|->dim] Eval_Val_WORD)
                 |> CONV_RULE (RATOR_CONV wordsLib.WORD_CONV)
                 |> (fn th => MP th TRUTH)
                 |> CONV_RULE (RATOR_CONV wordsLib.WORD_CONV)
    in check_inv "word_literal" tm result end else
  if stringSyntax.is_char_literal tm then SPEC tm Eval_Val_CHAR else
  if is_float_literal tm then
    let
      val th0 = SPEC tm Eval_Val_FLOAT64
    in
      CONV_RULE
        (LAND_CONV
           (RAND_CONV
              (RAND_CONV (REWR_CONV machine_ieeeTheory.float_to_fp64_def THENC
                          EVAL))))
        th0
    end else
  if mlstringSyntax.is_mlstring_literal tm then
    SPEC tm Eval_Val_STRING else
  if use_hol_string_type () andalso can stringSyntax.fromHOLstring tm then
    SPEC tm Eval_HOL_STRING_LITERAL else
  if (Teq tm) then Eval_Val_BOOL_T else
  if (Feq tm) then Eval_Val_BOOL_F else
  if (tm ~~ TRUE) then Eval_Val_BOOL_TRUE else
  if (tm ~~ FALSE) then Eval_Val_BOOL_FALSE else
  (* runtime shape assertion *)
  if is_assert_shape tm then let
    val (_, args) = strip_comb tm
    val sa = el 1 args
    val x = el 2 args
    val th = hol2deep ctxt x
    val inv = concl th |> rand |> rator
    val (shape_th, _) = prove_check_shape ``(^env_tm).c`` inv sa
    val result = MATCH_MP (SPEC sa Eval_Assert) (CONJ th (SPEC x shape_th))
    in check_inv "assert_shape" tm result end else
  (* data-type constructor: as for case expressions below, a failure in
     the translation of an argument is the error to report *)
  case (case total_hol_err cons_for tm of
          NONE => NONE
        | SOME cons_th => inst_cons_thm cons_th tm (hol2deep ctxt)) of
    SOME result => result
  | NONE =>
  (* data-type pattern-matching: once the term is recognised as a case
     expression, a failure in one of its arms is the error to report *)
  case total_hol_err inst_case_thm_for tm of
    SOME case_th => inst_case_thm case_th tm (hol2deep ctxt)
  | NONE =>
  (* recursive pattern *)
  if can match_rec_pattern tm then let
    val (lhs,fname,pre_var) = match_rec_pattern tm
    fun dest_args tm = rand tm :: dest_args (rator tm) handle HOL_ERR _ => []
    val xs = dest_args tm
    val f = repeat rator lhs
    val str = mlstringSyntax.mk_mlstring fname
    (* the arguments for parameters with preconditions get invariants in
       fn-pre form, and their preconditions are arguments of pre *)
    fun arg_th (x,p) =
      case fn_pre_of p of
        NONE => (hol2deep ctxt x, NONE)
      | SOME pv => let
          val k = length (fst (strip_fun (type_of p)))
          val th = fit_arity ctxt k x I (translate_arg ctxt x)
          in (th, SOME (pv |-> fst (dest_fn_pre (inv_of th)))) end
    val arg_ths = map arg_th (zip xs (dest_args lhs))
    fun mk_fix (tm,(th,pre_s)) = let
      val inv = if isSome pre_s then inv_of th else get_type_inv (type_of tm)
      in mk_Eq(inv,tm) end
    fun mk_arrow x y = mk_Arrow(x,y)
    fun mk_inv [] res = res
      | mk_inv (x::xs) res = mk_inv xs (mk_arrow (mk_fix x) res)
    val inv = mk_inv (zip xs arg_ths) (get_type_inv (type_of tm))
    val ss = fst (match_term lhs tm)
    val pre = subst (ss @ List.mapPartial snd arg_ths) pre_var
    val pre_imp = mk_PreImp(pre, mk_Eval(env_tm,
                                         astSyntax.mk_Ident(astSyntax.mk_Short(str)),
                                         mk_comb(inv,f)))
    val h = ASSUME pre_imp
            |> RW [PreImp_def] |> UNDISCH
    val ys = map (fn (th,_) => MATCH_MP Eval_Eq th) arg_ths
    fun apply_arrow hyp [] = hyp
      | apply_arrow hyp (x::xs) =
          MATCH_MP (MATCH_MP Eval_Arrow (apply_arrow hyp xs)) x
    val result = apply_arrow h ys
    in check_inv "rec_pattern" tm result end else
  (* previously translated term *)
  let
    val th = lookup_abs_v_thm tm |> rename_v_thm_vars
    val inv = get_type_inv (type_of tm)
    val target = mk_comb(inv,tm)
    val res = th |> UNDISCH_ALL |> concl |> rand
    val (ss,ii) = match_term res target handle HOL_ERR _ =>
                  match_term (rm_fix res) (rm_fix target) handle HOL_ERR _ =>
                  match_term (erase_fn_pre (rm_fix res)) (rm_fix target)
                  handle HOL_ERR _ => ([],[])
    val result = INST ss (INST_TYPE ii th)
  in check_inv "lookup_abs_v_thm" tm result end handle NotFoundVThm _ =>
  (* previously translated term *)
  let
    val th = lookup_v_thm tm handle HOL_ERR _ => raise NotFoundVThm tm
    val _ = check_no_ind_assum tm th
    val th = rename_v_thm_vars th
    val res = th |> UNDISCH_ALL |> concl |> rand
    val inv = get_type_inv (type_of tm)
    val target = mk_comb(inv,tm)
    val (ss,ii) = match_term res target handle HOL_ERR _ =>
                  match_term (rm_fix res) (rm_fix target) handle HOL_ERR _ =>
                  match_term (erase_fn_pre (rm_fix res)) (rm_fix target)
                  handle HOL_ERR _ =>
                  let
                    val new_target = subst [HOL_STRING_TYPE |-> get_term "list-type-char"] target
                  in
                    match_term res new_target handle HOL_ERR _ =>
                    match_term (erase_fn_pre (rm_fix res)) (rm_fix new_target)
                  end handle HOL_ERR _ => ([],[])
    val result = INST ss (INST_TYPE ii th)
    in check_inv "lookup_v_thm" tm result end handle NotFoundVThm _ =>
  (* previously translated term *)
  if can lookup_eval_thm tm then let
    val th = lookup_eval_thm tm
    val inv = hol2deep ctxt (mk_var("v",type_of tm)) |> concl |> rand |> rator
    val pat = th |> concl |> rand |> rator
    val (ss,ii) = match_term pat inv
    val result = INST ss (INST_TYPE ii th)
    in check_inv "lookup_eval_thm" tm result end else
  (* built-in operations with four arguments *)
  if can dest_builtin_quadop tm then let
    val (p,x1,x2,x3,x4,lemma) = dest_builtin_quadop tm
    val th1 = hol2deep ctxt x1
    val th2 = hol2deep ctxt x2
    val th3 = hol2deep ctxt x3
    val th4 = hol2deep ctxt x4
    val result =
      MATCH_MP (MATCH_MP (MATCH_MP (MATCH_MP lemma th1) (UNDISCH_ALL th2))
        (UNDISCH_ALL th3)) (UNDISCH_ALL th4) |> UNDISCH_ALL
    in check_inv "quadop" tm result end else
  (* built-in ternary operations *)
  if can dest_builtin_terop tm then let
    val (p,x1,x2,x3,lemma) = dest_builtin_terop tm
    val th1 = hol2deep ctxt x1
    val th2 = hol2deep ctxt x2
    val th3 = hol2deep ctxt x3
    val result = MATCH_MP (MATCH_MP (MATCH_MP lemma th1) (UNDISCH_ALL th2)) (UNDISCH_ALL th3) |> UNDISCH_ALL
    in check_inv "terop" tm result end else
  (* equality: n = 0 *)
  if can (match_term (get_term "n = 0")) tm then let
    val x1 = fst (dest_eq tm)
    val th1 = hol2deep ctxt x1
    val result = MATCH_MP Eval_NUM_EQ_0 th1
    in check_inv "num_eq_0" tm result end else
  (* equality: 0 = n *)
  if can (match_term (get_term "0 = n")) tm then let
    val x1 = snd (dest_eq tm)
    val th1 = hol2deep ctxt x1
    val result = MATCH_MP (GSYM Eval_NUM_EQ_0) th1
    in check_inv "0_eq_num" tm result end else
  (* built-in binary operations *)
  if can dest_builtin_binop tm then let
    val (p,x1,x2,lemma) = dest_builtin_binop tm
    val th1 = hol2deep ctxt x1
    val th2 = hol2deep ctxt x2
    val result = MATCH_MP (MATCH_MP lemma th1) (UNDISCH_ALL th2) |> UNDISCH_ALL
    in check_inv "binop" tm result end else
  (* built-in unary operations *)
  if can dest_builtin_monop tm then let
    val (p,x1,lemma) = dest_builtin_monop tm
    val th1 = hol2deep ctxt x1
    val result = MATCH_MP lemma th1 |> UNDISCH_ALL
    in check_inv "monop" tm result end else
  (* equality (but not word equality) *)
  if is_eq tm andalso not (word_ty_ok (type_of (rand tm))) then let
    val (x1,x2) = dest_eq tm
    val th1 = hol2deep ctxt x1
    val th2 = hol2deep ctxt x2
    val result = MATCH_MP Eval_Equality (CONJ th1 th2) |> UNDISCH
    in check_inv "equal" tm result end else
  (* and, or *)
  if is_conj tm then let
    val (x1,x2) = dest_conj tm
    val th1 = hol2deep ctxt x1
    val th2 = hol2deep ctxt x2
    val th = MATCH_MP Eval_And (LIST_CONJ [D th1, D th2])
    val result = UNDISCH th
    in check_inv "and" tm result end else
  if is_disj tm then let
    val (x1,x2) = dest_disj tm
    val th1 = hol2deep ctxt x1
    val th2 = hol2deep ctxt x2
    val th = MATCH_MP Eval_Or (LIST_CONJ [D th1, D th2])
    val result = UNDISCH th
    in check_inv "or" tm result end else
  (* if ptr_eq x y /\ ... then t1 else t2: the proof obligation
     guard ==> t1 = t2 is proved by simp if possible, otherwise it becomes
     a precondition *)
  if is_cond tm andalso starts_with_ptr_eq (#1 (dest_cond tm)) then let
    val (c,t1,t2) = dest_cond tm
    val th1 = ptr_eq_guard ctxt c
    val th3 = hol2deep ctxt t1
    val th4 = hol2deep ctxt t2
    val result = MATCH_MP Eval_PtrEq_If (LIST_CONJ [D th1, D th3, D th4])
                 |> discharge_ptr_eq_pre |> UNDISCH
    in check_inv "ptr_eq" tm result end else
  (* if statements *)
  if is_cond tm then
    if is_precond (tm |> rator |> rator |> rand) then let
      val (x1,x2,x3) = dest_cond tm
      val th2 = hol2deep ctxt x2
      val lemma = IF_TAKEN |> SPEC x1 |> ISPEC x2 |> SPEC x3 |> UNDISCH |> SYM
      val result = th2 |> CONV_RULE ((RAND_CONV o RAND_CONV) (K lemma))
      in check_inv "if" tm result end
    else let
      val (x1,x2,x3) = dest_cond tm
      val th1 = hol2deep ctxt x1
      val th2 = hol2deep ctxt x2
      val th3 = hol2deep ctxt x3
      val th = MATCH_MP Eval_If (LIST_CONJ [D th1, D th2, D th3])
      val result = UNDISCH th
      in check_inv "if" tm result end else
  (* Num (ABS i) *)
  if can (match_term Num_ABS_pat) tm then let
    val x1 = tm |> rand |> rand
    val th1 = hol2deep ctxt x1
    val result = MATCH_MP Eval_Num_ABS th1
    in check_inv "num_abs" tm result end else
  (* Num i *)
  if intSyntax.is_Num tm then let
    val x1 = tm |> rand
    val th1 = hol2deep ctxt x1
    val result = MATCH_MP Eval_Num th1 |> UNDISCH_ALL
    in check_inv "num" tm result end else
  (* n2w 'a word for known 'a *)
  if wordsSyntax.is_n2w tm andalso word_ty_ok (type_of tm) then let
    val dim = wordsSyntax.dim_of tm
    val th1 = hol2deep ctxt (rand tm)
    val lemma = get_word_lemma "n2w" [dim] [] (fn () =>
                  INST_TYPE [alpha|->dim] Eval_n2w
                  |> REWRITE_RULE word_shift_rewrites
                  |> CONV_RULE wordsLib.WORD_CONV)
    val result = MATCH_MP lemma th1
    in check_inv "n2w" tm result end else
  (* i2w 'a word for known 'a *)
  if integer_wordSyntax.is_i2w tm andalso word_ty_ok (type_of tm) then let
    val dim = wordsSyntax.dim_of tm
    val th1 = hol2deep ctxt (rand tm)
    val lemma = get_word_lemma "i2w" [dim] [] (fn () =>
                  INST_TYPE [alpha|->dim] Eval_i2w
                  |> REWRITE_RULE word_shift_rewrites
                  |> CONV_RULE wordsLib.WORD_CONV)
    val result = MATCH_MP lemma th1
    in check_inv "i2w" tm result end else
  (* w2n 'a word for known 'a *)
  if wordsSyntax.is_w2n tm andalso word_ty_ok (type_of (rand tm)) then let
    val x1 = tm |> rand
    val dim = wordsSyntax.dim_of x1
    val th1 = hol2deep ctxt x1
    val lemma = get_word_lemma "w2n" [dim] [] (fn () =>
                  INST_TYPE [alpha|->dim] Eval_w2n
                  |> REWRITE_RULE word_shift_rewrites
                  |> CONV_RULE word_lemma_conv)
    val result = MATCH_MP lemma th1
    in check_inv "w2n" tm result end else
  (* w2i 'a word for known 'a *)
  if integer_wordSyntax.is_w2i tm andalso word_ty_ok (type_of (rand tm)) then let
    val x1 = tm |> rand
    val dim = wordsSyntax.dim_of x1
    val th1 = hol2deep ctxt x1
    val lemma = get_word_lemma "w2i" [dim] [] (fn () =>
                  INST_TYPE [alpha|->dim] Eval_w2i
                  |> REWRITE_RULE word_shift_rewrites
                  |> CONV_RULE word_lemma_conv)
    val result = MATCH_MP lemma th1
    in check_inv "w2i" tm result end else
  (* w2w 'a word for known 'a *)
  if wordsSyntax.is_w2w tm andalso word_ty_ok (type_of (rand tm))
                           andalso word_ty_ok (type_of tm) then let
    val x1 = tm |> rand
    val dim1 = wordsSyntax.dim_of tm
    val dim2 = wordsSyntax.dim_of x1
    val th1 = hol2deep ctxt x1
    val lemma = get_word_lemma "w2w" [dim1,dim2] [] (fn () => let
      val lemma = INST_TYPE [alpha|->dim1,beta|->dim2]Eval_w2w
                    |> REWRITE_RULE word_shift_rewrites
      val h = lemma |> concl |> dest_imp |> fst
      val h_thm = EVAL h
      val lemma = REWRITE_RULE [h_thm] lemma
      val _ = Teq (rand (concl h_thm)) orelse failwith "false pre for w2w"
      in lemma |> SIMP_RULE std_ss [LET_THM]
               |> CONV_RULE (RAND_CONV (RATOR_CONV wordsLib.WORD_CONV))
               |> REWRITE_RULE word_shift_rewrites end)
    val result = MATCH_MP lemma th1
    in check_inv "w2w" tm result end else
  (* word_add, _and, _or, _xor, _sub *)
  if can dest_word_binop tm andalso word_ty_ok (type_of (rand tm)) then let
    val dim = wordsSyntax.dim_of (rand tm)
    val name = tm |> repeat rator |> dest_const |> fst
    val lemma = get_word_lemma name [dim] [] (fn () =>
                  dest_word_binop tm |> INST_TYPE [alpha|->dim] |> CONV_RULE word_lemma_conv)
    val th1 = hol2deep ctxt (tm |> rator |> rand)
    val th2 = hol2deep ctxt (tm |> rand)
    val result = MATCH_MP lemma (CONJ th1 th2)
    in check_inv "word_binop" tm result end else
  (* word_lsl, _lsr, _asr, _ror *)
  if can dest_word_shift tm andalso word_ty_ok (type_of tm) then let
    val n = tm |> rand
    in if numSyntax.is_numeral n then let
    val dim = wordsSyntax.dim_of tm
    val name = tm |> repeat rator |> dest_const |> fst
    val lemma = get_word_lemma name [dim] [n] (fn () =>
                  dest_word_shift tm |> SPEC n
                  |> SIMP_RULE std_ss (LET_THM :: word_shift_rewrites)
                  |> INST_TYPE [alpha|->dim]
                  |> CONV_RULE word_lemma_conv |> REWRITE_RULE word_shift_rewrites
                  |> CONV_RULE word_lemma_conv |> REWRITE_RULE word_shift_rewrites)
    val th1 = hol2deep ctxt (tm |> rator |> rand)
    val result = MATCH_MP lemma th1
    in check_inv "word_shift" tm result end else let
    val dim = wordsSyntax.dim_of tm
    val (lemma, count_def, lookup_def) =
      if dim = ``:8`` then
        (Eval_word_shift8, shift_count8_def, shift8_lookup_def)
      else if dim = ``:64`` then
        (Eval_word_shift64, shift_count64_def, shift64_lookup_def)
      else failwith "variable word shifts require word8 or word64"
    val sh = if wordsSyntax.is_word_lsl tm then ``Lsl`` else
             if wordsSyntax.is_word_lsr tm then ``Lsr`` else
             if wordsSyntax.is_word_asr tm then ``Asr`` else ``Ror``
    val lemma = INST [mk_var ("sh", type_of sh) |-> sh,
                      mk_var ("n", numSyntax.num) |-> n] lemma
                  |> REWRITE_RULE
                       [count_def, lookup_def, shift_case_def, shift_distinct, MIN_DEF]
    val count = lemma |> concl |> dest_imp |> fst |> dest_conj |> snd
                      |> rand |> rand
    val th1 = hol2deep ctxt (tm |> rator |> rand)
    val th2 = hol2deep ctxt count
                |> PROVE_HYP (EQT_ELIM (EVAL ``PRECONDITION (8 <> 0n)``))
                |> PROVE_HYP (EQT_ELIM (EVAL ``PRECONDITION (64 <> 0n)``))
    val result = MATCH_MP lemma (CONJ th1 th2)
    in check_inv "variable_word_shift" tm result end end else
  (* word_lsl_bv, _lsr_bv, _asr_bv *)
  if can dest_word_shift_bv tm andalso word_ty_ok (type_of tm) then let
    val dim = wordsSyntax.dim_of tm
    val name = tm |> repeat rator |> dest_const |> fst
    val lemma = get_word_lemma name [dim] [] (fn () =>
                  dest_word_shift_bv tm |> SIMP_RULE std_ss [LET_THM]
                  |> INST_TYPE [alpha|->dim]
                  |> CONV_RULE word_lemma_conv |> REWRITE_RULE word_shift_rewrites
                  |> CONV_RULE word_lemma_conv |> REWRITE_RULE word_shift_rewrites)
    val th1 = hol2deep ctxt (tm |> rator |> rand)
    val th2 = hol2deep ctxt (tm |> rand)
    val result = MATCH_MP (MATCH_MP lemma th1) th2
    in check_inv "word_shift_bv" tm result end else
  (* word_ror_bv (only for word8 and word64) *)
  if wordsSyntax.is_word_ror_bv tm andalso
     (wordsSyntax.dim_of tm = ``:8`` orelse
      wordsSyntax.dim_of tm = ``:64``) then let
    val th1 = hol2deep ctxt (tm |> rator |> rand)
    val th2 = hol2deep ctxt (tm |> rand)
    val th3 = MATCH_MP (MATCH_MP Eval_word_ror_bv th1) th2
    val pre = th3 |> concl |> dest_imp |> fst
    val result = MP th3 (EQT_ELIM (EVAL pre))
                   |> CONV_RULE (RATOR_CONV wordsLib.WORD_CONV)
    in check_inv "word_ror_bv" tm result end else
  (* $& o f *)
  if can (match_term int_of_num_o_pat) tm then let
    val x1 = tm |> rand
    val th1 = hol2deep ctxt x1
    val result = MATCH_MP Eval_int_of_num_o th1
    in check_inv "int_of_num_o" tm result end else
  (* f o $& *)
  if can (match_term o_int_of_num_pat) tm then let
    val x1 = tm |> rator |> rand
    val th1 = hol2deep ctxt x1
    val result = MATCH_MP Eval_o_int_of_num th1
    in check_inv "o_int_of_num" tm result end else
  (* let expressions *)
  if can dest_let tm andalso is_abs (fst (dest_let tm)) then let
    val (x,y) = dest_let tm
    val (v,x) = dest_abs x
    val th1 = hol2deep ctxt y
    val th2 = hol2deep ctxt x
    val th2 = inst_Eval_env v th2
    val th2 = th2 |> GEN (mk_var("v",v_ty))
    val z = th1 |> concl |> rand |> rand
    val th2 = INST [v|->z] th2
    val result = MATCH_MP Eval_Let (CONJ th1 th2)
    in check_inv "let" tm result end else
  (* PMATCH *)
  if is_pmatch tm then let
   (*
     val tm = def |> SPEC_ALL |> concl |> rand
   *)
    val original_tm = tm
    val lemma = pmatch_preprocess_conv ctxt tm
    val tm = lemma |> concl |> rand
    val result = pmatch_hol2deep ctxt tm (hol2deep ctxt)
    val result = result |> CONV_RULE (RAND_CONV (RAND_CONV (K (GSYM lemma))))
    in check_inv "pmatch_hol2deep" original_tm result end else
  (* normal function applications *)
  if is_comb tm then let
    val (f,x) = dest_comb tm
    val thf = hol2deep_allow true ctxt f |> remove_primes |> spec_fun_forall x
    val thx = translate_arg ctxt x |> remove_primes
    val thx = force_remove_fix thx
    val th_arrow = MATCH_MP Eval_Arrow thf
    (* the invariant of the argument expected by thf *)
    val expected = th_arrow |> concl |> dest_imp |> fst |> rand |> rator
    fun apply thx =
      MATCH_MP th_arrow thx handle HOL_ERR _ =>
      HO_MY_MATCH_MP th_arrow thx handle HOL_ERR _ =>
      HO_MY_MATCH_MP th_arrow (MATCH_MP Eval_Eq thx)
    (* the argument with its precondition, or a function argument whose
       invariant is converted to the expected form *)
    fun apply_conv thx =
      case total dest_And expected of
        SOME (_,P) => apply (and_intro P (to_plain thx))
      | NONE =>
      apply thx handle HOL_ERR e =>
        if not (can dom_rng (type_of x)) then raise HOL_ERR e else let
          val exp0 = fst (dest_Eq expected) handle HOL_ERR _ => expected
          in case total dest_fn_pre exp0 of
               SOME (_,k) =>
                 apply (fit_arity ctxt k x (force_remove_fix o remove_primes)
                          thx)
             | NONE => apply (to_plain thx) end
    val result = apply_conv thx
                 handle HOL_ERR e =>
                   let (* patch up difference between HOL_STRING_TYPE and LIST_TYPE CHAR *)
                     val thx' = MATCH_MP Eval_HOL_STRING_DEST thx
                     val res = apply thx'
                     val _ = print "Warning: automatically added string EXPLODE "
                     val _ = print "due to HOL_STRING_TYPE\n"
                   in res end handle HOL_ERR _ =>
                     raise ERR "hol2deep" ("the translations of a function " ^
                       "and its argument do not fit together (" ^
                       message_of e ^ ")")
    val result = if allow then result else to_plain result
    in check_inv "comb" tm result end else
  (* lambda applications *)
  if is_abs tm then let
    val result =
      if allow then abs_with_pre ctxt tm else let
        val (v,x) = dest_abs tm
        val thx = hol2deep ctxt x
        in apply_Eval_Fun v thx false end
    in check_inv "abs" tm result end else
  if is_arb tm then let
    val inv = get_type_inv (type_of tm)
    val goal = mk_imp(mk_PRECONDITION F,
                      mk_Eval(env_tm,
                              astSyntax.mk_Raise(get_term "bind"),
                              mk_comb(inv,tm)))
    val result = auto_prove ctxt "hol2deep" (goal,SIMP_TAC std_ss [PRECONDITION_def]) |> UNDISCH
    in check_inv "arb" tm result end
  else raise (UnableToTranslate tm))
  handle e as HOL_ERR _ => (note_failed_subterm tm e; raise e)
       | e as UnsupportedType ty =>
           (note_failed_subterm tm (unsupported_type_error ty); raise e)

(* the translation of a function argument x: its invariant may be in fn-pre
   form; a partial application with a precondition is eta-expanded *)
and translate_arg ctxt x =
  if needs_eta x then let
    val y = variant (free_vars x) (mk_var ("x", fst (dom_rng (type_of x))))
    val th = hol2deep_allow true ctxt (mk_abs (y, mk_comb (x,y)))
    in CONV_RULE ((RAND_CONV o RAND_CONV) ETA_CONV) th end
  else hol2deep_allow true ctxt x

(* converts th, the translation of the function argument x, to fn-pre form
   for k arguments. If its precondition is placed at fewer arguments, e.g.
   for \x. f x where f x is a state function, x is translated again
   eta-expanded to k arguments, so that the precondition need not be forced
   for all inputs; post is applied to that new translation *)
and fit_arity ctxt k x post th =
  case total dest_fn_pre (inv_of th) of
    NONE => to_fn_pre_T k th
  | SOME (_,k1) =>
      if k1 = k then th else let
        val th2 = if k1 < k then post (eta_translate_arg ctxt k x)
                  else th
        in case total dest_fn_pre (inv_of th2) of
             SOME (_,k2) => if k2 = k then th2 else to_fn_pre_T k (to_plain th)
           | NONE => to_fn_pre_T k (to_plain th) end
        handle HOL_ERR _ => to_fn_pre_T k (to_plain th)

(* the translation of x eta-expanded to k arguments, for the term x *)
and eta_translate_arg ctxt k x = let
  val (bvs,b) = strip_abs x
  val _ = length bvs < k orelse failwith "eta_translate_arg"
  val tys = List.take (fst (strip_fun (type_of b)), k - length bvs)
  (* fresh names without primes, which remove_primes would strip *)
  fun fresh avoid i = if mem ("s" ^ Int.toString i) avoid
                      then fresh avoid (i+1) else "s" ^ Int.toString i
  fun mk_vars avoid [] = []
    | mk_vars avoid (ty::tys) = let val n = fresh avoid 0
                                in mk_var (n,ty) :: mk_vars (n::avoid) tys end
  val extra = mk_vars (map (fst o dest_var) (all_vars x)) tys
  val y = list_mk_abs (bvs @ extra, list_mk_comb (b, extra))
  val th = translate_arg ctxt y
  val t = th |> concl |> rand |> rand
  val c = QCONV (DEPTH_CONV ETA_CONV)
  in CONV_RULE ((RAND_CONV o RAND_CONV) (K (TRANS (c t) (SYM (c x))))) th end

(* the translation of a lambda in a position where its invariant may be in
   fn-pre form: the assumptions of the body that mention the bound
   variables become the precondition of the last bound variable; if the
   body is itself a function, e.g. a recursive call that returns a function,
   then this precondition is needed before the body's own arguments are
   given *)
and abs_with_pre ctxt tm0 = let
  val norm = QCONV pull_abs_conv tm0
  val tm = rhs (concl norm)
  val (vs,body) = strip_abs tm
  val thb = translate_arg ctxt body |> split_conj_hyps
  fun is_var_assum h =
    is_Eval h andalso astSyntax.is_Ident (#2 (dest_Eval h))
  fun mentions h = exists (fn v => free_in v h) vs
  fun pre_assums th =
    filter (fn h => mentions h andalso not (is_var_assum h)) (hyp th)
  val v_var = mk_var ("v",v_ty)
  in let
       (* inst_Eval_env leaves the term as (\v. body) v, but higher-order
          matching needs it beta-reduced *)
       val beta_term = CONV_RULE (RAND_CONV (RAND_CONV (RAND_CONV BETA_CONV)))
       (* the assumptions hs become the precondition of v *)
       fun fold_pre v hs th = let
         val ant = fst (dest_imp (concl th))
         val hc = list_mk_conj hs
         val th1 = foldl (fn ((h,hth),th) => PROVE_HYP hth th) (UNDISCH th)
                     (zip hs (CONJ_LIST (length hs) (ASSUME hc)))
         in th1 |> DISCH ant |> beta_term |> DISCH hc
                |> GEN v |> GEN v_var
                |> ho_match_mp Eval_Fun_And end
       (* the invariant of the body mentions v or is in fn-pre form *)
       fun forall_eq v th =
         th |> beta_term |> GEN v |> GEN v_var
            |> ho_match_mp Eval_Fun_ForallEq
            |> CONV_RULE (RAND_CONV (RATOR_CONV beta_norm_conv))
       (* higher-order matching can leave the invariant eta-expanded *)
       val eta_inv = CONV_RULE (RAND_CONV (RATOR_CONV
                       (QCONV (DEPTH_CONV ETA_CONV))))
       fun level (v,th) = let
         val th = inst_Eval_env v th |> split_conj_hyps
         val hs = pre_assums th
         val inv = th |> concl |> dest_imp |> snd |> rand |> rator
         in if not (null hs) then eta_inv (fold_pre v hs th)
            else if free_in v inv orelse can dest_fn_pre inv
            then eta_inv (forall_eq v th)
            else MATCH_MP Eval_Fun (GEN v_var (GEN v th)) end
       (* higher-order matching can eta-reduce the term *)
       val th = foldr level thb vs
       val t = th |> concl |> rand |> rand
       val eq = if aconv t tm then SYM norm else let
                  val c = QCONV (DEPTH_CONV ETA_CONV)
                  in TRANS (TRANS (c t) (SYM (c tm))) (SYM norm) end
       in if aconv t tm0 then th
          else CONV_RULE ((RAND_CONV o RAND_CONV) (K eq)) th end
  end

and ptr_eq_guard ctxt tm =
  if can (match_term PtrEq_pat) tm then let
    val th1 = hol2deep ctxt (rand (rator tm))
    val th2 = hol2deep ctxt (rand tm)
  in MATCH_MP Eval_PtrEq_test (CONJ th1 th2) |> UNDISCH end
  else if is_conj tm then let
    val (left,right) = dest_conj tm
  in MATCH_MP Eval_And_guard
       (CONJ (ptr_eq_guard ctxt left) (ptr_eq_guard ctxt right)) end
  else MATCH_MP Eval_Bool_guard (hol2deep ctxt tm)

fun translate_tm tm = hol2deep (Context.snapshot()) tm

fun hol2val tm = let
  val th_rhs = translate_tm tm
  val res = mk_comb(rand (concl th_rhs),mk_var("v",v_ty))
            |> EVAL |> SIMP_RULE std_ss [] |> concl |> rand |> rand
  in res end;

(******************************************************************************

  Preconditions

******************************************************************************)

(* the simplifier eta-reduces quantifiers, e.g. !y. P x y to $! (P x),
   which arise from the preconditions of function arguments; this expands
   them again *)
val quant_eta_expand_conv = let
  fun c tm = let
    val (q,f) = dest_comb tm
    val _ = (same_const q boolSyntax.universal orelse
             same_const q boolSyntax.existential) andalso not (is_abs f)
            orelse failwith "quant_eta_expand_conv"
    val ty = fst (dom_rng (type_of f))
    val x = variant (free_vars f) (mk_var ("x", ty))
    in RAND_CONV (K (SYM (ETA_CONV (mk_abs (x, mk_comb (f, x)))))) tm end
  in QCONV (DEPTH_CONV c) end

fun clean_precondition pre_def = let
  val th = SIMP_RULE (srw_ss()) [] pre_def
           |> CONV_RULE quant_eta_expand_conv
  val th = REWRITE_RULE [CONTAINER_def] th
  val th = rename_bound_vars_rule "v" (GEN_ALL th) |> SPEC_ALL
  in th end;

fun ex_rename_bound_vars_rule th = let
  val i = ref 0
  fun next_name orig = let
    val n = (i:= !i+1; "x" ^ int_to_string (!i))
    in if String.isSubstring " " orig then n else n ^ "_" ^ orig ^ "_" end
  fun next_var v = let
    val (name, ty) = dest_var v
    in mk_var(next_name name, ty) end
  fun next_alpha_conv tm = let
    val (v,_) = dest_abs tm
    val _ = not (String.isPrefix "x" (fst (dest_var v))) orelse fail()
    in ALPHA_CONV (next_var v) tm end handle HOL_ERR _ => NO_CONV tm
  in CONV_RULE (DEPTH_CONV next_alpha_conv) th end

(* raised when a translation that must not have a precondition would get
   one: the names of the functions and, if known, the preconditions *)
exception PreconditionGenerated of string list * term list

(* the error for PreconditionGenerated: fnames would get the preconditions
   pres; alt is the translation function to use instead *)
fun precondition_error origin fnames pres alt =
  ERR origin (fnames ^ " would get a precondition" ^
    (if null pres then ": " else
       ":\n\n  " ^ String.concatWith "\n  " (map term_to_string pres) ^
       "\n\n") ^ "translate with " ^ alt ^ " instead")

fun extract_precondition_non_rec allow_pre th pre_var =
  if not (is_imp (concl th)) then (th,NONE) else let
    val c = (REWRITE_CONV [CONTAINER_def,PRECONDITION_def] THENC
             ONCE_REWRITE_CONV [GSYM PRECONDITION_def] THENC
             SIMP_CONV (srw_ss()++ARITH_ss) [FALSE_def,TRUE_def] THENC
             quant_eta_expand_conv)
    val c = (RATOR_CONV o RAND_CONV) c
    val th = CONV_RULE c th
    val rhs = th |> concl |> dest_imp |> fst |> rand
    in if Teq rhs then
      (UNDISCH_ALL (SIMP_RULE std_ss [EVAL (mk_PRECONDITION T)] th),NONE)
    else let
    val _ = allow_pre orelse
            raise PreconditionGenerated
              ([pre_var |> repeat rator |> dest_var |> fst], [rhs])
    val def_tm = mk_eq(pre_var,rhs)
    val pre_def = quietDefine [ANTIQUOTE def_tm]
    val c = REWR_CONV (GSYM pre_def)
    val c = (RATOR_CONV o RAND_CONV o RAND_CONV) c
    val th = CONV_RULE c th |> UNDISCH_ALL
    val pre_def = clean_precondition pre_def
    in (th,SOME pre_def) end end

fun derive_split tm =
  (* the precondition of a function applied to a function argument whose
     precondition contains recursive calls *)
  if is_PRECONDITION tm andalso can (find_term is_PreImp) (rand tm) then
    derive_split (rand tm)
    |> CONV_RULE (RAND_CONV (fn t => SYM (SPEC t PRECONDITION_def)))
  else
  if can (match_term (PRE_IMP |> concl |> rand)) tm then let
    val m = fst (match_term (PRE_IMP |> concl |> rand) tm)
    in INST m PRE_IMP end else
  if can (match_term (PreImp_IMP_T |> concl |> rand)) tm then let
    val m = fst (match_term (PreImp_IMP_T |> concl |> rand) tm)
    in INST m PreImp_IMP_T end else
  if is_conj tm then let
    val (x1,x2) = dest_conj tm
    in MATCH_MP CONJ_IMP (CONJ (derive_split x1) (derive_split x2)) end else
  if is_imp tm then let
    val (x1,x2) = dest_imp tm
    val th1 = REFL x1
    val th2 = derive_split x2
    in MATCH_MP IMP_SPLIT (CONJ th1 th2) end else
  if is_forall tm then let
    val (v,body) = dest_forall tm
    val th = derive_split body
    val th = CONV_RULE (RAND_CONV (UNBETA_CONV v) THENC
               (RATOR_CONV o RAND_CONV) (BINOP_CONV (UNBETA_CONV v))) th
    in MATCH_MP FORALL_SPLIT (GEN v th) end else
  SPEC tm DEFAULT_IMP

(* allow_pre: whether a precondition may be defined; force_pre: whether a
   precondition is to be defined even if none is needed. Besides the
   certificates, this returns what is needed for proving them by induction on
   the precondition (see prove_by_pre_ind). *)
fun extract_precondition_rec allow_pre force_pre thms = let
(*
  val (fname,ml_fname,def,th) = hd thms
*)
  fun rephrase_pre (fname,ml_fname,def,th) = let
    val (lhs,_) = dest_eq (concl def)
    val pre_var = get_pre_var lhs fname
    val th = SIMP_RULE bool_ss [CONTAINER_NOT_ZERO] th
    val th = ex_rename_bound_vars_rule th
    val th = CONV_RULE ((RATOR_CONV o RAND_CONV)
               (REWRITE_CONV [GSYM AND_IMP_INTRO])) th
    val tm = concl th |> dest_imp |> fst
    val rw0 = ASSUME (get_term "remove lookup_cons")
    val tm0 = QCONV (REWRITE_CONV [rw0]) tm |> concl |> rand
    val rw1 = ASSUME (get_term "precond = T")
    val tm1 = QCONV (REWRITE_CONV [rw1]) tm0 |> concl |> rand
    val pat = Eval_def |> SPEC_ALL |> concl |> dest_eq |> fst
    val rw2 = ASSUME (list_mk_forall(free_vars pat,pat))
    val tm2 = QCONV (REWRITE_CONV [rw0,rw2,PreImp_def]) tm |> concl |> rand
    in (fname,ml_fname,def,th,pre_var,tm1,tm2,rw2) end
  val thms = map rephrase_pre thms
(*
val (fname,def,th,pre_var,tm1,tm2,rw2) = hd thms
*)
  (* check whether the precondition is T *)
  fun get_subst (fname,ml_fname,def,th,pre_var,tm1,tm2,rw2) = let
    val pre_v = repeat rator pre_var
    val true_pre = list_mk_abs ((dest_args pre_var), T)
    in pre_v |-> true_pre end
  val ss = map get_subst thms
  fun is_true_pre (fname,ml_fname,def,th,pre_var,tm1,tm2,rw2) =
    (Teq
     (tm2 |> subst ss
          |> QCONV (REWRITE_CONV [rw2,PreImp_def,PRECONDITION_def,CONTAINER_def] THENC SIMP_CONV (srw_ss()++ARITH_ss) [FALSE_def,TRUE_def])
          |> concl |> rand))
  val no_pre = every (map is_true_pre thms)
  val _ = no_pre orelse allow_pre orelse
          raise PreconditionGenerated (map #1 thms, [])

  (* if no pre then remove pre_var from thms *)
  in if no_pre andalso not force_pre then let
    fun remove_pre_var (fname,ml_fname,def,th,pre_var,tm1,tm2,rw2) =
    let
      val th5 = INST ss th
                |> SIMP_RULE bool_ss [PRECONDITION_EQ_CONTAINER]
                |> PURE_REWRITE_RULE [PreImp_def,PRECONDITION_def]
                |> CONV_RULE (DEPTH_CONV BETA_CONV THENC
                                (RATOR_CONV o RAND_CONV) (REWRITE_CONV []))

      in (fname,ml_fname,def,th5,NONE) end
    in (map remove_pre_var thms, NONE) end else let

(*
  val (fname,def,th,pre_var,tm1,tm2,rw2) = hd thms
*)
  fun separate_pre (fname,ml_fname,def,th,pre_var,tm1,tm2,rw2) = let
    val lemma = derive_split (th |> concl |> dest_imp |> fst)
    val lemma = MATCH_MP combine_lemma (CONJ lemma th)
                |> CONV_RULE ((RATOR_CONV o RAND_CONV)
                     (PURE_REWRITE_CONV [PRECONDITION_def]))
    in (fname,ml_fname,def,lemma,pre_var) end;
  val thms2 = map separate_pre thms
  val all_pre_vars = map (fn (fname,ml_fname,def,lemma,pre_var) =>
                            repeat rator pre_var) thms2
(*
val (fname,def,lemma,pre_var) = hd thms2
*)
  val all_pres = map (fn (fname,ml_fname,def,lemma,pre_var) => let
    val tm = lemma |> concl |> dest_imp |> fst
    val vs = op_set_diff aconv (free_vars tm) all_pre_vars
    val ws = tl (list_dest dest_comb pre_var)
    val ws = ws @ op_set_diff aconv vs ws
    in list_mk_forall(ws,mk_imp(tm,pre_var)) end) thms2
    |> list_mk_conj
  val (_,pre_ind,pre_def) = Hol_reln [ANTIQUOTE all_pres]
  val pre_def = CONV_RULE quant_eta_expand_conv pre_def
  val clean_pre_def = pre_def |> PURE_REWRITE_RULE [CONTAINER_def]
  val name = clean_pre_def |> SPEC_ALL |> CONJUNCTS |> hd |> SPEC_ALL
               |> concl |> dest_eq |> fst |> repeat rator |> dest_const |> fst
  val _ = delete_binding (name ^ "_rules") handle NotFound => ()
  val _ = delete_binding (name ^ "_ind") handle NotFound => ()
  val _ = delete_binding (name ^ "_strongind") handle NotFound => ()
  val _ = delete_binding (name ^ "_cases") handle NotFound => ()
  val _ = allowing_rebind save_thm(name ^ "_def", clean_pre_def)
  val pre_defs = pre_def |> CONJUNCTS |> map SPEC_ALL
  val thms3 = zip pre_defs thms2
  fun get_sub (pre,(fname,ml_fname,def,lemma,pre_var)) = let
    val x = pre_var |> repeat rator
    val y = pre |> concl |> dest_eq |> fst |> repeat rator
    in x |-> y end
  val ss = map get_sub thms3
  val pat = get_term "eq arrow"
  fun list_dest_Eq_Arrow tm =
    if can (match_term pat) tm then
      (tm |> rator |> rand |> rand) :: list_dest_Eq_Arrow (rand tm)
    else []
(*
val (pre,(fname,def,lemma,pre_var)) = hd thms3
*)
  fun compact_pre (pre,(fname,ml_fname,def,lemma,pre_var)) = let
    val vs = pre |> concl |> dest_eq |> fst |> list_dest dest_comb |> tl
    val ws = lemma |> UNDISCH_ALL |> concl |> rand |> rator |> list_dest_Eq_Arrow
    val ws = List.mapPartial fn_pre_of ws @ ws
    val i = map (fn (x,y) => x |-> y) (zip vs ws) handle HOL_ERR _ => []
    (* the antecedent can differ from the rhs of pre up to eta, e.g.
       $! (f_pre x) instead of !y. f_pre x y *)
    val eq = SYM (INST i pre)
    fun rewr tm = REWR_CONV eq tm handle HOL_ERR _ => let
      val n = QCONV (DEPTH_CONV ETA_CONV)
      in TRANS (TRANS (n tm) (SYM (n (lhs (concl eq))))) eq end
    val c = (RATOR_CONV o RAND_CONV) rewr
    val lemma = lemma |> INST ss |> CONV_RULE c
                      |> MATCH_MP IMP_PreImp_LEMMA
    val pre = pre |> PURE_REWRITE_RULE [CONTAINER_def]
    in (fname,ml_fname,def,lemma,SOME pre) end
  val thms4 = map compact_pre thms3
  val pre_info = (pre_ind, map (fn (_,_,_,lemma,pre_var) => (lemma,pre_var)) thms2)
  in (thms4, SOME pre_info) end end


(* Proves the certificates of recursive functions with preconditions by
   induction on their inductively defined preconditions, so that no induction
   theorem is needed for the functions themselves. For each function, the
   lemma is A_pre ==> A_rest ==> Eval env (Var f) (... f args), where A_pre is
   the body of the rule that defines the precondition f_pre and A_rest assumes
   PreImp (f_pre ys) (Eval env (Var f) (... f ys)) for the recursive calls.
   Instantiating each f_pre with \args. Eval env (Var f) (... f args) turns
   A_rest into T (up to facts about the patterns of pattern matching and
   conditions that A_pre also states, which are proved separately) and A_pre into the corresponding rule of the induction
   theorem of the precondition. The result is the conjunction of
   !args. PreImp (f_pre args) (Eval env (Var f) (... f args)), in the order
   of the lemmas. *)
fun prove_by_pre_ind (pre_ind, lemmas) = let
  fun get_P (lemma, pre_var) = let
    val (v, args) = strip_comb pre_var
    val e = lemma |> concl |> dest_imp |> snd |> dest_imp |> snd
    in (v, list_mk_abs (args, e)) end
  val Ps = map get_P lemmas
  val lambdas = map snd Ps
  fun is_P_app tm = let
    val (f, xs) = strip_comb tm
    in not (null xs) andalso is_abs f andalso exists (aconv f) lambdas end
  val beta_conv = TOP_DEPTH_CONV (fn tm =>
    if is_P_app tm then LIST_BETA_CONV tm else NO_CONV tm)
  fun to_rule (lemma, _) = let
    val th = INST (map (op |->) Ps) lemma |> CONV_RULE beta_conv
    val th = CONV_RULE (RAND_CONV (LAND_CONV (REWRITE_CONV
               [PreImp_def, PRECONDITION_def, CONTAINER_def]))) th
    val (a_pre, rest) = dest_imp (concl th)
    (* A_rest is T, unless pattern matching left facts about the patterns,
       or conditions of the precondition, which then follow from A_pre *)
    val a_rest = fst (dest_imp rest)
    val a_rest_th =
      if Teq a_rest then TRUTH else
      EQT_ELIM (QCONV (SIMP_CONV (srw_ss()) []) a_rest)
      handle HOL_ERR _ =>
        UNDISCH (TAC_PROOF (([], mk_imp (a_pre, a_rest)),
          REWRITE_TAC [CONTAINER_def]
          THEN rpt STRIP_TAC THEN RES_TAC THEN fs []))
    in DISCH a_pre (MP (UNDISCH th) a_rest_th) end
  val rules = map to_rule lemmas
  (* instantiate the induction theorem *)
  val (pvars, body) = strip_forall (concl pre_ind)
  val (_, ind_concl) = dest_imp body
  fun lambda_for pvar = let
    fun is_for c = let
      val (_, b) = strip_forall c
      in aconv (repeat rator (snd (dest_imp b))) pvar end
    val c = first is_for (strip_conj ind_concl)
    val pre_c = c |> strip_forall |> snd |> dest_imp |> fst |> repeat rator
    val name = fst (dest_const pre_c)
    in snd (first (fn (v, _) => fst (dest_var v) = name) Ps) end
  val ind = SPECL (map lambda_for pvars) pre_ind |> CONV_RULE beta_conv
  val (hyp_tm, _) = dest_imp (concl ind)
  fun split_n 1 tm = [tm]
    | split_n n tm = let val (x, y) = dest_conj tm in x :: split_n (n-1) y end
  val hyp_tms = split_n (length lemmas) hyp_tm
  fun prove_hyp tm = let
    val (ws, b) = strip_forall tm
    fun try_rule rule = let
      val (i, t) = match_term (concl rule) b
      val th = INST i (INST_TYPE t rule)
      in if aconv (concl th) b then GENL ws th else fail () end
    in tryfind try_rule rules end
  val res = MP ind (LIST_CONJ (map prove_hyp hyp_tms))
  (* turn !args. f_pre args ==> Eval ... into !args. PreImp (f_pre args) ... *)
  fun to_PreImp th = let
    val (vs, b) = strip_forall (concl th)
    val (p, e) = dest_imp b
    val eq = ISPECL [p, e] PreImp_def
             |> CONV_RULE (RAND_CONV (LAND_CONV (REWR_CONV PRECONDITION_def)))
    in GENL vs (EQ_MP (SYM eq) (SPECL vs th)) end
  val ths = map to_PreImp (CONJUNCTS res)
  fun for_lemma (lemma, pre_var) = let
    val name = pre_var |> repeat rator |> dest_var |> fst
    fun is_for th = (th |> concl |> strip_forall |> snd |> rator |> rand
                        |> repeat rator |> dest_const |> fst) = name
    (* use the variable names of the definition, not those of the
       precondition's definition (a0, a1, ...) *)
    val args = snd (strip_comb pre_var)
    in GENL args (SPECL args (first is_for ths)) end
  in LIST_CONJ (map for_lemma lemmas) end

(******************************************************************************

  Main translation routines

******************************************************************************)

val use_long_names = ref false;
val pick_name = ref (fn (c:term) => (fail(); ""));
val next_ml_names = ref (tl [""]);

fun get_next_ml_name default_name = let
  val xs = !next_ml_names
  in if xs = [] then default_name else
       (next_ml_names := tl xs; hd xs) end

fun get_info def = let
  val (lhs,rhs) = dest_eq (concl def)
  val c = repeat rator lhs
  val name = c |> dest_const |> fst
  val name = if !use_long_names then
               #Thy (dest_thy_const c) ^ "_" ^ name
             else name
  val fname = get_unique_name ((!pick_name) c handle HOL_ERR _ => name)
  in (fname,get_next_ml_name fname,lhs,rhs,def) end;

fun remove_Eq th = let
  val pat = get_term "arrow eq"
  fun dest_EqArrows tm =
    if can (match_term pat) tm
    then (rand o rand o rator) tm :: dest_EqArrows (rand tm)
    else []
  val rev_params = th |> concl |> rand |> rator |> dest_EqArrows |> rev
  fun f (v,th) =
    HO_MATCH_MP Eval_FUN_FORALL (GEN v th) |> SIMP_RULE std_ss [FUN_QUANT_SIMP]
  in foldr f th rev_params end handle HOL_ERR _ => th

fun rev_param_list tm =
  if is_comb tm then rand tm :: rev_param_list (rator tm) else []

val EVAL_T_F = LIST_CONJ [EVAL (mk_CONTAINER TRUE), EVAL (mk_CONTAINER FALSE)]

fun reset_translation () =
  (v_thms_reset();
   type_reset();
   type_mods_reset();
   cons_names_reset();
   finalise_reset());

fun abbrev_code (fname,ml_fname,def,th,v) = let
  val th = th |> UNDISCH_ALL
  val exp = th |> concl |> rator |> rand
  val n = Theory.temp_binding ("____" ^ fname ^ "_code____")
  val code_def = Definition.new_definition(n,mk_eq(mk_var(n,type_of exp),exp))
  val th = CONV_RULE ((RATOR_CONV o RAND_CONV) (K (GSYM code_def))) th
  in (code_def,(fname,ml_fname,def,th,v)) end

(* the definition used by the cml_auto_ translations for a constant that
   has not been translated yet: by default, the user definition in DefnBase *)
fun find_userdef_for_const const =
  case DefnBase.lookup_userdef const of
    SOME {thm = DefnBase.STDEQNS def, ...} => def
  | _ => raise UnableToTranslate const

val find_def_for_const = ref find_userdef_for_const;

val last_const = ref T;

fun find_def_for_const_wrapper tm = let
    val _ = last_const := tm;
    val _ = is_const tm orelse raise (UnableToTranslate tm)
    val msg = "find_def_for_const: " ^ fst (dest_const tm)
    val def = do_timing msg (! find_def_for_const) tm
    val _ = can (find_term (same_const tm)) (concl def)
        orelse failwith ("find_def_for_const_wrapper: bad def: " ^
            fst (dest_const tm))
  in def end

fun prove_ind_thm ctxt ind ind_thm_goal =
(*
set_goal([],ind_thm_goal)
*)
  (* fast attempt: the constructor mismatches are discharged without touching
     the assumptions, which fs [] would otherwise simplify for each of them *)
  auto_prove ctxt "prove_ind_thm" (ind_thm_goal,
    rpt gen_tac
    \\ rewrite_tac [TRUE_def,FALSE_def]
    \\ rpt (disch_then strip_assume_tac)
    \\ simp_tac std_ss [FORALL_PROD,SUC_SUB1_LEMMA]
    \\ match_mp_tac (the ind)
    \\ rewrite_tac [UNCURRY_SIMP]
    \\ rpt strip_tac
    \\ last_x_assum match_mp_tac
    \\ simp_tac (srw_ss()) []
    \\ rpt strip_tac
    \\ first_assum ACCEPT_TAC)
  handle HOL_ERR _ =>
  auto_prove ctxt "prove_ind_thm" (ind_thm_goal,
    rpt gen_tac
    \\ rewrite_tac [TRUE_def,FALSE_def]
    \\ rpt (disch_then strip_assume_tac)
    \\ simp_tac std_ss [FORALL_PROD,SUC_SUB1_LEMMA]
    \\ match_mp_tac (the ind)
    \\ rewrite_tac [UNCURRY_SIMP]
    \\ rpt strip_tac
    \\ last_x_assum match_mp_tac
    \\ rpt strip_tac
    \\ fs []
    \\ rpt var_eq_tac
    \\ fs [ADD1,UNCURRY_SIMP])
  handle HOL_ERR _ =>
  auto_prove ctxt "prove_ind_thm" (ind_thm_goal,
    rpt gen_tac
    \\ rewrite_tac [TRUE_def,FALSE_def]
    \\ rpt (disch_then strip_assume_tac)
    \\ simp_tac std_ss [FORALL_PROD,SUC_SUB1_LEMMA]
    \\ match_mp_tac (the ind)
    \\ rewrite_tac [UNCURRY_SIMP]
    \\ rpt strip_tac
    \\ last_x_assum match_mp_tac
    \\ rpt strip_tac
    \\ fs []
    \\ fs [FORALL_PROD]
    \\ imp_res_tac LENGTH_EQ_SUC_IMP
    \\ rpt var_eq_tac
    \\ fs [ADD1,UNCURRY_SIMP]
    \\ metis_tac [])
  handle HOL_ERR _ =>
  (* recursion through a function argument whose precondition gives the
     element as xs = ys ++ x::zs, e.g. that of EVERY: the induction hypothesis
     is chosen by matching before the simplifier normalises the arguments *)
  auto_prove ctxt "prove_ind_thm" (ind_thm_goal,
    rpt gen_tac
    \\ rewrite_tac [TRUE_def,FALSE_def]
    \\ rpt (disch_then strip_assume_tac)
    \\ simp_tac std_ss [FORALL_PROD,SUC_SUB1_LEMMA]
    \\ match_mp_tac (the ind)
    \\ rewrite_tac [UNCURRY_SIMP]
    \\ rpt strip_tac
    \\ last_x_assum match_mp_tac
    \\ rpt strip_tac
    \\ rpt var_eq_tac
    \\ imp_res_tac (MEM_SPLIT |> SPEC_ALL |> EQ_IMP_RULE |> snd)
    \\ TRY (first_x_assum irule \\ fs [ADD1,UNCURRY_SIMP] \\ NO_TAC)
    \\ fs []);

fun get_ind_thm_goal goals =
  let
    fun gen_ind_var_names [x] = ["P"]
      | gen_ind_var_names xs =
          List.tabulate (length xs,fn n => "P" ^ Int.toString n)
    val ind_vars = gen_ind_var_names goals
    fun make_pat (name,(t,_)) = let
      val p = mk_var(name,type_of t)
      val xs = list_dest dest_abs t
      val res = list_mk_comb(p,butlast xs)
      in (last xs, res) end
    fun replace_pat pat x tm = let
      val i = fst (match_term pat tm)
      in SOME (subst i x) end handle HOL_ERR _ => NONE;
    fun replace_pat_list [] tm = tm
      | replace_pat_list ((pat,x)::rest) tm =
          case replace_pat pat x tm of
            SOME x => x
          | NONE => replace_pat_list rest tm;
    fun rec_replace_pat_list xs tm =
      if is_comb tm then
        let val (x,y) = dest_comb tm
        in mk_comb(rec_replace_pat_list xs x, rec_replace_pat_list xs y)
           |> replace_pat_list xs end
      else if is_abs tm then
        let val (x,y) = dest_abs tm
        in mk_abs(x, rec_replace_pat_list xs y)
           |> replace_pat_list xs end
      else
        replace_pat_list xs tm
        handle HOL_ERR _ => tm
    val pats = map make_pat (zip ind_vars goals)
    (* val ((_,p),(x,(tt,_))) = hd (zip pats goals) *)
    val pss =
      map (fn ((_,p),(x,(tt,_))) =>
          (list_mk_forall (butlast (list_dest dest_abs x),p),
           list_mk_forall (butlast (list_dest dest_abs x),
            rec_replace_pat_list pats (concl tt)))) (zip pats goals)
    val ps = map fst pss |>
      map (hd o list_dest dest_comb o last o list_dest dest_forall)
    fun remove_pres tm =
      if is_forall tm then let
        val (v,tm) = dest_forall tm
        in mk_forall (v,remove_pres tm) end
      else if is_CONTAINER tm then rand tm
      else if is_neg tm andalso is_CONTAINER (rand tm) then
        mk_neg(rand (rand tm))
      else if is_conj tm then let
        val (x,y) = dest_conj tm
        in mk_conj (remove_pres x, remove_pres y) end
      else if is_imp tm then let
        val (x,y) = dest_imp tm
        in mk_imp (remove_pres x, remove_pres y) end
      else if is_var (repeat rator tm) then tm else T
    val ind_thm_goal =
      list_mk_forall(ps,
         mk_imp(remove_pres (list_mk_conj(map snd pss)),
                list_mk_conj(map fst pss)))
      |> QCONV (REWRITE_CONV [CONTAINER_def]) |> concl |> rand
  in ind_thm_goal end;

fun get_custom_ind_with_pre ind ind_thm_goal =
  if (* checks that the conclusion of the ind thm has an implication *)
     (the ind |> SPEC_ALL |> UNDISCH |> CONJUNCTS
              |> hd |> SPEC_ALL |> concl |> is_imp)
  then
    let
      val tmg = butlast (list_dest dest_forall (concl (the ind)))
      val tmi = butlast (list_dest dest_forall ind_thm_goal)
      val (s,i) = match_term (list_mk_pair tmg) (list_mk_pair tmi)
      val new_concl = subst s (inst i (last (list_dest dest_forall (concl (the ind)))))
                      |> dest_imp |> snd
      val old_hyp = last (list_dest dest_forall ind_thm_goal) |> dest_imp |> fst
      val ind_thm_goal = list_mk_forall (tmi,mk_imp(old_hyp, new_concl))
    in ind_thm_goal end
  else ind_thm_goal

fun guess_def_name original_def = let
  val def_tm = concl original_def
  val const_tm = original_def |> SPEC_ALL |> CONJUNCTS |> hd |> SPEC_ALL
                              |> concl |> dest_eq |> fst |> repeat rator
  val const_name = const_tm |> dest_thy_const |> #Name
  val const_thy = const_tm |> dest_thy_const |> #Thy
  fun try_find_in thys = let
    val xs = DB.match thys def_tm
    val xs = filter (aconv def_tm o concl o #1 o snd) xs
    val ((thy,name),_) = first (fn x => Def = (x |> snd |> #2)) xs
                         handle HOL_ERR _ => hd xs handle Empty => fail ()
    in (thy,name) end
  val (thy,name) = try_find_in [const_thy]
                   handle HOL_ERR _ => try_find_in []
                   handle HOL_ERR _ => (const_thy,const_name ^ "_def")
  in if current_theory() = thy then name else thy ^ "Theory." ^ name end

fun break_lines_at k [] = []
  | break_lines_at k (x::xs) = let
      fun consume ts [] = (ts,[])
        | consume ts (x::xs) =
            if size ts + 1 + size x <= k then
              consume (ts ^ " " ^ x) xs
            else (ts,x::xs)
      val (line,rest) = consume x xs
      in line :: break_lines_at k rest end;

fun break_line_at k prefix text = let
  val words = String.tokens (fn c => c = #" ") text
  val lines = break_lines_at k words
  in map (fn str => prefix ^ str) lines end;

fun print_unable_to_prove_ind_thm original_def = let
  val name = guess_def_name original_def
  val _ = print ("\nERROR: Unable to prove induction for "^name^".\n")
  val line_length = 53
  val _ = map print (break_line_at line_length "\n  "
    ("Translate it with cml_trans_pre instead. That proves the " ^
     "certificate by induction on the precondition it defines, " ^
     "which can then be proved by the user, e.g. by induction on " ^
     "the definition, and be removed using update_precondition."))
  val _ = print ("\n\n")
  in () end;


local
  val latest_ind_thm = ref (NONE: thm option)
in
  fun set_latest_ind ind = (latest_ind_thm := ind);
  fun latest_ind () =
    case !latest_ind_thm of SOME th => th | _ => failwith "latest_ind";
end;

(* Instantiate constructor variables with their actual names. Names are
 * constructed differently depending on whether types originate in a module
 * which is not the one where translation currently takes place *)
fun instantiate_cons_name th =
  let
    val hyps = fst (dest_thm th)
    val lcons_tm =
      lookup_cons_def
      |> SPEC_ALL |> concl |> dest_eq |> fst |> repeat rator
    val is_lcons = can (match_term lcons_tm o repeat rator o fst o dest_eq)
    fun get_lcons (tm,acc) =
      if is_lcons tm then
        HOLset.add(acc, tm)
      else if can dest_comb tm then
        get_lcons (rand tm, get_lcons (rator tm, acc))
      else if can dest_abs tm then
        get_lcons (snd (dest_abs tm), acc)
      else
        acc
    val lcs = List.foldl get_lcons Term.empty_tmset hyps
    val vars = List.filter (can dest_var)
                           (List.map (rand o rator o fst o dest_eq)
                                     (HOLset.listItems lcs))
    fun inst_var tm =
      let
        val (nm, mods) = lookup_cons_name (fst (dest_var tm))
      in
        get_qualified_name mods nm
      end
    val tyis = List.map (fn tm => (tm |-> inst_var tm)) vars
  in
    INST tyis th
  end



(* the translator takes definitions: conjunctions of universally quantified
   equations f x1 ... xn = e, where f is a constant; P x1 ... xn and
   ~P x1 ... xn stand for P x1 ... xn = T and P x1 ... xn = F *)
fun check_is_definition def = let
  fun check th = let
    val tm = concl (SPEC_ALL th)
    val l = if is_eq tm then lhs tm else if is_neg tm then dest_neg tm else tm
    val c = repeat rator l
    in if is_const c andalso not (Teq c) andalso not (Feq c) then () else
         raise ERR "cml_trans"
           ("expected a definition, i.e. equations f x1 ... xn = e where f " ^
            "is a constant, but got:\n  " ^ term_to_string tm) end
  in List.app check (CONJUNCTS (SPEC_ALL def)) end

(* why the constant tm cannot be translated, if it is one of the usual
   suspects *)
fun unsupported_const_reason tm =
  case total dest_thy_const tm of
    NONE => NONE
  | SOME {Thy, Name, ...} =>
    if Thy = "bool" andalso mem Name ["!", "?", "?!"] then
      SOME ("Quantifiers cannot be computed in general. Express the " ^
            "condition with a computable function instead, e.g. EVERY P xs " ^
            "for (∀x. MEM x xs ⇒ P x), EXISTS P xs for (∃x. MEM x xs ∧ P x), " ^
            "or a recursive function for a bounded quantifier such as " ^
            "(∀i. i < n ⇒ P i).")
    else if Thy = "min" andalso Name = "@" then
      SOME ("Hilbert choice (@) cannot be computed: replace it with a " ^
            "function that computes the chosen value.")
    else if Thy = "pred_set" orelse (Thy = "bool" andalso Name = "IN") orelse
            (Thy = "list" andalso Name = "LIST_TO_SET") then
      SOME ("Sets (pred_set) are functions of type α -> bool, so most " ^
            "operations on them, e.g. CARD, ∪ and set comprehensions, " ^
            "cannot be computed. Represent finite sets differently, e.g. " ^
            "as lists (MEM x xs instead of x ∈ set xs), " ^
            "as num_set (sptree) for sets of numbers, or as mlset$mlset " ^
            "from basis/SetProg.")
    else NONE

(* a note on constants that the translator supports only in part *)
fun partly_supported_const_note tm =
  case total dest_thy_const tm of
    NONE => NONE
  | SOME {Thy, ...} =>
    if Thy = "finite_map" then
      SOME ("Of the operations on finite maps, FEMPTY, FLOOKUP, |+, \\\\, " ^
            "FUNION and mlmap$fdiff_fdom are supported once " ^
            "MapProgLib.add_fmap_for_cmp has been applied to the key type " ^
            "(for num and int: once ml_sptreeLib.add_num_fmap or " ^
            "ml_sptreeLib.add_int_fmap has been called); " ^
            "others need a definition in terms of these.")
    else if mem Thy ["realax", "real", "transc"] then
      SOME ("Of the operations on real numbers, only those in basis/RatProg " ^
            "are supported; others need a definition in terms of these.")
    else NONE

(* the explanation printed when a term cannot be translated *)
fun print_unable_to_translate tm auto = let
  val _ = print "\n\nCannot translate term:  "
  val _ = print_term tm
  val _ = print "\n\nwhich has type:\n\n"
  val _ = print_type (type_of tm)
  val _ = print "\n\n"
  val other_types =
    if not (is_const tm) then [] else
      (map (fn (_,(_,_,c,_,_,_)) => type_of c) (get_v_thm_entries_for_head tm) @
       (builtin_quadops @ builtin_terops @ builtin_binops @ builtin_monops
        |> map fst |> filter (fn c => is_const c andalso same_const c tm)
        |> map type_of))
      |> op_mk_set (fn x => fn y => x = y) |> map type_to_string
  fun word_types ty =
    if wordsSyntax.is_word_type ty then [ty] else
      flatten (map word_types (snd (dest_type ty))) handle HOL_ERR _ => []
  val bad_words = filter (not o word_ty_ok) (word_types (type_of tm))
  val reason =
    case unsupported_const_reason tm of
      SOME r => SOME r
    | NONE =>
      if null bad_words then NONE else
        SOME ("It is used at the type " ^ type_in_text (hd bad_words) ^
              ", but " ^ valOf (unsupported_type_reason (hd bad_words)) ^ ".")
  fun print_note () =
    case partly_supported_const_note tm of
      SOME note => print (note ^ "\n\n")
    | NONE => ()
  in if not (null other_types) then
       print ("The translator supports it only at these types:\n  " ^
              String.concatWith "\n  " other_types ^ "\n\n")
     else if isSome reason then
       print (valOf reason ^ "\n\n")
     else if not (is_const tm) then
       print ("The translator supports no term of this form.\n\n")
     else if auto then
       (print ("No definition of it was found to translate.\n\n");
        print_note ())
     else
       (print ("Translate it first, or use cml_auto_trans (cml_m_auto_trans " ^
               "for monadic functions), which translates the definitions " ^
               "of such constants.\n\n");
        print_note ()) end

(* the function-typed parameters of the functions in info, with new
   variables for their preconditions, named after the parameters of the
   original definition (preprocessing renames the parameters) *)
fun fn_pre_params original_def info = let
  val orig_lhss = original_def |> SPEC_ALL |> CONJUNCTS
                  |> map (fst o dest_eq o concl o SPEC_ALL)
                  handle HOL_ERR _ => []
  fun orig_name (p,lhs) = let
    val (c,args) = strip_comb lhs
    val i = index (aconv p) args
    fun arg_at l = let
      val (c1,args1) = strip_comb l
      in if same_const c c1 then [List.nth (args1,i)] else [] end
      handle Subscript => [] | HOL_ERR _ => []
    val names = orig_lhss |> map arg_at |> flatten
                |> filter (fn v => is_var v andalso type_of v = type_of p)
    in case names of v::_ => fst (dest_var v) | [] => fst (dest_var p) end
    handle HOL_ERR _ => fst (dest_var p)
  val params = info |> map (fn (_,_,lhs,_,_) =>
                             map (fn p => (p,lhs)) (dest_args lhs)) |> flatten
                    |> filter (fn (p,_) => is_var p andalso
                                           can dom_rng (type_of p))
                    |> op_mk_set (fn (p,_) => fn (q,_) => aconv p q)
  val avoid = (all_vars (concl original_def) ::
               map (fn (_,_,_,_,def) => all_vars (concl def)) info) |> flatten
  fun mk_pre ((p,lhs),(acc,avoid)) = let
    val pre_ty = list_mk_fun (fst (strip_fun (type_of p)), bool)
    val pre = variant avoid (mk_var (orig_name (p,lhs) ^ "_pre", pre_ty))
    in ((p,pre)::acc, pre::avoid) end
  in rev (fst (foldl mk_pre ([],avoid) params)) end

(* allow_pre: whether the translation may have a precondition; force_pre:
   whether it must have one; pre_names: the names for the preconditions of the
   functions in def, or [] for the default names; ho: whether the
   function-typed parameters get preconditions, which become the first
   arguments of the preconditions of the functions in def; recurse: how to
   translate constants that have not been translated yet, if at all *)
fun translate_main_aux ctxt (allow_pre,force_pre,pre_names) ho recurse
                       register_type def = let
  (* the constant, used by def, whose translation failed: that translation
     has already reported its error *)
  val failed_dependency = ref (NONE : term option)
  in (let
  val _ = check_is_definition def
  val _ = reset_failed_subterm ()
  val start = start_timing "translate_main"
  val original_def = def
  (* preprocessing: reformulate def, read off info and register types *)
  val prep_start = start_timing "preprocessing+registering"
  val _ = register_term_types register_type (concl def)
  val (is_rec,defs,ind) = preprocess_def ctxt def
  (* this is usually a no-op, but preprocess_def might have introduced pairs *)
  val _ = register_term_types register_type (concl (LIST_CONJ defs))
  val _ = end_timing prep_start
  val info = map get_info defs
  val msg = comma (map (fn (fname,_,_,_,_) => fname) info)
  val _ = timing_message ("fnames: " ^ msg)
  (* names of the preconditions *)
  val _ = null pre_names orelse length pre_names = length info orelse
          raise ERR "cml_trans_pre" ("the number of precondition names (" ^
                    Int.toString (length pre_names) ^ ") does not match " ^
                    "the number of functions (" ^ msg ^ ")")
  val _ = set_pre_names (if null pre_names then [] else
                         zip (map #1 info) pre_names)
  (* preconditions of function-typed parameters, if requested (ho) *)
  val _ = set_fn_pres (if ho then fn_pre_params original_def info else [])
  (* derive deep embedding *)
  fun compute_deep_embedding info = let
    val _ = map (fn (fname,ml_fname,lhs,_,_) =>
                   install_rec_pattern lhs fname ml_fname) info
    val thms = map (fn (fname,ml_fname,lhs,rhs,def) =>
                      (fname,ml_fname,hol2deep ctxt rhs,def)) info
               handle e => (uninstall_rec_patterns (); Portable.reraise e)
    val _ = uninstall_rec_patterns ()
    in thms end
  (* translated: the dependencies translated so far; one that is still not
     usable after its translation would otherwise be translated forever *)
  fun loop translated info =
    compute_deep_embedding info
    handle UnableToTranslate tm =>
      case recurse of
        NONE => raise UnableToTranslate tm
      | SOME translate => let
          val _ = not (tmem tm translated) orelse
                  raise ERR "cml_auto_trans" ("the translation of " ^
                    term_to_string tm ^ " cannot be used at the type " ^
                    type_to_string (type_of tm))
          val inner_pre_names = get_pre_names ()
          val inner_fn_pres = get_fn_pres ()
          val dependency_def = find_def_for_const_wrapper tm
          val _ = translate dependency_def
                  handle e => (failed_dependency := SOME tm; Portable.reraise e)
          val _ = set_pre_names inner_pre_names
          val _ = set_fn_pres inner_fn_pres
          in loop (tm :: translated) info end

(*
val _ = map (fn (fname,ml_name,lhs,_,_) => install_rec_pattern lhs fname) info
val (fname,ml_name,lhs,rhs,def) = el 1 info
can (find_term is_arb) (rhs |> rand |> rator)
*)
  val thms = do_timing "doing loop" (loop []) info
  val thms = do_timing "instantiating cons names"
    (map (fn (x0,x1,th,x2) => (x0,x1,instantiate_cons_name th,x2))) thms

  val _ = print ("Translating " ^ msg ^ "\n")
  (* postprocess raw certificates *)
(*
val (fname,ml_fname,th,def) = hd thms
*)
  fun optimise_and_abstract (fname,ml_fname,th,def) = let
    (* replace rhs with lhs *)
    val th = th |> CONV_RULE ((RAND_CONV o RAND_CONV)
             (REWRITE_CONV [CONTAINER_def] THENC ONCE_REWRITE_CONV [GSYM def]))
    (* normalise certificate *)
    val th = th |> D
    (* abstract parameters *)
    val rev_params = def |> concl |> dest_eq |> fst |> rev_param_list
    val (th,v) = if (length rev_params = 0) then (th,T) else
                   (foldr (fn (v,th) => apply_Eval_Fun v th true) th
                      (rev (if is_rec then butlast rev_params else rev_params)),
                    last rev_params)
    in (fname,ml_fname,def,th,v) end
    handle (e as HOL_ERR _) => raise (wrap_exn "ml_translatorLib" "optimise_and_abstract" e)
  val thms = do_timing "optimise+abstract" (map optimise_and_abstract) thms
  (* final phase: extract precondition, perform induction, store cert *)
  val start_fin = start_timing "translate_main final phase"

  val (is_fun,results) = if not is_rec then let
    (* non-recursive case *)
    val _ = length thms = 1 orelse
            raise ERR "cml_trans" (msg ^ " are not mutually recursive: " ^
                                   "translate them one at a time")
    val (code_def,(fname,ml_fname,def,th,v)) = abbrev_code (hd thms)
    val fname = get_unique_name fname
    (* remove parameters *)
    val th = D (clean_assumptions (D th))
    val th = CONV_RULE (QCONV (DEPTH_CONV ETA_CONV)) th
    val th = CONV_RULE ((RATOR_CONV o RAND_CONV)
                        (SIMP_CONV std_ss [EVAL (mk_CONTAINER TRUE),
                                           EVAL (mk_CONTAINER FALSE)])) th
    val th = clean_assumptions (D th)
    val (lhs,rhs) = dest_eq (concl def)
    val pre_var = get_pre_var lhs fname
    val rev_params = def |> concl |> dest_eq |> fst |> rev_param_list
    val (th,pre) = extract_precondition_non_rec allow_pre th pre_var
      handle PreconditionGenerated (_, pres) =>
        raise precondition_error "cml_trans" msg pres "cml_trans_pre"
    val _ = isSome pre orelse not force_pre orelse
            raise ERR "cml_trans_pre" (msg ^ " does not get a precondition: " ^
                                       "translate with cml_trans instead")
    val th = remove_Eq th
    (* simpliy EqualityType *)
    val th = SIMP_EqualityType_ASSUMS th
    (* store for later use *)
    val is_fun = code_def |> SPEC_ALL |> concl |> rand |> is_Fun
    val th = PURE_REWRITE_RULE[code_def] th
    val th =
      if is_fun then
        th
        |> INST [env_tm |-> cl_env_tm]
        |> MATCH_MP Eval_Fun_Var_intro
        |> SPEC (mlstringSyntax.mk_mlstring ml_fname)
        |> UNDISCH
      else th
    in
      (is_fun,[(fname,ml_fname,def,th,pre)])
    end
    else (* is_rec *) let

    (* abbreviate code *)
    val (code_defs,thms) = let val x = map abbrev_code thms
                           in (map fst x, map snd x) end
    (* introduce Recclosure *)
    fun mk_Recclosure_part (fname,ml_fname,def,th,v) = let
      val fname = ml_fname |> mlstringSyntax.mk_mlstring
      val name = v |> dest_var |> fst |> mlstringSyntax.mk_mlstring
      val body = th |> UNDISCH_ALL |> concl |> rator |> rand
      in pairSyntax.list_mk_pair[fname,name,body] end
    val parts = map mk_Recclosure_part thms
    val recc = listSyntax.mk_list(parts,type_of (hd parts))
(*
val (fname,ml_fname,def,th,v) = hd thms
*)
    val env2 = mk_var("env2", venvironment)
    val shadow_env = mk_var("shadow_env", venvironment)
    fun apply_recc (fname,ml_fname,def,th,v) = let
      val th = apply_Eval_Recclosure recc ml_fname v th
      val th = clean_assumptions th
      val th = CONV_RULE (QCONV (DEPTH_CONV ETA_CONV)) th
      val th = INST [env2|->cl_env_tm,shadow_env|->cl_env_tm] th |> RW []
               |> CONV_RULE ((RATOR_CONV o RAND_CONV) (SIMP_CONV std_ss [EVAL_T_F]))
      val th = clean_assumptions th
      in (fname,ml_fname,def,th) end
    val rec_consts = map (fn (_,_,def,_,_) =>
          def |> concl |> dest_eq |> fst |> repeat rator) thms
    val _ = clean_assumptions_rec_consts := rec_consts
    val thms = map apply_recc thms
               handle e => (clean_assumptions_rec_consts := []; raise e)
    val _ = clean_assumptions_rec_consts := []

    (* collect precondition *)
    val (thms,pre_info) = extract_precondition_rec allow_pre force_pre thms
      handle PreconditionGenerated (_, pres) =>
        raise precondition_error "cml_trans" msg pres "cml_trans_pre"

    (* proof using the induction theorem of the definition *)
    fun prove_using_def_ind () = let

    (* construct ind goal *)
    fun get_goal (fname,ml_fname,def,th,pre) = let
      val th = REWRITE_RULE [] th
      val hs = hyp th
      val rev_params = def |> concl |> dest_eq |> fst |> rev_param_list
      val hyp_tm = list_mk_abs(rev rev_params, th |> UNDISCH_ALL |> concl)
      val goal = list_mk_forall(rev rev_params, th |> UNDISCH_ALL |> concl)
      in (hyp_tm,(th,(hs,goal))) end
    val goals = map get_goal thms

    (* generate ind theorem statement *)
    val ind_thm_goal = let
      val ind_thm_goal = get_ind_thm_goal goals
      in get_custom_ind_with_pre ind ind_thm_goal end

    (* instantiate ind thm *)
    val custom_ind_thm = ASSUME ind_thm_goal
    val lemma = SPECL (map fst goals) custom_ind_thm
                |> CONV_RULE (DEPTH_CONV BETA_CONV)
      |> REWRITE_RULE [CONTAINER_def]
    val lemma1 = CONV_RULE (DEPTH_CONV BETA_CONV) (LIST_CONJ
      (map (fn (x,(tt,_)) => GENL (butlast (list_dest dest_abs x)) tt) goals))
      |> REWRITE_RULE [CONTAINER_def]
    val g0 = concl lemma1
    val g1 = fst (dest_imp (concl lemma))
    val lemma1 = if aconv g0 g1 then lemma1 else let
      val gs = mk_imp (g0,g1)
      val pre_defs = thms |> map (fn x => case (#5 x) of NONE => TRUTH | SOME t => t)
      val lem = auto_prove ctxt "unroll_pre_in_ind" (gs,
        rpt strip_tac
        \\ TRY (match_mp_tac PreImp_LEMMA
                \\ CONV_TAC (RATOR_CONV (ONCE_REWRITE_CONV pre_defs))
                \\ strip_tac)
        \\ last_x_assum match_mp_tac
        \\ rewrite_tac [CONTAINER_def]
        \\ rpt strip_tac
        \\ TRY (
          TRY (last_x_assum match_mp_tac)
          \\ asm_rewrite_tac [] \\ res_tac
          \\ fs [] \\ NO_TAC)
        \\ gvs[])
      in MP lem lemma1 end
    val th = MP lemma lemma1

    (* prove induction assumption *)
    in MP (DISCH ind_thm_goal th) (prove_ind_thm ctxt ind ind_thm_goal)
       handle HOL_ERR _ =>
         (print_unable_to_prove_ind_thm original_def;
          raise ERR "cml_trans" ("unable to prove induction for " ^
                                 comma (map #1 thms) ^
                                 ": translate with cml_trans_pre instead")) end

    val _ = set_latest_ind ind
    val th = case pre_info of
               NONE => prove_using_def_ind ()
             | SOME info => prove_by_pre_ind info

    val results = th |> CONJUNCTS |> map SPEC_ALL
(*
val (th,(fname,ml_fname,def,_,pre)) = hd (zip results thms)
*)
    (* clean up *)
    fun fix (th,(fname,ml_fname,def,_,pre)) = let
      val th = let
        val thi = MATCH_MP IMP_PreImp_THM th
        val thi = CONV_RULE ((RATOR_CONV o RAND_CONV)
                    (ONCE_REWRITE_CONV [force_thm_the pre] THENC
                     SIMP_CONV std_ss [PRECONDITION_def])) thi
        val thi = MP thi TRUTH
        in thi end handle HOL_ERR _ => th
      val th = RW [PreImp_def] th |> UNDISCH_ALL
      val th = remove_Eq th
      val th = SIMP_EqualityType_ASSUMS th
      val th = th |> DISCH_ALL |> REWRITE_RULE ((GSYM AND_IMP_INTRO)::code_defs) |> UNDISCH_ALL
      in (fname,ml_fname,def,th,pre) end
    val results = map fix (zip results thms)
    val _ = map (delete_const o fst o dest_const o fst o dest_eq o concl) code_defs
  in (true,results) end

  val _ = end_timing start_fin

  fun check results = let
    val th = LIST_CONJ (map #4 results)
    val f = can (find_term (can (match_term (get_term "WF")))) (th |> D |> concl)
    in if f then failwith "WF" else (is_rec,is_fun,results) end
  in check results end handle UnableToTranslate tm => let
    val _ = isSome (!failed_dependency) orelse
            (print_unable_to_translate tm (isSome recurse); true)
    in raise UnableToTranslate tm end
  | UnsupportedType ty => raise unsupported_type_error ty)
  handle e => let
   fun get_name clause = if is_const clause then fst (dest_const clause)
    else if is_var clause then "var:" ^ fst (dest_var clause)
    else if is_eq clause then get_name (lhs clause)
    else get_name (rator clause)
   val names =
     def |> SPEC_ALL |> CONJUNCTS |> map (get_name o concl o SPEC_ALL)
         |> mk_set handle HOL_ERR _ => ["<unknown name>"]
   val reason = case !failed_dependency of NONE => "" | SOME c =>
                  " (it uses " ^ fst (dest_const c) ^
                  ", whose translation failed)"
   val _ = print ("Failed translation: " ^ comma names ^ reason ^ "\n")
   val _ = if isSome (!failed_dependency) then () else print_failed_subterm e
   in Portable.reraise e end
  handle (e as HOL_ERR _) => raise (wrap_exn "ml_translatorLib" "translate_main" e)
  end

fun translate_main ctxt mode ho recurse register_type def = let
  val saved_pre_names = get_pre_names ()
  val saved_fn_pres = get_fn_pres ()
  fun restore () = (set_pre_names saved_pre_names; set_fn_pres saved_fn_pres)
  in translate_main_aux ctxt mode ho recurse register_type def
     before restore ()
     handle e => (restore (); Portable.reraise e) end

(******************************************************************************

  Declaring translated functions and values in the program

******************************************************************************)

(* a top-level val must satisfy no_ptr_eq; exp is its expression *)
fun check_no_ptr_eq v_name exp =
  ml_progLib.prove_no_ptr_eq
    ("cml_trans: cannot declare " ^ v_name ^ " as a top-level val")
    ("Evaluate the right-hand side first, e.g. " ^
     "cml_trans (foo_def |> CONV_RULE (RHS_CONV EVAL)), " ^
     "or make the definition a function.")
    exp

(* the state after a top-level declaration depends on the oracle the program
   starts at (root_po): specify the names as Skolem functions of root_po *)
fun skolem_spec_of_root spec_name names th args (refs_eq,po_eq) root_po = let
  val skol = th |> SPECL args
                |> PURE_REWRITE_RULE [refs_eq, po_eq]
                |> D |> SIMP_RULE std_ss [PULL_EXISTS_EXTRA]
                |> GEN root_po
                |> Ho_Rewrite.REWRITE_RULE [SKOLEM_THM]
  val sp = new_specification(spec_name,names,skol) |> SPEC root_po
  val _ = delete_binding spec_name
  in sp end

(* the specification of a translated val: the value is a constant v_name
   (keeping the env oracle-free), while the refs and oracle after it are
   Skolem functions of the root oracle *)
fun val_constant_spec lemma args (refs_eq,po_eq) root_po
                      (v_name,refs_name,po_name) = let
  val v_spec = new_specification("temp",[v_name],lemma)
               |> PURE_REWRITE_RULE [PRECONDITION_def] |> UNDISCH_ALL
  val _ = delete_binding "temp"
  in skolem_spec_of_root "temp2" [refs_name,po_name] (CONJUNCT2 v_spec) args
       (refs_eq,po_eq) root_po
     |> PURE_REWRITE_RULE [PRECONDITION_def] |> UNDISCH_ALL end

(* the specification of a val whose value is not pinned uniquely by its type:
   add_Dlet requires no_ptr_eq, under which the value does not depend on the
   oracle *)
fun no_ptr_eq_constant_spec no_ptr_eq_thm th (curr_refs,curr_refs_eq)
                            (curr_po,curr_po_eq) root_po names = let
  val lemma =
    Eval_constant_no_ptr_eq
    |> C MATCH_MP no_ptr_eq_thm
    |> C MATCH_MP th
    |> SPEC curr_refs
    |> PURE_REWRITE_RULE [curr_refs_eq]
    |> D |> SIMP_RULE std_ss [PULL_EXISTS_EXTRA]
  in val_constant_spec lemma [curr_po] (curr_refs_eq,curr_po_eq) root_po names
  end

(* The functions below declare the code of translated functions and values, i.e.
   add declarations to the program, and return certificate theorems about the
   declared values. The argument prep is applied to each theorem after its
   environment has been instantiated. *)

fun declare_rec_funs prep results = let
  val start_rec = start_timing "processing rec case"
  val recc = results |> map (fn (fname,_,th) => th) |> hd |> hyp
    |> first (can (find_term (aconv Recclosure_tm)))
    |> rand |> rator |> rand
  val ii = INST [cl_env_tm |-> get_curr_env()]
  val v_names = map (fn x => find_const_name (#1 x ^ "_v")) results
  val _ = ml_prog_update (add_Dletrec no_locs recc v_names)
  val v_defs = List.take(get_curr_v_defs (), length v_names)
  val jj = INST [env_tm |-> get_curr_env()]
  val lemmas = LOOKUP_VAR_def :: map GSYM v_defs
  fun inst_envs (fname,ml_fname,th) =
    th |> ii |> jj |> prep |> D |> REWRITE_RULE lemmas
       |> SIMP_RULE std_ss [Eval_Var]
       |> SIMP_RULE std_ss [lookup_var_def]
       |> clean_assumptions |> UNDISCH_ALL
  val res = map inst_envs results
  val _ = end_timing start_rec
  in res end

fun declare_fun prep (fname,ml_fname,th) = let
  val start_fun = start_timing "processing fun case"
  val th = th |> INST [cl_env_tm |-> get_curr_env()] |> prep
  val n = ml_fname |> mlstringSyntax.mk_mlstring
  val lookup_var_assum = th |> hyp
    |> first (can (match_term(LOOKUP_VAR_def |> SPEC n |> SPEC_ALL |> concl |> lhs)))
  val lemma = th |> DISCH lookup_var_assum
                 |> GEN env_tm
                 |> MATCH_MP Eval_Var_LOOKUP_VAR_elim
                 |> D |> clean_assumptions |> UNDISCH_ALL
  val v = lemma |> concl |> rand |> rator |> rand
  val exp = lemma |> concl |> rand |> rand
  val v_name = find_const_name (fname ^ "_v")
  val _ = ml_prog_update (add_Dlet_Fun no_locs n v exp v_name)
  val v_def = hd (get_curr_v_defs ())
  val v_thm = lemma |> CONV_RULE (RAND_CONV (REWR_CONV (GSYM v_def)))
  val _ = end_timing start_fun
  in v_thm end

(* A large closed val expression (e.g. the deep embedding of a program) is
   abbreviated by a new constant <fname>_exp during the steps of declare_val,
   which would otherwise each traverse it. Its no_ptr_eq is proved (by EVAL)
   once, before the constant is defined. The expression is unfolded again
   before it is added to the program, so the constant never occurs in it. *)
val large_val_exp_size = 20000

fun abbrev_large_val_exp v_name fname th = let
  (* th is Eval env exp P, possibly under implications *)
  fun exp_conv c tm = if is_imp_only tm then RAND_CONV (exp_conv c) tm
                      else (RATOR_CONV o RAND_CONV) c tm
  fun get_exp tm = if is_imp_only tm then get_exp (rand tm)
                   else tm |> rator |> rand
  val exp = get_exp (concl th)
  val safe_thm = check_no_ptr_eq v_name exp
  in if not (null (free_vars exp)) orelse
        term_size exp < large_val_exp_size then (th,safe_thm,NONE) else let
    val name = find_const_name (fname ^ "_exp")
    val def = new_definition(name ^ "_def",
                             mk_eq(mk_var(name,type_of exp),exp))
    in (CONV_RULE (exp_conv (K (GSYM def))) th, safe_thm, SOME def) end end

fun declare_val prep (fname,ml_fname,th) = let
  val start_v = start_timing "processing val case"
  val th = th |> INST [env_tm |-> get_curr_env()] |> prep
  val v_name = find_const_name (fname ^ "_v")
  (* fail before any constants are created *)
  val (th,safe_thm,exp_def) = abbrev_large_val_exp v_name fname th
  val th = UNDISCH_ALL (clean_assumptions (D th))
  val curr_state = get_curr_state()
  val curr_refs =
    mk_icomb(state_refs_tm,curr_state)
  val curr_refs_eq = EVAL curr_refs
  val curr_po = mk_icomb(state_ptr_eq_oracle_tm,curr_state)
  val curr_po_eq = EVAL curr_po
  val vs = free_vars (concl th)
  fun aux (v,th) = let
    val (ss,ii) = match_term v UNIT_TYPE
    in INST ss (INST_TYPE ii th) end
  val th1 = foldl aux th vs
  val P_tm = th1 |> concl |> rand
  (* the residual refs and oracle depend on the oracle the program starts
     at, so they are Skolem functions of that root oracle *)
  val root_po = curr_po_eq |> concl |> rhs |> free_vars
                |> first (fn v => type_of v = type_of curr_po)
  val refs_name = find_const_name (fname  ^ "_refs")
  val po_name = find_const_name (fname  ^ "_po")
  val refs_spec =
    case unique_value_thm (rator P_tm) (rand P_tm) of
      SOME uniq => let
        val lemma =
          Eval_constant_unique
          |> C MATCH_MP uniq
          |> C MATCH_MP th1
          |> D |> SIMP_RULE std_ss [PULL_EXISTS_EXTRA]
        in val_constant_spec lemma [curr_refs, curr_po]
             (curr_refs_eq,curr_po_eq) root_po
             (v_name,refs_name,po_name) end
    | NONE =>
        no_ptr_eq_constant_spec
          (case exp_def of NONE => safe_thm
           | SOME def => CONV_RULE (RAND_CONV (K (GSYM def))) safe_thm)
          th1 (curr_refs,curr_refs_eq)
          (curr_po,curr_po_eq) root_po (v_name,refs_name,po_name)
  val ref_def = CONJUNCT2 refs_spec
  val _ = let
    val unabbrev = case exp_def of NONE => ALL_CONV
                   | SOME def => PURE_REWRITE_CONV [def]
    val c = SIMP_CONV std_ss [EVERY_DEF,MAP,SND,no_change_refs_def]
            THENC unabbrev THENC EVAL
    val ref_def_lemma = CONV_RULE ((RATOR_CONV o RAND_CONV) c) ref_def
    val ref_def = MP ref_def_lemma TRUTH |> GEN root_po
    val def_name = refs_name ^ "_def"
    val saved = allowing_rebind save_thm(def_name, ref_def)
    val _ = computeLib.add_persistent_funs [def_name]
    in saved end
    handle HOL_ERR _ => TRUTH
  val v_thm = MATCH_MP Eval_evaluate_IMP (CONJ th (CONJUNCT1 refs_spec))
              |> SIMP_EqualityType_ASSUMS |> UNDISCH_ALL
  val eval_lemma = ISPEC curr_state (Q.GEN `s` evaluate_empty_state_IMP)
                   |> PURE_REWRITE_RULE [curr_refs_eq, curr_po_eq]
  val eval_thm = MATCH_MP eval_lemma (CONJUNCT1 refs_spec)
  (* eval_rel s cenv exp s' v: unfold an abbreviated exp *)
  val eval_thm = case exp_def of NONE => eval_thm
    | SOME def => CONV_RULE ((RATOR_CONV o RATOR_CONV o RAND_CONV) (K def))
                    eval_thm
  val _ = ml_prog_update (add_Dlet_no_ptr_eq safe_thm eval_thm ml_fname)
  val _ = end_timing start_v
  in v_thm end

fun save_v_thm fname th = allowing_rebind save_thm(fname ^ "_v_thm",th)

fun normalise_v_thm v_thm =
  v_thm |> DISCH_ALL
        |> PURE_REWRITE_RULE [GSYM AND_IMP_INTRO]
        |> UNDISCH_ALL

(******************************************************************************

  CakeML signatures (currently not supported: no signatures are generated)

******************************************************************************)

val generate_sigs = ref false;

fun sig_of_mlname name = definition (ml_progLib.pick_name name ^ "_sig") |> concl |> rhs;

fun module_signatures names = T
  (* failwith "module signatures are currently not supported" *)
  (* listSyntax.mk_list(map sig_of_mlname names, spec_ty); *)

fun sig_of_const cake_name tm = T
  (* failwith "module signatures are currently not supported" *)
  (* mk_Sval (stringSyntax.fromMLstring (ml_progLib.pick_name cake_name), type2t (type_of tm)); *)

fun generate_sig_thms results = let
  fun const_from_def th = th |> concl |> strip_conj |> hd |> strip_forall |> #2
                             |> dest_eq |> #1 |> strip_comb |> #1;

  fun mk_sig_thm sval = TRUTH
  (* failwith "module signatures are currently not supported" *)
  (* let
    val cake_name = dest_Sval sval |> #1 |> fromHOLstring;
    val sig_const_nm = cake_name ^ "_sig";
    val sig_const_tm = mk_var(sig_const_nm, spec_ty);

    val def = Definition.new_definition(sig_const_nm, mk_eq(sig_const_tm, sval));
    in def end *)

  val signatures = map (fn (_, ml_fname, def, _, _) => sig_of_const ml_fname (const_from_def def))
                       results;

  in map mk_sig_thm signatures
end

(******************************************************************************

  Entry points: cml_trans and its variants

******************************************************************************)

(* precondition modes: none allowed, required (with the names given for the
   preconditions, separated by spaces or commas; empty for the default names
   f_pre), required with preconditions also for the function-typed
   parameters, or allowed (used internally) *)
datatype pre_mode = No_pre | With_pre of string | With_ho_pre of string
                  | Any_pre

fun options_of_mode No_pre = (false,false,[])
  | options_of_mode Any_pre = (true,false,[])
  | options_of_mode (With_pre names) =
      (true,true,String.tokens (fn c => c = #" " orelse c = #",") names)
  | options_of_mode (With_ho_pre names) = options_of_mode (With_pre names)

fun is_ho_mode (With_ho_pre _) = true
  | is_ho_mode _ = false

fun pre_defs_of results = let
  val pres = List.mapPartial #5 results
  in if null pres then TRUTH else LIST_CONJ pres end

fun cml_trans_gen recurse mode def =
  let
    val start = start_timing "translation"
    val _ = check_not_strict_abs "cml_trans" "use cml_abs_trans instead"
    val (is_rec,is_fun,results) =
      translate_main (Context.snapshot()) (options_of_mode mode)
        (is_ho_mode mode) recurse register_type def

    val () =
      if !generate_sigs then
        let val _ = do_timing "generate_sig_thms" generate_sig_thms results
        in () end
      else ()
    fun get_pre_def (fname,ml_fname,def,th,pre) =
      case pre of NONE => TRUTH | SOME pre_def => pre_def
    fun get_input (fname,ml_fname,def,th,pre) = (fname,ml_fname,th)
    fun store (r,th) = let
      val (fname,ml_fname,_) = get_input r
      val _ = add_v_thms (fname,ml_fname,th,get_pre_def r)
      in (fname,th) end
    val res =
      if is_rec then let
        val xs = declare_rec_funs I (map get_input results)
                 |> zip results |> map store |> map (uncurry save_v_thm)
        in normalise_v_thm (LIST_CONJ xs) end
      else let
        val r = hd results
        val th = (if is_fun then declare_fun else declare_val) I (get_input r)
        val (fname,th) = store (r,th)
        in save_v_thm fname (if is_fun then th else normalise_v_thm th) end
    val _ = end_timing start
  in (res,pre_defs_of results) end

(* as in the cv translator, the auto variants translate the dependencies
   without allowing preconditions, unless the top-level translation allows
   them; the dependencies' preconditions then show up in its precondition *)
fun dep_mode No_pre = No_pre
  | dep_mode _ = Any_pre

fun cml_trans_main auto mode def =
  cml_trans_gen
    (if auto then SOME (fn d => fst (cml_trans_main true (dep_mode mode) d))
     else NONE)
    mode def

fun cml_trans def = fst (cml_trans_main false No_pre def);
fun cml_trans_pre names def = snd (cml_trans_main false (With_pre names) def);
fun cml_auto_trans def = fst (cml_trans_main true No_pre def);
fun cml_trans_any def = cml_trans_main false Any_pre def;
fun cml_auto_trans_pre names def =
  snd (cml_trans_main true (With_pre names) def);
fun cml_trans_ho_pre names def =
  snd (cml_trans_main false (With_ho_pre names) def);
fun cml_auto_trans_ho_pre names def =
  snd (cml_trans_main true (With_ho_pre names) def);

fun cml_abs_trans_gen recurse mode def =
  let
    val (is_rec,is_fun,results) =
        translate_main (Context.snapshot()) (options_of_mode mode)
          (is_ho_mode mode) recurse abs_register_type def
    (*
      val (fname,ml_fname,def,th,preopt) = hd results
    *)
    fun mapthis (fname,ml_fname,def,th,preopt) =
    let
      val pre = case preopt of NONE => TRUTH | SOME pre_def => pre_def
      val () = add_v_thms (fname,ml_fname,th,pre)
    in
      th
    end
  in
    (LIST_CONJ (map mapthis results),pre_defs_of results)
  end

fun cml_abs_trans_main auto mode def =
  cml_abs_trans_gen
    (if auto then
       SOME (fn d => fst (cml_abs_trans_main true (dep_mode mode) d))
     else NONE)
    mode def

fun cml_abs_trans def = fst (cml_abs_trans_main false No_pre def);
fun cml_abs_trans_pre names def =
  snd (cml_abs_trans_main false (With_pre names) def);
fun cml_abs_auto_trans def = fst (cml_abs_trans_main true No_pre def);
fun cml_abs_auto_trans_pre names def =
  snd (cml_abs_trans_main true (With_pre names) def);
fun cml_abs_trans_ho_pre names def =
  snd (cml_abs_trans_main false (With_ho_pre names) def);
fun cml_abs_auto_trans_ho_pre names def =
  snd (cml_abs_trans_main true (With_ho_pre names) def);

(* used for the functions that come with registered types *)
val _ = set_translator (fn def => fst (cml_trans_main false Any_pre def));

(******************************************************************************

  Concretisation: turns abstract translations into declarations

******************************************************************************)

val LOOKUP_VAR_tm = LOOKUP_VAR_def |> SPEC_ALL |> concl |> lhs |> repeat rator;

(* the closure that a function is bound to according to an abstract certificate
   theorem, or NONE if the certificate theorem is not about a function *)
fun dest_abs_closure th =
  hyp th |> List.find (can (assert (same_const LOOKUP_VAR_tm) o repeat rator))
         |> Option.map rand;

(* the functions that are defined by the same Dletrec as the given entry, in
   the order of the Dletrec; NONE if the entry isn't about such a function *)
fun get_rec_entries (entry as (id,x)) = let
  fun dest_recc x =
    case dest_abs_closure (get_cert x) of
      NONE => NONE
    | SOME v => if is_Recclosure v then SOME (rand (rator v)) else NONE
  in case dest_recc x of NONE => NONE | SOME recc => let
    fun is_for_recc (_,x1) =
      case dest_recc x1 of NONE => false | SOME recc1 => aconv recc recc1
    fun get_entry name =
      if name = get_ml_name x then entry else
      case filter is_for_recc (get_v_thm_entries_named name) of
        (y::_) => y
      | [] => raise ERR "concretise" ("no abstract translation for " ^ name)
    in recc |> listSyntax.dest_list |> fst
            |> map (get_entry o mlstringSyntax.dest_mlstring o fst o pairSyntax.dest_pair)
            |> SOME end end;

(* splits !xs. PRECONDITION (...) ==> Eval env (Var (Short name)) (P tm) *)
fun dest_abs_assum assum = let
  val (vs,body) = strip_forall assum
  val (pre,body) = if is_imp body then (fn (x,y) => (SOME x,y)) (dest_imp body)
                   else (NONE,body)
  in (vs,pre,body) end;

(* The abstract entries that are needed for the concretisation of the given
   entry. The assumptions of a certificate theorem mention both the constant and
   its ML name. An entry can only depend on older entries. *)
fun get_abs_deps (id,x) = let
  fun get_dep assum = let
    val (_,_,eval_tm) = dest_abs_assum assum
    val name = eval_tm |> rator |> rand |> rand |> rand |> mlstringSyntax.dest_mlstring
    val const = eval_tm |> rand |> rand
    fun is_dep (id1,x1) = is_abs_v_thm x1 andalso get_ml_name x1 = name andalso
                          is_older_v_thm id1 id
    in List.find is_dep (get_v_thm_entries const) end
  in List.mapPartial get_dep (filter is_abs_assum (hyp (get_cert x))) end;

(* all abstract entries needed for the given entries, oldest first *)
fun get_needed_entries entries = let
  fun add [] seen = seen
    | add ((entry as (id,_))::rest) seen =
        if isSome (Redblackmap.peek (seen,id)) then add rest seen else let
          val group = case get_rec_entries entry of NONE => [entry] | SOME es => es
          val seen = foldl (fn ((id,x),s) => Redblackmap.insert (s,id,x)) seen group
          in add (flatten (map get_abs_deps group) @ rest) seen end
  val needed = add entries
                 (Redblackmap.mkDict (pair_compare (String.compare,Int.compare)))
  in Listsort.sort (fn ((id1,_),(id2,_)) =>
                      if id1 = id2 then EQUAL else
                      if is_older_v_thm id1 id2 then LESS else GREATER)
       (Redblackmap.listItems needed) end;

(* Proves the assumptions about the variables that an abstract translation
   refers to. They are assumptions about the current environment. *)
fun prove_Eval_assumptions th = let
  fun prove_Eval_assum assum = let
    val (vs,pre,eval_tm) = dest_abs_assum assum
    val const = eval_tm |> rand |> rand
    fun failed msg = raise ERR "concretise"
      ("cannot refer to the translation of " ^ term_to_string const ^
       " using the ML variable in " ^ term_to_string (rand (rator eval_tm)) ^
       ", because " ^ msg)
    val eval_eq = (REWR_CONV Eval_Var_nsLookup THENC nsLookup_conv) eval_tm
    val goal = rhs (concl eval_eq)
    val _ = not (Feq goal) orelse failed "there is no such variable here"
    val v = rand goal
    val cert =
      case List.find (fn (_,x) => aconv (rand (concl (get_cert x))) v)
             (filter (not o is_abs_v_thm o snd) (get_v_thm_entries const)) of
        SOME (_,x) => get_cert x |> SPEC_ALL |> UNDISCH_ALL
      | NONE => failed ("it has the value " ^ term_to_string v)
    val (s,i) = match_term (concl cert) goal
    val lemma = EQ_MP (SYM eval_eq) (INST s (INST_TYPE i cert))
    in GENL vs (case pre of NONE => lemma | SOME p => DISCH p lemma) end
  in th |> hyp |> filter is_abs_assum |> map prove_Eval_assum
        |> foldl (uncurry PROVE_HYP) th |> SIMP_EqualityType_ASSUMS |> UNDISCH_ALL end;

(* Theories that were translated in parallel can each have a translation of the
   same constant. This tests whether there is already a declaration of the
   constant that can be used instead of the given entry. *)
fun is_already_declared (_,x) = let
  fun has_no_pre y = Teq (concl (get_pre y))
  fun is_visible y = let
    val _ = inst_v_thm y |> INST [env_tm |-> get_curr_env ()]
                         |> D |> clean_assumptions_quietly
    in true end handle HOL_ERR _ => false
  fun is_same (_,y) =
    not (is_abs_v_thm y) andalso get_ml_name x = get_ml_name y andalso
    aconv (get_const x) (get_const y) andalso has_no_pre y andalso
    get_scope y = get_curr_modules () andalso is_visible y
  in has_no_pre x andalso exists is_same (get_v_thm_entries (get_const x)) end;

(* replaces the abstract entries by declarations in the program *)
fun concretise_entries [] = ()
  | concretise_entries ((entry as (id,x))::rest) = let
  val group = case get_rec_entries entry of NONE => [entry] | SOME es => es
  val ids = map fst group
  val rest = filter (fn (id1,_) => not (mem id1 ids)) rest
  fun get_input (_,(name,ml_name,_,cert,_,_)) = (name,ml_name,cert)
  val prep = prove_Eval_assumptions
  fun store ((id,x),th) =
    (replace_v_thm id th; save_v_thm (get_name x) (normalise_v_thm th))
  val _ =
    if all is_already_declared group then List.app delete_v_thm ids else let
      val ths =
        case dest_abs_closure (get_cert x) of
          NONE => [declare_val prep (get_input entry)]
        | SOME v => if is_Recclosure v
                    then declare_rec_funs prep (map get_input group)
                    else [declare_fun prep (get_input entry)]
      in ignore (map store (zip group ths)) end
  in concretise_entries rest end;

fun concretise_main get_entries = let
  val _ = check_not_strict_abs "concretise"
            "concretise in a theory that uses translation_extends"
  in concretise_entries (get_needed_entries (get_entries ())) end;

(* concretises the given constants and everything that they depend on *)
fun concretise tms = let
  fun get_entry tm =
    case get_v_thm_entries_for_head tm of
      (entry as (_,x))::_ => if is_abs_v_thm x then SOME entry else NONE
    | [] => raise ERR "concretise" ("no translation found for " ^ term_to_string tm)
  in concretise_main (fn () => List.mapPartial get_entry tms) end;

fun concretise_all () = concretise_main get_abs_v_thm_entries;

fun clean_v_thms () = let
  val inst_env = INST [env_tm |-> get_curr_env()]
  (* abstract entries do not refer to the program *)
  fun is_reachable entry = is_abs_v_thm entry orelse
    ((can clean_assumptions_quietly (D (inst_env (inst_v_thm entry))))
     handle Interrupt => raise Interrupt | _ => false)
  (* An entry from an earlier theory was reachable at the end of that theory.
     It can only have become unreachable if this theory binds its name, or the
     name of a module that it is in, at the top level. *)
  val needs_check =
    case get_new_top_names () of
      NONE => K true
    | SOME names => let
        val names = HOLset.addList (HOLset.empty String.compare, names)
        fun bound s = HOLset.member (names,s)
        in fn (id,entry) => is_changed_v_thm id orelse
             bound (get_ml_name entry) orelse exists bound (get_scope entry) end
  fun keep (id,entry) = not (needs_check (id,entry)) orelse is_reachable entry
  val delete_count = if is_prog_changed () then filter_v_thm_entries keep else 0
  in if delete_count < 1 then () else
       print ("Removed " ^ int_to_string delete_count ^
              " unreachable v thms from translator's state.\n") end;
val _ = add_finalise_function clean_v_thms;

(*
val name = "hello"
val tm = ``1:num``
*)
fun declare_new_ref name tm = let
  val init_val_th = translate_tm tm
  val ml_thm = get_ml_prog_state ()
                 |> ml_progLib.clean_state
                 |> ml_progLib.get_thm_raw
  val state_tm = ml_thm |> concl |> rand
  val env_tm = get_env (get_ml_prog_state ())
  val env_var = init_val_th |> concl |> rator |> rator |> rand
  val init_val_th1 = INST [env_var|->env_tm] init_val_th |> D |> clean_assumptions
  val _ = MP (D init_val_th1) TRUTH handle HOL_ERR _ =>
          failwith "translate_new_ref failed: translation of init value has preconditions"
  val P_tm = init_val_th1 |> concl |> rand
  val uniq_thm =
    case unique_value_thm (rator P_tm) (rand P_tm) of
      SOME u => u
    | NONE => failwith ("translate_new_ref failed: the initial value of " ^
                name ^ " is not pinned uniquely by its type, so its \
                \representation may depend on the pointer-equality oracle")
  val th = MATCH_MP (MATCH_MP new_ref_thm uniq_thm) init_val_th1
  val th = CONV_RULE ((RATOR_CONV o RAND_CONV) EVAL) th
  val th = MP th TRUTH handle HOL_ERR _ =>
          failwith "translate_new_ref failed: init value not simple enough to prove no refs changed during evaluation of init value"
  val res = new_specification(name ^ "_def",[name ^ "_init_val"],th)
  val init_val_def = CONJUNCT1 res
  val curr_refs = mk_icomb(state_refs_tm,state_tm)
  val curr_refs_eq = EVAL curr_refs
  val curr_po = mk_icomb(state_ptr_eq_oracle_tm,state_tm)
  val curr_po_eq = EVAL curr_po
  val root_po = curr_po_eq |> concl |> rhs |> free_vars
                |> first (fn v => type_of v = type_of curr_po)
  val po_spec = skolem_spec_of_root "temp_ref_po" [name ^ "_po"]
                  (CONJUNCT2 res) [curr_refs, curr_po]
                  (curr_refs_eq,curr_po_eq) root_po |> UNDISCH_ALL
  (* the allocated location counts the refs already in the state; only the
     oracle after the allocation depends on the oracle before it *)
  val loc_tm = po_spec |> concl |> rand
  val loc_def = new_definition(name ^ "_loc_def",
                  mk_eq(mk_var(name ^ "_loc", type_of loc_tm), loc_tm))
  val v_def = CONJ init_val_def loc_def
  val eval_lemma = ISPEC state_tm (Q.GEN `s` evaluate_empty_state_IMP)
                   |> PURE_REWRITE_RULE [curr_refs_eq, curr_po_eq]
  val th = MATCH_MP eval_lemma (po_spec |> PURE_REWRITE_RULE[GSYM loc_def])
           |> PURE_REWRITE_RULE [APPEND]
  (* add_Dlet th name (get_ml_prog_state ()) *)
  val _ = ml_prog_update (add_Dlet th name)
  in allowing_rebind save_thm(name ^ "_def",v_def) end

end
