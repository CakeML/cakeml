(*
  Functions that convert the SML version of the CakeML AST, in astML.sml, to
  the corresponding HOL terms.
*)
structure astTermML =
struct

local
  open HolKernel boolLib astSyntax
  open astML (* last, since it reuses names from the structures above *)
  val mlstring_ty = mlstringSyntax.mlstring_ty
  val locs_ty = mk_thy_type{Thy="ast",Tyop="locs",Args=[]}
  val NoLocs_tm = prim_mk_const{Thy="ast",Name="NoLocs"}
  val Locs_tm = prim_mk_const{Thy="ast",Name="Locs"}
  val Float64_tm = prim_mk_const{Thy="ast",Name="Float64"}
  val Pas_tm = prim_mk_const{Thy="ast",Name="Pas"}
  val fun_ty = pairSyntax.list_mk_prod [mlstring_ty,mlstring_ty,exp_ty]
  val con_ty = pairSyntax.mk_prod (mlstring_ty, listSyntax.mk_list_type ast_t_ty)
  val tdef_ty = pairSyntax.list_mk_prod
    [listSyntax.mk_list_type mlstring_ty, mlstring_ty,
     listSyntax.mk_list_type con_ty]
  fun mk_list f ty xs = listSyntax.mk_list (map f xs, ty)
  fun mk_option f ty NONE = optionSyntax.mk_none ty
    | mk_option f ty (SOME x) = optionSyntax.mk_some (f x)
  val from_str = mlstringSyntax.mk_mlstring
  val from_strs = mk_list from_str mlstring_ty
  fun from_int i = intSyntax.term_of_int (Arbint.fromString (LargeInt.toString i))
  fun from_word64 w =
    wordsSyntax.mk_wordi
      (Arbnum.fromString (LargeInt.toString (Word64.toLargeInt w)), 64)
in

fun from_id (Short n) = mk_Short (from_str n)
  | from_id (Long (m,i)) = mk_Long (from_str m, from_id i)

val from_id_option = mk_option from_id ml_str_id_ty

fun from_lit (IntLit i) = mk_IntLit (from_int i)
  | from_lit (Char c) = mk_Char (stringSyntax.fromMLchar c)
  | from_lit (StrLit s) = mk_StrLit (from_str s)
  | from_lit (Word64 w) = mk_Word64 (from_word64 w)
  | from_lit (Float64 w) = mk_comb (Float64_tm, from_word64 w)

fun from_op Opapp = astSyntax.Opapp
  | from_op Opref = astSyntax.Opref
  | from_op (FFI s) = mk_FFI (from_str s)

fun from_ast_t (Atvar n) = mk_Atvar (from_str n)
  | from_ast_t (Atfun (t1,t2)) = mk_Atfun (from_ast_t t1, from_ast_t t2)
  | from_ast_t (Attup ts) = mk_Attup (from_ast_ts ts)
  | from_ast_t (Atapp (ts,n)) = mk_Atapp (from_ast_ts ts, from_id n)

and from_ast_ts ts = mk_list from_ast_t ast_t_ty ts

fun from_pat Pany = astSyntax.Pany
  | from_pat (Pvar n) = mk_Pvar (from_str n)
  | from_pat (Plit l) = mk_Plit (from_lit l)
  | from_pat (Pcon (n,ps)) =
      mk_Pcon (from_id_option n, mk_list from_pat pat_ty ps)
  | from_pat (Pref p) = mk_Pref (from_pat p)
  | from_pat (Pas (p,n)) = list_mk_comb (Pas_tm, [from_pat p, from_str n])
  | from_pat (Ptannot (p,t)) = mk_Ptannot (from_pat p, from_ast_t t)

fun from_lop Andalso = astSyntax.Andalso
  | from_lop Orelse = astSyntax.Orelse

fun from_locs NoLocs = NoLocs_tm
  | from_locs (Locs (l1,l2)) = let
      fun f (r,c) = pairSyntax.mk_pair (from_int (LargeInt.fromInt r),
                                        from_int (LargeInt.fromInt c))
    in list_mk_comb (Locs_tm, [f l1, f l2]) end

fun from_exp (Raise e) = mk_Raise (from_exp e)
  | from_exp (Handle (e,pes)) = mk_Handle (from_exp e, from_pes pes)
  | from_exp (Lit l) = mk_Lit (from_lit l)
  | from_exp (Con (n,es)) = mk_Con (from_id_option n, from_exps es)
  | from_exp (Ident n) = mk_Ident (from_id n)
  | from_exp (Fun (n,e)) = mk_Fun (from_str n, from_exp e)
  | from_exp (App (opn,es)) = mk_App (from_op opn, from_exps es)
  | from_exp (Log (l,e1,e2)) = mk_Log (from_lop l, from_exp e1, from_exp e2)
  | from_exp (If (e1,e2,e3)) = mk_If (from_exp e1, from_exp e2, from_exp e3)
  | from_exp (Mat (e,pes)) = mk_Mat (from_exp e, from_pes pes)
  | from_exp (Let (n,e1,e2)) =
      mk_Let (mk_option from_str mlstring_ty n, from_exp e1, from_exp e2)
  | from_exp (Letrec (funs,e)) = mk_Letrec (from_funs funs, from_exp e)
  | from_exp (Tannot (e,t)) = mk_Tannot (from_exp e, from_ast_t t)
  | from_exp (Lannot (e,l)) = mk_Lannot (from_exp e, from_locs l)
  | from_exp (Open (path,e)) = mk_Open (from_strs path, from_exp e)

and from_exps es = mk_list from_exp exp_ty es

and from_pes pes =
  mk_list (fn (p,g,e) => pairSyntax.list_mk_pair
    [from_pat p, mk_option from_exp exp_ty g, from_exp e]) pat_exp_ty pes

and from_funs funs =
  mk_list (fn (f,(x,e)) => pairSyntax.list_mk_pair [from_str f, from_str x, from_exp e])
    fun_ty funs

fun from_type_def tds = let
  fun from_con (n,ts) = pairSyntax.mk_pair (from_str n, from_ast_ts ts)
  fun from_td (vs,n,cons) =
    pairSyntax.list_mk_pair [from_strs vs, from_str n, mk_list from_con con_ty cons]
  in mk_list from_td tdef_ty tds end

fun from_dec (Dlet (l,p,e)) = mk_Dlet (from_locs l, from_pat p, from_exp e)
  | from_dec (Dletrec (l,funs)) = mk_Dletrec (from_locs l, from_funs funs)
  | from_dec (Dtype (l,tds)) = mk_Dtype (from_locs l, from_type_def tds)
  | from_dec (Dtabbrev (l,vs,n,t)) =
      mk_Dtabbrev (from_locs l, from_strs vs, from_str n, from_ast_t t)
  | from_dec (Dexn (l,n,ts)) = mk_Dexn (from_locs l, from_str n, from_ast_ts ts)
  | from_dec (Dmod (n,ds)) = mk_Dmod (from_str n, from_decs ds)
  | from_dec (Dlocal (ds1,ds2)) = mk_Dlocal (from_decs ds1, from_decs ds2)
  | from_dec (Dopen (l,path)) = mk_Dopen (from_locs l, from_strs path)

and from_decs ds = mk_list from_dec dec_ty ds

end

end
