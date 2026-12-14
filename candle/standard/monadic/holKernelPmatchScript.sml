(*
  This file proves alternative definitions of those HOL kernel
  functions that have complex pattern matching. The new definitions
  use PMATCH-based pmatch expressions instead of HOL's standard
  per-datatype case constants.
*)
Theory holKernelPmatch
Ancestors
  patternMatches ml_monadBase holKernel
Libs
  preamble patternMatchesLib patternMatchesSyntax

val _ = monadsyntax.temp_add_monadsyntax()

val _ = monadsyntax.temp_enable_monad "st_ex";

Overload failwith[local] = ``raise_Failure``
Overload raise_clash[local] = ``raise_Clash``
Overload handle_clash[local] = ``handle_Clash``

val _ = hide "state";

Type M = ``: hol_refs -> ('a, hol_exn) exc # hol_refs``

(* TODO: stolen from deepMatchesLib.sml; should be exported? *)
Theorem PAIR_EQ_COLLAPSE[local]:
  (((FST x = (a:'a)) /\ (SND x = (b:'b))) = (x = (a, b)))
Proof
  Cases_on `x` THEN SIMP_TAC std_ss [] THEN METIS_TAC[]
QED

val pabs_elim_ss =
    simpLib.conv_ss
      {name  = "PABS_ELIM_CONV",
       trace = 2,
       key   = SOME ([],``UNCURRY (f:'a -> 'b -> bool)``),
       conv  = K (K pairTools.PABS_ELIM_CONV)}

val select_conj_ss =
    simpLib.conv_ss
      {name  = "SELECT_CONJ_SS_CONV",
       trace = 2,
       key   = SOME ([],``$@ (f:'a -> bool)``),
       conv  = K (K (SIMP_CONV (std_ss++boolSimps.CONJ_ss) []))};

val static_ss = simpLib.merge_ss
  [pabs_elim_ss,
   pairSimps.paired_forall_ss,
   pairSimps.paired_exists_ss,
   pairSimps.gen_beta_ss,
   select_conj_ss,
   elim_fst_snd_select_ss,
   boolSimps.EQUIV_EXTRACT_ss,
   simpLib.rewrites [
     some_var_bool_T, some_var_bool_F,
     GSYM boolTheory.F_DEF,
     pairTheory.EXISTS_PROD,
     pairTheory.FORALL_PROD,
     PMATCH_ROW_EQ_NONE,
     PMATCH_ROW_COND_def,
     PAIR_EQ_COLLAPSE,
     oneTheory.one]];

fun rc_ss gl = srw_ss() ++ simpLib.merge_ss (static_ss :: gl)
(* -- *)

fun fix def name rwth =
  def |> CONV_RULE(STRIP_QUANT_CONV(RAND_CONV(REWR_CONV rwth)))
      |> curry save_thm name

val monadtac =
  simp[FUN_EQ_THM,st_ex_bind_def] >> gen_tac

val tac =
  BasicProvers.PURE_CASE_TAC >>
  FULL_SIMP_TAC (rc_ss []) [PMATCH_EVAL, PMATCH_ROW_COND_def,
    PMATCH_INCOMPLETE_def]

val _ = patternMatchesSyntax.temp_enable_pmatch();

Theorem codomain_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL holSyntaxTheory.codomain_raw))) =
    pmatch ty of Tyapp n (y::x::xs) => x | _ => ty
Proof
  rpt tac
QED
val res = fix holSyntaxTheory.codomain_raw "codomain_def" codomain_PMATCH

Theorem rev_assocd_type_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL rev_assocd_type_def))) =
    pmatch l of
       (x,y)::l1 => if type_eq y a then x else rev_assocd_type a l1 d
     | _ => d
Proof
  rpt tac
QED
val res = fix rev_assocd_type_def "rev_assocd_type_def" rev_assocd_type_PMATCH

Theorem rev_assocd_term_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL rev_assocd_term_def))) =
    pmatch l of
       (x,y)::l1 => if term_eq y a then x else rev_assocd_term a l1 d
     | _ => d
Proof
  rpt tac
QED
val res = fix rev_assocd_term_def "rev_assocd_term_def" rev_assocd_term_PMATCH

Theorem type_of_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL type_of_def))) =
    pmatch tm of
    | Var _ ty => return ty
    | Const _ ty => return ty
    | Comb s _
        => do ty <- type_of s ;
              x <- dest_type ty ;
              pmatch x of | (_,_::ty1::_) => return ty1
                        | _ => failwith «match»
           od
    | Abs (Var _ ty) t
        => do x <- type_of t; return (mk_fun_ty ty x) od
    | _ => failwith «match»
Proof
  monadtac >> rpt tac
QED
val res = fix type_of_def "type_of_def" type_of_PMATCH

Theorem raconv_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL raconv_def))) =
    if ptr_eq tm1 tm2 ∧ EVERY (λ(x,y). term_eq x y) env then T else
    pmatch (tm1,tm2) of
    | (Var _ _, Var _ _) => alphavars env tm1 tm2
    | (Const _ _, Const _ _) => (term_eq tm1 tm2)
    | (Comb s1 t1, Comb s2 t2)
        => raconv env s1 s2 ∧ raconv env t1 t2
    | (Abs v1 t1, Abs v2 t2)
        => (pmatch (v1,v2) of
            | (Var n1 ty1,Var n2 ty2)
                => (type_eq ty1 ty2) ∧ raconv ((v1,v2)::env) t1 t2
            | _ => F)
    | _ => F
Proof
  rpt tac
QED
val res = fix raconv_def "raconv_def" raconv_PMATCH

Theorem is_var_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL is_var_def))) =
    pmatch x of (Var _ _) => T | _ => F
Proof
  rpt tac
QED
val res = fix is_var_def "is_var_def" is_var_PMATCH

Theorem is_const_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL is_const_def))) =
    pmatch x of (Const _ _) => T | _ => F
Proof
  rpt tac
QED
val res = fix is_const_def "is_const_def" is_const_PMATCH

Theorem is_abs_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL is_abs_def))) =
    pmatch x of (Abs _ _) => T | _ => F
Proof
  rpt tac
QED
val res = fix is_abs_def "is_abs_def" is_abs_PMATCH

Theorem is_comb_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL is_comb_def))) =
    pmatch x of (Comb _ _) => T | _ => F
Proof
  rpt tac
QED
val res = fix is_comb_def "is_comb_def" is_comb_PMATCH

Theorem mk_abs_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL mk_abs_def))) =
    pmatch bvar of Var n ty => return (Abs bvar bod)
    | _ => failwith «mk_abs: not a variable»
Proof
  rpt tac
QED
val res = fix mk_abs_def "mk_abs_def" mk_abs_PMATCH

Theorem mk_comb_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL mk_comb_def))) =
    do tyf <- type_of f ;
       tya <- type_of a ;
       pmatch tyf of
         Tyapp «fun» [ty;_] => if type_eq tya ty then return (Comb f a) else
                                 failwith «mk_comb: types do not agree»
       | _ => failwith «mk_comb: types do not agree»
    od
Proof
  monadtac >> rpt tac
QED
val res = fix mk_comb_def "mk_comb_def" mk_comb_PMATCH

Theorem dest_var_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL dest_var_def))) =
    pmatch tm of Var s ty => return (s,ty)
            | _ => failwith «dest_var: not a variable»
Proof
  rpt tac
QED
val res = fix dest_var_def "dest_var_def" dest_var_PMATCH

Theorem dest_const_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL dest_const_def))) =
    pmatch tm of Const s ty => return (s,ty)
            | _ => failwith «dest_const: not a constant»
Proof
  rpt tac
QED
val res = fix dest_const_def "dest_const_def" dest_const_PMATCH

Theorem dest_comb_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL dest_comb_def))) =
    pmatch tm of Comb f x => return (f,x)
            | _ => failwith «dest_comb: not a combination»
Proof
  rpt tac
QED
val res = fix dest_comb_def "dest_comb_def" dest_comb_PMATCH

Theorem dest_abs_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL dest_abs_def))) =
    pmatch tm of Abs v b => return (v,b)
            | _ => failwith «dest_abs: not an abstraction»
Proof
  rpt tac
QED
val res = fix dest_abs_def "dest_abs_def" dest_abs_PMATCH

Theorem vfree_in_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL holKernelTheory.vfree_in_def))) =
    pmatch tm of
    | Abs bv bod => ~term_eq v bv ∧ vfree_in v bod
    | Comb s t => vfree_in v s ∨ vfree_in v t
    | _ => term_eq tm v
Proof
  rpt tac
QED
val res = fix holKernelTheory.vfree_in_def "vfree_in_def" vfree_in_PMATCH

Theorem rator_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL rator_def))) =
    pmatch tm of
      Comb l r => return l
    | _ => failwith «rator: Not a combination»
Proof
  rpt tac
QED
val res = fix rator_def "rator_def" rator_PMATCH

Theorem rand_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL rand_def))) =
    pmatch tm of
      Comb l r => return r
    | _ => failwith «rand: Not a combination»
Proof
  rpt tac
QED
val res = fix rand_def "rand_def" rand_PMATCH

Theorem dest_eq_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL dest_eq_def))) =
    pmatch tm of
      Comb (Comb (Const «=» _) l) r => return (l,r)
    | _ => failwith «dest_eq»
Proof
  rpt tac
QED
val res = fix dest_eq_def "dest_eq_def" dest_eq_PMATCH

Theorem is_eq_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL is_eq_def))) =
    pmatch tm of
      Comb (Comb (Const «=» _) l) r => T
    | _ => F
Proof
  rpt tac
QED
val res = fix is_eq_def "is_eq_def" is_eq_PMATCH

Theorem TRANS_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL TRANS_def))) =
    pmatch (c1,c2) of
      (Comb eql m1, Comb (Comb (Const «=» _) m2) r) =>
        (pmatch eql of
           (Comb (Const «=» _) l) =>
            if aconv m1 m2 then return (Sequent (term_union asl1 asl2) (Comb eql r))
            else failwith «TRANS»
         | _ => failwith «TRANS»)
    | _ => failwith «TRANS»
Proof
  rpt tac
QED
val res = fix TRANS_def "TRANS_def" TRANS_PMATCH

Theorem MK_COMB_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL MK_COMB_def))) =
   pmatch (c1,c2) of
     (Comb (Comb (Const «=» _) l1) r1, Comb (Comb (Const «=» _) l2) r2) =>
       do r1_ty <- type_of r1;
          (pmatch r1_ty of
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
   | _ => failwith «MK_COMB: not both equations»
Proof
  monadtac >> rpt tac
QED
val res = fix MK_COMB_def "MK_COMB_def" MK_COMB_PMATCH

Theorem ABS_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL ABS_def))) =
    pmatch (v,c) of
      (Var _ _, Comb (Comb (Const «=» _) l) r) =>
        if EXISTS (vfree_in v) asl
        then failwith «ABS: variable is free in assumptions»
        else do eq <- safe_mk_eq (Abs v l) (Abs v r) ;
                return (Sequent asl eq) od
    | (_, _) => failwith «ABS: not an equation»
Proof
  BasicProvers.CASE_TAC >> rpt tac
QED
val res = fix ABS_def "ABS_def" ABS_PMATCH

Theorem BETA_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL BETA_def))) =
    pmatch tm of
      Comb (Abs v bod) arg =>
        if term_eq arg v then do eq <- safe_mk_eq tm bod ; return (Sequent [] eq) od
        else failwith «BETA: not a trivial beta-redex»
    | _ => failwith «BETA: not a trivial beta-redex»
Proof
  rpt tac
QED
val res = fix BETA_def "BETA_def" BETA_PMATCH

Theorem EQ_MP_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL EQ_MP_def))) =
    pmatch eq of
      Comb (Comb (Const «=» _) l) r =>
        if aconv l c then return (Sequent (term_union asl1 asl2) r)
                     else failwith «EQ_MP»
    | _ => failwith «EQ_MP»
Proof
  rpt tac
QED
val res = fix EQ_MP_def "EQ_MP_def" EQ_MP_PMATCH

Theorem SYM_PMATCH[local]:
   ^(rhs(concl(SPEC_ALL SYM_def))) =
    pmatch eq of
      Comb (Comb (Const «=» t) l) r =>
        return (Sequent asl (Comb (Comb (Const «=» t) r) l))
    | _ => failwith «SYM»
Proof
  rpt tac
QED
val res = fix SYM_def "SYM_def" SYM_PMATCH
