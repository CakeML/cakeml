(*
  Code quality tests for pattern matching, i.e. tests that show the BVL code
  that is generated for pattern matches and for andalso and orelse.

  Common pattern matches become a few Ifs. Join and Exit are only used where
  code would otherwise be duplicated, or where the test of a guard can fail.
*)
Theory pattern_match_test[no_sig_docs]
Ancestors
  equality_test to_data_cv backend x64_config
Libs
  preamble cv_transLib

(*---------------------------------------------------------------------------*
   Source programs
 *---------------------------------------------------------------------------*)

(* fun f x = e *)
Definition fun_x_def:
  fun_x e = [Dlet NoLocs (Pvar «f») (Fun «x» e); keep_f]
End

(* fun f x = case x of rows *)
Definition case_x_def:
  case_x rows = fun_x (Mat var_x rows)
End

Definition nil_def:
  nil = Pcon (SOME (Short «[]»)) []
End

Definition cons_def:
  cons p q = Pcon (SOME (Short «::»)) [p; q]
End

Definition pair_def:
  pair p q = Pcon NONE [p; q:ast$pat]
End

Definition var_def:
  var v = Var (Short v)
End

Definition int_def:
  int i = Lit (IntLit i)
End

(* v < i *)
Definition less_def:
  less v i = App (Test (Compare Lt) IntT) [var v; int i]
End

(* (v,v,v): a right-hand side that is too large to be copied *)
Definition triple_def:
  triple v = Con NONE [var v; var v; var v]
End

val _ = cv_auto_trans fun_x_def;
val _ = cv_auto_trans case_x_def;
val _ = cv_auto_trans nil_def;
val _ = cv_auto_trans cons_def;
val _ = cv_auto_trans pair_def;
val _ = cv_auto_trans var_def;
val _ = cv_auto_trans int_def;
val _ = cv_auto_trans less_def;
val _ = cv_auto_trans triple_def;

val conf_tm = EVAL “x64_backend_config” |> concl |> rand;

Overload conf[local] = conf_tm;

(* abbreviations for BVL code *)
Overload const[local] = “λi. bvl$Op (IntOp (Const i)) []”;
Overload el[local] = “λi x. bvl$Op (MemOp El) [const i; x]”;
Overload is_nil[local] = “λx. bvl$Op (BlockOp (TagLenEq 0 0)) [x]”;
Overload is_int[local] = “λi x. bvl$Op (BlockOp (EqualConst (Int i))) [x]”;
Overload is_less[local] = “λx i. bvl$Op (IntOp Less) [const i; x]”;

(* proves lhs = rhs by evaluating lhs with cv_eval *)
val cv_eval_tac = CONV_TAC (LAND_CONV cv_eval) \\ rewrite_tac [];

(*---------------------------------------------------------------------------*
   Patterns without guards
 *---------------------------------------------------------------------------*)

(* [] => 0 | y::_ => y *)
Theorem one_list[local]:
  bvl_of_f conf
    (case_x [(nil,NONE,int 0); (cons (Pvar «y») Pany,NONE,var «y»)]) =
  SOME (Let [Var 0]
          (If (is_nil (Var 0)) (const 0)
             (Let [el 0 (Var 0)] (Let [Var 0] (Var 0)))))
Proof
  cv_eval_tac
QED

(* ([],_) => 1 | (_,[]) => 2 | (_::_,_::_) => 3: two tests suffice *)
Theorem two_lists[local]:
  bvl_of_f conf
    (case_x
       [(pair nil Pany,NONE,int 1);
        (pair Pany nil,NONE,int 2);
        (pair (cons Pany Pany) (cons Pany Pany),NONE,int 3)]) =
  SOME (Let [Var 0]
          (If (is_nil (el 0 (Var 0))) (const 1)
             (If (is_nil (el 1 (Var 0))) (const 2) (const 3))))
Proof
  cv_eval_tac
QED

(* 5 => 1 | 7 => 2 | _ => 3 *)
Theorem int_literals[local]:
  bvl_of_f conf
    (case_x
       [(Plit (IntLit 5),NONE,int 1);
        (Plit (IntLit 7),NONE,int 2);
        (Pany,NONE,int 3)]) =
  SOME (Let [Var 0]
          (If (is_int 5 (Var 0)) (const 1)
             (If (is_int 7 (Var 0)) (const 2) (const 3))))
Proof
  cv_eval_tac
QED

(* y::_ => y: raises Bind for [] *)
Theorem not_exhaustive[local]:
  bvl_of_f conf
    (case_x [(cons (Pvar «y») Pany,NONE,var «y»)]) =
  SOME (Let [Var 0]
          (If (is_nil (Var 0)) (Raise (Op (BlockOp (Cons 10)) []))
             (Let [el 0 (Var 0)] (Let [Var 0] (Var 0)))))
Proof
  cv_eval_tac
QED

(* x 0 handle Subscript => 1 | Div => 2: other exceptions are raised again *)
Theorem handle_rows[local]:
  bvl_of_f conf
    (fun_x
       (Handle (App Opapp [var_x; int 0])
          [(Pcon (SOME (Short «Subscript»)) [],NONE,int 1);
           (Pcon (SOME (Short «Div»)) [],NONE,int 2)])) =
  SOME (Handle
          (Let [const 0; Var 0]
             (If (is_int 0 (mk_elem_at (Var 1) 1))
                (Call 0 NONE [Var 0; Var 1; mk_elem_at (Var 1) 0])
                (Call 0 (SOME 0) [Var 0; Var 1])))
          (If (Op (BlockOp (TagLenEq 16 0)) [Var 0]) (const 1)
             (If (Op (BlockOp (TagLenEq 14 0)) [Var 0]) (const 2)
                (Raise (Var 0)))))
Proof
  cv_eval_tac
QED

(* right-hand sides that can be reached in several ways are not copied *)

(* (0,0) => 0 | (1,1) => 1 | y => (y,y,y) *)
Theorem overlapping[local]:
  bvl_of_f conf
    (case_x
       [(pair (Plit (IntLit 0)) (Plit (IntLit 0)),NONE,int 0);
        (pair (Plit (IntLit 1)) (Plit (IntLit 1)),NONE,int 1);
        (Pvar «y»,NONE,triple «y»)]) =
  SOME (Let [Var 0]
          (Join 1 (Op (BlockOp (Cons 0)) [Var 0; Var 0; Var 0])
             (If (is_int 0 (el 0 (Var 0)))
                (If (is_int 0 (el 1 (Var 0))) (const 0)
                   (Let [Var 0] (Exit 0 [Var 0])))
                (If (is_int 1 (el 0 (Var 0)))
                   (If (is_int 1 (el 1 (Var 0))) (const 1)
                      (Let [Var 0] (Exit 0 [Var 0])))
                   (Let [Var 0] (Exit 0 [Var 0]))))))
Proof
  cv_eval_tac
QED

(* 5 | 7 => (x,x,x) | _ => 1 *)
Theorem or_literals[local]:
  bvl_of_f conf
    (case_x
       [(Por (Plit (IntLit 5)) (Plit (IntLit 7)),NONE,triple «x»);
        (Pany,NONE,int 1)]) =
  SOME (Let [Var 0]
          (Join 0 (Op (BlockOp (Cons 0)) [Var 1; Var 1; Var 1])
             (If (is_int 5 (Var 0)) (Exit 0 [])
                (If (is_int 7 (Var 0)) (Exit 0 []) (const 1)))))
Proof
  cv_eval_tac
QED

(* ([],y) | (y::_,[]) => (y,y,y) | _ => 1: y is an argument of the join point *)
Theorem or_variable[local]:
  bvl_of_f conf
    (case_x
       [(Por (pair nil (Pvar «y»)) (pair (cons (Pvar «y») Pany) nil),NONE,
         triple «y»);
        (Pany,NONE,int 1)]) =
  SOME (Let [Var 0]
          (Join 1 (Op (BlockOp (Cons 0)) [Var 0; Var 0; Var 0])
             (If (is_nil (el 0 (Var 0)))
                (Let [el 1 (Var 0)] (Let [Var 0] (Exit 0 [Var 0])))
                (If (is_nil (el 1 (Var 0)))
                   (Let [el 0 (Var 0)]
                      (Let [el 0 (Var 0)] (Let [Var 0] (Exit 0 [Var 0]))))
                   (const 1)))))
Proof
  cv_eval_tac
QED

(*---------------------------------------------------------------------------*
   Patterns with guards
 *---------------------------------------------------------------------------*)

(* y::_ if y < 5 => y | [] => 0 | _ => (x,x,x): x is only tested once *)
Theorem guard[local]:
  bvl_of_f conf
    (case_x
       [(cons (Pvar «y») Pany,SOME (less «y» 5),var «y»);
        (nil,NONE,int 0);
        (Pany,NONE,triple «x»)]) =
  SOME (Let [Var 0]
          (If (is_nil (Var 0)) (const 0)
             (Join 0 (Op (BlockOp (Cons 0)) [Var 1; Var 1; Var 1])
                (Let [el 0 (Var 0)]
                   (Let [Var 0]
                      (If (is_less (Var 0) 5) (Var 0) (Exit 0 [])))))))
Proof
  cv_eval_tac
QED

(* y if y < 5 => 1 | y if y < 7 => 2 | _ => 3 *)
Theorem two_guards[local]:
  bvl_of_f conf
    (case_x
       [(Pvar «y»,SOME (less «y» 5),int 1);
        (Pvar «y»,SOME (less «y» 7),int 2);
        (Pany,NONE,int 3)]) =
  SOME (Let [Var 0]
          (Join 0
             (Join 0 (const 3)
                (Let [Var 0]
                   (If (is_less (Var 0) 7) (const 2) (Exit 0 []))))
             (Let [Var 0] (If (is_less (Var 0) 5) (const 1) (Exit 0 [])))))
Proof
  cv_eval_tac
QED

(* ref y if y < 5 => 1 | ref y => y: a guard might assign to the reference, so
   the reference is read again after the guard *)
Theorem guard_and_ref[local]:
  bvl_of_f conf
    (case_x
       [(Pref (Pvar «y»),SOME (less «y» 5),int 1);
        (Pref (Pvar «y»),NONE,var «y»)]) =
  SOME (Let [Var 0]
          (Join 0 (Let [el 0 (Var 0)] (Let [Var 0] (Var 0)))
             (Let [el 0 (Var 0)]
                (Let [Var 0]
                   (If (is_less (Var 0) 5) (const 1) (Exit 0 []))))))
Proof
  cv_eval_tac
QED

(*---------------------------------------------------------------------------*
   andalso and orelse
 *---------------------------------------------------------------------------*)

(* if x < 5 andalso x < 7 then 0 else (x,x,x) *)
Theorem if_andalso[local]:
  bvl_of_f conf
    (fun_x (If (Log Andalso (less «x» 5) (less «x» 7))
              (int 0) (triple «x»))) =
  SOME (Join 0 (Op (BlockOp (Cons 0)) [Var 0; Var 0; Var 0])
          (If (is_less (Var 0) 5)
             (If (is_less (Var 0) 7) (const 0) (Exit 0 []))
             (Exit 0 [])))
Proof
  cv_eval_tac
QED

(* if x < 5 orelse x < 7 then (x,x,x) else 0 *)
Theorem if_orelse[local]:
  bvl_of_f conf
    (fun_x (If (Log Orelse (less «x» 5) (less «x» 7))
              (triple «x») (int 0))) =
  SOME (Join 0 (Op (BlockOp (Cons 0)) [Var 0; Var 0; Var 0])
          (If (is_less (Var 0) 5) (Exit 0 [])
             (If (is_less (Var 0) 7) (Exit 0 []) (const 0))))
Proof
  cv_eval_tac
QED

(* if x < 5 andalso x < 7 then (x,x,x) else 0: 0 is copied, since it is small *)
Theorem if_andalso_small[local]:
  bvl_of_f conf
    (fun_x (If (Log Andalso (less «x» 5) (less «x» 7))
              (triple «x») (int 0))) =
  SOME (If (is_less (Var 0) 5)
          (If (is_less (Var 0) 7)
             (Op (BlockOp (Cons 0)) [Var 0; Var 0; Var 0])
             (const 0))
          (const 0))
Proof
  cv_eval_tac
QED
