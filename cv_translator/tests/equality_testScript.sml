(*
  Code quality tests for equality, i.e. tests that show which equality checks
  end up in the generated code.

  The first part runs the compiler from source to BVL and shows that each
  equality test against a constant, whether it is polymorphic or specific to one
  type, becomes a check that is specialised to that constant. It also shows that
  type-specific equality tests without constants remain type specific.

  The second part shows the wordLang code that is generated for each of the
  type-specific equality tests: data that is represented by pointers is checked
  for pointer equality before its content is compared.
*)
Theory equality_test[no_sig_docs]
Ancestors
  to_data_cv backend x64_config data_to_word
Libs
  preamble cv_transLib

(*---------------------------------------------------------------------------*
   Source to BVL
 *---------------------------------------------------------------------------*)

Definition find_body_def:
  find_body name [] = NONE ∧
  find_body name ((_:num,_:num,body:bvl$exp,m)::rest) =
    case m of
    | Metadata n _ => if n = name then SOME body else find_body name rest
    | _ => find_body name rest
End

(* the BVL code for the function that is called f in the source program *)
Definition bvl_of_f_def:
  bvl_of_f conf prog = find_body «f» (SND (to_bvl conf prog))
End

(* The basis library defines equality functions, all of them called =, as
   wrappers around the equality primitives. The programs below are not type
   checked: the final declaration only keeps f alive. *)
Definition keep_f_def:
  keep_f = Dlet NoLocs Pany (App Opapp [Var (Short «f»); Var (Short «f»)])
End

Definition with_eq_def:
  with_eq op f_dec =
    [Dmod «M» [Dlet NoLocs (Pvar «=»)
       (Fun «a» (Fun «b» (App op [Var (Short «a»); Var (Short «b»)])))];
     f_dec; keep_f]
End

Definition var_x_def:
  var_x = Var (Short «x»)
End

Definition call_eq_def:
  call_eq e1 e2 = App Opapp [App Opapp [Var (Long «M» (Short «=»)); e1]; e2]
End

(* fun f x = M.= x c *)
Definition eq_right_def:
  eq_right op c =
    with_eq op (Dlet NoLocs (Pvar «f») (Fun «x» (call_eq var_x c)))
End

(* fun f x = M.= c x *)
Definition eq_left_def:
  eq_left op c =
    with_eq op (Dlet NoLocs (Pvar «f») (Fun «x» (call_eq c var_x)))
End

(* fun f x y = M.= x y *)
Definition eq_vars_def:
  eq_vars op =
    with_eq op (Dlet NoLocs (Pvar «f»)
      (Fun «x» (Fun «y» (call_eq var_x (Var (Short «y»))))))
End

(* fun f x = if M.= x c then 1 else 2 *)
Definition if_eq_right_def:
  if_eq_right op c =
    with_eq op (Dlet NoLocs (Pvar «f») (Fun «x»
      (If (call_eq var_x c) (Lit (IntLit 1)) (Lit (IntLit 2)))))
End

(* fun f x = op x c, i.e. the primitive applied directly *)
Definition prim_right_def:
  prim_right op c =
    [Dlet NoLocs (Pvar «f») (Fun «x» (App op [var_x; c])); keep_f]
End

(* val = = ...; fun f x = x = c, i.e. a wrapper that is not in a module *)
Definition top_eq_right_def:
  top_eq_right op c =
    [Dlet NoLocs (Pvar «=»)
       (Fun «a» (Fun «b» (App op [Var (Short «a»); Var (Short «b»)])));
     Dlet NoLocs (Pvar «f»)
       (Fun «x» (App Opapp [App Opapp [Var (Short «=»); var_x]; c]));
     keep_f]
End

val _ = cv_auto_trans bvl_of_f_def;
val _ = cv_auto_trans eq_right_def;
val _ = cv_auto_trans eq_left_def;
val _ = cv_auto_trans if_eq_right_def;
val _ = cv_auto_trans eq_vars_def;
val _ = cv_auto_trans prim_right_def;
val _ = cv_auto_trans top_eq_right_def;

val conf_tm = EVAL “x64_backend_config” |> concl |> rand;

Overload conf[local] = conf_tm;

val big = “1267650600228229401496703205376:int”;

Overload big[local] = big;

(* proves lhs = rhs by evaluating lhs with cv_eval *)
val cv_eval_tac = CONV_TAC (LAND_CONV cv_eval) \\ rewrite_tac [];

(* Equality tests against constants: each test is a single check that is
   specialised to the constant, and the constant is not lifted out of f *)

Theorem poly_eq_string[local]:
  bvl_of_f conf (eq_right Equality (Lit (StrLit «hi»))) =
  SOME (Op (BlockOp (EqualConst (Str «hi»))) [Var 0])
Proof
  cv_eval_tac
QED

Theorem poly_eq_bignum[local]:
  bvl_of_f conf (eq_right Equality (Lit (IntLit big))) =
  SOME (Op (BlockOp (EqualConst (Int big))) [Var 0])
Proof
  cv_eval_tac
QED

Theorem poly_eq_nullary_constructor[local]:
  bvl_of_f conf (eq_right Equality (Con (SOME (Short «True»)) [])) =
  SOME (Op (BlockOp (TagLenEq 1 0)) [Var 0])
Proof
  cv_eval_tac
QED

(* if x = (4,"hi") then 1 else 2: the constant tuple is never built; the
   polymorphic equality test becomes a test of the tag and length followed by
   a type-specific test of each field *)
Theorem poly_eq_tuple[local]:
  bvl_of_f conf
    (if_eq_right Equality (Con NONE [Lit (IntLit 4); Lit (StrLit «hi»)])) =
  SOME (If (Let [Var 0]
              (If (Op (BlockOp (TagLenEq 0 2)) [Var 0])
                 (If (Op (BlockOp (EqualConst (Int 4))) [mk_elem_at (Var 0) 0])
                    (Op (BlockOp (EqualConst (Str «hi»))) [mk_elem_at (Var 0) 1])
                    mk_unit) mk_unit))
         (Op (IntOp (Const 1)) []) (Op (IntOp (Const 2)) []))
Proof
  cv_eval_tac
QED

Theorem int_eq_small[local]:
  bvl_of_f conf (eq_right (Test Equal IntT) (Lit (IntLit 5))) =
  SOME (Op (BlockOp (EqualConst (Int 5))) [Var 0])
Proof
  cv_eval_tac
QED

Theorem int_eq_bignum[local]:
  bvl_of_f conf (eq_right (Test Equal IntT) (Lit (IntLit big))) =
  SOME (Op (BlockOp (EqualConst (Int big))) [Var 0])
Proof
  cv_eval_tac
QED

Theorem string_eq[local]:
  bvl_of_f conf (eq_right (Test Equal StrT) (Lit (StrLit «hi»))) =
  SOME (Op (BlockOp (EqualConst (Str «hi»))) [Var 0])
Proof
  cv_eval_tac
QED

Theorem bool_eq[local]:
  bvl_of_f conf (eq_right (Test Equal BoolT) (Con (SOME (Short «True»)) [])) =
  SOME (Op (BlockOp (TagLenEq 1 0)) [Var 0])
Proof
  cv_eval_tac
QED

Theorem char_eq[local]:
  bvl_of_f conf (eq_right (Test Equal CharT) (Lit (Char #"a"))) =
  SOME (Op (BlockOp (EqualConst (Int 97))) [Var 0])
Proof
  cv_eval_tac
QED

Theorem word8_eq[local]:
  bvl_of_f conf (eq_right (Test Equal (WordT W8)) (Lit (Word8 3w))) =
  SOME (Op (BlockOp (EqualConst (Int 3))) [Var 0])
Proof
  cv_eval_tac
QED

Theorem word64_eq[local]:
  bvl_of_f conf (eq_right (Test Equal (WordT W64)) (Lit (Word64 3w))) =
  SOME (Op (BlockOp (EqualConst (W64 3w))) [Var 0])
Proof
  cv_eval_tac
QED

(* float equality is not word equality (NaN, 0.0 = -0.0), so it stays as is *)
Theorem float64_eq[local]:
  bvl_of_f conf (eq_right (Test Equal Float64T) (Lit (Float64 3w))) =
  SOME (Op (WordOp (FP_cmp FP_Equal)) [Op (BlockOp (Build [W64 3w])) []; Var 0])
Proof
  cv_eval_tac
QED

(* the constant can be on either side, and the primitive can be used directly
   or through a wrapper that is not in a module *)

Theorem string_eq_left[local]:
  bvl_of_f conf (eq_left (Test Equal StrT) (Lit (StrLit «hi»))) =
  SOME (Op (BlockOp (EqualConst (Str «hi»))) [Var 0])
Proof
  cv_eval_tac
QED

Theorem poly_eq_bignum_left[local]:
  bvl_of_f conf (eq_left Equality (Lit (IntLit big))) =
  SOME (Op (BlockOp (EqualConst (Int big))) [Var 0])
Proof
  cv_eval_tac
QED

Theorem string_eq_prim[local]:
  bvl_of_f conf (prim_right (Test Equal StrT) (Lit (StrLit «hi»))) =
  SOME (Op (BlockOp (EqualConst (Str «hi»))) [Var 0])
Proof
  cv_eval_tac
QED

Theorem poly_eq_string_top[local]:
  bvl_of_f conf (top_eq_right Equality (Lit (StrLit «hi»))) =
  SOME (Op (BlockOp (EqualConst (Str «hi»))) [Var 0])
Proof
  cv_eval_tac
QED

(* Equality tests without constants: each type has its own equality test *)

Theorem poly_eq_vars[local]:
  bvl_of_f conf (eq_vars Equality) =
  SOME (Op (BlockOp Equal) [Var 0; Var 1])
Proof
  cv_eval_tac
QED

Theorem int_eq_vars[local]:
  bvl_of_f conf (eq_vars (Test Equal IntT)) =
  SOME (Op (IntOp IntEq) [Var 0; Var 1])
Proof
  cv_eval_tac
QED

Theorem string_eq_vars[local]:
  bvl_of_f conf (eq_vars (Test Equal StrT)) =
  SOME (Op (MemOp (StringCmp Equal)) [Var 0; Var 1])
Proof
  cv_eval_tac
QED

Theorem bool_eq_vars[local]:
  bvl_of_f conf (eq_vars (Test Equal BoolT)) =
  SOME (Op (BlockOp (BoolTest Equal)) [Var 0; Var 1])
Proof
  cv_eval_tac
QED

Theorem char_eq_vars[local]:
  bvl_of_f conf (eq_vars (Test Equal CharT)) =
  SOME (Op (WordOp (WordTest W8 Equal)) [Var 0; Var 1])
Proof
  cv_eval_tac
QED

Theorem word8_eq_vars[local]:
  bvl_of_f conf (eq_vars (Test Equal (WordT W8))) =
  SOME (Op (WordOp (WordTest W8 Equal)) [Var 0; Var 1])
Proof
  cv_eval_tac
QED

Theorem word64_eq_vars[local]:
  bvl_of_f conf (eq_vars (Test Equal (WordT W64))) =
  SOME (Op (WordOp (WordTest W64 Equal)) [Var 0; Var 1])
Proof
  cv_eval_tac
QED

Theorem float64_eq_vars[local]:
  bvl_of_f conf (eq_vars (Test Equal Float64T)) =
  SOME (Op (WordOp (FP_cmp FP_Equal)) [Var 0; Var 1])
Proof
  cv_eval_tac
QED

(*---------------------------------------------------------------------------*
   data_to_word
 *---------------------------------------------------------------------------*)

(* The equality tests on strings, integers and 64-bit words first compare the
   two words, i.e. pointers or small integers, and only compare the contents of
   the heap objects when the words differ. Strings and bignums are compared by
   the WordsEq stub; a small integer is never equal to a different word. *)

val data_conf = EVAL “(^conf_tm).data_conf” |> concl |> rhs;

Overload data_conf[local] = data_conf;

(* assign x3 to the result of op applied to x1 and x2 *)
Overload assign_eq[local] =
  “λop. FST (assign data_conf 0 1 NONE 3 op [1;2] (SOME (FEMPTY |+ (2,()) |+ (1,()))))”;

(* EVAL cannot evaluate fmap_to_spt, which is used in adjust_sets *)
Theorem adjust_sets_eq[local]:
  adjust_sets (FEMPTY |+ (2,()) |+ (1,())) =
    (FEMPTY |+ (0,()),FEMPTY |+ (6,()) |+ (4,()))
Proof
  simp [data_to_wordTheory.adjust_sets_def,data_to_wordTheory.adjust_set_def]
  \\ EVAL_TAC
QED

Theorem assign_string_eq[local]:
  assign_eq (MemOp (StringCmp Equal)) =
  If Equal 4 (Reg 6) (Assign 8 TRUE_CONST)
    (MustTerminate
       (Call (SOME ([8],(FEMPTY |+ (0,()),FEMPTY |+ (6,()) |+ (4,())),Skip,0,1))
          (SOME WordsEq_location) [4; 6] NONE))
Proof
  CONV_TAC (LAND_CONV (computeLib.RESTR_EVAL_CONV [“adjust_sets”]))
  \\ rewrite_tac [adjust_sets_eq]
  \\ EVAL_TAC
QED

Theorem assign_int_eq[local]:
  assign_eq (IntOp IntEq) =
  If Equal 4 (Reg 6) (Assign 8 TRUE_CONST)
    (If Test 4 (Imm 1) (Assign 8 FALSE_CONST)
       (If Test 6 (Imm 1) (Assign 8 FALSE_CONST)
          (MustTerminate
             (Call (SOME ([8],(FEMPTY |+ (0,()),FEMPTY |+ (6,()) |+ (4,())),Skip,0,1))
                (SOME WordsEq_location) [4; 6] NONE))))
Proof
  CONV_TAC (LAND_CONV (computeLib.RESTR_EVAL_CONV [“adjust_sets”]))
  \\ rewrite_tac [adjust_sets_eq]
  \\ EVAL_TAC
QED

Theorem assign_word64_eq[local]:
  assign_eq (WordOp (WordTest W64 Equal)) =
  If Equal 4 (Reg 6) (Assign 8 TRUE_CONST)
    (Seq (Assign 3 (Load (Op Add [real_addr data_conf 4; Const 8])))
       (Seq (Assign 5 (Load (Op Add [real_addr data_conf 6; Const 8])))
          (If Equal 3 (Reg 5) (Assign 8 TRUE_CONST) (Assign 8 FALSE_CONST))))
Proof
  EVAL_TAC
QED
