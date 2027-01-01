(*
  Translation of the compiler passes from BVL to dataLang.
*)
Theory bvl_to_data_cv[no_sig_docs]
Ancestors
  cv_std basis_cv source_cv backend backend_asm namespace_cv
  backend_types_cv
Libs
  preamble cv_transLib

val _ = cv_memLib.use_long_names := true;

Theorem list_mem[local,cv_inline] = listTheory.MEM;

(* bvl_const *)

(* Bring everything from bvl to the front -- everything because this file is
   too big for me to try everything separately. *)
val bvl_names =
  ["Var", "If", "Let", "Raise", "Handle", "Tick", "Force", "Call", "Op", "Bool",
   "mk_tick", "Join", "Exit"];
val _ = app (fn name =>
  temp_bring_to_front_overload name {Name=name, Thy="bvl"}) bvl_names;

Definition mk_add_const_def:
  mk_add_const = λx1 c2.
            if c2 = 0 then x1 else Op (IntOp Add) [x1; Op (IntOp (Const c2)) []]
End

Definition mk_add_def:
  mk_add = λx1 x2.
  (let
     default = Op (IntOp Add) [x1; x2]
   in
     case dest_simple x2 of
       NONE =>
         (case case_op_const x1 of
            NONE => default
          | SOME v5 =>
            case case_op_const x2 of
              NONE => default
            | SOME (op2,x21,n22) =>
              case v5 of
                (op1,x11,n12) =>
                  if op1 = IntOp Add ∧ op2 = IntOp Add then
                    mk_add_const (Op (IntOp Add) [x11; x21]) (n22 + n12)
                  else if op1 = IntOp Add ∧ op2 = IntOp Sub then
                    Op (IntOp Sub)
                      [Op (IntOp Sub) [x11; x21];
                       Op (IntOp (Const (n22 + n12))) []]
                  else if op1 = IntOp Sub ∧ op2 = IntOp Add then
                    mk_add_const (Op (IntOp Sub) [x11; x21]) (n22 + n12)
                  else default)
     | SOME n2 =>
       case case_op_const x1 of
         NONE =>
           (case dest_simple x1 of
              NONE => mk_add_const x1 n2
            | SOME n1 => Op (IntOp (Const (n2 + n1))) [])
       | SOME (IntOp Add,x11,n12) => mk_add_const x11 (n2 + n12)
       | SOME (IntOp Sub,x11,n12) =>
         Op (IntOp Sub) [x11; Op (IntOp (Const (n2 + n12))) []]
       | SOME (op,x11,n12) => default)
End

Definition mk_sub_def:
  mk_sub = λx1 x2.
  (let
     default = Op (IntOp Sub) [x1; x2]
   in
     case dest_simple x2 of
       NONE =>
         (case case_op_const x1 of
            NONE => default
          | SOME v5 =>
            case case_op_const x2 of
              NONE => default
            | SOME (op2,x21,n22) =>
              case v5 of
                (op1,x11,n12) =>
                  if op1 = IntOp Add ∧ op2 = IntOp Add then
                    Op (IntOp Add)
                      [Op (IntOp Sub) [x11; x21];
                       Op (IntOp (Const (n22 − n12))) []]
                  else if op1 = IntOp Add ∧ op2 = IntOp Sub then
                    Op (IntOp Sub)
                      [Op (IntOp Add) [x11; x21];
                       Op (IntOp (Const (n22 − n12))) []]
                  else if op1 = IntOp Sub ∧ op2 = IntOp Add then
                    mk_add_const (Op (IntOp Add) [x11; x21]) (n22 − n12)
                  else default)
     | SOME n2 =>
       case case_op_const x1 of
         NONE =>
           (case dest_simple x1 of
              NONE => default
            | SOME n1 => Op (IntOp (Const (n2 − n1))) [])
       | SOME (IntOp Add,x11,n12) =>
         Op (IntOp Sub) [x11; Op (IntOp (Const (n2 − n12))) []]
       | SOME (IntOp Sub,x11,n12) => mk_add_const x11 (n2 − n12)
       | SOME (op,x11,n12) => default)
End

Definition mk_mul_def:
  mk_mul = λx1 x2.
  (let
     default = Op (IntOp Mult) [x1; x2]
   in
     case dest_simple x2 of
       NONE =>
         (case case_op_const x1 of
            NONE => default
          | SOME v5 =>
            case case_op_const x2 of
              NONE => default
            | SOME (op2,x21,n22) =>
              case v5 of
                (op1,x11,n12) =>
                  if op1 = IntOp Mult ∧ op2 = IntOp Mult then
                    Op (IntOp Mult)
                      [Op (IntOp (Const (n22 * n12))) [];
                       Op (IntOp Mult) [x11; x21]]
                  else default)
     | SOME n2 =>
       case case_op_const x1 of
         NONE =>
           (case dest_simple x1 of
              NONE =>
                if n2 = 1 then x1
                else if n2 = -1 then
                  (let
                     default = Op (IntOp Sub) [x1; Op (IntOp (Const 0)) []]
                   in
                     case case_op_const x1 of
                       NONE =>
                         (case dest_simple x1 of
                            NONE => default
                          | SOME n1 => Op (IntOp (Const (-n1))) [])
                     | SOME (IntOp Add,x11,n12) =>
                       Op (IntOp Sub) [x11; Op (IntOp (Const (-n12))) []]
                     | SOME (IntOp Sub,x11,n12) =>
                       mk_add_const x11 (-n12)
                     | SOME (op,x11,n12) => default)
                else default
            | SOME n1 => Op (IntOp (Const (n2 * n1))) [])
       | SOME (IntOp Mult,x11,n12) =>
         Op (IntOp Mult) [x11; Op (IntOp (Const (n2 * n12))) []]
       | SOME (op,x11,n12) => default)
End

Theorem SmartOp2_eq = bvl_constTheory.SmartOp2_def
  |> SRULE [GSYM mk_add_const_def]
  |> SRULE [Once LET_THM]
  |> SRULE [GSYM mk_add_def]
  |> SRULE [Once LET_THM]
  |> SRULE [GSYM mk_sub_def]
  |> SRULE [Once LET_THM]
  |> SRULE [GSYM mk_mul_def]
  |> SRULE [Once LET_THM];

val _ = cv_auto_trans bvl_constTheory.dest_simple_def;
val _ = cv_trans (mk_add_const_def |> SRULE [FUN_EQ_THM]);
val _ = cv_auto_trans (mk_add_def |> SRULE [FUN_EQ_THM]);
val _ = cv_trans (mk_sub_def |> SRULE [FUN_EQ_THM]);
val _ = cv_trans (mk_mul_def |> SRULE [FUN_EQ_THM]);
val _ = cv_auto_trans SmartOp2_eq;

val pre = cv_auto_trans_pre "" bvl_constTheory.compile_sing_def;
Theorem bvl_const_compile_sing_pre[cv_pre]:
  (∀env v. bvl_const_compile_sing_pre env v) ∧
  (∀env v. bvl_const_compile_list_pre env v)
Proof
  ho_match_mp_tac bvl_constTheory.compile_sing_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val _ = cv_trans bvl_constTheory.compile_exp_eq;

(* bvl_handle *)

val _ = cv_trans bvl_handleTheory.SmartLet_def;
val _ = cv_auto_trans bvl_handleTheory.LetLet_def;
val _ = cv_auto_trans bvl_handleTheory.OptionalLetLet_sing_def;

val pre = cv_auto_trans_pre "" (bvl_handleTheory.compile_sing_def |> measure_args [2,2]);
Theorem bvl_handle_compile_sing_pre[cv_pre,local]:
  (∀l n v. bvl_handle_compile_sing_pre l n v) ∧
  (∀l n v. bvl_handle_compile_list_pre l n v)
Proof
  ho_match_mp_tac bvl_handleTheory.compile_sing_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val _ = cv_auto_trans bvl_handleTheory.can_raise_def;
val _ = cv_trans bvl_handleTheory.dest_handle_If_def;
val _ = cv_trans bvl_handleTheory.dest_handle_Let_def;

val pre = cv_auto_trans_pre "" (bvl_handleTheory.handle_adj_vars_def |> measure_args [2,2]);
Theorem bvl_handle_handle_adj_vars_pre[cv_pre]:
  (∀l d v. bvl_handle_handle_adj_vars_pre l d v) ∧
  (∀l d v. bvl_handle_handle_adj_vars1_pre l d v)
Proof
  ho_match_mp_tac bvl_handleTheory.handle_adj_vars_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val pre = cv_auto_trans_pre_rec "" bvl_handleTheory.handle_simp_def
  (WF_REL_TAC ‘measure $ λx. case x of
                             | INL e => cv_size e
                             | INR (INL e) => cv_size e
                             | INR (INR (e1,e2,_)) => cv_size e1 + cv_size e2 + 1’
   \\ cv_termination_tac
   \\ TRY (Cases_on ‘z’ \\ gvs [] \\ NO_TAC)
   \\ gvs [fetch "-" "cv_bvl_handle_dest_handle_If_def",AllCaseEqs()]
   \\ gvs [fetch "-" "cv_bvl_handle_dest_handle_Let_def",AllCaseEqs()]
   \\ cv_termination_tac);

Theorem bvl_handle_handle_simp_pre[cv_pre]:
  (∀v. bvl_handle_handle_simp_pre v) ∧
  (∀v. bvl_handle_handle_simp_list_pre v) ∧
  (∀x1 x2 l. bvl_handle_make_handle_pre x1 x2 l)
Proof
  ho_match_mp_tac bvl_handleTheory.handle_simp_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val _ = cv_trans bvl_handleTheory.compile_exp_eq;
Theorem compile_exp_ex_eq[local]:
  compile_exp_ex cut_size arity e =
    let (d,l,s,nr,ex) =
      compile_sing cut_size arity (handle_simp (bvl_const$compile_exp e)) in
        (d, (ex = 0n))
Proof
  rw [bvl_handleTheory.compile_exp_ex_def, bvl_handleTheory.compile_sing_eq]
  \\ rpt (pairarg_tac \\ gvs [])
QED

val _ = cv_trans compile_exp_ex_eq;
val _ = bvl_handleTheory.dest_Seq_def |> CONJUNCT2 |> oneline |> cv_trans;

val pre = cv_auto_trans_pre_rec "" bvl_handleTheory.compile_seqs_def
  (WF_REL_TAC ‘measure $ λ(_,e,_). cv_size e’
   \\ cv_termination_tac
   \\ gvs [fetch "-" "cv_bvl_handle_dest_Seq_def",AllCaseEqs()]
   \\ cv_termination_tac);

Theorem bvl_handle_compile_seqs_pre[cv_pre]:
  ∀cut_size e acc. bvl_handle_compile_seqs_pre cut_size e acc
Proof
  ho_match_mp_tac bvl_handleTheory.compile_seqs_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val _ = cv_trans bvl_handleTheory.compile_any_def;

(* bvl_inline *)

val pre = cv_auto_trans_pre "" (bvl_inlineTheory.tick_inline_sing_def |> measure_args [1,1]);
Theorem bvl_inline_tick_inline_sing_pre[cv_pre,local]:
  (∀(cs:('a # bvl$exp) num_map) v. bvl_inline_tick_inline_sing_pre cs v) ∧
  (∀(cs:('a # bvl$exp) num_map) v. bvl_inline_tick_inline_list_pre cs v)
Proof
  ho_match_mp_tac bvl_inlineTheory.tick_inline_sing_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val pre = cv_auto_trans_pre "" (bvl_inlineTheory.is_small_sing_def |> measure_args [1,1]);
Theorem bvl_inline_is_small_sing_pre[cv_pre,local]:
  (∀n v. bvl_inline_is_small_sing_pre n v) ∧
  (∀n v. bvl_inline_is_small_list_pre n v)
Proof
  ho_match_mp_tac bvl_inlineTheory.is_small_sing_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val _ = cv_auto_trans bvl_inlineTheory.is_small_eq;

val pre = cv_auto_trans_pre "" (bvl_inlineTheory.is_rec_sing_def |> measure_args [1,1]);
Theorem bvl_inline_is_rec_sing_pre[cv_pre,local]:
  (∀n v. bvl_inline_is_rec_sing_pre n v) ∧
  (∀n v. bvl_inline_is_rec_list_pre n v)
Proof
  ho_match_mp_tac bvl_inlineTheory.is_rec_sing_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val _ = cv_auto_trans bvl_inlineTheory.must_inline_eq;

val pre = cv_auto_trans_pre "" bvl_inlineTheory.tick_inline_all_eq;
Theorem bvl_inline_tick_inline_all_pre[cv_pre,local]:
  ∀v limit cs aux. bvl_inline_tick_inline_all_pre limit cs v aux
Proof
  Induct \\ rpt strip_tac \\ simp [Once pre]
QED

val pre = cv_trans bvl_inlineTheory.tick_compile_prog_def;

val pre = cv_auto_trans_pre "" bvl_inlineTheory.let_op_one_def;
Theorem bvl_inline_let_op_one_pre[cv_pre,local]:
  (∀v. bvl_inline_let_op_one_pre v) ∧
  (∀v. bvl_inline_let_op_list_pre v)
Proof
  ho_match_mp_tac bvl_inlineTheory.let_op_one_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val _ = cv_trans bvl_inlineTheory.let_op_sing_eq;

val pre = cv_auto_trans_pre "" bvl_inlineTheory.remove_ticks_sing_def;
Theorem bvl_inline_remove_ticks_sing_pre[cv_pre]:
  (∀v. bvl_inline_remove_ticks_sing_pre v) ∧
  (∀v. bvl_inline_remove_ticks_list_pre v)
Proof
  ho_match_mp_tac bvl_inlineTheory.remove_ticks_sing_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val _ = cv_trans bvl_inlineTheory.optimise_eq;
val _ = cv_auto_trans bvl_inlineTheory.compile_inc_def;
val _ = cv_trans bvl_inlineTheory.compile_prog_def;

(* bvi_tailrec *)

val _ = cv_trans (bvi_tailrecTheory.is_rec_def |> measure_args [1]);
val _ = cv_auto_trans bvi_tailrecTheory.let_wrap_def;

Theorem term_ok_int_eq[local]:
  term_ok_int ts expr ⇔
  case expr of
  | Var i => if i < LENGTH ts then EL i ts = Int else F
  | Op op xs =>
     (if xs = [] ∧ is_const op then T else
        case xs of
        | [x;y] => is_arith op ∧ term_ok_int ts x ∧ term_ok_int ts y
        | _ => F)
  | _ => F
Proof
  simp [Once bvi_tailrecTheory.term_ok_int_def]
  \\ Cases_on ‘expr’ \\ gvs []
  \\ gvs [bvi_tailrecTheory.get_bin_args_def]
  \\ Cases_on ‘l’ \\ gvs []
  \\ Cases_on ‘t’ \\ gvs []
  \\ Cases_on ‘t'’ \\ gvs []
QED

val pre = cv_auto_trans_pre "" term_ok_int_eq;
Theorem bvi_tailrec_term_ok_int_pre[cv_pre,local]:
  ∀ts expr. bvi_tailrec_term_ok_int_pre ts expr
Proof
  ho_match_mp_tac bvi_tailrecTheory.term_ok_int_ind
  \\ rw [] \\ simp [Once pre] \\ rw []
  \\ gvs [bvi_tailrecTheory.get_bin_args_def]
QED

val _ = cv_trans bvi_tailrecTheory.get_bin_args_def;

Theorem cv_bvi_tailrec_get_bin_args_lemma[local]:
  cv_bvi_tailrec_get_bin_args (cv$Pair t v) = cv$Pair x (cv$Pair y z) ⇒
  cv_size y ≤ cv_size v ∧
  cv_size z ≤ cv_size v
Proof
  gvs [fetch "-" "cv_bvi_tailrec_get_bin_args_def",AllCaseEqs()]
  \\ cv_termination_tac
QED

val pre = cv_auto_trans_pre_rec "" bvi_tailrecTheory.term_ok_any_def
  (WF_REL_TAC ‘measure $ λ(_,_,e). cv_size e’
   \\ cv_termination_tac
   \\ Cases_on ‘z’ \\ gvs []
   \\ imp_res_tac cv_bvi_tailrec_get_bin_args_lemma
   \\ gvs []);

Theorem bvi_tailrec_term_ok_any_pre[cv_pre]:
  ∀ts list v. bvi_tailrec_term_ok_any_pre ts list v
Proof
  ho_match_mp_tac bvi_tailrecTheory.term_ok_any_ind
  \\ rpt strip_tac \\ simp [Once pre]
  \\ rpt strip_tac \\ gvs []
QED

val pre = cv_auto_trans_pre "" bvi_tailrecTheory.scan_expr_sing_def;
Theorem bvi_tailrec_scan_expr_sing_pre[cv_pre]:
  (∀ts loc v. bvi_tailrec_scan_expr_sing_pre ts loc v) ∧
  (∀ts loc v. bvi_tailrec_scan_expr_list_pre ts loc v)
Proof
  ho_match_mp_tac bvi_tailrecTheory.scan_expr_sing_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val pre = cv_auto_trans_pre "" bvi_tailrecTheory.rewrite_eq;
Theorem bvi_tailrec_rewrite_pre[cv_pre]:
  ∀loc next opr acc ts v. bvi_tailrec_rewrite_pre loc next opr acc ts v
Proof
  ho_match_mp_tac bvi_tailrecTheory.rewrite_ind
  \\ rpt strip_tac \\ simp [Once pre]
  \\ rpt strip_tac \\ gvs [bvi_tailrecTheory.scan_expr_eq]
QED

val pre = cv_auto_trans_pre "" bvi_tailrecTheory.has_rec_sing_def;
Theorem bvi_tailrec_has_rec_sing_pre[cv_pre]:
  (∀loc v. bvi_tailrec_has_rec_sing_pre loc v) ∧
  (∀loc v. bvi_tailrec_has_rec_list_pre loc v)
Proof
  ho_match_mp_tac bvi_tailrecTheory.has_rec_sing_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val _ = cv_auto_trans bvi_tailrecTheory.check_exp_eq;
val _ = cv_auto_trans bvi_tailrecTheory.compile_exp_def;

val pre = cv_auto_trans_pre "" bvi_tailrecTheory.compile_each_def;
Theorem bvi_tailrec_compile_each_pre[cv_pre]:
  ∀next v. bvi_tailrec_compile_each_pre next v
Proof
  ho_match_mp_tac bvi_tailrecTheory.compile_each_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val pre = cv_trans bvi_tailrecTheory.compile_prog_def;

(* bvi_let *)

Theorem cv_size_LAST:
  ∀g. cv_size (cv_LAST g) ≤ cv_size g
Proof
  Induct \\ simp [Once cv_LAST_def] \\ rw []
QED

Theorem cv_size_FRONT:
  ∀g. cv_size (cv_FRONT g) ≤ cv_size g
Proof
  Induct \\ simp [Once cv_FRONT_def] \\ rw []
QED

val pre = cv_auto_trans_pre_rec "" bvi_letTheory.compile_sing_def
  (WF_REL_TAC ‘measure $ λx. case x of
                             | INL (_,_,e) => cv_size e
                             | INR (_,_,e) => cv_size e’
   \\ cv_termination_tac
   \\ gvs [cv_LENGTH_right_depth]
   \\ Cases_on ‘z’ \\ gvs [cv_right_depth_def]
   \\ irule LESS_EQ_LESS_TRANS
   \\ (irule_at Any cv_size_FRONT ORELSE
       irule_at Any cv_size_LAST)
   \\ gvs []);

Theorem bvi_let_compile_sing_pre[cv_pre]:
  (∀env d v. bvi_let_compile_sing_pre env d v) ∧
  (∀env d v. bvi_let_compile_list_pre env d v)
Proof
  ho_match_mp_tac bvi_letTheory.compile_sing_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val _ = cv_trans bvi_letTheory.compile_exp_eq;

(* bvi_inline *)

val pre = cv_trans_pre "" bvi_inlineTheory.bvi_mk_tick_eq;
Theorem bvi_inline_bvi_mk_tick_pre[cv_pre,local]:
  ∀n e. bvi_inline_bvi_mk_tick_pre n e
Proof
  Induct \\ simp [Once pre]
QED

val _ = cv_auto_trans bvi_inlineTheory.canonical_wrapper_def;
val _ = cv_auto_trans bvi_inlineTheory.wrapper_ok_def;

val pre = cv_auto_trans_pre "" (bvi_inlineTheory.inline_exp_def |> measure_args [1,1]);
Theorem bvi_inline_inline_exp_pre[cv_pre,local]:
  (∀cs v. bvi_inline_inline_exp_pre cs v) ∧
  (∀cs v. bvi_inline_inline_exps_pre cs v)
Proof
  ho_match_mp_tac bvi_inlineTheory.inline_exp_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val pre = cv_auto_trans_pre ""
             (bvi_inlineTheory.remove_ticks_exp_def
                |> PURE_REWRITE_RULE [oneline OPTION_MAP_DEF, o_THM]);
Theorem bvi_inline_remove_ticks_exp_pre[cv_pre,local]:
  (∀v. bvi_inline_remove_ticks_exp_pre v) ∧
  (∀v. bvi_inline_remove_ticks_exps_pre v)
Proof
  ho_match_mp_tac bvi_inlineTheory.remove_ticks_exp_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val _ = cv_auto_trans bvi_inlineTheory.inline_all_def;
val _ = cv_auto_trans bvi_inlineTheory.compile_inc_def;
val _ = cv_auto_trans bvi_inlineTheory.compile_prog_def;

(* bvi_tmc *)

val _ = cv_auto_trans bvi_tmcTheory.pure_exp_def;

val pre = cv_auto_trans_pre "" bvi_tmcTheory.bvi_to_cb_aux_def;

Theorem bvi_tmc_bvi_to_cb_aux_pre[cv_pre]:
  (∀n loc tag v. bvi_tmc_bvi_to_cb_aux_sing_pre n loc tag v) ∧
  (∀n loc tag v. bvi_tmc_bvi_to_cb_aux_pre n loc tag v)
Proof
  ho_match_mp_tac bvi_tmcTheory.bvi_to_cb_aux_ind
  \\ rw [] \\ simp [Once pre]
QED

val _ = cv_auto_trans bvi_tmcTheory.cb_to_bvi_worker_aux_alt_def;
val _ = cv_trans bvi_tmcTheory.cb_to_bvi_worker_aux_eq;

val pre = cv_auto_trans_pre "" bvi_tmcTheory.subst_def;
Theorem bvi_tmc_subst_pre[cv_pre,local]:
  (∀xs v. bvi_tmc_subst_pre xs v) ∧
  (∀xs v. bvi_tmc_substs_pre xs v)
Proof
  ho_match_mp_tac bvi_tmcTheory.subst_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED
val _ = cv_auto_trans bvi_tmcTheory.inline_def;
val _ = cv_auto_trans bvi_tmcTheory.find_call_def;
val _ = cv_auto_trans bvi_tmcTheory.float_call_def;

val pre = cv_auto_trans_pre "" bvi_tmcTheory.compile_each_def;
Theorem bvi_tmc_compile_each_pre[cv_pre]:
  ∀next v. bvi_tmc_compile_each_pre next v
Proof
  ho_match_mp_tac bvi_tmcTheory.compile_each_ind
  \\ rw [] \\ simp [Once pre]
QED

val _ = cv_trans bvi_tmcTheory.compile_prog_def;

(* bvl_to_bvi *)

val _ = cv_auto_trans bvl_to_bviTheory.stubs_def;
val _ = cv_trans bvl_to_bviTheory.destLet_def;

val cv_bvl_to_bvi_destLet_def = fetch "-" "cv_bvl_to_bvi_destLet_def";

Theorem destLet_lemma[local]:
  cv_bvl_to_bvi_destLet (cv_fst z) = cv$Pair x1 x2 ⇒
  cv_size x1 ≤ cv_size z ∧
  cv_size x2 ≤ cv_size z
Proof
  Cases_on ‘z’ \\ gvs [cv_bvl_to_bvi_destLet_def]
  \\ rename [‘_ ≤ cv_size g1 + (cv_size g2 + 1)’]
  \\ Cases_on ‘g1’ \\ gvs []
  \\ Cases_on ‘g’ \\ gvs [AllCaseEqs()] \\ rw []
  \\ Cases_on ‘g'’ \\ gvs []
QED

Theorem destLet_lemma2[local]:
  cv_bvl_to_bvi_destLet (cv_snd z) = cv$Pair x1 x2 ⇒
  cv_size x1 ≤ cv_size z ∧
  cv_size x2 ≤ cv_size z
Proof
  Cases_on ‘z’ \\ gvs [cv_bvl_to_bvi_destLet_def]
  \\ rename [‘_ ≤ cv_size g1 + (cv_size g2 + 1)’]
  \\ Cases_on ‘g2’ \\ gvs []
  \\ Cases_on ‘g’ \\ gvs [AllCaseEqs()] \\ rw []
  \\ Cases_on ‘g'’ \\ gvs []
QED

val pre = cv_auto_trans_pre_rec "" bvl_to_bviTheory.compile_exps_sing_def
  (WF_REL_TAC ‘measure $ λx. case x of
                             | INL (_,e) => cv_size e
                             | INR (_,e) => cv_size e’
   \\ cv_termination_tac
   \\ imp_res_tac destLet_lemma
   \\ imp_res_tac destLet_lemma2
   \\ gvs []);

Theorem bvl_to_bvi_compile_exps_sing_pre[cv_pre]:
  (∀n v. bvl_to_bvi_compile_exps_sing_pre n v) ∧
  (∀n v. bvl_to_bvi_compile_exps_list_pre n v)
Proof
  ho_match_mp_tac bvl_to_bviTheory.compile_exps_sing_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val _ = cv_trans bvl_to_bviTheory.compile_single_eq;

val pre = cv_trans_pre "" bvl_to_bviTheory.global_count_sing_def;
Theorem bvl_to_bvi_global_count_sing_pre[cv_pre]:
  (∀v. bvl_to_bvi_global_count_sing_pre v) ∧
  (∀v. bvl_to_bvi_global_count_list_pre v)
Proof
  ho_match_mp_tac bvl_to_bviTheory.global_count_sing_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val _ = cv_auto_trans bvl_to_bviTheory.compile_prog_eq;
val _ = cv_auto_trans bvl_to_bviTheory.compile_def;

(* bvi_to_data *)

Definition num_size_acc_def:
  num_size_acc n acc =
    if n < 2 ** 32 then acc + 2:num else num_size_acc (n DIV 2 ** 32) (acc + 1)
End

Theorem num_size_eq_acc:
  num_size n = num_size_acc n 0
Proof
  qsuff_tac ‘∀n acc. num_size_acc n acc = num_size n + acc’ \\ gvs []
  \\ ho_match_mp_tac data_spaceTheory.num_size_ind \\ rw []
  \\ once_rewrite_tac [data_spaceTheory.num_size_def, num_size_acc_def]
  \\ rw [] \\ gvs []
QED

val _ = cv_trans num_size_acc_def;
val _ = cv_trans num_size_eq_acc;

val pre = cv_auto_trans_pre "" data_liveTheory.compile_def;
Theorem data_live_compile_pre[cv_pre]:
  ∀v js live. data_live_compile_pre v js live
Proof
  ho_match_mp_tac data_liveTheory.compile_ind \\ rw [] \\ simp [Once pre]
QED

val _ = cv_auto_trans bvi_to_dataTheory.optimise_def;
val _ = cv_auto_trans bvi_to_dataTheory.op_requires_names_eqn;

val pre = cv_auto_trans_pre "" (bvi_to_dataTheory.compile_sing_def |> measure_args [5,4]);

Theorem GENLIST_ADD_COMM[local]:
  GENLIST (λi. i + n:num) k = GENLIST (λi. n + i) k
Proof
  simp [LIST_EQ_REWRITE]
QED

Theorem bvi_to_data_compile_sing_pre[cv_pre]:
  (∀n env tail live js v. bvi_to_data_compile_sing_pre n env tail live js v) ∧
  (∀n env live js v. bvi_to_data_compile_list_pre n env live js v)
Proof
  ho_match_mp_tac bvi_to_dataTheory.compile_sing_ind
  \\ rpt strip_tac \\ simp [Once pre]
  \\ rpt strip_tac
  \\ gvs [GSYM cv_stdTheory.genlist_eq_GENLIST]
  \\ rule_assum_tac (REWRITE_RULE [GENLIST_ADD_COMM])
  \\ metis_tac []
QED

val _ = cv_auto_trans rich_listTheory.COUNT_LIST_GENLIST;
val _ = cv_trans bvi_to_dataTheory.compile_exp_eq;
val _ = cv_auto_trans bvi_to_dataTheory.compile_prog_def;
