(*
  Versions of sptree functions that use small number arithmetic on the keys,
  and proofs that they are equal to the originals. Also contains the
  implementation, using sptrees, of finite maps that have :num or :int as the
  key type. Used by ml_sptreeLib.
*)
Theory ml_sptree
Ancestors
  sptree mlint arithmetic finite_map ml_translator misc[qualified]
  mlmap[qualified]

Definition lookup_smallnum_def:
  lookup_smallnum (k:num) (t:'a spt) =
    if k = 0 then
      case t of
      | LN => NONE
      | LS a => SOME a
      | BN t1 t2 => NONE
      | BS t1 a t2 => SOME a
    else
      case t of
      | LN => NONE
      | LS a => NONE
      | BN t1 t2 =>
          lookup_smallnum (smallnum_div (smallnum_sub k 1) 2)
            (if smallnum_mod k 2 = 0 then t1 else t2)
      | BS t1 a t2 =>
          lookup_smallnum (smallnum_div (smallnum_sub k 1) 2)
            (if smallnum_mod k 2 = 0 then t1 else t2)
Termination
  WF_REL_TAC ‘measure FST’
  \\ fs [smallnum_div_def, smallnum_sub_def, DIV_LT_X]
End

Theorem lookup_smallnum_thm[local]:
  lookup_smallnum = lookup
Proof
  ‘∀k (t:'a spt). lookup_smallnum k t = lookup k t’ suffices_by simp [FUN_EQ_THM]
  \\ ho_match_mp_tac lookup_smallnum_ind
  \\ rpt strip_tac
  \\ simp [Once lookup_smallnum_def]
  \\ Cases_on ‘t’
  \\ gvs [lookup_def, smallnum_div_def, smallnum_sub_def, smallnum_mod_def,
          EVEN_MOD2]
QED

Theorem lookup_eq:
  lookup (k:num) (t:'a spt) =
    if k < 1073741824 then
      lookup_smallnum k t
    else
      case t of
      | LN => NONE
      | LS a => if k = 0 then SOME a else NONE
      | BN t1 t2 =>
          if k = 0 then NONE
          else lookup ((k − 1) DIV 2) (if k MOD 2 = 0 then t1 else t2)
      | BS t1 a t2 =>
          if k = 0 then SOME a
          else lookup ((k − 1) DIV 2) (if k MOD 2 = 0 then t1 else t2)
Proof
  simp [lookup_smallnum_thm]
  \\ Cases_on ‘t’ \\ rw [lookup_def, EVEN_MOD2] \\ fs []
QED

Definition insert_smallnum_def:
  insert_smallnum (k:num) (a:'a) (t:'a spt) =
    case t of
    | LN =>
        if k = 0 then LS a else
        if smallnum_mod k 2 = 0 then
          BN (insert_smallnum (smallnum_div (smallnum_sub k 1) 2) a LN) LN
        else
          BN LN (insert_smallnum (smallnum_div (smallnum_sub k 1) 2) a LN)
    | LS a' =>
        if k = 0 then LS a else
        if smallnum_mod k 2 = 0 then
          BS (insert_smallnum (smallnum_div (smallnum_sub k 1) 2) a LN) a' LN
        else
          BS LN a' (insert_smallnum (smallnum_div (smallnum_sub k 1) 2) a LN)
    | BN t1 t2 =>
        if k = 0 then BS t1 a t2 else
        if smallnum_mod k 2 = 0 then
          BN (insert_smallnum (smallnum_div (smallnum_sub k 1) 2) a t1) t2
        else
          BN t1 (insert_smallnum (smallnum_div (smallnum_sub k 1) 2) a t2)
    | BS t1 a' t2 =>
        if k = 0 then BS t1 a t2 else
        if smallnum_mod k 2 = 0 then
          BS (insert_smallnum (smallnum_div (smallnum_sub k 1) 2) a t1) a' t2
        else
          BS t1 a' (insert_smallnum (smallnum_div (smallnum_sub k 1) 2) a t2)
Termination
  WF_REL_TAC ‘measure FST’
  \\ fs [smallnum_div_def, smallnum_sub_def, DIV_LT_X]
End

Theorem insert_smallnum_thm[local]:
  insert_smallnum = insert
Proof
  ‘∀k a (t:'a spt). insert_smallnum k a t = insert k a t’
    suffices_by simp [FUN_EQ_THM]
  \\ ho_match_mp_tac insert_smallnum_ind
  \\ rpt strip_tac
  \\ simp [Once insert_smallnum_def]
  \\ Cases_on ‘t’
  \\ once_rewrite_tac [insert_def]
  \\ gvs [smallnum_div_def, smallnum_sub_def, smallnum_mod_def, EVEN_MOD2]
QED

Theorem insert_eq:
  insert (k:num) (a:'a) (t:'a spt) =
    if k < 1073741824 then
      insert_smallnum k a t
    else
      case t of
      | LN =>
          if k = 0 then LS a
          else if k MOD 2 = 0 then BN (insert ((k − 1) DIV 2) a LN) LN
          else BN LN (insert ((k − 1) DIV 2) a LN)
      | LS a' =>
          if k = 0 then LS a
          else if k MOD 2 = 0 then BS (insert ((k − 1) DIV 2) a LN) a' LN
          else BS LN a' (insert ((k − 1) DIV 2) a LN)
      | BN t1 t2 =>
          if k = 0 then BS t1 a t2
          else if k MOD 2 = 0 then BN (insert ((k − 1) DIV 2) a t1) t2
          else BN t1 (insert ((k − 1) DIV 2) a t2)
      | BS t1 a' t2 =>
          if k = 0 then BS t1 a t2
          else if k MOD 2 = 0 then BS (insert ((k − 1) DIV 2) a t1) a' t2
          else BS t1 a' (insert ((k − 1) DIV 2) a t2)
Proof
  simp [insert_smallnum_thm]
  \\ IF_CASES_TAC \\ simp []
  \\ Cases_on ‘t’ \\ simp [Once insert_def, EVEN_MOD2]
QED

Definition delete_smallnum_def:
  delete_smallnum (k:num) (t:'a spt) =
    case t of
    | LN => LN
    | LS a => if k = 0 then LN else LS a
    | BN t1 t2 =>
        if k = 0 then BN t1 t2 else
        if smallnum_mod k 2 = 0 then
          mk_BN (delete_smallnum (smallnum_div (smallnum_sub k 1) 2) t1) t2
        else
          mk_BN t1 (delete_smallnum (smallnum_div (smallnum_sub k 1) 2) t2)
    | BS t1 a t2 =>
        if k = 0 then BN t1 t2 else
        if smallnum_mod k 2 = 0 then
          mk_BS (delete_smallnum (smallnum_div (smallnum_sub k 1) 2) t1) a t2
        else
          mk_BS t1 a (delete_smallnum (smallnum_div (smallnum_sub k 1) 2) t2)
Termination
  WF_REL_TAC ‘measure FST’
  \\ fs [smallnum_div_def, smallnum_sub_def, DIV_LT_X]
End

Theorem delete_smallnum_thm[local]:
  delete_smallnum = delete
Proof
  ‘∀k (t:'a spt). delete_smallnum k t = delete k t’ suffices_by simp [FUN_EQ_THM]
  \\ ho_match_mp_tac delete_smallnum_ind
  \\ rpt strip_tac
  \\ simp [Once delete_smallnum_def]
  \\ Cases_on ‘t’
  \\ gvs [delete_def, smallnum_div_def, smallnum_sub_def, smallnum_mod_def,
          EVEN_MOD2]
QED

Theorem delete_eq:
  delete (k:num) (t:'a spt) =
    if k < 1073741824 then
      delete_smallnum k t
    else
      case t of
      | LN => LN
      | LS a => if k = 0 then LN else LS a
      | BN t1 t2 =>
          if k = 0 then BN t1 t2
          else if k MOD 2 = 0 then mk_BN (delete ((k − 1) DIV 2) t1) t2
          else mk_BN t1 (delete ((k − 1) DIV 2) t2)
      | BS t1 a t2 =>
          if k = 0 then BN t1 t2
          else if k MOD 2 = 0 then mk_BS (delete ((k − 1) DIV 2) t1) a t2
          else mk_BS t1 a (delete ((k − 1) DIV 2) t2)
Proof
  simp [delete_smallnum_thm]
  \\ IF_CASES_TAC \\ simp []
  \\ Cases_on ‘t’ \\ simp [delete_def, EVEN_MOD2]
QED

(* foldi_inc passes inc = lrnext i as an argument instead of recomputing
   lrnext at every node; the additions stay below 2**30 when i < 2**28 *)

Definition foldi_inc_def:
  foldi_inc f (i:num) (inc:num) acc (t:'a spt) =
    case t of
    | LN => acc
    | LS a => f i a acc
    | BN t1 t2 =>
        if i < 268435456 then
          let inc2 = smallnum_add inc inc in
            foldi_inc f (smallnum_add i inc) inc2
              (foldi_inc f (smallnum_add i inc2) inc2 acc t1) t2
        else
          let inc2 = inc + inc in
            foldi_inc f (i + inc) inc2 (foldi_inc f (i + inc2) inc2 acc t1) t2
    | BS t1 a t2 =>
        if i < 268435456 then
          let inc2 = smallnum_add inc inc in
            foldi_inc f (smallnum_add i inc) inc2
              (f i a (foldi_inc f (smallnum_add i inc2) inc2 acc t1)) t2
        else
          let inc2 = inc + inc in
            foldi_inc f (i + inc) inc2
              (f i a (foldi_inc f (i + inc2) inc2 acc t1)) t2
Termination
  WF_REL_TAC ‘measure (λ(f,i,inc,acc,t). spt_size (K 0) t)’
End

Theorem lrnext_step[local]:
  i ≠ 0 ⇒ sptree$lrnext (i + 2 * x) = 2 * sptree$lrnext ((i - 1) DIV 2 + x)
Proof
  strip_tac
  \\ ‘(i + 2 * x - 1) DIV 2 = (i - 1) DIV 2 + x’ by intLib.ARITH_TAC
  \\ simp [Once lrnext_def]
QED

Theorem lrnext_add[local]:
  ∀i. sptree$lrnext (i + sptree$lrnext i) = 2 * sptree$lrnext i ∧
      sptree$lrnext (i + 2 * sptree$lrnext i) = 2 * sptree$lrnext i
Proof
  completeInduct_on ‘i’
  \\ Cases_on ‘i = 0’
  >- simp [lrnext_thm]
  \\ first_x_assum (qspec_then ‘(i - 1) DIV 2’ mp_tac)
  \\ impl_tac
  >- simp [DIV_LT_X]
  \\ mp_tac (lrnext_step |> Q.INST [‘x’|->‘0’])
  \\ mp_tac (lrnext_step |> Q.INST [‘x’|->‘sptree$lrnext ((i - 1) DIV 2)’])
  \\ mp_tac (lrnext_step |> Q.INST [‘x’|->‘2 * sptree$lrnext ((i - 1) DIV 2)’])
  \\ simp []
QED

Theorem lrnext_le:
  ∀i. sptree$lrnext i ≤ i + 1
Proof
  completeInduct_on ‘i’
  \\ rw [Once lrnext_def]
  \\ first_x_assum (qspec_then ‘(i - 1) DIV 2’ mp_tac)
  \\ intLib.ARITH_TAC
QED

Theorem foldi_eq:
  foldi f i acc t = foldi_inc f i (sptree$lrnext i) acc t
Proof
  qid_spec_tac ‘acc’ \\ qid_spec_tac ‘i’
  \\ Induct_on ‘t’
  \\ rpt gen_tac
  \\ once_rewrite_tac [foldi_inc_def]
  \\ simp [foldi_def, smallnum_add_def, lrnext_add]
QED

(* a test for LN that does not use =, since that would require EqualityType for
   the type of the values *)

Definition is_LN_def:
  is_LN (t:'a spt) = case t of LN => T | _ => F
End

Theorem isEmpty_eq_is_LN[local]:
  isEmpty t = is_LN t
Proof
  Cases_on ‘t’ \\ simp [is_LN_def]
QED

Theorem spts_to_alist_aux_eq =
  spts_to_alist_aux_def |> REWRITE_RULE [isEmpty_eq_is_LN];

(* finite maps with key type :num, represented as sptrees *)

Definition num_fmap_empty_def:
  num_fmap_empty = LN : 'a spt
End

Definition num_fmap_lookup_def:
  num_fmap_lookup (t:'a spt) k = sptree$lookup k t
End

Definition num_fmap_update_def:
  num_fmap_update (t:'a spt) k x = sptree$insert k x t
End

Definition num_fmap_delete_def:
  num_fmap_delete (t:'a spt) k = sptree$delete k t
End

Definition num_fmap_union_def:
  num_fmap_union (t1:'a spt) t2 = sptree$union t1 t2
End

Definition num_fmap_diff_def:
  num_fmap_diff (t1:'a spt) (t2:'b spt) = sptree$difference t1 t2
End

Definition num_fmap_inter_def:
  num_fmap_inter (t1:'a spt) (t2:'b spt) = sptree$inter t1 t2
End

Definition num_fmap_to_alist_def:
  num_fmap_to_alist (t:'a spt) = sptree$toSortedAList t
End

Definition num_fmap_to_spt_def:
  num_fmap_to_spt (t:'a spt) = t
End

(* finite maps with key type :int, represented as pairs of sptrees: one for
   the keys that are at least 0, and one for the negated negative keys. ABS is
   used, instead of -, since Num (ABS i) translates without a precondition. *)

Definition int_fmap_empty_def:
  int_fmap_empty = (LN,LN) : 'a spt # 'a spt
End

Definition int_fmap_lookup_def:
  int_fmap_lookup (p:'a spt # 'a spt) (i:int) =
    case p of (t1,t2) =>
      if 0 ≤ i then sptree$lookup (Num i) t1
      else sptree$lookup (Num (ABS i)) t2
End

Definition int_fmap_update_def:
  int_fmap_update (p:'a spt # 'a spt) (i:int) x =
    case p of (t1,t2) =>
      if 0 ≤ i then (sptree$insert (Num i) x t1, t2)
      else (t1, sptree$insert (Num (ABS i)) x t2)
End

Definition int_fmap_delete_def:
  int_fmap_delete (p:'a spt # 'a spt) (i:int) =
    case p of (t1,t2) =>
      if 0 ≤ i then (sptree$delete (Num i) t1, t2)
      else (t1, sptree$delete (Num (ABS i)) t2)
End

Definition int_fmap_union_def:
  int_fmap_union (p:'a spt # 'a spt) (q:'a spt # 'a spt) =
    case p of (t1,t2) => case q of (u1,u2) =>
      (sptree$union t1 u1, sptree$union t2 u2)
End

Definition int_fmap_diff_def:
  int_fmap_diff (p:'a spt # 'a spt) (q:'b spt # 'b spt) =
    case p of (t1,t2) => case q of (u1,u2) =>
      (sptree$difference t1 u1, sptree$difference t2 u2)
End

Definition int_fmap_inter_def:
  int_fmap_inter (p:'a spt # 'a spt) (q:'b spt # 'b spt) =
    case p of (t1,t2) => case q of (u1,u2) =>
      (sptree$inter t1 u1, sptree$inter t2 u2)
End

Definition int_fmap_nonneg_alist_def:
  int_fmap_nonneg_alist [] = [] ∧
  int_fmap_nonneg_alist ((n:num,x:'a)::xs) =
    (&n:int,x) :: int_fmap_nonneg_alist xs
End

(* negation reverses the order of the keys, and so does the accumulator *)
Definition int_fmap_add_neg_alist_def:
  int_fmap_add_neg_alist [] acc = acc ∧
  int_fmap_add_neg_alist ((n:num,x:'a)::xs) acc =
    int_fmap_add_neg_alist xs ((-&n:int,x) :: acc)
End

Definition int_fmap_to_alist_def:
  int_fmap_to_alist (p:'a spt # 'a spt) =
    case p of (t1,t2) =>
      int_fmap_add_neg_alist (sptree$toSortedAList t2)
        (int_fmap_nonneg_alist (sptree$toSortedAList t1))
End

Theorem num_fmap_wf[local]:
  wf (num_fmap_empty:'a spt) ∧
  (∀(t:'a spt) k x. wf t ⇒ wf (num_fmap_update t k x)) ∧
  (∀(t:'a spt) k. wf t ⇒ wf (num_fmap_delete t k)) ∧
  (∀(t1:'a spt) t2. wf t1 ∧ wf t2 ⇒ wf (num_fmap_union t1 t2)) ∧
  (∀(t1:'a spt) (t2:'b spt). wf t1 ∧ wf t2 ⇒ wf (num_fmap_diff t1 t2)) ∧
  (∀(t1:'a spt) (t2:'b spt). wf t1 ∧ wf t2 ⇒ wf (num_fmap_inter t1 t2))
Proof
  simp [num_fmap_empty_def, num_fmap_update_def, num_fmap_delete_def,
        num_fmap_union_def, num_fmap_diff_def, num_fmap_inter_def, wf_insert,
        wf_delete, wf_union, wf_difference, wf_inter]
QED

Theorem num_fmap_eq[local]:
  ∀t1 t2. wf t1 ∧ wf t2 ∧ (∀k. num_fmap_lookup t1 k = num_fmap_lookup t2 k) ⇒
          t1 = t2
Proof
  simp [num_fmap_lookup_def, spt_eq_thm]
QED

Theorem num_fmap_thm[local]:
  (∀k. num_fmap_lookup (num_fmap_empty:'a spt) k = NONE) ∧
  (∀(t:'a spt) k x k'.
     num_fmap_lookup (num_fmap_update t k x) k' =
     if k' = k then SOME x else num_fmap_lookup t k') ∧
  (∀(t:'a spt) k k'.
     num_fmap_lookup (num_fmap_delete t k) k' =
     if k' = k then NONE else num_fmap_lookup t k') ∧
  (∀(t1:'a spt) t2 k.
     num_fmap_lookup (num_fmap_union t1 t2) k =
     case num_fmap_lookup t1 k of
     | NONE => num_fmap_lookup t2 k
     | SOME x => SOME x) ∧
  (∀(t1:'a spt) (t2:'b spt) k.
     num_fmap_lookup (num_fmap_diff t1 t2) k =
     if num_fmap_lookup t2 k = NONE then num_fmap_lookup t1 k else NONE) ∧
  (∀(t1:'a spt) (t2:'b spt) k.
     num_fmap_lookup (num_fmap_inter t1 t2) k =
     if num_fmap_lookup t2 k = NONE then NONE else num_fmap_lookup t1 k)
Proof
  simp [num_fmap_empty_def, num_fmap_lookup_def, num_fmap_update_def,
        num_fmap_delete_def, num_fmap_union_def, num_fmap_diff_def,
        num_fmap_inter_def, lookup_def, lookup_insert, lookup_delete,
        lookup_union, lookup_difference, lookup_inter]
  \\ rw [] \\ BasicProvers.EVERY_CASE_TAC \\ gvs []
QED

Theorem Num_neg_11[local]:
  ¬(0 ≤ i) ∧ ¬(0 ≤ j) ⇒ (Num (ABS i) = Num (ABS j) ⇔ i = j)
Proof
  intLib.ARITH_TAC
QED

Theorem Num_pos_11[local]:
  0 ≤ i ∧ 0 ≤ j ⇒ (Num i = Num j ⇔ i = j)
Proof
  intLib.ARITH_TAC
QED

Theorem int_fmap_thm[local]:
  (∀k. int_fmap_lookup (int_fmap_empty:'a spt # 'a spt) k = NONE) ∧
  (∀(t:'a spt # 'a spt) k x k'.
     int_fmap_lookup (int_fmap_update t k x) k' =
     if k' = k then SOME x else int_fmap_lookup t k') ∧
  (∀(t:'a spt # 'a spt) k k'.
     int_fmap_lookup (int_fmap_delete t k) k' =
     if k' = k then NONE else int_fmap_lookup t k') ∧
  (∀(t1:'a spt # 'a spt) t2 k.
     int_fmap_lookup (int_fmap_union t1 t2) k =
     case int_fmap_lookup t1 k of
     | NONE => int_fmap_lookup t2 k
     | SOME x => SOME x) ∧
  (∀(t1:'a spt # 'a spt) (t2:'b spt # 'b spt) k.
     int_fmap_lookup (int_fmap_diff t1 t2) k =
     if int_fmap_lookup t2 k = NONE then int_fmap_lookup t1 k else NONE) ∧
  (∀(t1:'a spt # 'a spt) (t2:'b spt # 'b spt) k.
     int_fmap_lookup (int_fmap_inter t1 t2) k =
     if int_fmap_lookup t2 k = NONE then NONE else int_fmap_lookup t1 k)
Proof
  simp [pairTheory.FORALL_PROD, int_fmap_empty_def, int_fmap_lookup_def,
        int_fmap_update_def, int_fmap_delete_def, int_fmap_union_def,
        int_fmap_diff_def, int_fmap_inter_def]
  \\ rw [lookup_def, lookup_insert, lookup_delete, lookup_union,
         lookup_difference, lookup_inter, Num_neg_11, Num_pos_11]
  \\ BasicProvers.EVERY_CASE_TAC \\ gvs []
QED

(* This makes the representation of each finite map unique; key 0 of the second
   sptree is never used, since only negative keys are stored there. *)
Definition int_fmap_wf_def:
  int_fmap_wf (p:'a spt # 'a spt) ⇔
    wf (FST p) ∧ wf (SND p) ∧ sptree$lookup 0 (SND p) = NONE
End

Theorem int_fmap_wf[local]:
  int_fmap_wf (int_fmap_empty:'a spt # 'a spt) ∧
  (∀(t:'a spt # 'a spt) k x.
     int_fmap_wf t ⇒ int_fmap_wf (int_fmap_update t k x)) ∧
  (∀(t:'a spt # 'a spt) k. int_fmap_wf t ⇒ int_fmap_wf (int_fmap_delete t k)) ∧
  (∀(t1:'a spt # 'a spt) t2.
     int_fmap_wf t1 ∧ int_fmap_wf t2 ⇒ int_fmap_wf (int_fmap_union t1 t2)) ∧
  (∀(t1:'a spt # 'a spt) (t2:'b spt # 'b spt).
     int_fmap_wf t1 ∧ int_fmap_wf t2 ⇒ int_fmap_wf (int_fmap_diff t1 t2)) ∧
  (∀(t1:'a spt # 'a spt) (t2:'b spt # 'b spt).
     int_fmap_wf t1 ∧ int_fmap_wf t2 ⇒ int_fmap_wf (int_fmap_inter t1 t2))
Proof
  simp [pairTheory.FORALL_PROD, int_fmap_wf_def, int_fmap_empty_def,
        int_fmap_update_def, int_fmap_delete_def, int_fmap_union_def,
        int_fmap_diff_def, int_fmap_inter_def]
  \\ rw [wf_insert, wf_delete, wf_union, wf_difference, wf_inter, lookup_def,
         lookup_insert, lookup_delete, lookup_union, lookup_difference,
         lookup_inter]
  \\ strip_tac \\ gvs []
QED

Theorem int_fmap_eq[local]:
  ∀t1 t2. int_fmap_wf t1 ∧ int_fmap_wf t2 ∧
          (∀k. int_fmap_lookup t1 k = int_fmap_lookup t2 k) ⇒ t1 = t2
Proof
  simp [pairTheory.FORALL_PROD, int_fmap_wf_def, int_fmap_lookup_def]
  \\ rw [spt_eq_thm]
  >- (first_x_assum (qspec_then ‘&n’ mp_tac) \\ simp [])
  \\ Cases_on ‘n = 0’ \\ simp []
  \\ first_x_assum (qspec_then ‘-&n’ mp_tac) \\ simp []
QED

Theorem num_fmap_to_alist_thm[local]:
  ∀(t:'a spt) f.
    wf t ∧ (∀k. FLOOKUP f k = num_fmap_lookup t k) ⇒
    num_fmap_to_alist t = fmap_to_sorted_alist num_cmp f
Proof
  rw [num_fmap_to_alist_def, num_fmap_lookup_def]
  \\ irule EQ_SYM
  \\ irule miscTheory.fmap_to_sorted_alist_unique
  \\ ‘(λx y. num_cmp x y = LESS) = $<’ by
       simp [FUN_EQ_THM, miscTheory.num_cmp_thm, AllCaseEqs()]
  \\ simp [miscTheory.TotOrd_num_cmp, MEM_toSortedAList, SORTED_toSortedAList]
QED

Theorem int_fmap_nonneg_alist_eq[local]:
  ∀xs. int_fmap_nonneg_alist (xs:(num # 'a) list) = MAP (λ(n,x). (&n,x)) xs
Proof
  Induct \\ simp [pairTheory.FORALL_PROD, int_fmap_nonneg_alist_def]
QED

Theorem int_fmap_add_neg_alist_eq[local]:
  ∀xs acc. int_fmap_add_neg_alist (xs:(num # 'a) list) acc =
           REVERSE (MAP (λ(n,x). (-&n,x)) xs) ++ acc
Proof
  Induct \\ simp [pairTheory.FORALL_PROD, int_fmap_add_neg_alist_def]
QED

Theorem transitive_int_lt[local]:
  transitive ($< : int -> int -> bool)
Proof
  simp [relationTheory.transitive_def] \\ intLib.ARITH_TAC
QED

Theorem SORTED_int_keys[local]:
  ∀xs : (num # 'a) list.
    SORTED $< (MAP FST xs) ⇒
    SORTED ($< : int -> int -> bool) (MAP FST (MAP (λ(n,x). (&n,x)) xs)) ∧
    SORTED ($< : int -> int -> bool)
      (REVERSE (MAP FST (MAP (λ(n,x). (-&n,x)) xs)))
Proof
  Induct
  \\ simp [pairTheory.FORALL_PROD, sortingTheory.SORTED_EQ, transitive_int_lt,
           sortingTheory.SORTED_APPEND, listTheory.MEM_MAP, PULL_EXISTS,
           pairTheory.EXISTS_PROD]
  \\ metis_tac []
QED

Theorem int_fmap_to_alist_thm[local]:
  ∀(t:'a spt # 'a spt) f.
    int_fmap_wf t ∧ (∀k. FLOOKUP f k = int_fmap_lookup t k) ⇒
    int_fmap_to_alist t = fmap_to_sorted_alist int_cmp f
Proof
  Cases \\ rename [‘(t1,t2)’]
  \\ simp [int_fmap_wf_def, int_fmap_lookup_def, int_fmap_to_alist_def,
           int_fmap_nonneg_alist_eq, int_fmap_add_neg_alist_eq]
  \\ rpt strip_tac
  \\ irule EQ_SYM
  \\ irule miscTheory.fmap_to_sorted_alist_unique
  \\ ‘(λx y. int_cmp x y = LESS) = $<’ by
       simp [FUN_EQ_THM, mlintTheory.int_cmp_def, AllCaseEqs()]
  \\ simp [mlintTheory.TotOrd_int_cmp]
  \\ conj_tac
  >- (
    rpt gen_tac
    \\ simp [listTheory.MEM_MAP, pairTheory.EXISTS_PROD, MEM_toSortedAList]
    \\ Cases_on ‘k’ \\ simp [])
  \\ simp [sortingTheory.SORTED_APPEND, transitive_int_lt, SORTED_int_keys,
           SORTED_toSortedAList, listTheory.MAP_REVERSE]
  \\ simp [listTheory.MEM_MAP, pairTheory.EXISTS_PROD, MEM_toSortedAList,
           PULL_EXISTS]
  \\ rpt strip_tac \\ gvs []
QED

(* The refinement invariant for finite maps that are represented as sptrees:
   lkp is the lookup function, and r the invariant, for the representation. The
   property P makes the representation unique, which gives EqualityType. *)

(* nocompute, because the translator uses EVAL on goals that contain this *)
Definition SPT_FMAP_TYPE_def[nocompute]:
  SPT_FMAP_TYPE P (lkp:'t -> 'k -> 'a option) r (f:'k |-> 'a) (v:v) =
    ∃t. P t ∧ r t v ∧ ∀k. FLOOKUP f k = lkp t k
End

Theorem SPT_FMAP_TYPE_Arrow[local]:
  (∀t f. P t ∧ (∀k. FLOOKUP f k = lkp t k) ⇒ ∀u. b (op t) u ⇒ b' (op' f) u) ⇒
  (r --> b) op v ⇒ (SPT_FMAP_TYPE P lkp r --> b') op' v
Proof
  rw [Arrow_def, AppReturns_def, SPT_FMAP_TYPE_def]
  \\ qpat_x_assum ‘∀x v. r x v ⇒ _’ drule
  \\ disch_then (qspecl_then [‘refs’,‘po’] strip_assume_tac)
  \\ metis_tac []
QED

Theorem Arrow_weaken[local]:
  (∀x u. b (op x) u ⇒ b' (op' x) u) ⇒
  ∀u. (a --> b) op u ⇒ (a --> b') op' u
Proof
  rw [Arrow_def, AppReturns_def] \\ metis_tac []
QED

Theorem FLOOKUP_fdiff_fdom[local]:
  FLOOKUP (mlmap$fdiff_fdom f g) k =
  if FLOOKUP g k = NONE then FLOOKUP f k else NONE
Proof
  rw [mlmapTheory.fdiff_fdom_def, FDIFF_def, FLOOKUP_DRESTRICT]
  \\ gvs [FLOOKUP_DEF]
QED

Theorem SPT_FMAP_TYPE_ops[local]:
  (P e ∧
   (∀t k x. P t ⇒ P (upd t k x)) ∧
   (∀t k. P t ⇒ P (del t k)) ∧
   (∀t1 t2. P t1 ∧ P t2 ⇒ P (un t1 t2)) ∧
   (∀t1 t2. P t1 ∧ P' t2 ⇒ P (df t1 t2)) ∧
   (∀t1 t2. P t1 ∧ P' t2 ⇒ P (it t1 t2))) ∧
  (∀k. lkp e k = NONE) ∧
  (∀t k x k'. lkp (upd t k x) k' =
              if k' = k then SOME x else lkp t k') ∧
  (∀t k k'. lkp (del t k) k' = if k' = k then NONE else lkp t k') ∧
  (∀t1 t2 k. lkp (un t1 t2) k =
             case lkp t1 k of NONE => lkp t2 k | SOME x => SOME x) ∧
  (∀t1 t2 k. lkp (df t1 t2) k =
             if lkp' t2 k = NONE then lkp t1 k else NONE) ∧
  (∀t1 t2 k. lkp (it t1 t2) k =
             if lkp' t2 k = NONE then NONE else lkp t1 k) ∧
  (∀t f. P t ∧ (∀k. FLOOKUP f k = lkp t k) ⇒
         al t = fmap_to_sorted_alist cmp f) ⇒
  (r e v ⇒ SPT_FMAP_TYPE P lkp r FEMPTY v) ∧
  ((r --> key --> OPTION_TYPE a) lkp v ⇒
   (SPT_FMAP_TYPE P lkp r --> key --> OPTION_TYPE a) FLOOKUP v) ∧
  ((r --> key --> a --> r) upd v ⇒
   (SPT_FMAP_TYPE P lkp r --> key --> a --> SPT_FMAP_TYPE P lkp r)
     fmap_update v) ∧
  ((r --> key --> r) del v ⇒
   (SPT_FMAP_TYPE P lkp r --> key --> SPT_FMAP_TYPE P lkp r) $\\ v) ∧
  ((r --> r --> r) un v ⇒
   (SPT_FMAP_TYPE P lkp r --> SPT_FMAP_TYPE P lkp r -->
    SPT_FMAP_TYPE P lkp r) FUNION v) ∧
  ((r --> r' --> r) df v ⇒
   (SPT_FMAP_TYPE P lkp r --> SPT_FMAP_TYPE P' lkp' r' -->
    SPT_FMAP_TYPE P lkp r) mlmap$fdiff_fdom v) ∧
  ((r --> r' --> r) it v ⇒
   (SPT_FMAP_TYPE P lkp r --> SPT_FMAP_TYPE P' lkp' r' -->
    SPT_FMAP_TYPE P lkp r) FINTER v) ∧
  ((r --> LIST_TYPE (PAIR_TYPE key a)) al v ⇒
   (SPT_FMAP_TYPE P lkp r --> LIST_TYPE (PAIR_TYPE key a))
     (fmap_to_sorted_alist cmp) v)
Proof
  strip_tac
  \\ rpt conj_tac
  >- (
    rw [SPT_FMAP_TYPE_def]
    \\ first_x_assum (irule_at Any)
    \\ simp [])
  >- (
    match_mp_tac SPT_FMAP_TYPE_Arrow \\ rpt gen_tac \\ strip_tac
    \\ match_mp_tac Arrow_weaken \\ simp [])
  >- (
    match_mp_tac SPT_FMAP_TYPE_Arrow \\ rpt gen_tac \\ strip_tac
    \\ match_mp_tac Arrow_weaken \\ gen_tac
    \\ match_mp_tac Arrow_weaken \\ rw [SPT_FMAP_TYPE_def]
    \\ first_x_assum (irule_at Any)
    \\ rw [miscTheory.fmap_update_def, FLOOKUP_UPDATE])
  >- (
    match_mp_tac SPT_FMAP_TYPE_Arrow \\ rpt gen_tac \\ strip_tac
    \\ match_mp_tac Arrow_weaken \\ rw [SPT_FMAP_TYPE_def]
    \\ first_x_assum (irule_at Any)
    \\ rw [DOMSUB_FLOOKUP_THM])
  >- (
    match_mp_tac SPT_FMAP_TYPE_Arrow \\ rpt gen_tac \\ strip_tac \\ gen_tac
    \\ match_mp_tac SPT_FMAP_TYPE_Arrow \\ rw [SPT_FMAP_TYPE_def]
    \\ first_x_assum (irule_at Any)
    \\ simp [FLOOKUP_FUNION])
  >- (
    match_mp_tac SPT_FMAP_TYPE_Arrow \\ rpt gen_tac \\ strip_tac \\ gen_tac
    \\ match_mp_tac SPT_FMAP_TYPE_Arrow \\ rw [SPT_FMAP_TYPE_def]
    \\ first_x_assum (irule_at Any)
    \\ simp [FLOOKUP_fdiff_fdom])
  >- (
    match_mp_tac SPT_FMAP_TYPE_Arrow \\ rpt gen_tac \\ strip_tac \\ gen_tac
    \\ match_mp_tac SPT_FMAP_TYPE_Arrow \\ rw [SPT_FMAP_TYPE_def]
    \\ first_x_assum (irule_at Any)
    \\ simp [FLOOKUP_FINTER]
    \\ gen_tac \\ BasicProvers.CASE_TAC \\ simp [])
  >- (
    match_mp_tac SPT_FMAP_TYPE_Arrow \\ rpt gen_tac \\ strip_tac
    \\ metis_tac [])
QED

Theorem num_fmap_ops =
  MATCH_MP SPT_FMAP_TYPE_ops
    (LIST_CONJ (num_fmap_wf :: CONJUNCTS num_fmap_thm @ [num_fmap_to_alist_thm]));

Theorem int_fmap_ops =
  MATCH_MP SPT_FMAP_TYPE_ops
    (LIST_CONJ (int_fmap_wf :: CONJUNCTS int_fmap_thm @ [int_fmap_to_alist_thm]));

Theorem EqualityType_SPT_FMAP_TYPE[local]:
  (∀t1 t2. P t1 ∧ P t2 ∧ (∀k. lkp t1 k = lkp t2 k) ⇒ t1 = t2) ⇒
  EqualityType r ⇒ EqualityType (SPT_FMAP_TYPE P lkp r)
Proof
  rw [EqualityType_def, SPT_FMAP_TYPE_def, fmap_eq_flookup]
  \\ metis_tac []
QED

Theorem EqualityType_num_fmap =
  MATCH_MP EqualityType_SPT_FMAP_TYPE num_fmap_eq;

Theorem EqualityType_int_fmap =
  MATCH_MP EqualityType_SPT_FMAP_TYPE int_fmap_eq;

(* fmap_to_spt is the representation of a finite map with key type :num *)

Theorem num_fmap_to_spt_thm:
  (r --> r) (num_fmap_to_spt:'a spt -> 'a spt) v ⇒
  (SPT_FMAP_TYPE wf num_fmap_lookup r --> r) fmap_to_spt v
Proof
  match_mp_tac SPT_FMAP_TYPE_Arrow \\ rpt gen_tac \\ strip_tac
  \\ ‘fmap_to_spt f = num_fmap_to_spt t’ by
    (gvs [num_fmap_to_spt_def, num_fmap_lookup_def]
     \\ simp [spt_eq_thm])
  \\ simp []
QED

Theorem IsTypeRep_num_fmap:
  IsTypeRep f r ⇒
  IsTypeRep (λm. f (fmap_to_spt m)) (SPT_FMAP_TYPE wf num_fmap_lookup r)
Proof
  rw [IsTypeRep_def, SPT_FMAP_TYPE_def]
  \\ first_x_assum (irule_at Any)
  \\ simp [num_fmap_lookup_def]
QED

(* used for translating constants that are finite maps with key type :num *)

Theorem num_fmap_const:
  t = fmap_to_spt m ⇒ r t v ⇒ SPT_FMAP_TYPE wf num_fmap_lookup r m v
Proof
  rw [SPT_FMAP_TYPE_def]
  \\ first_x_assum (irule_at Any)
  \\ simp [num_fmap_lookup_def]
QED
