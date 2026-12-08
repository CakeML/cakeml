(*
  Extensions to set_sep that should be eventually merged into it.
*)
Theory set_sep_ext
Ancestors
  arithmetic pred_set list rich_list byte words set_sep
  multiword (* for LESS_2_EXP *)
Libs
  helperLib dep_rewrite

(* TODO Check whether these fixities/symbols are OK; CF also defines things *)
val _ = set_fixity "==>>" (Infixr 470)
val _ = set_fixity "-*" (Infixr 490)

(** Separating Implication ****************************************************)

Overload "==>>" = “SEP_IMP”

(** ones **********************************************************************)

Definition ones_def:
  ones a [] = emp ∧
  ones a (x::xs) = one (a,x) * ones (a + bytes_in_word) xs
End

Definition el_addr_def:
  el_addr a i = a + bytes_in_word * n2w i
End

Theorem ones_append:
  ∀xs ys a.
    ones a (xs ++ ys) =
    ones a xs * ones (el_addr a (LENGTH xs)) ys
Proof
  Induct
  >> rw [ones_def, el_addr_def, SEP_CLAUSES]
  >> simp [ADD1, WORD_LEFT_ADD_DISTRIB, GSYM word_add_n2w]
  >> fs [AC STAR_ASSOC STAR_COMM]
QED

Theorem ones_TAKE_DROP:
  ∀n x xs.
    ones (x: α word) (xs: β list) =
    ones x (TAKE n xs) *
    ones (el_addr x n) (DROP n xs)
Proof
  rpt strip_tac
  >> have ‘xs = TAKE n xs ++ DROP n xs’
  >- simp []
  >> pop_assum SUBST_ALL_TAC
  >> simp [ones_append, LENGTH_TAKE_EQ]
  >> IF_CASES_TAC >> simp []
  >> have ‘DROP n xs = []’
  >> simp [ones_def]
QED

Theorem ones_TAKE_EL_DROP:
  i < LENGTH xs ⇒
  ones x xs =
  ones x (TAKE i xs) *
  one (el_addr x i,xs❲i❳) *
  ones (el_addr x (i + 1)) (DROP (SUC i) xs)
Proof
  strip_tac
  >> have ‘xs = TAKE i xs ++ [xs❲i❳] ++ DROP (SUC i) xs’
  >- simp [TAKE_DROP_SUC]
  >> qpat_assum ‘xs = _’ (CONV_TAC o LHS_CONV o ONCE_REWRITE_CONV o single)
  >> simp [ones_append, ones_def, SEP_CLAUSES]
QED

Theorem ones_SNOC:
  ones a (SNOC x xs) =
  ones a xs * one (el_addr a (LENGTH xs), x)
Proof
  simp [SNOC_APPEND, ones_append, ones_def, SEP_CLAUSES]
QED

(* TODO This could perhaps do with a better name? *)
Theorem read_el_addr:
  ∀frame x xs f d i.
    (frame * ones (x: α word) (xs: β list)) (fun2set (f, d)) ⇒
    i < LENGTH xs ⇒
    el_addr x i ∈ d ∧ f (el_addr x i) = xs❲i❳
Proof
  rpt gen_tac
  >> ntac 2 strip_tac
  >> drule $ INST_TYPE [“:α” |-> “:β”, “:β” |-> “:α”] ones_TAKE_EL_DROP
  >> disch_then $ qspec_then ‘x’ assume_tac>> fs []
  >> SEP_R_TAC
  >> simp []
QED

(** Misc  *********************************************************************)

(* TODO Move somewhere better *)
(* #bits is a power of two and at least 8 ⇒ byte-addressable memory *)
Definition byte_dimindex_def:
  byte_dimindex (:α) ⇔ ∃k. dimindex(:α) = 2 ** k ∧ 3 ≤ k
End

(* TODO Move somewhere better *)
Theorem byte_dimindex_leq:
  8 < dimindex (:α) ∧ byte_dimindex (:α) ⇒ 16 ≤ dimindex (:α)
Proof
  rw [byte_dimindex_def]
  >> qpat_x_assum ‘2 ** k = _’ $ SUBST_ALL_TAC o GSYM
  >> fs []
QED

(* TODO Move somewhere better *)
Theorem dimindex_DIV_8_lt_dimword:
  (dimindex (:α) DIV 8) < dimword (:α)
Proof
  irule LESS_EQ_LESS_TRANS
  >> irule_at (Pos hd) dimindex_lt_dimword
  >> simp [DIV_LESS_EQ]
QED

(* TODO Move somewhere better *)
Theorem one_lt_w2n_bytes_in_word:
  16 ≤ dimindex (:α) ⇒ 1 < w2n (bytes_in_word: α word)
Proof
  simp [bytes_in_word_def, dimindex_DIV_8_lt_dimword, X_LT_DIV]
QED

(*
(* TODO Move somewhere better *)
Theorem one_lt_w2n_bytes_in_word:
  8 < dimindex (:α) ∧ byte_dimindex (:α) ⇒ 1 < w2n (bytes_in_word: α word)
Proof
  rw [byte_dimindex_def, bytes_in_word_def]
  >> simp [dimindex_DIV_8_lt_dimword]
  >> qpat_x_assum ‘2 ** k = _’ $ SUBST_ALL_TAC o GSYM >> simp []
  >> ‘8n = 2 ** 3’ by simp []
  >> pop_assum SUBST_ALL_TAC
  >> DEP_REWRITE_TAC [GSYM EXP_SUB] >> simp []
  >> Cases_on ‘k = 3’ >> gvs []
QED
*)

(* TODO Move somewhere better *)
Theorem dimword_MOD_bytes_in_word:
  byte_dimindex (:α) ⇒
  dimword (:α) MOD w2n (bytes_in_word: α word) = 0
Proof
  rw [bytes_in_word_def]
  >> ‘(dimindex (:α) DIV 8) MOD dimword (:α) = dimindex (:α) DIV 8’ by
    (simp [dimindex_DIV_8_lt_dimword])
  >> fs [byte_dimindex_def, dimword_def]
  >> ‘0 < dimindex (:α) DIV 8’ by
    (irule dividesTheory.DIV_POS >> simp []
     >> qpat_x_assum ‘2 ** k = _’ $ SUBST_ALL_TAC o GSYM >> simp [])
  >> ‘∃k. 2 ** dimindex (:α) = k * (dimindex (:α) DIV 8)’ by
    (qpat_x_assum ‘2 ** _ = dimindex (:α)’ $ SUBST_ALL_TAC o GSYM
     >> ‘8n = 2 ** 3’ by simp []
     >> pop_assum SUBST_ALL_TAC
     >> DEP_REWRITE_TAC [GSYM EXP_SUB] >> simp []
     >> qexists ‘2 ** (2 ** k − (k − 3))’
     >> rewrite_tac [GSYM EXP_ADD]
     >> DEP_REWRITE_TAC [SUB_ADD]
     >> irule LESS_EQ_TRANS
     >> irule_at (Pos hd) LESS_IMP_LESS_OR_EQ
     >> irule_at (Pos hd) LESS_2_EXP
     >> simp [])
  >> simp []
QED

Theorem ones_leq_dimword:
  ∀(frame: (α word # β -> bool) -> bool) a xs f d.
    byte_dimindex (:α) ∧ (frame * ones a xs) (fun2set (f, d)) ⇒
    LENGTH xs * w2n (bytes_in_word: α word) ≤ dimword (:α)
Proof
  rw []
  >> qabbrev_tac ‘bytes = w2n (bytes_in_word: α word)’
  >> qabbrev_tac ‘max_index = dimword (:α) DIV bytes’
  >> Cases_on ‘bytes = 0’ >- simp []
  >> ‘1 ≤ max_index’ by
    (unabbrev_all_tac >> simp [Req0 X_LE_DIV, w2n_lt, LESS_IMP_LESS_OR_EQ])
  >> simp [Req0 $ GSYM X_LE_DIV]
  >> CCONTR_TAC
  >> ‘∃ys zs. xs = ys ++ zs ∧ LENGTH ys = max_index ∧ 1 ≤ LENGTH zs’ by (
    qexistsl [‘TAKE max_index xs’, ‘DROP max_index xs’]
    >> unabbrev_all_tac >> Cases_on ‘xs’ >> gvs [])
  >> Cases_on ‘zs’ >> gvs [ones_append, ones_def]
  >> Cases_on ‘ys’ >> gvs [ones_def]
  >> qpat_x_assum ‘dimword _ DIV _ = _’ $ assume_tac o GSYM
  >> fs [el_addr_def]
  >> qmatch_asmsub_abbrev_tac ‘one (a + more, _)’
  >> ‘a ≠ a + more’ by SEP_NEQ_TAC
  >> ‘more = 0w’ by
    (simp [Abbr ‘more’]
     >> ‘bytes_in_word = n2w bytes’ by simp [Abbr ‘bytes’]
     >> simp [word_mul_n2w]
     >> ‘bytes * (dimword (:α) DIV bytes) = dimword (:α)’ by
       (qspec_then ‘bytes’ mp_tac $ GSYM DIVISION >> simp []
        >> disch_then $ qspec_then ‘dimword (:α)’ mp_tac
        >> drule_then assume_tac dimword_MOD_bytes_in_word
        >> simp [Abbr ‘bytes’])
     >> simp [])
  >> gvs []
QED

Theorem ones_length_lt_dimword:
  ∀frame x xs f d.
    (frame * ones (x: α word) (xs: β list)) (fun2set (f, d)) ⇒
    byte_dimindex (:α) ∧ 8 < dimindex (:α) ⇒
    LENGTH xs < dimword (:α)
Proof
  rpt strip_tac
  >> Cases_on ‘LENGTH xs = 0’ >> simp []
  >> drule_all_then assume_tac byte_dimindex_leq
  >> drule_all_then assume_tac ones_leq_dimword
  >> drule_all_then assume_tac one_lt_w2n_bytes_in_word
  >> match_mp_tac LESS_LESS_EQ_TRANS
  >> first_assum $ irule_at (Pos last)
  >> simp []
QED

(** Magic Wand ****************************************************************)

Definition SEP_WAND_def:
  SEP_WAND p q = λs. ∀s'. DISJOINT s' s ∧ p s' ⇒ q (s' ∪ s)
End

Overload "-*" = “SEP_WAND”

Theorem SEP_WAND_EQ:
  (H0 ==>> H1 -* H2) ⇔ (H1 * H0 ==>> H2)
Proof
  simp [SEP_IMP_def, SEP_WAND_def, STAR_def, SPLIT_def]
  >> metis_tac [DISJOINT_SYM, UNION_COMM]
QED

Theorem SEP_WAND_CANCEL:
  H0 * (H0 -* H1) ==>> H1
Proof
  simp [GSYM SEP_WAND_EQ, SEP_IMP_REFL]
QED

(*
  References:
  1. Separation Logic Foundations (Software Foundations, Vol. 6) by
     Arthur Charguéraud
*)
