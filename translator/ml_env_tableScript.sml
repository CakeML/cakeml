(*
  Theorems used by ml_env_tableLib, which represents environments as sorted
  association lists with the structure of balanced trees.
*)
Theory ml_env_table
Ancestors
  alist_tree mlstring alist list rich_list sorting
Libs
  preamble

Definition str_less_def:
  str_less s1 s2 ⇔ string_lt (explode s1) (explode s2)
End

Theorem str_less_props:
  irreflexive str_less ∧ transitive str_less
Proof
  rw [relationTheory.irreflexive_def, relationTheory.transitive_def,
      str_less_def, stringTheory.string_lt_nonrefl]
  \\ metis_tac [stringTheory.string_lt_trans]
QED

Theorem str_less_empty:
  ∀c s. str_less (strlit "") (strlit (STRING c s))
Proof
  simp [str_less_def, stringTheory.string_lt_def]
QED

Theorem str_less_cons:
  ∀c. str_less (strlit s1) (strlit s2) ⇒
      str_less (strlit (STRING c s1)) (strlit (STRING c s2))
Proof
  simp [str_less_def, stringTheory.string_lt_def]
QED

Theorem str_less_char:
  ∀s1 s2. ORD c1 < ORD c2 ⇒
          str_less (strlit (STRING c1 s1)) (strlit (STRING c2 s2))
Proof
  simp [str_less_def, stringTheory.string_lt_def, stringTheory.char_lt_def]
QED

(* the keys at the two ends of a non-empty association list *)
Definition ends_def:
  ends a b al ⇔ al ≠ [] ∧ FST (HD al) = a ∧ FST (LAST al) = b
End

Definition append_def:
  append xs ys = count_append ARB xs ys
End

(* ends *)

Theorem ends_single:
  ∀k x. ends k k [(k,x)]
Proof
  simp [ends_def]
QED

Theorem ends_append:
  ends a b l ⇒ ends c d r ⇒ ends a d (append l r)
Proof
  simp [ends_def, append_def, count_append_def,
        alist_treeTheory.HD_APPEND, alist_treeTheory.LAST_APPEND]
QED

(* insertion, where is_insert fl fr .. means that the new key is not to the left
   of (if fl) and not to the right of (if fr) all existing keys *)

Theorem insert_empty:
  ∀k x. is_insert F F str_less k x [] [(k,x)]
Proof
  simp [is_insert_to_empty]
QED

Theorem insert_same:
  ∀k x v. is_insert T T str_less k x [(k,v)] [(k,x)]
Proof
  simp [is_insert_overwrite]
QED

Theorem insert_left_of:
  ∀x v. str_less k k' ⇒ is_insert F T str_less k x [(k',v)] (append [(k,x)] [(k',v)])
Proof
  simp [append_def, is_insert_far_left]
QED

Theorem insert_right_of:
  ∀x v. str_less k' k ⇒ is_insert T F str_less k x [(k',v)] (append [(k',v)] [(k,x)])
Proof
  simp [append_def, is_insert_far_right]
QED

Theorem insert_l:
  ∀r. is_insert fl T str_less k x l l' ⇒
      is_insert fl T str_less k x (append l r) (append l' r)
Proof
  simp [append_def, is_insert_l]
QED

Theorem insert_r:
  ∀l. is_insert T fr str_less k x r r' ⇒
      is_insert T fr str_less k x (append l r) (append l r')
Proof
  simp [append_def, is_insert_r]
QED

Theorem ALOOKUP_eq_cons_MEM[local]:
  ALOOKUP l' = ALOOKUP ((k,x)::l) ⇒
  ∀y. MEM y (MAP FST l') ⇔ y = k ∨ MEM y (MAP FST l)
Proof
  rpt strip_tac
  \\ ‘ALOOKUP l' y = NONE ⇔ ALOOKUP ((k,x)::l) y = NONE’ by asm_rewrite_tac []
  \\ fs [ALOOKUP_NONE]
  \\ metis_tac []
QED

Theorem insert_l_between:
  ∀r. is_insert fl F str_less k x l l' ⇒
      ends c d r ⇒ str_less k c ⇒
      is_insert fl T str_less k x (append l r) (append l' r)
Proof
  rw [is_insert_def, ends_def, append_def, count_append_def]
  \\ gvs [SORTED_APPEND]
  \\ imp_res_tac ALOOKUP_eq_cons_MEM
  >- (rw [FUN_EQ_THM, ALOOKUP_APPEND] \\ rw [])
  >- (Cases_on ‘l'’ \\ Cases_on ‘l’ \\ gvs [])
  >- (simp [alist_treeTheory.LAST_APPEND])
  \\ rw []
  >- (Cases_on ‘r’ \\ gvs [SORTED_EQ]
      \\ metis_tac [relationTheory.transitive_def])
  \\ metis_tac []
QED

Theorem insert_assoc:
  (is_insert fl fr R k x t (append (append a b) c) ⇒
   is_insert fl fr R k x t (append a (append b c))) ∧
  (is_insert fl fr R k x t (append a (append b c)) ⇒
   is_insert fl fr R k x t (append (append a b) c)) ∧
  (is_insert fl fr R k x t (append (append a (append b c)) d) ⇒
   is_insert fl fr R k x t (append (append a b) (append c d))) ∧
  (is_insert fl fr R k x t (append a (append (append b c) d)) ⇒
   is_insert fl fr R k x t (append (append a b) (append c d)))
Proof
  simp [append_def, count_append_def]
QED

(* lookup *)

Theorem lookup_empty:
  ∀k. is_lookup F F str_less [] k NONE
Proof
  simp [is_lookup_empty]
QED

Theorem lookup_same:
  ∀k v. is_lookup T T str_less [(k,v)] k (SOME v)
Proof
  simp [is_lookup_hit]
QED

Theorem lookup_left_of:
  ∀v. str_less k k' ⇒ is_lookup F T str_less [(k',v)] k NONE
Proof
  simp [is_lookup_far_left]
QED

Theorem lookup_right_of:
  ∀v. str_less k' k ⇒ is_lookup T F str_less [(k',v)] k NONE
Proof
  simp [is_lookup_far_right]
QED

Theorem lookup_l:
  ∀r. is_lookup fl T str_less l k res ⇒
      is_lookup fl T str_less (append l r) k res
Proof
  simp [append_def, is_lookup_l]
QED

Theorem lookup_r:
  ∀l. is_lookup T fr str_less r k res ⇒
      is_lookup T fr str_less (append l r) k res
Proof
  simp [append_def, is_lookup_r]
QED

Theorem lookup_between:
  ends a b l ⇒ ends c d r ⇒ str_less b k ⇒ str_less k c ⇒
  is_lookup T T str_less (append l r) k NONE
Proof
  rw [ends_def, append_def]
  \\ irule is_lookup_centre
  \\ simp []
QED

(* sorted_alist_repr *)

Theorem repr_empty:
  sorted_alist_repr str_less [] (ALOOKUP [])
Proof
  simp [sorted_alist_repr_def, str_less_props]
QED

Theorem repr_insert1:
  sorted_alist_repr str_less al f ⇒
  is_insert fl fr str_less k x al al' ⇒
  sorted_alist_repr str_less al' (option_choice_f (ALOOKUP [(k,x)]) f)
Proof
  metis_tac [repr_insert]
QED

Theorem repr_cons:
  sorted_alist_repr R al (option_choice_f (ALOOKUP [p]) (ALOOKUP ps)) ⇒
  sorted_alist_repr R al (ALOOKUP (p::ps))
Proof
  simp [GSYM alookup_append_option_choice_f]
QED

Theorem repr_choice_nil:
  sorted_alist_repr R al f ⇒
  sorted_alist_repr R al (option_choice_f (ALOOKUP []) f)
Proof
  simp [alookup_empty_option_choice_f]
QED

Theorem repr_choice_cons:
  sorted_alist_repr R al
    (option_choice_f (ALOOKUP [p]) (option_choice_f (ALOOKUP ps) f)) ⇒
  sorted_alist_repr R al (option_choice_f (ALOOKUP (p::ps)) f)
Proof
  simp [GSYM option_choice_f_assoc, GSYM alookup_append_option_choice_f]
QED

Theorem repr_choice_append:
  sorted_alist_repr R al
    (option_choice_f (ALOOKUP l) (option_choice_f (ALOOKUP r) f)) ⇒
  sorted_alist_repr R al (option_choice_f (ALOOKUP (append l r)) f)
Proof
  simp [append_def, count_append_def, alookup_append_option_choice_f,
        option_choice_f_assoc]
QED

Theorem repr_choice_assoc:
  sorted_alist_repr R al (option_choice_f f (option_choice_f g h)) ⇒
  sorted_alist_repr R al (option_choice_f (option_choice_f f g) h)
Proof
  simp [option_choice_f_assoc]
QED

Theorem repr_choice_repr:
  sorted_alist_repr R al f ⇒
  sorted_alist_repr R al' (option_choice_f (ALOOKUP al) g) ⇒
  sorted_alist_repr R al' (option_choice_f f g)
Proof
  simp [sorted_alist_repr_def]
QED

Theorem repr_lookup:
  sorted_alist_repr str_less al f ⇒
  is_lookup fl fr str_less al k res ⇒
  f k = res
Proof
  metis_tac [lookup_repr]
QED
