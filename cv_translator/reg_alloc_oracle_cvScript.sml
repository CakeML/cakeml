(*
  Register allocation oracles given as cv (used by eval_cake_compileLib):
  cv_oracle_spt_norm v and cv_oracle_norm v compute from (to v), i.e. they
  normalise any cv into the encoding of a num num_map and of a
  num num_map option list, respectively.
*)
Theory reg_alloc_oracle_cv
Ancestors
  cv_std
Libs
  cv_transLib

Definition cv_oracle_spt_norm_def:
  cv_oracle_spt_norm v =
    cv_if (cv_ispair v)
      (cv_if (cv_ispair (cv_snd v))
        (cv_if (cv_eq (cv_fst v) (cv$Num 2))
          (cv$Pair (cv$Num 2) (cv$Pair (cv_oracle_spt_norm (cv_fst (cv_snd v)))
                              (cv_oracle_spt_norm (cv_snd (cv_snd v)))))
          (cv_if (cv_eq (cv_fst v) (cv$Num 3))
            (cv_if (cv_ispair (cv_snd (cv_snd v)))
              (cv$Pair (cv$Num 3)
                 (cv$Pair (cv_oracle_spt_norm (cv_fst (cv_snd v)))
                    (cv$Pair (cv_add (cv_fst (cv_snd (cv_snd v))) (cv$Num 0))
                       (cv_oracle_spt_norm (cv_snd (cv_snd (cv_snd v)))))))
              (cv$Pair (cv$Num 1) (cv_add (cv_snd v) (cv$Num 0))))
            (cv$Pair (cv$Num 1) (cv_add (cv_snd v) (cv$Num 0)))))
        (cv$Pair (cv$Num 1) (cv_add (cv_snd v) (cv$Num 0))))
      (cv_if (cv_eq v (cv$Num 0)) (cv$Num 0)
        (cv$Pair (cv$Num 1) (cv_add (cv_snd v) (cv$Num 0))))
Termination
  WF_REL_TAC ‘measure cv_size’ \\ cv_termination_tac
End

Definition cv_oracle_norm_def:
  cv_oracle_norm v =
    cv_if (cv_ispair v)
      (cv$Pair (cv_if (cv_ispair (cv_fst v))
               (cv$Pair (cv$Num 1) (cv_oracle_spt_norm (cv_snd (cv_fst v))))
               (cv$Num 0))
            (cv_oracle_norm (cv_snd v)))
      (cv$Num 0)
Termination
  WF_REL_TAC ‘measure cv_size’ \\ cv_termination_tac
End

Theorem c2b_b2c[local]:
  cv$c2b (cv$b2c b) = b
Proof
  Cases_on ‘b’ \\ simp [cvTheory.b2c_def]
QED

Theorem cv_oracle_spt_norm_thm:
  ∀v. cv_oracle_spt_norm v = from_sptree_sptree_spt cv$Num (to_sptree_spt cv$c2n v)
Proof
  ho_match_mp_tac cv_oracle_spt_norm_ind \\ rpt strip_tac
  \\ namedCases_on ‘v’ ["m", "g r"]
  >- rw [Once cv_stdTheory.to_sptree_spt_def, Once cv_oracle_spt_norm_def,
         cv_typeTheory.cv_has_shape_expand, c2b_b2c,
         cv_stdTheory.from_sptree_sptree_spt_def, cvTheory.c2n_def]
  \\ namedCases_on ‘r’ ["n", "a b"]
  >- rw [Once cv_stdTheory.to_sptree_spt_def, Once cv_oracle_spt_norm_def,
         cv_typeTheory.cv_has_shape_expand, c2b_b2c,
         cv_stdTheory.from_sptree_sptree_spt_def, cvTheory.c2n_def]
  \\ gvs []
  \\ simp [Once cv_stdTheory.to_sptree_spt_def, cv_typeTheory.cv_has_shape_expand]
  \\ simp [Once cv_oracle_spt_norm_def]
  \\ namedCases_on ‘b’ ["k", "c d"]
  \\ namedCases_on ‘g’ ["i", "g1 g2"] \\ gvs [c2b_b2c]
  \\ rw [cv_stdTheory.from_sptree_sptree_spt_def, cvTheory.c2n_def]
  \\ Cases_on ‘c’ \\ simp []
QED

Theorem cv_oracle_norm_thm:
  ∀v. cv_oracle_norm v =
      from_list (from_option (from_sptree_sptree_spt cv$Num))
        (to_list (to_option (to_sptree_spt cv$c2n)) v)
Proof
  ho_match_mp_tac cv_oracle_norm_ind \\ rpt strip_tac
  \\ namedCases_on ‘v’ ["m", "x y"]
  \\ simp [Once cv_oracle_norm_def, cv_typeTheory.to_list_def,
         cv_typeTheory.from_list_def]
  \\ namedCases_on ‘x’ ["n", "p q"]
  \\ simp [cv_typeTheory.to_option_def, cv_typeTheory.from_option_def,
         cv_oracle_spt_norm_thm]
QED

Theorem from_to_oracle:
  cv_eq (cv_oracle_norm v) v = cv$Num 1 ⇒
  from_list (from_option (from_sptree_sptree_spt cv$Num))
    (to_list (to_option (to_sptree_spt cv$c2n)) v) = v
Proof
  rw [GSYM cv_oracle_norm_thm] \\ gvs [cvTheory.cv_eq_def, AllCaseEqs()]
QED
