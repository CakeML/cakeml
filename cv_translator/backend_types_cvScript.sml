(*
  Translation of types and functions that are shared by the cv translations
  of the different parts of the compiler. Everything that is used by more than
  one of these parts needs to be translated here (or in some other common
  ancestor), since the parts are built in parallel.
*)
Theory backend_types_cv[no_sig_docs]
Ancestors
  cv_std basis_cv source_cv backend backend_asm backend_passes
  mlstring_namespace int_bitwise namespace_cv
Libs
  preamble cv_transLib cv_typeLib[qualified]

val _ = cv_memLib.use_long_names := true;

(* types *)

val from_to_thm_for = cv_typeLib.from_to_thm_for;

val res = from_to_thm_for “:flatLang$exp”;
val res = from_to_thm_for “:closLang$exp”;
val res = from_to_thm_for “:bvl$exp”;
val res = from_to_thm_for “:bvi$exp”;
val res = from_to_thm_for “:dataLang$prog”;
val res = from_to_thm_for “:wordLang$prog”;
val res = from_to_thm_for “:stackLang$prog”;
val res = from_to_thm_for “:labLang$prog”;
val res = from_to_thm_for “:backend_passes$any_prog”;
val res = from_to_thm_for “:db_vars$db_var_set”;
val res = from_to_thm_for “:backend$config”;

(* accessors of the configuration records and the records in them *)

val _ = List.app (fn ty => List.app cv_trans (TypeBase.accessors_of ty))
  [“:backend$config”, “:flat_pattern$config”, “:source_to_flat$config”,
   “:source_to_flat$next_indices”, “:source_to_flat$environment”,
   “:source_to_flat$environment_generation_store”,
   “:source_to_flat$environment_store”, “:lab_to_target$shmem_info_num”,
   “:clos_to_bvl$config”, “:clos_known$config”, “:bvl_to_bvi$config”,
   “:data_to_word$config”, “:word_to_word$config”, “:word_to_stack$config”,
   “:stack_to_lab$config”, “:lab_to_target$config”, “:presLang$tap_config”];

(* finite maps with key type num *)

Theorem cv_rep_fmap_to_spt[cv_rep]:
  from_sptree_sptree_spt f (fmap_to_spt m) = from_fmap f m
Proof
  simp [from_fmap_def, miscTheory.fmap_to_spt_def]
QED

Theorem cv_rep_FINTER[cv_rep]:
  from_fmap f (FINTER m1 m2) = cv_inter (from_fmap f m1) (from_fmap g m2)
Proof
  simp [from_fmap_def, GSYM miscTheory.fmap_to_spt_def,
        miscTheory.fmap_to_spt_FINTER, GSYM cv_stdTheory.cv_inter_thm]
QED

Definition num_alist_to_fmap_def:
  num_alist_to_fmap [] = FEMPTY /\
  num_alist_to_fmap ((n:num,x)::xs) = num_alist_to_fmap xs |+ (n,x)
End

val _ = cv_trans num_alist_to_fmap_def;

Theorem alist_to_fmap_num[cv_inline]:
  alist_to_fmap = num_alist_to_fmap
Proof
  simp [FUN_EQ_THM] \\ Induct
  \\ simp [num_alist_to_fmap_def, FORALL_PROD]
QED

val _ = cv_auto_trans (miscTheory.fmap_list_insert_def
                         |> INST_TYPE [alpha|->“:num”]
                         |> SRULE [miscTheory.fmap_update_def]);
val _ = cv_auto_trans (miscTheory.fmap_list_delete_def
                         |> INST_TYPE [alpha|->“:num”]);

(* functions *)

val _ = cv_trans integerTheory.INT_ABS;
val _ = cv_auto_trans miscTheory.lookup_any_def;
val _ = cv_auto_trans miscTheory.any_el_def;

val _ = cv_auto_trans backend_commonTheory.bool_to_tag_def;
val _ = cv_trans backend_commonTheory.runtime_exn_tag_def;
val _ = cv_auto_trans backend_commonTheory.is_exn_tag_def;
val _ = cv_auto_trans backend_commonTheory.small_enough_int_def;
val _ = cv_trans backend_commonTheory.empty_metadata_def;
val _ = cv_auto_trans backend_commonTheory.add_metadata_def;
val _ = cv_auto_trans flatLangTheory.encode_ctor_tag_def;

val _ = cv_trans db_varsTheory.mk_Union_def;
val _ = cv_auto_trans db_varsTheory.db_to_set_def;
val _ = cv_auto_trans bvlTheory.mk_tick_def;

val _ = cv_trans DIV2_def;

(* instances of higher-order functions that are used by several parts *)
Definition shared_instances_def:
  shared_instances k (xs:num list) =
    (MAP (λx. (x,())) xs, FILTER (λn. n < k) xs, MAP bvl$Var xs)
End

val _ = cv_auto_trans shared_instances_def;

Overload Num[local] = “cv$Num”;
Overload Pair[local] = “cv$Pair”;

(* Translate signed bitwise operations through their finite bit lists. *)
val _ = cv_trans int_bitwiseTheory.int_not_def;
val _ = cv_trans_rec int_bitwiseTheory.bits_of_num_def
  (WF_REL_TAC ‘measure cv$c2n’ \\ Cases \\ gvs [DIV_LT_X]
   \\ Cases_on ‘m’ \\ gvs []);
val _ = cv_auto_trans int_bitwiseTheory.bits_of_int_def;
val _ = cv_auto_trans int_bitwiseTheory.num_of_bits_def;
val _ = cv_auto_trans int_bitwiseTheory.int_of_bits_def;

Definition bits_and_def:
  bits_and p q = int_bitwise$bits_bitwise ($/\ : bool -> bool -> bool) p q
End
Definition bits_or_def:
  bits_or p q = int_bitwise$bits_bitwise ($\/ : bool -> bool -> bool) p q
End
Definition bits_xor_def:
  bits_xor p q = int_bitwise$bits_bitwise ($<> : bool -> bool -> bool) p q
End

fun prove_pre ind pre =
 let
  val goal = pre |> CONJUNCTS |> map (fn th =>
    let val (vs,eq) = strip_forall (concl th)
    in list_mk_forall (vs,lhs eq) end) |> list_mk_conj;
  val total = prove (goal,
    simp [FORALL_PROD] \\ ho_match_mp_tac ind \\ rw [] \\ simp [Once pre]);
  val name = pre |> CONJUNCTS |> hd |> SPEC_ALL |> concl |> lhs
    |> strip_comb |> fst |> dest_const |> fst;
 in save_thm (name ^ "[cv_pre]",total); () end;

fun translate_bits f def =
 let
  val ind = int_bitwiseTheory.bits_bitwise_ind
    |> INST_TYPE [alpha |-> “:bool”, beta |-> “:bool”, gamma |-> “:bool”]
    |> Q.SPEC ‘λf p q. P p q’ |> SRULE [] |> Q.GEN ‘P’;
  val equations = int_bitwiseTheory.bits_bitwise_def
  |> INST_TYPE [alpha |-> “:bool”, beta |-> “:bool”, gamma |-> “:bool”]
  |> CONJUNCTS
  |> map (INST [“f:bool -> bool -> bool” |-> f] o SPEC_ALL) |> LIST_CONJ
  |> REWRITE_RULE [GSYM def];
  val pre = cv_trans_pre_rec "" equations
    (WF_REL_TAC ‘measure (λ(p,q). cv_size p + cv_size q)’
     \\ cv_termination_tac);
 in
  prove_pre ind pre
 end;
val _ = translate_bits “$/\ : bool -> bool -> bool” bits_and_def;
val _ = translate_bits “$\/ : bool -> bool -> bool” bits_or_def;
val _ = translate_bits “$<> : bool -> bool -> bool” bits_xor_def;

val _ = cv_auto_trans (int_bitwiseTheory.int_and_def
  |> SRULE [FUN_EQ_THM,int_bitwiseTheory.int_bitwise_def,GSYM bits_and_def]);
val _ = cv_auto_trans (int_bitwiseTheory.int_or_def
  |> SRULE [FUN_EQ_THM,int_bitwiseTheory.int_bitwise_def,GSYM bits_or_def]);
val _ = cv_auto_trans (int_bitwiseTheory.int_xor_def
  |> SRULE [FUN_EQ_THM,int_bitwiseTheory.int_bitwise_def,GSYM bits_xor_def]);

(* lemmas for termination proofs *)

Theorem cv_REV_size:
  ∀x acc. cv_size(cv_REV x acc) ≤ cv_size x + cv_size acc
Proof
  Induct_on ‘x’ >>
  rw[] >>
  rw[Once cv_stdTheory.cv_REV_def] >>
  irule LESS_EQ_TRANS >>
  first_x_assum $ irule_at $ Pos hd >>
  rw[]
QED

Theorem cv_REVERSE_size:
  ∀x. cv_size(cv_REVERSE x) ≤ cv_size x
Proof
  simp[cv_REVERSE_def] >>
  Cases
  >- (rw[Once cv_REV_def]) >>
  irule_at (Pos hd) LESS_EQ_TRANS >>
  irule_at (Pos hd) cv_REV_size >>
  simp[]
QED

Theorem cv_size_map_snd:
  ∀z. cv_size(cv_map_snd z) ≤ cv_size z
Proof
  Induct >> rw[] >>
  rw[Once cv_stdTheory.cv_map_snd_def] >>
  Cases_on ‘z’ >> rw[]
QED

Theorem cv_LENGTH_right_depth:
  cv_LENGTH cv_xs = cv$Num (cv_right_depth cv_xs)
Proof
  gvs [cv_LENGTH_def]
  \\ qsuff_tac ‘∀v n. cv_LEN v (cv$Num n) = cv$Num (cv_right_depth v + n)’
  \\ gvs [] \\ Induct
  \\ simp [cv_right_depth_def,Once cv_LEN_def]
QED

Theorem cv_right_depth_cv_TAKE:
  ∀cv_xs n.
    n ≤ cv_right_depth cv_xs ⇒
    cv_right_depth (cv_TAKE (cv$Num n) cv_xs) = n
Proof
  Induct \\ simp [cv_right_depth_def,Once cv_TAKE_def]
  \\ Cases \\ gvs [cv_right_depth_def]
QED

Theorem cv_right_depth_cv_DROP:
  ∀cv_xs n.
    n ≤ cv_right_depth cv_xs ⇒
    cv_right_depth (cv_DROP (cv$Num n) cv_xs) = cv_right_depth cv_xs - n
Proof
  Induct \\ simp [cv_right_depth_def,Once cv_DROP_def]
  \\ Cases \\ gvs [cv_right_depth_def]
QED

(* names of closLang functions, also used when displaying programs *)

val pre = cv_auto_trans_pre_rec "" clos_to_bvlTheory.get_src_names_sing_def
  (WF_REL_TAC ‘measure $ λx. case x of
                | INL (e,_) => cv_size e
                | INR (e,_) => cv_size e’
   \\ cv_termination_tac
   \\ irule LESS_EQ_LESS_TRANS
   \\ irule_at Any cv_size_map_snd \\ gvs []);

Theorem clos_to_bvl_get_src_names_sing_pre[cv_pre,local]:
  (∀v l. clos_to_bvl_get_src_names_sing_pre v l) ∧
  (∀v l. clos_to_bvl_get_src_names_list_pre v l)
Proof
  ho_match_mp_tac clos_to_bvlTheory.get_src_names_sing_ind
  \\ rpt strip_tac \\ simp [Once pre]
QED

val _ = cv_trans (clos_to_bvlTheory.get_src_names_sing_eq |> CONJUNCT2);
