(*
  Namespaces keyed by mlstring whose bindings are held in balanced binary
  trees ordered by fast_compare: an implementation of the namespace datatype
  for compiler environments, where lookups are the common operation.
  ms_to_ns gives the namespace an mlstring_namespace stands for; ms_wf says
  that every tree in it satisfies the balanced_map invariant.
*)
Theory mlstring_namespace
Ancestors
  namespace alist[qualified] balanced_map[qualified] mlstring[qualified]

(* Modules are kept as an association list for simplicity; they could be
   held in a balanced_map too. *)
Datatype:
  mlstring_namespace =
    MsBind ((mlstring, 'v) balanced_map$balanced_map)
           ((mlstring # mlstring_namespace) list)
End

Definition msLookup_def:
  msLookup (MsBind v m) (Short n) = balanced_map$lookup mlstring$fast_compare n v ∧
  msLookup (MsBind v m) (Long mn id) =
    case ALOOKUP m mn of
    | NONE => NONE
    | SOME env => msLookup env id
End

Definition msLookupMod_def:
  msLookupMod e [] = SOME e ∧
  msLookupMod (MsBind v m) (mn::path) =
    case ALOOKUP m mn of NONE => NONE | SOME env => msLookupMod env path
End

Definition msOpen_def:
  msOpen path env = if NULL path then NONE else msLookupMod env path
End

Definition msEmpty_def:
  msEmpty = MsBind balanced_map$empty []
End

(* the bindings of the first namespace shadow those of the second *)
Definition msAppend_def:
  msAppend (MsBind v1 m1) (MsBind v2 m2) =
    MsBind (balanced_map$foldrWithKey
              (λk x t. balanced_map$insert mlstring$fast_compare k x t) v2 v1)
           (m1 ++ m2)
End

Theorem msAppend_msEmpty[simp]:
  msAppend msEmpty e = e
Proof
  Cases_on ‘e’
  \\ simp [msAppend_def, msEmpty_def, balanced_mapTheory.empty_def,
           balanced_mapTheory.foldrWithKey_def]
QED

Definition msLift_def:
  msLift mn env = MsBind balanced_map$empty [(mn, env)]
End

Definition alist_to_ms_def:
  alist_to_ms a = MsBind (balanced_map$fromList mlstring$fast_compare a) []
End

Definition msBind_def:
  msBind k x (MsBind v m) =
    MsBind (balanced_map$insert mlstring$fast_compare k x v) m
End

Definition msBindList_def:
  msBindList l e = FOLDR (λ(x,v) e. msBind x v e) e l
End

Definition msSing_def:
  msSing n x = MsBind (balanced_map$singleton n x) []
End

(* nsOptBind: bind a name if there is one *)
Definition msOptBind_def:
  msOptBind n x e = case n of NONE => e | SOME n => msBind n x e
End

(* the copy of a namespace: each binding list becomes a tree by fromList,
   which inserts the last binding first, so earlier bindings shadow later ones
   as in nsLookup *)
Definition ns_copy_def:
  ns_copy (Bind v m) =
    MsBind (balanced_map$fromList mlstring$fast_compare v) (ns_copy_mods m) ∧
  ns_copy_mods [] = [] ∧
  ns_copy_mods ((mn,e)::m) = (mn, ns_copy e) :: ns_copy_mods m
End

(* insert that never returns the empty tree, even on a tree violating the
   balanced_map invariant; on trees satisfying it, it is insert *)
Definition ms_insert_def:
  ms_insert k x t =
    case balanced_map$insert mlstring$fast_compare k x t of
    | balanced_map$Tip => balanced_map$singleton k x
    | t' => t'
End

(* ms_insert of each binding, the last one first, so earlier bindings shadow
   later ones (as fromList does) *)
Definition ms_insert_list_def:
  ms_insert_list [] t = t ∧
  ms_insert_list ((k,x)::l) t = ms_insert k x (ms_insert_list l t)
End

(* the copy of nsAppend a b, given ca, the copy of a, and cb, the copy of b:
   a's binding list is inserted into cb's tree; an empty cb gives ca.  Unlike
   msAppend, which folds over the first tree, it folds over a's binding list,
   so the result is exactly the copy of nsAppend a b *)
Definition msAppendL_def:
  msAppendL (Bind v m) (MsBind ct cm) cb =
    case cb of
    | MsBind balanced_map$Tip [] => MsBind ct cm
    | MsBind t ms => MsBind (ms_insert_list v t) (cm ++ ms)
End

(* the bindings of a tree in key order, restricted to those lookup returns,
   so that lookups in ms_to_ns e are lookups in e even when e violates the
   balanced_map invariant *)
Definition ms_to_ns_def:
  ms_to_ns (MsBind v m) =
    Bind (FILTER (λ(k,x). balanced_map$lookup mlstring$fast_compare k v = SOME x)
            (balanced_map$toAscList v))
         (MAP (λ(mn,e). (mn, ms_to_ns e)) m)
End

Definition ms_wf_def:
  ms_wf (MsBind v m) ⇔
    balanced_map$invariant mlstring$fast_compare v ∧
    EVERY (λ(mn,e). ms_wf e) m
End
