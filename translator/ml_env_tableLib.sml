(*
  Fast evaluation of lookups in environments. A function is represented by a
  theorem, sorted_alist_repr str_less al f, where al is an association list
  with the structure of a balanced tree.

  This does the same as alist_treeLib from HOL, but is specialised to keys that
  are string literals and only does a few primitive inferences per tree node.
*)
structure ml_env_tableLib :> ml_env_tableLib =
struct

open HolKernel boolLib;
open ml_env_tableTheory;

val ERR = mk_HOL_ERR "ml_env_tableLib";

(* --- trees --- *)

type key = {tm : term, str : string};

(* A copy of the association list that is in the theorem. Here ends is the
   theorem ends a b tm, which is proved when it is first needed. *)
datatype tree =
    Empty
  | Leaf of {tm : term, key : key, value : term}
  | Node of {tm : term, depth : int, left : tree, right : tree,
             first : key, last : key, ends : thm option ref};

fun mk_key tm = {tm = tm, str = mlstringSyntax.dest_mlstring tm} : key;

fun compare_keys (k1:key) (k2:key) = String.compare (#str k1, #str k2);

val append_tm = prim_mk_const {Thy="ml_env_table", Name="append"};

fun depth Empty = 0
  | depth (Leaf _) = 1
  | depth (Node {depth,...}) = depth;

fun tree_tm Empty = raise ERR "tree_tm" "empty"
  | tree_tm (Leaf {tm,...}) = tm
  | tree_tm (Node {tm,...}) = tm;

fun first_key Empty = raise ERR "first_key" "empty"
  | first_key (Leaf {key,...}) = key
  | first_key (Node {first,...}) = first;

fun last_key Empty = raise ERR "last_key" "empty"
  | last_key (Leaf {key,...}) = key
  | last_key (Node {last,...}) = last;

fun mk_leaf (key:key) value = let
  val p = pairSyntax.mk_pair (#tm key,value)
  in Leaf {tm = listSyntax.mk_list ([p],type_of p), key = key, value = value} end;

fun mk_node left right =
  Node {tm = list_mk_icomb (append_tm, [tree_tm left, tree_tm right]),
        depth = 1 + Int.max (depth left, depth right),
        left = left, right = right,
        first = first_key left, last = last_key right, ends = ref NONE};

(* --- inference --- *)

(* mps |- !v1 .. vm. A1 ==> .. ==> An ==> C [t1, .., ti] [|- A1', .., |- Aj']
   instantiates v1, .., vi to t1, .., ti and the remaining variables so that
   A1, .., Aj become A1', .., Aj', and then discharges these. The arguments are
   trees that can be large, so the rule is instantiated only once, and those
   arguments of each Ak that are already equal to the arguments of Ak' are not
   matched: aconv is quick on them because they share most of their subterms,
   whereas matching, like instantiating a term, traverses them. *)
fun mps rule tms ths = let
  val (vs,body) = strip_forall (concl rule)
  fun step (x,y,((tmS,tmfix),(tyS,tyfix))) = raw_match tyfix tmfix x y (tmS,tyS)
  fun step_arg (x,y,st) = if not (is_var x) andalso aconv x y then st else step (x,y,st)
  fun ants 0 _ = []
    | ants n tm = let val (a,b) = dest_imp tm in a :: ants (n-1) b end
  fun match_ant (a,th,st) = let
    val (f,xs) = strip_comb a
    val (g,ys) = strip_comb (concl th)
    in ListPair.foldlEq step_arg (step (f,g,st)) (xs,ys) end
  val st = ListPair.foldl step (([],empty_varset),([],[])) (vs,tms)
  val st = ListPair.foldlEq match_ant st (ants (length ths) body, ths)
           handle ListPair.UnequalLengths => raise ERR "mps" "no match"
  val rule = INST_TY_TERM (norm_subst st) (SPECL vs rule)
  in foldl (fn (th,rule) => MP rule th) rule ths end;

fun mp rule th = mps rule [] [th];

(* |- ends a b tm *)
fun get_ends Empty = raise ERR "get_ends" "empty"
  | get_ends (Leaf {key,value,...}) = ISPECL [#tm key, value] ends_single
  | get_ends (Node {left,right,ends,...}) =
      case !ends of
        SOME th => th
      | NONE => let
          val th = mps ends_append [] [get_ends left, get_ends right]
          in ends := SOME th; th end;

(* |- ORD c1 < ORD c2 *)
local
  val ord_less_tm = “ORD c1 < ORD c2”
  val (c1,c2) = (rand (rand (rator ord_less_tm)), rand (rand ord_less_tm))
  val cache = ref (Redblackmap.mkDict (pair_compare (Char.compare,Char.compare))
                   : (char * char, thm) Redblackmap.dict)
in
  fun prove_char_less tm1 tm2 = let
    val key = (stringSyntax.fromHOLchar tm1, stringSyntax.fromHOLchar tm2)
    in case Redblackmap.peek (!cache,key) of
         SOME th => th
       | NONE => let
           val th = EQT_ELIM (bossLib.EVAL (subst [c1 |-> tm1, c2 |-> tm2] ord_less_tm))
           in cache := Redblackmap.insert (!cache,key,th); th end end
end

(* |- str_less k1 k2 *)
fun prove_str_less (k1:key) (k2:key) = let
  fun prove tm1 tm2 = let
    val (c2,s2) = stringSyntax.dest_string tm2
    in if stringSyntax.is_emptystring tm1 then SPECL [c2,s2] str_less_empty else let
      val (c1,s1) = stringSyntax.dest_string tm1
      in if aconv c1 c2 then mp (SPEC c1 str_less_cons) (prove s1 s2)
         else mp (SPECL [s1,s2] str_less_char) (prove_char_less c1 c2) end end
  in prove (rand (#tm k1)) (rand (#tm k2)) end;

(* --- insertion --- *)

val (assoc_r,assoc_l,rotate_r,rotate_l) =
  case CONJUNCTS insert_assoc of
    [th1,th2,th3,th4] => (th1,th2,th3,th4)
  | _ => raise ERR "insert_assoc" "unexpected format";

(* Makes a node from trees whose depths differ by at most two, and adjusts the
   given theorem, |- is_insert fl fr R k x t (append left right), accordingly *)
fun mk_balanced left right th =
  if depth left > depth right + 1 then
    case left of
      Node {left = a, right = b, ...} =>
        if depth a >= depth b then (mk_node a (mk_node b right), mp assoc_r th) else
          (case b of
             Node {left = b1, right = b2, ...} =>
               (mk_node (mk_node a b1) (mk_node b2 right), mp rotate_r th)
           | _ => raise ERR "mk_balanced" "impossible")
    | _ => raise ERR "mk_balanced" "impossible"
  else if depth right > depth left + 1 then
    case right of
      Node {left = b, right = c, ...} =>
        if depth c >= depth b then (mk_node (mk_node left b) c, mp assoc_l th) else
          (case b of
             Node {left = b1, right = b2, ...} =>
               (mk_node (mk_node left b1) (mk_node b2 c), mp rotate_l th)
           | _ => raise ERR "mk_balanced" "impossible")
    | _ => raise ERR "mk_balanced" "impossible"
  else (mk_node left right, th);

(* Returns the new tree and |- is_insert fl fr str_less k x tree new_tree *)
fun insert (k:key) x tree =
  case tree of
    Empty => (mk_leaf k x, ISPECL [#tm k, x] insert_empty)
  | Leaf {key,value,...} =>
     (case compare_keys k key of
        EQUAL => (mk_leaf k x, ISPECL [#tm k, x, value] insert_same)
      | LESS => (mk_node (mk_leaf k x) tree,
                 mps insert_left_of [x,value] [prove_str_less k key])
      | GREATER => (mk_node tree (mk_leaf k x),
                    mps insert_right_of [x,value] [prove_str_less key k]))
  | Node {left,right,...} =>
      if compare_keys k (first_key right) <> LESS then let
        val (right1,th) = insert k x right
        in mk_balanced left right1 (mps insert_r [tree_tm left] [th]) end
      else let
        val (left1,th) = insert k x left
        val th1 =
          if compare_keys k (last_key left) <> GREATER
          then mps insert_l [tree_tm right] [th]
          else mps insert_l_between [tree_tm right]
                 [th, get_ends right, prove_str_less k (first_key right)]
        in mk_balanced left1 right th1 end;

(* --- lookup --- *)

(* |- is_lookup fl fr str_less tree k res *)
fun lookup (k:key) value_ty tree =
  case tree of
    Empty => SPEC (#tm k) (INST_TYPE [alpha |-> value_ty] lookup_empty)
  | Leaf {key,value,...} =>
     (case compare_keys k key of
        EQUAL => ISPECL [#tm k, value] lookup_same
      | LESS => mps lookup_left_of [value] [prove_str_less k key]
      | GREATER => mps lookup_right_of [value] [prove_str_less key k])
  | Node {left,right,...} =>
      if compare_keys k (first_key right) <> LESS
      then mps lookup_r [tree_tm left] [lookup k value_ty right]
      else if compare_keys k (last_key left) <> GREATER
      then mps lookup_l [tree_tm right] [lookup k value_ty left]
      else mps lookup_between []
             [get_ends left, get_ends right, prove_str_less (last_key left) k,
              prove_str_less k (first_key right)];

(* --- tables --- *)

(* A tree and |- sorted_alist_repr str_less tree f *)
type table = tree * thm;

type env_tables = table Termtab.table ref;

fun new_tables () = ref Termtab.empty : env_tables;

val alookup_tm = prim_mk_const {Thy="alist", Name="ALOOKUP"};
val choice_tm = prim_mk_const {Thy="alist_tree", Name="option_choice_f"};

fun dest_alookup tm = let
  val (c,xs) = dest_comb tm
  in if same_const c alookup_tm then xs else raise ERR "dest_alookup" "" end;

fun dest_choice tm = let
  val (cf,g) = dest_comb tm
  val (c,f) = dest_comb cf
  in if same_const c choice_tm then (f,g) else raise ERR "dest_choice" "" end;

fun mk_alookup xs = mk_icomb (alookup_tm, xs);
fun mk_choice f g = list_mk_icomb (choice_tm, [f,g]);

(* Makes a table for a term *)
fun mk_table tables tm =
  case Termtab.lookup (!tables) tm of
    SOME table => table
  | NONE =>
    case total dest_alookup tm of
      SOME xs =>
        if listSyntax.is_nil xs then let
          val (_,value_ty) = pairSyntax.dest_prod (listSyntax.dest_list_type (type_of xs))
          in (Empty, INST_TYPE [alpha |-> value_ty] repr_empty) end
        else let
          val (p,ps) = listSyntax.dest_cons xs
          val (tree,th) = mk_insert tables p (mk_alookup ps)
          in (tree, mp repr_cons th) end
    | NONE =>
      case total dest_choice tm of
        NONE => raise ERR "mk_table" ("unexpected term: " ^ term_to_string tm)
      | SOME (f,g) => mk_choice_table tables f g

(* Makes a table for option_choice_f (ALOOKUP [p]) g *)
and mk_insert tables p g = let
  val (tree,th) = mk_table tables g
  val (k,x) = pairSyntax.dest_pair p
  val (tree1,insert_th) = insert (mk_key k) x tree
  in (tree1, mps repr_insert1 [] [th, insert_th]) end

(* Makes a table for option_choice_f f g *)
and mk_choice_table tables f g =
  case total dest_alookup f of
    SOME xs =>
      if listSyntax.is_nil xs then let
        val (tree,th) = mk_table tables g
        in (tree, mp repr_choice_nil th) end
      else (case total listSyntax.dest_cons xs of
        SOME (p,ps) =>
          if listSyntax.is_nil ps then mk_insert tables p g else let
            val (tree,th) = mk_insert tables p (mk_choice (mk_alookup ps) g)
            in (tree, mp repr_choice_cons th) end
      | NONE => let
          val (append_l,r) = dest_comb xs
          val (_,l) = dest_comb append_l
          val (tree,th) = mk_choice_table tables (mk_alookup l)
                            (mk_choice (mk_alookup r) g)
          in (tree, mp repr_choice_append th) end)
  | NONE =>
    case total dest_choice f of
      SOME (f1,f2) => let
        val (tree,th) = mk_choice_table tables f1 (mk_choice f2 g)
        in (tree, mp repr_choice_assoc th) end
    | NONE => let
        val (_,f_th) = mk_table tables f
        val al = rand (rator (concl f_th))
        val (tree,th) = mk_choice_table tables (mk_alookup al) g
        in (tree, mps repr_choice_repr [] [f_th, th]) end;

fun add_table tables th = let
  val (f,tm) = dest_eq (concl th)
  val (tree,repr_th) = mk_table tables tm
  val repr_th = EQ_MP (AP_TERM (rator (concl repr_th)) (SYM th)) repr_th
  in tables := Termtab.update (f,(tree,repr_th)) (!tables) end;

fun table_lookup_conv tables tm = let
  val (f,k) = dest_comb tm handle HOL_ERR _ => raise UNCHANGED
  in case Termtab.lookup (!tables) f of
       NONE => raise UNCHANGED
     | SOME (tree,th) => let
         val value_ty = optionSyntax.dest_option (type_of tm)
         in mps repr_lookup [] [th, lookup (mk_key k) value_ty tree] end end;

end
