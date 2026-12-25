(*
  Data structures for the state of the translator: they support fast lookup
  and can be stored in theories as deltas.
*)
structure ml_translatorStateLib :> ml_translatorStateLib =
struct

open HolKernel boolLib packLib;

val ERR = mk_HOL_ERR "ml_translatorStateLib";

fun pack_int i = ThyDataSexp.Int i
fun unpack_int (ThyDataSexp.Int i) = i
  | unpack_int _ = raise ERR "unpack_int" "Not an int"
fun pack_bool b = ThyDataSexp.Bool b
fun unpack_bool (ThyDataSexp.Bool b) = b
  | unpack_bool _ = raise ERR "unpack_bool" "Not a bool"

(* --- matching --- *)

(* a necessary condition for a match, which is fast to check *)
fun could_match pat tm =
  if is_const pat then is_const tm andalso same_const pat tm
  else if is_comb pat then
    is_comb tm andalso could_match (rator pat) (rator tm)
               andalso could_match (rand pat) (rand tm)
  else true

fun quick_match_term pat tm =
  if could_match pat tm then match_term pat tm
  else raise ERR "quick_match_term" "no match"

(* --- deltas for lists --- *)

(* the elements that have been added to the front of base, if that is how xs
   was constructed *)
fun list_delta base xs = let
  val n = length xs - length base
  in if 0 <= n andalso Portable.pointer_eq (List.drop (xs,n), base)
     then SOME (List.take (xs,n)) else NONE end

fun pack_list_delta f (base,xs) =
  case list_delta base xs of
    SOME ys => pack_pair pack_bool (pack_list f) (true,ys)
  | NONE => pack_pair pack_bool (pack_list f) (false,xs)

fun unpack_list_delta f base t = let
  val (extends_base,ys) = unpack_pair unpack_bool (unpack_list f) t
  in if extends_base then ys @ base else ys end

(* --- lists with an index --- *)

datatype ('key,'a) ilist =
  IList of {key : 'a -> 'key, cmp : 'key * 'key -> order,
            items : 'a list, index : ('key,'a list) Redblackmap.dict};

fun ilist_empty cmp key =
  IList {key = key, cmp = cmp, items = [], index = Redblackmap.mkDict cmp}

fun dict_list d k = case Redblackmap.peek (d,k) of SOME xs => xs | NONE => []

fun index_cons key (x,index) =
  Redblackmap.insert (index, key x, x :: dict_list index (key x))

fun ilist_cons x (IList {key,cmp,items,index}) =
  IList {key = key, cmp = cmp, items = x :: items, index = index_cons key (x,index)}

fun ilist_items (IList {items,...}) = items
fun ilist_find k (IList {index,...}) = dict_list index k

fun ilist_set xs (IList {key,cmp,items,...}) =
  IList {key = key, cmp = cmp, items = xs,
         index = foldr (index_cons key) (Redblackmap.mkDict cmp) xs}

fun pack_ilist_delta f (base,xs) =
  pack_list_delta f (ilist_items base, ilist_items xs)

fun unpack_ilist_delta f (base as IList {key,cmp,items,index}) t = let
  val ys = unpack_list_delta f items t
  in case list_delta items ys of
       SOME new => IList {key = key, cmp = cmp, items = ys,
                          index = foldr (index_cons key) index new}
     | NONE => ilist_set ys base end

(* --- keys --- *)

type name = string * string
val compare_name = pair_compare (String.compare, String.compare)

fun head_const tm = let
  val {Thy,Name,...} = dest_thy_const (repeat rator tm)
  in (Thy,Name) end handle HOL_ERR _ => ("","")

fun head_type ty = let
  val {Thy,Tyop,...} = dest_thy_type ty
  in (Thy,Tyop) end handle HOL_ERR _ => ("","")

(* --- tables --- *)

type entry_id = string * int
val compare_id = pair_compare (String.compare, Int.compare)

(* Entries are ordered by rank: newer entries have a larger rank. An id is
   meaningful in all theories, while a rank only makes sense within a table. *)
datatype 'a table =
  Table of {pattern  : 'a -> term,
            name     : 'a -> string,
            entries  : (int, entry_id * 'a) Redblackmap.dict,   (* rank -> .. *)
            ranks    : (entry_id, int) Redblackmap.dict,
            index    : (name, int list) Redblackmap.dict,       (* decreasing *)
            names    : (string, int list) Redblackmap.dict,     (* decreasing *)
            next     : int,                                     (* next rank *)
            next_id  : int,
            changed  : entry_id HOLset.set,  (* added or updated since start *)
            deleted  : entry_id HOLset.set}; (* deleted since start *)

fun table_empty {pattern,name} =
  Table {pattern = pattern, name = name,
         entries = Redblackmap.mkDict Int.compare,
         ranks   = Redblackmap.mkDict compare_id,
         index   = Redblackmap.mkDict compare_name,
         names   = Redblackmap.mkDict String.compare,
         next = 0, next_id = 0,
         changed = HOLset.empty compare_id, deleted = HOLset.empty compare_id}

fun table_start (Table {pattern,name,entries,ranks,index,names,next,...}) =
  Table {pattern = pattern, name = name, entries = entries, ranks = ranks,
         index = index, names = names, next = next, next_id = 0,
         changed = HOLset.empty compare_id, deleted = HOLset.empty compare_id}

fun rank_insert r [] = [r]
  | rank_insert r (x::xs) = if r < x then x :: rank_insert r xs else r::x::xs

fun add_rank k r d = Redblackmap.insert (d, k, rank_insert r (dict_list d k))
fun delete_rank k r d =
  case List.filter (fn s => s <> r) (dict_list d k) of
    [] => (fst (Redblackmap.remove (d,k)) handle Redblackmap.NotFound => d)
  | rs => Redblackmap.insert (d, k, rs)

fun get_rank id (Table {ranks,...}) =
  Redblackmap.find (ranks,id)
  handle Redblackmap.NotFound => raise ERR "get_rank" "no such entry"

fun table_lookup id (t as Table {entries,...}) =
  snd (Redblackmap.find (entries, get_rank id t))

fun insert_with id r x
      (Table {pattern,name,entries,ranks,index,names,next,next_id,changed,deleted}) = let
  val k = head_const (pattern x)
  in Table {pattern = pattern, name = name,
            entries = Redblackmap.insert (entries, r, (id,x)),
            ranks = Redblackmap.insert (ranks, id, r),
            index = add_rank k r index, names = add_rank (name x) r names,
            next = Int.max (next, r + 1), next_id = next_id,
            changed = HOLset.add (changed,id), deleted = deleted} end

fun table_delete id (t as
      Table {pattern,name,entries,ranks,index,names,next,next_id,changed,deleted}) = let
  val r = get_rank id t
  val x = table_lookup id t
  val k = head_const (pattern x)
  in Table {pattern = pattern, name = name,
            entries = fst (Redblackmap.remove (entries, r)),
            ranks = fst (Redblackmap.remove (ranks, id)),
            index = delete_rank k r index, names = delete_rank (name x) r names,
            next = next, next_id = next_id,
            changed = HOLset.difference (changed, HOLset.singleton compare_id id),
            deleted = HOLset.add (deleted,id)} end

fun table_add x (t as
      Table {pattern,name,entries,ranks,index,names,next,next_id,changed,deleted}) =
  insert_with (current_theory(), next_id) next x
    (Table {pattern = pattern, name = name, entries = entries, ranks = ranks,
            index = index, names = names, next = next, next_id = next_id + 1,
            changed = changed, deleted = deleted})

fun undelete id
      (Table {pattern,name,entries,ranks,index,names,next,next_id,changed,deleted}) =
  Table {pattern = pattern, name = name, entries = entries, ranks = ranks,
         index = index, names = names, next = next, next_id = next_id,
         changed = changed,
         deleted = HOLset.difference (deleted, HOLset.singleton compare_id id)}

(* updates the entry, if it exists, without changing its position; otherwise
   adds it as the newest entry *)
fun put id x (t as Table {ranks,next,...}) =
  case Redblackmap.peek (ranks,id) of
    SOME r => undelete id (insert_with id r x (table_delete id t))
  | NONE => insert_with id next x t

fun table_update id x t = (get_rank id t; put id x t)

fun table_entries (Table {entries,...}) =
  Redblackmap.foldl (fn (_,x,xs) => x::xs) [] entries

fun table_items t = map snd (table_entries t)
fun table_named str (Table {entries,names,...}) =
  map (fn r => Redblackmap.find (entries,r)) (dict_list names str)
fun table_size (Table {entries,...}) = Redblackmap.numItems entries
fun table_changed id (Table {changed,...}) = HOLset.member (changed,id)

fun merge_ranks [] ys = ys
  | merge_ranks xs [] = xs
  | merge_ranks (x::xs) (y::ys) =
      if y < x then x :: merge_ranks xs (y::ys) else y :: merge_ranks (x::xs) ys

fun table_match tm (Table {pattern,entries,index,...}) = let
  val k = head_const tm
  val no_head = ("","")
  val ranks = dict_list index k
  (* patterns without a constant at the head might match anything *)
  val ranks = if k = no_head then ranks else merge_ranks ranks (dict_list index no_head)
  in map (fn r => Redblackmap.find (entries,r)) ranks
     |> filter (fn (_,x) => can (quick_match_term (pattern x)) tm) end

fun table_same_head tm (Table {entries,index,...}) =
  map (fn r => Redblackmap.find (entries,r)) (dict_list index (head_const tm))

fun table_older t id1 id2 = get_rank id1 t < get_rank id2 t

fun pack_table_delta f (Table {entries,ranks,changed,deleted,...}) = let
  val pack_id = pack_pair pack_string pack_int
  val changes = HOLset.listItems changed
    |> map (fn id => Redblackmap.find (ranks,id))
    |> Listsort.sort Int.compare
    |> map (fn r => Redblackmap.find (entries,r))
  (* entries that were both added and deleted here are of no interest *)
  val deleted_ids = HOLset.listItems deleted
    |> filter (fn (thy,_) => thy <> current_theory())
  in pack_pair (pack_list (pack_pair pack_id f)) (pack_list pack_id)
       (changes, deleted_ids) end

fun unpack_table_delta f t data = let
  val unpack_id = unpack_pair unpack_string unpack_int
  val (changes,deleted_ids) =
    unpack_pair (unpack_list (unpack_pair unpack_id f)) (unpack_list unpack_id) data
  fun delete (id,t) = table_delete id t handle HOL_ERR _ => t
  val t = foldl delete t deleted_ids
  in foldl (fn ((id,x),t) => put id x t) t changes end

end
