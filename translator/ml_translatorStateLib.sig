signature ml_translatorStateLib =
sig

  include Abbrev

  (* Same as match_term, but fast when there is no match. The translator tests
     many terms against many patterns, and most of these tests fail. *)
  val quick_match_term : term -> term ->
                         (term,term) Lib.subst * (hol_type,hol_type) Lib.subst

  (* Packing of what changed compared to a base value. The base value is the
     state the translator had when the translation in the current theory
     started, i.e. what can be recovered from the theories it extends. *)

  (* pack_list_delta f (base,xs): only the elements in front of base are packed,
     if xs was built by adding elements to the front of base; otherwise all
     elements of xs are packed *)
  val pack_list_delta   : ('a -> ThyDataSexp.t) -> 'a list * 'a list -> ThyDataSexp.t
  val unpack_list_delta : (ThyDataSexp.t -> 'a) -> 'a list -> ThyDataSexp.t -> 'a list

  (* Lists that grow at the front, with an index for fast lookup *)

  type ('key,'a) ilist

  val ilist_empty : ('key * 'key -> order) -> ('a -> 'key) -> ('key,'a) ilist
  val ilist_cons  : 'a -> ('key,'a) ilist -> ('key,'a) ilist
  val ilist_items : ('key,'a) ilist -> 'a list                  (* newest first *)
  val ilist_find  : 'key -> ('key,'a) ilist -> 'a list          (* newest first *)
  val ilist_set   : 'a list -> ('key,'a) ilist -> ('key,'a) ilist
  val pack_ilist_delta   : ('a -> ThyDataSexp.t) ->
                           ('key,'a) ilist * ('key,'a) ilist -> ThyDataSexp.t
  val unpack_ilist_delta : (ThyDataSexp.t -> 'a) ->
                           ('key,'a) ilist -> ThyDataSexp.t -> ('key,'a) ilist

  (* Keys for indexing on the outermost constant/type operator. The key ("","")
     is used when there is no such constant/type operator. *)

  type name = string * string                                   (* theory, name *)
  val compare_name : name * name -> order
  val head_const   : term -> name
  val head_type    : hol_type -> name

  (* Tables of entries that describe translated constants

     The entries are ordered: the most recently added entry comes first. Each
     entry has a pattern (a term, usually a constant) and a name. Entries can be
     modified and deleted. Each entry has a globally unique identity, so that
     the changes made by different theories can be combined. *)

  type 'a table
  type entry_id = string * int            (* theory, number within the theory *)

  val table_empty   : {pattern : 'a -> term, name : 'a -> string} -> 'a table
  val table_add     : 'a -> 'a table -> 'a table
  val table_items   : 'a table -> 'a list                       (* newest first *)
  val table_entries : 'a table -> (entry_id * 'a) list          (* newest first *)

  (* all entries with the given name, newest first *)
  val table_named   : string -> 'a table -> (entry_id * 'a) list
  (* all entries with a pattern that matches the given term, newest first *)
  val table_match   : term -> 'a table -> (entry_id * 'a) list

  (* all entries with a pattern that has the same constant at the head as the
     given term, newest first *)
  val table_same_head : term -> 'a table -> (entry_id * 'a) list

  (* is the first argument older than the second *)
  val table_older   : 'a table -> entry_id -> entry_id -> bool

  val table_lookup  : entry_id -> 'a table -> 'a
  val table_update  : entry_id -> 'a -> 'a table -> 'a table
  val table_delete  : entry_id -> 'a table -> 'a table
  val table_size    : 'a table -> int

  (* has the entry been added or updated since the most recent table_start *)
  val table_changed : entry_id -> 'a table -> bool

  (* table_start forgets what has changed; pack_table_delta packs the changes
     that were made after the most recent call to table_start *)
  val table_start        : 'a table -> 'a table
  val pack_table_delta   : ('a -> ThyDataSexp.t) -> 'a table -> ThyDataSexp.t
  val unpack_table_delta : (ThyDataSexp.t -> 'a) -> 'a table -> ThyDataSexp.t -> 'a table

end
