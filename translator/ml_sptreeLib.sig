signature ml_sptreeLib =
sig

  (* translates the named sptree functions, and the sptree functions that they
     use, e.g. translate_sptree_funs ["lookup","toAList"]; the translation being
     extended must contain std_prelude

     Warns when a previous translation of a function is shadowed. Functions that
     are used, but not named, are only translated if there is no translation, or
     if the previous translation is of the original, slower definition.

     The translations have no run-time checks for num subtraction, regardless
     of the setting of use_sub_check. *)
  val translate_sptree_funs : string list -> unit

  (* translates all of the supported sptree functions *)
  val translate_sptree : unit -> unit

  (* teach the translator to implement finite maps with :num (add_num_fmap) or
     :int (add_int_fmap) as the key type using sptrees. The supported operations
     are FEMPTY, FLOOKUP, fmap_update, \\, FUNION, FINTER, mlmap$fdiff_fdom,
     fmap_to_sorted_alist num_cmp or fmap_to_sorted_alist int_cmp, and, for
     key type :num only, fmap_to_spt, which is the identity function. A map
     with key type :int is represented as a pair of sptrees: one for the keys
     that are at least 0, and one for the negated negative keys. Equality tests
     on such maps are supported if the type of the values supports them.

     Existing translations of the sptree functions are used if there are any;
     otherwise the sptree functions that are needed are translated. *)
  val add_num_fmap : unit -> unit
  val add_int_fmap : unit -> unit

  (* translates a constant that is a finite map with key type :num, given its
     definition, |- c = FEMPTY |+ (k1,v1) |+ ... |+ (kn,vn), where the keys are
     numerals. The generated code consists of constructors only, i.e. it does not
     call insert, which is not allowed in top-level values of programs that must
     satisfy no_ptr_eq. Requires that add_num_fmap has been called. *)
  val translate_num_fmap_const : Thm.thm -> unit

end
