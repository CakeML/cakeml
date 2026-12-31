signature MapProgLib =
sig

    include Abbrev

    (* teaches the translator to implement finite maps using the ordering cmp from
       the given theorem, which must be of the form TotOrd cmp. The supported
       operations are FEMPTY, FLOOKUP, fmap_update, \\, FUNION,
       mlmap$fdiff_fdom and fmap_to_sorted_alist cmp.

       fails for key types :num and :int: for those, use add_num_fmap and
       add_int_fmap from ml_sptreeLib *)
    val add_fmap_for_cmp : thm -> unit

end