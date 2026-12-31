signature MapProgLib =
sig

    include Abbrev

    (* fails for key types :num and :int: for those, use add_num_fmap and
       add_int_fmap from ml_sptreeLib *)
    val add_fmap_for_cmp : thm -> unit

end