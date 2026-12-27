signature ml_env_tableLib =
sig

  include Abbrev

  (* Tables for partial functions from string literals (mlstrings) to option
     types. Each table is a theorem stating that the function is represented
     by a sorted association list. Adding an entry to a table and looking up
     an entry take logarithmic time. *)

  type env_tables

  val new_tables : unit -> env_tables

  (* Adds a table for f, given a theorem |- f = rhs, where rhs is one of:
       - ALOOKUP [(k1,x1); ...]
       - a function that already has a table
       - option_choice_f of two such functions *)
  val add_table : env_tables -> thm -> unit

  (* Evaluates f k to SOME x or NONE, for any f that has a table *)
  val table_lookup_conv : env_tables -> conv

end
