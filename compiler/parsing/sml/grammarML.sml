(*
  SML version of definitions from grammarTheory, which is in HOL's
  examples/formal-languages/context-free.
*)
structure grammarML =
struct

open hol_preludeML locationML

type 'a inf = ('a,int) sum

datatype ('a,'b) symbol = TOK of 'a | NT of 'b inf

datatype ('a,'b,'locs) parsetree =
    Lf of ('a,'b) symbol * 'locs
  | Nd of ('b inf * 'locs) * ('a,'b,'locs) parsetree list

fun ptree_loc (Lf (_,l)) = l
  | ptree_loc (Nd ((_,l),_)) = l

fun ptree_list_loc l = merge_list_locs (map ptree_loc l)

end
