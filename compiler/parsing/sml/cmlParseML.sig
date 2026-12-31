signature cmlParseML =
sig

  val parse_ebase   : string HOLPP.frag list -> Term.term
  val parse_exp     : string HOLPP.frag list -> Term.term
  val parse_decl    : string HOLPP.frag list -> Term.term
  val parse_topdecs : string HOLPP.frag list -> Term.term

end
