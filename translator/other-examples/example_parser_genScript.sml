(*
  This is a simple example of applying the translator to a
  parser generator.
*)
Theory example_parser_gen
Ancestors
  slr_parser_gen option ml_translator ListProg
Libs
  ml_translatorLib

val _ = translation_extends "ListProg";

val res = cml_trans push_def;
val res = cml_trans pop_def;
val res = cml_trans_pre "take1_pre" take1_def;
val res = cml_trans_pre "take_pre" take_def;
val res = cml_trans isNonTmnlSym_def;
val res = cml_trans sym2Str_def;
val res = cml_trans ruleRhs_def;
val res = cml_trans ruleLhs_def;
val res = cml_trans ptree2Sym_def;
val res = cml_trans_pre "the_pre" THE_DEF;
val res = cml_trans_pre "buildtree_pre" buildTree_def;
val res = cml_trans_pre "addrule_pre" addRule_def;
val res = cml_trans stackSyms_def;
val res = cml_trans findItemInRules_def;
val res = cml_trans itemEqRuleList_def;
val res = cml_trans getState_def;
val res = cml_trans stackSyms_def;
val res = cml_trans exitCond_def;
val res = cml_trans init_def;
val res = cml_trans_pre "doreduce_pre" doReduce_def;
val res = cml_trans_pre "parse_pre" parse_def;
val res = cml_trans_pre "parser_pre" (parser_def |> SIMP_RULE std_ss [mwhile_def]);

