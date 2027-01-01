A few other examples of HOL functions that can be translated into CakeML.

[auxiliary](auxiliary):
This directory contains definitions used for miscellaneous translator
examples used in the original ICFP paper about the translator.

[example_91Script.sml](example_91Script.sml):
This is a simple example of applying the translator to
the 91 function.

[example_aesScript.sml](example_aesScript.sml):
This is a simple example of applying the translator to AES.

[example_balanced_bstScript.sml](example_balanced_bstScript.sml):
This is a simple example of applying the translator to
a balanced binary tree from HOL.

[example_copying_gcScript.sml](example_copying_gcScript.sml):
This is a simple example of applying the translator to an
algorithm-level model of a copying garbage collector.

[example_fmapProgScript.sml](example_fmapProgScript.sml):
This is a simple example of applying the translator to functions over
finite maps. Finite maps are compiled to CakeML's balanced-tree Map
module by registering a total order for each key type with
MapProgLib.add_fmap_for_cmp. The exceptions are the key types :num and
:int, for which finite maps are compiled to sptrees using ml_sptreeLib.

[example_parser_genScript.sml](example_parser_genScript.sml):
This is a simple example of applying the translator to a
parser generator.

[example_primality_testScript.sml](example_primality_testScript.sml):
This is a simple example of applying the translator to an
efficient primality tester formalised by Joe Hurd.

[example_qsortScript.sml](example_qsortScript.sml):
This is a simple example of applying the translator to a
functional version of quick sort.

[example_rc6Script.sml](example_rc6Script.sml):
This is a simple example of applying the translator to the RC6
block cipher.

[example_regexp_matcherScript.sml](example_regexp_matcherScript.sml):
This is a simple example of applying the translator to a
matcher for regular expressions.

[example_teaScript.sml](example_teaScript.sml):
This is a simple example of applying the translator to the
TEA block cipher.
