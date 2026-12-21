An example of how to use the CakeML translator in theories that can be built
in parallel. A first theory translates all types. Other theories then use the
translator's strict abstract mode, which does not update the CakeML program. A
final theory combines these translations into one concrete CakeML program.

[parBothProgScript.sml](parBothProgScript.sml):
An abstract translation that extends two independent abstract translations.

[parExprProgScript.sml](parExprProgScript.sml):
Abstract translation of functions over expressions. This theory can be built
in parallel with parTreeProg.

[parMergedProgScript.sml](parMergedProgScript.sml):
Turns the abstract translations in this directory into one CakeML program.

[parTreeProgScript.sml](parTreeProgScript.sml):
Abstract translation of functions over trees. This theory can be built in
parallel with parExprProg.

[parTypesProgScript.sml](parTypesProgScript.sml):
The translations in this directory all extend this theory, which translates
the types that they use.
