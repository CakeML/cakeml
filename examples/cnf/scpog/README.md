An SCPOG checker for projected knowledge compilation

[array](array):
Array-based implementation of the SCPOG checker

[scpogScript.sml](scpogScript.sml):
Defines the proof checker for SCPOG

[scpog_cnfScript.sml](scpog_cnfScript.sml):
Defines the syntax and semantics of SCPOG over the CNF semantics of
ccnf, and the projected problem it represents

[scpog_evalScript.sml](scpog_evalScript.sml):
Defines one Boolean evaluation of an SCPOG, from a truth value for each
literal. It is used to show that a circuit implies a clause, and that it is
decomposable.

[scpog_parsingScript.sml](scpog_parsingScript.sml):
Parsing interface for SCPOG files
