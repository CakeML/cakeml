A d-DNNF checker for certified model counting

[array](array):
Array-based implementation of the d-DNNF checker cake_ddnnf

[ddnnfScript.sml](ddnnfScript.sml):
Syntax and semantics of d-DNNF circuits, counting their models node by node,
and circuits with hidden variables

[ddnnf_checkScript.sml](ddnnf_checkScript.sml):
Checks a circuit against a CNF in one pass over its nodes: every node gets
a row of bits, for the variables below it and the clauses it implies, and a
count of its models. Defines the clauses of a proof that a circuit has every
model of a CNF, and decodes the steps of such a proof.

[ddnnf_parsingScript.sml](ddnnf_parsingScript.sml):
Parsing of circuit files in the BDNNF format, version 2: what a file means
as a d-DNNF circuit, and reading it one node at a time
