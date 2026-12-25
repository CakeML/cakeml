Array-based implementation of the d-DNNF checker cake_ddnnf

[compilation](compilation):
The d-DNNF checker cake_ddnnf, compiled.

[ddnnf_arrayFullProgScript.sml](ddnnf_arrayFullProgScript.sml):
This builds the cake_ddnnf checker

[ddnnf_arrayProgScript.sml](ddnnf_arrayProgScript.sml):
This refines ddnnf_check to use arrays: checks a circuit file against a CNF
in one pass over its nodes, and a proof that the circuit has every model of
the CNF, with the two files read side by side

[ddnnf_parseProgScript.sml](ddnnf_parseProgScript.sml):
Reads a circuit file one node at a time, and a proof file one step at a
time, from input streams
