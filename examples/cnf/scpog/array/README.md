Array-based implementation of the SCPOG checker

[compilation](compilation):
The SCPOG proof checker, compiled.

[scpog_arrayFullProgScript.sml](scpog_arrayFullProgScript.sml):
This builds the cake_scpog proof checker

[scpog_arrayProgScript.sml](scpog_arrayProgScript.sml):
This refines scpog_list to use arrays

[scpog_listScript.sml](scpog_listScript.sml):
This refines the SCPOG checker to a list-based implementation over the
shared clause array, with a parallel array of structural tags.

[scpog_sweepScript.sml](scpog_sweepScript.sml):
Computes eval_scp and overlap_scp for a list of clauses, 30 clauses at a
time, in one pass over the circuit for each batch. The state is a list with
one number per node, whose bits belong to the clauses of the batch.
