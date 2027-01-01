The compiler configurations that the CNF and pseudo-Boolean proof checkers
share.

[checker_configProofScript.sml](checker_configProofScript.sml):
The compiler configurations of the CNF and pseudo-Boolean proof checkers
satisfy the assumptions of the compiler correctness theorem

[checker_configScript.sml](checker_configScript.sml):
The compiler configurations of the CNF and pseudo-Boolean proof checkers:
the default x64 and arm8 configurations with a heap that is allocated with
malloc and resized at run time, and with clos_conf.max_app raised to 20
