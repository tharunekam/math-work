# Single-file kernel submission candidate

The file in `proofs/` contains the complete original reachability target, its semantic-to-Boolean reduction, a total decision-trace interpreter, a verified resolution rule, and the finite-case proof. It imports only the registered parent. It uses ordinary kernel reduction. The single source is 443,164 UTF-8 bytes and its SHA-256 is `60c3d6b92c55305ba7f66f5547bab545713ceaa5c91237538bbd3af74b613538`.

The compact interpreter reconstructs a resolution proof from 151,511 signed branch decisions. Across all 990 cases an independent implementation reconstructed and checked 118,405 resolution rows using 5,352,940 parent references. Direct first-UIP conflict explanation required no added literals. The alternate unconditional certificate proves the empty clause from the same original rows using no case assumptions.

The authenticated native environment must compile the file and inspect the axioms of `OMA.solution`. The accompanying receipt records the independent calculations and leaves the native verdict open pending that check.
