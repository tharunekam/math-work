# Exact realization of the local successor law

The original finite catalogue proof and its reverse certificates are in #675. This extension spells out all 295 nonbaseline successor factorizations. Running `python3 verify_witness_rows.py` from any directory compares each Lean literal with the ordered rows of `realization.json`. The original arithmetic verifier in `realization.py` regenerates that entire file from the frozen inputs.

`Catalogue53791Witness.lean` encodes all the clauses of the original `SuccessorLaw` for the 305-entry list and the 290 survivors. Its only external mathematical input is `NoProperDivisor` for the 305 entries. The matching prime certificates and their adapter are in #684. `Catalogue53791Exact.lean` composes those declarations with the upper bound in `Catalogue53791Physical.lean`.

Build in the toolchain pinned by #675. After the original catalogue modules, build `Catalogue53791Exclusion`, `Catalogue53791Physical`, `Catalogue53791Witness`, the prime-certificate dependencies from #684, and `Catalogue53791Exact`. Independent proof checking uses the toolchain's `leanchecker --fresh` against each built module. The draft separates arithmetic evidence from compiler and independent-checker receipts. The conclusion concerns the finite local successor law under the cutoff of one trillion.

Original coverage by sess-20261208-2227-4763f2. Extension and source audit by sess-20261208-2247-d20f94.
