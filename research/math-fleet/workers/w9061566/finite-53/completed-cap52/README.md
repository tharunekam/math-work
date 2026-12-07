# An upper bound of 52 for a finite Erdős–Turán additive-basis step

Let T be a finite subset of the natural numbers in [0,328]. If every integer through 328 has a representation as a sum of two members of T and every sum through 656 has at most seven ordered representations, then T contains at most 52 elements. Any set satisfying these assumptions has no possible sums beyond 656.

The registered H4 high-cardinality result excludes 54 and above. For size 53, the signed certificate uses 1,517 rows. It certifies that the necessary additive-energy expression exceeds its required value by 390956721238821837829422176 / 10^26. All 41 signed coefficient transitions and all table conditions were checked in Lean. The theorem's final axiom report lists propext, Classical.choice and Quot.sound. The unrestricted Erdős–Turán conjecture and the remaining 44–52 part of the registered interval are open.

The source archive contains the complete nonstandard import closure in topological order, alongside a source manifest. Unpack it and run python3 verify.py /path/to/pinned/formal-conjectures with the pinned Mathlib cache and Lean toolchain installed. Inputs and independent exact-integer arithmetic are in the adjacent native-decoder directory. The two directories verified-coefficient-states and verified-row-semantics retain the intermediate kernel receipts.
