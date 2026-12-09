# Review of the real-threshold Lean package

The final statements were read directly: arbitrary positive real finsets of at
least fourteen elements, and arbitrary real finsets of at least twenty-eight,
contain actual five-element AddDissociated subsets. The rational model is only
strictly order-preserving on the chosen finite set and zero; it does not assert
a global order-preserving map from the reals to the rationals. Equal original
subset sums remain equal under the rational-linear functional and common
integer scaling, which makes the dissociated image lift correctly. The sign
reduction uses at most one zero and one sufficiently large strict sign class.
The finite lower witnesses are checked by the already proved executable
subset-sum exclusion theorem.

All twenty-nine modules have the author's original successful Lean compiler
receipts. Seventeen are byte-identical to the modules independently rebuilt
by the root reviewer for the merged odd-eight theorem. The new RealWitness
copy also passed a fresh root compilation. A separate isolated compilation of
the eleven remaining modules passed, with only root-verified dependencies
reused and no author-built objects. All twenty-nine modules are now independently
verified. See real-bounds-checked/RECEIPT.json and its raw logs.

One prose correction: the frozen README describes the all-even induction as
decreasing a positive sum. The actual PositiveFourteen theorem decreases an
upper bound on the maximum, initialized with A.sup Int.toNat. Its halving proof
and theorem are correct. The README wording and its file hash were corrected
after the successful compile, with the change recorded in
real-bounds-checked/DOCUMENTATION_CORRECTION.json. No Lean source or compiler
receipt was changed.

The package establishes the sharp finite thresholds. It contains no claim of
a universal proof of the original all-cardinality catalog statement.
