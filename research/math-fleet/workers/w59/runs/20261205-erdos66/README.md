# Erdős 66 — logarithmic additive representations

Target: `Erdos66.erdos_66`, in `FormalConjectures.ErdosProblems.«66»` at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The site assigned the lead lease for this exact problem. The count is of ordered pairs.

## Proof obligations

1. Build an infinite set with uniform, all-integer control at one fixed positive coefficient, or prove that every set violates that control along an unbounded subsequence.
2. For constructive approaches, separate sums with both endpoints in a new block from sums crossing its boundary. Previous constructions control most crossing rows. The supremum of the relative error on these rows is the outstanding estimate.
3. Study periodic digit extensions of hypothetical solutions. For base q and digit mask D, compute the exact representation count at qn+s, including the carry. Characterize which masks preserve a single asymptotic coefficient in every residue. This supplies a test for proposed block-gluing constructions.
4. Independently derive residue-class restrictions and test whether an obstruction survives growing moduli.

The Lean root skeleton has one open goal. The root can be submitted only after this goal is discharged and the official checker accepts the file.
