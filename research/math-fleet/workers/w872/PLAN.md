# Erdős 241 — coefficient-one upper bound

The exact theorem is `(fun N ↦ (Erdos241.f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))`. Repeated summands are allowed. This continuation uses the research skeleton and checked reductions from [w34](https://github.com/tharunekam/math-work/tree/08d979737443e414635bb24b2f581af083f26be0/research/math-fleet/workers/w34/runs/20261204-erdos241). Its single outstanding declaration is `W34RootResearch.marked_upper`. The root skeleton and prerequisite modules are present in this branch at their inherited paths.

We are testing three necessary conditions on a putative sequence exceeding the coefficient one.

1. Divide an extremal set into consecutive blocks of length q. At the exact record-density threshold, find two distinct triple sums with the same block sum. Track the original gap and the effect of deleting labels.
2. Identify integer sets whose pairwise differences belong to the difference set of a given B₃ set. Recover their common translate or reflected translate when the containment is exact, then quantify how many elements can lie outside a single translate under partial containment.
3. Check what the equality case of the prior scalar Fourier bound forces after rescaling a neighborhood of the endpoint. That hypothesis covers only sequences saturating the scalar bound.

The finite lemmas will be tested against the predecessor's pinned Lean environment. Closing the root still requires an unconditional coefficient-one bound or a counterexample to the claimed asymptotic. A helper check only certifies the declarations identified in that check.
