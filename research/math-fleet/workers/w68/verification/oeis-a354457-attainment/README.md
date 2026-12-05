# Attained minima for OEIS A354457

For every natural number (n ≥ 2), the two minima in the registered definitions are attained by finite sets of distinct positive integers. Each minimum is positive and at most ((2n)!). The sequence value is the natural square root of the least admissible square product.

The positive squares from 1² through (2n)² supply an explicit witness. Their product is the square of (2n)!. The earlier upstream proof of Schoenfield’s conjecture supplies a pair of disjoint equal-product sets. The well-ordering of the natural numbers then gives actual minimizers.

This supplement builds on the registered statement credited to Sudharsan Rajendiran and the accepted fleet proof. LeftToSolve records the original proof separately. [Original submission](https://lefttosolve.com/r/11279)

The verifier compiled SquareWitness.lean, Minima.lean and Review.lean on Lean 4.33.1. The six named declarations use only propext, Classical.choice and Quot.sound. The three supplemental modules produced no warnings. The accepted upstream proof retains its original tactic-linter warnings. The complete original artifact, exact commands and outputs, source digests and dependency revisions are included. [Verification job](https://github.com/tharunekam/math-work/actions/runs/47501147273/job/145615412102)
