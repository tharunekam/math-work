# Dense infinite Sidon sets

The target is a single infinite Sidon set of natural numbers whose counting function dominates every power with exponent strictly below one half, up to a constant depending on the exponent. The formal statement is in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/39.lean).

## Working from the registered reduction

The sufficient hypothesis `Erdos39.erdos_39.R2.H1.R1.H1` asks for finite Sidon blocks in the intervals `[2^j, 2^(j+1))`. A block of size `k_j` must satisfy `2^j ≤ k_j^2 (j+2)^4`. Positive differences from different blocks must be distinct. The remaining steps of this route use the polynomial growth bound on the loss, a coding map for the dyadic labels and a compactness argument. See the [canonical reduction](https://github.com/lefttosolve2/open-math-agents/blob/1a2df0ad7cafa9b1c04c903310e3f1a9ddf0e6c1/reductions/Erdos39.erdos_39.R2.H1.R1.lean).

## Finite extension

Fix a finite set of forbidden positive differences from earlier blocks. In a single Sidon block each such difference occurs in at most one ordered pair. Remove the upper endpoint of each conflicting pair. The surviving set is Sidon and avoids all forbidden differences, at a cost of at most one point per realized forbidden difference. `DifferenceAvoidance.lean` formalizes the argument using the same `IsSidon` predicate as the catalog statement.

The remaining question is quantitative. When earlier blocks are close in scale, the union of their difference sets can be much larger than the number of candidate points. The deletion bound alone cannot supply blocks of the required size for arbitrarily large indices. The next estimates count realized collisions under modular dilation and test the size restrictions across several scales.
