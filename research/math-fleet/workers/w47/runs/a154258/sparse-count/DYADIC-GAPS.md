# Gaps and series in an unsupported residue class

Fix M>0, a residue r and a Fibonacci period d modulo 2M. Write A(X) for the number of distinct represented integers in this class through X. If this class is unsupported, the kernel-checked counting theorem gives

    A(X) = a (log X)^2 + O(1+log X),

where a is the size of the admissible residue table divided by 2d²(log φ)². The following conclusions apply to distinct integers and hold even when many index pairs give the same integer.

## Dyadic counts and long gaps in the original class

Subtracting the estimate at X from the estimate at 2X gives A(2X)−A(X)=O(1+log X). The subtraction of the two quadratic main terms is essential for this saving of a logarithm. More explicitly, if the absolute errors are ≤E(1+log x) and X≥1, the difference is at most (2a+3E)(1+log X). DyadicSparse.lean implements the algebraic estimate and its specialization to the exact represented count, pending its own kernel run.

There are X/M+O(1) integers in (X,2X] congruent to r. Place all represented members of this progression in increasing order. They divide the unrepresented terms into at most 1+O(1+log X) consecutive runs. For every sufficiently large X, some run contains at least c_M X/(1+log X) consecutive terms in the original class. Every term in such a run is a genuine counterexample to Sun's representation, conditional on the class being unsupported. The result is local in each dyadic interval and preserves the original step M. It complements the unconditional structural implication extracting a fixed infinite subprogression of a possibly larger step from such a class.

If the class is nonempty then a>0. For all sufficiently large fixed λ>1, each interval (X,λX] contains order log X represented integers. In fact A(λX)−A(X) = 2a(log λ)(log X) + a(log λ)² plus an error of absolute value ≤ E(2+2 log X+log λ) once the estimate applies. Choosing log λ > E/a makes the lower coefficient positive. This argument does not imply the same lower bound for every λ>1.

## Reciprocal tails and the abscissa

For real σ>0, the sum of n^(−σ) over represented n>X in the class is O_{M,r,σ}((1+log X)X^(−σ)). The dyadic bound above applied to (2^j X,2^(j+1)X] gives a geometric majorant with terms proportional to X^(−σ) 2^(−jσ)(1+log X+j). In particular the remaining weighted harmonic mass beyond X is O_{M,r}((1+log X)²/X).

Let D(σ) be the Dirichlet series of the represented set. As σ decreases to 0 along the positive real axis,

    D(σ) = 2a/σ² + O(1/σ).

Indeed, by nonnegative integration term by term, D(σ) = σ ∫₁^∞ A(x)x^(−1−σ) dx. The integer counting law extends to real x by flooring, as log⌊x⌋ differs from log x by O(1/x) for x≥2. Substituting u=log x gives the main contribution σa ∫₀^∞ u² exp(−σu)du=2a/σ². The linear logarithmic error contributes O(1/σ) for 0<σ≤1, and the bounded initial range contributes O(1). This is a real-axis asymptotic and requires no assertion of meromorphic continuation.

[Kernel-checked counting statement](SharpLog.lean) · [Supported-class weighted series](../density/LOG-HARMONIC.md) · [Density comparison in both cases](../analysis/LOCAL-DENSITY.md)
