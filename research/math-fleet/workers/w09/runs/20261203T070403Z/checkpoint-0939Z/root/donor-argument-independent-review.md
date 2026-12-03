# Independent review of the common-shift donor proof

Reviewed 2026-12-03 08:48 UTC by root, independently of the author.

The two RHS classes have the claimed minimum exponent a=2h+t(2n-2),
with n-1-h upper exponents 2n+2h-2t and h upper exponents 2h-2t.
The apparently negative low value at h=0,t=1 never occurs. At h=n-1,
only the low value occurs, as handled by the script.

For each symmetric nonnegative donor A of degree D and mass M, extracting
the common shift of degree a has total mass M*choose(D,a). If every resulting
shape majorizes beta, coefficientwise ordered Muirhead gives the asserted
polynomial comparison. A second common shift preserves the upper cumulative
cone by changing only its first gap. The double-shift coefficient identity
has factor choose(d,a), so the budget cost in the note is correct. The same
L[d] may appear in different comparisons because only scalar fractions of it
are allocated, and the summed fractions are at most one.

For the support donor, every derivative shape has degree D-a and support at
most g=floor((D-a)/beta_max), capped at n-1. Its top j partial sums dominate
beta for j<=g by averaging, and for j>=g by total mass. The cap case is
consistent because the maximum is at least the average. The fixed-support
mass lower bound (g/n)^(2n-2) is valid even though A includes all supports.

The analytic bound g>=n^2/(n+h)-3 follows from
D-a>=2(n-1)^2-2h and beta_max<=2(n+h), with one extra unit for rounding.
For n>=24, the logarithmic bound gives M^(-1)<=exp(2h+16).
The two t classes contribute the factor 2 that cancels one power of two,
so the total cost is bounded by exp(16)*((1+exp(2)/9)/2)^(n-1).
Using exp(1)<=11/4, this is <=exp(16)*(15/16)^(n-1)<=1 at n>=257.
The monotonicity in d is valid termwise for the exact budget.

The exact arithmetic certificate for dimensions5..256 was reproduced, and
occupancy masses in dimensions3..20 were independently checked by the
inclusion-exclusion formula for onto maps. See the separate JSON receipt.
The sufficient budget fails for n3,n4; those dimensions depend on the
existing exhaustive adjacent-quotient receipts for n3,n4 in
`structural/fullchain-small-exhaustive.json`, together with the exact
all-coordinate contraction induction in `FULL_CHAIN_REDUCTION.md`. Those
receipts cover all 66 and 2300 degree-D-minus-two positions, respectively.

No defect was found. The result covers every monomial whose y0 exponent is
at most floor(D/3). It does not cover all monomials, does not supply a uniform
full-root proof, and has not been formalized in Lean.
