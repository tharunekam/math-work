# Complete-cut probabilities in H2

For `n≥4`, and every fixed set of `h<n` allowable labels, the H2 probability that **all** `r=2n−2` slots fall in this set is at most `(h/n)^r`, the iid probability. For `n≥52` the bound already holds conditional on every subset size `s`. This is a terminal-time coupon avoidance bound, not full path domination.

When the baseline count `q≥1`, all labels occur and the probability is zero. Otherwise `b=r−2s`, and the conditional probability is

    binom(h,s)/binom(n,s) · binom(h,b)/binom(n,b).

If `h<max(s,b)` this vanishes. Otherwise expand the product by excluding one forbidden label at a time. For `h<N≤n` the one-label factor is

    (1−s/N)(1−b/N) ≤ (3−r/N)^2/8.

Indeed, subject to `2s+b=r`, the two nonnegative numbers `2(N−s)` and `N−b` sum to `3N−r`, so their product is at most `(3N−r)^2/4`. To show each factor is at most `(1−1/N)^r`, consider their upper-bound ratio. Its log derivative with respect to real `N` is

    r(r−N−2)/(N(N−1)(3N−r)) ≥ 0

for `r=2n−2`, `n≥4` and `3N>r` (the endpoint with equality has zero ratio). Thus it suffices to check `N=n`, where the numerator upper bound is `(1+2/n)^2/8`. For `n≥52` this is at most `(1+2/52)^2/8<324/2401≤(1−1/n)^{2n−2}`, using the rational estimate in the scalar-base proof. Multiplying the factors yields `(h/n)^r`.

For `4≤n≤51`, `coverage.py` evaluates the unconditional hypergeometric probability as an exact binomial sum for every `1≤h<n`. All comparisons hold. The worst ratio for each dimension is recorded in `coverage-receipt.json`. At `n=3,h=2` the H2 ratio is `135/128`, so that dimension is correctly excluded from the stronger H2 statement; the original problem has a separate dimension-three proof.
