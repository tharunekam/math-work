# Fixed-weight first-passage counts on any finite Rule 30 ring

Put n≥1 and 1≤k≤n. Among length-n labeled periodic initial states with exactly b black sites, count those whose fixed origin remains white at times 0,…,k−1. This gives an exact polynomial in an arbitrary Bernoulli starting density as well as the count on each fixed Hamming-weight slice. The underlying white-fiber theorem is David Condrey's spatial template, and the complete unweighted all-row formula is kernel-verified in RingSpectrum.lean.

Put J=n/2 for even n and J=2⌊(n+1)/4⌋+1 for odd n. Write B(d,k)=[d<k]+⌊k/2⌋−⌊min(k,d+1)/2⌋. This counts the black template entries at western depths 0≤i<k: depth d and each subsequent odd i. Use a binomial coefficient of zero for a lower index outside 0,…,m. The exact count at weight b is

```
[b=0] + sum_{d=1}^{n-k} binom(n-d-k, b-1-B(d,k))
       + [k>J] [b=B(D,k)].
```

The symbol D in the last term is used only when k>J. Let o be the largest odd integer below k. Put l=n/2 if n is even and o≤n/2, and l=o otherwise. Then D=n−l. When the eastern and western prescriptions do not overlap, the eastern block contributes one black, the western block contributes B(d,k), and the n−d−k unprescribed sites can be filled freely. On overlap there is one legal eastern distance D if and only if k>J. Its unique full word has no black site outside the western prefix because the wrapped eastern tail beyond k is strictly past the eastern first black in western coordinates. Its full population is therefore B(D,k). The separate b=0 term is the all-white ring. Summing these coefficients against p^b(1−p)^(n−b) gives the exact probability for independent black probability p, including both endpoints. The independent circular evolution in ring_biased.py checks every weight for all 262,142 labeled seeds of sizes 1 through 17 and all 153 size/horizon pairs.

For a single initial black site, the associated first-hit times of all marked spatial sites also admit a geometric description. Away from the unique antipode on an even ring, the first black appears at the circular distance to the seed. The nearer periodic copy is the only seed in the first-arrival light cone. At the antipode of n=2d, its predicted western word has a black at depth d, followed by a black at the first odd depth greater than d. The actual western word has its next black at depth 3d. Thus for even d the antipode first turns black at d+1; for odd d≥3 it first turns black at d+2. At d=1 the checkerboard is fixed and the antipode remains white. This describes first arrival across spatial sites. The proportion of all subsequent black observations at the original seed is the open prize target.

The weighted formula and single-seed antipode classification in this note are written deductions. Only the native statements listed in the separate receipts are presently kernel-verified.
