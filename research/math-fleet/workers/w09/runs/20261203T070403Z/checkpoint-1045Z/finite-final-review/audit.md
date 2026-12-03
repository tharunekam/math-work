# Independent review of the finite signed-grid certificates, n = 40 through 228

**Finding.** The finite certificates establish the local top-group comparison for every middle-density q=0 case with 40≤n≤228 and 2≤g≤39. Their use of opposite interval endpoints for the two hypergeometric distributions is valid. I found no missing endpoint, truncated-support error, or sign reversal. The claims for q=1, dense q=0 components, top groups g≥40, and dimensions outside 40,…,228 rely on the corresponding separate results. This audit concerns the finite piece of the mathematical proof.

## Parameter coverage

Let k=n−s so the rounded singleton subset size is b=2k−2. Folding the full doubled subset into the empty one leaves 1≤k≤n. The q=0 condition is exactly 0≤2k−2<n, hence n≥2k−1. The generic dense-case theorem includes equality in 34(s−1)≥31(n−1). Its finite complement is therefore 3n≤34k+2. Intersecting these with 40≤n≤228 gives the precise lower and upper endpoints used by the generator. The largest possible k is 114, and all group sizes 2,…,39 are available since n≥40.

I independently enumerated all triples directly in n,s,g using the original tests, then removed the triples listed by each box. Every removal succeeded and the set was empty at the end, checking coverage and uniqueness simultaneously.

## Reference distributions

For the doubled-subset count U, the hypergeometric adjacent mass ratio, at adjacent positive masses, is

    (g−u)/(u+1) · (n−k−u)/(k−g+u+1).

The ratio increases with n. Its lower support endpoint max(0,g−k) is independent of n. Its upper endpoint min(g,n−k) is already g on every nonsingleton box, because n_lo−k≥g. Thus the actual law on that range divided by the law at n_lo is nonnegative and increasing. When the upper condition could fail, the generator checks a single n.

For the singleton-subset count V, the adjacent mass ratio is

    (g−v)/(v+1) · (b−v)/(n−b−g+v+1).

It decreases with n, and the upper support endpoint min(g,b) is fixed. The support at n_hi begins at the smallest lower endpoint of any n in the box. Hence the actual law divided by the law at n_hi is increasing on their overlapping support; any initial actual zeros preserve that property. At singleton boxes both reference marginals are exact. Since U and V arise from independent subsets, the joint actual-to-reference ratio on the reference rectangle is nonnegative and increasing in both variables. A signed reference measure with nonnegative mass on every upper set then has the same property after multiplying by this ratio. This follows by writing a nonnegative increasing test function, including a product with an upper-set indicator, as a nonnegative sum of upper-set indicators.

## Densities and sign

Let L=2u+v and X~Bin(L,1/g). Conditional on u,v the predecessor count C=2I+J has independent Bernoulli probabilities u/g and v/g. The direct test is binom(L,d)(1−1/g)^d−E binom(L−C,d). At d=0,1 it is zero by equal mean; at d>3g it is zero by degree. Its code numerator has the positive common scale g^(d+2) on the full rectangle. Pointwise nonnegative densities outside the tested list need no signed cancellation.

The two short tests are E(j−X)₊−E(j−C)₊ at j=1,2, with common scale g^(3g+2). For conditional C, the put numerators over g² are (g−u)(g−v) and (g−u)(2g−v). For conditional X the first put is P(X=0), and the second is 2P(X=0)+P(X=1). For j≥3 the difference is nonnegative because C≤3 and the means agree. The hinge expansion of binom(L−C,d) weights the j-th put by binom(L−j−1,d−2), a nonnegative increasing function of L when extended by zero. This verifies the implication from the two signed tests to the direct test after multiplication by the local increasing exterior coefficients.

## Independent integer computation

The verifier in `verify.py` imports no producer code. It uses hypergeometric weights binom(K,i)binom(n−K,g−i), which normalize to the same distribution as the generator's binom(g,i)binom(n−g,K−i). It computes the binomial put expectation from its defining finite sum. For each box it evaluates every density for the recorded method, including direct degrees that might vanish only on the restricted support. For an independent calculation of the desired minimum, it sweeps columns, maximizes the mass of a lower set using nonincreasing chosen prefix heights, and subtracts this maximum from the total signed mass. The complement relation gives exactly the minimum upper-set mass. Every resulting minimum was zero, consistent with inclusion of the empty upper set.

| g | Boxes | Two hinges | All gap degrees | Distinct triples |
| --- | ---: | ---: | ---: | ---: |
| 2–15 | 1,615 | 567 | 1,048 | 148,190 |
| 16–39 | 5,346 | 3,858 | 1,488 | 254,040 |
| Total | 6,961 | 4,425 | 2,536 | 402,230 |

Producer source SHA-256 is c7a04ad23c00a3b56e39bc5e129a89b2803ed19d11aa15c8b7bf25aceb9dea87. The box files have SHA-256 4b055c138c90a5a46a108bf44062533fe03802b4ba25510954d23af5b50fc108 and 8307fa486aaf2f591710e4ac18912774a3f9309d0f2b49fff9ee56b85272b4f3. All three match the receipts. The two independent results are saved as `result-2-15.json` and `result-16-39.json`. This is exact Python integer arithmetic and mathematical review, not full-root Lean verification.
