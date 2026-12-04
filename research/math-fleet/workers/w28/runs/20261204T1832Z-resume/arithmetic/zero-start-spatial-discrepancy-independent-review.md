# Independent review of the zero-start spatial discrepancy

**Verdict: PASS AS WRITTEN.** Reviewed Git blob 159ef80c37810c1cf189768f3207526f6e069dc0 in tharunekam/math-work, “The signed discrepancy on a band of genuine first crossings.” This receipt reviews the original text without alteration. The result concerns the ordinary Euler totient law. It gives no resolution of the global finite-positive-derivative question.

## Finite identity and endpoint conventions

Each nonempty prefix pattern through Q has one largest selected prime q and therefore one final edge v→u. If x−h<u<x and q≤Q≤x/h, then x−h≥x(1−1/q) and v=u/(1−1/q)>x. This includes Q=x/h and exact prime thresholds. Conversely, any edge counted on the left of (1) yields exactly one such finite pattern by leaving the later primes through Q unselected. An earlier crossing could not pass another selected prime p≤Q while staying in the open final window, since a value ≤x would move to ≤x−h. The empty pattern is outside the window because x<1. The probability of the finite pattern is M(Q)/φ(m), proving (1) with both final endpoints open.

For the spatial calculation the crossing set is u<x≤v. The upper endpoint of the overshoot condition is strictly u+h. Singletons in the spatial integration are null, regardless of whether u+h=v. For f supported away from zero, edges with v below the support contribute zero and have zero Taylor main term. For every other v and all sufficiently large q with hq small, u is bounded away from zero, hq/x<1 throughout the edge, and u+h<v. Here the two exact integrated terms divided by h are q∫_u^v f(t)/t dt and h^{-1}∫_u^{u+h}f(t)dt.

## Coefficient and limiting prefix measure

With s=1−t/v the first term is f(v)+(f(v)−vf′(v))/(2q)+O_f(q^{-2}). The second term is f(v)−vf′(v)/q+O_f(q^{-2}+h). Extending f by zero gives a uniform Taylor bound. In particular the sign and coefficient in (4) are correct. A parent's unnormalized child weight is its pre-q probability divided by qM(q), since qM(q)=(q−1)M(q−). For g(v)=f(v)+vf′(v) this gives
$$
 \int fD_{\{q\}}=\frac{h}{2q^2M(q)}\,\mathbb E[g(R_{q-})]
      +O_f\!\left(\frac{h}{qM(q)}(q^{-2}+h)\right).
$$
The single-prime error after its specified normalization is O_f(q^{-1}+qh). For the band the normalized accumulated Taylor error is O_f(1/Q+Qh log Z) by partial summation. The leading weights satisfy Q∑_{Q<q≤Q′}1/(q²M(q))→e^γ. Since E[g(R_{q−})]→E[g(X)] by bounded convergence, the supremum of the expectation error over q>Q tends to zero. The weighted limit requires no convergence rate. These estimates do not assign a rate to the PNT/Mertens leading equivalent.

## Non-Radon distribution and separate signs

On every nonempty interior interval J, the limit distribution is T=μ−(tμ)′, with the derivative sign fixed by integration by parts. If T were a signed Radon measure on J, (tμ)′ would be a signed Radon measure there. On a relatively compact subinterval take a BV primitive of this measure. Its difference from tμ has zero distributional derivative, and hence is a constant distribution. This would give tμ an absolutely continuous density locally. Pure singularity and positive mass in every open interval contradict this because t>0 on J.

If the integrals of the positive parts of the normalized discrepancies were bounded on J along a subsequence, a nonnegative smooth cutoff equal to one on K, with K compactly contained in J, would bound the negative parts on K. Indeed the integrals of that cutoff against the signed discrepancies converge, while the integrals against the positive parts have a subsequential upper bound. Thus the total variations would be locally bounded on J, making T of order zero there. The same reasoning with signs exchanged excludes bounded subsequences of either part. This proves separate divergence in (5) for real cutoffs and for each admissible single-prime sequence.

## Fixed centres and quantifiers

Fix the scale sequence before taking the residual set. Each individual discrepancy is a finite sum of piecewise continuous functions. Removing its finitely many breakpoints leaves open strict-level sets. In any relatively compact open J, eventual divergence of the integral of the positive part forces a positive-measure set on which the normalized value exceeds each fixed positive threshold. An analogous statement holds below its negative. Thus for either sign and each threshold and starting index, the tail union of the corresponding open level sets is dense in (0,1). One may also restrict each open level set to x>h_j, since this is eventually true on every compact J. Intersect over integer thresholds, both signs, and tail indices, and remove the rationals. The resulting residual set has both asserted infinite limits along the originally prescribed sequence. The proof makes no claim that a single residual set works simultaneously for all uncountably many sequences.

The sign oscillations are established at the normalization h/Q. They give no lower bound for the absolute discrepancy at normalization h log Z at any specified candidate point.
