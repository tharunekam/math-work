# Critical-rich scales with near-total lattice dilations have zero logarithmic frequency

Let A be any infinite B₃ set, and let μ_R=R^(−1/3) Σ_(a∈A) δ_(a/R). Fix c>0, an integer d≥2, and a finite set of permitted integer digits Z. Call a physical scale R epsilon-good if A∩[0,R] has at least c R^(1/3) sites and an injection matches all but an epsilon fraction of them to sites in the same interval with
```
|y−d x+R(b+λ z)| ≤ epsilon R
```
for some z∈Z on each edge, with common real parameters b,λ for the scale. One may let b,λ range over any fixed compact parameter set, including λ=0. Then
```
lim_(epsilon↓0) limsup_(V/U→∞, U≥1)
  [1/log(V/U)] ∫_U^V 1_{R epsilon-good} dR/R = 0 .
```
The error is in physical sites; there is no restriction on the number of exact microscopic translations or on which of the near labels individual sources use. By the same argument one may allow different digit lists from any fixed finite catalog. The statement concerns rich scales only and needs no positive lower cubic density hypothesis.

## Compact passage and the absolute-continuity consequence

Suppose epsilon→0 along moving windows of diverging logarithmic width with a positive frequency of good scales. Sample the full windows with dR/R, taking a stationary limiting law of the tangent measures μ_R. This is the unconditioned law, invariant under physical dilation by the negligible logarithmic boundary. The unconditional stationary tangent singularity result of the discrete worker gives μ almost surely singular with respect to Lebesgue measure. The uniform local packing estimate bounds μ_R on each compact set; for a limit, μ(I)≤C|I|^(1/3), so all fixed interval endpoints are continuity points.

Retain the positive-mass sublaw on the good samples, including its compact parameters and its directed edge plan normalized by the prefix cardinality on [0,1]² and colored by the finite Z. One can extract this marked sublaw jointly with the unconditioned law. Its tangent marginal is dominated by the full limiting law, while its restriction to [0,1] has mass at least c. Both marginals of the edge plan are the same probability ν=μ|_[0,1]/μ([0,1]): the original finite plans lose at most epsilon of the uniform prefix sources and destinations. In the limit the plan lies on the union of y=d x−b−λ z. An equivalent proof uses the completed permutations in [HaarMovingDilateRigidity.md](HaarMovingDilateRigidity.md).

The h=3 bounded-convolution argument applies to ν since the finite prefix cardinalities are ≥c R^(1/3). Thus ν is Rajchman. If λ=0, stationarity under one expansive affine map implies a point mass by iteration, contrary to the convolution bound. Otherwise push ν to the circle by x↦(x−b/(d−1))/λ mod 1. Equal edge marginals and integral z imply invariance under multiplication by d, and the Rajchman property forces the circle law to be Haar. This gives absolute continuity of ν on the real interval: the image modulo one of any Lebesgue-null set after the affine coordinate change is still null, by countable decomposition into unit intervals. Thus a positive-mass restriction of the singular tangent would be absolutely continuous. This contradiction proves the limit. In particular the isolated [Frobenius moving peaks](FrobeniusMovingDilatePeaks.md) can realize such laws along a subsequence of one row, but those rich scales cannot persist at positive upper logarithmic Banach frequency.

## An arithmetic test at equality in the number of digits

For prime d, under the exact critical-row limit setup in [HaarMovingDilateRigidity.md](HaarMovingDilateRigidity.md), suppose precisely d commensurable macroscopic translations occur. Normalize by an affine coordinate change so that the set Z of d digit values consists of nonnegative integers with gcd of all differences equal to one. The macroscopic digit process is iid uniform. Its real position has law Σ_(j≥1) Z_j/d^j, and therefore
```
0=ν̂(k)=∏_(j≥1) (1/d) Σ_(z∈Z) exp(2πi k z/d^j)      (k∈Z∖{0}).
```
The tail product cannot vanish since the sum of the tail deviations from one converges. At k=1 there is some j for which the digit mask vanishes at a primitive d^j-th root. Reduce its exponents modulo d^j. For each residue r modulo d^(j−1) the counts at r+t d^(j−1) must all coincide, t=0,…,d−1. This follows by eliminating the last t via the cyclotomic polynomial 1+X^(d^(j−1))+…+X^((d−1)d^(j−1)), then using independence of the first φ(d^j) powers of a primitive root. There are d terms altogether. Hence precisely one r occurs, with all its d lift counts equal to one. Normalization of the gcd forces j=1. The digits must therefore form a complete residue system modulo d. Conversely, for iid digits, being a complete set of residues suffices for Haar projection: for each nonzero k choose j=1+v_d(k). This last converse is about the circle projection, not a realization of all such digit sets as B₃ rows.

