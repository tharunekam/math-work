# Three cubic-span test rows cover every candidate adjacent gap

There are absolute c,η>0 and arbitrarily large n for which three B₃ sets of between n and 3n sites, each in [0,54n³], have the following property. Delete at most ηn sites arbitrarily from each row. For every integer 1≤d<n³−1 at least one remaining row represents d as a+b−c−e on four distinct sites. Each disjoint adjacent pair of new sites of gap d therefore fails to extend at least one of the rows. The same three rows handle all d and all deletions.

In a single cubic Bose row of q sites, independently lifting every site by 0 or the full period v=q³−1 gives a stronger quantitative conclusion on each generic displacement: for all 1≤d<v outside the scalar and singleton classes, there are ≥ηq vertex-disjoint four-distinct-site witnesses, with a common absolute η>0. The q²+q bound on exceptional classes is uniform across the entire period.

## Many simultaneous witnesses

Use the nonscalar, nonsingleton field argument in [BoseFourDifferenceIntervals.md](BoseFourDifferenceIntervals.md). It applies to any affine chart t+Fq in the degree-three field with t outside Fq; the logarithm base may be any fixed multiplicative generator g, independently of t. Degree-three independence uses 1,t,t². The d-th field target is always u=g^d. There are ≥q/8 witnesses, each distinct site occurs in at most two witness rows, and all four sites in each row are distinct. Greedy selection leaves ≥q/40 pairwise disjoint witnesses. Retain or add v to each least nonnegative log site independently. For any 1≤d<v its unshifted integer witness value e satisfies e≡d mod v and −2v<e<2v; hence (d−e)/v∈{−2,−1,0,1,2}. At least one of 16 independent lift patterns realizes d.

The resulting number of successes dominates a binomial law with mean q/640, after harmless rounding of the matching size. A lower-tail Chernoff bound and union bound over <q³ discrepancies produce a single lift with ≥q/2000 vertex-disjoint successful witnesses at every generic d for all sufficiently large q. Taking for instance η=1/5000 leaves at least one on deletion of ηq arbitrary sites. Every vertex lies in [0,2v), so the physical diameter is cubic.

## Two charts for all nonscalars

For fixed nonscalar u the exceptional singleton condition is equivalent to
```
t ∈ span_Fq(1,1/(u−1)) minus Fq.
```
Indeed u=(t+a)/(t+b) rearranges to t=(a−b)/(u−1)−b, and every nonscalar member of that plane has a representation with a≠b. There are q+1 two-dimensional ground-field subspaces through 1. The element u is exceptional for exactly one such plane. Choose two different planes, for instance representatives t=g and t=g². Then 1,t,t' are independent, and every nonscalar d is generic on at least one chart. Both charts have independent physical lifts as above.

## A third chart for the scalar gaps

Take q=3^r and q'=3q so both are odd prime powers of comparable size. Put R=q²+q+1 and R'=q'²+q'+1. The common divisor of R and R' divides the fixed resultant (3−1)²(3²+3+1)=52. To see it directly, modulo R one has R'≡−2(3q+4), while (3q+4)(3(−q−1)+4)≡13. Thus lcm(R,R')≥ RR'/52 > q³ for all large q. Every d∈[1,q³−2] scalar for the first field is therefore nonscalar in the second. There are at most q−1 such d. For each, at most one of the q'+1 possible planes of the second field is exceptional; select a plane absent from their union, and choose its Bose chart. The third physical row simultaneously represents all these d, remains B₃, and has diameter <2(q')³=54q³. The first two rows use q sites each; the last uses 3q. Deleting up to ηq sites preserves all required disjoint representations.
