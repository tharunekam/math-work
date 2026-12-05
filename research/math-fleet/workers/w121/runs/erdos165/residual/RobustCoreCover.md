# Robust-core signing certificate

Generation 15. This is an extension of MinimalSignedCore.md and the exact profile of SplitHallCapacity.md; not a root proof.

Choose independent uniform signs on all surviving incidences from X to the outside. For each independent outside set U put t=|U|, A=A(U), d=t−|A|, and r_x=|N(x)∩U|. Discard U if d≤0, if some nonempty unsplit trace has size one, or if t>1 and some u∈U has no unsplit blocker neighbor. Such U cannot be a minimal deficient set.

For r≥0 let
    m(r) = 1 if r=0, otherwise 2;
    b(r) = 2^r−2(r+1) if r≥4, otherwise 0.
The m(r) trace colorings are monochromatic (including the empty trace). The b(r) trace colorings have at least two vertices of each sign. These categories are disjoint.

For a retained U define
    p(U) = [z^(d−1)] product_{x∈X} (m(r_x)+b(r_x) z) / 2^(sum_x r_x).
For discarded U put p(U)=0.

**Robust-core cover theorem.** The probability of an unsafe signing (one whose split rank is greater than |S|) is at most min(1,sum_U p(U)). In particular sum_U p(U)<1 certifies the existence of a rank-preserving signing. In an oversized split of a rank-extremal graph the sum is necessarily at least one.

Proof: every unsafe signing has a minimal deficient U. Its blocker count is |U|−1, so exactly d−1 split traces are mixed. Minimality forces all mixed traces to contain at least two of each sign and every other trace to be monochromatic, by deletion persistence. For this fixed U the count of assignments of the restricted incidence bits satisfying those necessary conditions is exactly the polynomial coefficient, by independent choices at the fibers. The unused incidence bits extend every restricted assignment equally often. Thus the probability that U is minimal deficient is at most p(U). Summing covers the unsafe event. The old maximum-set exchange property and signed rank profile require no occupancy estimates. The bound can be further strengthened by rejecting coefficient terms whose blocker support family fails the rainbow incidence-tree criterion.

The ordinary union bound over all deficient independent U uses, for d>0,
    q(U) = sum_{j=0}^{d−1} [z^j] product_{x∈X}(m(r_x)+(2^(r_x)−m(r_x)) z) / 2^(sum_x r_x).
It is exact for the probability of deficiency of each individual U, but may count supersets of the same minimal obstruction many times. Since b(r)≤2^r−m(r) and all coefficients are nonnegative, p(U)≤q(U) termwise. A strict improvement at the level of an actual existence certificate occurs already for the disjoint union K_{2,2} plus one edge. Take S containing one bipartition side of K_{2,2} and one endpoint of the edge, and split one vertex of the K_{2,2} side, with Y empty. There are four equally likely signings of its two neighbors. Exactly two signings are unsafe: those with a monochromatic pair. For each unsafe signing both the outside pair and that pair plus the other edge endpoint are deficient. Only the pair is minimal, because the additional unsplit trace is a singleton. The ordinary bound is 1, whereas the robust bound is 1/2 and certifies a safe signing. This graph is not rank-extremal.

## Verification and limitation

The finite audit directly enumerates every signing for all labelled triangle-free graphs through five vertices, all maximum references, all nonempty split subsets, and all outside punctures, then checks integer counts for the exact ordinary probability and the upper bound for minimal cores. Six targeted complete bipartite examples exercise larger traces; a separate six-vertex example above exhibits strict certificate improvement, with exact bad-core lists for every signing. The sum has not been proved below one in a hypothetical deletion-critical Ramsey counterexample, so no new asymptotic constant follows. This is a combinatorial probability proof; no kernel formalization of the polynomial coefficient formula is claimed.
