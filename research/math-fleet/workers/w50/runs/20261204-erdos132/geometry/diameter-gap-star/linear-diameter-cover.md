# The diameter graph itself needs a linear matching in an unbounded one-rare family

Let A be n distinct planar sites, D the diameter and r the second-largest positive distance. Write E for all diameter endpoints and F⊆E for a vertex cover of the diameter graph of size k. Let f be the number of r-edges internal to F and z the number of sites outside F with *no* r-neighbor anywhere in A. Then the following finite bound holds at every D/r>1:

    m_A(r) + z + f ≤ n + 3k.                                  (1)

For k=2 the public [two-cover note](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/research/erdos_132/two_cover_diameter.md) gives stronger constants in several cases. Formula (1) concerns arbitrary k and explicitly controls the inactive sites. The global result below concerns the original diameter graph, strengthening the scale of the earlier [residual diameter matching](../../diameter-peeling.md).

## Removing the ordinary unit leaves

Normalize r=1. Call x ordinary if x∉E. Fix e∈F, one of its D-mates b, and consider its ordinary unit neighbors T_e. Every x∈T_e is within one of b. On the unit circle about e, this places its direction within angle arccos(D/2)<π/3 of eb when T_e is nonempty (D≤2 then). Thus all of T_e lies in a single arc of width <2π/3. Its members are pairwise at distance ≤1, since they are ordinary. The full arc from the least to the greatest occupied angle has width at most π/3.

If x∈T_e lies strictly between its two extremes a,c, then x is globally unit-pendant with sole unit mate e. Indeed every y∈A other than e has |y−a|,|y−c|≤1 because the extreme sites a,c are ordinary. On the unit circle about e the strict arc inequality now gives |y−x|<1. To see it explicitly, write e as zero. The point x is a positive combination u a+v c with u+v>1; the inequalities |y−a|,|y−c|≤1 give 2y·a,2y·c≥|y|², whence 2y·x>|y|². This includes y equal to either extreme, and only uses y≠0. Its coordinate form is `RingDiameter.unit_or_larger_ring` in [DiameterRingIncidence.lean](DiameterRingIncidence.lean). Pendant sets for different hubs are disjoint.

Let L be their union. The residual set B=A∖(F∪L) has diameter at most one because F covers the D-graph. The z globally inactive sites outside F lie in B; they may be discarded when counting r-edges there. The planar diameter-pair bound therefore gives at most n−k−|L|−z such edges, also valid when the remaining set has diameter below one. Restoring L adds exactly |L| unit edges.

There are at most 2k further unit edges from F to ordinary sites (the two extremes at each hub). Every hub e is an exposed point of A, and at any distance r<D it has at most two neighbors in E by the [diameter-endpoint hull-pin lemma](../../diameter-endpoints.md). In brief, all neighbors lie in a supporting semicircle about e; if three diameter endpoints were at radius r, its middle vertex's D-partner would be strictly farther from one of the two extremes. Counting degree on F gives 2f+m_r(F,E∖F)≤2k. Thus at most 2k−f r-edges that meet F have both endpoints in E. Adding all four contributions proves (1). In particular m_A(r)≥n+1 implies z≤3k−f−1.

## The uncovered sites and shortest edges

Assume A has exactly one rare class, meaning multiplicity at most n. The diameter itself is rare by the planar diameter bound. Hence both the smallest and second-largest distances are frequent whenever n is large. Partition sites active at D or r into two strictly convex subsets: E, and the ordinary sites U incident to an r-edge. Every e∈E is uniquely supported by the tangent to a diameter disk about its D-mate. For x∈U take an r-mate y. Every ordinary site is in the radius-r disk about y, so the supporting tangent at x exposes it inside U. The remaining sites Z=A∖(E∪U) are ordinary and globally r-inactive. Thus |Z|≤z.

The [quantitative short-incidence theorem, equation (1)](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/research/erdos_132/quantitative_short_incidence.md) gives an upper bound O(n^(55/56)log(2n)^(1/7)) for minimum-length edges touching each of the two convex subsets, uniformly when the rare-class count is one. Consequently >n−O(n^(55/56)log(2n)^(1/7)) minimum-length edges have both endpoints in Z. A minimum-length graph on Z has maximum degree six by the 60-degree packing at each vertex, so

    |Z| ≥ n/3 − O(n^(55/56)log(2n)^(1/7)).

Combining with (1), the minimum diameter vertex cover τ in any unbounded one-rare family satisfies

    τ ≥ n/9 − O(n^(55/56)log(2n)^(1/7)).

Every maximal matching covers the diameter graph by its endpoints, so every maximal diameter matching has at least n/18 minus the same lower-order error. In particular any fixed or sublinear cover of the *original top distance* rules out an unbounded family with one rare distance; the conclusion is independent of the ratio D/r. This is an asymptotic restriction, not an exclusion of every individual finite configuration with small cover.

There is a sharper maximum-matching conclusion if one uses the standard fact that a straight-line diameter thrackle has at most one cycle, which is odd. Remove one cycle vertex if necessary. The remaining graph is a forest, so König's theorem gives τ≤ν+1 for the original maximum matching ν. Thus

    ν ≥ n/9 − O(n^(55/56)log(2n)^(1/7)).

Moreover, contracting each edge in a maximum matching inside its induced graph leaves a pseudoforest with at most one cycle (parallel edges, if any, do not impede independence). Removing at most one vertex makes it a forest; its larger bipartition part contains at least (ν−1)/2 vertices. The corresponding original diameter edges have *no* connecting diameter edges among their endpoints. This gives an induced diameter matching of order ≥n/18−O(n^(55/56)log(2n)^(1/7)). The basic τ and every-maximal estimates do not require this graph-structure strengthening.

The same convex partition extends to any fixed number j of largest distance ranks: at each rank take precisely the endpoints that were inactive at every larger rank. Each is exposed among its own level by the tangent to a disk centered at a mate at that rank. Thus at least n/3−o(n) sites in a hypothetical one-rare sequence are inactive at all of the first j largest distances, for every fixed j. This final observation does not require a diameter cover.
