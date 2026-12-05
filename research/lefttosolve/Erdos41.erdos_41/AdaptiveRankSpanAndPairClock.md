# Adaptive lower span bounds and the pair-sum rank

These are consequences for an infinite integer B₃ set with positive lower cubic density. Denote its strictly increasing enumeration by a_i starting at i=1. The constants may depend on the lower density. The upper maximal estimates from StationaryRankSlopeCollapse.md apply to every log-Følner interval. The initial lower-frequency result below also has an explicit moving-window version.

## One critical energy controls every rank-window length

For integer H≥1 the total number of ordered increasing vertex pairs u<v anywhere in A with v−u≤H is at most C H^(2/3). Pairs with u≤2H have both entries ≤3H and the elementary B₃ count bounds their number. For the remaining pairs and every old vertex x≤H, the signed label x+u−v belongs to [−H,H]. Distinct old-vertex/pair records give distinct labels: comparing two labels gives an equality of unordered triples, the negative entries must match as each is excluded from its own positive entries, and the smaller positive entry is identified as the old one. Use |A∩[0,H]|≥c H^(1/3), adjusting constants for initial H. Dyadic summation therefore gives, for X≥1,

    ∑_{u<v, v−u≤X} (v−u)^(−2/3) ≤ C log(2X).

In particular the following physical/rank identity has a bounded harmonic mean, even though the entire range 1≤k≤i is included:

    ∑_{i≤T} ∑_{1≤k≤i} [1/(ik)] · [(ik)^(3/2)/(a_(i+k)−a_i)]^(2/3)
       = ∑_{i≤T} ∑_{1≤k≤i} (a_(i+k)−a_i)^(−2/3) ≤ C log(2T).

Indeed the positive pair gaps on the right are all ≤a_(2T)=O(T³). For every fixed L the weight 1/(ik) of sampled pairs having span ≤L(ik)^(3/2) is O(L^(2/3) log T), whereas the total weight is asymptotic to (log T)²/2. In this two-parameter logarithmic sampling the span divided by (ik)^(3/2) tends to infinity in probability.

For a one-parameter bound, let i be bad if ANY rank interval [j,j+k]⊂[i/2,2i] containing i, k≥1, has span a_(j+k)−a_j≤ε(ki)^(3/2). Its other k vertices each contribute at least ε^(−2/3)/(ki) toward the potential of a_i. Summing the resulting bound ε^(−2/3)/i over bad indices i≤T uses each unordered pair at most twice in the preceding cutoff energy. Thus the upper initial logarithmic density of the bad indices is at most C ε^(2/3). No factor for the number of candidate k, placements of i inside its interval, or choices of witnesses occurs.

More explicitly, for M≤i≤N restrict the witness length to any range 1≤l≤k≤u. Put τ=ε(Ml)^(3/2), X=ε(Nu)^(3/2). In the charge replace each gap d by max(τ,d). It still gives at least ε^(−2/3)/(ki) for every vertex in a witness, and only d≤X is used. The global pair count below τ and dyadic summation on [τ,X] give total truncated energy at most C[1+log(X/τ)] (including when τ<1). Consequently

    ∑_{bad M≤i≤N} 1/i ≤ C ε^(2/3) [1+log(N/M)+log(u/l)].

This supplies a uniform upper log-Banach frequency bound for any allowed lag range whose logarithmic width is O(1+log(N/M)). No universal log-Banach bound for the full multi-decade range is asserted by this estimate.

## Pair-sum rank has a separate singular growth law

Define P_i to be the number of distinct unordered pair sums from A at most a_i. The B₂ consequence of B₃ shows that this is also the number of unordered pairs with that property. Since a_i≈i³, the first ≫i vertices below a_i/2 supply ≫i² pairs; all eligible vertices are ≤a_i. Thus c i²≤P_i≤C i².

Every harmonic subsequential law of P_i/i² is absolutely continuous. For every ε>0 and k(i)=o(i), the indices i for which some j≤i≤j+l with 1≤l≤k(i) has

    P_(j+l)−P_j ≥ ε l i

have zero upper logarithmic Banach density. Thus all typical sublinear rank windows have a vanishing normalized increment also when their length is measured by the number of intervening actual pair-sum labels.

To prove this, sample r harmonically on any diverging log window. Use the notation μ_r=r^(−1)∑δ_(a/r³) and its stationary limiting μ from StationaryRankSlopeCollapse.md. The pair-sum empirical measure ν_r=r^(−2)∑_{a≤b}δ_((a+b)/r³) tends locally vaguely to ν=(1/2)μ*μ along a converging tangent. Nonnegativity confines summands to bounded intervals for a bounded sum, and the repeated-vertex contribution is O(1/r) on such intervals. The limiting ν has no atoms, since neither does μ. The cumulative functions F_r(y)=ν_r([0,y]) converge uniformly on bounded y-ranges to F(y)=ν([0,y]), by monotonicity, continuity of F, and finite grid approximation. The exact equality P_j/r²=F_r(a_j/r³) follows from the definition.

The rank-indexed empirical point clouds r^(−1)∑_j δ_(P_j/r²) therefore converge on bounded ranges to F_*μ. In making this assertion as a locally finite pushforward, P_j≈j² bounds the required rank and physical windows. The same estimate, or the cubic lower mass bound, gives F(y)→∞. StationaryTangents.md proves μ⊥μ*μ almost surely. If μ is carried on a ν-null set E, the continuous cumulative function F takes E to a Lebesgue-null set: cover E on each compact window by open intervals with arbitrarily small total ν-measure, whose images under F have lengths at most those measures. Thus F_*μ is singular almost surely.

Apply the physical interval covering of StationaryRankSlopeCollapse.md to the nondecreasing integer sequence P_j, normalized in value by r² and in mass by r. Selected rank intervals still have disjoint physical interiors, even if some adjacent P_j are equal. The comparison with the empirical measure counts atoms with multiplicity, exactly as required. This proves the maximal upper slope result. For the price assertion, if Q(t) is the vertex quantile of μ, the limiting rank path is H(t)=F(Q(t)); it pushes dt to the singular F_*μ, so H′=0 almost everywhere. The positive price H(t)/t² has derivative −2H(t)/t³ almost everywhere and therefore pushes dt/t on a fixed rank shell to an absolutely continuous measure, by the inverse-Lipschitz argument of StationaryRankSlopeCollapse.md. Averaging shells gives the claimed harmonic law.

These statements are integer necessary conditions. They permit the growth of P_i and a_i to be carried by rare ranks and give no incompatibility of the two exceptional sets.
