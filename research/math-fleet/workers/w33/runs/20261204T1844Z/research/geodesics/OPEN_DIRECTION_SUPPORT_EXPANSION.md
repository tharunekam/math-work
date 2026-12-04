# Open direction sites in a global maximizer expand and cannot trap a random walk

Fix a coordinate of a global maximum-edge C4-free subgraph H of Q_(d+1), d≥1. Identify the two horizontal facets with graphs F,G on N=2^d sites. Let S be the set of sites at which the chosen vertical edge is present, p=|S|/N. Write ρ=ex(Q_d,C4)/(dN/2), b=2ρ−1≥0, and Δ=2 ex(Q_d,C4)−e(F)−e(G). This is an ordinary global-extremality consequence, without degree-energy minimization.

## Expansion on all subsets of open sites

For every U⊆S, let h(U) count the ambient Q_d edges with exactly one endpoint in U. Then

    b d |U| ≤ 3 h(U) + 2Δ,       0≤Δ≤N/2.                         (1)

In particular if ρ−1/2 stays positive, every subset of the open sites of any coordinate having positive vertex proportion has boundary of order d|U|. The conclusion holds for sets selected after observing H, not only random coordinate subsets.

To prove this, let M=ex(Q_d,C4), and for any square-free W on Q_d put Δ_W=M−e(W). Let c_W count its retained edges crossing the cut of an arbitrary U. Use a uniformly random cube-automorphic copy of a true Q_d extremizer inside U, keep W outside, and retain the crossing edges common to both trial graphs on one randomly selected universal checkerboard. The two complementary checkerboards split all edges and each contains no pair of parallel edges of a square. The trial graph is square-free: on a 1+3 split crossing edges are common and the majority facet forbids fullness; on a 2+2 adjacent split the two parallel crossings cannot both survive; on an alternating split any four surviving edges would be common; an uncut square is covered by one input. The expected number of retained common crossings is ρ c_W/2. Therefore

    e_W(U) + (1−ρ/2)c_W + Δ_W ≥ ρ e_Q(U).

This is the arbitrary-cut trial of ../overlap/global-extremizer-cut-checkerboard-addendum.md with its explicit deficit for W. Take W=F,G and U⊆S. The two graphs share no internal edge of U: it would complete a mixed square using the two vertical edges. Their internal counts thus sum to at most e_Q(U), and c_F+c_G≤2h(U). Substitute 2e_Q(U)=d|U|−h(U) to get the first inequality of (1). For the second, exact edge count gives Δ/N=p−a_d where a_d=(d+1)ρ_(d+1)−dρ_d. Cloning an optimal Q_d with a parity-class vertical matching gives a_d≥1/2. Also Δ≥0 by the definition of M. This proves the bounds on Δ.

## A direct parent exchange removes the additive error

There is a stronger trial for each U individually. In both parent facets install the same uniformly random copy of a true Q_d extremizer inside U. Keep the original two facet graphs outside U. In each facet keep common crossing edges on one random universal checkerboard as above. Keep all original vertical edges outside U. Within U keep verticals only on its larger site-parity class: exactly m=min(|U_even|,|U_odd|) vertical edges are lost. Each horizontal facet is square-free by the four cut cases above. A vertical square internal to U has at most one surviving vertical edge. A vertical square crossing its boundary cannot be newly full: both of its crossing horizontal edges are subsets of the original horizontal graphs, and both its verticals were originally present. Outside U nothing changes. This proves validity of the trial under the actual parent's global edge-count comparison, without assuming either original facet itself extremal.

Compare expected edge counts to H. Precisely as before, the benchmark term 2ρ e_Q(U) is bounded by the sum of the two old internal counts, (1−ρ/2)(c_F+c_G), and m. Hence the stronger bound

    b d |U| ≤ 3h(U)+2 min(Δ,m) ≤ 3h(U)+|U|.                       (2)

For κ=max(0,(b−1/d)/3), every single subset U⊆S therefore satisfies h(U)≥κd|U|, without an additive exception for small sets. This stronger trial was supplied by independent review. A more detailed version uses Z for edges missing from both facets, L for edges common to both: the right side 3h+2m in (2) can be replaced by (1+ρ)h+(2−ρ)(c_L−c_Z)−2e_Z(U)+2m, because a_F+a_G=e_Q(U)−e_Z(U) inside the common-independent set and c_F+c_G=h+c_L−c_Z on its boundary.

## A sharper bound using the full parent cylinder

Write ρ_P=ρ_(d+1), b_P=2ρ_P−1, and u=|U|. In fact it suffices to apply the one-sided global checkerboard-cut trial directly in the parent cube to W=U×{0,1}. This cylinder has 2e_Q(U)+u ambient internal edges, at most e_Q(U)+u retained internal edges (none of its horizontal edges is retained in both layers), and at most 2h(U) retained crossing edges. Thus

    ρ_P (2e_Q(U)+u) ≤ e_Q(U)+u+2(1−ρ_P/2)h(U).

Substitute 2e_Q(U)=du−h(U) to obtain the stronger uniform result

    3h(U) ≥ [ b_P(d+1)−1 ] |U|.                                    (4)

Since b_P(d+1)−bd=2a_d−1≥0, the coefficient in (4) dominates bd−1. The m-dependent and Δ-dependent refinements can still be stronger for particular sets. The cylinder proof was independently identified during review. Its use of the previous global cut comparison does not assert priority over the literature.

## A certificate bound for the density of the entire maximum

A positive certificate for one vertical-edge indicator fixes k of its d transverse bits and guarantees the edge is retained under all assignments of the other bits. Its completion set is a nonempty ambient subcube U⊆S with exactly h(U)=k|U|. Write n=d+1. Equation (4) therefore implies

    (2ρ_n−1)n ≤ 3k+1,
    ex(Q_n,C4) ≤ (n+3k+1) 2^(n−2).                                   (5)

This is a bound on the entire global maximum from even a single such certificate in one maximum graph, without an averaging or full graph-decomposition premise. In particular, existence for each sufficiently large n of a global maximizer having one positive certificate of size o(n) would suffice for the conjectured upper density. Even a subsequence n→∞ suffices by the monotonicity of ρ_n. No such structural theorem is established. Conversely a fixed excess would force every certificate of openness in every direction of every global maximizer to fix linearly many other coordinates.

## Dirichlet gap and persistence of a direction along a random walk

Use the stronger κ=max(0,[b_P(d+1)−1]/(3d)) from (4). Let f be any nonnegative real function supported on S, put R=Σ_x f(x)^2, and E(f)=Σ_{xy∈E(Q_d)}(f(x)−f(y))². Integrating h(U)≥κd|U| over superlevel sets of f², then applying Cauchy, gives

    κdR ≤ Σ_edges |f(x)²−f(y)²| ≤ sqrt(2d R E(f)).

Here Σ_edges(f(x)+f(y))²≤2dR. It follows that E(f)≥κ²d R/2. For signed f use E(|f|)≤E(f). This is a true Dirichlet gap on the open sites of every individual direction in a globally edge-maximal graph.

Let T=1_S (A_Q/d) 1_S be the killed nonlazy cube-walk operator. For arbitrary real f extended by zero outside S, nonnegativity of the entries gives |<f,Tf>|≤<|f|,T|f|>. The Dirichlet estimate applied to |f| yields

    ||T|| ≤ 1−κ²/2.

Starting the nonlazy walk uniformly, the probability that the chosen coordinate remains open at times 0 through t is N^(−1)<1_S,T^t 1_S>. Therefore, for every nonnegative integer t,

    P(all t+1 sites open) ≤ p (1−κ²/2)^t.                             (3)

No independence of successive edge states is assumed. A uniformly ordered sample of t distinct directions can be coupled to iid direction choices with failure probability at most binom(t,2)/d. A uniform geodesic of length t obeys (3) plus this collision term for t≤d. Along a hypothetical positive limiting excess and any t→∞ with t=o(sqrt d), the geodesic probability tends to zero uniformly in the chosen coordinate. For nonlazy walks the bound is exponential for all lengths, without a collision term or a lower floor.

## Scope

These inequalities constrain the full geometry of the site set of a retained direction in a true global maximizer; the direct parent exchange and Dirichlet argument are stronger than knowing its density or its average edge boundary. It does not imply that p tends to one half: a positive-density site process can leave its open set rapidly. The positive surplus, overlapping empty rectangles, and their possible blocking configurations remain unresolved.
