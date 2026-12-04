# Pairwise positive defect and common-root empty rectangles

This is a necessary structure in any hypothetical sequence with limiting extremal density above one half. It is ordinary mathematics. It uses the global-extremality flat subsequence only to ensure uniform positive directional bias. There is no contradiction with cubical square-freeness: empty squares belong to the complement.

## A hereditary finite statement

Let H be a C4-free subgraph of Q_n, with σ_i(x)=+1 on retained direction-i edges and −1 otherwise. Fix any set I of d directions satisfying m_i=E_x σ_i(x)≥b>0. For distinct i,j let c_ij=E_x σ_i(x)σ_j(x). Averaging over the four corners of each ij square gives

    c_ij = P(empty ij square) − P(opposite-two-edge ij square).

The probabilities here and below sample a uniformly random vertex (equivalently a uniformly random ij-square). The identity uses the exclusion of a full coordinate square; each one-edge, adjacent-two or three-edge square has zero average corner product. It was also used in ODD_BLOCK_AMPLIFICATION_BOUND.md.

Choose 0<t<b² and make a graph on I by joining i,j if c_ij≥t. An independent set T of size s≥2 satisfies

    b²s² ≤ E(Σ_{i∈T} σ_i)² = s+2Σ_{i<j∈T}c_ij < s+t s(s−1).

Thus s<(1−t)/(b²−t), and its independence number is at most k=ceil((1−t)/(b²−t))−1 (in the nontrivial d≥2 square-free setting b≤1/2; singletons respect this bound). Every induced direction subset inherits the same bound.

For r≥2 let L=binom(r+k−1,k). The elementary recurrence R(a,b)≤R(a−1,b)+R(a,b−1), obtained by partitioning the neighbors and nonneighbors of one vertex, yields R(r,k+1)≤L. Every L-set therefore contains an r-clique. Double-count the pairs (L-set, contained r-clique): among d'≥L directions there are at least

    binom(d',r)/binom(L,r)

r-cliques. In particular there is a clique of size Ω_k((d')^(1/k)). This is a hereditary conclusion about the signs of actual pair correlations, not an assumption of independence of pairs.

Write P_j for the fraction of a given pair's squares with j retained edges; P_2 includes both two-edge patterns. Since P_4=0,

    m_i+m_j=P_3−P_1−2P_0,    q_ij=P_1+P_3,
    P_3=m_i+m_j+2P_0+P_1,   q_ij=m_i+m_j+2P_0+2P_1.

On every clique pair, P_0≥t and P_3≥2b+2t. Thus on each pair the even-curvature fraction is at least t, the odd fraction is at least 2b+2t, and t≤(1−2b)/3. The last inequality yields only the familiar weak two-thirds asymptotic density bound when one lets t increase to b². It is not a numerical improvement to known unrestricted bounds.

## A common root for a complete bipartite array of empty squares

Let J be such a clique of size l≥2. On the vertex set J and for each cube vertex x, form an ordinary simple graph E_x: ij is present when the ij-square through x has no retained edge. Its edge density γ(x) has E_x γ(x)≥t. At least t/(2−t) of cube vertices have γ(x)≥t/2, since 0≤γ≤1.

For each such x the empty-pair graph has average degree at least η(l−1), η=t/2. The average number of common neighbors of a uniform r-subset A⊆J is

    Σ_{v∈J} binom(deg(v),r) / binom(l,r)
      ≥ l binom(floor(η(l−1)),r) / binom(l,r).

The inequality follows by integer convexity of binomial coefficients (moving a unit of degree from a larger to a smaller entry cannot increase their total). If l is sufficiently large and r≤ηl/4, the ratio of binomial coefficients is at least (η/4)^r, by multiplying the r successive factors. For example any integer r≤min(ηl/4, log l/(2 log(4/η))) has average common neighborhood at least sqrt(l), hence at least r for large l. Choose an A achieving this average, and an r-subset B of its common neighbors. Since E_x has no loops, A and B are disjoint.

Consequently every mixed face (x,i,j) with i∈A, j∈B is empty, with |A|=|B|=Ω_t(log l). In particular, at the same vertex x all these coordinate edges are missing, as are all j-edges at x+e_i and all i-edges at x+e_j. We have not asserted anything about pairs internal to A or B, other corners beyond these faces, or a wholly empty higher-dimensional cube. A and B can depend on x.

## Quantifiers for the original problem

For a graph with mean bias β=2ρ−1>b, at least n(β−b)/(1−b) directions satisfy m_i≥b, since every m_i≤1. Thus the hereditary statement already applies inside a linear-size direction subset of every graph of fixed positive density excess. Even without choosing a clique, Jensen applied to all axes forces a positive mean empty-face prevalence for fixed excess; the clique result additionally controls each individual pair of the enclosing direction set.

Let λ be the limiting global extremal edge density. If λ>1/2, the flat-subsequence argument in GLOBAL_DIRECTIONAL_DENSITY_STABILITY.md gives exact globally maximal graphs in arbitrarily large dimensions with all m_i≥b, for any fixed 0<b<2λ−1. Their energy-minimizing representatives are also eligible. Every arbitrarily growing subset of their directions has the polynomial clique and therefore the logarithmic-size common-root empty rectangles above. A positive fraction t/(2−t) of all root vertices qualifies for each selected clique. No common clique or roots are asserted simultaneously over all subsets. This necessity is stronger than a mean curvature-variance lower bound, but it does not force the root theorem.

Root derived the clique and local dense-graph deductions; an independent review checked the strict independence bound, Ramsey denominator, pair-probability identities and the distinction between a biclique of empty faces and an entire empty subcube.
