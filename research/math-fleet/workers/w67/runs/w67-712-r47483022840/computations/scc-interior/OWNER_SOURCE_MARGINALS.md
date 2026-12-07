# Lower source marginals from owner squares

In the finite positive stationary coefficient-eight block problem let m_i be the sum of the products of the other two weights over selected path faces whose directed source is i. The two-source price argument in VARIANCE_DUAL.md contains, on a side with source price b and opposite source price a, the penalty b min(m_i,q_i/2)−(8−a)q_i m_i at weight q_i. Write c=8−a>0. Pointwise, for all q_i,m_i≥0,

    b min(m_i,q_i/2)−c q_i m_i
      ≤ ½q_i(b−c q_i)_+ − c q_i(m_i−q_i/2)_+.

For m_i≤q_i/2, maximize the linear function (b−c q_i)m_i on that interval. Above q_i/2 the function declines from its endpoint with slope −c q_i. This establishes the formula also at b=cq_i. Thus the lower bound for P in VARIANCE_DUAL.md gains c Σ_i q_i(m_i−q_i/2)_+, plus its part-swapped gain. The sum can be taken over all actual vertices, extending m_i by zero at nonsources.

Choose vertices of A with weights p_1,…,p_h, h≥2, such that p_i+p_j>1 and p_i p_j>1/4 for each i≠j. More generally the second cutoff can be replaced by the maximum allowed B-middle marginal. For each i choose a marked opposite owner b_i→i, possible by domination. The b_i are distinct since a marked row cannot send to two of the chosen weights. For different i,j, each owner receives the other's A atom. Their alternating square cannot be covered through a face containing both A atoms, since the cost p_i p_j at the third vertex is too large. It must select at least one of

    b_i → i → b_j,       b_j → j → b_i.

Choose one such path for each pair. This produces a tournament D on the h indices and distinct selected faces. Writing q_i for the owner weights gives

    m_{b_i} ≥ p_i Σ_{j:i→j in D} q_j.

In particular the previous source-price lower score increases by at least

    c min_D Σ_i q_i (p_i Σ_{j:i→j in D}q_j−q_i/2)_+.

If the actual owners are unknown take the minimum also over eligible assignments of distinct opposite vertices, since every actual choice is included. Integer enumeration of the tournament minimum only needs 2^{h(h−1)/2} cases. For an immediate closed lower bound use

    c [Σ_{i<j} q_i q_j min(p_i,p_j)−½Σ_i q_i²]_+.

The same inequality holds for any chosen collection of disjoint owner groups, with the first term using the product of group masses and the second using the sum of the squares of individual owner weights. Indeed take all cross-group pairs and select a paying direction in each individual square. These gains for different choices on the same side can be combined by a maximum. A gain on A source marginals and a gain on B source marginals use different terms and may be added.

## Opposite vertices with large pair products

Suppose an opposite vertex u with weight w satisfies wp_i>1/4 for every selected A atom. If u points to i but receives from j, choose a marked owner of j. The owner receives from i because p_i+p_j>1; it differs from u since u receives from j. These four vertices form a square. Its four possible faces all contain a pair from {u,i,j} whose product is above 1/4, impossible at its third vertex. Thus either u points to the entire selected A group or it receives from the entire group. It cannot be a chosen owner. This is the pair-product form of the heavy direction rule in HEAVY_PAIRS_AND_DIRECTIONS.md.

Write s=Σ_H p_i. In the first direction the A group has outgoing mass at most B−w, hence Z_A≥s(1−B+w)_+. In the second, Z_B≥w(1−A+s)_+. The stationary caps are Z_A,Z_B<1/3. If the group has a marked member i and all of H points to u, then that member also points to every other owner, so w+Σ_{j≠i}q_j≤1. In particular w plus the sum of the h−1 smallest other opposite weights is at most one. A group containing two weights above 1/2 has a marked member, since at most one unmarked vertex per side exceeds 1/2. These necessary tests use no assumption on the number of vertices beyond finite support.

Run `node verify_owner_source_marginals.mjs`. The diagnostic checks the source-penalty inequality and lower charges for every directed tournament through four owner groups on two deterministic integer weight families. It compares each orientation with the closed lower bound, the full minimum and its exact path-source marginals.