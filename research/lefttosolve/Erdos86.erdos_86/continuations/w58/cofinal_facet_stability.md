# Cofinal absolute facet stability (new route)

Let M_n be the maximum number of edges of a square-free Q_n subgraph, rho_n=M_n/(n 2^(n-1)), and rho=lim rho_n (the canonical averaging argument). Write p_i for the directional edge density of any graph H with M_n edges.

For a set S of s frozen directions let D_S be the sum, over its 2^s facets, of the deficits from M_(n-s), divided by 2^(n-1). Direct edge counting gives the exact identity

    D_S = (n-s)(rho_(n-s)-rho_n) + sum_(i in S)(p_i-rho_n) >= 0.

In particular p_i >= rho_n - (n-1)(rho_(n-1)-rho_n) for every i, and the average of D_S over all s-subsets equals (n-s)(rho_(n-s)-rho_n). This is an absolute per-vertex deficit, not merely relative to the number of edges. A global optimizer of fixed positive limiting excess cannot have a linear fraction of half-density directions along the following subsequence.

For every fixed k and N>k, sum rho_(j-k)-rho_j over N <= j <= 2N. Telescoping bounds the sum by k(rho_(N-k)-rho_(2N)). Hence some n in that interval has n(rho_(n-k)-rho_n) <= 2k(rho_(N-k)-rho_(2N)). By convergence and a diagonal choice, one may select n_l increasing, k_l increasing, with n_l(rho_(n_l-k_l)-rho_(n_l)) tending to zero arbitrarily fast in k_l. This uses no assumed rate of convergence. The sharper uniform facet and conditional direction consequences will be developed in this execution.

This does not prove the density limit is one half; it identifies a global-optimality input stronger than the relative near-optimality of large facets.

## Uniform absolute stability after conditioning on good coordinates

Fix an integer k>=1, set tau=2^(-2k)/(k+1), and use the cofinal gap lemma with step k+1 to take an arbitrarily large n>k+1 with

    a = n(rho_(n-k-1)-rho_n) < tau^2.

Monotonicity implies 0<=a. Every p_i>=rho_n-a. Let G be the good coordinates with p_i<=rho_n+tau. The nonnegative numbers p_i-rho_n+a sum to n*a; each exceptional coordinate contributes more than tau+a, so at most n*tau coordinates are exceptional.

For every S contained in G of size s<=k+1, the exact identity gives D_S<=a+s*tau. For a specified assignment y of the frozen bits write

    d_(S,y) = (M_(n-s)-e(H_(S,y)))/2^(n-s-1).

These numbers are nonnegative with sum 2^s D_S. In particular each is bounded by 2^(k+1)(a+(k+1)*tau), which tends to zero with k. The bound is uniform over the global optimizer, all such S, and all bit assignments. Thus in suitable cofinal dimensions almost all directions form a family on which *every* conditioning of growing codimension has absolute near-optimality: any improvement in the conditioned facet adds only o(2^(n-s)) edges. This is stronger than merely saying its density tends to rho.

There is also uniform directional conditional balance. For i not in S, put m=n-s, and write p_(i|S,y) for the edge density in direction i of H_(S,y). Subtract the two child facet edge counts from the parent. The exact identity is

    p_(i|S,y) = m*rho_m - (m-1)*rho_(m-1)
                  + (d_(S+i,y0)+d_(S+i,y1))/2 - d_(S,y).

When S+i is contained in G and s<=k, all three deficits have the bound above; the first two terms together differ from rho_n by at most 2a, since m<=n and m-1>=n-k-1. Hence p_(i|S,y)=rho+o(1) uniformly over i, S, y in the displayed range. Even for i outside G, the general lower bound p_(i|S,y)>=rho_n-a-d_(S,y) follows by using the two child facet upper bounds without a good-coordinate assumption. This is an absolute uniform statement on conditional densities, not a claim about pointwise edge independence.

## Consequence: robust and diffuse Hall certificates

Fix any direction i of the same extremizer, with K=2^(n-1) sites, crossing set T, and double-horizontal graph L. Write C for the complementary site set. T is a maximum independent set of L by global optimality.

For any S contained in G excluding i, of size at most k, delete the site edges in directions S. The resulting L is a disjoint union of site graphs L_y, one per bit assignment y. T_y, the restriction of T, is an independent set of L_y. Reoptimizing the crossing set in the corresponding cube facet increases the edge count there by alpha(L_y)-|T_y|=|C_y|-nu(L_y) (König). The gain cannot exceed the facet's edge deficit from M_(n-s). Summing yields

    sum_y (|C_y|-nu(L_y)) <= K D_S <= K(a+k*tau).

In a maximum matching of L_y every edge touches C_y. If the deficiency is d, at most d edges have both endpoints in C_y: the number of C_y endpoints used is the matching size plus the number of such edges, bounded by |C_y|. Delete those internal edges. This leaves a matching between C_y and T_y saturating at least |C_y|-2d vertices of C_y. Taking the union gives a matching of L entirely avoiding S, between C and T, saturating at least

    |C|-2K(a+k*tau)

vertices of C. In particular all Hall inequalities for the C-to-T graph remain valid up to an additive o(K) after removing an arbitrary k good transverse directions.

For a fractional version, take the finite set of all C-to-T matchings in L of size at least |C|-2K(a+k*tau) (integer size interpreted literally). For each matching form its vector of counts by good transverse direction. For any nonnegative cost vector on those directions of total 1, forbid its k most expensive directions (or all directions if there are fewer). The remaining weights are at most 1/(k+1), so a matching just constructed has total cost at most K/[2(k+1)], because its size is at most K/2. The finite minimax theorem (or separation from the coordinatewise box) now gives a convex combination of these matchings with expected count in each good direction at most K/[2(k+1)]. Equivalently, there is a fractional matching saturating all but o(K) complementary sites in total mass, with o(K) weight on each good transverse direction. Exceptional directions are o(n) in number but their loads are not bounded by this argument.

This controls the *choice of matching certificate* in the residual-network approach; it does not bound the residual max flow through the infinite-capacity L and Z arcs. In particular an individual Z arc may still connect many branches. The Hamming-code amplification example is a warning that diffuse matching witnesses alone are not a proof of small repair penalties. A viable next step would use the absolute cofinal facet deficit to exclude large residual flow through mixed empty squares at many directions, or find a joint surgery that profits in a conditioned facet.

## Formalization scope

CofinalGap.lean proves the elementary analytic gap theorem for any convergent real sequence, with a strictly positive natural step. Pinned run 47480524498 on fb2c70644088512f896af41634b229fefef4fe09 completed with zero exit status, warnings as errors, and axiom readback [propext, Classical.choice, Quot.sound]. The exact source hash, command, toolchain pins and log are archived in receipts/47480524498.json. The graph counting and Hall/minimax consequences above are written mathematics; they are not yet bound to the official graph predicate in Lean. The original root remains open.

## Finite replay of the graph identities

Run `node cofinal_facet_replay.js`. The integer checker audits all 2,902 labeled square-free Q3 graphs, all eight labeled Q4 maxima (constructed by enumerating maximum Q3 facets and six crossings), and three Q5 witnesses at 55,56,55 edges from the existing catalog. It independently counts every coordinate-conditioned facet, the parent/child directional identity, and extracts the actual double-horizontal site graph. It compares every matching number with explicit independent-set enumeration, removes matching edges internal to the missing-crossing cover, and checks both local and aggregated matching-deficit bounds. The zero-deficit checks include deleting one arbitrary direction in Q4 maximizers (every such Q3 facet has nine edges). Local replay succeeded, and branch-triggered run 47480475770 on 2324148655a8c7529e82a7d071a3a21e037a878e completed with an exact byte diff. See receipts/47480475770.json. There were 80,433 matching/independent-set checks across the three dimensions, including 1,398 zero-deficit restricted matching checks. Finite tests do not establish the asymptotic graph theorem, which is the written argument above.

## Next use of the cofinal cap

For any two square-free m-dimensional graphs A,B, not necessarily facets of the same optimizer, let their absolute deficits be d_A=M_m-e(A), d_B=M_m-e(B). The exact two-facet variational formula (already recorded by W33) gives

    alpha(A intersect B)/2^m <= (m+1)*rho_(m+1)-m*rho_m+(d_A+d_B)/2^m.

On the cofinal dimensions m=n-s-1 (s<=k), the first two terms together are rho+o(1) uniformly. Thus for every pair of absolute-near-maximal m-dimensional graphs, *every relative cube automorphism* has intersection independence density at most rho+o(1). The actual good-coordinate splits attain this cap up to o(1). A possible route is to exploit the simultaneous approximate saturation of these pairwise caps on the four layers of a two-coordinate block, using a joint exchange rather than arbitrary one-direction coverage. The robust Hall certificates above control unrestricted reoptimization after deleting a small set of axes; controlling the covered reachability graph remains an additional obligation. This is a concrete constraint for a successor, not a claimed normalization theorem.
