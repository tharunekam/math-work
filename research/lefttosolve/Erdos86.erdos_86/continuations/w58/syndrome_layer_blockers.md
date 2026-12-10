# Syndrome-layer blocker amplification

Written mathematics with an independent literal finite replay; not a kernel-certified root result.

## Exact construction

Let G be any square-free graph in Q_m, m>=2, with edge density p and vacancy fraction v. Choose integers l>=2, r>=1, write S=2^l, k=2r(S-1), n=m+k. Regard the new k coordinates as r pairs for each nonzero column c in F_2^l. On the guard cube Q_k choose the following square-free template T: in each pair keep the edge of its first axis if the parity outside the pair is zero, and its second axis otherwise. This rule is invariant under flipping its selected axis. At each site y exactly one edge per pair is retained. Within a pair no square can be full (both axes are never retained at a site); between pairs a transverse flip reverses the selection, so no mixed-pair square can be full.

Let sigma(y) be the sum in F_2^l of c times the parity of each pair labelled c. The map is onto since all nonzero columns occur; each syndrome has 2^k/S sites. At each y, for every s != sigma(y), exactly r template neighbours have syndrome s: each of the r pairs with column c=s+sigma(y) contributes its unique selected edge. No template edge stays within a syndrome.

Partition data edges into three disjoint sets: G, H_0, H_1. Here H_b consists of the missing edges of G in the alternating row parity template of phase b (an i-edge has parity of the data bits excluding i equal to b). Each H_b is square-free, since its parent parity template has exactly one edge per direction in each coordinate square. Their union is the complement of G, but we never use that union as a layer.

At a guard site of syndrome 0 place H_0, of syndrome 1 place H_1, and at every other site place G. Keep a guard edge at every data vertex exactly when its guard projection belongs to T and joins two *different layer types* (normal, special zero, special one). The resulting actual graph J is square-free. Data-data squares are square-free in their layers. Guard-guard squares are contained in T. In a mixed square, if both guard sides are present the two layers are of different types, whose data edge sets are disjoint. Thus its two data sides cannot both be present.

## Every missing data edge has many blockers

For a missing physical edge e in a square-free graph, a blocker is an incident square with all three other edges retained. For a missing e of data direction i in a layer y of J, exactly one of the three layer types contains its data projection.

If y is normal, the containing layer is one of the two special types, and precisely r selected guard neighbours belong to that type. If y is special and the containing type is the other special, exactly r selected neighbours belong to it. If y is special and the containing type is normal, exactly r(S-2) selected neighbours belong to it. All these guard edges are retained at both data endpoints, so each gives a blocker. For distinct guard directions the three retained edges of these blockers are pairwise disjoint: the opposite data edges are different and the other two edges are in distinct guard directions. Thus every missing data edge in **every** layer has at least r edge-disjoint blockers, with exact mixed blocker counts r or r(S-2).

In particular any square-free modification of J that adds even one missing data edge must delete at least r physical edges of J. This holds for arbitrary modifications, not just independent row additions, and regardless of price or support geometry. The same conclusion holds for vertex-support size less than r: the r different opposite data edges have distinct endpoints outside e, and deleting one blocker edge per direction requires touching at least one vertex in each distinct neighbouring layer.

There is also an exact local relation to the dangerous exposure F_G(e) of adaptive_repair_exposure.md. At a normal missing data edge, the data-direction blockers and dangerous incident faces are precisely those in G. Of the 2r retained guard neighbours, r contain the missing data projection and r do not. Consequently BOTH the blocker count and the dangerous two-parallel exposure increase by exactly r, at every such normal site. No assertion of a universal ratio between the two counts is needed.

## Preservation of density and vacancy; limitation of bounded repair strategies

Let E_m=m2^(m-1), F_m=m(m-1)2^(m-3) and q=2/S. The total data edge count is

    (2^k/S) [(S-2)e(G) + E_m-e(G)].

The total guard edge count is

    2^m r (2^k/S) [2(S-2)+1].

Indeed there are 2r selected normal-to-special neighbours per normal site and r selected special-one neighbours per special-zero site; these count every retained guard edge once. In particular |p(J)-p(G)| <= q+k/n: the normal data edges comprise fraction (1-q)m/n of all ambient edges and have exactly the original density.

The normal data-data square class has ambient fraction (1-q) binom(m,2)/binom(n,2), and vacancy fraction v exactly. Therefore

    |v(J)-v(G)| <= 1-(1-q) m(m-1)/(n(n-1)).

More strongly, *every* empty data-data square (including special layers) remains empty under any individual square-free repair with fewer than r deletions, since none of its four missing edges can be added. This also holds for unions of compatible such repairs, and for the correction that only undoes added edges. The unprotected fraction of geometric faces is at most 1-m(m-1)/(n(n-1)), regardless of the density of vacancies.

Choose l and r tending to infinity while k=o(m), e.g. l=floor(log_2(m)/4), r=floor(m^(1/4)) for sufficiently large m. Then q=o(1), k=o(m), r→∞, and the construction preserves every cofinal limiting pair (p,v). For each fixed vacancy price it also preserves the limiting normalized priced score. Thus even if a positive-vacancy maximizing limiting pair exists, it can be represented by normalized near-optimal graphs where no bounded deletion repair fills ANY vacancy on data-data faces, although those faces comprise 1-o(1) of the ambient faces. In fact the threshold of prohibited deletion sizes can grow like any prescribed r=o(m) by taking S→∞ sufficiently slowly with rS=o(m).

This is a limitation on attempts to derive bounded profitable vacancy-filling repairs from positive vacancy and normalized near-optimality alone. It does **not** establish absolute near-optimality on the 2^(n-1) scale required by the latest adaptive packing theorem, nor exclude profitable repairs concentrated on guard directions or repairs with growing deletion sets. It does not prove or disprove the existence of low-vacancy global extremizers. The unrestricted CofinalSparseWitnesses remains open. No new Lean certificate or publication is claimed.

## Replay

The literal replay constructs actual graphs, checks endpoint symmetry and every geometric square, exact syndrome-neighbour counts, exact edge and protected vacancy formulas, all missing data-edge mixed blockers and dangerous exposures, and pairwise edge-disjointness of blocker triples. All Q2 and Q3 source graphs are exhaustive; Q4 sources are sampled. Larger guard parameters are tested on selected Q2 inputs. This replay tests the construction, not the asymptotic conclusion by extrapolation.

## Quantitative limitation at absolute near-optimality

The construction has guard directional density (2S-3)/(S(S-1)), strictly below one half for S>=4. Replacing ALL guard directions by alternating row parity, leaving every data edge unchanged, is square-free and clears all guard-involving vacancies by the exact row-replacement theorem. Its cardinality increase, divided by 2^(n-1), is exactly

    k/2 - 2r(2S-3)/S = r(S-2)(S-3)/S.

Thus at any fixed nonnegative vacancy price the absolute deficit of J is at least this quantity in crossing-site units. It tends to infinity in the stated asymptotic construction. The distinction from the absolute near-optimal facets is therefore essential, not merely an unproved stronger property of this example. New routes need to exploit the ability of global extremality to rule out such low-density guard directions, or develop a construction with much cheaper shielding.

The canonical BlockerSupport.lean candidate formalizes a graph-level support lower bound using the actual cube flip and C4-free predicate. It proves that every transverse blocker of an edge inserted into a square-free output forces a distinct vertex of deletion support. The full syndrome construction and exact physical deletion bound above remain written mathematics and literal replay; the new Lean candidate requires a pinned compiler verdict.
