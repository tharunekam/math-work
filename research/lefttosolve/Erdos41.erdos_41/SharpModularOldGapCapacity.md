# Sharp maximum density of old gaps on the initial segment of a progression

Let A be an ordinary B₃ set of integers. Finite sets and infinite sets are both allowed. Fix positive integers m and H and put G={d∈[1,H] : md∈A−A}, L=|G|. The integers m, the location of the witnesses in A, and the size of A are unrestricted.

* For every H, 2L≤H+11.
* For every sufficiently large absolute H, L≤⌈H/2⌉. Every finite sum-free subset of [1,H], including all odd values and the entire upper half, is realizable as exactly G, for every m. The sharp extremal value is therefore ⌈H/2⌉ for all sufficiently large H.
* Uniformly for L≥(2/5+ε)H as H tends to infinity, either G consists entirely of odd numbers or min G≥3L−H−o(H). In particular when L≥(5/12+ε)H, either all its elements are odd or the minimum exceeds H/4. All little-oh bounds are uniform in m and A for fixed ε.

Small H can exceed the eventual maximum. The B₃ row {0,1,4} at m=1, H=4 has G={1,3,4}. These results concern progression steps through the origin. They do not give a density bound for an arbitrary translate of a long progression.

## Exact Schur geometry

The path characterization below is the Triangle Fact, Claim 1 of A. Girão, F. Illingworth, E. Powierski, M. Savery, A. Scott, Y. Tamitegama and J. Tan, *Induced subgraphs of induced subgraphs of large chromatic number* (2023), §3.1. Each old directed difference has a unique ordered pair of endpoints by the Sidon property. Write the three positive gaps of u+v=w in G as directed arcs of lengths mu,mv,mw. The first two arcs must form a two-edge ascending path whose endpoints are the endpoints of the third. Indeed, orient the third arc backwards. The equality and the B₃ property force the multiset of the three heads to equal the multiset of the three tails. A balanced graph with three directed edges and no loops is a directed three-cycle: removal of a two-cycle would leave a single loop. Thus the two positive arcs concatenate. Conversely each ascending triple of vertices in one residue class modulo m with diameter at most mH gives the two ordered Schur solutions obtained by ordering its consecutive gaps. In particular 2d∉G for every d∈G, since the positive arcs in such a path cannot be the same arc.

Let T be the largest number of vertices in a segment of H+1 successive sites of one residue class modulo m. For any nonempty set of t anchors in one such progression, or more generally in a progression of K+1 sites, add each positive md, d∈G, to every anchor except the negative endpoint of its representation. The resulting proper signed triples a+z−b lie on an interval of H+K sites of the anchor residue, with at most two representations per site. Indeed comparing two such triples as B₃ sums pins the negative vertex and the unordered positive pair. Hence (t−1)L≤2(H+K), in particular (T−1)L≤4H.

For fixed g∈G with mg=p−q, there are at most 2(T−2) ordered pairs u+v=g in G: choose their intermediate vertex strictly between q and p and the order. Also there are at most 2(T−2) positive u with u,u+g∈G. By the path characterization the third vertex for such a pair lies either below q in [p−mH,q) or above p in (p,q+mH]. Each of the two closed progressions obtained by adding the endpoints p,q contains at most T vertices. All these third vertices are different, since a given one determines u and the two ranges are disjoint.

For the latter intersection number R_g there is a stronger direct bound. All its R_g third vertices and p,q belong to the one residue segment from p−mH through q+mH, which has quotient span 2H−g. Applying the padding bound gives
$$
(R_g+1)L\le 2(3H-g).
$$
If L>H/2 then R_g≤10. For g=min G both G and G+g lie in [g,H+g], which has H+1 integer sites. Inclusion-exclusion gives 2L≤H+1+R_g≤H+11. The remaining case L≤H/2 already satisfies this estimate.

When every residue fiber has quotient diameter at most H and size t_r, the total number of ordered Schur solutions in G is exactly 2Σ_r binom(t_r,3). For unbounded fiber diameters the correct identity uses twice the number of within-fiber triples whose quotient diameter is at most H. For G={g₁<…<g_L}, the number of decompositions of g_j is at least max(0,2j−g_j−1), by intersecting the earlier entries with their reflections about g_j/2 inside [1,g_j−1]. Since g_j≤H−L+j, summing gives at least binom(max(0,2L−H),2) ordered solutions. This yields an explicit finite constraint on multiplicities of arbitrary residue lifts.

## Stability and the sharp bound

Fix ε>0 and assume L≥(2/5+ε)H. Padding gives T≤11, so the number of ordered Schur triples in G is O(H), and the number with any particular specified summand or sum is O(1). Green's arithmetic removal lemma deletes o(H) entries to leave a sum-free B⊆G, uniformly as H→∞. For example, embed [1,H] in the cyclic group of size 3H+1 so that u+v=w has no wraparound on G, and apply removal to G,G,−G, merging the three deletion sets. Put s=|B|. For large H one has s>2H/5+1. The large-sum-free-set theorem of Deshouillers, Freiman, Sós and Temkin then says either all entries of B are odd or min B≥s.

In the odd case at most ⌈H/2⌉−s odds in [1,H] are missing from B. If an even g belongs to G, then the full odd progression contains at least (H−g)/2−1 ordered pairs u,u+g and at least g/2−1 ordered representations u+v=g. Removing one odd spoils at most two pairs of either kind. The greater of the two surviving counts is at least H/4−1−2(⌈H/2⌉−s), which grows linearly when s>(2/5+ε/2)H. This contradicts the O(1) fixed-slot Schur bounds. Thus G itself consists of odd numbers.

In the other case B⊂I=[min B,H], of length ℓ≤H−s+1. For any g∈G the number of pairs u,u+g in B is at least ℓ−g−2(ℓ−s)≥3s−H−1−g. This remains a valid lower bound if ℓ−g is negative. Its O(1) upper bound implies min G≥3s−H−O(1)=3L−H−o(H). This proves the stability assertion.

If L>⌈H/2⌉ and H tends to infinity, the odd alternative is impossible and the second alternative gives min G>H/4. Every d∈G with d≤H/2 then excludes the distinct upper-half site 2d by the no-double property. Inject these low sites into the missing sites in (H/2,H], yielding L≤⌈H/2⌉, a contradiction. This is uniform in A and m. This argument gives no numerical value of the eventual absolute threshold.

## Realization and lifting tests

For finite sum-free G={h₁,…,h_k}⊂[1,H], take M>6mH and use the two sites M·4^i and M·4^i+mh_i at index i, 1≤i≤k. Every equality of triple sums first has equal high-radix sums, since the absolute error from the low parts is <M. Base four then fixes every index multiplicity, since there are at most three entries. If the numbers of upper endpoints used at the indices differ, the resulting nonzero coefficient vector has ℓ¹ norm at most three and dot product zero with (h_i). Distinct positive h_i rule out equalities of norm one and two. Norm three would say h_i+h_j=h_l, allowing i=j, excluded by sum-freeness. Thus the row is B₃. Its only positive gaps at most mH are the within-index gaps mh_i. This also realizes the empty G by taking a singleton.

More generally, suppose a set of residues R is B₃ modulo m, allowing repetitions. Choose the representatives r∈[0,m) and arbitrary nonempty sets T_r of integer quotients. Then the union of the sets r+mT_r is B₃ exactly when (i) every T_r is B₃, (ii) for r≠s the intersection of (2T_r−2T_r) with (T_s−T_s) contains only 0, and (iii) for three distinct fibers the only solution d_r+d_s+d_t=0 with d_i∈T_i−T_i has d_r=d_s=d_t=0. Here 2T means the two-term sumset T+T. Indeed any triple equality matches residue multisets, so its quotient equality has one of the three patterns 3, 2+1, or 1+1+1. In the second pattern use the Sidon property in T_r once the single s entry is pinned. Conditions (i)–(iii) are also necessary by forming the corresponding triples in the union.

References: B. Green, *A Szemerédi-type regularity lemma in abelian groups, with applications*, Geom. Funct. Anal. 15 (2005), 340–376, arXiv:math/0310476. J.-M. Deshouillers, G. A. Freiman, V. T. Sós and M. Temkin, *On the structure of sum-free sets, 2*, Astérisque 258 (1999), 149–161, Theorem 1.1. See the worker's PrimitiveDifferencePatternGrowth.md for the full signed difference adjacency.

The finite replay `node verify_modular_old_gap_capacity.js` checks the finite identities, multiplicity bounds, and two-point realizations. Its output is `{"rows":789,"cases":213030,"schur":202708,"translatePairs":202708,"heavy":5767,"shortCounterexample":174,"sumFreeRealizations":606}`.
