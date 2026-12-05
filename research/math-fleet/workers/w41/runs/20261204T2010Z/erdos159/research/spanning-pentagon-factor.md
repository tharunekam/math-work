# A spanning pentagon factor preserves the difficulty of the Ramsey bound

Assume a finite triangle-free and four-cycle-free graph H has n≥1 vertices and independence number a. There is a finite triangle-free and four-cycle-free graph K admitting a partition into induced pentagons with

    |V(K)| ≥ n,       α(K) ≤ 1280 a.

In fact n and |V(K)| are within absolute constant factors. Consequently a uniform fixed power saving for all graphs with a spanning pentagon factor would give the same exponent on all triangle-free four-cycle-free graphs. The exact canonical reduction R2 then yields the Erdős 159 Ramsey bound. The construction uses no assumption about pentagons in H.

## Bounded degree on a large induced part

A four-cycle-free graph has at most one common neighbor per pair of distinct vertices, so ∑_v d(v)(d(v)−1)≤n(n−1). Cauchy–Schwarz implies that the average degree is at most √n+1. Keep the induced graph H' on vertices of degree at most 2(√n+1) in H. Its order h is at least n/2 and its maximum degree Δ satisfies Δ²≤16n≤32h. Take the disjoint union J of 256 copies of H'. Its m=256h vertices satisfy m>4Δ²+2, also if h=1.

## Relabeling edges

For graphs A,B on the same m vertices, if m>2Δ(A)Δ(B)+2, some relabeling of A shares no edge with B. Choose a relabeling minimizing the number of common edges. If xy is common, choose z outside {x,y}, the B-neighbors of all A-neighbors of x, and the A-neighbors of all B-neighbors of x. At most 2+2Δ(A)Δ(B) vertices are forbidden. Swap x and z in A. All transported edges from x to z avoid B, and all transported edges from z to x avoid B, except that an edge xz simply retains its original status. Other edges retain their status. The common edge xy disappears. This contradicts minimality.

Apply the lemma to pack a second copy of J against one, and then a third against the union of the first two. Write the resulting pairwise edge-disjoint relabelings on [m] as A,B,C.

## The five layers

On [m]×(ℤ/5ℤ), put horizontal copies A,B,A,B,C in consecutive layers. Add all vertical edges joining (x,i) to (x,i+1). The five vertices above each x form an induced pentagon, and the pentagons partition all vertices.

Every triangle or four-cycle consisting solely of horizontal edges would already lie in H'. A cycle consisting solely of vertical edges is contained in one pentagon. In a mixed cycle of length at most four, projecting its vertical steps to ℤ/5ℤ shows that there must be two vertical steps, in opposite directions. If these steps are consecutive cyclically, they backtrack on the same vertical edge. A simple mixed cycle therefore would have to be a rectangle with identical horizontal edges in adjacent layers. These edge sets are disjoint. Thus K contains neither a triangle nor a four-cycle.

Every independent set takes at most 256a vertices from each horizontal layer. Hence α(K)≤1280a. Also |K|=1280h≥640n. Replacing a by 1280a absorbs only an absolute coefficient in any fixed nonnegative power. If a Ramsey saving is originally stated with exponent 2−ε<0 one may first reduce ε to at most 1.

A maximal vertex-disjoint pentagon packing in H leaves a pentagon-free induced graph, hence at most a(⌊√a⌋+2) uncovered vertices by the pinned triangle-free order theorem. The construction here shows that even covering every vertex by such a packing, with zero uncovered vertices, does not resolve the unrestricted power saving. Additional constraints on how the pentagons interact are necessary for that strategy.

## More general factors

The same proof uses any fixed finite nonempty triangle-free and four-cycle-free graph F as fiber. Assign a proper coloring to its vertices, pack enough pairwise edge-disjoint copies of J for the horizontal layers, and join layers at the same coordinate along every edge of F. The number of copies of H' in J can be chosen as a constant depending only on F, large enough to pack its colors sequentially. In a mixed triangle or four-cycle, three vertical steps cannot return to the original coordinate after a single nonloop horizontal edge. Two vertical steps must backtrack in the projected fiber, yielding the same rectangle obstruction. Thus every vertex belongs to an induced copy of F in the resulting spanning F-factor and the order and independence comparisons have constants depending only on F.

## Minimum degree and edges on the factor

One can require the horizontal graph H' to have minimum degree at least floor(n/(4a)). Indeed the degree calculation gives average degree ≤√n+1/2. First keep the at least n/2 vertices of degree at most 2√n+1. While a vertex has remaining degree below t=floor(n/(4a)), select it and delete its closed remaining neighborhood. The selected vertices are independent and each selection removes at most t vertices, so at most at≤n/4 vertices disappear. The final graph H' has h≥n/4, maximum degree Δ≤3√n and minimum degree at least t. Hence Δ²≤36h and m=256h still suffices for the three relabelings. In this variant |K|≥320n, α(K)≤1280a and its minimum degree is at least t+2.

Each vertical factor edge, between (x,i) and (x,i+1), lies in exactly one purely vertical pentagon. Every mixed pentagon through it uses exactly one more vertical edge between the same two layers. The two horizontal segments then have lengths one and two. Both must have positive length, since consecutive reversing vertical moves backtrack. For each horizontal neighbor y of x in one of the layers, there is at most one length-two path from x to y in the other layer, by four-cycle exclusion. Thus the total pentagon load of this edge is at most 1+2Δ. Since a horizontal layer has an independent set of size 256α(H') and Δ≤α(H') by triangle-freeness, its load is at most 1+α(K)/128. Enlarging the constant number of disjoint copies reduces this coefficient arbitrarily. Therefore a spanning pentagon factor all of whose edges lie in O(α(K)) pentagons, together with a minimum-degree core, still permits this transfer from every bad graph.

More generally, replace the pentagon fiber by a finite bipartite C₄-free graph F of regular degree s. Only two horizontal relabelings are required. Each vertical edge belongs to no purely vertical pentagon, and mixed pentagons again have two vertical steps on that same fiber edge and horizontal lengths one and two. Thus every vertex has at least s incident edges of load at most 2Δ. This applies for unbounded s with subpolynomial order distortion. For instance, choose a prime s between (log(2+n))^r and twice that quantity for a fixed integer r≥1 (enlarge constants for small n). Take F as the bipartite incidence graph of the s² points and s² nonvertical affine lines over the field of s elements, where distinct points share at most one line. It is s-regular, C₄-free and has 2s² vertices.

This construction has order within constant multiples of s²n and independence number at most 512s²a. Each vertex has s incident edges of load ≤2Δ. Because log(2+α(K))=O_r(log(2+n)), choosing a sufficiently large constant in the lower threshold for s ensures s≥(log(2+α(K)))^r. Were a bound |K|≤A α(K)^(2−ε) proved for graphs satisfying this many incident edges of load at most α(K), it would give n≤O_r(a^(2−ε) polylog(2+n)) for H. Since n≤a(1+a) for triangle-free graphs by greedy coloring and the degree bound, the factor can be absorbed into a^(ε/2) for large a. Therefore the resulting property would suffice for a root power saving. It does not require that most incident edges have low load.
