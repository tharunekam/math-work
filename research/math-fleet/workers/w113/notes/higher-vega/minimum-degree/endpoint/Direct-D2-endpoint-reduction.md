# A direct test for the six-landmark reduction at minimum degree one third

Let \(G\) be a finite triangle-free graph of order \(n\) with minimum degree at least \(n/3\). Take any maximal triangle-free completion \(H\) on the same vertices. At least one of the following conclusions holds.

1. \(H\) is a proper Andrásfai or Vega blow-up.
2. \(H\) is a blow-up of the sixteen-vertex separator. Its two positive integer fibre parameters \(a,b\) give \(n=12(a+b)\). There is an integral half with \(2(a+b)^2+ab\le n^2/64\) edges.
3. **In the original graph \(G\)** there are six distinct vertices inducing a cycle. Each has degree \(n/3\), and every vertex of \(G\) has exactly two neighbors among the six.

The sparse-half conclusions for the families in the first two cases persist under deleting edges. In particular, a counterexample at the closed degree threshold has the six-landmark structure in the third case for every choice of maximal completion. The cycle alone is insufficient for that conclusion. The proof needs the equality for every physical vertex.

## Passing from a failed property to a physical cycle

For a sequence of \(3m\) vertices, count incidences with its positions, retaining repetitions. If each vertex sees at most \(m\), the count is at most \(mn\). The sum of the slot degrees is at least \(mn\). Thus every vertex sees exactly \(m\) positions and each slot has degree \(n/3\). The graph on the positions, joining positions whose original vertices are adjacent, is simple, triangle-free and \(m\)-regular. Its degree sum \(3m^2\) precludes odd \(m\).

Write \(\mathcal D_j\) for success on every sequence of length \(3m\), \(1\le m\le j\). Thus \(\mathcal D_2\) and \(\mathcal D_3\) coincide at the threshold. Failure of \(\mathcal D_2\) forces a two-regular triangle-free graph on six slots. It must be \(C_6\). The six cyclic open neighborhoods are distinct, so the six physical vertices are distinct. The equality argument pins **each** landmark degree to \(n/3\) in \(H\). Since its degree in \(G\) was already at least \(n/3\), every edge in \(H\) incident to any of the six was already in \(G\). The induced cycle and the two-of-six identities therefore hold in \(G\).

If \(H\) satisfies \(\mathcal D_4\), the strong Brandt–Thomassé theorem applies. The remaining case has \(\mathcal D_2\) but a failed sequence of twelve slots, whose slot graph is four-regular and triangle-free. [Łuczak, Polcyn and Reiher, *Strong Brandt–Thomassé Theorems*](https://arxiv.org/abs/2406.10745)

## An independent census of the twelve-slot graphs

Fix root \(0\), its neighborhood \(A\) of size four and the remaining set \(B\) of size seven. \(A\) is independent. There are four root edges, twelve \(A,B\) edges and twenty-four edges in total, so \(B\) spans eight edges. Enumerate all \(\binom{21}{8}=203{,}490\) labeled possibilities on \(B\). Exactly 28,455 are triangle-free with maximum degree at most four, falling in seventeen isomorphism classes under the full seven-letter permutation group.

For each of those seventeen representatives choose the four neighborhoods of the members of \(A\) in \(B\). Each is an independent triple. Iterate over nondecreasing quadruples of triples with repetitions and require each \(v\in B\) to appear \(4-d_B(v)\) times. This gives forty completions. Every initial graph has such a rooted representation. Distinct representations can yield isomorphic unrooted graphs.

A bijection test sends the root to each candidate vertex and permutes its four neighbors. It finishes by matching the seven remaining vertices, checking every adjacency. This identifies all forty completions with precisely the twelve original representatives, with multiplicities \(3,6,6,1,2,5,3,1,2,4,5,2\). The same test separates the twelve unrooted representatives pairwise. [Original slot census](critical-landmark-census.json)

Assign to each physical vertex its four-element neighborhood among the twelve slots. It is an independent four-subset of the slot graph. Two physical vertices with intersecting types cannot be adjacent. If a vertex of type \(B'\) is not adjacent to a slot \(i\), maximality gives a common neighbor whose type is disjoint from \(B'\) and contains \(i\). When the vertex is the landmark at \(i\) itself, any one of its neighbors suffices. Repeatedly delete types failing this necessary condition. Each slot must itself have a surviving type.

Five classes, indexed \(1,2,3,10,11\), lose a required type. In classes \(0,7,8,9\), the displayed six old slots meet every surviving type in exactly two positions. In classes \(4,5\), the original forced common-neighbor and forced-edge certificates supply the six-slot sequences, possibly using new physical vertices. Their upper count of two for every physical vertex, together with the degree incidence equality, gives the same exact two-of-six property. This leaves class \(6\). [Class four](Class-four-forced-six.md) · [Class five](Class-five-forced-six.md)

## Direct support enumeration in class six

There are twenty possible four-subsets, twelve required and eight optional. The disjointness graph on all twenty is triangle-free. Thus on any occupied support two disjoint types are completely joined in \(H\). Indeed, a missing edge must have a common neighbor in a maximal triangle-free graph, which would yield a third type disjoint from both. Each individual fibre is independent.

Enumerate **all 256 subsets** of the eight optional types, without initial clipping by any fractional degree polytope. Test all six-slot tuples on each support, allowing equal positions. For a nondecreasing prefix, retain the sets of rows already hit at least once and already hit twice. A new slot is legal precisely when its neighbor set misses the latter set. This gives an exact test for a tuple with all row counts at most two. The search visited 62,662 prefix states. It supplied explicit violating six-slot multisets for 254 supports. Precisely masks 85 and 170 have no such multiset. The two resulting sixteen-vertex graphs are isomorphic; the receipt supplies the permutation and verifies adjacency and equivalence of the following endpoints. [All 254 witnesses and two survivors](direct-d2-replay.json)

Write \(A\) for the adjacency matrix of either survivor. Enumerating the \(\binom{16}{12}\) twelve-subsets finds two indicator vectors \(u,v\) with \(Au=Av=4\mathbf1\). Each has twelve ones. They have eight common ones and cover all sixteen indices. Consequently \(z=(u+v)/24\) is strictly positive, sums to one and obeys \(Az=\mathbf1/3\).

For the normalized physical fibre weights \(w\), the degree condition says \(Aw\ge\mathbf1/3\), while symmetry gives \(z^\mathsf TAw=(Az)^\mathsf Tw=1/3\). Strict positivity of \(z\) forces equality coordinatewise. Deleting vertex \(1\) on support 85, or vertex \(2\) on support 170, gives a principal minor of determinant **16**. Since \(A(u-v)=0\) with \(u\ne v\), its rank is exactly fifteen. All possible weights are therefore
\[
w=((1-t)u+tv)/12,\qquad 0<t<1.
\]
The strict inequalities follow from positivity on the private coordinates of both endpoints. For an integer blow-up each of the eight common fibres has size \(a+b\), while the four fibres private to either endpoint have size \(a\) and \(b\), respectively.

On support 85 take the full fibres with bitmask 1018, and on support 170 take bitmask 2367. Each has mass six for both \(u\) and \(v\). Its undirected edge cost is two at each endpoint and nine on the doubled midpoint \(u+v\). Hence its cost at the convex combination is \(2+t-t^2\), before dividing by \(12^2\). This proves the integral half upper bound directly from the two small exact matrices. The earlier separate 329,280-policy comparison proves this half is optimal for every parameter. [Exact separator profile](Extremal-D3-separators.md)

The branch with a tight physical six-cycle has nine candidate types, the nine independent two-subsets of \(C_6\). Two vertices whose types intersect cannot be adjacent. Mutual disjointness alone does not specify adjacency throughout this nine-part case: three such types can be pairwise disjoint. Arguments that require a cyclic-host map or a prescribed external type must establish that additional hypothesis.

## Reconstruction

Run the standalone Python checker from this directory. It uses integer arithmetic for the graph census, the six-slot tests, the two rank computations and the half costs. It also executes the original class-four and class-five checkers and compares both original output files byte-for-byte.

~~~sh
python3 -B verify_direct_d2_reduction.py > replay.json
cmp replay.json direct-d2-replay.json
~~~

The original graph census, class-four reduction, class-five reduction, geometric class-six enumeration and full separator minimum were separately rerun on their pinned data. Each reproduced the corresponding original receipt byte-for-byte, including the positive-support and rational endpoint tests omitted from the shorter classification proof above. [Standalone checker](verify_direct_d2_reduction.py) · [Independent replay](direct-d2-replay.json)
