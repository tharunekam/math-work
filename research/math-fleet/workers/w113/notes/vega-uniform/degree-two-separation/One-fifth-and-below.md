# The one-fifth transition for a balanced positive pentagon

Let \(G\) be a finite triangle-free graph with nonnegative vertex weights summing to one. Its positive support consists of five independent classes \(B_0,\ldots,B_4\), each of weight \(1/5\), with all edges between consecutive classes and no other edges. Every vertex, including a vertex of weight zero, has weighted degree at least \(d\). The range is \(0\le d\le2/5\), since the positive vertices have degree exactly \(2/5\).

At \(d=1/5\) the maximum ordinary and circular chromatic numbers are both **seven**, while the maximum fractional chromatic number is **five**. One finite graph realizes all three. Below \(1/5\), both ordinary and circular chromatic numbers are unbounded. The exact fractional supremum is \(1/d\) for \(0<d<1/5\), attained exactly when \(d\) is rational. At zero it is unbounded.

Together with [the strict-degree staircase](Circular-coloring-staircase.md), the full ordinary classification is

| Degree lower bound | Maximum ordinary chromatic number |
|---|---:|
| \(0\le d<1/5\) | Unbounded |
| \(d=1/5\) | 7 |
| \(1/5<d\le6/25\) | 5 |
| \(6/25<d\le3/10\) | 4 |
| \(3/10<d\le2/5\) | 3 |

For \(1/5<d\le2/5\), letting \(k=\lfloor1/(5d-1)\rfloor\), the maximum circular and fractional chromatic numbers are both \(5k/(k+1)\).

## A universal graph at the endpoint

Put two symbols in each class. Make a graph \(H\) on 25 two-symbol sets. The allowed sets take both symbols from one class, or one symbol from each of two distinct nonconsecutive classes. Join two allowed sets when they are disjoint.

A vertex \(v\) of \(G\) sees positive vertices in at most two classes, which must be nonconsecutive. If some class contains more than \(1/10\) of its neighborhood weight, assign \(v\) both symbols of one such class. Otherwise its degree bound forces exactly two classes, with exactly \(1/10\) in each. Fix one distinguished positive atom in each class. In each of the two classes assign the first symbol if \(v\) sees that atom, the second otherwise. Adjacent vertices have disjoint positive neighborhoods. Two chosen strict majorities cannot be in the same class, and a strict majority cannot be disjoint from a set of mass \(1/10\) there. Two disjoint sets of mass \(1/10\) in the same class partition all its positive vertices, so exactly one contains its distinguished atom. Thus adjacent vertices receive disjoint pairs in all cases. This is a homomorphism \(G\to H\).

## Ordinary, fractional and circular colorings of the 25 types

View the 25 allowed sets as the edges of a graph on ten symbols. Its pairwise intersecting edge families are contained in a star or in a triangle. Indeed, two distinct intersecting edges have a common endpoint. An edge meeting both and avoiding that endpoint must link their other endpoints. A fourth distinct edge cannot meet the resulting three triangle edges. The ten stars have size five, and the graph has twenty triangles. In particular \(\alpha(H)=5\). Give each star fractional color weight \(1/2\), covering every type exactly once. Giving every vertex dual weight \(1/5\) matches this upper bound, proving \(\chi_f(H)=5\).

For the ordinary coloring, a color class is contained in one of these thirty stars and triangles. The minimum number of containers covering all types is exactly the chromatic number. For a nonempty subset \(S\) of types, choose its least type \(v\), and minimize \(1+\operatorname{cov}(S\setminus A)\) over containers \(A\) containing \(v\). The empty set has value zero. [The exact verifier](verify_one_fifth.py) visited 656 distinct subproblems and returned minimum seven. It enumerated all 230 distinct seven-container covers and all 17,360 assignments of their vertices to available colors. Removing color names left 11,920 distinct partitions into seven independent sets. These are exhaustive since no six containers cover all types.

For each partition, fix the least color class first and identify reversal of a cyclic order. This leaves \(6!/2=360\) cyclic orders. In each order direct every edge between cyclically successive classes from a class to its successor. The resulting directed graph contains a directed cycle in **all 4,291,200 cases**. The test starts with the full first class and follows its possible neighbors around one complete circuit, repeating on the subset reached. Monotonicity gives a descending chain. A nonempty stable subset gives arbitrarily long directed paths and hence a directed cycle. Reversing or rotating the cyclic order preserves this test's outcome. The [arithmetic receipt](one-fifth-replay.json) records the masks, counts and program digest.

If \(H\) had a circular coloring of circumference \(r<7\) with adjacent points at circular distance at least one, partition the circle into seven consecutive half-open buckets of equal length \(r/7<1\). Each bucket is independent. An edge from a bucket to its successor must strictly increase the offset within the bucket by at least \(1-r/7>0\), including at the circular wrap. Thus no directed cycle of successive-bucket edges could exist. The exhaustive result proves \(\chi_c(H)=7\).

## Attaining seven in a triangle-free extension

Use the sparse lift constructed in the strict-degree paper. For a graph on \(p\) labels of independence number \(q\), it supplies a triangle-free graph \(T\) with \(N\) vertices over each label, a projection \(T\to H\), and \(\alpha(T)=qN\). For any fixed sufficiently small \(\epsilon>0\), between every \(\epsilon N\)-sized pair of subsets of adjacent parts at least one edge remains. Here take \(p=25,q=5,\epsilon<1/21\), also respecting the bounds of the lift construction.

The lift retains circular chromatic number seven. Given a putative circular coloring of circumference \(r<7\), form its seven buckets and topologically order the acyclic graph of successive-bucket arcs. Choose a most frequent bucket in each part, present on at least \(N/7\) vertices. The large-subset property makes these choices a proper seven-coloring of \(H\). For a directed edge between two successive majority buckets of distinct adjacent parts, their median topological ranks must increase. Indeed, take the top half of the first majority group and the bottom half of the second, including a median in each. Their sizes exceed \(\epsilon N\). An edge must run from the former to the latter, which would violate the topological order if the first median exceeded the second. Choosing actual median vertices ensures distinct ranks across distinct parts. A directed cycle in the induced seven-coloring of \(H\) now contradicts strict median increase. Hence \(\chi_c(T)=7\). The value \(\chi_f(T)=5\) follows from the uniform fractional-clique dual \(1/(5N)\) on each vertex of \(T\) and its projection onto \(H\).

Finally take two positive atoms of weight \(1/10\) per pentagon class, identified with its two symbols. Attach each zero-weight vertex of \(T\) to the two atoms in its label. Those atoms are independent, and adjacent lift vertices have disjoint labels. Thus the resulting graph is triangle-free, with minimum weighted degree exactly \(1/5\). It contains \(T\), and the universal homomorphism supplies the matching upper bounds for all three chromatic numbers.

## Below one fifth

Fix \(0\le d<1/5\). Choose positive integers \(N,L\) with \(N\) even and
\[
  2<N/L<3,\qquad 2L/(5N)>d.
\]
The inequalities allow a rational choice since \(d<1/5\). Scale \(N,L\) together as needed. Put \(N/2\) equal positive atoms in each of two nonconsecutive classes, so each such atom has weight \(2/(5N)\). Add one zero vertex for each \(L\)-subset of these \(N\) atoms, adjacent to its indicated atoms. Join two added vertices exactly when their subsets are disjoint. The added Kneser graph \(KG(N,L)\) is triangle-free because \(N<3L\). The full graph is triangle-free because incident labels are disjoint and each label contains only an independent set of atoms. Every new vertex has degree \(2L/(5N)>d\). The chromatic number of \(KG(N,L)\) is \(N-2L+2\), unbounded under common scaling. Since \(\chi(G)\le\lceil\chi_c(G)\rceil\), the circular chromatic numbers are unbounded as well. The Kneser chromatic number is the theorem of László Lovász, “Kneser's conjecture, chromatic number, and homotopy,” *Journal of Combinatorial Theory, Series A* 25 (1978), 319–324. [DOI](https://doi.org/10.1016/0097-3165(78)90022-5)

For \(d>0\), give the independent neighborhood of vertex \(v\) fractional color weight \(w(v)/d\). At any vertex this covers its weighted degree divided by \(d\), at least one, and total color weight is \(1/d\). To see sharpness, choose a rational \(d'=m/(5k)\) with \(d\le d'\le1/5\). Order \(k\) equal atoms from each class in five blocks, cyclically arranged in the class order \(0,2,4,1,3\). Each length-\(m\) cyclic arc of atoms meets at most two consecutive blocks because \(m\le k\), so specifies an independent set in the positive graph. The disjointness graph of the \(5k\) arcs is the circular clique \(K_{5k/m}\). Its independence number is \(m\): after translating a label to zero, all others have representatives in \([-(m-1),m-1]\), and two extreme representatives separated by at least \(m\) would be adjacent since \(5k\ge3m-2\).

Apply the sparse triangle-free lift to this disjointness graph and attach every lift vertex to its indicated arc. Its weighted degree is \(d'\). The same disjointness argument verifies triangle-freeness in the whole graph. Its lift has \(5kN\) vertices and independence number \(mN\), so \(\chi_f\ge5k/m=1/d'\). Choosing \(d'\) decreasing to \(d\) gives the required supremum. If \(d\) is rational take \(d'=d\); if it is irrational the finite fractional-coloring rational linear program has rational optimum, so no finite graph attains \(1/d\). For \(d=0\), choosing \(m=1\) and letting \(k\) grow gives unbounded fractional chromatic number too.

All constructions and upper bounds above use the degree inequality at zero-weight vertices. The attained chromatic examples can retain zero weights on their added triangle-free graphs.
