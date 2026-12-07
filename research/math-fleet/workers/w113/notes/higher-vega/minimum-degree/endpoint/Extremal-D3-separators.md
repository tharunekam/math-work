# The extremal minimum-degree separators of the third and fourth neighbourhood properties

For \(j\ge1\), a graph has \(\mathcal D_j\) when, for each \(1\le m\le j\), every sequence of \(3m\) vertices, with repetitions allowed, has a common neighbour of at least \(m+1\) of its positions. Łuczak, Polcyn and Reiher proposed the existence of a finite maximal triangle-free graph satisfying \(\mathcal D_3\) and failing \(\mathcal D_4\). A published formal proof uses the Clebsch graph. The classification below concerns the largest minimum degree at which a separator can occur.

**Classification.** Every finite maximal triangle-free graph with \(\mathcal D_3\), without \(\mathcal D_4\), and with minimum degree at least \(n/3\) is a proper blow-up of **one** explicit point-determining 16-vertex graph. There are two positive integer parameters \(a,b\). Eight fibres have size \(a+b\), four have size \(a\), and four have size \(b\). Conversely every such graph is maximal triangle-free, four-chromatic, regular of degree \(n/3\), has independence number \(n/3\), and satisfies exactly the claimed separation. Interchanging parameters may give the same isomorphism class; the parametrisation covers every graph. The order and exact minimum number of edges in a half are
\[
       n=12(a+b), \qquad
       \min_{|S|=n/2} e(S)=2(a+b)^2+ab .
\]
The normalized maximum within the entire family is \(1/64\), attained exactly when \(a=b\). The first example on 24 vertices has an eight-regular graph and a twelve-vertex half spanning exactly nine edges.

| Fibre size | Four or eight type indices |
|---|---|
| \(a+b\) | 0, 3, 4, 7, 8, 11, 13, 15 |
| \(a\) | 2, 6, 9, 12 |
| \(b\) | 1, 5, 10, 14 |

Indices start at zero in the following sequence of twelve-bit masks.
~~~text
30, 156, 180, 204, 225, 1217, 1224, 1546, 1601, 1793, 1794, 2100, 2322, 2337, 2352, 2818
~~~
Two distinct types are completely joined exactly when their bit masks are disjoint. The rows on this occupied 16-type support are distinct. The twin fibres are thus intrinsic to the graph.

## Why the classification is exhaustive

For \(\delta\ge n/3\) a failed \(3m\)-slot sequence makes every vertex adjacent to exactly \(m\) of its slots, by summing the slot degrees. Each landmark consequently has degree exactly \(n/3\). The graph on slot positions is \(m\)-regular, even when positions repeat, because a physical vertex has no self-loop. For odd \(m\) the degree sum \(3m^2\) would be odd. Thus at the closed threshold \(\mathcal D_2\) and \(\mathcal D_3\) coincide. Above it every \(\mathcal D_m\) holds by strict incidence counting.

Suppose now that \(\mathcal D_3\) holds but \(\mathcal D_4\) fails. The twelve positions of a witness have a four-regular triangle-free slot graph. The [complete twelve-slot census](Tight-six-cycle-obstruction.md) leaves twelve labelled representatives up to isomorphism. Compatibility with triangular saturation rules out five. Four others already force a six-slot obstruction, contradicting \(\mathcal D_2\). The separately verified reductions for [class 4](Class-four-forced-six.md) and [class 5](Class-five-forced-six.md) give six-slot obstructions too. In class 5 two required common-neighbour types complete a tight six-cycle with four landmarks. In class 4 either six old landmarks work or a forced edge between optional types supplies two new vertices of a tight six-cycle. Thus only class 6 remains.

In class 6 the twenty allowed types have triangle-free disjointness graph. Maximality completely specifies physical adjacency between types. The exact marginal and degree equations leave [23 possible positive supports](Twelve-slot-class-six.md). For each, we exhaust the multisets of six occupied types. A missing \(\mathcal D_2\) witness exists on 21 supports. The two survivors have optional masks 85 and 170. They have isomorphic quotients. One explicit map from the first type order to the second is the permutation
~~~text
3, 4, 2, 1, 0, 10, 11, 13, 12, 15, 14, 5, 7, 6, 8, 9
~~~
which preserves all adjacency bits and carries the pair of marginal corners onto the other pair. Each surviving region is exactly a segment. On multiplying capacities by twelve its endpoint vectors have entries zero or one, with eight common ones and four private ones each. For \(0<t<1\) the three capacities are \(1,1-t,t\). All neighbour masses are exactly four at both endpoints and hence everywhere on the segment. For a finite proper blow-up the private fibre sizes give integers \(a,b>0\); the common fibres then have size \(a+b\). Conversely the row conditions and the \(\mathcal D_j\) properties depend only on the positive type support and the degree constraints just checked. The twelve mandatory landmarks continue to witness failure of \(\mathcal D_4\).

The independence number on the unnormalized twelve-mass scale is exactly four. In an independent set one may take each occupied fibre completely. Its total mass is affine in \(t\), all independent sets have mass at most four at both endpoints, and an independent set attains four on the entire segment. The 16-type graph has chromatic number four, as checked by its independent-set census. Every proper blow-up has this same chromatic number.

## Exact half profile

Normalize the total capacity to twelve and the required half to six. For a full-fibre set \(S\) and a possible pivot \(j\notin S\), the remaining mass \(r=6-w(S)\) must satisfy \(0\le r\le w_j\). This gives a closed rational interval in \(t\). The cost is the quadratic
\[
     e_w(S)+r\sum_{i\in S,\ i\sim j}w_i .
\]
Two-coordinate transfers show that the minimum over all halves is attained by one of these policies. The exact checker obtains 329,280 feasible full-set and pivot policies and 1,614 distinct interval-tagged cost polynomials. It substitutes each feasible interval and subtracts \(2+t-t^2\). It evaluates the difference at both endpoints and, if its quadratic coefficient is positive, also at the stationary point when interior. All resulting values are nonnegative. The full-fibre set \(S=\{1,3,4,5,6,7,8,9\}\) always has mass six and attains \(2+t-t^2\) identically. Dividing by 144 or rescaling to \(t=b/(a+b)\) proves the two asserted formulas. This realizing half is already integral for all integer fibre sizes.

## A sparse-half theorem at the closed endpoint

If a finite triangle-free graph \(G\) satisfies \(\delta(G)\ge n/3\) and every six vertex positions have one vertex adjacent to at least three, then \(G\) has a set of \(\lfloor n/2\rfloor\) vertices inducing at most \(n^2/50\) edges. The six-position hypothesis allows repeated vertices. The statement applies equally if some maximal triangle-free completion of \(G\) satisfies that hypothesis.

Indeed, saturate \(G\) by adding edges. The property on six positions persists, and odd-slot failures with \(m=1,3\) are impossible. If the maximal graph has \(\mathcal D_4\), the strong Brandt–Thomassé theorem gives a proper Andrásfai or Vega blow-up. Apply the Andrásfai sparse-half theorem or the closed weighted Vega degree theorem. Otherwise the present classification gives the stronger bound \(n^2/64\). Edge deletion preserves all these upper bounds. Thus every still-possible counterexample at the exact degree threshold has a six-slot witness in every maximal completion; it lies in the nine-part family of tight six-landmark graphs. For a four-chromatic \(G\) under the same six-position hypothesis, the quantitative Vega gap improves the conclusion to \(359977n^2/18000000\).

In particular, among maximal triangle-free graphs at or above the threshold with \(\mathcal D_2\), having order indivisible by twelve, having a vertex of degree above \(n/3\), or having independence number above \(n/3\) each rules out the exceptional family. The graph is then a proper Andrásfai or Vega blow-up.

The original separation question and the closed-threshold colouring theorem have independent prior resolutions. The result here classifies all separators at maximum possible minimum degree and gives each of their exact sparse-half minima. See [Łuczak, Polcyn and Reiher](https://arxiv.org/abs/2406.10745), the [Clebsch separation record](https://www.trureturing.org/research/luczak-polcyn-reiher-conjecture-5-3/), and [J. Li and X. Li on closed-threshold four-colourability](https://arxiv.org/abs/2609.24097).

Run the twelve-slot class-6 replayer followed by `python3 verify_d3_separation.py`. The second verifier cross-checks the quotient isomorphism on its degree segments and computes the complete polynomial comparison afresh.