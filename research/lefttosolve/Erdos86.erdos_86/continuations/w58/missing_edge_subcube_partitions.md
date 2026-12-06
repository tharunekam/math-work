# Square-free graphs whose missing edges form coordinate subcubes

Let \(H\) be a spanning subgraph of a Boolean cube. Suppose every square contains zero, two parallel, or three retained edges. The maximum numbers of edges in this class through dimension seven are
\[
         1,\quad 3,\quad 9,\quad 24,\quad 52,\quad 120,\quad 280.
\]
In dimension eight the maximum is at most \(619\), so in every dimension \(n\ge8\) the density is at most \(619/1024\). The dimension-eight assertion is an upper bound. The unrestricted square-free problem permits both additional types, a one-edge square and an adjacent pair of edges.

## Equivalence with a tiling constraint

At a vertex label its missing directions by \(M(x)\). If the \(i\)-edge is missing, then \(M(x)=M(x+e_i)\). Indeed for any other missing \(j\), the \(ij\)-square at \(x\) has two adjacent missing sides. It must be wholly empty. Apply the same observation at the other endpoint for the converse. By following missing edges, the component at \(x\) is therefore exactly the coordinate subcube with free directions \(M(x)\). All edges between different components are retained.

For two subcubes define their separation to be the number of coordinates they fix to opposing values. Distinct cells of a partition have positive separation. The graph of edges crossing between cells is square-free if and only if no two cells have separation two. For the forward direction choose closest vertices of such a pair. They occupy opposite corners of a square; the two separating directions are fixed on both cells, so all four sides cross. Conversely the diagonal vertices of a full square lie in distinct cells, since a cell containing both would contain the entire square. If the two cells had separation one, with axis \(i\), at least one of the two diagonal cells would be free in the other square axis \(j\) unless both fixed \(j\) to opposite values. Thus a side in direction \(j\) would be internal, contradicting a full square. Finally, in any subcube partition two adjacent internal edges belong to a single cell, so all four sides of that face are internal. This accounts for the exclusion of one-edge and adjacent-two faces.

On a uniform vertex, the degree is the codimension of its tile. Tile lists therefore determine exact edge counts.

## Exhaustive small cubes and the six-dimensional gluing

The replay generates every partial coordinate assignment \((S,b)\), with \(b\subseteq S\). Two proposed tiles conflict if they overlap or have separation two. To enumerate partitions choose an uncovered vertex with fewest still-eligible containing tiles and branch on that list. The numbers of labelled partitions in dimensions 1 through 5 are respectively \(2,7,54,973,36066\). In dimension five the coordinate permutations and flips give 51 orbits.

In dimension six fix the last coordinate and let \(P,Q\) be the two labelled five-cube partitions. A tile crossing this coordinate must be common to both; an arbitrary subset of the common tiles can be declared spanning provided the following check holds. For any lower/upper pair of nonspanning tiles of separation one in the five old coordinates, the new coordinate supplies a forbidden second disagreement. Require a spanning endpoint for each such pair. All other tile pairs are already admissible, either by a single-layer check or by adding the new separating coordinate. This is an exact reconstruction including every labelled tiling.

It suffices to enumerate representatives \(P\) and every labelled \(Q\), weighting by \(P\)'s orbit size. Both-noncommon forbidden pairs discard the tuple. A common member facing a noncommon tile at separation one must span. The remaining nonspanning common tiles form any independent set in their separation-one graph. Its spanning tiles remove their total volume from the 32 possible vertical edges. This gives 2,654,947 labelled six-cube graphs, exactly 1,920 of them with 120 edges. The next edge counts are 112 and 110. The receipt records the full histogram.

## The gap in dimension seven

By averaging its six-dimensional facets, a seven-cube member has at most 280 edges. If a seven-cube has at least 260 edges, one of its fourteen facets has at least \(\lceil 6\cdot260/14\rceil=112\) edges. The preceding census gives seven lists of spanning and nonspanning boxes for a facet with at least 112 edges, up to the symmetries already removed. This includes repeated classes and covers all choices.

For each such facet \(P\) enumerate every subset of its tiles as possible spanning cells. Their volume fixes the number of vertical edges. In the other facet include precisely these spanning cells and fill the remainder by exact cover. Discard any candidate meeting a fixed cell, separated by two from a spanning or selected tile, or separated by one from a nonspanning tile of \(P\). The only pruning of an entire span choice uses the proved six-cube upper bound 120 on the opposite facet. Among all configurations reaching 260, every one has exactly 280. Independently rebuilding the actual graphs verifies their square types and degree multiset. In particular each maximizing seven-cube has 112 degree-four and 16 degree-seven vertices. The receipt includes explicit seven-bit tile lists and their physical face counts.

## The dimension-eight bound and a robust consequence

Let \(E\) be the edge count in \(Q_8\) and \(t\) the number of its maximizing seven-dimensional facets. At a vertex of degree \(D\), deleting a coordinate changes its degree to \(D-1\) or \(D\) according as that edge is retained or missing. A maximizing incident facet requires one of the values \(4,7\). If \(D=4,5,7,8\), there are at most \(4,5,1,8\) such facets respectively. In every other case there are none. In particular the number of maximizing facets through each vertex is at most its degree. Summation gives \(128t\le2E\). Facet averaging also gives \(E\le640\); equality would require all 16 facets maximizing, inconsistent with \(t\le10\). Thus \(t\le9\). Every other facet has at most 259 edges. Each edge is on seven facets, giving \(7E\le9\cdot280+7\cdot259=4333\) and \(E\le619\). Averaging coordinate eight-cubes proves the all-dimensional bound.

For an arbitrary square-free input let \(\delta\) be the fraction of squares with exactly one edge or two adjacent edges. A random eight-face has one of these obstructions with probability at most \(1792\delta\). Hence
\[
       p\le {619\over 1024}+
          \left(1-{619\over1024}\right)\min(1,1792\delta).
\]
In particular the hereditary bound persists along sequences with a vanishing fraction of the two excluded types.

## Improved bound on growing cubes

Every maximizing seven-cube has 112 of its 128 vertices at degree four. Sample a uniform root in \(Q_n\) and a uniform seven-element set of axes. Given the root degree \(D\), the degree on this face is hypergeometric with parameters \((n,D,7)\). Thus, writing \(t_n\) for the probability that a uniform seven-face maximizes and \(q_n=\max_{0\le k\le n}\binom{k}{4}\binom{n-k}{3}/\binom n7\), we have \(7t_n/8\le q_n\). The same test on an arbitrary square-free graph counts only seven-faces satisfying the two forbidden-pattern conditions. The exceptional probability of a seven-face with any forbidden square is at most \(672\delta\). Giving each exceptional face the full host edge count yields
\[
  p\le {259+24q_n\over448}
        +{189\over448}\min(1,672\delta).
\]
This estimate also follows by drawing the seven axes with replacement, conditioning on no collision. The collision probability is at most \(21/n\), uniformly in \(D\). Therefore \(q_n\to35(4/7)^4(3/7)^3\), since the binomial probability of four successes is maximized at success probability \(4/7\). For growing square-free cubes with \(\delta\to0\),
\[
     \limsup p \le {259+840(4/7)^4(3/7)^3\over448}<0.594 .
\]


## A seven-coefficient certificate for the six-cube

For integer degrees \(j=0,\ldots,6\) put
\[
        1000w_j=(0,318,635,596,683,342,570)_j.
\]
Every member of this class on \(Q_6\) satisfies \(p\le\mathbb E_x w_{\deg(x)}\). The exact enumeration above gives only 119 distinct histograms. To recover them during gluing, include from each tile in both parent layers its volume at index one plus its old codimension. For every spanning tile move twice its volume down by one index. The checker verifies \(\sum_j N_j(6000w_j-1000j)\ge0\) directly on every histogram, in integers. Its minimum is zero. Numerical optimization suggested the weights; the proof uses only these integer inequalities.

On a rooted six-face of a uniform \(M\)-cube, conditional on ambient degree \(d\), the expected weight is
\[
     \sum_{j=0}^6 w_j\,{\binom dj\binom{M-d}{6-j}\over\binom M6}.
\]
For \(M=4096\), the largest numerator after clearing \(1000\binom M6\) is \(3727671409592909905528\), attained at \(d=2264\). Hence in every dimension \(n\ge4096\), by averaging over \(4096\)-faces,
\[
 p \le {3727671409592909905528\over6534856347522607104000}
   =0.570428975230050\ldots .
\]
For an arbitrary square-free graph the failure cost on an exceptional six-face is at most \(\max_j(j/6-w_j)=737/1500\). It is exceptional with probability at most \(240\delta\), where \(\delta\) again counts the one-edge and adjacent-two face types. Thus the same bound with an added \((737/1500)\min(1,240\delta)\) holds without the partition hypothesis.
