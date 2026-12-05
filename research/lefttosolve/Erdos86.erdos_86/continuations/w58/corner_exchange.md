# Two-channel cube exchanges and monotone completion in dimension four

A graph is square-free if it omits at least one edge of each coordinate square. A square is covered if it contains a retained edge. A corner exchange can change parts of two directions at once. In every dimension its optimal covered completion is computable by bipartite matching. In dimension four, these exchanges allow every square-free graph to reach a 24-edge maximum with nondecreasing edge count and with every previously covered square preserved.

## The matching formula

Write the cube as \(Q_m\times Q_2\), where the coordinates in the second factor are \(i,j\). Freeze all edges in the \(Q_m\) directions. Each edge of the four-cycle \(Q_2\) indexes a set of \(N=2^m\) parallel edges, one at each base site. Call such a set a channel. Freeze the edge indicators on any two channels and allow an arbitrary replacement on the other two. Opposite free channels give an ordinary whole-direction move. Adjacent free channels give a corner exchange.

There are \(2N\) free edge indicators. Form an auxiliary graph with one vertex per indicator. Within each channel, join indicators at neighboring base sites. Also join the two copies of each base site by a rung. This is a bipartite graph, since reversing the base parity on the second channel gives opposite colors across every rung. Every square meeting the free edges contains exactly two of them. For a square transverse to the block they correspond to a within-channel edge. For an \((i,j)\) square they correspond to a rung, even when the free edges meet at a corner of the original square.

Put the auxiliary edge in \(L\) when the other two square edges are both retained, and in \(Z\) when they are both absent. A replacement preserves square-freeness on the affected squares precisely when its indicator set \(T\) is independent in \(L\). It covers all affected squares precisely when \(T\) also meets every edge of \(Z\). All other squares keep their indicators.

For the bipartition \(U,V\), orient \(L\) from \(U\) to \(V\) and \(Z\) from \(V\) to \(U\). Join \(u\in U\) to \(v\in V\) in \(R\) if \(v\) is reachable from \(u\). The exact maximum number of retained free edges is

\[
  2N-\nu(L) \quad\text{for square-freeness},\qquad
  2N-\nu(R) \quad\text{for square-freeness and coverage}.
\]

For the second equality, \((T\cap U)\cup(V\setminus T)\) must be closed under the directed arcs. For any such set with even-side part \(A\), its odd side contains \(N_R(A)\). Conversely, taking the forward closure of \(A\) gives exactly these odd vertices and at least \(A\) on the even side. The optimum is therefore \(|V|+\max_{A\subseteq U}(|A|-|N_R(A)|)=2N-\nu(R)\) by Hall's deficiency formula. With only \(L\) arcs, the reachability graph is \(L\). The argument extends the earlier whole-direction lemma in `sequential_coverage.md` to adjacent channels.

An optimal covered exchange therefore costs at most \(\nu(R)-\nu(L)\) relative to the current square-free graph. Two opposite corners of the same block partition its four channels. Processing one corner and then the other covers every square using \(i\) or \(j\), and preserves every previously covered square. At either step an auxiliary parity class is a feasible replacement. The sum of the two matching penalties bounds the total loss. Exchanging the two full directions is another ordering on the same four channels, so the cheaper of the available orders gives a valid bound.

## The four-dimensional result

**Finite theorem.** Every square-free subgraph of \(Q_4\) admits a sequence of corner exchanges ending at a 24-edge graph. Edge counts are nondecreasing, and each face, once covered, remains covered. The following proof uses exhaustive integer computation in `corner_exchange.cpp`.

A \(Q_4\) graph contains at most 24 edges because each of the 24 faces contains at most three edges and each edge belongs to three faces. At equality each square misses exactly one edge. Missing edges are pairwise nonincident: two incident edges share a face. Hence the eight missing edges form a perfect matching. Enumerating the cube's perfect matchings and testing the one-per-face condition gives all eight maxima.

### From 21 edges upward

The checker first counts all labeled square-free graphs of each size by splitting \(Q_4\) into an ordered pair of \(Q_3\) facets. It enumerates the 2,902 admissible masks in each facet. For masks \(a,b\), a crossing set is independent in \(a\cap b\); requiring mixed coverage additionally makes it a vertex cover of the edges absent from both facets. Testing all 256 crossing sets by bitset intersection gives the first two columns below. To count covered graphs the two fixed facets must also be covered.

Separately, a reverse breadth-first search starts at the eight maxima and applies every corner replacement that weakly decreases the number of edges down to 21. Reversing such paths makes edge counts nondecreasing. A second search restricts every visited graph to be covered. Cube translations and coordinate permutations preserve move masks, edge counts and the tested face conditions. The search may therefore expand one representative of each orbit and assign its distance to every orbit member.

| Edges | All square-free | Covered | Reverse reachable via corners | Reverse reachable with coverage |
| ---: | ---: | ---: | ---: | ---: |
| 21 | 158,144 | 147,392 | 158,144 | 147,392 |
| 22 | 7,552 | 7,552 | 7,552 | 7,552 |
| 23 | 192 | 192 | 192 | 192 |
| 24 | 8 | 8 | 8 | 8 |

For an empty face at size 21, move it by a cube automorphism to the square through zero in directions 0 and 1. The remaining 28 edges split into seven disjoint squares, so each must have exactly three retained edges. Enumerating the four omissions in each square and rejecting complete faces leaves 456 possible starts. All 456 have a first corner move to a covered graph in the reverse search. Hence coverage is monotone from the initial graph as well.

| Shortest corner path length through covered graphs after the first move | Starts |
| ---: | ---: |
| 2 | 136 |
| 3 | 264 |
| 4 | 56 |

Repeating the search with only whole-direction moves reproduces the earlier 288 unreachable starts, even with empty intermediate faces allowed. One such start has the corner path

`0x1fef74dc → 0x3def74d3 → 0x3de774db → 0xbde77edb`

with edge counts 21, 21, 21, 24. Masks use direction-first order and then increasing lower endpoint, with slot zero the least-significant bit. The three moves have covered endpoints after the initial graph. Allowing both move types reduces the 456-start distance counts to 136 at distance two, 288 at distance three and 32 at distance four.

### Reaching 21 from below

Any permitted one-edge addition is a corner exchange and preserves every previously covered face. It suffices to handle inclusion-maximal square-free graphs below 21 edges. Their missing edge sets are the inclusion-minimal sets hitting all 24 faces.

The checker enumerates these sets by choosing an as-yet unhit face, branching over its still-available edges, and forbidding earlier options on later branches. Each completed hitting set follows the unique branch of its first selected available edge in that face. Each already selected edge must still have a private face containing no other selected edge. Adding more edges to the hitting set can only destroy private faces, so pruning a branch that fails this necessary condition is sound. At a leaf, coverage of every face together with a private face for every selected edge is exactly minimality.

| Edges | Maximal graphs | Strict improvement by one corner | Neutral corner then a one-edge addition |
| ---: | ---: | ---: | ---: |
| 18 | 144 | 144 | 0 |
| 19 | 17,664 | 17,664 | 0 |
| 20 | 72,192 | 64,976 | 7,216 |

There are no maximal graphs at smaller sizes. For each orbit the checker exhausts the 24 corner masks and all 256 assignments per mask, testing square-freeness and preservation of each previously covered face. The last column counts the remaining orbits, weighted by size, for which an equal-size replacement allows a legal addition. Thus a strict increase is always possible below 21 in at most two moves. Induction reaches the preceding case.

## Replay and scope

Run the following commands from this directory with a C++17 compiler. The expected output is stored in `corner_exchange.out`.

```sh
c++ -std=c++17 -O2 -Wall -Wextra -pedantic corner_exchange.cpp -o corner_exchange
./corner_exchange > corner_exchange.actual
diff -u corner_exchange.out corner_exchange.actual
```

The implementation compares the matching formula with direct enumeration on all 7,680 pinned/free-mask Q3 cases across the two coverage modes, and on 25,536 cases derived from the 456 prescribed-empty Q4 graphs. The finite graph theorem uses exhaustive search in dimension four. For unbounded dimensions the matching formula and the two-corner coverage sweep apply, while the aggregate matching loss remains unbounded by this argument.
