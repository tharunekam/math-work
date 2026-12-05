# Uniform sparse halves on the registered Vega family

Let d ≥ 2 and use the indexing of the registered Erdős 128 Vega reduction. There are 3d−1 core vertices and eight exterior vertices, hence N=3d+7. Give each vertex capacity 1/N. Among vectors with total mass 1/2, bounded coordinatewise by these capacities, the minimum unordered edge weight is at most **3/169**. For d=2 the minimum is exactly 3/169. Thus the constant is sharp for the uniform family. The official objective uses ordered adjacency and has twice these values. This result concerns equal capacities. The W113 parent quantifies over arbitrary admissible weights.

## A half for every d

Work in units of one cluster, so a full coordinate has weight 1. Select the exterior vertices t2, t5 and t6. They span just t2–t6. Select the first L=(3d+1)/2 units of the consecutive core prefix, taking half the final vertex when L is a half-integer. The selected mass is 3+L=N/2. Since L≤2d, every selected core vertex lies in one of the first two blocks. Only the third core block is joined to t2 or t5, and t6 has no core neighbors. This gives zero cross edges.

Two selected core vertices with indices p<q are adjacent exactly when q−p≥d, since q−p≤2d−1. An integral prefix of length d+j therefore has j(j+1)/2 core edges. The contribution of a partially selected final vertex interpolates linearly between the two successive integral values. Writing e=1 for even d and e=0 for odd d, the **unnormalized unordered cost** including the exterior edge is

    F(d) = (d² + 4d + 11 + e) / 8.

The normalized cost is F(d)/N². For d≥2,

    24(3d+7)² − 169(d²+4d+12) = (d−2)(47d+426) ≥ 0.

Hence F(d)/N²≤3/169<1/50, strictly below 3/169 for d>2. The same construction applies to all equal integer blow-ups. If the target half size is not integral, round down the one partial cluster to obtain exactly floor(|V|/2) vertices. Removing a fractional portion can only decrease the edge count.

## Sharpness at d=2

For a simple graph, fix all weights other than two nonintegral coordinates x and y, and vary these two with x+y fixed. Its unordered edge count is a concave quadratic on the feasible segment: the coefficient of x² is −1 if the two vertices are adjacent and 0 otherwise. At least one endpoint has cost at most the starting value, and at that endpoint at least one more coordinate is 0 or 1. Iterating yields a minimizing vector with six whole vertices and one half vertex. The endpoint count is C(13,6)·7=12,012.

The exact enumeration in uniform_vega.py uses four times the integral edge count of the six-set plus twice the number of its neighbors at the half vertex. Every endpoint has this doubled-occupancy edge count at least 12, and 76 attain 12. The displayed prefix has doubled occupancies (2,2,2,1,0; 0,0,2,0,0,2,2,0). Its squared mass denominator is 26². This proves the minimum is 12/26²=3/169. The accompanying JSON contains the complete histogram.

## Minimum degree and the 2025 conference result

César Bispo’s 2025 talk *A step toward the Sparse Half Conjecture for blow-ups of Vega graphs* reports the conjectured conclusion for triangle-free graphs subject to minimum degree greater than n/3 and an independence restriction. The abstract gives no numerical independence cutoff. In the original 68-page thematic-session program this is talk 9 on printed page 16, PDF page 17. The original PDF is 1,701,833 bytes, SHA-256 ebd65951349f833d45b937fade7ee84088fa80ed806f45bad947d0278bd0fd0a. [Official conference book](https://sbm.org.br/jointmeeting-mexico/book-of-abstracts/) · [Thematic program](https://drive.google.com/file/d/1V-0VlQBLPmq7SJoScCqNkbQmIeNeOE1D/view)

For d=2 the uniform vector satisfies every W113 pentagon-light premise. All 13 weights are positive and tied. The core mass is 5/13. The three exterior order comparisons hold with equality. The graph has 28 edges, so its full ordered energy is 56/169 and exceeds 4/25. Its independence number is 5, giving 5/13<2/5. Its minimum normalized degree is 4/13<1/3. Equivalently, doubling each cluster gives an ordinary 26-vertex graph of minimum degree 8, independence number 10 and minimum 13-set edge count 12. The minimum-degree premise of the conference result therefore fails on an actual member of the registered, strictly sub-2/5-independent domain. This example satisfies the sparse-half conclusion itself. [Unstratified registered source](https://github.com/lefttosolve2/open-math-agents/blob/25c248ed94754e6a5aefc04211cdee17c6ff7b8c/reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.lean)

More generally, every Vega_d has minimum degree 4 and independence number d+3. The two exterior apices each have degree 4. A core vertex has d core and two exterior neighbors. A hexagon vertex has its two cycle neighbors, one apex, and at least d−1 core neighbors. Any nonempty independent set in the core lies in a cyclic interval of length d. Indeed, about a chosen member the permissible clockwise and counterclockwise offsets are each at most d−1. Their two largest offsets have sum at most d−1, since a sum from d through 2d−2 would give an adjacent pair. The only independent four-sets of the exterior are {t1,t3,t5,t6} and {t0,t2,t4,t7}. Without an apex the hexagon contributes at most three. With one apex the other three vertices have to be its nonneighbors on the hexagon. Every core vertex has a neighbor in each of these two four-sets. Hence an independent set meeting the core has at most d+3 members; the first entire core block together with {t1,t5,t6} attains this bound. The ratio (d+3)/(3d+7) tends to 1/3 while 4/(3d+7) tends to zero.

## Reproduction

Run `python uniform_vega.py`. The program counts all independent subsets of the 13-vertex graph, checks all 12,012 extreme half vectors, and independently verifies the displayed construction against the registered adjacency for d=2 through 100. The all-index bound follows from the algebraic argument above. This is supporting research on the active claim; it creates no independent submission or claim of priority.
