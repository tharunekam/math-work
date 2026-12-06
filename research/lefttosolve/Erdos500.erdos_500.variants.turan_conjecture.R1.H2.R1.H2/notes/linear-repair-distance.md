# Minimum clean repairs of linear triple systems

Let \(G\) be a 3-uniform hypergraph on \(n\) vertices in which any two distinct edges meet in at most one vertex. Let \(H\) be a 3-uniform repair with no tetrahedron and no four-vertex set containing exactly one edge. Write \(k=|G\cap H|\) for the number of retained triples and \(a=|H\setminus G|\) for the number of insertions.

For every \(n\ge4\), the minimum value of \(|G\setminus H|+|H\setminus G|\) is exactly \(|G|\). The empty repair attains it. For \(n\ge7\), the empty repair is the unique minimizer.

## Counting and uniqueness

Two distinct triples fit in a common four-set precisely when they share two vertices. Every four-set of a linear system therefore contains at most one edge. Each edge of \(G\) extends to exactly \(n-3\) one-edge four-sets, and the extension families are pairwise disjoint. The input has precisely \((n-3)|G|\) such sets. Each changed triple can eliminate at most \(n-3\) of them. This proves the lower bound, even if repairs are only required to eliminate one-edge four-sets.

There is a stronger bound on retained edges,
\[
(n-3)k\le3a.
\]
Each four-set extending a retained triple needs an insertion. Fix an inserted triple \(t\). If \(Q\supseteq t\) originally had one retained edge \(e\), then \(e\ne t\), \(|e\cap t|=2\), and \(Q=e\cup t\). Each of the three pairs of \(t\) lies in at most one original edge. Thus \(t\) can account for at most three of the required four-sets. For a repair costing at most \(|G|\) we also have \(a\le k\). When \(n\ge7\), the two inequalities force \(k=a=0\).

The factor 3 is attained at arbitrarily large orders. Take three classes of size \(t\ge2\), indexed separately by the cyclic group of order \(t\). Use the \(t^2\) transversal triples \((i,j,i+j)\) as the host and all \(t^3\) transversals as the target. Fixing two coordinates determines the third, so the host is linear. Each target quartet has either zero or two edges. Here \(n=3t\), \(k=t^2\), and \(a=t^3-t^2\), giving equality. Only at \(t=2\) does this construction tie the all-deletion repair.

As a consequence for the registered H2 tolerance, every linear host admits the empty repair whenever \(\eta(n-2)\ge1\), with no further bound on the number of one-edge quartets. Indeed every edge uses three distinct unordered pairs, and linearity makes these sets of pairs disjoint. Hence \(3|G|\le\binom n2\), or equivalently \((n-2)|G|\le\binom n3\) for \(n\ge3\). For each \(\eta>0\) one may take any integer threshold at least \(2+\lceil1/\eta\rceil\).

## The six-vertex equality case

For \(n=6\) the construction is the four even transversals of three pairs. Adding the four odd transversals gives a clean target with eight triples. Adding all four and deleting the original four give distinct repairs of the same minimum cost.

In fact every six-vertex linear host admitting a nonempty minimum repair is this example up to relabeling. A nonempty optimum has \(a=k>0\). Each retained-edge quartet requires an insertion, and equality in \(3k\le3a\) forces every inserted triple to account for three distinct retained-edge quartets. The three pairs of this triple must each lie in a distinct retained edge. For a fixed choice of those three retained edges, their three pairwise intersections determine the inserted triple uniquely. Hence \(k=a\le\binom{k}{3}\), so \(k\ge4\).

At most two edges pass through any vertex of a six-vertex linear system, because their other two vertices are pairwise disjoint. Counting incidences gives \(3|G|\le12\). Therefore \(k=|G|=4\) and every vertex lies in two old edges. Each vertex identifies one pair of old edges and linearity makes these six pairs distinct. Identify the old edges with the four vertices of \(K_4\) and the host vertices with its six edges. The four original triples are the vertex stars of \(K_4\). Each added triple is the triangle determined by a choice of three old edges. All four triangles must be added. Together the four stars and four triangles form all transversals of the three pairs of opposite \(K_4\) edges. This also proves uniqueness of the nonempty optimum.

## Verification

The supplementary Lean sources are `W390LinearRepair.lean`, `W390LinearStability.lean`, `W390LinearDensity.lean`, and `W390ParitySix.lean`. The explicit six-vertex witness and general statements have been submitted for native kernel checking. The six-vertex isomorphism classification and the cyclic family above have mathematical proofs here.

The finite computation enumerates every labeled 3-graph through six vertices, checks pairwise linearity independently of the quartet test, computes nearest-clean distance by breadth-first search, and then checks every linear host against every clean target. At six vertices this covers 1,048,576 graphs and all \(271\cdot5784=1{,}567{,}464\) linear-host/clean-target pairs. The 30 labeled hosts with ties form the single orbit above. Every other six-vertex linear host has the empty repair as its unique optimum. For \(n\le3\) there are no quartets, so each host is already clean and is its own unique optimum.

Run `node verification/linear_host_census.mjs` from the worker’s problem directory to reproduce `verification/linear_host_census.json`.
