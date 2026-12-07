# Eight-destination rows at signed score 161

## Result

An ordinary K4-free 3-uniform hypergraph on thirteen vertices has at most 165 edges if one vertex has ordinary degree at least 37 and an independent eight-set in its link. Consequently a directed template at signed score F = E - H = 161, with H at least five and hereditary bound F12 at most 124, has every outgoing row of size at most seven.

The proof below uses graph edge deletion and elementary double counting. Two complete finite graph enumerations and a separate pruning implementation provide independent computational checks. Lean formalization of the combinatorial bridge remains pending.

## A graph potential on eight vertices

For a simple graph M on a fixed eight-set, write m for its edge count, T for the set of triples containing at least one edge of M, and Q for the set of four-sets all of whose triples belong to T. Define

    f(M) = 5|T| - |Q| - 20m.

We prove f(M) at most 34.

Suppose an absent edge uv is added. A new member of T must have the form uvx, where x belongs to neither old neighborhood. Exactly

    6 - |N_M(u) union N_M(v)|

triples are new. The family Q can only increase. If the old neighborhood union has at least two members, the increase in f is therefore at most 5*4 - 20 = 0.

Delete edges incident to vertices of degree at least three until maximum degree is at most two. Each deletion has the preceding property on readdition, since its high-degree endpoint still has at least two neighbors after deletion. Thus these deletions never decrease f.

Every remaining component is an isolated vertex, a path, or a cycle. Delete one edge from each cycle. For a cycle of length at least four, its endpoints have distinct neighbors after deletion, so the same monotonicity applies. A triangle is an isolated component at this stage. Readding its deleted edge creates five new triples and at least five new members of Q, one from the triangle together with each of the five outside vertices. Thus its increase in f is at most 5*5 - 5 - 20 = 0.

The final graph is a disjoint union of paths and isolated vertices, and its potential is at least the original potential.

## The exact path-forest value

Let the path forest have m edges and c nontrivial components. Construct one edge in each nontrivial component, then extend path endpoints one vertex at a time.

When an edge joins two previously isolated vertices and the old graph has j edges, six triples are new. A four-set containing the new edge becomes a member of Q exactly when its other pair is an old edge. Hence there are j new members of Q and the potential increase is 10-j.

When a new isolated vertex joins a degree-one endpoint, five triples are new. A new member of Q corresponds exactly to an old edge avoiding that endpoint. There are j-1 such edges. The potential increase is 6-j.

Summing the c initial-edge increments and the remaining m-c endpoint increments gives

    f = 4c + 6m - m(m-1)/2.

Every nontrivial path uses one more vertex than its number of edges. Consequently c at most m and m+c at most eight. If m is positive, c is positive, so m at most seven. The maximum potential at each possible m is

| m | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Maximum potential | 0 | 10 | 19 | 27 | 34 | 32 | 29 | 25 |

This proves f(M) at most 34 for every graph on the eight-set. Four disjoint edges attain 34.

The same edge-deletion argument on n vertices uses potential

    (n-3)|T| - |Q| - (n-3)(n-4)m

and gives path-forest value

    (n-4)c + (n-2)m - m(m-1)/2.

The eight-point specialization suffices for the result here.

## Compatible ordinary triples and a graph

Let J be a K4-free ordinary triple family on an eight-set. Let G be a simple graph whose every triangle is absent from J, and let M be the complement of G.

Every triple of J lies in T. Each member of Q must contain an omitted triple from T minus J. Every triple belongs to exactly five four-sets, so

    |Q| <= 5(|T|-|J|).

Since e(G)=28-m, the potential bound gives

    5(|J|+4e(G))
      <= 5|T|-|Q|+20(28-m)
       = 560+f(M)
      <= 594.

The quantity |J|+4e(G) is an integer. Therefore

    |J|+4e(G) <= 118.

## The thirteen-point marked link

Let v be a vertex of a thirteen-point ordinary K4-free family. Let O be an independent eight-set in its link, and let R be the other four vertices. There are 8*4+C(4,2)=38 possible link pairs outside O.

For r in R, let G_r be its link restricted to O. A triangle of G_r belongs to no ordinary triple in J[O], by K4-freeness. The preceding bound yields

    |J[O]|+4e(G_r) <= 118.

Sum over the four choices of r and divide by four. The ordinary triples with at most one vertex in R total at most 118.

If v has degree 38, every allowed link pair is present. Every triple with at least two vertices in R forms a triangle in the link of v and is absent from the ordinary family. Thus E is at most 38+118=156.

If v has degree 37, exactly one allowed link pair is missing. When it lies within R, at most eight triples of type ORR and two of type RRR can be ordinary, giving E at most 37+118+10=165. When it crosses O and R, at most three ORR triples and zero RRR triples can be ordinary, giving E at most 158.

These cases prove the marked-link bound for every degree at least 37.

## The directed row consequence

At F13=161 and F12 at most 124, every signed vertex degree is at least 37. Their sum is 483, so write them as r_i=37+s_i, where s_i are nonnegative integers summing to two.

If h_i counts incident holes, the number of forks containing i is

    C(12,2)-r_i-2h_i = 29-s_i-2h_i.

A row of size eight contributes 28 forks at its own centre. Therefore h_i=0 and s_i at most one. Its ordinary degree is 37 or 38. Its outgoing eight-set is independent in the ordinary link. When H is at least five, the ordinary total E=161+H is at least 166, contradicting the marked-link bound.

## Independent computational checks

The recursive and direct implementations enumerate all missing-edge graphs at m=4,5,6,7. They evaluate the raw quantity

    |T|-ceil(|Q|/5)+4(28-m).

Their graph counts are 20,475, 98,280, 376,740, and 1,184,040. Their respective maximum values are 118, 118, 118, and 117. Both implementations agree on every (|T|,|Q|) histogram entry.

The recursive method maintains triple-hit and quadruple-unhit counts during edge additions. The direct method independently checks all 56 triple masks and 70 quadruple masks at every fixed-popcount edge mask. Replacing the test threshold 118 by 117 produces 2,625, 5,040, 630, and zero violations.

The pruning control exhausts all 32,768 graphs on six vertices and checks 4,096 deterministic eight-vertex samples. It verifies every potential-monotonicity step and the final path-forest formula. Its perfect-matching control has potential 34 and rejects the bound 33. The generic mathematical proof supplies the universal eight-vertex conclusion.

## Replay commands

    node recursive.js
    node direct.js
    node pruning-controls.js

The retained receipts come from successful V8 executions of the exact function bodies. Source-pinned shell and Lean receipts can be appended after the shared executor is available.
