# Cover inequality for two outsiders on eighteen vertices

Fix two roots, fourteen common neighbours W, and the two old outsiders u,v. Let K be a tetrahedron-free sixteen-point family containing the old part of a purported 481-edge example. Write B_i⊆{u,v} for the outsiders whose spoke to i is absent from at least one root link. Put H equal to the set of pairs ij⊆W for which there exists z∈{u,v} with ijz∈K and z∉B_i∪B_j. Let f count the old triples iuv∈K at positions i with B_i empty.

The following are necessary:

    481 ≤ |K|+161−Σ_i|B_i|−|H|+max(0,2−f).
    |B_i|+deg_H(i) ≤ deg_K(i)−61, for every i∈W.

For the first bound separate fourteen marked triples, 91 within-W positions, 56 root–insider–outsider positions, and the two root–u–v positions. For ij∈H both root completions of an old triple ijz would be forbidden by the two double spokes to z. If ij supports a root edge, charge that position to a missing old ijz from K. Different ij use distinct missing old triples. If either root uses uv, all f old triples iuv with two double spokes must be missing; otherwise any root using uv completes a tetrahedron. This second charge is disjoint from the first. The best net contribution of using uv is therefore at most max(0,2−f). Missing root completions of u-i or v-i cost at least |B_i|. These give the sum bound for every subgraph of K.

For the vertex bound, deleting i gives an admissible 17-point graph with pair codegree 13 and at most 402 edges. Hence its full degree is at least 79. Its full degree is at most deg_K(i)+1+13+4−|B_i|−deg_H(i). Each deficient spoke loses at least one potential completion and each incident forced hole either loses a within-W completion or a distinct old edge through i. This gives the second inequality.

The enumeration uses exactly four possible B_i at each vertex. Incrementally assigning a label charges one unit for each newly forced hole, checking incident budgets at both endpoints. The sum of independent minimum remaining charges against assigned labels is a lower bound on the unfinished score. It leaves all interactions among two newly assigned vertices uncharged. Any successfully eliminated K excludes every old subgraph of K, including cases with more ordinary deletions than one.
