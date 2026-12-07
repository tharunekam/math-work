# Cover inequality for two outsiders on eighteen vertices

Fix two roots, fourteen common neighbours W, and the two old outsiders u,v. Let K be a tetrahedron-free sixteen-point family containing the old part of a purported 481-edge example. Write B_i⊆{u,v} for the outsiders whose spoke to i is absent from at least one root link. Put H equal to the set of pairs ij⊆W for which there exists z∈{u,v} with ijz∈K and z∉B_i∪B_j. Let f count the old triples iuv∈K at positions i with B_i empty.

The following are necessary:

    481 ≤ |K|+161−Σ_i|B_i|−|H|+max(0,2−f).
    |B_i|+deg_H(i) ≤ deg_K(i)−61, for every i∈W.

For the first bound separate fourteen marked triples, 91 within-W positions, 56 root–insider–outsider positions, and the two root–u–v positions. For ij∈H both root completions of an old triple ijz would be forbidden by the two double spokes to z. If ij supports a root edge, charge that position to a missing old ijz from K. Different ij use distinct missing old triples. If either root uses uv, all f old triples iuv with two double spokes must be missing; otherwise any root using uv completes a tetrahedron. This second charge is disjoint from the first. The best net contribution of using uv is therefore at most max(0,2−f). Missing root completions of u-i or v-i cost at least |B_i|. These give the sum bound for every subgraph of K.

For the vertex bound, deleting i gives an admissible 17-point graph with pair codegree 13 and at most 402 edges. Hence its full degree is at least 79. Its full degree is at most deg_K(i)+1+13+4−|B_i|−deg_H(i). Each deficient spoke loses at least one potential completion and each incident forced hole either loses a within-W completion or a distinct old edge through i. This gives the second inequality.

The enumeration uses exactly four possible B_i at each vertex. Incrementally assigning a label charges one unit for each newly forced hole, checking incident budgets at both endpoints. The sum of independent minimum remaining charges against assigned labels is a lower bound on the unfinished score. It leaves all interactions among two newly assigned vertices uncharged. Any successfully eliminated K excludes every old subgraph of K, including cases with more ordinary deletions than one.

## Complete E335 supergraph exclusion

Take K from all 958 nonisomorphic 335-edge ordinary families on 16 points. Of 114,960 outsider choices, 9,817 pass the necessary cover inequalities. Exhaustively retaining every feasible binary spoke layout gives 15,159 layouts, all with upper score exactly 481.

Normalize a putative solution by restoring the old triples of K with at least two W-points. A new all-old tetrahedron is impossible inside K. Any one-root tetrahedron created by a restored triple uses a pair of W in that root link. It can arise at only one root since W-pairs are present in at most one root link. Remove the offending one-root W-pair edge. This preserves the prescribed pair and never decreases the edge count. The only old edges that can still be absent are iuv.

Equality forces every nondoubled spoke to have exactly one colour, every pair in H to have none, and every remaining W-pair to have one. If f<2, both uv colours are required, and precisely the f old iuv through double spokes at both outsiders are omitted. Every other iuv in K then requires opposite colours on its two spokes if both are single. If f≥2 the same maximum can be tested with neither uv colour and every iuv restored. In the possible tie f=2, replacing two uv root edges with the two restored old triples preserves the count.

Every retained old triple must avoid a monochromatic root colour. A hole makes the constraint vacuous. A double spoke removes that position from the list of variables: the remaining two single pairs must have opposite colours. The verifier contracts all such parity constraints, and handles residual three-variable constraints by exhaustive binary branching. Of the 15,159 layouts, 12,505 fail on the uv spokes and 2,654 give an inconsistent parity cycle. No binary branching is needed to rule out 481. The positive control at 480 instead reaches a verified physical model after eight search nodes.

Consequently an E481 example at prescribed codegree 14 cannot have an old family contained in any E335. In particular an old family of size 334 would have to be saturated. This leaves smaller saturated supergraphs to consider.
