# Exact one-point insertion repair for integer Sidon sets

This is a local repair theorem, not a uniform Singer puncture bound or a proof of Erdos 30. No Lean compilation is claimed here. The finite verifier independently tests the exact Sidon condition after every candidate deletion.

## Theorem

Let D be a finite Sidon subset of the integers, let x be an integer outside D, and let T be a subset of D to delete. Sidon means that equality between two pair sums implies equality of the unordered pairs, allowing repeated summands.

An ordinary blocker is an unordered pair b <= c in D for which a = b+c-x belongs to D. Index these blockers by i and let E_i = {a,b,c}. A diagonal input b=c is allowed. Let m be the number of ordinary blockers, and let H be the simple graph on the blocker indices, joining distinct i,j exactly when E_i and E_j intersect. Write nu(H) for its maximum matching size.

There is at most one unordered pair {u,v} in D with u+v=2x. If it exists, u and v are distinct. Call this the midpoint pair.

If no midpoint pair exists, the exact minimum number of old marks that must be deleted before inserting x is

    tau(D,x) = m - nu(H).

If the midpoint pair {u,v} exists, for each y in {u,v} discard every ordinary blocker containing y, and let m_y and H_y be the count and intersection graph of the remaining blockers. Then

    tau(D,x) = 1 + min(m_u - nu(H_u), m_v - nu(H_v)).

The matching graphs are simple. Several old marks can witness the same graph adjacency; these are alternative ways to cover that same pair of blocker indices. They cannot create two simultaneously usable matching edges with those endpoints.

## Proof

First, a is different from b and c: for example a=b in x+a=b+c would force x=c in D. Thus each E_i has size two when b=c and size three otherwise. A repeated input contributes one membership of an old mark in an edge, not two.

An old mark z occurs as output a in at most one blocker, because the sum x+z has at most one unordered representation b+c in the Sidon set D. It occurs as an input b or c in at most one blocker: two such blockers give a-c=z-x=a'-c'. This is a nonzero difference because z is not x. Unique nonzero ordered differences in a Sidon set force a=a' and c=c'. Consequently each old mark belongs to at most two ordinary blocker edges.

For completeness, unique nonzero ordered differences follows directly from Sidonicity: a-c=a'-c' implies a+c'=a'+c. The Sidon alternatives are the desired a=a', c=c', or a=c, a'=c'; the latter would make the common difference zero.

The surviving set (D minus T) union {x} is Sidon exactly when T meets every ordinary blocker and, if present, the midpoint pair. Indeed, a nontrivial new sum collision must involve x. If x occurs once it has the ordinary form x+a=b+c; if twice on the same side it is 2x=b+c. If x occurs on both sides, cancellation gives a trivial equality. Collisions with no occurrence of x were already excluded by Sidonicity of D. The midpoint pair is unique by Sidonicity, and a repeated midpoint u=v would imply x=u over the integers, which is impossible.

Now use the following finite hypergraph fact. For any indexed family of nonempty edges E_i such that each ground vertex belongs to at most two edges, the minimum transversal size is m-nu(H). To prove the upper bound, choose one common ground vertex for each edge of a maximum matching in H and one arbitrary vertex for each unmatched blocker. This covers all blockers using at most nu(H)+(m-2nu(H)) vertices. For the lower bound, let T be any transversal and assign each blocker to one selected vertex that covers it. Each selected vertex receives at most two blockers. If d selected vertices receive two, and s receive one, then m=2d+s and d+s <= |T|, so d >= m-|T|. Those d disjoint pairs of blocker indices form a matching in H. Hence nu(H) >= m-|T|. This proves the identity, including empty families and multiple intersection witnesses.

Apply this fact directly when there is no midpoint pair. Otherwise every valid T contains u or v. After fixing one such y as deleted, exactly the ordinary edges containing y disappear, and the remaining family still has ground-vertex degree at most two. Optimizing over the two choices gives the displayed formula. This also covers optimal deletions containing both endpoints.

## Additional graph structure and the boundary case

Retain one graph edge for each old mark shared by two ordinary blockers, allowing parallel edges. Such a shared mark is the output in one blocker and an input in the other, because both role multiplicities are at most one. Orient the edge from its output blocker toward its input blocker. Each blocker has outdegree at most one. Therefore each connected component has at most as many graph edges as vertices: the intersection multigraph is a pseudoforest. Taking its underlying simple graph does not change its matching number.

If x lies strictly outside the convex hull of a nonempty D, this graph is a forest and there is no midpoint pair. Translate and reflect so all old distances from x are positive. An oriented edge from blocker i to blocker j means that the output of i is an input of j; the output distance of j is the sum of its two positive input distances and is strictly larger. Directed cycles are impossible. An undirected cycle in a graph with outdegree at most one would have to be directed, including a possible two-edge parallel cycle, so no cycle remains.

In this boundary case at most floor(|D|/2) deletions always suffice. Process old positive distances from x increasingly. Each distance a has at most one representation a=b+c by old distances. If its two inputs have the same color, assign a the other of two colors; otherwise assign either color. Both inputs are smaller than a, so this is a consistent recursion, including b=c. Every ordinary blocker is nonmonochromatic. Thus either color class can be retained together with x, and the larger class contains at least ceil(|D|/2) old marks.

This boundary guarantee is sharp. For D={2^j-1: 0 <= j < k} and x=-1, D is Sidon: the equality 2^j-2^i=2^l-2^h for i<j and h<l determines i=h from the power of two dividing the difference, then determines j=l. Translating x to zero turns the old marks into powers of two. Their only sums that are powers of two are 2^j+2^j=2^(j+1). Hence the blocker hypergraph is exactly the path of consecutive old marks, whose minimum vertex cover has size floor(k/2). Generic integer Sidonicity therefore cannot guarantee sublinear boundary repair.

Given the blocker list, constructing its intersection graph and finding a maximum matching of this pseudoforest takes linear time in the number of old marks. Discovering the blockers from an arbitrary supplied integer set by enumerating pairs takes quadratic time; no linear preprocessing bound is claimed.

## Exhaustive finite checks

Run `python erdos30-lower/verify_insertion_repair.py`. The verifier checks all 1,919 Sidon subsets of {0,...,15}, including the empty set, and every outsider x in {-2,...,17}. In all 31,180 cases, the ordinary matching formula equals an independently enumerated minimum transversal, and the full formula equals independently enumerated deletions followed by a direct Sidon pair-sum test. Cases include 9,452 with a repeated input, 4,748 with a midpoint pair, 1,752 with both, and 2,166 with two ordinary blockers sharing two old marks. It also verifies role bounds and the pseudoforest count for every case.

Three extra examples cover a repeated-input chain, the simultaneous midpoint/parallel-intersection case D={-1,1,2}, x=0, and a genuine three-cycle D={-32,11,21,100,111,132}, x=0. The successful captured output and receipt are `insertion-repair-verification-output.json` and `insertion-repair-verification-receipt.txt`. The boundary corollary above is proved in prose; it is not part of that initial captured verifier run.

## Relation to the unresolved uniform construction

This theorem makes the optimal cost of inserting one chosen mark explicit. It does not bound the number or arrangement of blockers for the simultaneous nonuniform motion of a Singer puncture, does not guarantee that successive local repairs preserve enough marks, and does not bound the total replacement-length budget. Those quantitative construction issues remain open in this work.
