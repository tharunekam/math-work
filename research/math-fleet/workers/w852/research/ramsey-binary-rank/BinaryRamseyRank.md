# Binary rank of a diagonal Ramsey-critical graph

Write R(k) for R(k,k). Let G have R(k)−1 vertices and contain neither a clique nor an independent set of size k. Let M be a symmetric matrix over the two-element field whose off-diagonal entries give adjacency in G. Each diagonal entry may be chosen independently.

**Theorem.** For every k≥3, rank(M)≥k−3. The stronger rank(M)≥k−2 holds throughout 3≤k≤24 and for all even k≥178.

This is a research lemma for Erdős 77. It does not decide convergence of the sequence R(k)^(1/k). The proof below uses a finite integer calculation. The companion programs give independent arithmetic audits. The Lean file isolates the two multiplicity inequalities and the 22 small comparisons for separate kernel checking. A pinned Lean proof of the full result is still outstanding.

## Vertex profiles and isotropic subspaces

For any upper bound r on the rank, form the quotient of the coordinate space by the radical of M. It has the original rank and a nondegenerate symmetric form with the same pairings on the images of coordinate vectors. Adjoin an orthogonal identity block until the dimension is r. Denote the resulting form by B. Vertex profiles may repeat, and every count below is a count of original vertices.

On a nondegenerate alternating space of dimension 2m over F₂ there is a cover by s(m) totally isotropic subspaces, where s(0)=1 and s(m)=2^m+1 for m>0. For m>0 identify a symplectic basis with the trace pairing on F_q² for q=2^m. The form is Tr(xy′+x′y). The lines of all q slopes and the vertical line give the cover. The trace pairing is nondegenerate, so it represents the symplectic form by the symplectic basis theorem. This construction also underlies the graph coloring bound in [Godsil and Royle, *Chromatic Number and the 2-Rank of a Graph*](https://doi.org/10.1006/jctb.2000.2003).

There is a unique c with B(c,x)=B(x,x) for all x, since the right side is linear. The alternating case has c=0 and r even. For c≠0, its norm B(c,c) equals r modulo two. Indeed if c has norm one, its orthogonal complement is alternating and nondegenerate, so r is odd. If c has norm zero, choose a with B(c,a)=1. Then a has norm one, the span of c,a is nondegenerate, and its orthogonal complement is alternating. This forces r even.

In the alternating case at most (k−1)s(r/2) vertices are possible. Over each isotropic subspace, every vertex pair is nonadjacent.

For odd r=2m+1, write the ambient space as ⟨c⟩ orthogonal to an alternating space of dimension 2m. Over an isotropic subspace L of that space, the profiles in L form an independent set and the profiles in c+L form a clique. There are no edges between these two groups. If the second group is occupied then at most k−2 vertices occur in the first and at most k−1 in the second. If the second is empty, at most k−1 occur. Consequently the order is at most (2k−3)s(m).

For nonalternating even r=2m+2 use the plane ⟨c,a⟩ above. Over each L in its alternating complement, the profiles in L and c+L together form an independent set. The other two groups a+L and a+c+L are cliques with no edges between them. Every vertex in c+L is adjacent to all vertices of the two clique groups, and every vertex in L is adjacent to none of them. If c+L is occupied the two cliques each have size at most k−2, giving at most 3k−5 vertices. If c+L is empty and both cliques are occupied, one vertex from each clique together with all of L is independent. Thus at most k−3 occur in L, giving the same total bound. If c+L and at least one clique group are empty, at most 2k−2 occur, which is at most 3k−5 for k≥3. The order is bounded by (3k−5)s(m). Summing over a cover remains valid when subspaces intersect.

The two bounds per subspace are sharp for arbitrary profile multiplicities. In odd dimension, place k−2 vertices at zero and k−1 at c. In the nonalternating plane, place k−3 vertices at zero and k−1 at each of a and c+a. The first construction has an independent part and a clique, and the second has isolated vertices and two disjoint cliques. Both have clique number and independence number k−1.

Let U(k,r) be the applicable odd bound, or the maximum of both applicable even bounds. Set U(k,0)=k−1. Any graph as above with binary fitting rank at most r has at most U(k,r) vertices.

## Producing a larger graph

Set n=U(k,r)+1, K=k(k−1)/2 and h=k−2. Color the edges of the complete graph on n vertices with independent fair bits. For each k-set consider the two separate events that all its edges are red or all are blue. Each event has probability 2^(−K). Join opposite-color events that share an edge. This gives a lopsided dependency graph. To see this for a red event E, fix every edge outside its k-set. Avoiding non-neighbors of E then imposes only decreasing conditions on its remaining red-edge indicators. Blue non-neighbors are already decided. Forcing E makes avoidance no more likely for each assignment to the outside edges. Integrating proves the required negative dependency inequality. The blue case interchanges the colors.

The maximum degree is at most D=K·binom(n−2,h), by selecting a common edge. The symmetric lopsided Lovász local lemma gives a coloring with no bad event whenever e(D+1)≤2^K. Consequently R(k)−1≥n, which excludes rank≤r. The usual local-lemma comparison for Ramsey numbers is due to [Spencer](https://doi.org/10.1016/0012-365X(77)90044-9). For the lopsided form see [Erdős and Spencer](https://doi.org/10.1016/0166-218X(91)90040-4).

For odd 13≤k≤511 the integer test succeeds with r=k−4. For even 178≤k≤510 it succeeds with r=k−3. For even 26≤k≤176 it succeeds with r=k−4. The program brackets e strictly between 2718281/10^6 and 2718282/10^6 using its series through 1/12! and a geometric tail. It uses integer arithmetic for all comparisons.

For 3≤k≤24, the published diagonal lower bounds imply U(k,k−3)<R(k)−1. At k=24 use monotonicity and the lower bound R(23)≥49421. The program checks all 22 strict inequalities. In particular these finite data cover all small exceptions to either parameter choice. [Radziszowski, *Small Ramsey Numbers*, revision 18, Tables Ia and IIc](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS1/pdf/0).

For k≥512 take odd r=k−3 for even k and odd r=k−4 for odd k. The unsharpened odd cap bounds n−2 above by (h+1)2^(h/2)(1+2/2^(h/2)). Use the ordinary local lemma on one monochromatic event per set, with the event itself included among at most D events sharing an edge. It suffices to show eD≤2^(K−1). The inequalities binom(n−2,h)≤(e(n−2)/h)^h, (1+1/h)^h≤e, and (1+2/2^(h/2))^h≤e follow from h!≥(h/e)^h, 1+x≤exp(x), and 2h≤2^(h/2) for h≥510. After substitution the left-hand side divided by 2^(K−1) is at most 8e K (e/(2√2))^k. This is less than 24 K (97/100)^k. At k=512 the latter is less than one by exact integer comparison. Its consecutive-term ratio is (97/100)(k+1)/(k−1)<1 for all larger k. This proves the stated range.

## Consequence for the original limit

Let b(k) be the minimum fitting rank over all critical graphs at k and all their diagonals. The cover inequalities give R(k)−1 ≤ 3k·2^(b(k)/2). If b(k)≤k+o(k) along an infinite subsequence, the upper limit of R(k)^(1/k) on that subsequence is at most √2. The classical random-coloring lower bound gives a lower limit of at least √2. Thus the roots converge to √2 along this subsequence. If the rank condition holds for every sufficiently large k, the full limit exists and equals √2. Conversely, if R(k)^(1/k)≥L>√2 infinitely often, then on those indices b(k)≥2k·log₂(L)−O(log k). The needed upper bound on minimum fitting rank is an open premise.

## Reproduction

Run `python3 verify.py` with Python 3.8 or later, or `node verify.mjs` with Node 18 or later. Both implementations include all input integers and rational comparisons. The three Lean theorems can be checked with the repository's pinned `lean FiberBounds.lean`. The result is a paper proof with an arithmetic certificate. The registered Erdős 77 conjecture remains open.
