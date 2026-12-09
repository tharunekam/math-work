# Blocker-robust multiway link packing with additive edge slack

Written ZFC supporting mathematics, 2026-12-09. Not a solution of the registered infinite original and not a Lean receipt. This integrates the independent all-centre review at dc84f289c4c949311898187759fa171dbebb33e2 (cleanup/w868-all-centre-multiway-review-20261209/README.md, blob 074662410b754d49f74b9fa22b0368b8c5f85bc8). Its multiway strengthening of AllCentreLinkCuts.md is independently attributed. Here the additional new point is simultaneous multiway robustness under vertex and edge blockers, with additive edge-slack cost rather than multiplication by the edge-blocker conflict-colouring factor.

## 1. Exact finite partition condition under edge blockers

Fix integers k >= 1 and s >= 0. For any connected (possibly infinite) simple graph H, the following are equivalent:

(a) Every partition into finitely many t >= 2 nonempty parts has strictly more than k(t-1)+s crossing edges (or infinitely many).

(b) After deleting any at most s edges, every connected component has strictly more than k(t-1) crossing edges across every finite t-part partition, t >= 2.

In (a) the two-part condition implies that deleting at most s edges cannot disconnect H: a cut of a new component would have had at most s crossing edges originally. Deletion reduces any finite crossing count by at most s; an infinite count remains infinite. Thus (b).

Conversely suppose (b). If a nontrivial two-part cut has finite size m <= k+s, connectedness gives m >= 1. Delete min(s,m-1) of its crossing edges, leaving between 1 and k crossings. A remaining crossing edge has its endpoints in a component meeting both sides, whose restricted cut has at most k crossings, contrary to (b). Therefore every nontrivial cut has more than k+s edges. In particular deleting at most s edges leaves H connected. If now a finite t-part partition had m <= k(t-1)+s crossings, delete max(0,m-k(t-1)) of them. This is at most s; H stays connected, yet the partition has at most k(t-1) crossings, contradiction. For singleton components both conditions are vacuous. The argument does not require that partition parts induce connected subgraphs.

For finite H satisfying (a), deleting at most s+1 edges leaves a graph with k edge-disjoint spanning trees: after such deletion every partition has at least k(t-1) crossing edges, so apply the finite Nash-Williams--Tutte packing criterion. We do not apply any infinite spanning-tree theorem.

## 2. Quotient coarsening with additive slack

Let Q be a finite connected loopless multigraph on t >= 2 vertices with m <= k(t-1)+s edges, counted with multiplicity. Call Q slack-sparse when for every nonempty subset U of its vertices, the induced edge count is at most k(|U|-1)+s.

There is a coarsening of the vertices into at least two nonempty blocks whose crossing quotient is slack-sparse. Indeed if U violates the bound it has at least two vertices and is proper (the global bound holds). Contract U, discarding loops. The quotient is still connected, has t'=t-|U|+1>=2, and m'=m-|E(Q[U])| < k(t'-1). In particular the global bound persists. Repeat until no violation; the order decreases and the final connected quotient has a nonempty crossing set. The final partition is a coarsening of the original one. This extends the review's s=0 contraction lemma.

A slack-sparse quotient restricted to any nonempty subset of its blocks, with any subset of crossing edges retained, is still slack-sparse. On a subset of a>=2 blocks it also has at most (k+s)(a-1) edges. On one block it has zero crossing edges. The latter, slightly weaker, linear bound is what is used to split deletion tags.

## 3. Exact peeling rule for arbitrary triangle families

Let S be any family of distinct triangles of a simple graph G. For each centre x fix finite integers k(x)>=1, r(x)>=0, s(x)>=0. The link L_x(A) of A subset S has one edge yz for each face xyz in A. A splitter is a countable colouring of E(G) avoiding monochromatic faces of S.

At a stage A, a face xyz is removable at x if there is a set Z of at most r(x) link vertices excluding y,z and a finite partition of the connected component of yz in L_x(A)-Z into at least two nonempty parts, with y,z in different parts, whose crossing multigraph is slack-sparse for k(x),s(x). Also remove any face containing an edge with a finite nonempty book. Delete all removable faces at successors and intersect at limits.

Survival is monotone under enlargement of A. A removal witness in a larger family restricts to any smaller family containing the face: intersect Z with the smaller link, restrict the partition to the smaller component of yz after deleting Z, discard empty parts. At least two parts survive, and its crossing multigraph is a subgraph of the original quotient on those parts. This preserves slack-sparsity. Infinite book survival is monotone as well. The transfinite decreasing process stabilizes set-sized at the greatest stationary subfamily C.

At stationarity, for every x and every Z of at most r(x) vertices, every finite t-part partition of every nontrivial component of L_x(C)-Z has strictly more than k(x)(t-1)+s(x) crossing edges (or infinitely many). Otherwise its finite connected crossing quotient meets the hypothesis of Section 2. Coarsen and select any surviving crossing edge; its face would be removable. Conversely the strict inequality excludes all removal witnesses. By Section 1 this characterizes exact multiway robustness after up to r(x) vertex and s(x) edge deletions, with no assumption that the original link is finite. Every represented graph edge in C has an infinite book.

## 4. One countable splitter of all deleted faces

At its first deletion tag each face with exactly one responsible vertex or one responsible graph edge, and its first ordinal. Book tags at a graph edge are finite, since the first finite nonempty book disappears completely in that round. Write d'(e) for their total number. For a centre x abbreviate k=k(x),r=r(x),s=s(x). Let B_x be the graph of all x-tagged link edges, with the protected endpoints excluded from each edge's recorded blocker Z. We show for every finite vertex subset W that

    |E(B_x[W])| <= (k+s) A(r) |W|,
    A(0)=1, A(r)=(r+1)^(r+1)/r^r for r>0.

Independently retain vertices of W with probability p, then retain a tagged edge if both endpoints survive and none of the vertices of its own blocker in W survive. Denote the retained vertex set by W' and the retained tagged graph by R (isolated vertices allowed). For every nonempty U subset W', we claim |E(R[U])| <= (k+s)(|U|-1).

Induct on |U|. The edgeless case is immediate. Otherwise take an edge e of earliest deletion ordinal among E(R[U]). All the other edges in R[U] were present at that stage, including ties; none meets e's blocker Z because all vertices in W' avoid that blocker when e is retained. In the stage link after deleting Z, let H be the component of e and P its witnessing partition. There are no edges between H and the complement at that stage. Partition U into the nonempty intersections with P, and one additional part outside H if nonempty (including vertices absent at that stage). At least two of the P-parts meet U, since e crosses. If a occupied P-parts and b total parts meet U then b>=a>=2. All crossing edges of R[U] are a subset of the witness quotient on a occupied parts and number at most k(a-1)+s <= (k+s)(b-1). Apply induction on each of the b proper parts and sum. This proves the bound. More precisely, the assertion that all W' avoid Z is made for the particular retained edge e, not a simultaneous arbitrary choice of an unretained edge. Edges incident with vertices absent at the stage cannot occur in R[U].

Taking expectations, at least p^2(1-p)^r times the original number of tagged edges are retained in expectation, while the expected number of retained vertices is p|W|. Use p=1/(r+1) if r>0 and p=1 if r=0 (empty blockers), interpreting the empty product as 1. This yields the claimed bound. Let C_x be its integer ceiling. There is no conflict colouring of edge blockers: the additive s is absorbed by the partition density, not multiplied by 2s+1. For r=s=0 this recovers the same centre budget k as the independent multiway review.

Make a conflict graph on E(G). For a centre-tagged face xyz add a conflict between xy and xz; for an edge-tagged face add a conflict between its tagged edge and one other edge. For each e=xy give the finite integer label b(e)=C_x+C_y+d'(e). In a finite set F of graph edges of common label n, count centre conflicts by C_x times the number of members of F incident to x and book conflicts by d'(e) per e in F. The sum is at most n|F|; each edge is incident at just two centres. Every induced finite subgraph of this label class has this bound, hence has a vertex of degree at most 2n and admits a proper (2n+1)-colouring by greedy induction. Finite colouring compactness gives the same finite palette for the whole label class. Combining labels with their proper colours yields ONE countable splitter of all deleted faces, irrespective of the ordinal length of peeling.

Taking its pair with any splitter of C proves the exact equivalence: S is countably splittable iff C is countably splittable. This is not an assertion about the full triangle set of the graph underlying C, nor about countably many order-restricted links.

## 5. Finite simultaneous obstruction and spanning-tree packing

In a finite face family replace finite-book deletion by deletion when the book size of e is nonzero and at most a prescribed finite d(e). The same tag proof works, and now at most d(e) tags can be charged to e. If every finite subfamily of S peels to empty, there is a single global assignment of faces to their responsible vertices or edges with these density bounds: use compactness of the product of the six finite tag choices at each triangle. Violations of any density or book-tag bound have finite witnesses, and every finite collection of constraints can be satisfied by the finite peeling tag assignment. The endpoint-overlap splitter then contradicts nonsplittability.

Therefore a nonsplittable S contains a nonempty finite subfamily A stationary for these tests. In this SAME finite A, every edge is in more than d(e) faces, and, for every centre x and every choice of at most r(x) removed vertices, every nontrivial connected component of the resulting link has k(x) edge-disjoint spanning trees even after arbitrary removal of at most s(x)+1 edges from that component. This is the finite packing consequence of Sections 1 and 3. All three centres of every face are covered; variable finite thresholds are allowed. No assertion that distinct link-centred tree packings can be combined into one disjoint graph-edge packing is made.

For a hypothetical least-cardinality K4-free witness, every countable edge colouring has a single nonsplittable colour graph, since otherwise countably many countable refinements flatten to a splitter. Apply this theorem to that colour graph's triangle family. As in the previous all-centre theorem, one can repeat in residuals deleting fewer than the least witness cardinal vertices, using minimality and a separate bipartite palette for crossing edges. Thus one obtains that many pairwise vertex-disjoint finite robust families for any prescribed finite threshold functions. The finite theorem does not construct a graph defeating all countable colourings.

## Verification boundary

The review at dc84f289 validated the four original components and supplied the s=0 multiway extension. Sections 1--5 above are new written arguments, not independently reviewed or Lean-checked. A finite regression independently enumerated connected labelled simple graphs of orders 2..5 for k=1,2 and s=0,1,2, checking the exact edge-deletion equivalence and the coarsening invariant. Observed: 771 connected graphs, 4626 graph/threshold pairs, 125783 weak partitions, 2080 proper contractions, 668648 induced-subset checks; no failures. The regression does not prove the infinite or simultaneous tag statements. The original Erdős 595 existence problem remains open.
