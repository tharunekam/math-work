# Exact number of shared distances before a majority alignment is forced

Let F be an ordinary B₃ set of n integers and B any ordinary B₃ set of integers. Join two sites of F by an edge when their positive distance occurs in B. Write P for the number of edges. An alignment is a translate or reflection of B. Suppose that every alignment contains at most h=floor(n/2) vertices of F. For n≥1,000,000 the **exact maximum** of P is

$$
h^2+h-(h\bmod 2)+4(n\bmod 2).
$$

Both F and B may be finite. There are explicit integer constructions for all four residue classes of n. Thus the linear correction to the one-quarter theorem is sharp. The proof also classifies near-extremal shared-distance graphs at relative error o(1). No density assumption is made on either set.

## A finite stability inequality

Two facts from InfiniteGapReconstruction.md suffice. An edge lies in two possible aligned copies, and every common neighbor of its endpoints is in one of those copies. A vertex outside an aligned copy has at most two neighbors inside it. Every clique of size at least three is in a single aligned copy: a triangle is in one by the first fact, and every further vertex is in that copy by the second fact.

While any alignment contains at least 32 remaining sites, remove all sites of a largest such alignment as one clique. Let m be the residual size; write S for the total sizes of removed cliques t≤n/4, and write t₁,…,tⱼ for the individual sizes of the larger cliques. There are at most three larger cliques, since each contains strictly more than n/4 sites. All removed sizes are ≤n/2.

At each removal at most 2n edges run from the clique to remaining vertices. For 32≤t≤n/4 we can charge its edges and crossing edges to nt/4, with surplus at least nt/16: indeed nt/4−binom(t,2)−2n≥nt/8−2n≥nt/16. For t>n/4 the surplus before crossing edges is at least t(n/2−t)/2. In the residual graph each edge has at most 2(31−2)=58 common neighbors. If its edge count is p, then summing the degree-sum upper bound m+58 over edges gives 4p²/m≤Σdeg²≤p(m+58), so p≤m²/4+15m, also valid for m=0. Adding all contributions yields

$$
P\le n^2/4+21n-
\frac{m(n-m)}4-\frac{nS}{16}-
\sum_{j}\frac{t_j(n/2-t_j)}2.\tag{1}
$$

For P≥n²/4−Δ with Δ≥0 put E=Δ+21n. Then min(m,n−m)≤8E/n, S≤16E/n, and each large tⱼ satisfies n/2−tⱼ≤8E/n. If E≤n²/1000 and m≤n/2, there are exactly two large aligned cliques and at most 24E/n sites outside them. Indeed m+S≤24E/n, so one large clique cannot suffice, and three of size at least n/2−8E/n cannot fit. The crossing edges between the two cliques number at most 2n. This case differs in O(E) edges from a union of two cliques of sizes n/2+O(E/n).

If m≥n/2 then k=n−m≤8E/n. The residual has p≥m²/4−9E. For E=o(n²) an edge uv has deg(u)+deg(v)≥4p/m≥m−36E/m. Its neighborhood union misses at most 36E/m+58 sites. The neighborhood of either endpoint spans at most 29m edges, by the common-neighbor bound. Partition into N(u) and its complement; the edges inside the two parts number O(m+E), and their combined difference from a complete bipartite graph is O(E). Restoring the k removed sites costs O(kn)=O(E) edges. The two part sizes are n/2+O(√E) since their product is at least n²/4−O(E). Thus the other near-extremal alternative is an almost complete balanced bipartite graph. Both limiting alternatives occur for actual integer B₃ sets; the bipartite realization is in SharpGapAlignmentThreshold.md.

## Exact upper bound

If P>floor(n²/4), the Edwards–Khadžiivanov–Nikiforov book theorem supplies an edge with at least n/6 common neighbors. One of its two aligned copies contains at least n/12 vertices. The first largest-clique removal has size ≥n/12. Set Δ=0 in (1). The alternative n−m≤168 cannot hold for n≥1,000,000. We therefore have two large disjoint removed cliques X,Y, of sizes t₁,t₂≤h, with k=n−t₁−t₂≤504. They were the first two removals, by maximal size. Every leftover vertex has ≤2 neighbors in each of X and Y and is outside both alignments. Every vertex of Y has ≤2 neighbors in X. Hence

$$
P\le {t_1\choose2}+{t_2\choose2}+2t_2+4k+{k\choose2}.\tag{2}
$$

With δ=n mod 2 we have (h−t₁)+(h−t₂)=k−δ. For d≤k−δ the loss binom(h,2)−binom(h−d,2) is d(h−(d+1)/2). Formula (2) gives

$$
P\le h^2+h+4\delta-(k-\delta)(h-k-4).
$$

Indeed this is the even case with coefficient h−k−4 when δ=0, and the odd case with identical coefficient when δ=1. In particular k>δ is strictly below the claimed bound by more than one. In the remaining case |X|=|Y|=h, and the full alignments have no further F sites, since h is the assumed maximum.

The bipartite graph of edges crossing between these two alignments has maximum degree two on both sides. It contains **no simple path on five vertices**. Normalize the first alignment to B by a simultaneous isometry and write the other as s+εB, ε∈{−1,1}. Suppose that x₀,y₀,x₁,y₁,x₂ is a path with xᵢ∈B and yⱼ=s+εβⱼ, βⱼ∈B. By reflection in the two adjacent anchors, γⱼ=xⱼ+xⱼ₊₁−yⱼ is in B. It is distinct from either adjacent x because the path vertices are distinct. 

* For ε=1 we have x₀+β₁+γ₁=x₂+β₀+γ₀. Triple uniqueness and the just-noted inequalities force x₀=β₀ and x₂=β₁. Now y₀−x₀=y₁−x₂=s, impossible for four distinct vertices of the Sidon set F.
* For ε=−1 we have x₀+β₀+γ₁=x₂+β₁+γ₀. This forces x₀=β₁ and x₂=β₀, so x₀+y₁=x₂+y₀=s, again impossible.

Interchanging the alignments covers a path whose first vertex lies in Y. Consequently if all 2h cross edges are present the resulting 2-regular graph consists of four-cycles, forcing h even. The cross bound is 2h−(h mod 2). Each of the δ leftover vertices contributes at most four more edges. This proves the stated upper bound; for P≤floor(n²/4) it holds immediately.

Reference for the book theorem: D. Mubayi, *Books versus triangles*, §1, historical statement on the n/6 bound, https://homepages.math.uic.edu/~mubayi/papers/booksnew.pdf. The exact correction and the path obstruction above use the integer B₃ hypotheses.

## Matching integer constructions

Write h=2r+e, e∈{0,1}. For j=0,…,r−1 take a whole block. If e=1 take one additional partial block. Within block j use

$$
T=32^{4j+4},\quad U=32^{4j+1},\quad V=32^{4j+2},\quad Z=32^{4j+3}.
$$

The comparator B always includes the four points T, T+U, T+V, T+U−V−1. In a whole block put X={T,T+U} and Y={T+V+1,T+U−V} into F. In a partial block keep just x=T and y=T+V+1. For odd n also include T+Z in B and z=T+U−Z in F, both from the first whole block. Use the union over blocks. All numbers are positive.

Both rows are ordinary B₃. In an equal triple sum the coefficient of every independent radix digit and the constant must vanish. Indeed each coefficient difference has absolute value at most six, including the constant, so successive reduction modulo 32 proves this claim without signed carries. The Z digit first cancels the optional vertex with its multiplicity. Within every remaining block the four vectors in coordinates (T,U,V) are (1,0,0),(1,1,0),(1,0,1),(1,1,−1). Their integer relation space is generated by (1,1,−1,−1). Every nonzero multiple uses at least two positive and two negative summands. At most one block can therefore have a nonzero relation, and its multiplier can only be ±1. Its constant coefficient is then ±1 in either row, precluding equality. This also handles the partial block.

X is a clique in B and Y a clique in B+1. Inside a whole block all four cross distances occur in B: reflection about the sum 2T+U sends every block vertex of F to a site of B. The partial block contributes exactly one cross edge. No X–Y cross edge exists between different blocks: their differing T digits determine the two blocks and orientation, then U,V fix the matching site in each B block, but the lifted Y is off by exactly one. The optional z has the opposite Z coefficient to the extra B site, excluding all distances to other blocks by the same T-digit test. Its four distances within the first block occur by the same reflection. Thus there are exactly 2h−e cross edges and exactly four edges at the optional vertex. Every mixed clique is confined to one block and has at most five vertices. Pure cliques have at most h vertices. For h≥5 this precludes any larger alignment, proving equality.

A separate construction preserves a hypothetical positive-liminf cubic rate on both sides while attaining the leading 1/4. From any infinite ordinary B₃ row A color its sites alternately by c(a)∈{0,1}. Use F=4A and B={4a+c(a):a∈A}. Triple sums separate into the old sum and a tag in [0,3], so both rows are B₃. A multiple-of-four distance is preserved exactly for pairs of the same color by unique old gaps. Thus every even prefix gives two equal cliques, and both rows retain the source's rank growth. The exact mod-four constructions above make no such growth claim.

These results concern shared distances between two rows. They do not exclude an infinite single row of positive lower cubic density.
