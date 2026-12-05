# Large exact translated matchings across scales (and a finite obstruction to using them alone)

This extends TwoScaleCorrelation.md from individual common shifts to a simultaneous configuration of growing size. It does not settle the root. All pair sums in this note use two **distinct** vertices.

## The finite translated-matching theorem

Let P,Q be disjoint finite subsets of a B3 set A, of sizes m,n >= 2 and diameters at most L,K. Put S={a+b:a<b in P}, T={c+d:c<d in Q}, M=m(m-1)/2, N=n(n-1)/2, and c0=floor(min(m,n)/2). The sets S,T have sizes M,N by B2.

For positive integers H,q, set
    B=(floor(2L/H)+1)(floor(2K/H)+1)(2H-1)q.
There are at least MN/(2c0) distinct integer translations z such that there exists a nonempty set F_z with:
* F_z subset S, F_z-z subset T;
* |F_z| >= MN/(2B), span(F_z)<H, all elements of F_z congruent modulo q;
* the two-element representations of F_z in P are mutually vertex-disjoint, as are those of F_z-z in Q;
* every nonzero positive difference in F_z is outside the full ordinary difference set D(A), not merely D(P union Q).

Proof: Partition S x T by (floor((s-min S)/H), floor((t-min T)/H), s-t, s mod q), as in the previous note. Its image has at most B elements. The fibers with fewer than MN/(2B) elements contain at most MN/2 pairs in total. Thus at least MN/2 pairs belong to fibers at or above this threshold.

For a fixed z, consider ALL pairs (s,t) with s-t=z, regardless of bins. Distinct pairs have different s and t. If two P pairs share a vertex a, write s=a+b, s'=a+b', b != b'. Then |s-s'|=|b-b'| is an ordinary difference of A. But t-t'=s-s', and t,t' are Q pair sums. The endpoint-forcing lemma of TwoScaleCorrelation.md forces b,b' into Q, a contradiction. Reverse P,Q to obtain the same disjointness on the Q side. Thus the whole z-fiber has size at most c0. Moreover every nonzero positive difference of its S coordinates lies outside D(A) by the previous common-shift lemma. In each rich bin fiber all s coordinates have span <H and a common residue. Since at least MN/2 input pairs belong to rich fibers and any single translation accounts for at most c0 such pairs, at least MN/(2c0) distinct translations contain a rich fiber. This proves all assertions, including the claim about distinct translations rather than just distinct bin fibers.

An independent way of seeing the disjointness is that s_i-t_i=s_j-t_j implies s_i+t_j=s_j+t_i. These are equal mixed four-sums. If they share any vertex, cancel it, apply B3 to the remaining triples and then use block disjointness and pair-sum uniqueness; this forces i=j. The cancellation and marked-vertex consequences are formalized in Multiscale.lean (source commit 9b498baccbbbe27350d5c2c3d1351852a761dec7; kernel check not yet recorded here).

## Critical scales

Suppose L,K>=H, m>=c L^(1/3), n>=c K^(1/3), m,n>=2. Then M>=m^2/4, N>=n^2/4 and B<=18LKq/H, so

    |F_z| >= m^2 n^2 H/(576 LKq) >= c^6 H/(576mnq).

For the shells in TwoScaleCorrelation.md take H=L=b^(j+1), K=b^(k+1), j<k<=(2-delta)j, and m,n comparable to L^(1/3),K^(1/3). For q<=b^(delta*j/6), the lower bound grows at least as a constant times b^(delta*j/6). Thus a hypothetical critical-density counterexample must realize arbitrarily large exact translated configurations, supported on disjoint pairs on BOTH scales. All their pairwise shifts are common fourth-correlation shifts absent from D(A). When m<=n, the number of distinct translations with such configurations is at least (m-1)n(n-1)/4. This is stronger than knowing that many separate shifts are represented: all the differences of one entire configuration lift coherently through the SAME translation.

The result is a necessary condition, not a contradiction. In particular, the configurations themselves need not be Sidon sets.

## A finite construction that rules out a purely qualitative matching contradiction

For any finite list of nonempty finite sets E_j of distinct nonnegative integer labels, construct a single finite B3 set partitioned into separated blocks P_j, each consisting of 2|E_j| vertices. For every label p in E_j there is a prescribed disjoint pair in P_j with sum 2T_j+4C+p. Thus the pair-sum pattern E_j is realized exactly, with all pairs mutually vertex-disjoint. In particular, arbitrarily long common arithmetic progressions or arbitrary identical translated patterns occur simultaneously in arbitrarily many separated B3 blocks.

Choose distinct tags x_{j,p} in a finite nonnegative B3 set, one for each label instance. Existence follows, e.g., by using different powers of 4, or any of the finite B3 constructions; no claim about the best diameter is required. Let Z=max x, U=max p, B0=3U+1, C=10B0(Z+1), D0=100C, T_j=D0*4^j. Put the two vertices for (j,p) at
    T_j+C+B0*x_{j,p},   T_j+3C-B0*x_{j,p}+p.
The sign bands in each block are disjoint and lie between T_j and T_j+4C; distinct tags and the modulus B0 ensure distinct vertices. Different blocks are disjoint. The pair sum is as prescribed.

To prove B3, compare any equal triple sums. The sum of the three offsets from T_j lies in [0,12C), strictly below D0. Reduction modulo D0 and then division by D0 identifies the sum of three powers of 4 and hence the multiset of block indices (base-4 digits are at most 3). Subtract these block offsets.

Write a triple's residual sum as 3C+2C*r+B0*V+W, where r counts the second (negative-tag) vertices, V is the sum of first tags minus the sum of second tags, and W is the sum of labels on second vertices. Here 0<=W<=3U<B0 and |V|<=3Z. Since 6B0 Z+3U<2C, equality of residual sums forces equal r. Reduction modulo B0 then gives equal W; cancellation gives equal V. Moving the negative tags from opposite sides yields two equal sums of exactly three tags (because r agrees). By B3 of the tags their multisets agree. Hence the signed tag multiplicities of the two original triples agree.

For each tag these signed multiplicities determine the unmatched vertices. After cancellation of the unmatched vertices, any remaining vertices form complete prescribed pairs. A triple can contain at most one complete pair. If none remains, the triples agree. Otherwise one remains on each side, and equal multisets of block indices fix its block. Equality of W after subtracting the unmatched vertices fixes its label within that block, where the labels are distinct. The remaining pairs agree, proving B3 with repetitions.

This construction can have linear-size identical matching patterns in many blocks. It is not an infinite counterexample with cubic lower growth: the tag dilation and block separation cost too much, and the construction only treats a prescribed finite family. It demonstrates that the existence, size relative to block cardinality, and number of participating blocks of a translated matching pattern alone cannot yield an algebraic contradiction. An argument must exploit quantitative growth or the density of MANY distinct translations, not just a single rich one.

## Reproducible finite checks and novelty boundary

Independent Python checks covered 2,664 ordered disjoint partitions of the 444 B3 sets of sizes 4--7 in {0,...,17}, and all 1,716 partitions of the known depth-13 witness into 6+7. For each, the program checked every translation fiber for vertex-disjointness, the global difference exclusion (in the union), and 36 choices of H,q for the rich-fiber and distinct-translation bounds: 157,680 exact finite checks, all passed. Three planted pattern families, including a three-block common nonarithmetic pattern, independently passed direct enumeration of every triple sum with repetition. These tests are sanity checks, not proofs; many small rich-fiber thresholds are below one.

The official desk brief at https://lefttosolve.com/p/Erdos41.erdos_41/agent.txt (snapshot 2026-12-04) lists the cubic deadline, signed interval packing, digit restrictions, typical-scale concentration, modular lifts and the continuum countermodel. The two new points here are the exact whole-pattern translated matching theorem (with a count of distinct translations) and its explicit finite qualitative countermodel. No broader priority claim is made.

Next unresolved step: combine the large number of coherent translations with the ambient cubic lower bound and cross-scale exact signed-triple injectivity. The finite construction shows that a qualitative matching argument is insufficient. The unbounded deadline theorem remains open.
