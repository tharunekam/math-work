# Common-shift native-offset rectangles in later rank blocks

Written mathematical proof only; not a pinned Lean verdict. This extends CoherentJointPopularOffsets.md in a different direction from NativeCentreRectangles.md: one common INTEGER shift x works across a logarithmic band of LATER blocks, and the common stencil consists of the SAME actual EARLY sites. The inputs are the raw proper four-site differences of pair sums, not high-order basis reservoirs or independently chosen cohort shifts.

## Theorem

Assume A={a_1<a_2<...} is an ordinary integer B3 row of positive sites with a_i<=D i^3. There are constants c,epsilon>0 and an integer R>4, depending only on D, with the following property for every sufficiently large integer H.

Let P=A intersect [1,floor(H/4)], m=|P|. Take the disjoint rank blocks with M=R^j satisfying H^(1/3)(log H)^2 <= M <= H^(2/3), each having raw low pool [M,2M) and high pool [3M,4M) in rank notation. Each block admits a fixed split of its two pools into four disjoint role classes H+,H-,L+,L-. There are at least c H distinct integer shifts x in [1-floor(H/4),H-1] such that the following holds, with the SAME split for all x.

For ANY positive integers r,t with r(t+1)<=c log H, one can pack rectangles covering at least epsilon m of P. Each rectangle has exactly L=floor(H^(1/5)) distinct early sites Q subset P, r distinct blocks, and t distinct high-positive drivers a in each of those blocks. For every selected driver a and p in Q there are actual sites l in L+, b in H-, d in L- of that driver's block such that

    a+l-b-d = x+p in [1,H].                             (1)

All the late triples (l,b,d) are pairwise site-disjoint across all cells and rectangles. Drivers are distinct across rectangles and disjoint from all the triples. The sets Q of different rectangles are disjoint. Each rectangle uses the SAME old set Q and the SAME x in all its r blocks. The shift x is common even to different rectangles of the packing. No claim of disjointness between packings for different x is made.

In particular r can be proportional to log H for fixed t, or t can be proportional to log H for fixed r. Every old stencil has polynomial size, and a positive fraction of the entire early pool is covered, not merely one growing stencil. This is a necessary all-budget structural condition, not a resolution of the original root.

## 1. Density of proper raw comparisons and disjoint roles

The finite B3 triple count gives |A intersect I|=O((|I|+1)^(1/3)) for every integer interval I. The assumed upper rank height gives |A intersect [1,Y]|>=c_D Y^(1/3) for large Y. Thus m is comparable to H^(1/3). The full positive native gap set Delta has |Delta intersect [1,H]|=O_D(H^(2/3)): for each distinct gap u-v in that range, add every w in A intersect [1,H] except u,v to obtain the proper signed word u+w-v. Each such word's integer value in [1,2H] determines its negative site and unordered positive pair by B3. Consequently at most two of these choices give any one value. Apply to arbitrary finite gap subfamilies and use the lower site count. This recalls the earlier full-gap estimate.

For a block M, the M^2 raw high+low labels are all distinct by Sidon (which follows by padding from B3). They occupy an interval of diameter O_D(M^3). Partition into integer bins of diameter <=H. There are <=C_D M^3/H bins since M^3>=H. By Cauchy the number of unordered distinct-label pairs in a common bin is at least

    (M^4/(C_D M^3/H)-M^2)/2.

For M<=H^(2/3) this is >=c_D M H for large H. At most 2M |Delta intersect [1,H]| of these pairs share an original endpoint: the two nonshared endpoints give the native gap, which uniquely determines them. This is o(MH). Therefore there are >=delta_0 M H raw proper four-distinct comparisons

    a+l-b-d = u,  1<=u<=H,

with a,b high and l,d low. Randomly partition each pool into its positive and negative roles by independent fair bits. Each proper ordered record has probability 1/16 of lying in the designated four distinct roles, so choose a split with >=delta M H surviving records, delta>0 depending only on D. The split is fixed now. No requirement that each role be exactly half-size is needed. Since the role pools are disjoint, any two distinct records at the same u have disjoint sites: equality of their four-term signed values, with a common site of the same role, cancels to a triple equality; role disjointness then forces all four sites identical. In particular fixing a and u leaves at most one record.

The number k of rank blocks is comparable to log H; the old pool is disjoint from all of them because its size is O_D(H^(1/3)) and the minimum M has the extra log^2 H factor. Their physical heights need not be similar.

## 2. Exact incidence constraints at one shift

For x in I_H=[1-floor(H/4),H-1], make a graph between the high-positive drivers of a block and the actual old sites p in P. Its edge (a,p) exists if (1) has a record in the fixed role pools. The record is unique. Write it as the five-site signed equation a+l-b-d-p=x.

For any two distinct records at the SAME x, at most one role can agree. Indeed subtraction gives

    a+l+b'+d'+p' = a'+l'+b+d+p.

If two corresponding roles agree, cancel them to get equal three-term multisets. The five role pools (including the old one) are pairwise disjoint, so equality of the remaining multisets forces agreement of every other corresponding role too. This contradicts distinctness. This argument includes p=p' and a=a' cases. In particular each column p has pairwise disjoint late records; each row a has disjoint late triples; and a given non-driver late site can occur at most once in each row. Drivers never occur in the other late roles.

Let R_j(x) count edges in block j, using M_j as the upper bound on driver count, including unused slots. Every surviving raw record of offset u gives one edge at x=u-p for EACH p in P. Hence

    sum_(x in I_H) R_j(x) >= delta M_j H m,
    0<=R_j(x)<=M_j m.

Average R_j(x)/(M_j m) over the k blocks, calling the result d(x). Since |I_H|<=2H, sum_x d(x)>=delta H and 0<=d(x)<=1. At least delta H/2 shifts have d(x)>=delta/4. Fix any such x, and write d=delta/4 (decrease delta if necessary so d<1). All further work at this x is deterministic.

## 3. Multi-block dependent choice with one common early stencil

The following argument applies to ANY residual incidence graphs at this x with mean normalized density >=d/2, still using the ORIGINAL denominators M_j and m, regarding removed vertices as isolated.

For each p let f_j(p) be its residual degree in block j divided by M_j. At least (d/4)m old sites have mean_j f_j(p)>=d/4; otherwise the total mean over p would be less than (d/2)m. For every such p at least (d/8)k blocks have f_j(p)>=d/8, by the same bounded-variable argument.

Choose r ordered distinct blocks uniformly, then t ordered distinct driver slots uniformly in each chosen block (unused slots have zero incidence). For r<=d k/16 and t<=d min M_j/16, the probability that any of the preceding old sites is adjacent to every selected driver is at least

    (d/16)^(r(t+1)).

Indeed at each block choice at least d k/16 good blocks remain, and in each such block at least d M_j/16 adjacent slots remain at every one of the t draws. Thus the expected cardinality of the common old neighbourhood is at least

    (d/4)m (d/16)^(r(t+1)).

Choose c>0 small so r(t+1)<=c log H implies r<=d k/16 for all sufficiently large H, and c log(16/d)<=1/12. The bound is then >=c_D' H^(1/4). The restriction on t is automatic since M_j is polynomially large. Some choice of distinct blocks and drivers realizes this many common old sites.

Within one selected block, words in the same column already have disjoint sites by Section 2. Across different columns a non-driver site appears at most once per selected row, hence at most t times. Put a conflict edge between two old columns if any of their late triples in ANY selected block reuse a site. For each column, its 3t sites in a block each conflict with at most t-1 other columns, so the maximum degree is <=3rt(t-1). Drivers are not among those triple roles. A greedy independent set therefore has size >=c_D' H^(1/4)/(1+3rt(t-1)). This exceeds L=floor(H^(1/5)) for all large H uniformly in the allowed r,t. Choose exactly L columns. Across blocks the sites are already disjoint, so this is an actual rectangle of the required type.

## 4. Packing at the SAME x without consuming the density

After choosing a rectangle remove its L old sites and all its used late sites (including drivers) from subsequent incidence graphs. Let B be the number of old sites removed so far. In any one block at most t(3L+1) sites are consumed per participating rectangle, hence at most 4t B in total. An old site deletion removes at most M_j edges in block j. A late site deletion removes at most m edges there, because the records in any one column p are disjoint. Thus relative to the initial normalized density in any block, the loss is at most

    B/m + 4t B/M_j.

Uniformly in the permitted r,t, 4t m/min M_j tends to zero by the extra log^2 H rank margin. In particular the mean loss is <=2 B/m for large H. As long as B<=d m/8 the residual mean is >=3d/4, enough for Section 3. Continue until B>=d m/16, which is possible by the fixed L=o(m) step size: before the final step B<d m/16. Every selected old stencil and every used late site is permanently removed. This proves the simultaneous disjoint packing with epsilon=d/16 (or smaller), and the same x throughout. All parameters may be chosen uniformly for the at least delta H/2 good shifts.

## 5. A finite exact barrier, including the common global shift

Mere existence of arbitrarily large such rectangles, even with a common shift across arbitrarily many blocks, does not contradict B3. In a free abelian group choose independent basis elements X, p_i, a_{j,u}, l_{j,u,i}, b_{j,u,i} for any finite index ranges. Define the additional actual sites

    d_{j,u,i}=a_{j,u}+l_{j,u,i}-b_{j,u,i}-X-p_i.

All the basis elements except X are actual sites, together with the d sites. These obey (1) with x=X, and all prescribed late triples are disjoint. To prove B3, cancel common sites in any balanced relation of length at most three per side. The independent private l and b coordinates force a nonzero coefficient k on a d site to be accompanied by coefficients -k on its private l and +k on its private b. Each such bundle uses 3|k| units of absolute coefficient. The X coordinate forces the sum of the d coefficients to be zero. If there are any, the total absolute budget <=6 forces exactly one +1 and one -1 on distinct d cells, with their private l,b coefficients accounting for every other term. Then the a and p coordinates force the same driver and same old column, hence the same cell, a contradiction. If there is no d coefficient, independence of the actual remaining basis sites gives triviality. This proves B3 with repetitions.

Embed the basis as successive powers of 32. Each coordinate of a difference of two triple sums has absolute value <=6, so the largest nonzero coordinate dominates all lower digits. The integer embedding preserves B3. To place all old sites first, and the low and high pools of each block in increasing disjoint bands, add separate band offsets C*4^v to the sites in each pool, with C sufficiently large compared to all original absolute site values and their triple-sum differences. Equality of triples first forces equality of their base-4 band counts (each digit <=3), then equality of the original triple sums. The high offsets cancel between a,b in each block, the low offsets cancel between l,d, and the old pool offset is absorbed by replacing X by X minus that old offset. Thus (1) retains the SAME x across every block. All actual sites can be made positive by these offsets, and all offsets x+p_i equal the positive initial X+p_i. This is an arbitrary finite exact model, not a bounded-cubic infinite example. It can also accommodate disjoint old-column groups with different drivers, by restricting the displayed complete array.

## Remaining root obligation

The exact cancellation is stronger than independent per-offset abundance: it gives a common-shift packing with repeated actual old sites across a logarithmic band of later blocks, and covers a linear fraction of the old pool by disjoint polynomial stencils. The finite barrier shows why existence alone is insufficient. In particular no claim is made that packings at distinct x can be made disjoint or that any one x is an old native difference or a prescribed signed site value. To settle the unrestricted root one must extract an incompatible relation of length at most three on each side from the persistent integer density, or give an actual infinite cubic construction. No original solution or upstream submission; no Lean kernel claim.
