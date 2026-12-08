# Coherent common popular offsets in simultaneous genuine pair-sum and gap readouts

Written proof, not a pinned Lean result. This strengthens item 6 of JointGapAndPairSumReadouts.md, which did not require the two sets of popular offsets to agree. In particular it supplies common offsets in the SAME original rank blocks, not just independent sets of offsets or independent finite donors.

## 1. Statement

Suppose an infinite ordinary B3 set A of positive integers has increasing enumeration a_i <= D i^3. There exist disjoint U subset A+A and V subset Delta (the actual positive difference set of A) satisfying all six conclusions of JointGapAndPairSumReadouts.md, with the following stronger sixth conclusion.

There are constants c,C>0 and an integer R>12 depending on D, and a single decomposition of both readouts into blocks indexed by M=R^j, each with original endpoints of ranks in [M,12M), such that for every sufficiently large H there are at least c H integer offsets 1<=t<=H for which at least c log H DISTINCT blocks with

    2^(-1/3) H^(1/3) <= M <= H^(2/3)

simultaneously contain a positive U-difference and a positive V-difference equal to t, each using four distinct original sites. The U and V comparisons in any such block use eight distinct original sites altogether. Every such t is nonnative. Combining a U comparison from any of these blocks with a V comparison from any of them gives at least c^2(log H)^2 distinct actual eight-site equalities of four terms against four terms (one need not claim that all these equalities are pairwise vertex-disjoint). In particular the two sets of popular offsets have a common positive lower density, and the witnesses may be synchronized at the original block level.

The rest of the conclusions include |U intersect [1,X]|, |V intersect [1,X]| comparable to sqrt(X), all nonzero full-union ordered difference multiplicities O(log(2+|t|)), separate U and V difference multiplicities <=1 at every native shift, the exact exclusions (V+V) intersect Delta = empty and (U+V) intersect (A+A) = (U-V) intersect (A+A) = empty, and positive lower density of each of U+U, V+V, U+V, U-V among positive integers.

## 2. Native counting facts

An interval of length L contains O((L+1)^(1/3)) sites of an ordinary B3 set, by counting its distinct unordered triple sums including repetitions. Rank-separated pools of size M with a rank gap >=M consequently have every positive cross-pool gap >=c_0 M^3 for large M. All the site and label bounds below are uniform in the block and in the arbitrary actual parent.

The full positive native gap count through H is O_D(H^(2/3)): for each gap a-b in [1,H] use every c in A intersect [1,H] other than a,b. The proper signed value a+c-b is in [1,2H]. Each value has at most one negative site and one unordered positive pair by B3, hence at most two ordered choices. Since |A intersect [1,H]| >=c_D H^(1/3), this bounds the size of any finite subfamily of such gaps, thus also the full infinite gap count. This argument independently recalls the earlier native count, not a new bound.

For all disjoint four-site comparison records of a fixed target t below (two plus/two minus or three plus/one minus, and their negatives), fixing one site in one specified slot determines at most six choices for the other sites: move signs to get either an ordinary triple or a proper signed triple, each unique up to permutations among like signs. This applies to arbitrary pools and blocks. Each site is in at most a constant number of records at any fixed t, including the constant number of graph-role and orientation choices. With O(M) sites in a block the record count is O(M), and the intersection graph of records has bounded degree. This is the key genuine B3 input.

## 3. One block, six graph classes

Choose R sufficiently large and a power of two. At scale M=R^j use three pairs of rank pools, each pool of size M:

* main pair: low [M,2M), high [3M,4M);
* auxiliary V pair: low [5M,6M), high [7M,8M);
* auxiliary U pair: low [9M,10M), high [11M,12M).

All these roles are disjoint across blocks. Let q be the largest power of two with 2q^2<=M. In each pair independently assign the actual low and high sites to slots by uniform permutations on the M slots. There are two disjoint graph classes of q^2 slots on either side, with unused slots isolated. Each class is the q-regular affine incidence graph between points (x,y) and lines (u,v) of F_q^2, with y=ux+v. It has q^3 edges and is C4-free (two distinct points have at most one common line, also two distinct lines at most one common point).

On the main pair call the two classes U0,V0 and output respectively high+low and high-low. On the auxiliary pairs call them V1,V2 and U1,U2, output both with the corresponding sign. Ultimately U is the union of the three U classes, V the three V classes, after deletions. In particular all selected edges in different classes use disjoint sites, even U0 and V0 on the same underlying raw pools. All labels in the block are in [c_0 M^3,C_D M^3] by the rank separation and cubic budget. Increase R so the blocks' label ranges are disjoint, and any two labels in different blocks differ by at least c_0 M^3/2 for the larger block M.

For k prescribed vertex-disjoint edges in a pool pair, with their prescribed class (or the union of its classes), their joint selection probability is at most q^k/(M)_k <= (e q/M)^k, since conditioning on all left slots gives at most q eligible right slots per edge and (M)_k >=(M/e)^k. This last inequality follows from the monotonicity of the geometric mean of the first k factors and M! >=(M/e)^M. Across pool pairs and blocks multiply these bounds. In particular a prescribed proper two-edge record is selected with probability O(1/M). Fixing t, the bounded-degree record intersection graph gives bounded moments of every FIXED order for its single-block selected-record count: colour the records in a fixed number of classes of disjoint records; each class has O(M) records, and its l-th factorial moment is at most (C M)^l (C'/M)^l for fixed l, by the matching bound. The same holds after conditioning on any event of probability >=1/2 in that block.

For same-readout comparisons sharing an endpoint, a nonzero target t is native. B3 rules out a native t for any four-distinct same-readout comparison (move the native pair across the equality to obtain three terms on either side; two distinct unmatched sites cannot both be supplied by one new site). For a native t the other two endpoints in a shared-endpoint comparison are pinned by Sidon; they belong to one fixed role class if they can occur at all. The C4-free graph gives at most one common neighbour. Globally the low and high pools and class assignments are disjoint, so there is at most one ordered difference representation at a native t within U, and likewise within V. All actually selected mixed U/V comparisons have four distinct endpoints. Thus at every fixed t, the expected number of proper single-block comparisons is O(1); the exceptional shared-endpoint comparisons are deterministically at most two for t nonzero. Equal labels of distinct same-type edges cannot occur by Sidon. Mixed label coincidences are included in the proper comparison count at t=0.

## 4. Energy and spacing acceptance without destroying the main symmetries

For each of the four auxiliary families U1+U2, V1+V2, U1+V1 and U1-V1, consider its selected ordered representation histogram before deletion. The last family is positive because all U auxiliary endpoints are above all V auxiliary endpoints. Every record has four distinct sites; by the fixed-site counting in Section 2 and the matching probability bound, its representation count has uniformly bounded second moment at every target. This is true for four-plus sums as well, since fixing one site leaves an ordinary triple; for mixed signs fixing one leaves a proper signed or ordinary triple. All targets have magnitude O_D(M^3). Hence the expected sum of squares of each histogram is O_D(M^3). By Markov and a union bound, the event G_E that all four energies are <=K_D M^3 has probability >=3/4 for a sufficiently large fixed K_D. Crucially G_E involves ONLY auxiliary permutations, and is independent of the main pair.

Set h_M=floor(M^(1/4)). An offending pair consists of two distinct selected edges (any of the six classes) whose output labels differ by at most h_M, including coincidence. The expected number of offending pairs is O(h_M+1), by Section 3. Let G_S be the event that their number is <=q^3/4. Its failure probability conditional on G_E is O((h_M+1)/q^3)=o(1). Condition on G_E and G_S, whose joint probability is >=1/2 for all sufficiently large M, and then delete EVERY edge incident to an offending pair. At most q^3/2 edges are lost in total, so every graph class retains >=q^3/2 edges; surviving labels are all distinct and separated by >h_M within the block. Use independently conditioned permutations at distinct blocks. Discard the finitely many small blocks.

The choice of the smaller polynomial spacing h_M instead of spacing of order M^(3/2) is deliberate: it still gives a logarithmic global multiplicity bound, but makes the survival of prescribed constant-size comparison witnesses uniform.

## 5. Exact signed swap and simultaneous same-block witness survival

Use the two FULL raw main pools (before assigning their disjoint class slots). Let N_M(t) be the number of ordered two-edge comparisons of raw sums with difference t>0 and four distinct endpoints. There is an exact bijection to raw gap comparisons with the same t, by swapping the low endpoints:

    (h1+l1)-(h2+l2) = (h1-l2)-(h2-l1).

All endpoints in the quartet remain distinct. By Section 2, N_M(t)<=C M and no native t occurs. Fix t>h_M.

Call an ordered pair of one raw sum comparison and one raw gap comparison compatible if their eight endpoints are all distinct and their four output labels are pairwise separated by >h_M. For a fixed raw sum comparison, at most O(1) raw gap comparisons at this t meet its four sites, by the fixed-site bound. At most O(h_M+1) further raw gap comparisons have a label within h_M of one of its two labels: every raw gap label is unique by Sidon, and at fixed t either label specifies the other and there are at most two possible orientations. Thus the number of compatible pairs is at least

    N_M(t) (N_M(t)-C(h_M+1)).

In particular, for any fixed gamma>0 and N_M(t)>=gamma M this is >=N_M(t)^2/2 for sufficiently large M.

For any such compatible pair E, the exact probability that its two sum edges belong to U0 and its two gap edges belong to V0 is

    p4 = L(q)^2 / (M)_4^2,
    L(q) = q^3 (q^3-2q+1).

Indeed L(q) is the count of ordered disjoint edges in one q-regular graph; the classes have disjoint slots, and the four specified sites on each side have uniformly distributed distinct positions. Therefore p4 is comparable to M^(-2). Conditioning on G_E leaves this probability unchanged.

We now check uniform survival conditional on E and G_E. The eight specified main endpoints have positions distributed uniformly among the indicated disjoint edge pairs in their respective classes. Conditional on their exact positions, all other main positions are uniform among remaining slots. For any additional main edge with at least one unspecified endpoint, its chance of selection is <=q/(M-4), by first conditioning on the position of the other endpoint. If both endpoints are specified, it is either impossible (different classes or an edge in the wrong class), one of the four prescribed edges, or a crossing edge between the two prescribed disjoint edges in one class. The probability of a given crossing edge is exactly at most

    q^3(q-1)^2/L(q) = (q-1)^2/(q^3-2q+1) = O(1/q),

since a crossing edge has q^3 choices, and the two other incident edges each have q-1 choices. This remains true when the two disjoint edges in the other class are prescribed, because their slot sets are disjoint. An additional auxiliary edge has conditional probability at most (4/3) times its unconditional O(q/M). Since q is comparable to sqrt(M), every additional raw typed edge has probability O(q/M) uniformly conditional on E,G_E.

There are only O(h_M+1) raw typed edges whose label is within h_M of any of the four prescribed labels: unordered pair sums and directed positive gaps are separately injective, and each raw typed edge belongs to at most a fixed number of allowed class choices. The other prescribed labels are separated by compatibility. A union bound therefore gives probability O((h_M+1)q/M)=o(1) that ANY of the four prescribed edges participates in an offending pair.

Also G_S fails with probability o(1) conditional on E,G_E, not merely unconditionally. To see this, for each target |t'|<=h_M, proper four-site records involving one of the eight fixed sites number O(1) by Section 2. Records avoiding the fixed sites number O(M), and conditional on the fixed positions their selection probability is O(1/M): the two disjoint edges have at most q eligible right positions each out of at least M-4, and auxiliary conditioning costs at most 4/3. The deterministic native exceptions contribute O(h_M+1) in total. Summing gives expected offending count O(h_M+1) even conditional on E,G_E. Markov bounds the conditional failure by O((h_M+1)/q^3). This conditional check is necessary because the unconditional failure bound alone is not smaller than p4.

It follows that for every compatible pair, in the final conditioned-and-deleted block its four edges all survive with probability >=p4/2 for large M, uniformly over all raw witnesses. The denominator P(G_S|G_E)<=1 only improves this lower bound. Let r_U(M,t),r_V(M,t) be the surviving main-class positive difference counts. For t>h_M and N_M(t)>=gamma M,

    E[r_U(M,t) r_V(M,t)] >= (p4/2) N_M(t)^2/2 >= c_gamma>0.

The fourth moments of r_U and r_V are uniformly bounded by Section 3, since these are proper records and conditioning costs at most two; deletion only reduces them. Cauchy gives E[(r_U r_V)^2] <=C. Another Cauchy inequality then gives P(r_U>0 and r_V>0) >=c'_gamma>0. This is a SAME-BLOCK probability, not an assertion that two separate marginal popular-offset distributions intersect.

## 6. Many synchronized actual shells at common offsets

For each large H take the band J(H) of blocks H^(1/3)<=M<=H^(2/3); write k=|J(H)|, comparable to log H. In one such block, all M^2 full raw main sum labels are distinct and lie in an interval of length O_D(M^3). Divide that interval into bins of integer diameter <=H; their number is at most C_D M^3/H+2. Cauchy on bin occupancies gives at least

    (M^4/(C_D M^3/H+2)-M^2)/2 >= c_D M H

unordered distinct-label pairs in the same bin for sufficiently large H. Here H<=M^3 and H/M>=H^(1/3). At most 2M |Delta intersect [1,H]|=O_D(M H^(2/3)) of these comparisons share one endpoint, and at most O(M(h_M+1)) proper comparisons have difference <=h_M. Both losses are o(M H), uniformly over the band. Hence

    sum_{h_M<t<=H} N_M(t)/M >= c_D H.

Set w_M(t)=N_M(t)/M for t>h_M and 0 otherwise. Every w_M(t)<=C, so summing over M in J(H) and averaging over t shows that at least eta_D H offsets have sum_M w_M(t)>=eta_D k, for some eta_D>0. Each of those offsets has w_M(t)>=gamma_D>0 on at least gamma_D k blocks (use the uniform upper bound C). These deterministic offsets and blocks are specified by the raw parent, before randomization.

By Section 5, independently across its specified blocks, such a t has positive surviving main differences in BOTH classes with probability at least c_D>0. A Chernoff lower-tail bound gives probability <=exp(-c'_D k) of fewer than c''_D k simultaneous successes. For each dyadic H, the expected number of failures among the deterministic offsets is <=H exp(-c'_D k). Markov gives probability O_D(exp(-c'_D k)) of losing more than half the eta_D H offsets. This is summable over dyadic H since k is comparable to log H. Borel-Cantelli proves that almost surely, for every sufficiently large dyadic H, at least eta_D H/2 offsets have >=c''_D k synchronized blocks. For intermediate H use the previous dyadic scale H0 in [H/2,H]; this gives the claimed band with the factor 2^(-1/3). All such offsets are nonnative. The eight sites of every two-class witness are distinct, by the graph-slot assignment. Across blocks the pools are also disjoint. The exact four-against-four equalities follow by equating the two differences and moving the negative terms.

## 7. The other readout properties hold in the same realization

Every class retains >=q^3/2 labels at each accepted block and has <=q^3; geometric physical separation gives square-root counts for U and V through every sufficiently large X. Each auxiliary representation histogram only loses terms on deletion, and each corresponding pair of classes retains >=q^6/4 ordered combinations. Cauchy and the accepted energy <=K_D M^3 show that each of the four auxiliary output families has Omega_D(M^3) distinct outputs bounded above by O_D(M^3), all positive. Thus all four full sumsets/difference sets have positive lower density by the fixed scale ratio.

The exact mixed exclusions follow since U+V in A+A would give a+b+c=d+x+y for four U/V endpoints a,b,c,d with d different from the three positive sites, and U-V gives the analogous equality with c negative. The exclusion V+V in Delta gives h+h'+y=l+l'+x: the high endpoints are in roles disjoint from all low endpoints, so their two occurrences cannot both be matched by x alone, even when the highs coincide. The separate native difference multiplicity bounds of Section 3 persist.

For the full-union O(log(2+|t|)) bound at a fixed t>0, comparisons within a block require h_M<t, and comparisons in different blocks require c_0 M^3/2<=t for the larger block. Thus all comparisons are in blocks M<=C_D(t+1)^4; there are O_D(log(2+t)) such blocks. Exclude the at most two shared-endpoint native representations, and consider proper disjoint four-site records. Their intersection graph has bounded degree globally at this t by Section 2. Colour it with a fixed number of colours of disjoint records. Assign each required edge at block M weight M^(-1/2). The sum of products of the two required edge weights over all eligible records is O_D(log(2+t)): use M^(-1/2)M'^(-1/2) <= (M^(-1)+M'^(-1))/2, bounded incidence at each actual site, and O(M) sites per block. The matching bound of Section 3, multiplied by at most two per touched block for the joint acceptance conditioning, shows the probability that any prescribed l records of one colour all survive is bounded by C^l times their weight product. The factorial union bound for that colour is therefore

    P(at least l surviving records) <= (C_D log(2+t))^l/l!.

Taking l a sufficiently large constant times log(2+t), summing over the fixed colours and then over t gives a summable failure bound. Almost surely the desired multiplicity holds for all but finitely many t, and each exceptional t has finitely many comparisons by the same physical cutoff. Intersect this full-probability event with the full-probability event in Section 6. This proves all properties simultaneously, not on separately chosen readouts.

## 8. Exact sparse barrier to using just the synchronized pattern

The new eight-site equalities alone are not forbidden by B3, even with arbitrarily many distinct shells at ONE common nonzero offset. Here is an explicit sparse infinite genuine B3 model of that limitation.

Use base B=32, constant t=1. In block j reserve eight new consecutive powers of B, six free small digits e1,...,e6 and two larger band digits L,H (L<H). Set highs a=H+e1, c=H+e3, e=H+e4, g=H+e6; lows b=L+e2, d=a+b-c-1, f=L+e5, h=1-e+f+g. Then (a+b)-(c+d)=1 and (e-f)-(g-h)=1. The eight sites are distinct; their lows lie near L and highs near H, and successive blocks are separated. All are positive. In a balanced relation of length at most three terms on each side, substitute d and h from their definitions. The coefficients of each digit and of the constant 1 have magnitude at most six. If the resulting integer linear combination of powers of 32 is zero, every coefficient is zero (largest nonzero digit dominates the sum of all smaller digits with coefficients at most six). In each four-site group the vanishing of its three independent free digits requires the original coefficients to be a multiple of the displayed signed four-site relation. A nonzero multiple uses at least four units of absolute coefficient; two nonzero groups would require at least eight, whereas the balanced relation has at most six. One nonzero group alone has a nonzero constant coefficient, impossible. Hence all original coefficients vanish and the row is genuine B3. The same t=1 is realized in infinitely many disjoint actual blocks, with eight distinct sites each time. This example is exponentially sparse and fails the bounded-cubic hypothesis; it does not satisfy the global spacing/multiplicity of the constructed dense readouts. It merely shows that the exact configuration, without quantitative global density, is not a forbidden finite pattern.

## 9. Remaining obligation

This is a new necessary consequence of a hypothetical bounded-cubic genuine parent, not a proof or disproof of Erdos41.erdos_41. The crucial synchronization was obtained by randomizing disjoint main roles on the SAME raw pools, the exact signed swap, and a conditional witness-survival estimate, with separate auxiliary roles for the dense sumsets. A comparison of independently constructed U and V or a union bound on their two marginal popular sets would not justify the result. The common equalities have four terms on each side; nothing above reduces them to forbidden triple equalities. It remains to force an incompatibility using the simultaneous original embedding and cubic height, beyond these eight-site patterns. No new exhaustive rank search, guard recovery, or upstream root submission. No Lean kernel claim.
