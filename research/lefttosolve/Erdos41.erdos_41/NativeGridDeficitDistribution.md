# Native-grid omission distribution (w48, written proof)

This is a complementary upper bound to NativeCentreRectangles and InverseAgeNativeStencil: a quantitative obstruction to near-saturation, not a theorem asserting that near-saturated arrays occur. In particular their existing logarithmic-arity extraction does not reach the required linear-arity regime. This is not a proof of the original root and has no pinned Lean receipt.

## Ordinary words

Let B,X_1,...,X_d be disjoint finite subsets of one genuine integer B3 set (triple sums with repetition unique as multisets), with all axes nonempty. A cell x is occupied if T-sum_j x_j is a sum of three distinct B sites. Such a word is unique. Fix axis i, of length k, let m=|B|>=3k, h=m-3k, L=diam(B), Delta=diam(X_i). A parallel line has shift u=sum_{j!=i} x_j and e missing cells. Translate B to [0,L], adjusting T by -3 min(B).

Words in a single line are disjoint. Indeed x+U=x'+U' with one common old site cancels to a forbidden equality of three-site multisets, because x and x' are distinct and external. Thus its unused set C has h+3e members. Write H(u)=k(T-u)-sum(X_i). Exact conservation gives

    H(u)=sum(B)-sum(C)+sum_{x missing}(T-u-x).

If e<k, every missing formal value belongs to [-Delta,3L+Delta], by comparison with one occupied value. Hence for all lines with e<=E<k,

    sum(B)-hL-E(3L+Delta) <= H(u) <= sum(B)+E(3L+Delta).

Their shifts lie in one interval of width W(E)=[hL+2E(3L+Delta)]/k, with no prescribed centre. Complete lines give the stronger exact width equal to the difference between sums of the h largest and h smallest B sites divided by k (equivalently the analogous difference for 3k sites). A full grid therefore requires k sum_{j!=i} diam(X_j)<=min(h,3k)L.

A second, independent comparison removes the external driver diameter entirely. For two lines each missing at most E<k/2, their common occupied driver indices have size s>=k-2E. The two used 3s-subsets of B have sums differing by s(u-u'). Therefore

    |u-u'| <= min(3s,m-3s)L/s <= (h+6E)L/(k-2E).

This bounds the entire set of good shifts in one interval; take the minimum of the two width bounds where both apply.

If r=d-1<=3, shifts of distinct lines are distinct integers by B3 (pad shorter sums with the same site), and the disjoint cohorts recover each coordinate. Put M=product_{j!=i}|X_j|, N(E)=number of lines with e<=E. Then

    N(E)<=min(M,1+floor(W(E))),
    total missing cells Z=sum_{E=0}^{k-1}(M-N(E))
       >=sum_{E=0}^{k-1}max(0,M-1-floor(W(E))).

The first width is only asserted for E<k, and the second only for E<k/2. Neither is improperly extrapolated to empty lines.

For d=4, all axes of length k=m/3, and L<=D m^3, the second width at E<=eta*k, eta<=1/4, is at most 324D eta*k^3. With fixed sufficiently small eta>0 depending on D, at most half the k^3 lines can meet that threshold for large k. Thus the missing-cell fraction is at least eta/2. This holds with arbitrary external driver diameters. It rules out almost-full linear-size four-axis grids at every fixed cubic old-pool budget, not the existence of smaller rectangles.

For complete lines, their omitted sum is const+k*u. If h=0 there is at most one line. If h=1 and at least two other axes have length >=2, the four complement sites are a genuine parallelogram, violating the Sidon consequence of B3. In general completeness requires M<=binom(m,h) when r<=3, since distinct shifts give distinct complements. For d=4 equal length k and m=3k+2, this already fails for large k without a diameter bound.

## Lower-density anchors and signed role-separated stencils

For any nonempty finite H subset of the same parent in an integer interval of length R, add all unordered (3-r)-words of H with repetitions to each good shift, r=1,2,3. For a shift interval of width W,

    N(E)*binom(|H|+2-r,3-r)
       <= binom(3,r)*(floor(W)+(3-r)R+1).

Each output is a unique three-site multiset, and there are at most binom(3,r) choices for its driver positions. H may overlap driver pools; the disjoint driver cohorts recover the line. For r=3 the empty anchor word is counted once. If the parent has positive cubic lower count, take R=max(fixed positive threshold,ceil W) and H the initial R physical sites (i.e. A intersect [1,R]). This gives N(E)<=C(W+1)^(r/3). For r=1 the same exponent follows without a lower-density hypothesis from the finite local B3 count. With m=3k, L<=D m^3 and all other axes of size >=kappa*k, the preceding near-saturation deficit conclusion now holds in dimensions 2 and 3 as well, with constants depending on the parent's lower count.

The result also handles proper signed old words. Let B_1,B_2,B_3 and all X_j be mutually disjoint finite subsets of one B3 parent. Fix epsilon_l,delta_j in {+1,-1}. Occupancy means sum_l epsilon_l b_l = T-sum_j delta_j x_j, b_l in B_l. Signed words are unique by moving negative terms across the equality and applying B3. In a line, each role site occurs at most once: two occupied cells sharing one role site give a four-term equality with opposite sides having distinct external drivers, and cancellation yields a forbidden three-term equality. For m_l=|B_l|>=k, L_l=diam(B_l), take common occupied indices of any two E-good lines, E<k/2, of size s>=k-2E. Compare used s-subsets separately in each role, so absolute shell positions cancel:

    s|u-u'| <= sum_l min(s,m_l-s)L_l,
    W_signed(E)=sum_l (m_l-k+2E)L_l/(k-2E).

Here u is the signed sum of the other axis choices. For r<=3 these signed shifts are distinct by B3 after moving negatives and padding. Thus the interval count and truncated deficit bounds apply even for widely separated role pools and arbitrary external heights.

Let q be the number of negative roles among the r signed external drivers. For each good line add all (3-r)-words from H avoiding those q negative sites. These outputs are proper signed triples, with disjoint positive and negative multisets within each. Equality of two such outputs moves the negative terms across, giving equal ordinary triples; disjointness within each representation recovers the positive and negative multisets separately. There are at most binom(3-q,r-q) choices of positive driver positions, and the negative driver roles are uniquely recovered. Thus for |H|>q,

    N(E)*binom(|H|-q+2-r,3-r)
       <= binom(3-q,r-q)*(floor(W_signed(E))+(3-r)R+1).

For r=3 use one empty word regardless of H. A positive cubic lower-count parent again gives N(E)<=C(W_signed(E)+1)^(r/3). If m_l=k, sum_l L_l<=D*k^3 and other axes have >=kappa*k sites, the same positive global missing fraction follows for all r=1,2,3, independently of absolute physical shell positions.

## Verification and limitation

The local exact regression checks genuine B3 donors, disjointness, integer conservation, all omission thresholds, driver-free width, integrated deficit, signed anchor fibres with overlapping anchors and nontrivial multiline patterns. Its results are native finite checks, not a kernel proof. This constrains near-saturation and adaptive omissions, not existence of a uniformly cubic infinite B3 row. The existing logarithmic-band rectangle construction uses line lengths much smaller than the available old pools. No contradiction or construction of the unrestricted root follows.
