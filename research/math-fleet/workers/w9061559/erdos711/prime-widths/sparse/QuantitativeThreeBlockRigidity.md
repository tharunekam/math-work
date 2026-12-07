# Quantitative three-block rigidity for arbitrary integer phases

Written theorem, not a native Lean or upstream stock verdict. This develops the refinement proposed in CrossingCapacity.md, using the actual displacement of the middle-block endpoints rather than bounding it by a single row period.

## Theorem

For every positive integer n and every multiple K of 4 with K >= 40, any family of at most

    floor((1681/1680)^2 K^2)

distinct positive periods at most n, with arbitrary independent residue classes, admits distinct representatives in every interval of K*n consecutive integer slots. The bound is uniform in the offset and all phases. A corresponding strict open interval has length K*n+1.

This improves the leading coefficient 1 in the earlier elementary quadratic sparse-family guarantee for unrestricted integer periods. It does not improve the polynomial exponent for all n periods, nor establish the unrestricted modular child. No external novelty claim is made.

## 1. Exact displacement bound

Consider t >= 1 distinct rows in three consecutive n-slot blocks A,B,C. Use the letters also for their occupied-site sets, with cardinalities a,b,c. For each period d write x,y,v,z for its last A hit, first B hit, last B hit and first C hit. Every block contains at least one hit. Thus y-x=z-v=d, and v-y is a nonnegative multiple of d. The maps d -> (x,y) and d -> (v,z) are injective, so the missing pair counts are L=ab-t >= 0 and R=bc-t >= 0.

Let mu be the arithmetic mean of B. Summing the centered coordinates on each complete cut grid and subtracting the missing pairs gives the exact identity

    sum_d (v_d-y_d)
       = sum_{(x,y) missing on left} (y-mu)
         - sum_{(v,z) missing on right} (v-mu).

Indeed the complete left and right grid sums are a*sum_B(y-mu)=0 and c*sum_B(v-mu)=0. Each term on the right is bounded above by max B-mu or mu-min B, respectively. Consequently

    sum_d(v_d-y_d) <= L(max B-mu)+R(mu-min B)
                     <= max(L,R)*(n-1).

If a row is multi (v>y), then v-y >= d. Also its first hit in the n-slot block is at most d slots from the left (using one-based slots), and its last hit is at least n-d+1. Hence v-y >= n+1-2d. The maximum of d and n+1-2d is at least (n+1)/3, for every d. For M multi rows this proves

    M*(n+1) <= 3*max(L,R)*(n-1), so M <= 3*max(L,R).

This is independent of the size of the smallest period. In particular, for zero missing pairs every row must be single.

## 2. Strengthened sum-difference collision bound

Write u=t-M for the number of single rows. Each gives an outer pair (x,z) with sum 2y and difference 2d. These u selected pairs have distinct differences, and their sums occupy at most b values. Cauchy-Schwarz on their sum multiplicities gives at least (u^2/b-u)/2 unordered equal-sum collisions.

On the complete grid A x C, swapping the C-coordinates of two pairs is a bijection between unordered equal-sum and equal-difference collisions. A difference multiplicity r is at most min(a,c), because either endpoint determines the other. At least u difference classes are nonempty. Thus their total collision count is at most min(a,c)*(ac-u)/2, using r(r-1) <= min(a,c)*(r-1) in every nonempty class. Consequently

    u <= ac,
    u^2 <= b*u + b*min(a,c)*(ac-u).                         (*)

This uses the maximum difference-class multiplicity, unlike the earlier bound based only on the total excess. It also applies to real occupied sites.

## 3. Near-square triples impossible

For t >= 1600, suppose all three occupancies are <= (21/20)*sqrt(t). Then L,R <= (41/400)*t. The displacement estimate forces u >= (277/400)*t. Also ac <= (441/400)*t and hence ac-u <= (164/400)*t. The left-hand side of (*) is at least (76729/160000)*t^2. Its right-hand side is at most

    (21/20)*t^(3/2) + (72324/160000)*t^2.

Since sqrt(t)>=40, the first term is at most (21/800)*t^2 = (4200/160000)*t^2, strictly smaller than the gap 4405/160000. This contradiction proves that every three adjacent blocks contain a block with occupancy > (21/20)*sqrt(t).

## 4. Four-block packing and Hall

For four consecutive blocks of the same t-row family, split them into the disjoint adjacent pairs (1,2) and (3,4). Each pair has product at least t, hence sum at least 2*sqrt(t). At least one block in the first three has size x > q*sqrt(t), q=21/20. Its paired neighbor has size >= t/x. The function x+t/x increases for x>=sqrt(t) (directly subtract at two arguments). Thus the pair containing that block has sum at least (q+1/q)*sqrt(t)=(2+1/420)*sqrt(t).

The four-block sum is therefore at least (4+1/420)*sqrt(t). Partition K blocks into groups of four to get, for t>=1600,

    |union| >= (1681/1680)*K*sqrt(t).

If 1<=t<1600, the original adjacent-pair estimate gives |union|>=K*sqrt(t)>=t for K>=40. For every t <= floor((1681/1680)^2*K^2), the new bound also gives |union|>=t. The argument applies to every subset of the proposed rows with its own occupied sets. Hall's finite theorem proves the stated matching result.

## 5. Exact finite implications and audit

The same displacement identity and collision bound can be used as finite necessary conditions on a,b,c without any floating-point arithmetic. For example, take the smallest possible number u0=max(0,t-3*max(ab-t,bc-t)) of single rows. If u0>ac, or if u0^2 > b*u0 + b*min(a,c)*(ac-u0) with u0>=b/2, the triple is impossible. For u0<b/2 use only the first condition. The latter polynomial is increasing in u on u>=b/2, after moving all terms to the left.

The companion exact integer audit independently constructs row hits, compares the centered-sum identity after multiplying by b, counts the actual unordered collisions by both sum and difference, checks the full inequalities, and exercises random signed starts and independent phases. The asymptotic proof above is deductive; finite tests do not certify it in Lean. No prize or upstream proof submission is claimed.
