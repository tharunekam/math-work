# The maximum number of admissible Fibonacci shifts in every window

Let S consist of the distinct integers F_s+F_t² with s,t≥2 and at least one of F_s,F_t odd. For every H≥0 and every integer a,

    |S ∩ [a,a+H)| ≤ |S ∩ [2,2+H)|.

Equality holds at a=2 for every H simultaneously. Intervals here contain H consecutive integer sites. Thus the shortest interval which can contain k distinct shifts has length s_k−1, where s_k is the kth member of S in increasing order. The counting function C(H)=|S∩[2,2+H)| is subadditive. For any fixed prime p the optimal window starts at p+2. Any r fixed primes can collectively account for at most r C(H) distinct inputs in any window of length H, by taking the union.

## Small widths

The length-190 local patterns have a finite reduction that preserves all the points of a chosen cluster up to translation. The finite rectangle is 2≤s≤32, 2≤t≤16. Pick one admissible representation for every distinct point in a nonempty window of width at most 190, and let T be the largest chosen square index. A singleton can be translated to 2.

If T>16, fix a point F_T²+F_s in the top row. Every distinct point represented with a strictly smaller square index must equal F_T². Indeed the two values differ by at most 189, whereas F_(T−4)≥F_13=233. The theorem near_large in the previously proved NearDifference.lean gives equality of the points or the relation F_T²+F_s=y+F_s. Thus there is at most one point outside the top row. When the bare square is present, every remaining linear term is ≤189. When the bare square is absent and two different linear values occur, their largest index v satisfies F_(v−2)≤189 by comparison with the preceding Fibonacci number. In both cases every required linear index is ≤14. Translate the whole cluster by 9−F_T². The top row is then represented with square index 4, whose Fibonacci value 3 is odd. The bare point 9 also has the admissible representation F_6+F_2².

If T≤16, either all chosen ordinary indices agree, or they do not. In the first case replace their common Fibonacci value by F_2=1. In the second, take the greatest ordinary index v and a point with smaller ordinary index. Then F_(v−2)≤F_16²+190<F_31, so v≤32. These translations work for an arbitrary finite subset of a window, without a simultaneous periodicity assumption. The resulting cluster lies in the rectangle. Conversely every point of the rectangle is in S.

The rectangle has 394 distinct eligible values. For each H=1,…,190, maximize occupancy by starting the interval at a member of the finite set. Direct integer verification in check_prefix_maximum.py proves that each of these 190 maxima equals the number of rectangle values below 2+H. All actual values below 192 occur in the rectangle. The result for H=0 is immediate.

## Shell bound and stable localization

Write B(h) and T(h) for the numbers of distinct F_i and F_i², respectively, with i≥2 and value ≤h. For y≥h≥1 the interval [y,y+h) contains at most

    E(h)=4T(h)+2B(h)

distinct shifts. At least one summand of any represented number lies in [y/2,2y). There are at most four ordinary Fibonacci values there, since F_(i+4)≥5F_i for i≥2. There are at most two square values, since F_(i+2)²≥4F_i². For a fixed large summand its companions lie in an interval with h integer sites. The gaps between successive F_i, i≥2, are nondecreasing, as are the gaps between successive F_i². Each sequence starts at 1. Its initial h-site window [1,1+h) therefore maximizes its occupancy in any h-site window. The union bound over the six possible large summands gives the displayed inequality.

Write P(a)=|S∩[0,a)|. For every a≥191 one has P(a)>E(a). From 191 up to F_64=10,610,209,857,723, this follows at the first point and at the 76 subsequent jump points of E. Since P is nondecreasing, these are sufficient. The finite verification computes every count by exact integer arithmetic. At a=190 the two sides both equal 46; at a=191 they are 47 and 46.

For a≥F_64 take F_n≤a<F_(n+1), h=⌊n/4⌋≥16. Then B(a)=n−1 and T(a)≤⌊n/2⌋: for i≥2 the identity F_i²−F_(i−2)²=F_(2i−2) implies 2i−2≤n whenever F_i²≤a. Hence E(a)≤4n−2≤16h+10. For each s from 2h+1 through 4h−1, take 2≤t≤h with 3 not dividing t. The shifts are eligible, and each lies in [F_s,F_(s+1)) since F_t²≤F_h²<F_(2h)≤F_(s−1). Distinct t give different points. The intervals for different s are disjoint, all below F_(4h)≤a. This gives at least (2h−1)(h−1−⌊h/3⌋) points. Their number exceeds 16h+10, since (2h−1)(2h−3)−3(16h+10)=4h²−56h−27 is positive at 16 and increasing thereafter.

For H≥191 and a≥191 with a≤H, shifting [0,H) to [a,a+H) loses P(a) points and gains at most E(a), by the shell bound at y=H. If a≥H, the entire window contains at most E(H)<P(H) points. In either case the initial window at 2 does at least as well. For 2≤a<191 put d=a−2. Shifting [2,2+H) right by d loses the length-d prefix and gains a length-d tail. The already proven small-width theorem bounds that gain by the lost prefix count. For a≤2 every included point lies in [2,H+2). This completes the proof.

## Growth

With φ=(1+√5)/2, C(H)=(4/9)(log_φ H)²+O(log H) as H grows. Indeed the rectangle F_s≤H,F_t²≤H contains (1/2)(log_φ H)²+O(log H) pairs. Replacing both cutoffs by H/2 ensures that their sum fits, while removing only O(log H) pairs. Excluding two even Fibonacci values retains 8/9 of the leading term. The two unbounded collision families and six isolated eligible doubles in ../shift-collisions/EXACT.md remove only O(log H) additional pairs. Each shift parity separately contributes (2/9)(log_φ H)²+O(log H). In particular, covering all H inputs with prime witnesses requires at least H/C(H) distinct primes.

For any fixed set A of r distinct integer translates, its union has maximum H-window occupancy (4r/9)(log_φ H)²+O_A(log H). The upper bound is rC(H). For the lower bound take a fixed initial window. Each pair of translates with fixed nonzero difference d overlaps at only O_d(log H) points there. To see this, split witnesses by their largest square index. Equal square indices force an ordinary Fibonacci difference d, hence bound both ordinary indices and leave a single square coordinate free. For bounded unequal square indices, either ordinary indices agree and one ordinary coordinate is free, or the ordinary gap bounds both indices. For unbounded unequal square indices the near_large lemma forces one point to be the bare larger square and the other to differ by the fixed Fibonacci value d. Each free coordinate contributes O_d(log H). Inclusion-exclusion through its pairwise lower bound gives the claim.

This is a supporting theorem for OEIS A154258. Its finite counts and ordinary mathematical proof are supplied here. The stock Lean status of individual components is recorded separately.
