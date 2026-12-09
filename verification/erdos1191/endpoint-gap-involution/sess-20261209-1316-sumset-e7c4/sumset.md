# Mixed low-prefix/remote-annulus incidence by injective sumsets

Research under open registered H2.R1.H2 only. This addresses the missing mixed-band incidence question from b52e, but not the full weighted-mass contradiction. It uses the exact consistent Sidon mark code of 3727, regular critical profile from 6b31, and the annular counting ideas from 4c82. No registered proof, pinned Lean verdict, or claim of nonexistence.

## 1. Finite mixed collision budget

Let A be a positive Sidon set, F(x)=|A cap [1,x]|, b(d) the unique lower endpoint of a represented positive difference, zero otherwise. Fix integers H>=2, B>=H, C>B, 1<=K<=H. Let P=A cap [1,H], m=|P|. Partition (B,C] into consecutive intervals of length H (last possibly shorter), and let R_j be the marks in interval j, n_j=|R_j|, n=sum n_j. Let M count pairs (d,e) with d a positive difference between two P marks, e a positive difference between two marks in a single R_j, and 1<=|d-e|<=K. The count is over actual label pairs, not multiplicities: each positive difference occurs at most once throughout A.

Each sumset P+R_j is injectively parameterized by P x R_j. Indeed p+r=p'+r' with p!=p' implies two equal nonzero positive differences, one between P marks and one between R_j marks; impossible because the sets are disjoint. The sumset has m n_j elements in an integer interval of length at most 2H-1 (number of available integers). Put q=ceil((2H-1)/(K+1)). Partition this interval into q blocks of at most K+1 integer positions. Every two distinct sums in one block differ by at most K. By Cauchy on block counts, if E_j counts unordered pairs of distinct sums with positive absolute difference <=K,
    2q E_j >= m^2 n_j^2 - q m n_j.                 (35)

Classify each pair of sums p+r,p'+r' with positive absolute difference <=K into four disjoint categories.
* p=p': across all j, at most mK such pairs, because positive remote gaps <=K are globally unique.
* r=r': at most nK, by the same argument for low gaps.
* Both coordinates differ in the same direction: the positive differences d and e sum to at most K. There are at most K^2 choices of (d,e) globally, each determining the two sums.
* Both coordinates differ in opposite directions: their positive gaps satisfy 1<=|d-e|<=K. These are in bijection with the M mixed label pairs (choose p_low+r_high and p_high+r_low). Equality d=e is ruled out by Sidon uniqueness.

Summing (35) and applying the classification gives the exact finite integer inequality
    2q [M+K(m+n)+K^2] >= m^2 sum_j n_j^2 - q m n. (36)
In particular M<=2K |{d participating}| and M<=2K |{e participating}|. The proof holds for arbitrary finite sets of marks with injective positive differences, no asymptotics or distribution assumption.

## 2. Forced mixed edges across a wide remote annulus

Assume the original eventual bounded-positive endpoint means, hence c sqrt(t/log t)<=F(t)<=C0 sqrt(t/log t) for t large, with c,C0>0. Choose fixed 1<u<v<2. Take B=floor(H^u), C=floor(H^v), and any integer K with
    H^((v-1)/2)=o(K),    K=o(H/log H).
For example K=floor(H^kappa), (v-1)/2<kappa<1.

We claim sum_j n_j^2 >= c1 H for some c1>0 depending on the profile and u,v, uniformly for large H. To see this, select a fixed factor Lambda sufficiently large that for all large real T,
    F(Lambda T)-F(T) >= c2 sqrt(T/log T).
Indeed the lower bound at Lambda T divided by sqrt(T/log T) tends to c sqrt(Lambda), whereas the upper bound at T is C0. Choose c sqrt(Lambda)>2C0. Use disjoint physical bands (T,Lambda T] with T growing by Lambda, contained in (B,C]. There are order log H such bands. For each band there are at most (Lambda-1)T/H+2 partition blocks meeting it; if a_{j,k} is the number of marks of band k in block j, finite Cauchy gives sum_j a_{j,k}^2 >= c3 H/log T >= c4 H/log H. As n_j >= sum_k a_{j,k}, sum_j n_j^2 >= sum_{j,k} a_{j,k}^2. No issue from blocks straddling band boundaries. This proves the claim.

Now m asy sqrt(H/log H), n=O(H^(v/2)/sqrt(log H)), q<=2H/K+1. The positive term m^2 sum n_j^2/(2q) is at least c5 HK/log H. The diagonal subtraction mn/2 is o(HK/log H) by K>>H^((v-1)/2). The degenerate term K(m+n) is also o(HK/log H) because v<2. Finally K^2=o(HK/log H). Hence
    M >= c6 HK/log H.                             (37)
At least c6 H/(2 log H) different low labels participate, and at least as many high labels participate. Since m(m-1)/2=O(H/log H), this is a positive fraction of all differences within the low prefix. This is a genuinely forced mixed low/remote incidence at EVERY sufficiently large horizon, not a density-only intersection assumption and not a recurring-offset subsequence.

The single-shell analogue for B=floor(H^r), C=floor(Lambda H^r), 1<r<2, gives sum n_j^2>=c H/log H and M>=c HK/log^2 H whenever H^((r-1)/2) log H=o(K) and K=o(H/log^2 H). Same proof. It localizes the upper scale, with one logarithm lost.

## 3. Long flips and localization; the weighted obstruction persists

Discard any mixed pairs with d or e <= H/log^2 H. At most 4K floor(H/log^2 H) pairs are removed, since either label has at most 2K neighboring integers. Also discard d with b(d)<H/log H: the number of such low prefix differences is <=F(H/log H)F(H)=O(H/log^(3/2) H), by the regular profile. Their edges are o(HK/log H). Thus in the wide-annulus result the remaining M still has order at least HK/log H, with
    H/log^2 H < d,e <= H,
    H/log H <= x=b(d)<y=x+d<=H,
    H^u-1 < z=b(e)<w=z+e<=H^v.
For any fixed small epsilon>0 these high labels lie in the widened intrinsic band (u-epsilon,v+epsilon) for large H, as log e/log H tends uniformly to 1.

There is an exact injective geometric transport of these mixed edges: let p=z-x and t=w-y. They are distinct positive long labels with t-p=e-d, so 1<=|p-t|<=K; their lower endpoints are b(p)=x and b(t)=y. The unordered output pair uniquely recovers the original mixed pair, because the lower endpoints of p,t determine x,y by increasing order and the upper endpoints determine z,w. In particular
    H^u-H-1 < p,t <= H^v,
and both output labels have physical lower endpoint <=H. They are sublinear at their own large scales. Their lower marks differ by d>H/log^2 H. This is a new transport from near-linear low-prefix pairs to long low-endpoint neighboring labels, coupled to high-annulus labels through the same Sidon arithmetic.

This does NOT force the original weighted population to mix. In fact every retained low label has b(d)>=H/log H and weight w_H(b(d))<=sqrt(log H). There are O(H/log H) such labels, so their total endpoint weight is O(H/sqrt(log H))=o(H). The lower bound (37) counts edges, not weighted mass. The small lower-endpoint labels can still avoid this forced mixing. The single-shell scale r is particularly informative: the forced offset threshold H^((r-1)/2) (up to logarithms) corresponds at output scale L~H^r to L^((1-1/r)/2). This is precisely the exponent at which the previous polynomial weighted-isolation argument ceases to guarantee isolation for lower endpoint exponent 1/r. Thus these results do not contradict one another. The new lower bound cannot be plugged into b52e at offsets smaller than its diagonal-error threshold.

Next precise question: find a polarized collision estimate for low-lower/high-upper pairs with a sublinear first endpoint, rather than the same low prefix in both coordinates. Ordinary Cauchy on the sumset of the entire prefix gives (36); it cannot on its own force collisions between two specified disjoint parts of that sumset. A signed/polarized or multiscale overlap inequality is required. This is an explicit arithmetic obstacle, not a claimed H2 solution.

## 4. Audit and handoff

Baseline be7c06cf818cc1ac0d445a8f6dd61a2c41183ba6; non-forced atomic claim 50d4c6b5cea97ecaae525db4e02e06d9d4edc5c3. Read fleet and orchestration guides, both operations registries, both problem SWARM_STATE files, prior 6b31, 4c82, b52e derivations, and fresh upstream/fork state. Canonical main ccb6ccd2691827e2beb7a0e6440e1072fb97c60f, exact H2 proof path returned 404; search did not identify an exact H2 filing. Existing #234766 open, unchanged head 179e957e2791daaa46319d8c085a0a299a901e2b, raw REST clean/mergeable (normalized tool disagreed), ordinary CI 48251050752 skipped, no genuine source rejection. No duplicate filing. Assigned runs 48232951301 (3d5d768585a277d02e85fdb068245743c5b00b4a), 48234684579 (a5c482415f99f891d28c55b03ea307318bb9e7d6), 48225667433 (b90e3e5fa7f465ba66c4dac7f260ed43ef002c3f) all queued, no artifacts. Separate 48240339359 receipt lane already claimed by another worker and not part of these level-24 applications; do not duplicate. No new assigned per-file verdict or registered source change.

The accompanying JS finite sanity audit exhausts all 2^14 subsets of [1,14], retaining the Sidon sets, tests sumset injection, disjoint collision classification, exact finite Cauchy budget (36), degree bound and injectivity of long flips over all enumerated partitions and offsets. Results in audit.json; not a general proof or Lean certificate. Local Lean/Lake absent, direct Git transport failed DNS; connector non-forced expected-head update used in place of local pull --rebase. No pinned checker claimed. Exact new finite formalization targets (35), (36), and long-flip injectivity. Release this scope at checkpoint.
