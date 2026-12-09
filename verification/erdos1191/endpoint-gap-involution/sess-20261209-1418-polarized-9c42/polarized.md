# Weighted mixed-gap incidence on a positive proportion of logarithmic horizons

Research in the open registered H2.R1.H2 only. This extends the unweighted mixed sumset bound of e7c4 to product weights on low marks. It proves genuine weighted incidence with distant short-gap labels at many fourth-power horizons, rather than merely incidence involving a near-linear population of negligible endpoint weight. It does not prove nonexistence, supply a registered proof, or establish a pinned Lean verdict. Preserve the W96 and session 3727 original mathematics and prior receipts.

## 1. Exact finite weighted collision inequality

Let A be positive Sidon marks, with F(x)=|A intersect [1,x]|, and b(d) the unique lower endpoint of a represented positive difference (zero if absent). Let P be ANY subset of A intersect [1,H]. Let B>=H and C>B, and partition (B,C] into intervals of length H, with a possibly shorter last interval. Let R_j be the marks in interval j, n_j=|R_j|, n=sum n_j. Fix 1<=K<=H and q=ceil((2H-1)/(K+1)). Put nonnegative weights w on P. Write

    W=sum_{a in P} w(a), V=sum_{a in P} w(a)^2,
    L_K=sum_{a<b in P, b-a<=K} w(a)w(b).

Let M_w sum w(a)w(b) over mixed pairs of represented labels d=b-a, e=t-z, with a<b in P, z<t in one R_j, and 1<=|d-e|<=K. Each positive difference is unique in the whole A, so this is a sum over label pairs without hidden multiplicity.

Every sumset P+R_j is injectively parameterized by the two coordinates (the two sets of marks are disjoint and Sidon difference uniqueness rules out equal sums). Assign each sum a+r weight w(a). Its containing interval has at most 2H-1 integer positions. Divide into q blocks of at most K+1 positions, allowing empty blocks. If E_j sums products of weights over all unordered distinct sums at distance at most K, weighted Cauchy gives

    2q E_j >= W^2 n_j^2 - q V n_j.

Indeed the sum of the squares of the q block weight totals is the diagonal sum V n_j plus twice the within-block pair weight, and is at least W^2 n_j^2/q.

As in e7c4, classify every pair of sums into exactly four categories. Summing over all remote blocks:
* Same P coordinate: at most K V, by uniqueness of each positive remote gap of length at most K.
* Same R coordinate: at most n L_K.
* Both coordinates differ in the same direction: both positive gaps sum to at most K, so there are at most K possible remote partners for each low gap counted in L_K. At most K L_K.
* Opposite directions: exact weighted bijection with the mixed pairs defining M_w. Equal gaps are impossible by Sidon uniqueness.

Consequently the following entirely finite inequality holds, without any analytic or regularity hypothesis:

    2q [M_w + K V + (n+K)L_K]
       >= W^2 sum_j n_j^2 - q V n.                       (38)

If D_mix is the set of low gaps participating in any mixed pair, uniqueness of all high gap labels also gives the exact weighted degree inequality

    M_w <= 2K sum_{a<b in P, b-a in D_mix} w(a)w(b).     (39)

Both inequalities apply with natural weights (or rational weights by clearing denominators). In particular reciprocal square-root weights may be replaced by comparable dyadic rational weights for a future finite formalization. A precise Lean target is (38) together with (39), using finite sums of natural weights. No reliance on an unproved signed covariance estimate.

## 2. The reciprocal-square-root weighting forces genuine weighted incidence

Assume the negation of the registered bounded-mean conclusion: eventually 0<L<=S(N)/N<=U<infinity, where S(N)=sum_{d=1}^N isqrt(N div b(d)), missing labels contributing zero. By released 6b31, F(x) asy sqrt(x/log x). Fix exponents

    1<u<v<2,   v/2<alpha<1,
    (v-alpha)/2<kappa<alpha.

These choices exist, since v<2 alpha. For every sufficiently large H set B=floor(H^u), C=floor(H^v), K=floor(H^kappa), P=A intersect [ceil(H^alpha),H], and w(a)=a^(-1/2). All statements below are uniform for sufficiently large H with the exponents and profile constants fixed.

By partial summation,

    W asy sqrt(log H),   V=O(H^(-alpha/2)/sqrt(log H)),
    L_K <= K H^(-alpha).

For W, the integral from H^alpha to H of F(t)/(2 t^(3/2)) is bounded below and above by positive constants times (1-sqrt(alpha))*sqrt(log H). Its boundary terms are O(1/sqrt(log H)). For V the upper estimate follows by integrating F(t)/t^2 from H^alpha to infinity, using the critical profile; the integral is bounded by a constant times H^(-alpha/2)/sqrt(log H). The L_K bound uses at most K represented positive gaps <=K, each with product weight <=H^(-alpha).

The annular block estimate proved in e7c4 gives sum_j n_j^2 >= c H for c>0, by applying Cauchy in geometrically separated physical bands throughout (B,C]. It uses both critical profile bounds, not a local uniformity assumption. Also n=O(H^(v/2)/sqrt(log H)), and q=O(H/K).

Dividing (38) by 2q, the main term is at least c' K log H. The diagonal subtraction Vn/2=O(H^((v-alpha)/2)/log H)=o(K log H) by the choice of kappa. The three remaining error terms satisfy

    K V=o(K log H),
    n L_K=O(K H^(v/2-alpha)/sqrt(log H))=o(K log H),
    K L_K<=K^2 H^(-alpha)=o(K log H).

Thus M_w>=c'' K log H. Applying (39) gives

    sum_{a<b in P, b-a in D_mix} 1/sqrt(ab) >= c_0 log H   (40)

for some c_0>0 and every sufficiently large H.

This differs from the earlier unweighted incidence result: the lower bound concerns the product weights of participating low pairs, in the same reciprocal-square-root weights that generate the endpoint means.

## 3. A positive fraction of logarithmic horizons contain weighted mixed pairs

First remove pairs whose marks are too close on the logarithmic physical axis. For fixed a>=H^alpha and z=min(H,a H^delta), partial summation and the critical upper bound give

    sum_{a<b<=z, b in A} b^(-1/2)
       <= F(z)/sqrt(z) + (1/2) integral_a^z F(t)t^(-3/2)dt
       = O(1/sqrt(log H) + delta sqrt(log H)).

The implied constant is independent of delta in (0,1-alpha). Multiplying by a^(-1/2) and summing over a in P, the total product weight of all such close-exponent pairs is O(1+delta log H). Choose one fixed sufficiently small delta>0, depending only on the profile bounds and fixed exponents, so this loss is at most c_0 log H/2 for large H. Then (40) yields

    sum_{a<b in P, b-a in D_mix, b>a H^delta}
        1/sqrt(ab) >= (c_0/2) log H.                     (41)

For each retained pair choose its unique dyadic fourth-power horizon N=4^j with b<=N<4b, assigning each pair to exactly one horizon (take the least j>=0 with 4^j>=b). The label d=b-a is at most N, and

    isqrt(N div a)/N >= 1/(2 sqrt(Na)) >= 1/(4 sqrt(ab)). (42)

The first inequality follows from floor(sqrt(N/a))>=sqrt(N/a)/2 for N>=a; the natural isqrt of floor(N/a) agrees with this floor. The second uses N<4b. A useful finite integer statement for (42) is 16 a b isqrt(N div a)^2 >= N^2. Distinct assigned pairs give distinct represented labels by Sidon uniqueness.

Let s_mix(N;H) be the normalized sum S(N)/N restricted to the retained participating pairs assigned to N. Summing (42) over (41),

    sum_{j: H^alpha <= 4^j <= 4H} s_mix(4^j;H)
       >= (c_0/8) log H.                                (43)

The number of eligible integer j is O(log H), and each s_mix is at most U. It follows that there are constants eta,rho>0 such that at least rho log H distinct eligible j satisfy s_mix(4^j;H)>=eta, for every sufficiently large H. For example, use an upper bound C_1 log H on the number of eligible j, take eta=c_0/(16 C_1), then at least c_0 log H/(16U) j are required. This is a positive proportion of the eligible fourth-power horizons, not a claim about every horizon or about a single recurring offset.

At each such N, endpoint-weighted mass at least eta N consists of distinct labels d with:
* d>=N/8 for all sufficiently large H, since b>N/4 and a/b<H^(-delta);
* a=b(d)<=N^(1-delta/2) for all sufficiently large H, since a<b H^(-delta)<=N H^(-delta) and N<=4H;
* a>=H^alpha>=(N/4)^alpha;
* a remote represented neighbor e at distance 1..K, with its lower mark z in (floor(H^u),floor(H^v)].

The remote neighbor's lower mark is also in a fixed superlinear, subquadratic physical power band of N: choose any u' in (1,u) and v' in (v/alpha,2). Then N^u' < z <= N^v' for large H, because N<=4H and N>=H^alpha. Both labels d and e have order N (K=o(H^alpha)<=o(N)); the ratio log e/log N tends uniformly to one. Shrinking the interior band slightly or enlarging u',v' outward within (1,2) converts this to an intrinsic exponent band if desired. The offset cap satisfies K<=N^(kappa/alpha).

This proves weighted low/high incidence involving an actual positive fraction of the endpoint mean, on a positive proportion of logarithmic horizons. The use of product weights, followed by the fourth-power assignment, avoids the previous e7c4 obstacle of proving incidence only for near-linear low endpoints with o(N) weight.

## 4. Exact long transport and why H2 is still open

For each mixed pair d=b-a, e=t-z the geometric transport p=z-a, r=t-b has 1<=|p-r|=|d-e|<=K. The output labels are positive, with b(p)=a and b(r)=b; their unordered pair determines all four marks since the low endpoints are strictly ordered. Thus the mixed edges inject into close long labels at physical scale between H^u-H-1 and H^v, with two sublinear lower endpoints separated on the logarithmic axis. This is the same exact long flip as e7c4, now applied to weighted pairs.

It does not yet violate polynomial weighted isolation. At output horizon on the order of H^r for r in [u,v], the isolation theorem for both lower endpoints <=H requires an offset exponent strictly less than (r-1)/2 measured in H, in addition to its lower-endpoint cutoff. But the weighted collision argument requires kappa>(v-alpha)/2>(v-1)/2. In particular the guaranteed offsets are beyond the prior isolation range. Nor does a weighted population at N imply positive normalized weighted mass at the output horizon without another quantitative transfer or multiplicity argument.

The mathematical obstruction has narrowed: weighted mixed incidence itself is now established (43), but it is at too coarse an offset scale for the available arithmetic isolation. Need a new multiscale amplification reducing effective offsets, or a stronger mixed-neighbor budget at output horizons. Do not infer a contradiction merely from the positive mass in (43).

## 5. Verification and handoff

Baseline a606675c63f3ad023588eccdf55fcfc7cfae09eb; atomic claim 66e8fb4419b3588403fcb33921bf68f7b593c9dc. Read FLEET_SETUP.md, ORCHESTRATION.md, both operations registries and both problem SWARM_STATE files, prior e7c4, 6b31, b52e and 4c82 derivations. Fresh canonical main 0b8b2cf95134ba80ad68fb567f97de47e692f89a; exact H2 proof path absent at that pin; fork branch and upstream PR searches performed. Existing PR #234766 open, unmerged, unchanged head 179e957e2791daaa46319d8c085a0a299a901e2b, ordinary CI 48251050752 skipped; normalized mergeability false on this observation, not a proof rejection. No duplicate filing, no registered source repair or change.

Assigned runs 48232951301 (registered pair), 48234684579 (corrected level-24 applications), and original 48225667433 remain queued with no artifacts. Separate 48240339359 successful with three artifacts is in the distinct repeated-41 receipt lane previously claimed by another worker, not these level-24 applications. Integrated cofactor replacement 48266073497 and compact replacement 48308029856 remain queued without artifacts. Preserve prior kernel verdicts and original credit; no new assigned per-file verdict.

Exact finite sanity audit over all 16,384 subsets of [1,14] retains 962 Sidon sets. It tests three integer weight assignments (unit, residue-dependent and scaled dyadic proxy), H=2..10, three choices of remote cutoff (deduplicated), K=1..min(4,H). All tests of (38), (39), exact collision classification, long-flip injectivity and squared integer form of (42) passed. Finite checks are not a universal proof or Lean certificate. See audit.js and audit.json. Local Lean/Lake absent; direct Git transport failed DNS. Non-forced expected-head GitHub connector update substitutes for local Git rebase and push. This scope is released at checkpoint; preserve the 31 pinned session-3727 research theorems and original authors.
