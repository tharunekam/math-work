# Polynomial-offset isolation and geometric exchanges

Research under open Erdős 1191(i) H2.R1.H2, not a Lean verdict, registered proof, or proof of nonexistence. Uses the original W96 endpoint criterion, session 3727's checked exchange identities, released 6b31 critical regularity, 19c7 weighted isolation, and 4c82 annular energy. This advances two exact support inequalities, not the scalar-history bound already investigated in 8de5.

Let A be the positive marks of a consistent code b, F(x)=|A intersect [1,x]|, w_N(a)=isqrt(N div a) with w_N(0)=0. Positive represented labels are differences of unique ordered increasing mark pairs. Write S(N)=sum_{d=1}^N w_N(b(d)). Under eventual 0<L<=S(N)/N<=U, the released regularity proof gives F(x) asy sqrt(x/log x), and every fixed physical exponent band 0<u<v<1 carries weighted mass asy N(sqrt(v)-sqrt(u)). All asymptotics below use these hypotheses only where stated.

## 1. Growing-offset exchange without the global cutoff

For positive K and 1<=h<=K define G_K(d,h) by d>K, b(d),b(d+h)>0, and writing
    x=b(d), y=x+d, z=b(d+h), w=z+d+h,
require |z-x|>K, |w-y|>K, and x!=w, y!=z. All four marks are distinct. The two pairs of lower/upper marks have the same orientation, since (w-y)-(z-x)=h<=K. Use precisely the old flip formula
    p = z-x if z>x, otherwise x-z-h.

If z>x, consistency gives b(p)=x and b(p+h)=y; the two new upper marks are z,w. If x>z, then y>w, p=y-w>K, b(p)=w and b(p+h)=z; the two new upper marks are y,x. These are direct difference identities. In both cases p>K, G_K(p,h) holds since the new lower/upper separations are d,d+h in one order, and the cross-endpoint exclusions follow from four distinct original marks. The second flip is exactly d. Also p!=d, since equality would give z=y in the rising case or x=w in the falling case. Every output lower endpoint is at least min(x,z). Thus this geometric exchange is an involution preserving h and has no fixed points. It does not require the registered Remote cutoff; do not claim that it implies Remote.

## 2. A finite pair-budget theorem for growing offsets

Let D be any subset of represented labels in [1,H] with b(d)<=B, let m=|D|, and suppose 1<=K<=H. Let E count pairs (d,e) from D with d<e<=d+K. Split [1,H] into q=ceil(H/K) consecutive blocks of size at most K. If m_j are their occupancies, all within-block pairs contribute to E. Finite Cauchy yields
    2q E >= m^2-mq.                                      (30)
Let J count those pairs with G_K(d,e-d). The following disjoint priority classification bounds E-J.

* d<=K: at most K^2 pairs, since h<=K.
* x=z: for each h the unique upper mark pair of difference h fixes y,w; choose common x<=B. At most K F(B).
* y=w: similarly the unique lower pair fixes x,z; choose common y<=B+H. At most K F(B+H).
* x!=z and y!=w, but either separation <=K: both are <=2K. There are at most 2K unordered positive-gap mark pairs of length <=2K in the entire set by Sidon uniqueness. Ordered lower and upper pairs have at most (4K)^2 possibilities; those four marks determine d,e. At most 16K^2.
* x=w or y=z: with four other inequalities this is a consecutive triple of marks with successive gaps d,d+h in either order. For fixed h and orientation the middle mark determines d. Indeed, two different d at one middle m would give two distinct outer-to-outer differences between the left endpoints and between the right endpoints, of the same positive length. This contradicts uniqueness. This is the fixed-midpoint injection proved in session 3727; it needs no Remote premise once the triple relation holds. At most 2K F(B+H).

Consequently
    E-J <= 17K^2+4K F(B+H),
    2q[J+17K^2+4K F(B+H)] >= m^2-mq.                     (31)
Furthermore, at most KR good pairs have flip p<=R, for any positive integer R, by injectivity of (h,d) -> (h,p) into [1,K] x [1,R]. At most KH' pairs have d<=H', and at most K'H pairs have h<=K'. All bounds are finite integer statements; no probability or uniform randomness assumption.

Under the regular critical upper profile and positive all-horizon label density m>=cH for a band with B<=H^v, v<2, F(B+H)=o(H). Take any integer K=K(H) tending to infinity with K=o(H). Then q=(H/K)(1+o(1)), so (31) gives
    J/(HK) >= c^2/2-o(1).                                (32)
This counts distinct pairs, not distinct labels or mark pairs. For any fixed positive eta, epsilon with 2eta+epsilon<c^2/2, discard d<=eta H, p<=eta H and h<=epsilon K; at least (c^2/2-2eta-epsilon-o(1))HK geometric exchanges remain. Thus the all-horizon band population implies many genuine four-mark exchanges with both side labels of order at least H and offsets of order K, for growing K as large as o(H). In particular K=floor(H^delta) for each 0<delta<1 is allowed. This is stronger than finding one recurring fixed offset, but the new exchanges need not satisfy the old global cutoff.

## 3. Truncated weighted closure, allowing polynomial offsets

Let C_K be the all-horizon union of the four labels d,d+h,p,p+h over all seeds with 1<=h<=K, b(d)>=d, b(d+h)>=d+h, and either G_K(d,h) or the original Remote premise. Use the same flip in both cases; if both predicates hold, this is just one seed. Fixed Remote exchanges are harmless. Both exchange identities guarantee that every output lower endpoint is >= the minimum seed lower endpoint.

For any positive X,N,K, a closure label with b(l)<=X can be charged to a witnessing seed label attaining that minimum m<=X. This label j satisfies j<=b(j), and w_N(b(l))<=w_N(b(j)). Each j participates in at most 2K seeds and each seed generates at most four labels. Thus
    sum_{l<=N,l in C_K,b(l)<=X} w_N(b(l))
       <= 8K sum_{1<=j<=b(j)<=X} w_N(b(j)).                (33)
This is finite even for an infinite A: each relevant charge has j<=X and finitely many witnessing seeds. Unlike the earlier global O(KN/log N) estimate, the truncation matters.

Define B_0(t)=|{j:1<=j<=b(j)<=t}|. The pair injection into [1,2t] gives B_0(t)<=binom(F(2t),2)=O(t/log t) for large t. Partial summation gives
    sum_{j<=b(j)<=X,j>0} 1/sqrt(b(j))
      = B_0(X)/sqrt(X)+(1/2) integral_1^X B_0(t)t^(-3/2)dt
      = O(sqrt(X)/log X).
For the last bound split at sqrt(X); the elementary Sidon bound B_0(t)=O(t) bounds the first integral by O(X^(1/4)), and the upper regular bound controls the second. Hence (33) is O(K sqrt(NX)/log X). At X=N^v and K=N^delta this is o(N) whenever delta<=(1-v)/2, including equality. The old untruncated estimate could only give sublogarithmic K.

## 4. Band-specific low-neighbor charging

Fix integers 1<=Y<=X and N,K>=1. Let Q be represented labels d<=N with Y<=b(d)<=X and a different represented e at |e-d|<=K with b(e)<=X (e may exceed N). Define V_N(Y,X)=sum_{a in A,Y<=a<=X} w_N(a). Then
    sum_{d in Q} w_N(b(d))
      <= 2K F(X) V_N(Y,X)+2K F(N+K+X) w_N(Y).             (34)

To prove, enumerate all witnessing ordered pairs (d,e), charging the weight of d only. Fix h=|d-e| and the orientation e=d+h or e=d-h. With lower marks x=b(d), z=b(e), the signed upper difference is z-x+e-d. When nonzero the ordered upper pair is uniquely determined by the ordered lower pair; hence each orientation contributes at most F(X)V_N(Y,X). When the upper marks coincide, the lower pair has gap h and is uniquely determined up to orientation. The common upper mark is <=N+K+X, giving at most F(N+K+X) choices and each target weight is <=w_N(Y). Sum over both orientations and h. This retains the common-upper exception, but charges only the band weight, not the possibly much larger weight of the other lower mark.

Let 0<u<v<1, Y=ceil(N^u), X=floor(N^v), K=floor(N^delta) with
    0<delta<min(u/2,(1-v)/2).
Under the two-sided means, V_N(Y,X)<=sqrt(N) sum_{a<=X} a^(-1/2)=O(sqrt(N log X)), so the first term of (34) is O(K sqrt(NX))=o(N). The second is O(K N/(sqrt(Y log N)))=o(N), using F(3N)=O(sqrt(N/log N)) and K,X<=N for large N. The truncated closure loss from (33) is also o(N).

One may additionally discard d<=N^(1-epsilon) for any fixed 0<epsilon<1-v using the earlier exact cross-horizon inequality (10), which gives P_floor(N^(1-epsilon))(N)=O(N^(1-epsilon/2)). The remaining labels in this band therefore carry the original band weight minus o(N), and are isolated from every other represented label with b(e)<=X at distances <=K, lie outside the entire superlinear exchange closure C_K, and have b(d)/d ->0 uniformly. This is polynomial-radius isolation for each fixed interior sublinear power band, as opposed to the prior sublogarithmic-radius global result. It does not exclude neighbors with lower endpoint >X.

## 5. Consequence and unresolved obstruction

The two-sided means now imply simultaneously, at every large horizon, polynomial-radius isolation of the mass in any fixed sublinear band and a dense geometric exchange graph at any growing sublinear offset cap in each suitable superlinear band. They inhabit different lower-endpoint regimes. These two new estimates do not force a mixed low/high edge, nor do they prove H2. In particular, the near-neighbor density theorem does not say that a dense high-label set intersects any prescribed neighborhood of the sparse low-label set. No claim of a contradiction from a single recurring offset or from scalar history is made.

Next exact Lean targets: G_K involution from the two difference orientations without cutoff, injection of nonzero ordered upper differences, finite block Cauchy (30), the disjoint degeneracy bound (31), and the band-specific charge (34) including the common-upper case. Then formalize truncated closure (33) with finite witnesses. To advance the open theorem itself, one needs a genuinely new mixed-band incidence inequality or another arithmetic obstruction, not another density-only argument.

## 6. Verification and handoff

Baseline b51b3f654bd58712b86f6f5f0f8b96b617746a1d, atomic claim 429affa5a0c93d0d6b1e8e4c453186ba29b9992f. Read current fleet and orchestration guides, both operations registries and both problem SWARM_STATE files. Existing PR #234766 remains open, unmerged, unchanged head 179e957e2791daaa46319d8c085a0a299a901e2b and two changed registered files. Ordinary CI 48251050752 skipped, no concrete failure. Fresh canonical main afdd6628780f76d77ed2537ad6fed3ab9c8b7a49 observed; exact H2 proof path absent at that pin; upstream PR and fork branch search performed. Raw PR base was observed at 1a461ff828589509e383e0161439759284524bf0 on a separate request; mergeability unknown/disagrees with normalized result. Do not infer rejection from this.

Assigned original and replacement runs 48232951301, 48234684579 and 48225667433 remain queued with no artifacts. Separate 48266073497 queued with no artifacts; successful 48240339359 is covered by another active reconciliation claim. No new per-file verdict on the assigned registered or unregistered sources; no duplicate filing or source repairs. Preserve prior authors and receipts.

The accompanying JS finite sanity audit checks all 16,384 subsets of [1,14], retaining 962 Sidon sets, with N=1..12, K=1..4, X=1..14 and three representative Y values per X. It tests (30)-(34), geometric involution and minima, old Remote minima, and flip-prefix bounds. All assertions passed. The finite tests do not certify the general or asymptotic mathematics. No local Lean/Lake installed and direct GitHub Git transport fails DNS; used atomic non-forced expected-head connector update instead of local pull --rebase. No registered file changed or pinned kernel verdict asserted. Release scope at checkpoint.
