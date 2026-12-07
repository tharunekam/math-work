# Cubic cores force many globally unique gap words with three-ones certificates

Let A be any ordinary integer B₃ row, finite or infinite. Extend the positive difference indicator by zero to the whole line. For L≥1 let R_A(L) count all length-L binary words occurring in **exactly one** position in that bi-infinite indicator. Let F be any n actual sites of A in an interval of diameter X, with n≥32. Then

    L≥n and nL≥32(X+1)   imply   R_A(L)≥n³/80.            (1)

The statement refers to occurrences in the complete infinite indicator, including starts outside the interval carrying F. It does not merely count finite factors differing within a chosen sample. In particular, if a_n≤D n³ at every sufficiently large rank, R_A(L)≥c(D)L^(3/2) at every sufficiently large L. Thus liminf R_A(L)/L^(3/2)=0 forces the original zero counting liminf, even when the recurrent language has very large complexity. More quantitatively, R_A(L)=O(L^s) for all L, s>0, implies A(X)=O(X^(s/(s+3))). For s<3/2 this is strictly subcubic in the counting exponent.

## Three positive bits determine the start

Regard each positive gap as its unique directed edge, with its larger endpoint written first. Suppose a,b,c,d are old sites with a>b, a>c, d>b, b≠c and a≠d. The three positive labels

    e=a−b,    e+u=a−c,    e+v=d−b,                            (2)

where u=b−c and v=d−a, have precisely one common translate inside D⁺, namely themselves. The fourth corner c=d is allowed and u,v may have either sign. To prove this, let the three positive queried gaps after a translation be U−V, W−X, Y−Z. The shift between the first two is b−c. The signed rook law and uniqueness of the actual directed old gap give exactly these endpoint alternatives: (U=W,V=b,X=c) or (V=X,U=c,W=b). For the first and third the shift d−a likewise gives (U=Y,V=d,Z=a) or (V=Z,U=a,Y=d). The two alternatives pinning V respectively to b and d are incompatible since d>b. Those pinning U to both c and a are incompatible since a>c. The combination yielding W=b,X=d would make the second queried gap negative. The only remaining case gives exactly U=a,V=b,W=a,X=c,Y=d,Z=b. This statement is [kernel-verified against the list-form B₃ hypothesis](PositiveGapFingerprint.lean).

Any k>2n positive gaps in D⁺(F) contain such a triple. Make a simple bipartite graph on two copies of F, the head and tail of each observed edge. A bipartite graph containing no simple three-edge path is a disjoint union of stars and isolated sites: if both endpoints of an edge have degree at least two, adjoining another incident edge at each end gives a three-edge path. A star forest on 2n vertices has fewer than 2n edges. At any observed path of three edges take the central edge as (a,b); the two others are (a,c),(d,b). Thus three occupied bits identify that whole word start globally, without testing any of its zeros.

More generally every nonzero δ has |D⁺(F)∩(D⁺(A)−δ)|≤2n. If δ is native to A, the two rook-star forms have at most n available F-edges each. Otherwise write δ=c+b−a−u, where e=a−b∈D⁺(F) and e+δ=c−u∈D⁺(A). It is a proper 2+2 comparison. Fix the negative coordinate a∈F: equality of two records with that coordinate is a three-sum comparison fixing the unordered two positive and two negative sites. There are at most two choices of b. This estimate independently shows that any 2n+1 observed F-labels determine their translate.

## Finite second moment

Write E=D⁺(F) and k_t=|E∩[t,t+L−1]|. Then |E|=binom(n,2) by Sidon. For each nonzero shift d the number of records e,e+d∈E is at most 4n. If d is a native absolute F-gap the rook law gives at most two choices per auxiliary site. Otherwise e=a−b and e+d=c−u give a proper 2+2 discrepancy d=c+b−a−u with no cross-cancellation. For a fixed site in the upper pair there is at most one comparison of unordered pairs: equating two records with this common site gives equality of triples; the other upper site cannot equal a lower site of its own record, hence must be the other upper site in the second record. The lower pair then agrees. Thus there are at most n records of unordered pairs, each yielding at most 4 oriented choices of e. This includes repeated entries within one side. Hence

    Σ_t k_t = L binom(n,2),
    Σ_t k_t² ≤ n²L + 4nL² ≤ 5nL².

The second identity follows by expanding the square, since a pair of labels at shift d∈[1,L−1] occurs in L−d windows. At most X+L+1 starts have k_t nonzero. Under the hypotheses of (1) and n≥32 the starts with k_t≤2n therefore carry at most 2n(X+L+1)≤n²L/8 of the mass. The others carry ≥n²L/4. Cauchy–Schwarz gives at least n³/80 starts with k_t>2n.

Each of these starts therefore has a globally unique three-hit certificate by (2). Distinct starts give distinct full positive gap words. This proves (1). The first/second-moment elimination is [kernel-verified over integer window counts](finite-packing/RareGapMass.lean).

For the cubic corollary, take n of order √(L/(64D)) and use the first n sites. For the power-growth implication take n=A(X), letting L=⌈32(X+1)/n⌉. The positive differences of those n sites are distinct, so binom(n,2)≤X gives L≥n at large n. The resulting n³≤80R_A(L) implies n^(s+3)≪X^s. These statements are independent of the exponential upper bound for *all* gap factors in [GapWordPacking.md](GapWordPacking.md).

## Fixed native shapes and the cross-shell supply

There is an exact count for ordered positive directions s,t∈D⁺. Let [p,p+s] and [q,q+t] be their unique actual intervals. For the shape {0,s,s+t}, both rook comparisons have the alternatives used for (2). Equating their shared middle gap and using Sidon gives the following complete description of positive starts.

* If the two intervals have disjoint closures, there is exactly one start, their distance. Thus the four cross-differences between two separated native intervals produce one three-hit shape for each ordering of its two lengths.
* When q+t=p, the starts are x−(p+s) for x∈A greater than p+s. When p+s=q the starts are p−x for x∈A less than p. These are respectively the common-head and common-tail continuations. These counts can differ for one-sided A.
* All other interval positions give no start, including interlacing, nesting, shared lower or upper endpoint, and s=t.

In detail, the middle gap is either x−p or p+s−x from the first pair. From the second pair it is y−q−t or q−y. Equating the two positive-slope forms forces x−y=p−q−t, so either p=q+t and x=y, or directed uniqueness gives a zero middle gap. Equating the two negative-slope forms similarly requires p+s=q. The mixed forms give x+y=p+q or x+y=p+s+q+t. Pair-sum uniqueness leaves the distance between intervals, with positivity requiring strict disjointness. This proves all cases.

In particular sorted distinct a<b<c<d from an n-site width-L core supply the singleton-occurrence shape (b−a,d−c) and its reverse, both of width at most L. Their two native directions recover their two oriented intervals, so all 2 binom(n,4) ordered choices are distinct. A single pattern instance can contribute to at most L different length-L window starts. The finite second-moment lower below alone therefore certifies at least n³/(80L) distinct shapes without anchor positions, and the direct four-endpoint count gives the substantially stronger bound in windows whose *cores* themselves fit in L.

The global supply of ordered native directions of size ≤L is G(L)², where G(L)=|D⁺∩[1,L]|. A cubically bounded ordinary row gives G(L)=O_D(L^(2/3)) by the [free-anchor inequality](GlobalShortRankSpanAllocation.md), and the preceding absolute-width core already realizes Ω_D(L^(4/3)) singleton shapes at every large L. If prescribed separated shells supply g_i short native intervals each, their cross-shell singleton counts are products g_i g_j assigned to disjoint direction pairs. Hence this particular counting ledger alone has no additional independent demand on those cells; it reduces to the short-gap counts already being paired.

## What one rich core can force

The L^(3/2) full-word lower bound in (1) has the correct order at infinitely many scales on a single infinite ordinary B₃ row of positive upper cubic density. One may even alternate such scales with the exponential examples in [GapWordPacking.md](GapWordPacking.md).

At a low-complexity stage use that note's prime moment graft with high linear and quadratic coordinates and low cubic digit. For p much larger than the previous prefix this gives n=p sites in [0,X] with X comparable to p³. Set L=⌈64(X+1)/p⌉, thus L comparable to p². Protect both this L and the old prefix from any subsequent new proper 2+2 discrepancy at a nonzero displacement of magnitude ≤L; require all subsequent new site gaps to exceed L too.

The next moment graft preserves this condition by choosing its prime much larger than all protected bounds and all old coordinates. Indeed, in a comparison of two pair sums differing by ≤L the large marker separates the two fresh counts. With two fresh terms on each side the first two high-digit sums agree: the lower digit difference plus the tested displacement lies strictly between −b and b, and then similarly the middle-digit comparison has no carry. The first two field moments determine the unordered pair. With one fresh term per side, distinct fresh top parameters have distance much greater than the old diameter plus L; matching the fresh sites leaves only a nonprimitive old native difference. With no fresh sites the entire comparison is old. This verifies the stated protection.

For optional alternating high-complexity stages, plant the long words of the earlier construction using one-offset lists contained in a progression of step p' greater than all previous protected lengths. In the remote two-site construction for each desired one s, the symbolic sites are b_s,b_s+x+s. A genuinely new proper 2+2 comparison at fixed small nonzero d must match the two base counts and the x-count. After canceling shared terms the only possibility is exchanging two highs between two different bases, giving ±(s−t), of magnitude at least p'. Other accidental comparisons on the finite list of protected shifts are avoided by the same generic large-parameter choice. The permanent zero blocker uses the two offsets 0,x+t of arbitrarily large spacing and obeys the same rule. No new short site gaps are needed. At any finite step there are only finitely many differences and word requirements to protect.

For a low-stage scale L, any future full gap word with a pair of nonnative-separated occupied labels contains a proper 2+2 comparison at an offset ≤L; the two labels are therefore old and their locations are ≤X. Its start lies in [−L,X]. Any word away from zero with all occupied pairs native consists of gaps in one directed star, hence is exactly a word of a translate of A or −A. The later genuine sites have all fresh gaps >L. Thus every length-L word of A with two hits is centered in the old [−L,X], and the words with at most one hit number at most L+1. Including the at most L starts crossing zero gives O(X+L)=O(L^(3/2)) word types. Formula (1) supplies the matching lower at this same scale. All old bounds survive subsequent stages. This construction has cubic-rich endpoints, with no all-prefix price guarantee.

[Finite incidence audit](verify_rare_gap_words.py) · [Results](receipts/rare-gap-words.json)

