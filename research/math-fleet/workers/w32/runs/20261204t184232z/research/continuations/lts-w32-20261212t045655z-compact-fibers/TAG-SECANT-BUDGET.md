# Cross-tag primitive secant capacity (research only)

Continuation lts-w32-20261212t045655z-compact-fibers. This strengthens COMPACT-SECANTS.md for arbitrary sparse masks with many occupied tags, without requiring any lower density in the index boxes.

Let h paired blocks have products p_i,q_i (pairwise coprime, each >=2, all prime factors distinct odd primes), T=prod p_i q_i. A tags have bit entries (bit,bit), B tags (bit,1-bit), all y residues zero. Let H=2^h and R_min=prod min(p_i,q_i). Physical coordinates are (r+T*x,T*y), with arbitrary per-tag index masks in translates of squares of side spans N_A,N_B (span means max coordinate difference, not number of possible coordinates). The total color sizes are n,n, quotas arbitrary. At a fixed A pin, each B tag has a unique matched-prime product D, different B tags have disjoint actual labels. The complementary product R=T/D is a choice of one block per pair. Different A tags also give each of the H complementary choices exactly once for fixed B tag.

Fix a nonvertical pair of B points in the same tag, and write its index difference as g*(u,v), g>0, gcd(u,v)=1, u!=0. From the primitive secant identity in COMPACT-SECANTS.md, an equal-distance A pin must have R dividing u (its normalized tag displacement is (c,0), gcd(c,R)=1, R odd). Hence it can occur only in A tags whose complementary product divides u. Let H(u) count these eligible tags. It is exactly the product over groups of the number (0,1,2) of their two block products dividing |u|. If H(u)>0, their union product divides |u|. In a single group with both choices, p_i*q_i>=2*min(p_i,q_i); with one choice, the product is at least min(p_i,q_i). Thus H(u)*R_min<=|u|.

For each eligible A tag, equal distance to the pair imposes one affine linear equation with coefficients (u,v) on the A index point (perpendicular bisector). All integral solutions differ by multiples of (-v,u). The box of A indices therefore contains at most 1+floor(N_A/max(|u|,|v|)) solutions, no matter how sparse the mask. In particular the total number of A pins making the chosen B pair equidistant is at most
  H(u)*(1+N_A/max(|u|,|v|)) <= (|u|+N_A)/R_min <= (N_B+N_A)/R_min.

Sum over the unordered nonvertical B pairs within tags. If B_t has m_t points, the total actual nonvertical collision count across all A pins is bounded by
  E_tot <= (N_A+N_B)/R_min * sum_t binom(m_t,2).
This is an actual collision budget, not a scalar label envelope. Different B tags cannot share a label at a fixed A pin. Vertical pairs within each actual label form a matching. At some A pin E<=E_tot/n; the earlier matching and Cauchy-Schwarz arguments give
  K >= max(n/2-E_tot/n, n^2/(2n+2 E_tot/n)).
Writing H_eff=n^2/sum_t m_t^2, we obtain the explicit simpler bound
  K >= n / (2 + (N_A+N_B)/(H_eff R_min)).
For equal quotas H_eff=H. This excludes arbitrary sparse balanced index masks whenever (N_A+N_B)/(H_eff R_min)=o(sqrt(log n)), and gives a linear lower bound when that ratio is bounded. It extends the per-pin compact energy result to regimes of arbitrarily low local density, using the multiplicative incidence budget across all tags. The exact weighted upper bound H(u)*(1+floor(N_A/max(|u|,|v|))) can be used directly on the actual target secants. No claim for oblique tag residues; there the eligible congruence is c dot h=0, not simply R|u.

## Exact growing incidence transport, with complete mixed tests

Choose a subset of b groups where both products divide M, and one product in every other group, so H(M)=2^b=m. For each B tag b0, take m points with indices (M,1)+j*(M,1), j in {-m/2,...,-1,1,...,m/2}. For each A tag a0 and eligible B tag b0 (R|M), take the A index point (M,1+(b0-a0)*M/T); integral by the eligibility condition. Exactly m eligible B tags occur, and these index points are distinct. Each B tag contains m distinct points; disjointness across colors follows from tags.

At the designated A point, the physical midpoint of every symmetric B pair is (b0+T*M,T). Its difference from A is (b0-a0,-(b0-a0)*M), orthogonal to (M,1). Thus every symmetric pair is genuinely equidistant, and exactly m A tags can see that pair equidistant. No noneligible tag can do so. Every A pin has m/2 selected twofold distances in its designated B tag. Total n*m/2 selected same-pin unordered witness pairs across all A pins. This saturates the tag eligibility bound on each symmetric pair, though not necessarily the per-tag line capacity. The controls shift all A points vertically by one T. Neither the raw radius nor the complete palette is necessarily preserved by that shift.

The JS source tests all mixed pairs, exact support, actual pin histograms, and the weighted nonvertical secant budget. These configurations are not claimed subperiod relative to squarefree T. The index width can be o(T) when the unchosen product is much larger than m, giving raw radius o(T^2), not o(T). No artificial auxiliary prime blocks are used. The construction creates many real repeated labels but does not solve the complete-palette asymptotic problem. Same-worker review, no external reviewer.
