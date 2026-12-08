# Conditional rank-list slices via newest-anchor deletion

W163 generation 21, after guarded acquisition a81a182769d5d929ac3b5d375ceaaa8f29d0b871. Integrated generation-20 popular-overlap/Gibbs handoff 78cb299ebaa36635649e6a403bd39ce8656e15db. Analytic research, not a root proof or priority claim.

## 1. New focusing criterion: conditional rather than projected list entropy

Use V=F2^m, symplectic E=F2^h, feature map F: exterior^2 V -> E, M_lambda(s,x)=<lambda,F(s wedge x)>, scalar K<=E of dimension k, B={lambda:rank M_lambda<R}, B_T={lambda:2 rank(M_lambda+T)<R}, and pi_K(a)=<a,->|K in K*. Q and the arbitrary adaptive pair switch are those of projected-rank-clusters/RESEARCH.md and list-fiber-repair/RESEARCH.md.

For a linear S<=K define Ann_K(S)={b in K*: b|S=0}. For L subset K*, put

    rho_S(L)=max_c |L intersect (c+Ann_K(S))| / 2^(k-dim S).

This is a worst conditional density, not a projection cardinality. Fix 0<gamma<=1, R tending to infinity, with 1000 sqrt(R)/gamma <= k <= h <= R/16. Assume for every alternating T and every linear S<=K contained in B,

    rho_S(pi_K(B_T)) <= 2^(-gamma k).                    (1)

Then for all sufficiently large R, every Q, every adaptive pair switch, and every X subset V of density >=2^(-gamma R/64), the coloring contains an affine-independent monochromatic set of size >=sqrt(gamma R)/20.

The former projected-list condition implies (1): for any H<=K, the restriction map K* -> H* takes a uniform coset of Ann_K(S) to a uniform coset of dimension dim H-dim(H intersect S). Its probability of landing in pi_H(B_T) is <= |pi_H(B_T)| 2^(-dim H+dim(H intersect S)). If the old bound dim H-ell-log2|pi_H(B_T)|>=gamma k holds, with ell=max dim S, this is <=2^(-gamma k). Section 4 demonstrates strict improvement at fixed K and R.

## 2. Triangular conditional profile law

This is the crucial change in the repair mechanism: ALWAYS delete the newest historical anchor in an offending even mask, not an arbitrary anchor. Keep every anchor in the historical affine-independent list, even after deletion. The even mask direction s is the sum of its anchors. Relative to the first historical anchor, write s=v_i+u, where v_i is the newest anchor's translated direction and u lies in the preceding historical direction span. Since the mask has even positive size, i is not the first anchor. Each repair has a distinct newest anchor (it is irreversibly deleted and cannot appear in a future mask).

Sort any j<=d=floor(R/(4k)) repaired directions by the index of their newest anchor, not by repair time. Their distinct largest indices give a triangular independent family. At the selection of each v_i, exclude precisely the candidates in Section 3 of projected-rank-clusters: for every D0 in the old historical span of dim <=d-1, u in that span, and lambda in K minus B, forbid M_lambda(v_i+u,-) in J_K(D0). This is the explicit exclusion condition, stronger than merely assuming the old dimension lower bound for J. Its bad-candidate count is <=2^p+d 2^(m-R+(p+k)d) for historical dimension p.

After sorting the repairs, let D_(i-1)=span(s_1,...,s_(i-1)), and define

    S_i={lambda in K: M_lambda(s_i,-) belongs to J_K(D_(i-1))}.

Every earlier sorted direction lies in the historical span BEFORE the newest anchor of repair i was chosen. The exclusion property proves S_i subset B, and S_i is linear.

Let q_i(x)=pi_K(F(s_i wedge x)). For uniformly random x in the ENTIRE V, conditional on any attainable exact values of q_1,...,q_(i-1), x is uniform in a coset of the common kernel Z of these preceding linear maps. Its image q_i is uniform in a coset of q_i(Z). The annihilator of q_i(Z) in K is exactly S_i: lambda annihilates q_i(Z) iff the functional M_lambda(s_i,-) annihilates Z, iff it is in the span of the preceding functionals. Hence q_i(Z)=Ann_K(S_i) by finite-dimensional duality.

For any translated exceptional lists L_i'=c_i+pi_K(B_(T_i)), the conditional probability q_i(x) belongs to L_i' is at most rho_(S_i)(pi_K(B_(T_i)), by (1), even after conditioning on exact previous profiles. Averaging over the previous profile values in the previous lists, and iterating, gives the sharper exact-count bound

    |{x: q_i(x) in L_i' for all i<=j}| <= 2^(m-gamma k j). (2)

No bound on the maximum linear kernel dimension ell is required. In particular one does NOT assume every coordinate projection of the full joint dual kernel lies in B. That stronger property does not follow from the previous rank-good extension argument. The chronological triangular ordering makes the conditional kernels, rather than arbitrary coordinate kernel projections, controllable.

## 3. Focusing with the new repair

The full E-profile high-rank blocks have normalized cut <=2^(h-R/4)2^m/|U| <=2^(-5R/32) while |U|>=2^(m-gamma R/32). For an even mask direction s, exceptional blocks are bounded by Pr[q_s(x)+q_s(y) in pi_K(B_T)], for x,y independent uniform on U. If that probability exceeds delta=2^(-sqrt(R)), retain a translated entire list fiber of relative size >delta by averaging over x, and delete the newest anchor in the mask. Cost <=sqrt(R) entropy bits. If every such probability <=delta, every even-mask cut is <=2delta for sufficiently large R.

Use the two-color focusing proof of list-fiber-repair. For t active anchors the all-equal link indicator has mean at least 2^(1-t)-2delta>=2^-t (t>=1), regardless of switch. Excluding the bad new-anchor candidates above and diagonal pairs is negligible on the maintained reservoir density, for at most Pmax=floor(sqrt(gamma R)/8) historical additions. Select a good new anchor, retain a common-bit class of neighbors, and add it to that color group. The cost is <=t+3 bits per addition. The first anchor is unrestricted. Every addition retains the historical exclusion property, since the chosen direction is translated by the first anchor.

Through Pmax additions and the first d hypothetical repairs, total entropy loss is bounded exactly as in list-fiber-repair:

    gamma R/64 + Pmax(Pmax-1)/2 + 3Pmax + d sqrt(R)
      <= gamma R/64 + gamma R/128 + O(sqrt(gamma R)) + gamma R/4000
      < gamma R/32.

Thus the density assumption is inductive. A d-th repair contradicts (2), since kd>=R/4-k>=3R/16. At least (Pmax-d+1)/2>=sqrt(gamma R)/20 anchors survive in one color for sufficiently large R. This proves (1) analytically.

## 4. Strict fixed-K threshold separation: Hamming block code

Let h be a multiple of 10 tending to infinity, K=E with ANY nondegenerate alternating pairing in the coordinate basis, r=floor(sqrt(h)), m=2rh, and M_lambda the direct sum of h alternating rank-2r blocks selected by the coordinates of lambda. Put R=2r(2h/5+1). Then B is exactly the Hamming ball of radius 2h/5, and ell=2h/5 (pivot-coordinate projection of a linear ell-space gives a vector of weight >=ell). Every shifted B_T has Hamming diameter <=2h/5, since any difference lies in B. If S<=B, every affine Ann_E(S) coset, identified in E using the pairing, has dimension n=h-dim S>=3h/5.

Project a slice of B_T in that coset onto n suitable coordinate positions. The projection is injective on the affine coset and cannot increase Hamming distance. By Kleitman's classical binary diameter theorem (for even diameter 2w<n, size <=sum_(i<=w) binom(n,i)), every such slice has size <=sum_(i<=h/5) binom(n,i) <=2^(n H2(1/3)). This is prior work: D. J. Kleitman, On a combinatorial conjecture of Erdős (1966); see Theorem 1.1 in Huang, Klurman and Pohoata, https://arxiv.org/abs/1812.05989. Since H2(1/3)=log2(3)-2/3<14/15 (3^5<2^8), the slice density is <=2^(-n/15)<=2^(-h/25). Thus (1) holds with gamma=1/32. The dimensional window holds eventually, R/m -> 2/5.

The former criterion FAILS at this same K and R even with arbitrary H_T. At T=0 the list B_0 contains the Hamming ball of radius h/5. For any H of dimension l, l independent projected coordinate vectors exist, hence |pi_H(B_0)|>=sum_(i<=h/5) binom(l,i). The normalized binomial ball density is nonincreasing as l increases (couple independent fair bits), so

    l-ell-log2|pi_H(B_0)|
      <= h-2h/5-log2(sum_(i<=h/5) binom(h,i))
      <= (3/5-H2(1/5))h+log2(h+1) < 0

eventually; the lower bound on the binomial sum follows because h/5 is a mode of Binomial(h,1/5), and H2(1/5)=log2(5)-8/5>3/5. This is a strict separation for the FIXED full scalar choice and threshold, not a claim that every smaller K fails or that the block model evades other direct isotropic constructions.

## 5. A complementary compression theorem for a dense conditional slice

Here K=E. Suppose some S<=B and alternating T have a slice A=B_T intersect (c+S^perp) of relative density 2^-d in that affine coset. S^perp is the symplectic annihilator; identify E with E* throughout this section.

Translate A by any member to a subset of S^perp. Apply the 8A theorem of Hosseini, Kelley, Lovett, Improvements and barriers on the Bogolyubov--Ruzsa theorem, December 2 2026, https://arxiv.org/abs/2612.03344 (their result, not ours). It yields L<=S^perp of codimension e=O((d+1)^2) inside S^perp, contained in 8A (the even translation cancels). All M_l for l in L have rank <4R by subadditivity, since the eight copies of T cancel. All M_s for s in S have rank <R.

Use the previous mean-rank compression theorem twice, on S then L; restriction cannot increase ranks. The total vertex codimension is <10R, and the kernel of the restricted scalar map contains K0=S+L. Its remaining symplectic dimension is at most e, NOT dim S+e:

    Z=S intersect S^perp is contained in K0 intersect K0^perp,
    dim K0^perp <= dim Z+e.

Indeed K0^perp=S^perp intersect L^perp. Relative to S^perp the rank of the pairing with L is at least the rank of the pairing with all S^perp minus e; the radical of S^perp is Z. Equivalently, imposing e fewer scalar constraints enlarges the orthogonal intersection by at most e. Subtract the radical contribution >=dim Z. Passing to a larger actual kernel can only further reduce the surviving nondegenerate dimension (restriction to a smaller perpendicular subspace cannot increase rank of the pairing).

Consequently if R<=m/20 and d=O(m^(1/4)), this leaves a vertex space of dimension >=m/2 and symplectic feature dimension O(sqrt(m)). Common-isotropic greedy extension followed by graph Ramsey (as in mean-rank-compression and popular-overlap) produces a monochromatic set Omega(sqrt(m)) for every adaptive switch on the full vertex space. This works even if A is globally exponentially sparse: deficiency is measured only INSIDE the conditional coset. The conclusion here is on full V, not an arbitrary dense subset X; no intersection-density guarantee with the compressed subspace is asserted.

The new natural invariant is the minimum conditional slice deficiency over S<=B,T,c. A linear-in-h lower bound gives focusing by Sections 1–3; an O(m^(1/4)) upper bound gives compression by this section at R<=m/20. The intermediate deficiency window remains open. A next mathematical direction is multi-threshold compression exploiting the conditional kernels rather than unconditional rank-ball density. No full root proof, stock checker, READY_FOR_PUBLISH or upstream credit request. External originality of the analytic extensions unconfirmed; the diameter and sumset inputs are attributed.
