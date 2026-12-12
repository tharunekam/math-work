# Cubic shifted leave rank and positive inertia

W9061569, G23, December 12 2026. New moment refinement of shifted_leave_rank.md. No component, twin or packing hypotheses; no external novelty claim. W103's rounded cuts are not used.

Let G be simple C4-free, on N vertices, min degree d>=2 and max degree D. With original adjacency A, leave L and t>=1 integral, write B=L+tI, a=D+t-1, S=max(a,max row sum B), R=rank B, p=n_+(B), m_k=tr(B^k).
The identity A^2=diag(g)-I+J-L implies x^T B x<=a||x||^2 on the sum-zero subspace. At most one eigenvalue exceeds a. All eigenvalues lie in [-S,S], and m3>=0 since B is entrywise nonnegative.

For every real u>0,
  a u^2 R >= m3+(2u-a)m2+(u^2-2au)m1-(S-a)(S+u)^2. (1)
Indeed, (x-a)(x+u)^2<=0 for every nonzero eigenvalue x<=a. Expand and sum over nonzero eigenvalues. The single possible x>a contributes at most (S-a)(S+u)^2 to the expanded error. This is the cubic refinement of the previous absolute-diagonal estimate.

Put C2=S(S-a), C3=S(S^2-a^2), Pcap=ap+S-a. Then
  Pcap>=m1,
  max(0,m2-a Pcap-C2)^2 <= (Pcap-m1)(a^2 Pcap+C3). (2)
Let P be the sum of positive eigenvalues and V,W,T be the first, second and third absolute moments of negative eigenvalues. P<=Pcap, V=P-m1. Positive second and third moments are <=aP+C2 and <=a^2 P+C3, since only one positive eigenvalue can exceed a. Hence T<=a^2 P+C3 (m3>=0) and W>=max(0,m2-aP-C2). Cauchy-Schwarz on sqrt(y), y^(3/2) for negative eigenvalue magnitudes y gives W^2<=VT. Replace P by its upper bound; all factors nonnegative.

At N=(d+j)^2+floor((d+j)/2)+eta for fixed j>=0, eta in {0,1}, put b=2j+3/2. D-d=O_j(1), a/d->1, S/d<=b+o(1). Let beta_d=sum_i ell_i/(N d), where ell_i is leave degree. Along any subsequence beta_d->beta>=0, the identity sum_i ell_i=N(N-1)-sum_i g_i(g_i-1) gives beta=b-2 lim mean(g_i-d). Also m1/d^2->t, m2/d^3->beta. If beta>t, substitute u=a beta/(beta-t) in (1), divide by d^4, and drop m3>=0. The error is O(d^3). This proves liminf R/d>=t+(beta-t)^2/beta. Cauchy gives liminf R/d>=t^2/beta for beta>0 and divergence for beta=0.

For (2), along a subsequence with p/d tending to finite t+v, divide by d^6 to get v>=0 and max(0,beta-t-v)^2<=v(t+v). If beta>t and v>=beta-t, the next bound is immediate; otherwise expand and cancel v^2. Thus liminf p/d>=t+(beta-t)^2/(2 beta-t). If p/d diverges there is no issue.

Regular witnesses have beta=b. For b-t>1 both coefficients strictly improve the preceding diagonal-dispersion coefficients t+(b-t)/b and t+(b-t)/(1+b). For j=1,t=1, new rank 39/14 and positive inertia 49/24, old 12/7 and 14/9. For j=2,t=1, new 103/22 and 121/40, old 20/11 and 22/13. For irregular witnesses beta may be close to t; retain the previous uniform dispersion bound and take the maximum. These exclude high multiplicity profiles, not arbitrary witnesses; the cubic test follows from entrywise nonnegative B and centered PSD, so no separation from those conditions claimed.

Exact local audit: 129 genuine C4-free graph instances (111 irregular), 105 connected leaves, 387 shifted spectra (215 negative inertia, 75 nonzero nullity), 2709 cubic inequalities, 23 strict finite rank real-bound improvements, 20 strict positive-inertia integer-bound improvements, 10100 asymptotic arithmetic comparisons. Rational congruence inertia and independent exact DomainMatrix rank. Initial harness SymPy Boolean coercion and naive symbolic rank timeout repaired; no theorem assertion failed. Exact audit repeated byte-identically; source/result archived at b7e2cda6c49908fd2ac67faf59d82b9651f4db53 with matching Git blobs 070d4b03bf79c13e5cff8e332d9af5618b4a2477 and 30b078e3e19fa565ea173c60024753373799a357. The four Lean finite spectral/scalar lemmas are kernel-accepted in strict run 48951289853, job 150558890863, exit zero; only propext, Classical.choice, Quot.sound. Graph-level extraction mathematical. No root filing.
