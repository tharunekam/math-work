# Signed tilted-hinge rigidity and a uniform nonintegral multiplicity obstruction (G26)

Continuation of tilted_stability.md and tilted_joint_gap.md on base 842b830148b858f4ccfefb838b16f56d3a3ba5a4. Preserve W103 attribution. These are actual-graph asymptotic restrictions, not a canonical proof of Erdos552.erdos_552.parts.ii.

## Statements

Fix j>=0 and eta in {0,1}, and consider any growing sequence of simple C4-free graphs with minimum degree at least d, at N=(d+j)^2+floor((d+j)/2)+eta. Retain F=((dI-A^2)(I-E))^2/d, principal projection E, f_mu=(d-mu^2)^2/d on nonprincipal roots, T=min(F,I), U=sign(A) (+1 on the zero eigenspace), high-degree projection P onto degree >=d+j+1, R=UPU, K=P+R, and E_1=tr(F-T)/N. Pass to convergent subsequences when necessary. Let z=lim tr(UT)/N, t=lim tr(T)/N, and p=lim rank(P)/N. The signed clipped trace z is a new restriction; in particular it cannot be arbitrary even if all previous unsigned scalar bounds hold.

1. If |z|>=1/4 then lim E_1>=2591/12500+9/1000=27035/125000=0.21628.
2. Under the previous near-optimal assumption lim E_1<=26/125, we have |z|<=9/250. For EACH adjacency sign, at least 179/1000-o(1) of the entire spectrum has that sign and f_mu>=3/4, and at least 188/1000-o(1) has that sign and f_mu<=1/4. The principal and zero eigenvalues can be omitted.
3. Uniformly over all integer degree sequences d in the same near-optimal regime, at least 341/1000-o(1) of the entire spectrum is nonintegral. For EACH sign, at least 98/1000-o(1) of the entire spectrum has that sign and is nonintegral. This conclusion does not assume square or pronic degrees, any characteristic polynomial factor pattern, or regularity. It excludes near-optimal integral spectra, but it is not universal forbidden-order nonexistence.

## 1. Odd induced traces from actual graph incidence

Put B=(A-lambda E)/sqrt(d), where lambda is the principal adjacency eigenvalue. The previous centered norm proof gives a bounded operator norm for B and tr(F)=O_j(N). On each nonprincipal eigenvalue mu, (sign(mu)-mu/sqrt(d))^2 <= f_mu/d. Thus ||U-B||_F^2<=1+tr(F)/d=o(N). The principal trace gives no macroscopic contribution. Since tr(A)=0 and lambda=O(d), this implies tr(U)/N -> 0.

The two compressed matrices PUP and PBP have bounded operator norms and Frobenius distance o(sqrt(N)); consequently their normalized first and third traces differ by o(1), by telescoping the cubic product and using Hilbert-Schmidt Cauchy-Schwarz.

For P A P, the induced high graph is C4-free. Every edge is in at most one triangle, so
  0 <= tr((PAP)^3) = 6*(number of induced triangles) <= sum_{h in H}deg_H(h) <= N(d+2j+1).
Also tr(PAP)=0. Removing the rank-one lambda PEP before scaling changes the normalized first and third traces by o(1): the scaled uncentered matrices have O_j(sqrt(d)) operator norm, and the difference is rank at most one with O_j(sqrt(d)) norm, so cubic telescoping costs O_j(d^(3/2)) in trace, which is o(N). We conclude
  tr(PUP)/N -> 0, tr((PUP)^3)/N -> 0.
These are actual graph constraints, not assumptions on an abstract singular-value list.

## 2. Signed two-projection identity

Let a_i be all eigenvalues of PUP restricted to ran(P), including zero and +/-1; write s_i=|a_i|. Put W=1_{K<18/25}. For an eigenvector v in ran(P) with eigenvalue a in (-1,1), span(v,Uv) is invariant under U and K, with U-eigenvectors v+Uv and v-Uv and respective K-eigenvalues 1+a and 1-a. Such blocks for orthonormal eigenvectors of PUP are mutually orthogonal, by <v_i,Uv_j>=a_j delta_ij. At a=+/-1, the span is one-dimensional and K=2. The orthogonal complement of these blocks is the common kernel of P and R and is U-invariant.

As W includes the common kernel, excludes the K=2 intersection, and in a nondegenerate block includes just the lower branch if |a|>7/25 (neither branch otherwise, including equality), the following identity is exact even for rank(P)>N/2:
  tr(UW) = tr(U) - sum_i sign(a_i) 1_{|a_i|>7/25}.
Here sign(0) is irrelevant in the sum. The cutoff is strict to agree with W.

Define the odd cubic polynomial q(a)=19a/10-9a^3/10. It interpolates the signed indicator at 0,+/-2/3,+/-1. By the two odd moment identities, sum_i q(a_i)/N ->0. The old quartic hinge defect is
  delta(s)=11s^2/8-3s^4/8-max(0,25s/18-7/18),  S_N=sum_i delta(s_i)/N.
For 0<=s<=1 the new exact inequality is
  [1_{s>7/25}-q(s)]^2 <= (8/3) delta(s).
Proof: below or at cutoff the difference of right and left equals
  s^2[17/300+(161/100)s^2+(81/100)s^2(1-s^2)] >=0.
Above cutoff use 1-q(s)=(s-1)(3s-2)(3s+5)/10. The difference equals
  (1-s)(3s-2)^2[162s^3/25+378s^2/25+22s/5+2/3]/72 >=0.
Thus the estimate also holds for signed a, by oddness. Cauchy-Schwarz and the exact signed identity show
  |tr(UW)|/N <= sqrt((8/3)p_N S_N)+o(1).

## 3. Joint signed trace estimate

Use the existing joint-hinge deficit floor m=41209/390625 and V_N=[tr((I-(25/18)K)_+)-tr((I-(25/18)K)T)]/N. K commutes with U, so simultaneously diagonalize K and U; T is a PSD contraction and need not commute with K. In this basis the previous e_i are |T_ii-W_ii|. Therefore
  |tr(U(T-W))| <= sum e_i <= N(S_N+V_N)/m.
The new limiting signed constraint is
  |z| <= sqrt((8/3)pS)+(S+V)/m.                 (1)
This is stronger information than the previous unsigned trace or Frobenius bounds. It applies to actual graph spectra regardless of eigenvector localization.

For lim E_1<1/4, the old scalar ledger forces x>=0 and p<x+1/4, and gives
  S+V <= lim E_1 - L, L=2591/12500.
If lim E_1<=L+9/1000, (1) and p<=1 imply |z|<=31/200+(9/1000)/m<1/4, since (31/200)^2>(8/3)(9/1000). This proves statement 1 (if E_1>=1/4 it is automatic).

Under lim E_1<=26/125 the old stability gives p<=421/1000+1/625<423/1000 and S+V<=D=9/12500. Thus sqrt((8/3)pS)<=29/1000 and (S+V)/m<=D/m<7/1000. This proves |z|<=9/250. Also by the old joint estimate the normalized spectral defect tr(T-T^2)/N has limsup <=e=D/m=1125/164836, and 9/20<=t<=6659/12500.

## 4. Sign-specific spectral counts

tr(U)/N->0 implies both signs have limiting mass 1/2 (the zero adjacency eigenspace is negligible, because f_0=d and tr(F)=O(N)). The normalized clipped traces on the two signs are (t+z)/2 and (t-z)/2; their normalized deficit traces from the identity are (1-t-z)/2 and (1-t+z)/2. For any fixed cutoff 0<c<1, the count of f_mu>=c on one sign divided by N is at least the sign's clipped trace minus e/(1-c), in the limit. Indeed for clipped values w<c, w<=w(1-w)/(1-c). Similarly the count with f_mu<=c on either sign is at least that sign's identity deficit trace minus e/c, since 1-w<=w(1-w)/c for w>c. These are separate bounds using the full defect budget, not an assertion of simultaneous equality. With c=3/4 and c=1/4 respectively, substitution of the bounds on t,z,e gives
  min(high sign masses) >= (9/20-9/250)/2-4e >179/1000;
  min(low sign masses) >= (1-6659/12500-9/250)/2-4e >188/1000.
This proves statement 2.

## 5. Uniform arithmetic consequence: nonintegral eigenvalues of both signs

Pass to a subsequence along which r_d=dist(sqrt(d),Z) -> r in [0,1/2]. For integer adjacency magnitudes k>=0, f=(d-k^2)^2/d. On either side of sqrt(d) this is monotone away from sqrt(d). Its minimum over nonnegative integers occurs at floor or ceil sqrt(d), and tends to 4r^2. No uniform spectral localization assumption is needed.

If r>1/8, all integer magnitudes eventually have f>1/16. Therefore all roots with f<=1/16 are nonintegral. The unsigned and signed low-count bounds give at least
  1-6659/12500-16e >341/1000
of all roots, and on each sign at least
  (1-6659/12500-9/250)/2-16e >98/1000.

If r<=1/8, the nearest integer magnitude is eventually unique and has f tending to 4r^2<=1/16. It cannot lie in f>=1/8 for sufficiently large d. Every other integer magnitude has f>=49/16-o(1): the two nearest excluded integer magnitudes are at distance >=1-r_d, and monotonicity handles all farther integers. Each integral root with f>=1/8 thus costs at least 33/16-o(1) in the positive-part energy. Their total normalized count is at most (26/125)/(33/16)=416/4125+o(1). Subtract this entire count (even for a single sign) from the high-count bounds with cutoff 1/8. The unsigned and each signed lower bounds on nonintegral multiplicity are respectively
  9/20-(8/7)e-416/4125 >341/1000,
  (9/20-9/250)/2-(8/7)e-416/4125 >98/1000.
The boundary r=1/8 is deliberately included in this case. Since every subsequence of degrees admits a convergent r_d subsequence, the bounds hold uniformly in the stated asymptotic regime. No claim about irreducible factor degrees or mixed-sign conjugacy is made: nonintegral roots of both signs do not by themselves imply mixed-sign factors.

## Verification and limitations

Six finite scalar inequalities in regular/SignedHinge.lean support the pointwise polynomial and signed count/skew constants. The graph-to-matrix transfer, canonical blocks and arithmetic limiting argument above are mathematical proofs, not an end-to-end Lean graph theorem. Exact finite controls exercise induced odd traces, canonical signed blocks (including rank>half), integer gaps, and the scalar count budgets. The universal unsigned energy bound remains 2591/12500; this is a sign-sensitive strengthening and conditional nonintegrality theorem, not an unconditional improvement to that coefficient or a proof of the open root. No canonical publication is warranted.
