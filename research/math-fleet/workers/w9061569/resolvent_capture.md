# G27: Energy-weighted two-projection resolvent capture

Continuation of low_leave_capture.md (b8ad084c4c6575307f7feb564999035c94c434cb), using the G26 involution fourth moment (c47faec270218dd3de62c9bdabca2a0d62769bd2). Prior high-mean concentration and W103 rounded cuts are not new claims. Replace hard spectral thresholds by a smooth energy-weighted resolvent; no root proof.

## Exact finite theorem

Let U be a real symmetric orthogonal involution, T a real symmetric matrix commuting with U, P an orthogonal projection of rank h on R^N, R=UPU, and W=I+theta(P+R) for theta>=0. Put E=tr(T^2), b=tr(T^2 P). Hilbert-Schmidt Cauchy applied to W^{1/2}T and W^{-1/2} gives
    (tr T)^2 <= (E+2 theta b) tr(W^{-1}).
Indeed tr(T^2 R)=tr(T^2 P). This does not require T>=0.

Let x_i in [0,1] be the h eigenvalues of PRP on ran(P), equivalently squared singular values of the overlap of orthonormal bases of the two ranges. Define f_theta(x)=2(1+theta)/((1+theta)^2-theta^2 x). The exact resolvent trace is
    tr(W^{-1})=N-2h+sum_i f_theta(x_i).
To see this, concatenate the two N-by-h orthonormal basis matrices. The Gram matrix is [[I,C],[C^t,I]], with eigenvalues 1+-sqrt(x_i) by singular value decomposition. Its positive spectrum is that of P+R, with zeros adjusted by N-2h (including when 2h>N). The identity holds in all dimensions and for endpoint overlaps 0,1.

Let m1=mean x_i, m2=mean x_i^2. If m1<1, set t=(m1-m2)/(1-m1), w=(m1-t)/(1-t). Since m1^2<=m2<=m1, 0<=t<=m1<1, 0<=w<=1. The two-point distribution at t and 1 with weights 1-w,w has moments m1,m2. The resolvent obeys
    tr(W^{-1}) <= N-2h+h[(1-w) f_theta(t)+w f_theta(1)].
This is optimal among distributions on [0,1] with these two moments, not a graph-realizability statement. If m1=1 all x_i=1. Proof: for a>b>=0 and 0<=x,t<=1,
    Q(x)=((a-bt)(a-b)+b(a-b)(x-t)+b^2(x-t)^2)/((a-bt)^2(a-b))
majorizes 1/(a-bx), with exact gap
    b^3(1-x)(x-t)^2/[(a-bt)^2(a-b)(a-bx)].
Take a=(1+theta)^2,b=theta^2, multiply by 2(1+theta) and average. The quadratic has the same integral under any matching moments, and is exact at t,1. This is a genuine new finite weighted bound rather than just an optimized threshold. For theta>0 the equality condition in the moment relaxation is x_i in {t,1} for all i.

For actual C4-free graphs, use U=sign(A) (zero roots assigned +1), T=U(A^2-sI)(I-E_1), where E_1 projects to the principal eigenspace, and take P to be the centered projection on a common-degree subset if desired. The displayed finite theorem is exact; no approximate spectral computation is needed for the integral-spectrum positive controls.

## Fixed-offset graph theorem

Let N=(d+j)^2+floor((d+j)/2)+eta=d^2+(beta-1)d+O(1), beta=2j+3/2, fixed j>=0, eta in {0,1}. Let u=g-d, alpha=lim mean u, K=beta-2alpha. For common-degree d+r subsets H of density z in (0,1), let a=beta-r-alpha>=0 and b=z*a. Retain the preceding G27 local leave residual and raw nonprincipal energy ledgers, with s=d+r-1:
    (A^2-sI)P_centered=-LP_centered,
    ||LP_centered||_F^2<=sum_H ell_v,
    sum_H ell_v/(Nd)->b,
    limsup sum_nonprincipal (mu^2-s)^2/(Nd)<=K.
All bounded degree-surplus and centered mixing arguments from low_leave_capture.md apply to actual regular and irregular graphs. In particular nonprincipal |mu|=O_j(sqrt(d)): min-max applied to the centered subspace gives this on positive and negative tails (negative principal-sized root also excluded by the energy ledger). The residual of the normalized all-ones vector at the mean eigenvalue has norm O_j(1), so the principal eigenvector is within O_j(1/d) of it, from the spectral gap.

Take T=U(A^2-sI)(I-E_1)/sqrt(d) and P the full coordinate projection on H. Then E/N has limsup <=K. Replacing the centered H projection by P adds a rank-one term O_j(d)/N=o(1) to tr(T^2 P)/N because ||T||op^2=O_j(d); removing the principal reduces the residual norm. Consequently limsup tr(T^2 P)/N<=b. U commutes with T. From tr A=0 and tr A^3=sum(g-b_v), where b_v counts original triangle-free edges, the normalized signed cubic sum over nonprincipal mu tends to -tau, tau=lim sum b_v/(Nd). The signed trace of T has the same limit: the normalized L2 error between mu/sqrt(d) and sign(mu) tends to zero by the energy bound, and Cauchy with normalized shifted-square energy bounds the resulting difference. Thus tr T/N -> -tau.

The inherited centered fourth-moment argument gives
    tr((PUP)^2)/N -> z^2,
    tr((PUP)^4)/N -> 2z^3-z^4.
For clarity, original H-induced degrees have mean-square difference O_j(d) per vertex from zd, by centered adjacency mixing. Since the induced graph is C4-free, its uncentered fourth trace is 2 sum induced_degree^2 - sum induced_degree. Centering subtracts rank-one d J_H/N, whose pure fourth term contributes z^4 Nd^2; all mixed quartic terms containing that rank-one term and a centered factor have trace O_j(d^{7/2})=o(Nd^2), by the centered operator norm O_j(sqrt(d)). The second trace has the stated limit as well. After dividing by sqrt(d), replacing centered adjacency by U changes normalized Frobenius norm by o(1), using the nonprincipal energy and principal eigenvector estimate. Both operators have bounded operator norm after this normalization. Therefore the moment limits also hold for U. Since R=UPU, PRP=(PUP)^2 on ran P, the limiting moments per H dimension are z and z^2(2-z).

Define q=z(1-z), w=z^2/(1-q). The extremal two-point distribution has t=q and weight w at 1. For every fixed theta>=0 the new necessary inequality is
    tau^2 <= (K+2 theta z a) R_theta(z),
    R_theta(z)=1-2z+z[(1-w) f_theta(q)+w f_theta(1)].
Take limits at fixed theta first. This also permits infimum over theta afterwards. At a=0, as theta tends to infinity, R_theta(z) tends to (1-z)^3/(1-q), recovering the prior zero-defect cap. The bound improves near-saturation at positive defect without the hard-threshold loss sqrt(gamma). All graph and limiting arguments here are mathematical; the separate Lean module checks the majorant, two-point identities, scalar budget and exact rational exclusions.

## Nearest-band quantitative exclusion

At j=0 sufficiently large d implies original degrees d or d+1, p=lim high density, alpha=p, 0<=p<=1/2 by the local leave ledger. Choose H high, so z=p, r=1, a=1/2-p, K=3/2-2p. For p in [1/2-eps,1/2], we have q<=1/4 and 0<=w<=1/3. Since f_theta is increasing,
    R_theta(p)<=2 eps+f_theta(1/4)/3+f_theta(1)/6,
    K+2 theta p a<=1/2+2 eps+theta eps.
The exact products give
    eps=1/100, theta=20: tau^2<=1458279/8738125 < (41/100)^2;
    eps=1/1000, theta=50: tau^2<=40348992/389796875 < (161/500)^2;
    eps=1/10000, theta=100: tau^2<=3483525450451/38697525000000 < (301/1000)^2.
Thus p>=.49 excludes tau>=.41; p>=.499 excludes tau>=.322; p>=.4999 excludes tau>=.301. The last strengthens the immediately preceding G27 .44 bound on the same interval. These are conditional restrictions, not universal nonexistence; in particular tau near zero survives. No claim that this improves every independently optimized historical necessary condition.

## Actual exact controls and audit

The local Python audit, using rational characteristic polynomial factors and exact rational matrices, examined 94 connected C4-free graphs, then checked 11 integral-spectrum actual graphs (6 irregular), 255 exact pair-resolvent ledgers, 255 two-moment bounds (249 attained), and 255 weighted Cauchy ledgers (142 strict improvements over unweighted bound). No claim that the remaining 83 graphs fail the bound; they were not subjected to the exact spectral test. Nearest-band actual cycle on six vertices (atlas-105) at d=2, H=[0,2], theta=5: old squared budget 54, new 39, actual signed trace squared 9. Irregular star on 17 vertices, d=1, H eight leaves, theta=1: old 4352, new 9472/3, actual 256. Finite units here use T without the sqrt(d) normalization. Exact scalar checks: 12,726 Hermite majorants, 4,995 moment profiles, 3,003 near-saturation checks. Two local executions gave byte-identical JSON. Audit source SHA256 1fae3e14d484f13f093aeccc0cfe86e2cff222f24caab6f9821941d9fc626de7; result SHA256 4e617fb0fc140f6af9498c117efa32c4c5588a13bcba89f9c16b63b8ad5dfa01. No literature priority or full graph formalization claim. No canonical prize proof.
