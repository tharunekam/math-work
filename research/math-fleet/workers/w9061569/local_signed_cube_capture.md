# G27 local signed trace and cancellation-resistant cubic capture

Status: mathematical auxiliary theorem, not a solution of Erdos552.erdos_552.parts.ii. Extends the previous G27 resolvent-capture checkpoint; retains W103 rounded cuts and earlier triangle/degree constraints as prerequisites. All asymptotic statements below concern actual C4-free simple graphs, not arbitrary feasible Gram matrices.

## Setup and inherited estimates

Let A be adjacency, L the zero-common-neighbor leave on distinct vertices, g the degree vector, b the degree vector of the triangle-free original edge subgraph B=A∘L, d the minimum degree. Consider N=(d+j)^2+floor((d+j)/2)+eta, fixed j>=0 and eta in {0,1}, d tending to infinity; beta=2j+3/2. Along subsequences let alpha=lim mean(g-d), K=beta-2alpha, t=b/d, tau=lim mean(t), kappa=lim tr(L^3)/(Nd^2). All bounded statistics can be made convergent by subsequences. Write E1 for the principal eigenspace projection. From A²=J+diag(g-1)-L, degree bounds g=d+O_j(1), max leave degree <= beta d+O_j(1), and x⊥1 imply ||Ax||² <= (1+beta)d||x||²+O_j(||x||²). In particular all nonprincipal eigenvalues mu have mu² <= (1+beta)d+O_j(1) (minmax for A² and the positive Perron root). The large eigenvalue is lambda=d+O_j(1); its normalized eigenvector is within O_j(1/d) of 1/sqrt(N), by the spectral gap and bounded degree residual. The graph is connected for large d, since each component would require at least d²-d+1 vertices.

For a common original degree d+r subset H of density z in (0,1), put P=diag(1_H), a=beta-r-alpha>=0, s=d+r-1. Use U=sign(A), assigning +1 to zeros, and T=U(A²-sI)(I-E1)/sqrt(d). Inherited G27 energy estimates tr(T²)/N<=K+o(1), tr(PT²)/N<=za+o(1) follow from tr A⁴=2 sum g²-sum g and the leave identity, respectively. For the latter, on vectors supported on H and perpendicular to 1, (A²-sI)x=-Lx; the loss of the one centered dimension costs O(d)/N after normalization. Also ||L1_H|| and ell estimates follow from the same centered bound; mean_H ell/d=beta-r-alpha+o(1). In the regular case H can be any subset.

Put R=UPU, S=P+R, W=I+theta S for theta>0. Retain the preceding G27 overlap-moment resolvent estimate
tr(W^-1)/N <= mathcal R_theta(z)+o(1),
where q=z(1-z), w=z²/(1-q), f(x)=2(1+theta)/((1+theta)²-theta² x), and mathcal R=1-2z+z[(1-w)f(q)+wf(1)]. It uses tr(PR)/N→z² and tr((PRP)²)/N→z³(2-z); see resolvent_capture.md, prior checkpoint 9a0542924e95a1f39ad9c2cb8c8cd59832b179cf.

## Finite localized trace theorem

For any symmetric involution U and symmetric T commuting with U, write tau0=-tr T, m0=-tr PT. For every real k,
(tau0-2 k m0)^2 <= tr(T²W) tr((I-kS)² W^-1).
Indeed tr(TS)=2tr(TP), and apply Hilbert-Schmidt Cauchy-Schwarz to T W^(1/2) and W^(-1/2)(I-kS). tr(T²W)=tr T²+2theta tr PT². For normalized traces R0=tr W^-1/N, J0=tr SW^-1/N, H0=tr S²W^-1/N, theta J0=1-R0 and theta H0=2z-J0. Thus the second factor divided by N is
D=(1+k/theta)^2 R0-2k/theta-(k/theta)^2+2k²z/theta.
Replacing R0 by its upper bound is valid for every real k. Moreover, writing E=tr(T²W)/N, tau=tau0/N, m=m0/N, the two-test Gram inequality gives
E >= (H0 tau²-4 J0 tau m+4 R0 m²)/(R0 H0-J0²)
= tau²/R0+(2R0 m-J0 tau)^2/[R0(R0 H0-J0²)]
when the determinant is positive. This retains information discarded by total trace alone.

## Local graph trace limit

For every uniformly bounded diagonal label D_vv=q_v, tr(DT)/N=-mean(q_v t_v)+o(1). To see this compare T to A(A²-sI)(I-E1)/d. The normalized trace-norm error is o(1) by Cauchy-Schwarz, since sum_nonprincipal (|mu|/sqrt(d)-1)^2=O(N/d), sum_nonprincipal (mu²-s)^2/d=O(N). The diagonal of A(A²-sI) is g-b (every covered edge is in precisely one triangle). The principal contribution lambda(lambda²-s)/d is N(1+o(1)); the eigenvector estimate cancels mean q. In particular tr PT/N tends to -m where m=lim mean(t 1_H).

Also ||U-A/sqrt(d)||_F=o(sqrt(N)), including its one large principal difference. For bounded diagonal D, tr(DUDU)/N=(mean q)^2+o(1): replace U by A/sqrt(d) via Frobenius Cauchy, use A binary and centered mixing. With C=(D+UDU)/2, tr TC=tr TD, tr C²/N=(mean q²+(mean q)^2)/2+o(1). Choosing q=2t-tau gives tau²+2Var(t)<=K. At theta=0 this includes the two-label class-mean constraint tau²+2(m-z tau)^2/[z(1-z)]<=K.

## Removing cubic outlier energy, without sign cancellation

Let M=(sI-A²)(I-E1). For its nonprincipal eigenvalues x=s-mu² we have -beta d+O_j(1)<=x<=d+O_j(1). Denote positive/negative spectral parts by subscripts + and - (positive semidefinite, not entrywise parts). Define
kappa_plus=lim tr L_+³/(Nd²), nu=lim tr L_-³/(Nd²), chi=kappa_plus+nu/beta=kappa+(1+1/beta)nu;
chi_H=lim tr(P(L_+³+L_-³/beta))/(Nd²).
These are nonnegative. This signed split is important even if the leave is triangle-free and kappa=0.

The same normalized cubic traces are obtained from M. Indeed L-M=J-(lambda²-s)E1+diag(g-1-s), with Frobenius norm O(d) by the principal eigenvector estimate. For X=L/d and Y=M/d, operator norms are bounded, Frobenius norms O(sqrt(N/d)), difference O(1)=o(sqrt(N/d)). For each integer power k>=2, telescoping bounds ||X^k-Y^k||_1 by C_k ||X-Y||_F (||X||_F+||Y||_F)=o(N/d). Use uniform polynomial approximation of x_+ and (-x)_+ on the bounded interval, multiplying by x², with trace-norm approximation error at most epsilon tr X² or epsilon tr Y². Let epsilon tend to zero. The conclusion holds for weighted traces against uniformly bounded diagonal matrices, in particular P.

Fix epsilon>0 and let Q be the spectral projection of M onto |x|>epsilon d. For any bounds -c<=x<=s0 with c,s0>0, the exact finite inequality
x_+³/s0+x_-³/c <= x² if |x|>e, else max(e/s0,e/c)x²
holds for e>=0. Apply with s0=d+O(1), c=beta d+O(1), e=epsilon d. Spectral weights tr(P E_x) are nonnegative. Thus tr(P M²Q)/(Nd)>=chi_H-O(epsilon)-o(1), and globally tr(M²Q)/(Nd)>=chi-O(epsilon)-o(1). In particular chi_H<=za, chi<=K. Rank Q=O(N/(epsilon² d)). Let T_small=T(I-Q), still symmetric and commuting with U. For bounded diagonal D, |tr(DTQ)|<=||D||op sqrt(rank Q tr T²)=o(N) at fixed epsilon, so all local trace limits remain. Apply the finite localized trace theorem to T_small and pass first d→infinity, then epsilon→0. For every fixed theta>0 and real k,
(tau-2 k m)^2 <= [K-chi+2theta(za-chi_H)] [(1+k/theta)^2 mathcal R_theta(z)-2k/theta-(k/theta)^2+2k²z/theta].
The arbitrary-label argument likewise gives
chi+tau²+2Var(t)<=K.
This is a cancellation-resistant joint spectral and original-incidence obstruction for every fixed Ramsey offset. In particular it can debit positive energy even in zero leave-clustering regimes. These transfers are mathematical proofs, not end-to-end Lean graph formalizations.

## Nearest band consequences and correction of comparison baseline

For j=0 and degrees d,d+1 with high class density p, alpha=p, p<=1/2, K=3/2-2p, a=1/2-p, m<=p a. At saturation p→1/2, chi_H=0 and m=0. In the displayed inequality take k=0 then theta→infinity (mathcal R_theta(1/2)→1/6). Consequently
kappa+(5/3)nu+6tau²<=1/2.
In particular nu<=3/10, and if nu>=1/4 then tau<=1/sqrt(72)<1/8, including when kappa=0. This is not an unconditional contradiction; no argument here forces the required nu in every witness. Scalar separation example p=1/2, kappa=0, nu=1/4, tau=1/5, t_high=0,t_low=2/5 passes the elementary incidence cap and listed earlier far-rounding cap kappa+2tau-2tau²<=1/2 but violates the new signed-cube constraint (197/300>1/2). Not asserted to be an actual graph or to pass all historic constraints.

For comparison the new affine spectral-only test (drop chi and chi_H) at p>=.49,.499,.4999 gives tau<.371,.309,.295 with (theta,k)=(7,3/4),(27,4/5),(90,5/6), respectively. Bound R0 by 2eps+f(1/4)/3+f(1)/6, E by 1/2+2eps+theta eps, m by eps/2, eps=1/2-p upper bound. Exact D upper bounds are 5437001/24343200, 43060959317/241271662500, 43827093961/257960295000. These improve the earlier resolvent-only values .410,.322,.301, but are NOT the best overall incidence caps. Indeed the actual graph B is a subgraph of A; the low-low directed mass is <=(1-p)^2 by centered mixing, and the other directed mass <=2m. Hence tau<=(1-p)^2+2pa=1/4+2a-a². At saturation tau<=1/4; this elementary capacity consequence dominates those spectral-only numerical bounds. Preserve the earlier incidence/edge-capacity attribution, do not claim it as a novel root argument. The substantive new constraint couples the incidence to two-sided spectral cubic energy, including local energy.

## Exact controls, scope and verification

Actual C6, N=6,d=2, leave K3,3, has kappa unnormalized=0 and both signed spectral cubes 27. Petersen line graph N=15,d=4 is regular with tr L_+³=40, tr L_-³=10, tr L³=30. Finite affine control C6 with singleton H, theta=1, tau0=3,m0=1/2: prior required energy 9/5, new 2, actual 12. Irregular atlas29 N=5,d=1: old 880/229, new 295/76, actual 20. These test finite ledgers, not asymptotic constants. Audit source/results SHA256: local trace fcec18fb441697405050f92988b394f6eb22dafd612f317846388d7e46ae234e / ebc42568a65047cc2bcf74d7bfc8e044e1aee94a734fe6f9150843c01cdf9d21; signed cube ed4d7c16f9232913f438c868f8ddfeab6f7a59153f1b06a0e08e5f5e2619fb63 / 12fe515444808c6460fe585e8fb2c62369b7d9ba3077ff207198b37e2f9c4e73. Each audit ran twice byte-identically, local files only as of this note. Signed-cube audit corrected integer division to exact rationals before successful replays. Integral-spectrum graph executions only; not an exhaustive graph census. Three scalar auxiliary modules LocalTraceCapture, LocalCubeCapture, SignedCubeCapture, 20 new declarations total, actual strict compiler receipts recorded separately. No universal nonexistence conclusion, no canonical root proof or publication claim.
