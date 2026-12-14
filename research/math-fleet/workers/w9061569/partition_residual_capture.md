# G27 additive low-rank residual capture, with leave partition application

Status: auxiliary mathematical theorem for actual C4-free graphs; not a proof of Erdos552.erdos_552.parts.ii. Continues local_signed_cube_capture.md. Preserve W103's rounded cuts and earlier G27 weighted trace results; no novelty claim for the general spectral projector or Cauchy-Schwarz facts.

## Finite additive capture

Let M be any real symmetric matrix with spectrum in [-c,s], s,c>0. Define spectral functions
  f(x)=x_+/s+x_-/c in [0,1],
  C=M^2 f(M)=M_+^3/s+M_-^3/c,
  V=M^2-C >=0, R=V^(1/2).
For any orthogonal projector E of rank k let
  J(E)=tr C+tr(E V)=tr(E M^2)+tr((I-E) C).
This is at least both tr C and tr(E M^2), and is no greater than tr M^2. It retains the cube debit on the orthogonal complement of the captured subspace rather than adding the two potentially overlapping debits.

Let Q be the spectral projector of M onto |x|>e (e>=0) and eps=max(e/s,e/c). Then
  tr(M^2 Q) >= J(E)-eps tr M^2-e^2 k.                 (1)
In an orthonormal eigenbasis u_i of M put a_i=x_i^2, p_i=<u_i,E u_i>, q_i=1_{|x_i|>e}. Then 0<=p_i<=1 and sum p_i=k. For q_i=1,
  a_i f(x_i)+a_i(1-f(x_i))p_i<=a_i.
For q_i=0 this is <=eps a_i+e^2 p_i. Summation proves (1). Equivalently, split the two positive operators C and V at Q. The accompanying Lean statements verify the scalar fraction and additive finite-sum inequalities, not the spectral theorem or graph extraction.

The bound localizes without assuming E commutes with a degree-class projection P. For ANY orthogonal projection P, and rho>0,
  tr(P M^2 Q) >= tr(P C)-eps tr(P M^2)
                + ||P R E||_F^2/(1+rho)-e^2 k/rho.   (2)
Indeed C(I-Q)<=eps M^2. Since R commutes with Q, tr(P V Q)=||P R Q||_F^2 and ||P R(I-Q)E||_F<=e sqrt(k). Decompose P R E into its Q and I-Q contributions and use ||X+Y||_F^2 <= (1+rho)||X||_F^2+(1+1/rho)||Y||_F^2. The Q contribution is at most ||P R Q||_F. The stronger square-root version is mathematical. For exact rational local controls one may use R0=M(I-f(M)) instead: R0^2<=V, ||R0(I-Q)||op<=e, so the same proof works with R0. Do not identify these two local debits.

## Transfer to actual minimum-degree graphs

Use the setup of local_signed_cube_capture.md: N=(d+j)^2+floor((d+j)/2)+eta, fixed j>=0, eta=0,1, d->infty, beta=2j+3/2, alpha=lim mean(g-d), K=beta-2alpha, t=b/d, tau=lim mean(t), b counts triangle-free original edges, L is the zero-common-neighbor leave. Write U=sign(A), P1 principal projection. For a common original degree d+r class H, put s_ref=d+r-1, P=diag(1_H), z=lim |H|/N, a=beta-r-alpha, m=lim mean(1_H t). M=(s_ref I-A^2)(I-P1), T=-U M/sqrt(d). Inherited estimates:
  tr M^2/(Nd)<=K+o(1), tr(P M^2)/(Nd)<=za+o(1),
  ||L-M||_F=O_j(d), ||L||_F+||M||_F=O_j(sqrt(Nd)),
  spec(M) in [-c0,s0], s0=d+O_j(1), c0=beta*d+O_j(1).
Use C and R as above with s0,c0. All limits stated along subsequences; statistics bounded and one can take convergent subsequences. The prior trace limits against every bounded diagonal label D are tr(DT)/N=-mean(D_vv t_v)+o(1); the diagonal-label symmetrization gives the lower residual energy tau^2+2 Var(t). The prior two-projection resolvent bound is denoted mathcal R_theta(z), and
  D_theta,k0=(1+k0/theta)^2 mathcal R_theta(z)-2k0/theta-(k0/theta)^2+2 k0^2 z/theta.
Here k0 is a real trace multiplier, not the rank k.

Let E=E_d be an arbitrary sequence of orthogonal projections of rank k=o(N). There is no restriction that its vectors be eigenvectors, supported on a common original degree class, or have nonnegative entries. Choose e=sqrt(d)*min(d^(1/4),(N/max(1,k))^(1/4)). Then e/sqrt(d)->infty, e/d->0 and e^2 k/(Nd)->0. Thus rank Q<=tr M^2/e^2=o(N), eps=o(1). For (2), choose rho>0 tending to zero slowly enough that e^2 k/(rho Nd)->0. The normalized errors in (1) and (2) vanish.

Set chi=lim tr C/(Nd)=kappa+(1+1/beta)nu, where kappa=lim tr L^3/(Nd^2), nu=lim tr L_-^3/(Nd^2). Put
  Xi=lim J(E)/(Nd),
  Xi_H=lim [tr(P C)+||P R E||_F^2]/(Nd).
Then (1),(2) debit the SAME spectral projector Q globally and locally; no unsupported independent choice of deleted eigenvalues. In particular Xi<=K, Xi_H<=za. Replacing T by T(I-Q) leaves all normalized bounded-diagonal trace limits unchanged by |tr(DTQ)|<=||D||op sqrt(rank Q tr T^2)=o(N). Consequently the exact preceding G27 trace argument strengthens to
  Xi+tau^2+2 Var(t)<=K,                              (3)
  (tau-2 k0 m)^2 <= [K-Xi+2theta(za-Xi_H)] D_theta,k0 (4)
for all fixed theta>0 and real k0. For (4), first fix the finite theta,k0 and then pass to the limit. Xi_H is the local square-root version, and its replacement by the smaller R0 debit is valid too. Taking E=0 gives the preceding signed-cube theorem. This argument does NOT double-count raw and cube energy.

## Observable leave partition formulation

Globally one can remove reference to M: define C_L=L_+^3/d+L_-^3/(beta*d). Then
  Xi=lim [tr(E L^2)+tr((I-E) C_L)]/(Nd).             (5)
Indeed the trace-norm difference between M^2 and L^2 is bounded by ||M-L||_F(||M||_F+||L||_F)=o(Nd); the weighted cube approximation in local_signed_cube_capture.md applies against any operator-norm <=1 weight, including I-E, and replacing s0,c0 with d,beta*d has o(Nd) cost. No assertion C_L<=L^2 is needed at finite d (principal outliers). Its normalized captured contribution converges to that of C. Thus Xi>=max(chi,lim tr(E L^2)/(Nd)).

For a vertex partition Pi into k=o(N) nonempty cells, take E projecting onto their normalized indicators. Let ell(v,S)=|N_L(v) intersect S|. Exact identities, valid for every actual graph:
  tr(E L^2)=sum_{S in Pi} (1/|S|) sum_v ell(v,S)^2,
  I(Pi):=tr L^2-tr(E L^2)=sum_{v,S} ell(v,S)(1-ell(v,S)/|S|).
Each term of I(Pi) is nonnegative. Since tr L^2/(Nd)->K by the actual row/degree budget, (3),(5) imply
  lim I(Pi)/(Nd) >= tau^2+2 Var(t) + lim tr((I-E) C_L)/(Nd).
In particular the cube energy not explained by the partition and the triangle-free incidence simultaneously require positive within-cell heterogeneity. This is a statement about actual leave neighborhoods and arbitrary sublinear numbers of cells; cells need not be connected components, balanced, or a class template. It is not an assumption of equitable partitioning.

At nearest-band mean saturation (j=0, p=lim fraction of d+1 vertices=1/2), take H the high class. Here z=1/2,a=0,K=1/2,m=0, and necessarily Xi_H=0. In (4) take k0=0 then theta->infty as in prior G27; mathcal R_theta(1/2)->1/6. Hence
  Xi+6 tau^2<=1/2,
  lim I(Pi)/(Nd) >= 6 tau^2 + lim tr((I-E) C_L)/(Nd).  (6)
For example tau>=1/5 forces Xi<=13/50, and even discarding the unrepresented cube energy, at least 12/25 of total leave squared mass must remain outside the projection. Thus no sublinear cell partition can explain more than 13/25 of the leave squared mass at tau>=1/5. This excludes a structural class of hypothetical witnesses, not unrestricted forbidden orders. Low-incidence witnesses can still evade (6). The old elementary cap tau<=1/4 remains in force and is not counted as new.

A scalar same-profile separation from BOTH previous single-debit tests: tau=1/5, chi=3/20, raw captured normalized energy=1/5, captured cube=1/20. Each separate debit with 6tau^2 passes 1/2, but the additive Xi=3/10 gives Xi+6tau^2=27/50>1/2. These are abstract statistics, not a graph realization or a claim that all historic constraints hold.

## Actual graph controls and audit

In actual connected irregular atlas-79 (N=6,d=1), using M with reference s_ref=0, true spectral endpoints bounded by s=1,c=4, partition {0,1},{2,3},{4,5}, the exact cube debit is 33/2, raw projected energy 31/3, additive 69/4, total 18. Thus the finite combined debit strictly improves both alone. (The selected small graph is outside the asymptotic Ramsey scale.) Exact graph audit: 137 C4-free min-degree>=1 graphs (109 irregular); 821 partition ledgers, 151 zero impurity; 12 connected integral-spectrum controls (5 irregular), 52 spectral partition ledgers, 10 strict improvements over both individual debits, 260 global cutoff ledgers and 1560 local rational surrogate checks. Nonintegral graph spectra not included in spectral counts; 2610 additional exact rational scalar checks. Two executions byte-identical. Local attached audit SHA256 c50cd82eb85cb05a7e8405ea0807b530b05f28514af0bbbd18a0389ab1a2eaa2; results bb7e8bfb5a77e6d175c34033ffb97c80f9f67e4dc9b42e0c541ef8b8ab68d1a2. Supporting Lean scalar module PartitionResidualCapture.lean checked separately. No proof of the canonical root, no universal positive tau lower bound, no assertion of comprehensive external novelty.
