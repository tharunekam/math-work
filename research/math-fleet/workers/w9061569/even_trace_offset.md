# Fixed-offset trace-zero/even-orientation obstruction and refined Perron correction

## Statements
Let j>=0 be a fixed integer, eta in {0,1}, N=(d+j)^2+floor((d+j)/2)+eta, and let G be a simple C4-free graph of minimum degree at least d. All limits below are along growing d. Set sigma=2j+3/2, U=2j+1, M1=sigma*sqrt(1+sigma), M3=sigma^2*sqrt(1+sigma). Count r nonprincipal adjacency eigenvalues with multiplicity outside the specified roots.

1. For ANY fixed finite nonempty list of factors X^2-t_i X+B_i-d (fixed real t_i,B_i), if all t_i>=0 then liminf r/d >= 1/(2 sigma^2); if all t_i>0 then liminf r/d^(3/2) >= min_i(t_i)/M1. In regular graphs the first bound improves to 1/sigma. If min_i |t_i|=m>sqrt(sigma), then liminf r/N>=1-sigma/m^2, for either sign. For the two traces t>0,-T with T>t and tT>sigma, liminf r/d^(3/2)>=(tT-sigma)/((T-t)M1).
2. For two arbitrary fixed factors with t+s nonzero, we obtain below a new degree-class edge-gap necessary condition whenever r=O(sqrt(d)); it accounts exactly at leading order for the irregular Perron correction. For traces 0,-T, T>0, offsets B,C, it is Delta(alpha,v)<=M3 lim r/sqrt(d), where
  tau=sigma-2alpha,
  Delta=T*(sigma-alpha-1+B)-tau^2+(2-B-C-2alpha)*tau/T+(2/T-1)*v,
  alpha and v are limiting mean and variance of degree surplus. This formula is valid at every fixed offset j.
3. For nearest bands j=0, take d=h^2+ell with fixed integer ell>=1, and integer roots h,-h,h-a,-h-a with fixed integer a>=1. Put T=2a, B=ell, C=ell+T^2/4. Then
  liminf r/sqrt(d) >= [min(9(T-2)/8,(7T-4)/8)+(ell-1)(T-3/T)]/M3.
  In particular ell>=1,a>=2, or ell>=2,a>=1, gives a positive growing-rank bound in BOTH regular and irregular graphs. For ell=1,a=1 the gap is 7alpha/2-2alpha^2, so r=o(sqrt(d)) requires alpha->0. For regular graphs at the exact square ell=0, j=0, T>=18, liminf r/sqrt(d)>=[T/8-9/4+3/T]/M3>0.
4. At every fixed j>=0 and ell>=1, if T=2a>=8(j+1), liminf r/sqrt(d)>=(3j^2+(15/2)j+17/4)/M3. This is a sufficient (conservative) shift threshold and is not necessary.

These are spectral-family obstructions, not universal forbidden orders. They extend the preceding nearest-band odd-trace orientation theorem; in particular the trace-zero/negative-even family at shifted squares requires the correction below, not a silent replacement of the Perron vector by the uniform vector.

## 1. Actual graph identities and bounded surplus
Let A adjacency, J all ones, Q=J+dI-A^2, u_i=deg(i)-d, alpha_d=mean u, v_d=mean (u-alpha_d)^2, H=Au, S=N+d-d^2. Off-diagonal entries of Q are 0 or 1 by unique codegrees; diagonal 1-u_i need not be nonnegative at larger j. Counting length-two paths from i gives
  ordinary leave row ell_i=S-1-(d-1)u_i-H_i>=0.
Thus 0<=u_i<=U for sufficiently large d, since (d-1)u_i<=S-1 and (S-1)/(d-1)->sigma with floor sigma=U. Also Q has norm <=S+O_j(1) by the absolute row bound, and on e^perp, e=1/sqrt(N), A^2 has quadratic form <=d+||Q||. In particular ||A(u-alpha_d 1)||^2 <=(d+||Q||) N v_d. Define xi_i=(H_i-alpha_d(d+u_i))/d. Its mean square is O_j(1/d), since v_d bounded. The leave row gives u_i+alpha_d+xi_i<=(S-1+U)/d=sigma+O_j(1/d), using alpha_d*u_i>=0.
Pass to a subsequence of alpha_d. If its limit alpha>j+1/2, the proportion with u_i>=j+1 tends to zero by the mean square estimate and the integer jump. Then alpha<=j, a contradiction. Quantitatively, take tau_d=max(0,(S-1+U)/d-sigma) and delta=alpha_d-j-1/2-tau_d>0. For u_i>=j+1, xi_i<=-delta, and delta^2(u_i-j)<=(j+1)xi_i^2; for u_i<=j the inequality is automatic. Averaging and alpha_d-j>=1/2 gives delta^2<=2(j+1)mean xi_i^2. Hence alpha_d<=j+1/2+O_j(d^(-1/2)).

Exact graph traces (write q_i=(A^3)_ii, rho_d=tr(A^3)/(Nd)):
  (Q^2)_ii=S-(d+1)u_i-H_i+u_i^2,
  tr Q^2=NS-(2d+1)N alpha_d,
  (AQ)_ii=d+u_i-q_i, tr AQ=N(d+alpha_d)-tr A^3>=0,
  tr A^2 Q=N[d+(1-d)alpha_d-mean u^2].
The first identity adds the diagonal square to ell_i; the second sums using sum H_i=sum (d+u_i)u_i; the last uses (A^2)_ij Q_ij=0 off diagonal. These identities hold for every actual graph without requiring consecutive degrees.

## 2. Centered spectral trace ledgers
By min-max for A^2 on e^perp, all nonprincipal eigenvalues mu have |mu|^2<=d+||Q||=(1+sigma+o(1))d and the Perron eigenvalue lambda in [d,d+U] is unique in absolute magnitude for large d. Let E its orthogonal projector, Q*=dI-A^2+NE. Uniform residual ||(A-dI)e||=O_j(1) implies ||J-NE||=O_j(d), rank<=2. The principal eigenvalue of Q* is O_j(d), so the bounded-rank comparison yields
  tr Q^2 = sum_nonprincipal (d-mu^2)^2+O_j(d^2),
  tr AQ = sum_nonprincipal mu(d-mu^2)+O_j(d^2).
Here g=d-mu^2 satisfies |g|<=(sigma+o(1))d, |mu*g|<=(M1+o(1))d^(3/2).
On any fixed trace factor X^2-t X+B-d, g=B-t mu, so uniformly g^2/d->t^2 and mu*g/d->-t. Distinct fixed trace factors have disjoint roots for large d (identical factors may be deduplicated; same-trace distinct offsets have no common root). Thus for r=O(d), the limiting fractions of eigenvalues at the factors sum to one, their average trace <=0 (from tr AQ>=0), and their average squared trace plus exceptional squared mass/(Nd) equals sigma-2alpha>=1/2. If all traces nonnegative, all positive trace fractions must vanish. The exceptional squared mass is <=(sigma^2+o(1))*r/d, proving 1/(2 sigma^2) or 1/sigma in regular graphs. If r/d has unbounded liminf no extra argument is needed. For all strictly positive traces, take r/d^(3/2) bounded and use tr AQ>=0; the exceptional contribution is <=(M1+o(1))*r/d^(3/2), proving the stated stronger coefficient. If all absolute traces >=m, their squared contribution is >=(m^2+o(1))(N-1-r)d, yielding the proportion bound. For traces t,-T with T>t, a limiting negative-sector fraction p obeys t^2+(T^2-t^2)p<=sigma, so the mean trace t-(t+T)p>=(tT-sigma)/(T-t). The same tr AQ argument proves the mirror bound.

## 3. Exact Perron correction, including nonvanishing surplus variance
The O(d^3) error from a crude rank bound for tr(AQ^2) is not small enough when alpha or v stays positive. Instead write w_mu=|<e,v_mu>|^2 for an orthonormal nonprincipal basis, delta=lambda-(d+alpha_d)=sum w_mu(lambda-mu). The exact variance identity is
  v_d=sum w_mu(lambda-mu)^2-delta^2.
All gaps lambda-mu=(1+O_j(d^(-1/2)))d, sum w_mu=O_j(d^(-2)), delta=O_j(1/d), hence d*delta=v_d+o(1). In particular lambda=d+alpha_d+O_j(1/d) and q0=N+d-lambda^2 satisfies q0/d->tau=sigma-2alpha.
Put M=dI-A^2. Since Q=M+J, Q*=M+NE, cyclicity and J^2=NJ yield EXACTLY
  tr(AQ^2)-tr(A(Q*)^2)
   =2N*(<e,AMe>-lambda*(d-lambda^2))+N^2*(d+alpha_d-lambda)
   =N sum w_mu (lambda-mu)*[2(lambda^2+lambda*mu+mu^2-d)-N].
The square bracket divided by d^2 tends uniformly to 1. Dividing by Nd shows this difference tends to v. Further,
  tr(A^2(Q-Q*))=N*(<e,A^2e>-lambda^2)=O_j(N),
  tr(A(Q-Q*))=-N delta=O_j(N/d).
Consequently the edge-polynomial trace centered by the Perron projector has an ADDED v at the Nd scale. No eigenvector delocalization assumption or regularity assumption is needed.

## 4. General two-factor local and edge constraints
Let k=t+s !=0, L=-(B+C+ts), m=-(t C+s B), gamma=ts*d+BC, P(X)=(X^2-tX+B-d)(X^2-sX+C-d). Exactly
  P(X)=g^2+kXg+L g+m X+gamma.
The symmetric matrix K=Q^2+(k/2)(AQ+QA)+L Q+m A+gamma I differs from P(A) by rank <=3 (range in span{1,M1,A1}); so rank<=r+4, norm O_j,t,s,B,C(d^2). For a sequence with r=O(sqrt(d)), its diagonal has mean absolute size o(d), by the symmetric nuclear norm bound. Let b_i=(d+u_i-q_i)/d (fraction of incident nontriangle edges relative to d), 0<=b_i<=1+O_j(1/d) because C4-free neighborhoods are matchings. The exact diagonal above implies
  sigma-u_i-alpha+k*b_i+ts ->0 in mean absolute error.
Passing to a limiting distribution of u in {0,...,U}, every class of positive mass has b_i tending in conditional mean absolute error to b_u=(u+alpha-sigma-ts)/k in [0,1]. Also b_u<=sigma-u-alpha, since (AQ)_ii counts nontriangle neighbors (a subset of ordinary leave neighbors), whose number is at most ell_i. Write bbar=mean b_u, w=mean u b_u.

For distinct i,j, all summands of (Q^2)_ij other than i,j are nonnegative EVEN if Q diagonal is negative. Retain i,j to obtain
  (Q^2)_ij >=(2-u_i-u_j)Q_ij.
Multiply by A_ij and sum: tr(AQ^2)>=2 tr(AQ)-2 sum_i u_i(d+u_i-q_i). Define S'=Q^2+kAQ+LQ+mA. The exact tr A^2Q and tr A^2 identities give
  liminf tr(AS')/(Nd)>=(2+L)bbar-2w+k(1-alpha)+m.
Replace Q by Q*; section 3 shows an added v in the trace, while the principal contribution tends to tau^2+k tau. Adding gamma I does not alter tr(AS') since tr A=0; the commuting trace on every distinguished root then vanishes EXACTLY, and the exceptional terms mu P(mu) are bounded above by (M3+o(1))d^(5/2). Hence with R=lim r/sqrt(d),
  (2+L)bbar-2w+k(1-alpha)+m - (tau^2+k tau+v) <= M3 R.
This holds along each convergent subsequence with R finite. All discarded summands and centering errors were accounted for; the bound does not rely on positivity of Q's diagonal.

## 5. Shifted-square negative even orientations
For t=0,s=-T, T>0, we have b_u=(sigma-u-alpha)/T, bbar=tau/T, w=(alpha*tau-v)/T. Substitution into section 4 gives exactly the claimed Delta. For d=h^2+ell, T=2a, B=ell,C=ell+T^2/4, the roots are precisely h,-h,h-a,-h-a. The gap simplifies to
  Delta=T*(3sigma/4-alpha/2-1+ell)-tau^2+(2-2ell-2alpha)*tau/T+(2/T-1)v.
At nearest j=0, u in {0,1} so v=alpha(1-alpha), alpha in [0,1/2]. At ell=1 its value equals
  (1-2alpha)*9(T-2)/8+2alpha*(7T-4)/8+(3-2/T)*alpha*(1/2-alpha).
For T>=2 this is >=min(9(T-2)/8,(7T-4)/8). Increasing ell adds (ell-1)(T-2tau/T)>=(ell-1)(T-3/T), nonnegative. At T=2,ell=1 the exact gap is 7alpha/2-2alpha^2. For regular j=0,ell=0, alpha=v=0, Delta=T/8-9/4+3/T, positive for T>=18. All formulas also apply to fixed real offsets (no integrality was needed in the graph identities).

For general j and T>=8(j+1), the coefficient of ell-1 is T-2tau/T>=0 (tau<=sigma). It suffices to take ell=1. Use alpha<=j+1/2, tau<=sigma, v<=U^2/4 (variance of a variable in [0,U]), and 2alpha*tau/T<=(2j+1)/4. Then
  Delta>=8(j+1)(j+7/8)-sigma^2-U^2/4-(2j+1)/4
       =3j^2+(15/2)j+17/4.
Every asserted liminf follows by taking a subsequence realizing a finite liminf and further convergent degree moments; an infinite liminf needs no proof. These conditions are necessary for actual C4-free graphs and do not construct them.

## Verification boundary
The full spectral graph theorem and asymptotic estimates are mathematical; EvenTraceOffset.lean contains finite scalar supporting declarations only. Exact computational tests include general (possibly negative diagonal) closed-leave identities, local row and trace bounds, centered graph ledgers, actual small graphs and independent rational algebra. No proof of unrestricted forbidden orders, no claim of external novelty, no canonical prize submission. The cases ell=0 with small negative even shifts, arbitrary offsets of either sign, same-trace negative sectors and unrestricted spectra remain open in this note.
