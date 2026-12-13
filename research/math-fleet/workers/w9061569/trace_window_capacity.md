# Universal cross-class triangle energy gap and unrestricted spectral windows (G26)

This is a partial graph theorem for Erdos552.erdos_552.parts.ii, not the canonical proof. It retains the existing W103 rounded-cut attribution and the previous fixed-offset centered norm and cross-class triangle capacity arguments. The new deduction is a uniform positive difference of two graph traces at EVERY fixed offset, with no spectral family assumption, and its consequences for arbitrary real nonprincipal eigenvalues. The finite arithmetic proof is supported by TraceWindowCapacity.lean.

## Statement

Fix j>=0, eta in {0,1}. Consider any simple C4-free graph of minimum degree at least d, of order
 N=(d+j)^2+floor((d+j)/2)+eta.
Let A be adjacency, Q=J+dI-A^2, alpha=mean(deg-d), rho=tr(A^3)/(Nd), sigma=2j+3/2. Then uniformly as d grows,
 (tr(Q^2)-tr(AQ))/(Nd) >= 1/4-O_j(d^(-1/2)).       (1)
For d-regular original graphs the lower bound improves to sigma-1-o(1).
The finite form below supplies explicit error constants. Neither conclusion assumes a regular leave, a finite number of adjacency eigenvalues, or equal multiplicities.

Remove one principal adjacency eigenvalue. For each remaining eigenvalue mu, counted with multiplicity, write g=d-mu^2 and D(mu)=g^2-mu*g. For any fixed real gamma<1/4, let r_gamma count those with D(mu)>gamma*d. Then
 liminf r_gamma/d >= (1/4-gamma)/sigma^2.          (2)
In particular at gamma=0 the good spectrum consists exactly of the union of two real intervals
 [ (sqrt(4d+1)-1)/2, sqrt(d) ] and
 [ -(sqrt(4d+1)+1)/2, -sqrt(d) ] .
At least (1/(4 sigma^2)-o(1))*d nonprincipal roots lie outside this window, with no integrality or algebraic-factor condition. At the nearest bands the coefficient is 1/9. In d-regular graphs replace 1/4 in (2) by sigma-1.

For any fixed finite list of factors X^2-t_i X+B_i-d, with fixed real traces t_i and offsets B_i, let r count nonprincipal eigenvalues outside the union of their roots.
* If all t_i belong to [-1,0], liminf r/d >= 1/(4 sigma^2).
* More generally if all t_i^2+t_i<=gamma<1/4, the lower bound is (1/4-gamma)/sigma^2. For example [-6/5,1/5] gives 1/(100 sigma^2).
* If all t_i<=-1, liminf r/d >= 1/(2 sigma^2), including at every higher fixed offset.
* For a d-regular graph the first two bullets improve by replacing 1/4 with sigma-1.

These are necessary spectral multiplicity bounds. In particular they do not establish nonexistence of unrestricted Ramsey witnesses.

## 1. Exact graph identities

Put u_i=deg(i)-d, H=Au, S=N+d-d^2, and ell_i equal to the number of distinct vertices with no common original neighbor with i. Let q_i=(A^3)_ii be the incident triangle-edge count (each original edge is in at most one triangle), and b_i=deg(i)-q_i be the incident nontriangle-edge count. Distinct codegrees are at most one, so the ordinary leave L is binary hollow and Q=L+diag(1-u). Thus
 ell_i=S-1-(d-1)u_i-H_i >=0,
 b_i<=ell_i,
 tr(Q^2)=NS-(2d+1)N alpha,
 tr(AQ)=N(d+alpha)-tr(A^3).
The first is the length-two endpoint count; the second holds since each nontriangle original edge is a leave edge. The last two follow by summing the squared entries of Q and the diagonal of AQ. Hence the normalized trace difference is
 S/d-1-2alpha+rho-2alpha/d.                        (3)
In particular even when Q has negative diagonal at higher offsets, this identity is valid.

## 2. Degree bounds and mixing

For a fixed j write U=2j+1, C=(j+1)^2, M=2j+4, K=UM and S=sigma*d+c with |c|<=C. Take d>=4(C+U+sigma+2). The row formula yields u_i< U+1, hence 0<=u_i<=U. The absolute row sum of Q is at most S: for u=0 use ell+1<=S, for u>=1 use ell+u-1<=S-2-(d-2)u. Thus ||Q||_op<=S and for centered z, ||Az||^2<= (d+S)||z||^2 <= Md||z||^2. Define xi=(H-alpha*(d*1+u))/d. Since A1=d*1+u, the mean square of xi is at most M U^2/d <=K^2/d. In particular the mean absolute xi is at most K/sqrt(d).

With epsilon=(C+U)/d<=1/4, the leave row identity and alpha*u>=0 give
 ell_i/d <= sigma-u_i-alpha+epsilon-xi_i,
 u_i+alpha+xi_i <= sigma+epsilon.                 (4)
This also reproves the previous mean bound alpha<=j+1/2+O_j(d^(-1/2)): if delta=alpha-j-1/2-epsilon>0, the fraction p of u>=j+1 is at least (alpha-j)/(j+1)>=1/(2(j+1)). For those vertices xi<=-delta. Thus delta^2<=2(j+1)K^2/d.

## 3. Cross-class triangle gap, with explicit error

If alpha<j, (3), rho>=0 already give gap >=1/2-(C+2U)/d.
Otherwise set x=alpha-j>=0, Hclass={u>=j+1}, p=|Hclass|/N. The fraction of vertices with u>=j+2 is at most 16K^2/d: by (4) their xi<=-1/2+epsilon<=-1/4. Since all u<=U,
 p>=x-16U K^2/d.                                 (5)
At j=0 this bad class is empty, so p=x exactly.

Let rho_H be the sum of q_i on Hclass divided by Nd. The local bound b_i<=ell_i and (4) give
 rho_H >= p*(1/2+x)-epsilon-K/sqrt(d).             (6)
Let Ccross count original edges joining Hclass to its complement, once each. For h=1_H and z=h-p1, the exact expansion is
 Ccross=p(1-p)*1^T A1+(1-2p)z^T A1-z^T Az.
Here ||z||^2=Np(1-p), |z^T A1|=|z^T u|<=NU and |z^T Az|<=sqrt(Md)N/4. Consequently
 Ccross/(Nd)>=p(1-p)-U/d-M/sqrt(d).               (7)

Every cross edge is EITHER a triangle edge charged to its low-class endpoint OR a nontriangle edge charged to its high-class endpoint. The charges are distinct at each endpoint. Thus the exact capacity inequality is
 Ccross/(Nd) <= rho-2rho_H+p*(1+U/d).
Combining (6),(7) proves
 rho >= p*(1+2x-p)-2epsilon-(2K+M)/sqrt(d)-2U/d.

The scalar identity
 p*(1+2x-p)-x*(1+x)=(p-x)*(1+x-p)
is decisive: for p>=x the difference is nonnegative (p<=1); for p<x use (5) and 0<=1+x-p<=1+x<=1+U. It follows that
 rho >= x+x^2 - (2K+M)/sqrt(d)
                -[2(C+U)+2U+16U(1+U)K^2]/d.
Finally (3) equals 1/2-2x+rho+(c-2alpha)/d. Since
 1/2-2x+x+x^2 = 1/4+(x-1/2)^2,
we obtain the exact finite bound
 (tr(Q^2)-tr(AQ))/(Nd) >= 1/4-F_j/sqrt(d)-G_j/d,
 F_j=2K+M, G_j=3C+6U+16U(1+U)K^2.
For j=0, replace G_0 by 9 since (5) has no bad class, and F_0=12. For example the normalized gap is strictly greater than 1/8 for nearest-band d>=10000, since 12/100+9/10000<1/8. These conservative constants are not a universal forbidden-order threshold. For d-regular graphs (3) gives >=sigma-1-C/d immediately.

Equality in the limiting lower bound 1/4 forces x=1/2, p=1/2, rho=3/4. Indeed the errors tend to zero, p>=x, and p*(1+2x-p)>=x+x^2 with equality at x=1/2 only when p=1/2. Since the bad class vanishes and all low u<=j, the degree distribution concentrates equally on u=j and u=j+1. Equation (6) and q_i<=d+U force rho_H->1/2. Equality in the cross capacity forces all but o(Nd) cross edges to be triangle edges, and the low-class triangle count is asymptotically exactly its cross degree. Thus asymptotically no triangle edge is low-low; all cross triangle edges must be in HHL triangles. The high-high edge count is (1/8+o(1))Nd by mixing, exactly the number consumed by HHL triangles, so HHH triangles also have negligible count. This is a necessary equality profile, not a construction or exclusion.

## 4. Spectral transfer

The centered norm above and min-max for A^2 show every nonprincipal eigenvalue mu has mu^2<=(1+sigma+o(1))*d; lambda>=d is uniquely maximal in absolute value for large d. The degree cap gives lambda<=d+U. With e=1/sqrt(N)*1 and E its Perron projector, ||(A-dI)e||<=U implies ||(I-E)e||=O_j(1/d), hence ||J-NE||=O_j(d), rank<=2. Put Q*=dI-A^2+NE. Both Q and Q* have norm O_j(d), and tr(Q^2)-tr((Q*)^2)=O_j(d^2) by expansion and bounded-rank trace estimates. Similarly tr(A(Q-Q*))=O_j(d^2). The principal eigenvalue N+d-lambda^2 of Q* is O_j(d), so its squared and mixed contributions are O_j(d^2). Therefore
 sum_nonprincipal D(mu) = tr(Q^2)-tr(AQ)+O_j(d^2).
Also |g|<= (sigma+o(1))*d and |mu*g|=O_j(d^(3/2)), so each D(mu)<= (sigma^2+o(1))*d^2.
Along a subsequence where r_gamma/d has finite limit R, r_gamma/N->0. The good roots contribute at most gamma*d*(N-1-r_gamma) and the bad roots at most (sigma^2+o(1))*r_gamma*d^2. Divide by Nd and use (1) to get 1/4<=gamma+sigma^2 R, proving (2). If the liminf is infinite nothing is needed. The window at gamma=0 follows by factoring D=g(g-mu); for positive mu it says 0<=g<=mu, for negative mu it says mu<=g<=0. At mu=0 and d>0 D=d^2>0.

For roots of fixed factors, g=B-t*mu and mu^2/d->1 uniformly; D(mu)/d->t^2+t. Replace gamma by gamma+o(1) in the preceding proof. The whole interval [-6/5,1/5] obeys t^2+t<=6/25<1/4. In d-regular graphs use the stronger gap from (3).

For the all-t<=-1 family, suppose r/d remains bounded and pass to limits of alpha,rho, and factor multiplicity fractions (identical factors deduplicated; distinct fixed factors have disjoint roots for large d). The normalized trace tr(AQ)/(Nd)=1-rho+o(1) equals the weighted mean of -t plus o(1), since r=O(d) contributes o(Nd) to the mixed trace. As -t>=1 and rho>=0, rho->0 and all positive mass has t=-1. Section 3 forces alpha_limit<=j: for x>0 its rho bound has strictly positive limit. Hence tr(Q^2)/(Nd)>=3/2-o(1), whereas distinguished roots contribute 1+o(1) in this normalization. The exceptional squared energy is at most (sigma^2+o(1))*r*d^2, giving liminf r/d>=1/(2 sigma^2).

## Verification and limits

The graph algebra, exact cross-edge charge and scalar estimates are audited on actual C4-free graphs plus separate rational scalar profiles. The asymptotic spectral transfer and full graph proof are mathematical, not an end-to-end Lean formalization. No external novelty claim. In particular this does not settle the negative-even trace 0,-2 shifted-square boundary, other mixed trace lists, or the unrestricted root.
