# Triangle-free-edge capacity for approximate strongly regular leaves

Independent verification lane from 30dbca276b0529d42820298ea8928cbdf9d9f16d. The main worker branch has recent concurrent rank-two twin-leakage work; do not modify its checkpoint or acquire a competing lease. This note uses a disjoint SRG-template incidence argument. No canonical root proof or filing.

## Exact graph theorem

Let G be a simple C4-free graph on N vertices, with original minimum and maximum degrees d,D, and leave adjacency L (distinct vertices with no common original neighbor). Write ell_v for leave degree, k=max ell_v, and X=A Hadamard L for original edges in no triangle. Set b_v=deg_X(v), B=sum b_v (ordered triangle-free edge count), T=sum b_v(b_v-1), S=sum ell_v. For integer lambda,mu>=0 let E be the ordered offdiagonal L1 discrepancy between L^2 and the template lambda L + mu(J-I-L). Let M=max(mu-1,0), and set H=sum_(v,u) X_vu (L^2)_vu.

Then
H^2 <= (S-B)(H+M T+F) <= Nk[(k+M(D-1))B+E],
where F is the sum of the nonedge template discrepancies on the ordered pairs of distinct X-neighbors of individual original vertices. Also F<=E and T<=(D-1)B.

Proof. Fix v and put U=N_X(v), R=N_L(v) minus N_G(v). Since every two distinct original neighbors of v share v as original common neighbor, they are nonadjacent in L. In particular U is L-independent, and a common L-neighbor of v and u in U cannot belong to N_G(v). Thus if a_x=|N_L(x) intersect U| for x in R, then sum_x a_x=sum_(u in U)(L^2)_vu. Each ordered distinct pair u,w in U has the L-common-neighbor v, so sum_x a_x(a_x-1) <= sum_(u != w in U)((L^2)_uw-1). The latter is at most M b_v(b_v-1) plus the sum of absolute deviations from mu on those pairs, since U is L-independent. No ordered pair u,w occurs in two such U sets, by original C4-freeness. Hence the total deviations F are bounded by E (in fact only its nonedge part). Across all slots (v,x), x in R, there are S-B slots and total mass H; Cauchy and the pair count give H^2 <= (S-B)(H+M T+F). Finally H<=kB, S<=Nk, T<=(D-1)B. This proof also covers an empty slot set (then H=0).

Let Delta=sum_v ell_v(ell_v-1)-mu[N(N-1)-S], and J0=Delta-lambda S, the exact signed residual sum. The negative part of the discrepancy includes the ordered X-edges and has mass at least lambda B-H, whether or not the latter is positive. Consequently
E >= J0 + 2 lambda B - 2H = Delta - (S-2B)lambda - 2H,
E >= -J0 = -Delta+lambda S.
In particular when S>=2B, multiplying the first by S and the second by S-2B and adding gives
(S-B)E >= B Delta-SH.
When S<=2B, directly E>=Delta-2H. These signed bounds use graph incidence, rather than only the absolute row residual.

## Fixed-offset consequence, regular and irregular

At N=(d+j)^2+floor((d+j)/2)+eta for fixed j>=0, eta in {0,1}, suppose d tends to infinity. Then k<=N-1-d(d-1)=O(d) and D<=(N-1)/(d-1)=d+O(1) by counting distinct two-walk endpoints. Assume limits B/(Nd)->rho>0, S/(Nd)->beta, and sum ell_v(ell_v-1)/(Nd^2)->gamma exist. Necessarily beta>=rho and 0<rho<=1. Let f=gamma-floor(gamma), and define z=1 when beta<=2rho, otherwise z=rho/(beta-rho).

For arbitrary choices of nonnegative integer templates lambda,mu along this sequence,
liminf E/(Nd^2) >= min(1-f, f z).

If the liminf is infinite there is nothing to show. Otherwise restrict to a subsequence with finite limiting e. The signed row identity implies lambda*S+mu[N(N-1)-S] <= sum ell_v(ell_v-1)+E, so lambda/d and mu are bounded; pass to a subsequence with lambda/d->alpha>=0 and mu constant. The exact capacity yields H^2=O(N^2 d^3) and H/(Nd^2)->0. The two signed bounds imply e>=gamma-mu-(beta-2rho)alpha and e>=mu-gamma+beta alpha. If mu>=ceil(gamma) and f>0 then e>=1-f. If mu<=floor(gamma), Delta0=gamma-mu>=f. When beta<=2rho the first gives e>=f. Otherwise combine with weights beta and beta-2rho to cancel alpha: (beta-rho)e>=rho Delta0>=rho f. If f=0 the claimed bound is trivial.

For d-regular G, beta=2j+3/2, gamma=beta^2, f=1/4. In particular
liminf E/(Nd^2) >= (1/4) min(1, rho/(beta-rho)).
Thus any fixed positive proportion of original edges in no triangle forces a quartic, not merely cubic, discrepancy from *every* integral SRG template. At j=0 with triangle-free original graphs the coefficient is 1/4. This is an exclusion of proximity to a template, not of arbitrary graphs.

If E=O(Nd) for regular original graphs, then the signed row identity forces mu bounded and lambda/d bounded below away from zero: every subsequential limit satisfies beta alpha+mu=beta^2 and the fractional part of beta^2 is 1/4. The inequality lambda B<=E+H and the capacity then give alpha0*(B/N) <= C+sqrt(C'(B/N+1)) for positive fixed alpha0,C,C', hence B=O(N). This also holds for irregular sequences with beta>0 and noninteger gamma, by the same argument. Therefore a witness approaching a template at cubic error has bounded average triangle-free original degree, and almost every original edge belongs to a triangle.

## Explicit nearest-square finite bound

If G is d-regular, N=d^2+floor(d/2)+eta, eta in {0,1}, d>=1600, and at least three quarters of its original edges belong to no triangle (B>=3Nd/4), then every integral nonnegative template satisfies E>=Nd^2/8. Indeed suppose the opposite. The regular signed row identity gives mu*d(d-1)<=k(k-1)+E/N< (19/8)d^2, since k<=3d/2. For d>=1600 this forces the nonnegative integer mu<=2. Also k>=3d/2-3/2, so Delta/N=k(k-1)-mu*d(d-1)>=d^2/4-4d (here Delta denotes the full ordered-row expression above). Since S=Nk<=2B, the high-density signed bound gives E>=Delta-2H. The global capacity, B<=Nd, D=d, and M<=1 give H^2< (63/16)N^2 d^3<4N^2 d^3. Hence E/(Nd^2)>=1/4-4/d-4/sqrt(d)>=1/4-1/400-1/10=59/400>1/8, contradiction. The finite threshold is deliberately conservative; it is not an unrestricted graph nonexistence theorem.

## Exact order-4000 candidate refinement

For an exact SRG leave with parameters (N,k,lambda,mu), the local proof with no discrepancies gives lambda^2 b_v <= (k-b_v)[lambda+(mu-1)_+(b_v-1)] whenever b_v>0. In SRG(4000,93,8,2) with original degree 63, b_v is odd and positive since original neighborhoods induce matchings. The bound is 64b <=(93-b)(b+7), equivalent to b^2-22b-651<=0, hence b<=38 and by odd parity b<=37. This improves the trivial upper bound 63 (the unrestricted row moment bound alone gives 43). The candidate remains unresolved.

## Regression and verification status

Exact audit run twice byte-identically: 149 actual C4-free graphs, 108 irregular, 79 triangle-free and 64 with both types of original edge; 5259 templates; 668 strict signed improvements over the absolute row bound; 90 positive H graph controls and 58 positive local pair capacities. Exact scalar checks at 765600 breakpoints for j=0..10 and rho=.01..1.00. The exact positive lambda, B controls are small matching graphs whose leaves are complete, not primitive SRGs; no large near-band extremizer. Audit source and result hashes c4156dbaf1e98d487cdc3201306bb702831175dfd1df450f7fe065156fd5cf31 and 06cc8dd03f631fc51c0ad43ea87a63a9d2877f132e65ce5cfbf7604a1f5840da respectively. Source and result are also Git-archived with blob hashes fee38c39b043c62f7682a69b41003105ccfd399e and 21bb5bb4d937a376b11963042dcf9ea9f3c2175c, independently matched to local execution. Five Lean auxiliary statements kernel accepted in run 48978730088; actual receipt archived at verification/g23/srg-triangle-capacity-receipts.json. Two further finite-slot declarations kernel accepted in run 48979246423, with actual receipt at verification/g23/srg-triangle-slots-receipt.json. Total seven newly kernel-accepted declarations; the finite Cauchy step and local exact capacity are formalized. Initial checker trigger pointed at the wrong branch and was corrected before compilation; no failed Lean compiler run. Graph-level extraction and asymptotics are mathematical, not end-to-end Lean. Preserve W103 rounded cut attribution and existing dependent intake. No novelty claim beyond the internal baseline without wider review.
