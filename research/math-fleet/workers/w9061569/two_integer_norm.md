# Two-integer norm: genuine mixed-sign conjugacy (G26)

Continuation of tilted_stability.md, tilted_joint_gap.md, signed_tilted_hinge.md and signed_integer_gap.md on worker base 1e04bb38c26eba1996c62f2f92a620f617cb0dde. Preserve W103 attribution. Previous graph-to-spectral inequalities are mathematical inputs, not claimed as fully Lean formalized. Root remains open.

Fix j>=0 and eta in {0,1}, and consider growing actual simple C4-free graphs of minimum degree >=d at N=(d+j)^2+floor((d+j)/2)+eta. Write h=sqrt(d), m=floor(h), r=h-m, c=r(1-r). Omit the principal mode and put f_mu=(d-mu^2)^2/d, E1=sum(f_mu-1)_+/N, T_mu=min(1,f_mu). A mixed-sign irreducible factor means a monic irreducible factor of the integral characteristic polynomial with both strictly positive and strictly negative roots. Count its nonprincipal roots with characteristic multiplicities. A one-sign nonlinear factor has degree >=2 and all roots of one strict sign.

Theorems: if limsup E1<=26/125, at least 1/3-o(1) of the whole spectrum belongs to mixed-sign factors; on each adjacency sign the fraction relative to the whole spectrum is >=82/1000-o(1). If limsup E1<=21/100, the unsigned lower fraction is >=233/1000-o(1). These are genuine mixed-sign conjugacy restrictions, uniform in degree sequence, algebraic factor degree and fixed Ramsey offset, for regular or irregular graphs.

## Exact two-integer norm

Reflect a negative one-sign nonlinear factor by X -> -X and make it monic. Its roots a are positive magnitudes and its evaluations at m,m+1 are nonzero integers. Thus sum log((a-m)^2)>=0 and sum log((a-m-1)^2)>=0, counting multiplicities. Put delta=a-h and q=delta^2+c. Weighted square identity
  (1-r)(a-m)^2+r(a-m-1)^2=q
and concavity of log give sum log q>=0 for each factor. Concavity follows directly by applying log z<=z-1 to the two ratios with denominator q and combining weights. All arguments are strictly positive (nonlinear irreducible integer factors have no integer roots).

Sum over the one-sign nonlinear factors with characteristic multiplicities, including the principal factor if it is one-sign nonlinear. After omitting the principal root, the lower bound is -max(0,log q_pr) (zero if the principal root was not counted). This loss is O_j(log d) since max degree <=(N-1)/(d-1)=O_j(d) and lambda<=max degree. No other conjugates of an irrational principal root are omitted.

For a nonprincipal root of magnitude a, let w=delta^2, k=(a+h)/(2h)>=1/2, y=k^2*w+c=f_mu/4+c. If k>=1, log q<=log y. If k<=1, k^2*q<=y, so log q<=log y-2log k<=log y+2(k^(-1)-1)<=log y+4(1-k), by (1-k)(2k-1)>=0. Thus
  log q <= log y + 2|delta|/h.
This handles arbitrary exceptional magnitudes. Since delta^2<=f_mu and the previous graph energy identity gives sum f_mu=O_j(N), Cauchy-Schwarz makes the total error O_j(N/sqrt(d)).

Always log y<=y-1. If f_mu<=theta and (1+theta)/4<=u^2, 0<=u<=1, then y<=u^2 by c<=1/4. Applying log z<=z-1 to sqrt(y) gives
  log y <=2sqrt(y)-2 = y-1-(1-sqrt(y))^2 <= y-1-(1-u)^2.
Let M be the number of nonprincipal one-sign nonlinear roots, L_theta their count with f_mu<=theta, and E_S their unnormalized excess energy. Summing and using f<=1+(f-1)_+ (improved by 1-theta for low roots) gives the exact finite inequality
  E_S >= (3-4c) M + [1-theta+4(1-u)^2] L_theta
         - (8/h)sum_S |delta| -4 max(0,log q_pr).
Also, before replacing f by excess energy, sum_S f_mu >= (4-4c)M-o(N). The finite errors above are o(N) at fixed offset. Both budgets hold without any near-optimal assumption.

## Joint energy charging

Take a subsequence with dist(sqrt(d),Z)->R in [0,1/2]; c->R(1-R). Fix A<1/2, theta=4A^2, H>theta. If R<=A, the nearest integer magnitude has f->4R^2<=theta<H. Every other integer magnitude has f>=4(1-A)^2-o(1), by monotonicity away from sqrt(d). Each integral root in f>=H costs at least C=4(1-A)^2-1 excess energy. The one-sign nonlinear roots cost at least 3-4R(1-R)>=3-4A(1-A)>=C in aggregate. These are disjoint and share ONE total energy budget. Their combined count divided by N is at most E1/C+o(1). Thus mixed-sign high-band mass >=t-e/(1-H)-E1/C, with t=lim tr(T)/N and e an upper bound on normalized tr(T-T^2).

If R>A all integer magnitudes eventually have f>theta. By the norm budget and M>=L_theta, the one-sign nonlinear low count divided by N is at most E1/[3-theta+4(1-u)^2]+o(1). The mixed-sign low-band mass is therefore >=1-t-e/theta-E1/[3-theta+4(1-u)^2]. On either sign, use its clipped trace or deficit trace in place of t or 1-t; charge the whole global energy and defect budgets. Strict split handles R=A in the first case. Every subsequence has a convergent residue subsequence.

For E1<=26/125 previous bounds give 9/20<=t<=6659/12500, |z|=|tr(UT)/N|<=9/250, e<=1125/164836, and mass 1/2 on each sign. Choose A=147/1000, theta=21609/250000, H=9/100, u=21/40. C=477609/250000 and low debit coefficient 59626/15625. The near and far unsigned bounds are respectively 11950710598639/35820856491420 and 1758353552407071/5267467794137500, both >1/3. The weaker sign bound is 865695913380621/10534935588275000>82/1000.

For E1<=21/100 the previous wider theorem gives 41/100<=t<=3567/6250, e<=2125/82418. Choose A=217/1000, theta=47089/250000, H=19/100, u=11/20. C=363089/250000 and low debit coefficient 905411/250000. Near/far counts exceed 233/1000 (approximately .233576 and .234410).

## Verification

Eight finite declarations in regular/TwoIntegerNorm.lean passed run 49201156164 job 151358802242; actual receipt records exact pins, command, allowed axioms and exit zero. Full characteristic polynomial and asymptotic graph transfer remain mathematical. Audit ran twice byte-identically with 95 genuine C4-free graph controls (90 irregular, five with one-sign nonlinear factors) and 256 synthetic polynomials. The synthetic polynomials are not graph realizations. A first audit caught accidental relabeling of a cycle in a layered graph; explicit label-preserving edges fixed the test before successful replays. The root is open, so no canonical prize submission is warranted.
