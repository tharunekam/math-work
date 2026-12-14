# Shifted far-neighborhood integer slots and graph mixing (G26)

Scope: Erdős 552(ii), regular or irregular actual C4-free graphs. This extends W103's integer cut and the previous G26 diagonal/zero-slot refinement, not a rediscovery of them. The unrestricted Ramsey target is open.

## Exact local theorem

Use A for adjacency, L for the leave (distinct pairs with no original common neighbor), g_v for original degree, d=min g, r_v=g_v-d, ell_v=degree in L. For each v put
- B=N_A(v) intersect N_L(v), b=|B| (triangle-free original incidences),
- C=N_A(v) minus B (triangle-covered original incidences),
- F=N_L(v) minus N_A(v), f=ell_v-b (vertices at distance at least three or disconnected),
- s=sum_{w in F} r_w, m=N-1-g_v, U=2e_L(F), z=2e_A(F),
- T=2e_L(N_L(v)), h=e_L(C,F).

The original incidence gives the exact identity
  T+2h=U+2z+2 f r_v-2s.                                  (1)
Indeed B is L-independent, so T=U+2e_L(B,F). From A²=J+diag(g-1)-L and commutation with A,
  (AL-LA)_{vw}=(g_v-g_w)(1-A_{vw}).
For w in F the pair vw is nonadjacent and has no original common neighbor. Hence (AL)_{wv}=|N_A(w) intersect F|, while (AL)_{vw}=|N_A(v) intersect N_L(w)|. Sum their difference over w in F to get
  e_L(B,F)+e_L(C,F)=z+f r_v-s.
This proves (1), including f=0 and irregular graphs.

Define x_u=|N_A(u) intersect F|. Then x_u=0 at v and every original neighbor of v; F itself lies in the remaining m slots. On those slots,
  sum x_u=d f+s,
  sum x_u²=f²+(d-1)f+s-U,
  sum_{u in F} x_u=z.
For arbitrary integer k, use (x-k-1)(x-k-2)>=0 on F, and (x-k)(x-k-1)>=0 on the other retained slots. Adding gives exactly
  f²+(2k+1-2kd+2r_v)f -2(k+1)s+k(k+1)m - T-2h
    = sum_{u in F}(x_u-k-1)(x_u-k-2)
      +sum_{u not in {v} union N_A(v) union F}(x_u-k)(x_u-k-1) >=0.  (2)
Thus the exact local cap on T+2h holds with equality iff x_u in {k+1,k+2} on F and {k,k+1} on other retained slots. The extra shift pays the cross term in (1) exactly, without any O(d^(3/2)) bound on induced edges. At k=0,
  T+2h+2s <= f(f+1+2r_v).
This recovers the prior regular triangle-free cap when b=d, r_v=s=h=0, but (2) holds for every graph, every k, and nonconstant b and degrees. Use the minimum of this family and the previous full-leave diagonal cap at finite order; no claim one finite bound always dominates the other.

## Unconditional joint asymptotic cap

Fix j>=0, eta in {0,1}, N=(d+j)^2+floor((d+j)/2)+eta, d->infinity. Write beta=2j+3/2, alpha_d=mean r_v. The row identity
  ell_v+(d-1)r_v+sum_{w in N_A(v)}r_w=N-1-d(d-1)
implies uniform bounded r_v=O_j(1), ell_v=O_j(d). On a subsequence alpha_d->alpha, the previously used centered bound ||Ax||²<=O_j(d)||x||² for x perpendicular to 1 yields
  mean(ell_v/d-(beta-r_v-alpha_d))²=O_j(1/d).
Thus mean ell_v/d -> beta-2alpha, and the same approximation holds in L1 with alpha in place of alpha_d.

Let tau_d=mean(b_v/d)->tau, kappa_d=tr(L³)/(Nd²)->kappa (subsequence), a=frac(beta-alpha), phi(x)=frac(x)(1-frac(x)). Clip b_v/d to t_v in [0,1], changing it by O_j(1/d), and set k=floor(f/d) in (2). Divide by d², omit nonnegative 2h, and use bounded k,r_v, s=O_j(d), m=d²+O_j(d):
  T_v/d² <= f/d-phi(f/d)+O_j(1/d).
Averaging, periodic Lipschitz continuity of phi and the centered approximation give
  kappa <= beta-2alpha - lim mean(t_v+phi(a-t_v)).
For 0<=t<=1 the exact difference from the previous cap is
  [x-phi(a)-t²]-[x-t-phi(a-t)]
  = 2t(a-t)_+ + 2(1-t)(t-a)_+ =: D_a(t) >=0
whenever frac(x)=a. This yields the new pointwise-integrated cap
  kappa + phi(a)+lim mean(t_v²+D_a(t_v)) <= beta-2alpha.  (3)
At a=t either branch agrees. The expression is continuous even if alpha_d approaches an integer residue from either side, because we use the limiting alpha in the L1 approximation.

Let H_a(t)=t²+D_a(t). Its lower convex envelope on [0,1] is
  H_a(t) >= a t+(t-a)_+.
Proof: on t<=a the difference from a t is t(a-t); on t>=a the difference from (a+1)t-a is (t-a)(1-t). Jensen (or just the two affine inequalities and averaging) gives
  kappa+phi(a)+a tau+(tau-a)_+ <= beta-2alpha.          (4)
This improves the previous mean-square debit, since a tau+(tau-a)_+>=tau². For homogeneous triangle-free incidence t_v->tau in mean square, (3) gives the stronger cap using H_a(tau).

At j=0, g_v in {d,d+1} for sufficiently large d; p=alpha in [0,1/2] by the existing high-class leave constraint. Hence a=1/2-p, phi(a)=1/4-p² and
  kappa+a tau+(tau-a)_+ <= 5/4-2p+p².
At p=0,tau=2/5, kappa=107/100 passes the prior joint cap kappa+tau²<=5/4 and the trivial homogeneous complement-clique cap kappa<=(3/2-tau)². It fails (4), which allows at most 21/20. In the homogeneous case (3) permits only 101/100. This is a scalar separation, not a graph realization or an assertion that every earlier test is satisfied.

## Further graph-specific mixing debit

The convex envelope relaxation is itself sometimes strict for actual graphs. Set
  delta=beta-2alpha-phi(a)-kappa-a tau-(tau-a)_+ >=0.
Then
  delta >= G_a(tau), where
  G_a(tau)=max(0,a² tau-tau²)/(2(a+1)), if tau<=a,
           max(0,(1-a)²(1-tau)-(1-tau)²)/(2(2-a)), if tau>=a.   (5)
This is unconditional for actual fixed-offset graph sequences. In particular at regular nearest bands, a=1/2; there is a strictly positive extra debit for tau in (0,1/4) or (3/4,1).

Proof for tau<=a: the case a=0 or tau>=a² is trivial. Put H=H_a and G(t)=H(t)-a t. For t<=a, G=t(a-t); for t>=a, G=(t-a)(2-t). Let Y={v:t_v>=a/2}, y=lim |Y|/N, e=lim mean|t_v-a 1_Y(v)| (choose further subsequence). The pointwise inequalities a|t-a 1_Y|<=2G(t) in all three regions give a e<=2delta; also |tau-a y|<=e.

The original nontriangle-edge graph B_0 (different from the local set B above) is a subgraph of A with normalized degrees t_v+O_j(1/d). Thus sum of B_0 degrees on Y is at most ordered original adjacency within Y plus B_0 degrees on Y^c. Uniform centered adjacency mixing implies ordered A incidences inside Y divided by Nd = y²+o(1) (write the indicator as its mean plus a centered vector). Consequently a y-y²<=e. This step uses original incidence and cannot be obtained from arbitrary scalar profiles alone.
Let z=tau/a in [0,a]. Since 0<=y<=1, |-a+z+y|<=1. Hence
  a(a z-z²) <= a(a y-y²)+|a(z-y)| <= (a+1)e.
Multiplying by a and using a e<=2delta proves a² tau-tau²<=2(a+1)delta.

For tau>=a, apply exactly this argument to 1-t_v, parameter 1-a, mean 1-tau, using the triangle-covered original-edge graph A minus B_0. Its normalized degrees equal 1-t_v+O_j(1/d). The high-branch deficit H_a(t)-((a+1)t-a) equals the low-branch deficit H_{1-a}(1-t)-(1-a)(1-t). This establishes (5) including a=0. At a=tau both branches give zero. No assumption of triangle independence or regularity is needed.

For example regular nearest-band tau=1/8: new extra debit=1/192, so kappa<=19/16-1/192=227/192. The scalar profile kappa=237/200 passes (4) but violates (5). It is not a claimed graph.

## Exact controls and scope

Two independent Python audits, each executed twice with byte-identical output. Rounding: 167 actual C4-free graph executions, 114 irregular; 2208 local ledgers, 15801 exact shifted gaps, 1456 equality cases, 320 positive cross corrections, 4 strict improvements versus the best previous local bound (none on mixed-incidence rows in this sample), 10201 rational envelope checks, 9900 strict debits. Includes 12 small nearest-band executions, some repeats, and cubic expanded-Petersen mixed-triangle controls. Mixing: 48 regular graph executions (overlap rounding controls), 1009 actual subgraph ledgers with exact finite mixing discrepancy, 929 positive-range checks, 131 positive right-hand sides, 91 positive discrepancies; 35260 synthetic exact rational capacity ledgers. Both scalar separation controls are not actual graphs.
Source/result SHA256 (attachments):
- rounding source 46a5ad8d5c00db48b5478cbbb64baa8242fd0fec94a03e2c0c2517d9924b4c7b
- rounding result 975b80a7c39468d4bb180d97cd4c7972d3359f8e22b8dfecfb4798345b85266b
- mixing source 05628033ab901cdc35c442794f6451a1b2637f43efc258e9c0d2092be4c2e558
- mixing result 93de618141797ccbb889bfc8b92b44d9a22b5c72d5904dc7692756bfcf11167c
No claim the local proof extraction or limiting graph theorem is end-to-end Lean formalized; the auxiliary modules check the exact finite-sum ledger, scalar envelopes and mixing capacity algebra. No universal forbidden-order contradiction follows from these upper bounds alone. Original target remains open.
