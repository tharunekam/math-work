# Boundary-gap cubic charge: many separated nonunit boundary edges

w57 generation-5 support, run w57-erdos99-20261205. Written mathematics; no independent review or kernel verification claimed. Inputs: SHARP-BOUNDARY-COLLAR-COUNT.md, SHAPE-DEFICIT-PERIODIC-CORE-ISLANDS.md, PERIODIC-MOTIF-DIAMETER-COMPARISON.md. The new result replaces a total boundary excess obstruction by an obstruction to concentrating that excess in a few long hull gaps. It does not assume E/D is small.

Let A be an original one-separated set with nondegenerate convex hull K, diameter D>=160, perimeter P, b original boundary sites (including collinear sites), and E=P-b. Consecutive boundary lengths l_i>=1 sum to P. Put Delta=pi*D^2/4-area(K), rho_*=2/sqrt(3), kappa=pi/(2*sqrt(3)). Fix eta=1/1000, r=sqrt(1-(1+eta)^2/4), and B={i:l_i>1+eta}. Write s_B=|B|. Use the periodic representative and convex island hypotheses of SHAPE-DEFICIT-PERIODIC-CORE-ISLANDS.md for this fixed erosion K_r: error eps<=1/4, q exceptional sites, period lattice covolume s, shortest-period transverse spacing h, density rho<=rho_*, cell radius c, islands of total area V, perimeter L_U, count m_U, t=r-eps, d=D-2t, s<=d/4. Set theta=1/2, R=R_(1/2) from that note, and

    J=4*kappa*eps*D+q+3*kappa+R+(1/2+rho_*(eps+c))*L_U+m_U.

## 1. New signed per-gap charge

Let m_i count collar sites assigned to side i. By the sharp endpoint-anchored collar lemma, m_i=0 outside B and for i in B, m_i<=2*l_i/(1+eta)-1 (strict if nonzero). Thus

    sum m_i - E <= ((1-eta)/(1+eta))*sum_(i in B) l_i.        (1)

This retains the subtraction of original boundary excess, not just the positive collar count. In particular its right side has no 1/eta factor.

For nonempty K_r, use the area-sensitive periodic island count (C) in SHAPE-DEFICIT-PERIODIC-CORE-ISLANDS.md with actual collar sum. Write X=pi*d^2/4 and Y=(1/2)*(1-4/D)*Delta. Since V<=area(K_r)<=area(K_t)<=X-(1-4/D)*Delta, X-V-Y>=0. Consequently rho*(X-Y)+(rho_*-rho)*V<=rho_*(X-Y). We may also replace rho by rho_* in the positive island perimeter charge. Expand rho_* X=kappa*d^2 with d<=D-sqrt(3)+eta+2eps, using the same shell cancellation as that note, and substitute (1). The resulting inequality, valid for any E, is

    n <= kappa*D^2+2*kappa*eta*D+J
         - (pi*D-P) + sum_(i in B) ((1-eta)/(1+eta))*l_i
         - (rho_*/2)*(1-4/D)*Delta.                         (2)

If K_r is empty, n<=b+sum m_i<=3P<=3*pi*D directly. In the unbounded globally optimal sequence below this case is impossible eventually.

## 2. Cubic charge and capped spectrum

The signed-parabolic isoperimetric argument in PERIODIC-MOTIF-DIAMETER-COMPARISON.md gives Delta>=(11/144)*sum_i l_i^3/D. It applies to the subdivided polygon with all original boundary sites: the argument is by signed area and arc length and never uses strictly increasing side directions. Alternatively subdividing decreases the sum of cubes. For D>=160, rho_*>1 and 1-4/D>=39/40, hence (rho_*/2)*(1-4/D)*(11/144)>1/28. Discard the nonpositive perimeter deficit and the cubic contributions from i outside B. We obtain the finite estimate

    n <= kappa*D^2+2*kappa*eta*D+J
         + sum_(i in B) [l_i-l_i^3/(28*D)].                 (3)

Each summand is <=min(l_i, (9/4)*sqrt(D)); for a direct algebraic proof write x=l_i/sqrt(D)>=0. If x<=9 then x^3-28*x+63=(x-3)^2*(x+6)+(9-x)>=0. If x>=9, x^3>=81*x so the same expression is positive. Thus x-x^3/28<=63/28=9/4. This proves

    n <= kappa*D^2+2*kappa*eta*D+J
         + sum_(i in B) min(l_i,(9/4)*sqrt(D))
      <= kappa*D^2+2*kappa*eta*D+J+(9/4)*sqrt(D)*s_B.        (4)

The signed bound (3) is stronger than (4) for long edges; a gap longer than sqrt(28D) has nonpositive net charge. The capped-spectrum inequality controls the entire observed distribution rather than E alone. Whenever the upper bound is strictly less than kappa D^2+gamma D (gamma=73/10000, D>400000), the inherited disk surplus and continuity provide a strictly smaller-diameter same-cardinality one-separated competitor, normalized to minimum separation one. No transfer of a triangle from a different optimizer is used.

## 3. Consequences of original global optimality

Assume an unbounded sequence of original optimizers satisfies the above fixed-erosion labeling hypotheses, eps=o(1), q+m_U=o(D), H L_U=o(D), two independent period lengths <=H=o(D^(1/4)). Then J=o(D), by the inherited error bound (also c<=H). The earlier disk surplus gives n>=1+kappa D^2+gamma D eventually. Since kappa<1 (pi<22/7 and sqrt(3)>11/7), 2*kappa*eta<2/1000. Therefore

    liminf (sum_(i in B) min(l_i,(9/4)*sqrt(D)))/D
       >= gamma-2*kappa*eta > 53/10000,

    liminf s_B/sqrt(D) >= (4/9)*(gamma-2*kappa*eta)
       > 53/22500 > 1/500.                                 (5)

If all lengths of bad gaps are bounded by a fixed L>=1, instead liminf s_B/D >= (gamma-2*kappa*eta)/L. In particular, merely allowing a few very long gaps cannot save the coherent periodic interior. The original boundary edges form a cycle, so any proper subset of s_B edges has a matching of size >=s_B/2 (each path contributes ceil(length/2)); if the subset is the whole cycle the matching has size floor(s_B/2). Hence under the same hypotheses there are eventually at least sqrt(D)/1000 vertex-disjoint original boundary edges of length >1+1/1000, and a linear number when lengths are uniformly bounded. This is independent of the prior disjoint nonunit near-edge matching: these boundary edges are separated from length one by a fixed positive constant, and for D>8000 lie outside the 8/D near-unit window.

The new finite inequality (3) does not presume triangle-freeness. It is a necessary condition on the original optimizer, conditional only on the periodic core approximation/defect perimeter inputs and the inherited global count. Neither the almost-unit triangle theorem nor the high-denominator near-edge matching establishes those inputs, and even if they did, no contradiction has been derived with the required positive boundary-gap population. The unrestricted exact-unit-triangle root remains open.
