# Exact independent-selector spectrum for every fixed weighted host

For a finite simple host F with positive site masses w summing to one, let A_F(p) denote the largest independent selector mass achievable by *any* graphon with these fibres and common biregular relative density p across each allowed block. Within a fibre one may select a measurable part. At finite rational input the sharp examples below can be implemented by finite equal-weight subdivisions. For a quota q the worst-case sparse selection energy from `Fixed-host-biregular-threshold.md` equals zero exactly when q≤A_F(p).

Write α_f(F,w) for the optimum of the ordinary fractional stable-set relaxation: maximize Σw_i x_i subject to 0≤x_i≤1 and x_i+x_j≤1 for ij∈E. For an independent set S, write R(S)=V(F)∖N[S], deleting both S and its open neighborhood. Then

    A_F(0) = 1,
    A_F(p) = α_f(F,w)                       for 0<p≤1/2,
    A_F(p) = max_{S independent} [w(S)+(1−p)w(R(S))]  for 1/2≤p≤1.

Thus the positive-density independence spectrum is a constant followed by a convex piecewise-linear nonincreasing function. With rational masses and quota every breakpoint of this independence function and every endpoint of the zero-energy interval is rational. The upper end A_F(1) is the true independence mass of the original host.

## Feasibility of a zero selected rectangle

Use relative selected proportions a,b in two neighboring fibres. The exact four-rectangle transport calculation at 40adb9af06c0933f3129a731966eef92c0af7def shows that the least possible selected edge mass in that block is

    L_p(a,b)=max{0,a(b−1+p),b(a−1+p),p(a+b−1)}.

A vector of proportions is realizable with zero selected energy exactly when L_p vanishes on every edge. Each edge can use its own four-rectangle construction on the same selected/unselected fibre partition, so the criteria are simultaneously sufficient. When p>0, they say that the two proportions sum to at most one, and if both are positive each is at most 1−p. The independent sets in the construction are genuine sets, so the argument also supplies the same maximum when fractional selectors are allowed.

## Why all small positive densities give the same optimum

The edge sum condition gives the fractional stable-set upper bound. Take an optimum at an extreme point of that polytope. Its coordinates belong to {0,1/2,1}. To see this, on the strictly fractional coordinates connect the pairs for which the edge sum constraint is tight. An odd cycle in a connected tight component forces every value there to be 1/2. A bipartite component permits a sufficiently small alternating perturbation in either direction, contradicting extremality. Tight edges to integral coordinates cannot touch a strictly fractional one.

When p≤1/2 any two adjacent positive coordinates of this half-integral optimum must both equal 1/2≤1−p. Thus all zero-rectangle criteria hold, proving exact attainment. The formula permits a discontinuity from p=0, where every allowed block is empty.

## Above density one half

Set d=1−p≤1/2. For a feasible selector take S to be the sites with proportion strictly above d. Those sites form an independent set, and all their neighbors must have proportion zero. Every site outside N[S] has proportion at most d. This gives the asserted upper formula. Conversely saturate each site of any independent S, set its neighbors to zero, and give every remaining site proportion d. Adjacent residual sites meet the bound 2d≤1 and the individual cap d, so this assignment is realizable. At equality p=1/2 both formulas consequently give the same answer.

For q above the host's true independence mass but at most α_f, the exact end of the zero interval is therefore

    max_{S independent, w(R(S))>0} [1−(q−w(S))/w(R(S))].

It lies in [1/2,1). If q≤α(F,w) the zero interval extends to p=1. If q>α_f(F,w) only p=0 admits zero energy.

For half quotas, any host with w(S)≤w(N(S)) for every independent S and α(F,w)<1/2 has the exact threshold 1/2. At p=1/2, the displayed residual mass bound is (1+w(S)−w(N(S)))/2≤1/2. The empty set gives 1/2 there, and for p>1/2 every positive residual decreases strictly. This covers equal-weight regular nonbipartite examples with α<1/2, since summing the degrees out of S gives |S|≤|N(S)|.

The threshold need not be 1/2. Give an isolated site weight 1/10 and the five sites of C₅ equal shares of the remaining 9/10. The original independence mass is 23/50. For p≥1/2 the exact independence function is max(1−9p/10,23/50), obtained by saturating the isolated site and optimizing the pentagon. On C₅ an empty S gives residual 1−p, one site gives 1/5+2(1−p)/5≤2/5, and two independent sites give 2/5. Therefore a half remains independent exactly through p=5/9, and the worst possible half energy is positive at every larger density.

The companion exact integer checker enumerates all positive selector patterns on four-site labeled graphs for a rational density grid and verifies the six-site 5/9 example.
