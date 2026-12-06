# Uniform sampling by projective digit charts and simultaneous host transference

Let h≥2, C=h²−h+1, and let S have asymptotic density one in the positive integers. The simultaneous prescribed peak and lower growth theorem of PrescribedGrowthAndPeak.md holds **inside S**, with global maximality and any disjoint finite set forbidden as in MaximalDensityOneProjectiveExtension.md. In particular every finite B_h prefix F⊂S admits a globally maximal extension A⊂S with upper limit c, lower critical limit zero, and exact lower logarithmic growth exponent γ, for any 0<c≤C^(−1/h) and 0<γ≤1/C. The lower bound A(X)≫X^γ persists except for the same logarithmic loss at the joint endpoint.

## Exact finite sampling variance

Let K be the field with Q=q^h elements. Fix a generator of K^* to define full logarithms, and the high/low digit map of AllOrderProjectiveRadixExtension.md. Choose v uniformly in K and u independently uniformly in K^*. Consider the affine K-line sample
```
Y_a=v+u a,  a∈F_q.
```
For any fixed distinct a,b∈F_q, the map (v,u)↦(Y_a,Y_b) is a bijection onto ordered distinct pairs in K: take u=(Y_b−Y_a)/(b−a), v=Y_a−ua. Consequently, for any chosen W⊂K and N_W the number of Y_a in W, the indicators have the same two-point statistics as uniform sampling without replacement. With t=|W|/Q,
```
E N_W=q t,
Var N_W=q t(1−t)(Q−q)/(Q−1) ≤ E N_W.
```
These equations hold before any conditioning. With probability 1−O_h(q^(−h/2)), θ=v/u has degree h over F_q: each proper subfield has ≤q^(h/2) elements. On this event none of the Y_a are zero, and Y_a=u(θ+a). The full logarithms form a translated Bose B_h chart and their projective residues have the required equal-count uniqueness through h−1. For the full comparison one cancels u^h before comparing monic polynomials of degree h at θ. In the projective comparisons one cancels equal powers of u and a scalar. A good θ need only generate the extension as a field; the fixed logarithm generator may be a different field element.

Thus every finite physical filter or family of filters on (p,l), with arbitrary dependencies among those filters, can use the exact variance bound one filter at a time and a union bound. No character-sum estimate is necessary. This also gives a direct alternate proof of macroscopic equidistribution.

## Surviving density-one host vertices at every height

Apply the stage parameters E,n,q,B,L=BR and delay D in PrescribedGrowthAndPeak.md; D is a multiple of B, D=o(L), D/B→∞, and qD/L is at least a fixed multiple of n. Each nonzero field element corresponds bijectively to one digit pair (p,l), 0≤p<R, 0≤l≤q−2, and hence to a possible physical site D+Bp+T+l. Restrict W(H) to those potential sites in S∩(D,D+H] with any fixed forbidden sites omitted. For every D≤H≤L,
```
|W(H)| = (q−1) H/B + O(q) − o(H) = (1+o(1))(q−1) H/B
```
uniformly. Indeed, full low bands contribute q−1 sites each with error from at most two incomplete bands. The number of missed host sites is at most |[1,D+H] minus S|=o(H), uniformly since H≥D→∞. Here B/q is bounded and D/B→∞. Thus E N_W(H)=(1+o(1)) qH/L, since Q−1=(q−1)R.

Use the dyadic lengths H=2^j D≤L. Chebyshev's inequality gives probability O(L/(q H)) that a count falls below half its mean. The sum over j is O(L/(qD))=O(1/n). Therefore a single good field line simultaneously gives N_W(H)≫qH/L for every D≤H≤L, by monotonicity and the neighboring dyadic length. In addition, choose a macro grid of j/m, 0≤j≤m, on [0,L], where m grows sufficiently slowly with q. The same variance estimates (or Chebyshev with absolute tolerance o(q)) give N_W(tL)=q(t+o(1)) uniformly in 0≤t≤1. For example m=floor(q^(1/8)), tolerance q^(3/4) at grid points, and then monotone interpolation work. The expectation discrepancy is uniform o(q): the band rounding is O(q/Q) after normalization by q, and dropping every globally missing host site through D+L costs o(L)/Q=o(1). A union bound with the bad-degree event leaves positive probability.

Keep just these good host vertices and use deterministic rank thinning with the same fraction ρ as in PrescribedGrowthAndPeak.md. Every prefix retains ρ times its previous count up to one. The dyadic lower counts replace that note's cycle-minimum rotation, the uniform macro distribution gives its same upper bound, and the deterministic small-height upper bound still follows from projective B_(h−1). At the imposed bottleneck D the surviving new count is zero. All endpoint and power estimates therefore persist. The two-vertex maximality gadget lies in S by its elementary density-one argument and changes the old count and the old height by the previously proved amounts.

## Finite phase profiles at the same critical endpoint

There is a second consequence independent of the power refinement. For any finite modulus k, the full physical rectangle at scale L=BR has normalized macroscopic distribution dt times the uniform law on Z/k. Each complete low interval has q−1 consecutive possible sites and every fixed residue occurs (q−1)/k+O(1) times. Removing the complement of a density-one host changes total normalized mass by o(1). Apply the same sampling variance to finitely many rational interval/residue bins and diagonalize. The resulting candidate rows, normalized by L^(−1/h), converge on [0,1]×the profinite integers to C^(−1/h) dt times Haar measure when q/M→∞.

Take any Borel measure ν dominated by this product measure. On a finite partition into intervals and residue classes keep the desired number of sites in each bin up to rounding. When a target bin is saturated, any shortage is o(q), by the candidate convergence. Refining partitions gives arbitrarily close approximations. The compact weak topology on measures dominated by the product is separable (use continuous interval and cylinder tests). Schedule a countable dense family of profiles, each revisited at increasingly fine resolution. Consequently there exists **one** globally maximal B_h extension inside every prescribed density-one host, containing the initial prefix, whose subsequential phase-tagged counting measures include all ν≤C^(−1/h) dt⊗Haar, with limsup C^(−1/h) and liminf zero. Include the unthinned uniform profile among the stages. All other stage subsets satisfy the same upper local density bounds; take q sufficiently large after each stage so previous mass is negligible at fresh heights. On profile stages no additional uniform lower power is asserted by this last paragraph. At h=3 the common product density is 7^(−1/3), increasing the quantitative range in UniversalB3SubsequenceProfiles.md.