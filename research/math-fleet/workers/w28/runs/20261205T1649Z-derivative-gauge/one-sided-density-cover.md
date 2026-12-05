# Separate left and right density bounds

For each sign, let E_side consist of the interior points x where μ([x,x+h])/h on the right, or μ([x−h,x])/h on the left, has positive lower limit and finite upper limit. Each of these two sets admits the covering and complexity bounds of the [effective density theorem](effective-density-cover.md):

    E_side = union of E_side,n,     N(E_side,n,h) ≪_n 1/[h log(1/h)],
    C(b_k(x) | k) ≤ k − log₂ k + O_x(1)    for every large k and x in E_side.

In particular, at any x for which the complexity excess C(b_k(x)|k)−k+log₂ k is unbounded, each side separately has zero lower density or infinite upper density. No behavior on the opposite side is assumed. This excludes a positive finite one-sided derivative at those individual points.

## The right side

Fix a finite upper right density. If r_d=φ(d)/d>x, set δ=r_d−x. At Y=max(d,ceil(4/δ)), prescribe exactly the squarefree pattern d among primes through Y. Its mass is M(Y)/φ(d). The remaining mean loss is ≤1/Y, so at least half the mass lies in [r_d−δ/2,r_d]⊂[x,x+δ]. If δ is small compared with 1/d, then log Y≪log(4/δ) and the upper right bound gives δ log(4/δ)≫_x1/d. Inverting this increasing function near zero gives δ≫_x1/[d log(2d)]. Larger δ already meets the claimed separation. This argument allows equality r_d=x and imposes no separation on r_d<x.

If the lower right density exceeds ℓ>0 and the upper right density is at most U at small scales (choose looser bounds if necessary), take an integer B with ℓ B>2U+1. Then μ([x+2h,x+Bh])≥(ℓ B−2U)h. The finite prefix through primes below ceil(h^(−3)) overshoots the final product by at most h except on a set of probability O(h²). Thus it supplies comparable mass in [x+2h,x+(B+1)h]. Classes may use integer parameters including B.

For each binary cell I of width h=2^(−k), retain the two tests in the effective-density paper with these changes. Demand a common witness u in the cell satisfying, at every squarefree d≤ceil(h^(−1/2)), either r_d≤u or r_d−u≥1/[n d ceil(log₂(2d))]. Demand prefix mass ≥h/n in [sup I+h,sup I+(B+1)h]. A true centre supplies both tests. Every counted atom R satisfies R>u, so every preceding r_d≥R also exceeds u. This is exactly the sign on which the stopping argument needs separation. The spatial tolerance is O_B(h); the intervals used to count mass have overlap O_B(1). The arguments for the covering and for computability of the list apply as before, including when the centre is an attained ratio.

## The left side

Finite upper left density implies a two-sided separation with at most a second logarithm:

    |r_d−x| ≫_x 1/[d log²(2d)]    (all squarefree d).

If r_d=x, a fixed-d cylinder of mass ≫_d 1/log Y within 2/Y below r_d makes the upper left density infinite. If r_d<x, a cylinder at Y=max(d,ceil(4/|r_d−x|)) puts comparable mass within |r_d−x| below r_d and gives separation with one logarithm, by the same scalar inversion as on the right.

It remains to move the mass of a cylinder whose centre lies on the other side. Write δ=r_d−x>0. It suffices to treat small δ≤x/(8d). Let p range over the primes in [r_d/(3δ),r_d/(2δ)]. Then p>d, and r_(dp)=r_d−r_d/p lies in [x−2δ,x−δ]. Take Y=ceil(8/δ), so d,p≤Y. The events prescribing exactly the prime factors of dp through Y are disjoint for distinct p; each has probability M(Y)/[φ(d)(p−1)]. On each event the independent remaining loss is at most δ except with probability ≤1/(Yδ)≤1/8. The interval [x−3δ,x] therefore has mass at least

    (1/2) M(Y)/φ(d) · sum over these p of 1/(p−1)
       ≫_x 1/[d log²(4/δ)].

Indeed the ratio of the prime interval's endpoints is 3/2, with the smaller at least x/(3δ) and the larger at most 1/(2δ). The ordinary prime number theorem for a fixed relative interval gives the reciprocal bound ≫_x1/log(4/δ), and Mertens' product theorem supplies the other logarithm. The upper left density now gives δ log²(4/δ)≫_x1/d. For completeness, u↦u log^j(4/u) increases near zero for each j=1,2. At u=η/[d log^j(2d)] its value is at most C_j η/d for all sufficiently large d for fixed η. Taking η small and absorbing finitely many d proves the claimed separation.

The proof with the last crowded prime bin applies to separation with log²(2d). The bound on the next selected prime becomes p≤C_x d log³(2d). The [uniform prefix theorem](dense-prefix-stopping.md) allows this exponent. Positive lower left density supplies prefix mass in an O(h) neighborhood using the same Y=ceil(h^(−3)) overshoot bound. The previous rational cell tests now use the square of the logarithmic ceiling. This proves each assertion for the left side.

The left and right arguments exploit the direction in which the Euler product moves when a prime is selected. Their conclusions concern the individual side for which the hypotheses are assumed. They leave the derivative question at a general point open.
