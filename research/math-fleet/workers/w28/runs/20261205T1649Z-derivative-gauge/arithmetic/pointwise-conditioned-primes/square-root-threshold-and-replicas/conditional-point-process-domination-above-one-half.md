# Domination of the entire conditional exponent process down to the square-root threshold

Assume that the ordinary Euler CDF has derivative d in (0,infinity) at one x in (0,1). Put H=log(1/h), t_p=log(p)/H, J=x+hI for a fixed bounded nondegenerate interval, and Q_h=P(.|R in J). The independent Euler bits have mark probability 1/p. Put c=30/43 and fix 1/2<a<c<b<infinity. The earlier pointwise Poisson theorem on (c,infinity) is W28 blob 1c21010ef6c35f3cf1247214bc334372ea70336d.

The laws under Q_h of the marked exponents on K=[a,b] are tight. Each subsequential limit Q is dominated by the Poisson probability Pi of intensity dt/t on K. More precisely let L=(a,c), and on N_L>0 let T be its largest mark. With beta(t)=2t/(2t-1),

    dQ/dPi <= beta(T) on N_L>0,        dQ/dPi <= c/a on N_L=0.                  (1)

These are weak-limit statements for fixed macroscopic exponent bands. For any Borel event G in the high configuration (c,b], every limit satisfies

    Q(N_L=0,G) >= [1-(1/c) integral_a^c beta(t)dt] Pi(G).                        (2)

Consequently, taking b>=1,

    liminf Q_h(no selected p with a<t_p<=1)
         >= max(0, a-(1/2)log[(2c-1)/(2a-1)]).                                  (3)

This is positive for a>0.563985150090682 and exceeds 0.25927 at a=0.6.

## One upper-sieved pivot with the entire remaining configuration

Take a smooth nonnegative pivot test w with compact support in (1/2,1). At fixed base ratio s the allowed pivot primes p satisfy s(1-1/p) in J. For any active base, s>x, P=s/(s-x) has log(P)/H near the test support, and the inverse-prime interval has length (|I|+o(1))hP^2/s, with p=P+O(hP^2). These facts follow from the inverse at x+hu being P/(1-huP/s). Montgomery and Vaughan, The large sieve, Mathematika 20 (1973), 119–134, Theorem 2, gives the modulus-one upper bound 2y/log y for a prime interval of length y>1 (endpoint choices cost O(1)). The logarithm of this length is (2-1/t)log P+O(1) with t=log(P)/H. Because t is in a compact subinterval of (1/2,1), the interval length grows polynomially. Therefore on an active dyad Y<=P<2Y the unrestricted pivot odds sum obeys

    sum_p w(t_p)/(p-1) 1_{s(1-1/p) in J}
       <= h |I| beta(t) w(t)/[(s-x) log P] + o(hY/log Y),                      (4)

uniformly. Each odds weight is (1+o(1))/P and replacing w(log(p)/H) by w(t) costs o(1) in the smooth multiplier. The base probability of an active dyad is O(1/Y) by finite upper density at x. Thus the absolute errors, summed over all active dyads, are o(h).

Let xi_h be the full exponent configuration on K, and let F be any bounded nonnegative continuous function on the finite counting measures there. Inserting an absent p into a base multiplies its probability by 1/(p-1). Hence E[1_J sum_{marked p} w(t_p)F(xi_h-delta_{t_p})] is at most the base expectation of F(xi_h) times the unrestricted sum in (4), for w supported inside K. This inequality follows on conditioning on the exterior bits of the finite pivot band; occupied-prime terms are dropped from the restrictions to make an upper bound.

Use pivot tests in L, with small support enlargements when controlling endpoints. For v=s-x on an active annulus, alpha=log(1/v)/H is arbitrarily close to the pivot exponent range. At spatial scale v, the fixed observed exponents on K are rescaled into [a/alpha,b/alpha]. They stay in a compact subset of (c,infinity) for pivots close to L, because a/c>c follows from c^2<1/2. Thus the earlier pointwise theorem applied at the SAME x with conditioning interval (0,1] gives

    E[F(xi_h) 1_{x<R<=x+v}] = (d E_Pi F+o(1))v,                                (5)

uniformly on the active annuli. To check uniformity pass from any sequence of alpha to a convergent subsequence. The endpoints of the moving rescaled observation band have no limiting Poisson atoms, so the returned configuration converges by the continuous mapping theorem. The intensity dt/t is scale invariant, giving the same limit for every alpha. For F=1 ordinary differentiation alone proves (5) throughout any compact pivot band in (1/2,1).

The function beta(t)w(t)/[v log((x+v)/v)] has derivative O(1/(v^2 H)) on its smooth compact support. Stieltjes integration by parts in (5) and integral dv/(vH)=O(1) replace its decorated base measure by d E_Pi F dv at o(1) cost after dividing (4) by h. With t=log((x+v)/v)/H one has dv/v=-(1+v/x)Hdt. Dividing by mu(J)~h d |I| proves

    limsup E_{Q_h} sum_{marked p} w(t_p) F(xi_h-delta_{t_p})
           <= (integral beta(t)w(t) dt/t) E_Pi F.                               (6)

Using F=1 bounds expected counts on compacts in (1/2,1); join these to the prior Poisson moment bounds on compacts in (c,infinity). This gives tightness on K. Tests on slightly enlarged intervals around any fixed endpoint, including c, give zero probability of limiting atoms at such endpoints. In a weak limit, truncate sums against continuous tests at bounded counts and send the truncation upward, using nonnegativity. The continuous marked-point tests then determine the marked-point/remaining-configuration measure of Q on L times the space of configurations; (6) dominates it by beta(t)dt/t times Pi. Positive product tests suffice by approximation on compact products and exhaustion. The resulting measure assigns zero to an extra occurrence at exactly the selected point. Together with the known upper Poisson law this proves simplicity.

## The largest low mark and spatial collisions

For the ordinary finite Poisson probability its marked-point/remaining-configuration measure is (dt/t) times Pi, by conditioning on its Poisson count and its independent label positions. Apply the preceding domination to a nonnegative test which retains only the largest low mark, then reinserts it into the remaining configuration. Every configuration with N_L>0 is counted once, proving (1) there. On N_L=0 use the high marginal Q(G)=Pi(G) and Pi(G,N_L=0)=(a/c)Pi(G). The marginal statement at c follows by the vanishing boundary estimate and the prior Poisson theorem.

For the ordinary law the largest low mark has defective density (dt/t)exp[-log(c/t)]=dt/c on (a,c), independently of the high configuration. Hence (1) bounds Q(N_L>0,G) by Pi(G)(1/c) integral_a^c beta(t)dt. Subtract from the known high marginal for (2). For G the void on (c,1], Pi(G)=c. Its finite-h probability passes to the limit since its endpoints are null. The antiderivative of beta is t+(1/2)log(2t-1), proving (3). The right side before the positive part is strictly increasing on (1/2,c) and has one zero there.

Two independent Q_h prefixes have no coincident prime in any compact exponent band above 1/2 with probability tending to one. In fact the probability of two cross-sample exponent locations at distance <=eta_h tends to zero for any eta_h tending to zero. In the limit the independent copies are dominated by two independent diffuse Poisson processes, which have no coincidences. Apply a fixed closed-neighborhood bound and send its width to zero, using a slightly enlarged compact to handle edges. This also holds after imposing any further pair event of probability bounded below.

At a=0.6, (3) forces on a quantified positive-probability event the entire required first-power height through 1/h into primes below h^(-0.6). On two independent copies of that event, actual private height must also lie there by the two-mask determinant bound in tree f2937efe9f89da47e99cfbd652ff67f50b25d3fb. The post-gap, small-prime sector and the registered first-derivative problem remain open.

## Relation to earlier W28 work

The scalar void lower bound and the numerical threshold near 0.56398515 follow from `smaller-cutoff-sieve.md` (`ad62a39e4f10652a537abfebeaa8cd34c1b4e52f`). The additional measure inequality here applies to tests on the full high and low configurations. [Full source comparison](https://github.com/tharunekam/math-work/blob/c00e2856beda5d6ebe7f5583553e138840dec122/PRIORITY.md).
