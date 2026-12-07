# A pointwise conditional Poisson law for all prime exponents above 30/43

Let R=product_p(1-1/p)^{B_p} have the ordinary totient law mu, with independent Bernoulli bits of means 1/p. Assume its CDF is differentiable at x in (0,1) with finite d>0. Fix a bounded nondegenerate interval I, put H=log(1/h), t_p=log(p)/H, E_h={R in x+hI}, and Q_h=P(.|E_h). Restricted to the open set (30/43,infinity), the point measure sum B_p delta_{t_p} under Q_h converges vaguely in distribution to the Poisson point process of intensity dt/t. Every fixed joint factorial moment on compact exponent intervals converges. In particular for 30/43<a<b<infinity,

    Q_h(no selected p with a<t_p<b) -> a/b.

The derivative is at one fixed point; the set of centers is never averaged. The proof uses Guth–Maynard, New large value estimates for Dirichlet polynomials, Ann. Math. 203 (2026), 623–675, Corollary 1.3 (DOI 10.4007/annals.2026.203.2.6; arXiv:2405.20552). The lower range in that corollary is y>=X^(17/30+epsilon) and the stated upper range is X^0.99. Intervals longer than X^0.98 can be split into comparable pieces of length between X^0.98/3 and X^0.98. The ordinary compact-interval Mertens estimate sum_{exp(aH)<p<=exp(bH)}1/(p-1)=log(b/a)+O(1/H), uniformly for a,b in a fixed compact of (0,infinity), follows from the classical prime number theorem with its usual error by partial summation.

## Factorial integration

For distinct forced p_1,...,p_k start with a full independent base mask b of ratio s. Sum its law against

    product_i 1_{b_{p_i}=0}/(p_i-1) times 1_{s product_i e_{p_i} in x+hI}.         (1)

Summing distinct ordered tuples gives exactly the unnormalized factorial measure, by inserting those bits. For upper bounds all absence restrictions may be dropped. Throughout, fix k and a compact exponent range [l,u] in (30/43,infinity). Put J_h=x+hI; mu(J_h)~d |I|h. Differentiability gives mu([x-r,x+r])=O_x(r) for every sufficiently small r.

Sort the exponents and take the smallest, called p, as pivot. If p in [Y,2Y] for a dyadic Y<=1/h, freeze the other p_i>=Y and their product multiplier A=product_{i>=2}e_{p_i}. For any contributing base, s=x+O_{k,I}(1/Y), since all k Euler factors differ from 1 by O(1/Y). Its ordinary probability is O(1/Y). With that base fixed and A s bounded below, the p in [Y,2Y] with A s(1-1/p) in J_h lie in one interval of length O(hY^2). Uniform short-interval prime counting bounds the number by O(hY^2/log Y), extending the interval to that length if necessary. If the extension has length comparable to Y one may instead use the ordinary prime number theorem on the full dyad. The strict l>30/43 ensures hY^2 >> Y^(17/30+epsilon) even for a dyad touching the lower cutoff. Including the pivot odds gives O(hY/log Y). Thus this entire pivot dyad costs at most

    O_{k,I,x}(h/log Y) times product_{i>=2} 1/(p_i-1).                           (2)

For all p_i>=1/h, the translated window is always within x+[-C_k h,C_k h], so its probability is O(h) before summing the odds. A dyad straddling 1/h can be split directly or included in either of these bounds. Summed on the compact range, (2) and the large-prime bound give O_k(h) for every fixed-order factorial mass. For an exponent subinterval of width eta the pivot dyad sum, without the factor h, is O(eta+1/H), since log Y is comparable to H and the number of dyads is O(eta H+1). For each nonpivot variable the same bound for sums of its odds follows from Mertens.

Consequently the factorial mass divided by h of tuples with some exponent within eta of 1, or with two exponents at distance at most eta, is O_k(eta+1/H). For a pair involving the pivot, its exponent within its dyad is determined to O(1/H) and restricts the other variable to an interval of width O(eta+1/H). For a pair not involving the pivot freeze one partner before summing the restricted odds of the other. For a single variable near 1 restrict its dyad count or its odds directly. These bounds also hold at any other fixed boundary. All uses of the derivative thus far are upper bounds at x itself.

## Separated rectangles

It suffices first to evaluate factorial integrals of products of smooth test functions w_i(t_i) supported in mutually separated intervals, each separated from exponent 1. Assume their supports ordered in increasing exponent, with all w_i nonnegative and bounded. If all supports lie above 1, the total shift is o(h) uniformly, and (1) without its absence restrictions costs (d|I|+o(1))h times the product of the odds. Discarded base mass for coincident occupied sites is at most sum_i 1/p_i=o(h). Summing the independently ranged labels by Mertens gives the product of the intensity integrals.

Otherwise let [a,b] below 1 contain the support of the first test; make it a slightly enlarged compact interval still strictly separated from all other supports and from 1. Every fixed remaining tuple has smallest further prime >=exp((b+gamma)H) for a fixed gamma>0, so A=1+O_k(exp(-(b+gamma)H)). Write s'=A s. For fixed base s and allowing all pivot primes, put P'=s'/(s'-x) when s'>x. The signed moving-prime proof (companion tree 6993088ea662c9bef4c4cb7dbf50d878aae27f1b) gives

    sum_p w_1(t_p)/(p-1) 1_{s'e_p in x+hI}
       = h |I| w_1(log(P')/H)/[(s'-x) log P'] + O(delta_h hY/log Y)            (3)

on each active dyad P'~Y, with delta_h=o(1) uniformly, for example O(exp(-c H^(1/4))). Outside a fixed slight enlargement of the pivot support both sides are zero. This equation follows directly by inversion: the p interval has length (1+O(hP'))|I|hP'^2/s' and every odds weight is (1+o(1))/P'. It remains true when deleting at most K=ceil(C H/log H) occupied pivot sites, since K log Y/(hY^2)=o(1) polynomially. The event of more than K marks in the finite pivot band has probability O(h^D) for arbitrary fixed D on choosing C. To justify discarding this event in the overcounted sum, bound the entire unrestricted pivot odds by the bounded full-band odds, then multiply by that exceptional probability. In the expectation of the leading term divided by h its sup norm is O(exp(bH)) after extending b by a sufficiently small fixed amount. This also handles the discarded term on the right side of (3). Every active dyad in (3) has s=x+O(1/Y), since the fixed further primes are much larger than the pivot. The integrated error is O(delta_h h sum_Y 1/log Y)=o(h). These estimates are uniform in the fixed remaining tuple.

It is permissible to delete the restrictions that the base bits at the other fixed p_i be zero. Their total ordinary probability is O_k(exp(-(b+gamma)H)), while the pivot kernel divided by h is O(exp((b+gamma/2)H)) uniformly by (3) and its dyadic upper bound. The cost is o(h), uniformly in the tuple. The support separation ensures all labels are distinct automatically. Finally replace s'=A s by s in the potential on the right of (3). On any active dyad, the additive change is O(exp(-(b+gamma)H))=o(1/Y) uniformly. It perturbs log(P') by o(1) and the positive reciprocal denominator by a relative o(1), hence the smooth weighted potential changes by o(Y/log Y) in absolute value. Include the union of the original and shifted supports to treat the edges where the bump vanishes. Integrating over that dyad and summing gives o(1) in the normalized expectation. The resulting pivot coefficient now depends only on the ordinary base.

For completeness let F_x(v)=mu((x,x+v])=dv+o(v) as v decreases to zero. Explicitly the main coefficient in (3), after dividing by h|I|, tends to

    integral w_1(log((x+v)/v)/H) dF_x(v)/[v log((x+v)/v)]
         -> d integral w_1(t) dt/t.                                             (4)

Indeed the kernel is supported in v comparable to exp(-tH) with t bounded away from 0 and 1. Its derivative has modulus O(1/(v^2 H)) there, allowing a fixed enlargement of the exponent range. Integration by parts against F_x(v)-dv costs o(1), since integral dv/(vH)=O(1) and the endpoint terms vanish for the smooth test. For d dv the change of variables t=log((x+v)/v)/H has dv/v=-(1+v/x)H dt. This proves (4) uniformly in the remaining labels. Their independent odds sums supply the other intensity integrals. Dividing by mu(J_h) proves the product moment on every separated rectangle.

## Completing the point process

Use a fixed finite partition into sufficiently short intervals on a compact exponent range. Remove the tuples with two coordinates within twice the mesh, or a coordinate within twice the mesh of 1 or a test boundary. Their normalized contribution is O_k(mesh) by (2), and the limiting product measure has the same vanishing bound. Distinct separated rectangle tests then approximate any continuous compactly supported test on the remaining product region, using smooth approximations and the marginal upper bounds near every partition endpoint. Equivalently first fix the partition, approximate its individual cell indicators by smooth bumps with arbitrarily retracted edges, and finally send the partition mesh to zero. This proves vague convergence of every factorial moment measure to (dt/t)^{tensor k}, and joint factorial convergence on compact intervals with arbitrary fixed endpoints. The first-moment bound gives tightness of counts on compact subintervals; the bounds one order higher give uniform integrability of fixed count powers. The independent Poisson vector is moment-determinate (its multivariate mgf is finite near 0), so all finite collections of disjoint interval counts converge jointly to independent Poisson counts. These counts characterize the asserted locally finite point process; interval endpoints have zero limiting intensity.

This theorem provides no first-moment control below a moving exponent tending to zero, and no independence statement for a low-exponent height conditioned on an upper-exponent void. It leaves open the finite-positive derivative assertion.

## Relation to earlier W28 work

The first W28 proof of conditional Poisson convergence above 30/43 is `conditional-poisson-marks.md` (`e342fdcc071b376ce7fb7de46fe0d52f93bb8415`). The argument here gives a separate derivation and replay. [Full source comparison](https://github.com/tharunekam/math-work/blob/c00e2856beda5d6ebe7f5583553e138840dec122/PRIORITY.md).
