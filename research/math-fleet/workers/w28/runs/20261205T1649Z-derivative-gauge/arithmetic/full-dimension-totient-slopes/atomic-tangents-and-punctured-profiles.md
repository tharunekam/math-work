# Translated atoms and their one-sided profiles on a set of Hausdorff dimension at least one third

Let μ be the ordinary limiting distribution of φ(n)/n. For x in (0,1), write T(x,h)(B)=μ(x+hB). There is a set E in the localized Falconer class G^(1/3)((0,1)) with the following simultaneous properties at each x.

* On one sequence h→0, T(x,h)/h converges vaguely to zero. On another there are c/h→∞ with T(x,h)/c converging to Lebesgue measure.
* For every a in the real line there is a sequence h→0 and positive c with c/h→∞ such that T(x,h)/c converges vaguely to the unit mass at a. On the **same** sequence, log(1/h)T(x,h)/c converges vaguely on the punctured line R minus {a} to the measure having density 1/(a-u) for u<a and density zero for u>a. This second measure is locally finite on the punctured line.
* In every nonempty interior interval, for each 0<d≤1/3 the subset of E on which the left, right and centered lower local dimensions all equal d has Hausdorff dimension exactly d.

The one-third lower bound concerns all these tangent requirements together. It gives neither an upper bound of one third on E nor a resolution of the finite positive ordinary derivative question.

## Exact estimates at a moving prefix

Write R_m=φ(m)/m for a squarefree m and r=R_m. We work with r in a fixed compact subinterval of (0,1). For Q→∞ assume m^3 (log Q)^A/Q→0 for every fixed A>0. Let C_m prescribe exactly the prime factors of m up to its largest prime. On any interval within fixed distance O(1/Q) of r, the mass from other patterns is at most O(√(m log Q/Q)) by the algebraic bound for both sides of r. In particular it is o(1/[φ(m)(log Q)^N]) for every fixed N. On C_m all values are ≤r. For 0<s=O(1/Q) the mass in [r-s,r] contributed by C_m equals [1-F(1-s/r)]/φ(m). These estimates also apply at varying s in that range. The exact identity follows by suppressing every small marked prime in the endpoint law. See [algebraic remainder, theorem (1)](https://api.github.com/repos/tharunekam/math-work/git/blobs/fed25ad37e5dbc5bba02798f36aef682ec1de57d).

With A0=exp(-γ), the endpoint quantity at v is A0/log(1/v)+O(log(1/v)^(-3)). Tenenbaum and Toulmonde give the expansion and vanishing quadratic coefficient in [Theorem 1.2, equations (1-7)–(1-8)](https://tenenb.perso.math.cnrs.fr/PPP/EulerLocal.pdf). The constants here come from the endpoint at 1, independent of m.

Suppose x lies at distance comparable to 1/Q from r. Given a≠0 of the same sign as r-x, put h=(r-x)/a, L=log(r/h), c=A0/[φ(m)L]. Then c/h→∞ and log(1/h)/L→1. To compute an interval [u,v] strictly left of a, put B=log(a-u), D=log(a-v). Its offsets below r are h(a-u), h(a-v). After multiplication by φ(m)/A0 its mass is

    1/(L-B) − 1/(L-D) + O(L^(-3))
      = (B-D)/L² + O_(a,u,v)(L^(-3)).

Here the error from C_m's complement is negligible at every displayed order. The coefficient is log((a-u)/(a-v)), the integral of 1/(a-t). A fixed interval strictly to the right of a has negligible mass at both orders. For an interval whose interior contains a the normalized mass divided by c tends to one, since the lower endpoint is a fixed positive multiple of h below r. These interval limits give the two claimed vague limits by testing on compact sets, first on R and then away from a, where all relevant interval boundaries have measure zero. No neighborhood of the pole is used for the second limit.

For a=0 use the limits for nonzero a tending to zero and diagonalize on countably many continuous compactly supported tests. For tests away from zero the translated densities above converge uniformly on their supports; the ordinary atoms also converge. More generally this argument extends from rational a to all real a. One can use nonnegative piecewise-linear tests with rational vertices and add cutoffs dominating each compact subinterval, using tests supported away from the target pole for the secondary normalization.

To obtain the flat tangent choose a stage with r>x, put v=r-x, L=log(r/v), h=v/√L and c=A0/[φ(m)L^(5/2)]. At bounded u the relative offset below r is v(1-u/√L)/r. Uniformly on bounded u, log(1-u/√L)=-u/√L+O(1/L). Differencing the two endpoint expressions gives mass c(v₂-v₁+o(1)) in x+h[v₁,v₂]. The O(L^(-3)) error is o(L^(-5/2)), and c/h→∞. This also derives the flat windows directly from the endpoint expansion.

## Centers with approaching prefixes on both sides

Fix a dyadic cell inside (0,1). Use the prime-product Cantor measure ν which independently chooses each p_i among primes in [P_i,2P_i] with equal weights. Its point is t=∏(1-1/p_i). For 0<d<1/3 take P_(i+1)=P_i^(1+1/d) and choose the initial P sufficiently large for the cell as in the normalized Frostman construction below. Write Q=P_(j+1). Choose one scalar y placing the scaled support in the cell. Intersect the following three dense Gδ conditions on y.

1. For arbitrarily large j, an allowed squarefree seed b≤P_j^(1/j²) has |y/R_b−1|<Q^(-2).
2. For arbitrarily large j, an allowed seed with the same bound has |y/R_b−(1+3/Q)|<Q^(-2).
3. For ν-almost every t, yt belongs to the set of zero lower symmetric density for μ.

Allowed seeds use no prime in the Cantor octaves. Their Euler products are dense because deleting the octaves leaves a divergent reciprocal-prime sum. For each fixed allowed b the height cutoff eventually includes it, and both families of open approximation intervals accumulate at R_b. This proves density for each tail union in 1 and 2. Singularity of μ makes zero lower density a full-Lebesgue-measure Gδ; Fubini and lower semicontinuity of open-set probabilities give 3. The argument works even inside a small founding scalar interval.

At either matching stage take m=b∏_(i≤j)p_i and x=yt. The tail product is 1-1/p_(j+1)+o(1/Q) uniformly. Thus Q(1-x/R_m) lies in [0.49,1.02] in case 1 and in [-2.52,-1.98] in case 2 for large j. Both signs of the offset are available at the same fixed x. Furthermore log m≤(d+o(1))log Q. This proves all the tangent statements at ν_y-almost every x. For the zero limit, choose u_j→0 with μ([x-u_j,x+u_j])/u_j<j^(-3) and put h_j=u_j/j. This forces zero physical mass on every fixed rescaled compact set.

For the endpoint d=1/3 take log P_i=B(i+J)4^i with fixed J≥1 and B large. If L_i=log P_i, the exact bound on the saving is

    L_(j+1) − 3∑_(i=1)^j L_i = B(4^(j+2)/3 + 4J − 4/3).

This follows by summing the geometric and weighted geometric series. The cost in 3 log m beyond 3∑L_i is at most 3L_j/j²+3j log 2=o(B4^j). Hence log(Q/m³) grows faster than every fixed multiple of log log Q. This gives all the mass estimates above also at d=1/3.

## Dimension and large intersection

For d<1/3, at any s<d the scaled Cantor measure can be chosen with ν_y(B(x,r))≤C_(s,d)(r/ℓ)^s uniformly over founding dyadic cells of length ℓ. The supporting interval for y and size of P_1 are chosen as in [the normalized prime Cantor estimate](https://api.github.com/repos/tharunekam/math-work/git/blobs/318463ded324b231768caed980190284cba5edfb). The two signs of scalar approximation use the same ν and are dense in that interval, so this estimate survives both selections. At d=1/3 one needs only the usual Frostman bound within each chosen cell. For completeness, for large i the number of choices is at least (P_(i+1)/P_i)^s for every s<1/3 by the prime number theorem and log P_(i+1)/log P_i→4. Distinct level-(i-1) prefixes are separated by a constant times 1/P_(i-1)². At 1/P_(i+1)≤R≤1/P_i, only a bounded number of those parents meet a ball. The number of child prime choices is O(1+R P_i²), or O(R P_i²/log P_i) when R P_i²≥√P_i by Brun–Titchmarsh. Dividing by the number of children bounds the conditional mass by O_s((R P_i)^s); at the smallest R use (P_i/P_(i+1))^s ≫ log(P_i)/P_i. Multiplication by the parent mass O(P_i^(-s)) gives the desired estimate.

In case 1 the cylinder of m supplies right mass at least a constant times 1/[m log Q] within distance C/Q. Disjoint cylinders of mq with q prime in [Q/8,Q/4] supply left mass at least a constant times 1/[m(log Q)^2] within the same distance. In each cylinder specify the bits through Q², whose residual tail moves the anchor by o(1/Q) in probability. The full earlier octave and dimension proof is [here](https://api.github.com/repos/tharunekam/math-work/git/blobs/043b4e36512311757918d128ebfd38d76dc16101). The log height bound (also valid at d=1/3) gives each lower local dimension ≤d. For the reverse almost-sure inequality apply the general upper bound dim_H{x: lower centered local dimension <s}≤s, then use Frostman for every s<d. Each one-sided lower dimension is ≥ the centered one. The exact level therefore has dimension d inside each cell, with its upper bound supplied by the centered estimate.

For the large intersection conclusion use a Gδ description of E: for each of a countable determining family of tests, positive tolerance and maximal scale, require at some common scale the two atomic and punctured comparisons for a fixed rational pole (with c/h larger than the test index). Intersect these conditions over the rational poles, use a separate scale sequence for the flat comparisons and another for zero. Taking the first k tests together ensures one sequence per pole. Tests are continuous in x for fixed h,c, so the conditions are open. The preceding diagonal extension supplies all real poles. For any s<1/3 choose s<d<1/3. The uniform ball estimate and ν_y(E)=1 give a dyadic s-content lower bound c_s ℓ^s in every cell. The localized net-content criterion gives E∈G^(1/3)((0,1)); see [A. Durand, Theorem 5.5(5), Definition 5.7 and Theorem 5.8](https://www.numdam.org/article/AMBP_2015__22_S2_1_0.pdf). This is a lower bound for the joint tangent set. No claim of external priority is needed.

The [earlier source audit](https://github.com/tharunekam/math-work/blob/c00e2856beda5d6ebe7f5583553e138840dec122/PRIORITY.md) records the residual translated-atomic and flat result, moving cusp estimates and earlier dimension results. The joint one-third bound and the secondary punctured-line limit follow here by combining moving-prefix control with two signed scalar approximation conditions.
