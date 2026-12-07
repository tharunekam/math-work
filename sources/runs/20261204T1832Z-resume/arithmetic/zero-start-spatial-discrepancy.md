# The signed discrepancy on a band of genuine first crossings

Paper result, 4 December 2026. This concerns the ordinary integer totient distribution and uses its actual zero-start prefix weights. It gives an obstruction to proving a spatially uniform sign for unresolved first-crossing discrepancies. It does not decide the existence of a point with a positive finite derivative.

## Definitions and a cutoff identity

Write X=∏ₚ(1−1/p)ᴮᵖ with independent bits of means 1/p, let μ denote its law, and put M(Q)=∏ₚ≤Q(1−1/p). Write R_Q for the product through Q. A squarefree child m=nq is formed by adjoining a prime q>P⁺(n), with P⁺(1)=1. Put v=φ(n)/n, u=φ(m)/m=v(1−1/q), and give the edge weight 1/φ(m). At centre x, that edge crosses precisely when u<x≤v. Let C_q(x) be the sum of all crossing weights for q. Let S_{q,x}(h) be the same sum restricted to x−u<h and set B_{q,x}(h)=min(1,hq/x) C_q(x). For a prime band I define

    D_I(x,h) = ∑_{q∈I} [B_{q,x}(h)−S_{q,x}(h)].

The sign here is comparator minus actual. B uses the actual total mass in each fibre. It does not replace that mass by a proposed density.

For 0<h<x<1 and 1≤Q≤x/h one has the exact zero-start identity

    ∑_{q≤Q} S_{q,x}(h) = Pr(x−h<R_Q<x)/M(Q).                            (1)

Indeed a nonempty pattern whose endpoint u belongs to this open interval has q≤Q≤x/h and v=u/(1−1/q)>(x−h)/(1−1/q)≥x, so every such pattern is automatically a crossing. The empty pattern has endpoint 1. Multiplication by M(Q) converts each 1/φ(m) to the probability of that pattern. Thus a bounded terminal-prime sum at the unresolved widths is a single exact finite prefix probability.

## Spatial limit for an individual prime and a band

Put h=1/Z, fix 0<a<b<1, and let I_Z=(Q,Q′] with Q=Zᵃ, Q′=Zᵇ. For every f∈C²_c((0,1)),

    (2Q/(e^γ h)) ∫₀¹ f(x) D_{I_Z}(x,h) dx
          → ∫₀¹ [f(t)+t f′(t)] dμ(t).                                    (2)

The single-prime version, with I={q}, holds as q→∞ and hq→0 if the prefactor 2Q/(e^γ h) is replaced by 2q²M(q)/h. In particular (2) applies wholly inside the unresolved range, for instance when 0<a<b<30/43.

**Proof.** Fix an edge ending at u=v(1−1/q). Apart from endpoints of zero spatial Lebesgue measure, its actual S contribution as a function of the centre is the indicator on (u,min(v,u+h)). Its B contribution is the function min(1,hq/x) on (u,v). If the edge intersects the support of f then its lower end is bounded away from zero uniformly for large q. For hq sufficiently small relative to this bound there is no clipping, u+h<v, and division by h changes the integrated edge difference to

    q ∫ᵤᵛ f(t) dt/t − (1/h)∫ᵤᵘ⁺ʰ f(t) dt.                              (3)

If v is below the positive infimum of the support, both original integrals vanish and the expansion below has zero main term. For all other v, both endpoints are uniformly away from zero and (3) holds when hq is sufficiently small.

Set s=1−t/v to expand the first term as q∫₀¹ᐟᑫ f(v(1−s))/(1−s) ds. Taylor expansion about s=0 gives f(v)+(f(v)−v f′(v))/(2q)+O_f(q⁻²). The second term is f(u)+O_f(h)=f(v)−vf′(v)/q+O_f(q⁻²+h). Thus (3) equals

    (f(v)+v f′(v))/(2q) + O_f(q⁻²+h),                                   (4)

uniformly in every parent. Smoothly extending f by zero handles both ends of its support. For instance, the uncut calculation with f(t)=t gives the exact per-edge difference v/q−h/2 in (3), confirming its orientation and factor.

For fixed q, summing the edge weights gives 1/(q M(q)): the parent distribution after normalization is the law of R_{q−}. In fact 1/φ(nq)=[M(q−)/φ(n)]/[q M(q)] where M(q−) omits q. The almost sure convergence R_{q−}→X gives convergence of the expectation of the bounded function f(v)+v f′(v). In (4), multiplying the error by q leaves O_f(1/q+hq), uniformly tending to zero on the power band. This proves the single-prime assertion. Mertens' product formula and partial summation of θ(t)∼t give

    ∑_{Q<q≤Q′} 1/(q² M(q)) ∼ e^γ ∑_{Q<q≤Q′} (log q)/q² ∼ e^γ/Q,

since Q′/Q→∞. This proves (2). The argument never assumes a tangent or a local distribution for selected marks.

## Both signs in every fixed interior interval

For a real number z write z₊=max(z,0) and z₋=max(−z,0). For every nonempty open interval J compactly contained in (0,1), both limits hold:

    (Q/h) ∫_J (D_{I_Z}(x,h))₊ dx → +∞,
    (Q/h) ∫_J (D_{I_Z}(x,h))₋ dx → +∞.                                   (5)

For a single prime the same assertion holds with Q/h replaced by q² M(q)/h under the single-prime hypotheses. These are separate divergences. They do not follow by assuming an unsigned bound or by declaring that a signed weak limit is a measure.

To see this, write T for the limiting distribution in (2). In distribution notation T=μ−(tμ)′. It is not a signed Radon measure on any nonempty interior interval J. Indeed μ is purely singular and gives positive mass to every such interval. If T were a measure there, (tμ)′ would be a measure there. Locally take a primitive of that derivative measure using its cumulative mass. This is a function of locally bounded variation whose distributional derivative is the given measure. Subtracting that function from tμ as distributions leaves a distribution of zero derivative, hence a constant on the local interval. Therefore tμ would have a locally integrable density, contradicting its positive singular mass. The positivity of t in J is needed here.

For detail on separate signs, suppose the positive masses of the rescaled discrepancies on J were bounded on a subsequence. For each compact subinterval K of J choose a nonnegative smooth cutoff supported in J and equal to one on K. The pairing with that cutoff converges by (2). The positive bound then bounds the negative masses on K as well. On each such K these locally uniform variation bounds force T to be of order zero, hence a signed Radon measure locally in J. This contradicts the preceding paragraph. Reverse signs to obtain the other limit. Positive and negative sets consequently have positive Lebesgue measure in J for every sufficiently large Z. The same argument applies to the single-prime normalization.

For completeness, full support also follows directly. In the negative-log coordinate, the prime increments w_p=log(p/(p−1)) tend to zero with divergent sum. Starting past a sufficiently large cutoff, consecutive increments can reach any prescribed positive target with overshoot at most the first increment. The desired finite pattern and any further fixed run of unselected primes have positive probability. The independent remaining tail has arbitrarily small mean past a sufficiently large further cutoff. This puts positive probability in any given open target interval. Pure singularity is the classical arithmetic input.

**A fixed-centre corollary.** Prescribe any sequence Z_j→∞ and use the bands above. There is a residual set of irrational x∈(0,1) at which

    limsup_j (Q_j/h_j) D_{I_j}(x,h_j) = +∞,
    liminf_j (Q_j/h_j) D_{I_j}(x,h_j) = −∞.                               (6)

At each fixed j the fibre sum has only finitely many breakpoints and is continuous off them. By (5), every open interior interval eventually contains regular points where the rescaled discrepancy exceeds any fixed positive threshold and others where it is below its negative. The sets with strict inequalities away from the breakpoints are open. For each threshold, each sign, and each starting index, the union of those open sets over the remaining indices is dense. Baire's theorem and removal of the countable rational set give (6). The Baire argument supplies no differentiability at those centres.

## Scope

The new sign obstruction is unconditional and uses the linked child and parent weights of the actual totient law. The signs in (5) can occur at centres that depend on the interval of primes and the scale. Even (6) controls the discrepancy only relative to h/Q_j. Divergence after that normalization allows o(h_j log Z_j). Neither (5) nor (6) gives a signed excess at the larger normalization required at a putative positive-derivative point. The theorem rules out an eventual everywhere-one-signed estimate on a fixed spatial neighbourhood for an unresolved band. It leaves estimates restricted to finite-positive-derivative candidates and estimates at selected centres open.

**Sources.** The first-crossing definitions and pointwise criterion are in the worker's [first-crossing two-sided note](https://github.com/tharunekam/math-work/blob/a1c16307c79e392853df203c6720cd88cac0fe3a/research/math-fleet/workers/w28/runs/20261204T0657Z-erdos50/negative/first-crossing-two-sided.md). The Euler product and standard facts about the integer law appear in [Tenenbaum and Toulmonde, §1.1](https://tenenb.perso.math.cnrs.fr/PPP/EulerLocal.pdf). Pure singularity is [Erdős, 1939, §3](https://www.renyi.hu/~p_erdos/1939-11.pdf). For the normalized Mertens product see [Diamond and Pintz](https://www.numdam.org/item/JTNB_2009__21_3_523_0/). No formal checker receipt or claim of literature priority accompanies this paper argument.
