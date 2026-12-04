# Consecutive prime histories at a strict first crossing — reviewed version

Paper argument, December 4, 2026. The original draft is Git blob bc49cd6315ce1d007199d3a0502c6227b26f9f80. This review clarifies disjointness in the comparison process and proves the linked-box assertion under the strict right-fibre hypothesis. This gives an exact discrepancy formula for actual Euler-product prime histories, an asymptotic for each separated family whose kernels can be smoothed successively, and a limitation of that lower-bound method. The full Erdős problem remains open in this work. No Lean receipt is claimed.

Fix 0<x<1, y=−log x, Z=1/h and H=−log(1−h/x) for 0<h<x. Write w_p=log(p/(p−1)), M(t)=∏_{p≤t}(1−1/p), and M(p−)=∏_{v<p}(1−1/v). Let μ_{p−} be the probability law of the selected log sum strictly before p, with independent prime bits of means 1/v. A finite selected pattern n has weight 1/φ(n) before the common factor M(p−). On a strict first crossing, the previous log sum is ≤y and the new sum is strictly between y and y+H. These conventions include parents exactly at x and exclude zero overshoot.

## Exact history identities and normalization in the comparison process

Take p₁<…<p_m=q, m≥1. Require these to be the **last m consecutive selected primes** through q; all earlier selections are unrestricted and there are no additional selections from p₁ through q. Let W=∑_i w_{p_i} and define

    I(p₁,…,q) = {z : z+W−w_q ≤ y < z+W < y+H}.

This is an interval of Lebesgue length min(H,w_q). The exact half-open conventions are those in its definition. Monotonicity guarantees that a crossing at the indicated last prime is the first strict crossing. The unnormalized first-crossing weight of precisely this history is

    [1/M(p₁−)] (∏_{i=1}^m 1/(p_i−1)) μ_{p₁−}(I(p₁,…,q)).                 (1)

Indeed the earlier unrestricted prefix has pattern probabilities M(p₁−)/φ(n); each selected extension multiplies its unnormalized weight by 1/(p_i−1). No independent-event approximation is used.

Fix any g≥0. Replacing just the earliest prefix measure μ_{p₁−} in (1) by g times Lebesgue measure gives a comparison weight. The difference between the actual and comparison weights is exactly the prefactor in (1) times

    μ_{p₁−}(I(p₁,…,q)) − g min(H,w_q).                                 (2)

The comparison has an exact normalization across all histories, including histories selected at different depths. Start an auxiliary increasing log-prime process with initial measure g dz on the full real line, retain all the actual independent prime bits and their exact shifts, and multiply the q-crossing measure by 1/M(q) to match the odds normalization. For any event D in the bits strictly before q the resulting comparison mass is

    [g min(H,w_q)/(q M(q))] Pr(D).                                      (3)

For fixed bits before q, integrating in the initial position gives an interval of length min(H,w_q). Selecting q costs 1/q. Translation invariance proves (3). For the consecutive history in (1), its earlier-bit probability is [M(q−)/M(p₁−)]∏_{i<m}1/(p_i−1) for m≥2, and equals one for m=1. Substitution in (3) verifies exactly the comparator from (1). The auxiliary initial measure is locally finite and used only for comparisons. It is not the law of the totient product.

If g=xr, the sum of (3) with D unrestricted through all q is

    (e^γ r+o(1))h log Z.                                                  (4)

For q≤x/h, w_q≥H exactly. Use M(q)log q→e^(−γ), H∼h/x and ∑_{q≤Y}(log q)/q∼log Y. For q>x/h use ∑_{q>Y}(log q)/q²≪1/Y. For any fixed 0<a<1, the sum restricted to q≤Z^a has coefficient e^γ r a. These are standard consequences of Mertens' product theorem and partial summation of the prime number theorem.

For a family indexed by arbitrary depths, the sum of its comparison masses is at most (4) provided its events are pairwise disjoint up to null sets in the **same auxiliary space of initial positions and prime bits**. Equivalently, at each q one can use disjoint subsets of that q-crossing event in this space. Distinct q-crossing events themselves are disjoint by monotonicity. For fixed q the factor 1/M(q) is the same on every event. The bound holds for countably many classes by monotone convergence. Disjoint suffix-bit specifications, or disjoint position-dependent tests valid for every initial position, meet this requirement. When classes use the initial position as a restriction, use their actual auxiliary integrals rather than applying (3) as though they were bit-only events.

**Why disjointness only on original paths is insufficient.** Take 1/2<x<1, so y<log 2. For each q>2, include the unrestricted crossing class and also the subclass in which 2 was already selected. With the original initial log position zero, the subclass is empty: the log sum was already at least log 2 before q. Hence these two classes are disjoint on actual crossing paths. In the auxiliary process the second class has half the comparison weight of the unrestricted class by (3), because Pr(B₂=1)=1/2. Adding both comparisons for each q>2 would give 3/2 of the unrestricted leading coefficient; their overlap in the auxiliary space invalidates that sum. The second class is also a disjoint union of consecutive histories specifying all marked primes from 2 through q. Specifying different depths does not remove its overlap with the unrestricted class. Merely marking tuples without consecutiveness can introduce further overlaps.

## Conditional asymptotic for linked consecutive histories

Assume the **strict** right-fibre limit K_p=p Pr(x<R_{p−}<xp/(p−1))→xr, with 0≤r<∞. By the [right-fibre criterion](https://github.com/tharunekam/math-work/blob/1b22f67237964014ca5c76804290cffe7f577f47/research/math-fleet/workers/w28/runs/20261204T1832Z-resume/audit/right-fibre-and-resolved-overshoots.md), this is equivalent to a finite right derivative r at any interior point. In log coordinates g=xr and

    Q ∫ ψ(Q(y−z)) dμ_Q(z) → g∫ψ

for every fixed compactly supported continuous ψ on (0,∞), with μ_Q including primes through Q. Indeed y−z=log(R_Q/x), and at width O(1/Q) on a fixed positive compact set, Q log(R_Q/x)=Q(R_Q−x)/x+O(1/Q). The scaled ratio-prefix measures are bounded on the corresponding compact set, giving this change of variables. This estimate concerns only z strictly below y. All the positive scaling bands needed below are bounded away from y after rescaling. They do not require any bound on μ_Q({y}).

The inclusive fibres J_p=p Pr(x≤R_{p−}<xp/(p−1)) agree with K_p at nonattained x. If x=r_n for a squarefree n, an exact prefix at n gives J_p≥pM(p−)/φ(n) for all sufficiently large p. Moreover each prime q>max(P⁺(n),x/h) directly produces a crossing from n with overshoot x/q<h and weight 1/(φ(n)(q−1)), so the unrestricted *actual* unnormalized overshoot sum diverges for every h>0. Equation (4) concerns the auxiliary comparator. The positive-compact tangent and the linked-box limit below make no assertion of finite unrestricted actual mass at attained x. Indeed a parent exactly at x cannot directly contribute in the displayed terminal bands, since q≤Z^{b_m} with b_m<1 gives x/q>h for sufficiently large Z.

Fix m and separated exponent bands I_i=(a_i,b_i), 0<a₁<b₁<a₂<…<a_m<b_m<1. Assume a_i>(30/43)b_{i+1} for i<m and a_m>30/43. Write S_I(h) for the actual first-crossing mass whose last m selected primes have log p_i/log Z in I_i. Then

    S_I(h)/(h log Z) → e^γ r ∫_{I₁×…×I_m} t₁ ∏_{i=1}^m dt_i/t_i.           (5)

Each history is counted once. For m=1 the integral is b₁−a₁. Given terminal exponent u=t_m, the integrand for earlier exponents is (t₁/u)∏_{i<m}dt_i/t_i, precisely the law obtained by successively multiplying u by independent Uniform(0,1) ratios. This identification applies to the displayed linked boxes; it does not assert full convergence to that process on all exponent tuples.

**Details on dyadic boxes.** First take complete dyadic intervals (Q_i,2Q_i] in the respective bands. All Q_i tend to infinity as fixed powers of Z. Extend each last prime through its exact insertion-odds kernel K_i=∑ δ_{w_p}/(p−1), summing over primes in its interval. The corresponding continuous kernel K_i^* is the image under w(t) of dt/((t−1)log t); write L_i for its mass. Its density is t/log t in the displacement coordinate. Thus L_i∼(log 2)/log Q_i and its density, including endpoint jumps, has supremum plus total variation O(Q_i/log Q_i).

Freeze the earliest prefix at Q₁ first, requiring no extra selections strictly between Q₁ and p₁ and retaining the prescribed mark at p₁. Since H<w_q uniformly for b_m<1, the first-crossing interval is exactly 0<z+W−y<H. The frozen sum is 1/M(Q₁) times the integral against μ_{Q₁} of the discrete convolution of the m kernels against this window. Replace the discrete kernels in descending index order. Here are the estimates for the replacement, including the scales at which the right-prefix tangent is used.

Put Q_{m+1}=1/H≍Z. Uniformly Q_i²/Q_{i+1}≥Q_i^{17/30+δ} for some fixed δ>0 by the strict band hypotheses. In each interval of length at most C Q_i²/Q_{i+1} inside a fixed enlargement of the dyadic prime box, the prime counting discrepancy from dt/log t is o(Q_i²/(Q_{i+1}log Q_i)). This follows from the short-interval PNT for intervals with lengths at least Q_i^{17/30+δ/2}. Shorter intervals can be enclosed at the smaller threshold and are negligible on the stated scale. Long intervals beyond the theorem's upper endpoint can be tiled by shorter full intervals and an error of smaller order. Constants may depend on the fixed bands and m. [Guth–Maynard, Corollary 1.3](https://arxiv.org/abs/2405.20552)

After replacing the later kernels, their convolution with the terminal window is supported on a displacement interval of width O(1/Q_{i+1}). It has L¹ norm at most H∏_{j>i}L_j and sup norm plus total variation O(H Q_{i+1}/∏_{j>i}log Q_j). For i=m use the indicator itself (variation at most two). Otherwise smooth first with the continuous density at the smallest later scale. Fixed translations have no effect on these bounds. In the variable t in the i-th prime interval the support therefore has width O(Q_i²/Q_{i+1}). Change variables and insert 1/(t−1), then apply partial summation with the uniform prime counting discrepancy. The i-th replacement error has support inside a displacement interval of size O(1/Q_i), with supremum o(H Q_i/∏_{j≥i}log Q_j). A bounded function of supremum B on an interval of length O(1/Q_{l+1}) passed through any earlier unreplaced discrete kernel is bounded by O(B Q_l/(Q_{l+1}log Q_l)) on an interval of size O(1/Q_l), by the same counting upper bound. Repeating gives total kernel error o(H Q₁/∏_j log Q_j). All resulting errors, and the discrete and continuous positive kernels when integrated against the prefix, are supported where c≤Q₁(y−z)≤C for fixed positive c,C: the smallest prime adds at least a constant times 1/Q₁ and H=o(1/Q₁). This argument with step functions also covers the exact strict endpoints; partial summation for bounded-variation functions includes their endpoint jumps. It is the same successive short-interval estimate as the [linked-kernel proof](https://github.com/tharunekam/math-work/blob/38b1ef12f7fbb8b75d3701869727b233dbe7a494/research/math-fleet/workers/w28/runs/20261204T0657Z-erdos50/negative/linked-prime-bands.md), applied before the odds normalization.

The compact positive prefix band has μ_{Q₁}-mass O(1/Q₁). In the continuous convolution the sup norm plus variation is O(H Q₁/∏_j log Q_j) and its integral in the initial position is exactly H∏ L_j. The right-prefix tangent gives uniform o(1/Q₁) error in cumulative increments on the compact rescaled band (divide the band into a fixed fine mesh, then use monotonicity and the atomless linear limit). Integration by parts thus replaces the prefix by g dz there, with absolute error o(H/∏_j log Q_j). Multiplying by 1/M(Q₁) gives the frozen-box mass

    gH (∏ L_j)/M(Q₁) + o(H log Q₁/∏_j log Q_j).                           (6)

**Unfreezing.** A discarded admissible earlier prefix contains a largest selected prime s in (Q₁,p₁). Delete s. The earlier pattern n' now has P⁺(n')≤2Q₁, and a contributing n' still satisfies c'≤Q₁(y−(−log r_{n'}))≤C' for fixed positive endpoints: deletion moves the log value further below y by w_s≍1/Q₁. The whole weight of such n' is O(log Q₁/Q₁) by the prefix tangent through 2Q₁. The deletion contributes a multiplier at most ∑_{Q₁<s≤2Q₁}1/(s−1)≪1/log Q₁. For each n',s the discrete-kernel upper bound before prefix integration is O(H Q₁/∏ log Q_j), uniformly in translations, by the replacement and continuous sup bounds just proved. For this upper bound it is harmless to discard the order restrictions relating n',s,p₁. Together these give O(H/∏ log Q_j), a relative O(1/log Q₁) loss on the natural scale of (6), including when r=0. Thus (6) holds for the full consecutive histories, with its stated additive error.

Summing the unfreezing errors O(H/∏ log Q_j) over the O((log Z)^m) boxes costs O(H), since each log Q_j is comparable to log Z. There are O((log Z)^m) complete boxes; their errors sum to o(H log Z) uniformly. Endpoint boxes clipped by the fixed exponent bands are bounded by enlarging them to complete boxes; at least one coordinate is then restricted to O(1) choices of box, giving O(H) for all such boxes. The main term is a Riemann sum with spacing (log 2)/log Z in each exponent. Since 1/M(Q₁)∼e^γ log Q₁ and Hg∼hr for r>0, with zero leading term if r=0, its integral is exactly (5).

## Limitation of the flat-prefix comparison

A method that resolves additional prime bands by joint equidistribution all the way down to arbitrarily small exponents, with the same flat-prefix main term and additive o(h log Z) errors, can at most recover the missing part of (4) when its history events partition the common auxiliary crossing event. For a disjoint subfamily in that space, it can recover at most the corresponding auxiliary mass. It cannot force a coefficient greater than one. To obtain an actual coefficient above the total comparison by summing such disjoint suffix histories, one must establish a positive aggregate excess in (2). To establish a deficit instead, one must also control all omitted actual histories. Subcritical bands may have earliest-prefix structure at the unresolved widths. No conclusion here bounds a method using different arithmetic input. Neither (1) nor the linked-box proof determines those discrepancies for far-separated primes or the full unbounded-depth partition.
