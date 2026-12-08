# Four selected primes: a direct 3/5 bound

Let x=a/b be a fixed nonattained rational in (0,1). In the ordinary Euler product, hits within O(1/H) of x with at most four selected primes between P₀≤(log H)^(1+o(1)) and H^(1−o(1)) have mass at most H^(−3/5+o(1)). All primes after that cutoff are unrestricted. The strict right-hand version holds at every interior rational. In particular this is unconditional on both sides at 3/4 and 5/8.

Use the smooth-core count, the fixed-core two-prime divisor estimate, and the full-tail truncation from the preceding papers. The estimate below holds for one fixed polynomial-height squarefree core v, including its reciprocal-totient weight. At most three marks are covered by the preceding 5/7 theorem. For four, call the increasing primes p,q,r,s and their dyadic sizes P,Q,R,S. We may assume all sizes are ≤H up to a factor of two: removing boundedly many larger primes changes the ratio by O(1/H), and their reciprocal weights cost H^o(1) through any polynomial cutoff. Write R_v=φ(v)/v. At a hit all earlier prefix ratios are ≫_x 1 and differ from x by nonattainment or the strict right inequality.

Removing all marks gives v≫P by rational separation; removing q,r,s gives vp≫Q. For fixed v, the intermediate ratio R_v(1−1/p) is within O(1/Q+1/H) of x. Its derivative in p is ≫1/P², so the number of initial p choices is O(1+P²/Q). Given such a p, at a hit one similarly has O(1+Q²/R) choices for q after removing r,s. Throughout, freezing other labels preserves the constants in the derivative estimates. Summation of any uncounted reciprocal prime weights contributes H^o(1).

If P≤H^(1/5) and Q≤H^(2/5), the number of possible initial pairs is at most
    O((1+P²/Q)(1+Q²/R)) = O(H^(2/5)).
Indeed Q²/R≤Q, P²/Q≤P, and their product P²Q/R≤P². Prescribe each pair and apply the fixed-core two-prime bound at v p q to the remaining r,s. This gives H^(−3/5+o(1)). If instead P≤H^(1/5) and Q>H^(2/5), the first prime has O(1) possible values. The reciprocal totient of the resulting fixed prefix is ≪1/Q by vp≫Q. Freezing r,s, the reciprocal sum for q is O(1/Q+Q/H); the resulting bound O(Q^(−2)+1/H) is stronger.

Now suppose P≥H^(1/5). If P≥H^(3/10), the one-variable derivative estimate for p with q,r,s frozen gives O(P^(−2)+1/H) after the core weight. Otherwise H^(1/5)≤P≤H^(3/10). When Q≥sqrt(H), first price p by its O(1+P²/Q) possible choices, then freeze r,s and use the q derivative bound. Since v≫max(P,Q/P), the reciprocal cost of v,p,q is at most
    O((1+P²/Q)/(vP) · (1/Q+Q/H)) ≪ 1/H.
The term Q/(vP H) is bounded using vp≫Q and P/(vH) using v≫P. This argument also works with any fixed number of additional larger selected primes.

It remains that H^(1/5)≤P≤H^(3/10) and P≤Q≤sqrt(H). Fix v,r,s and apply the four-point bilinear determinant bound of the three-mark proof to p,q. Its proof applies to this fixed positive multiplier A=R_vR_rR_s without alteration: the set satisfying the window lies in one strip of width δ≈Q²/H around a reciprocal graph with p-span O(W), W=P²/Q, and curvature ≍κ=Q³/P⁴. Since δ=O(1) and sqrt(δ/κ)≪P^(3/2)/sqrt H≪1, each bilinear-curve piece contains H^o(1) integer points, including vertical or reducible line cases. Taking width a sufficiently small multiple of min(W,(Wδκ)^(−1/3),(Wδ²)^(−1)) gives
    O(1+H^(−1/3)P^(4/3)Q^(1/3)+P⁴Q²/H²)
pieces. Indeed the integer four-point determinant has magnitude O(Wδ(κh³+δh)). Unlike the narrower three-mark range, the last term in the piece count is retained.

Multiply by 1/(vPQ)≪1/(P²Q). The three resulting bounds are P^(−3), H^(−1/3)P^(−4/3), and P²Q/H², respectively, all O(H^(−3/5)) in this range. The remaining harmonic sums, dyads and H^o(1) smooth cores finish the finite-prefix estimate; the genuine infinite law follows by the same high-prime truncation. The fourth-prime contribution is bounded independently of any derivative hypothesis.

The optional integer replay `four-exponents.cjs` recovers this exponent independently by optimizing the prefix, derivative and two geometry bounds on the whole four-dimensional dyadic simplex. The case analysis above proves the endpoint directly.
