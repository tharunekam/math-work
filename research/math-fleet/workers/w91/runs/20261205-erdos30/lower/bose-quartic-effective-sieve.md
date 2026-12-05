# An effective primitive-point sieve on the quartic

For the curve and cyclic covers in bose-primitive-quartic.md, let M=q²−1 and B_d count points whose torus image is a dth power, for squarefree d|M. Uniformly in the characteristic,

    |B_d−q/d| ≤ 11√q+6.

Let e be the product of the k smallest distinct prime factors of M, leaving s primes p_i. Put θ=φ(e)/e, δ=1−Σ_i 1/p_i and K=(s+1)2^k. Möbius inversion over the primes in e counts points which are not pth powers for any p|e, and also counts such points which are p_i-th powers upon replacing B_d by B_(d p_i). Subtracting the latter counts is a union bound. Consequently the number of primitive points off the old exceptional curve is at least

    θ δ q − K(11√q+6) −16.

When δ>0 set A=K/(θδ). The condition √q≥11A+2 suffices for strict positivity: q−11A√q≥2√q≥22A+4>6A+16A/K. All estimates count places on the normalization.

## Uniform threshold

For w=ω(M), the above A with a specified k is at most its value on the first w rational primes: each prefix factor 1−1/p grows with p while each tail reciprocal diminishes with p. For 1≤w≤14 take k=min(w,2). The following sufficient integer bounds on q are ceil(11A+2)² computed with exact fractions.

| w | Bound | w | Bound |
|---:|---:|---:|---:|
|1|2,116|8|5,992,704|
|2|17,956|9|9,991,921|
|3|110,224|10|15,713,296|
|4|366,025|11|24,354,225|
|5|874,225|12|36,445,369|
|6|1,825,201|13|53,699,584|
|7|3,392,964|14|79,121,025|

For w=14, M≥43# and √(43#)>114,379,899. This exceeds even the rounded threshold in the table. For larger w fix s=12 and let k=w−12. In the bounding worst case, moving to w+1 shifts all twelve tail primes upward, so δ does not decrease. The additional prefix prime is at least 5, so θ retains at least 4/5 of its previous value and K doubles. Thus A increases by at most 5/2 each step, and the unrounded required bound (11A+2)² grows by at most 25/4. In contrast, the primorial lower bound on q grows by a factor at least √47>25/4 per step. The induction covers all w≥14. In particular the quartic has a primitive point outside the old exceptional curve for every prime power q≥53,699,584.

## Exact finite separation

The JavaScript sieve enumerates all prime powers 5≤q<53,699,584. For every prefix e it applies the preceding bound with ceil(√q) on the error side. It cross-multiplies with arbitrary-precision integers and verifies the square-root rounding by integer inequalities. Factoring q−1 and q+1 separately gives all distinct prime factors of M. Among 3,210,380 tested prime powers, 49,365 primes and 238 nonprime powers remain for separate witnesses. The largest are 22,486,309 and 5,726,449=2393² respectively. The residual prime and nonprime power files are reproducible from the script's prime-list and extensions modes.

The separate extension-field certificate files cover all 238 remaining nonprime powers. They certify the exact multiplicative orders in both extension layers. The documents include explicit empty arcs for q=8 and q=9, where this quartic has no primitive point outside the old curve. The prime cases use the separate prime certificate file and its verifier. Combining these components only establishes the all-q assertion once the complete prime certificate has been checked. The case q=4 fails: a four-mark integer ruler in [1,5] would require six distinct positive differences among only four possible values.
