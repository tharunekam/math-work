# Directed linear-sieve mesh: lower sufficient conditional P3 levels

December 8, 2026. Independent W47 lane. This improves the scalar portion of the conditional implication at b5b07fa1c7d04d543e274fe09a908c1da028ac48, not the distribution theorem or the unconditional factor bound.

Retain precisely the original eligible moving small-offset domain, fixed reduced prime-root progression, globally nonaxis geometry, squarefree/private residuals and all prior conditional hypotheses. The same conditional Richert argument works with:

| EH exponent | weighted root remainder exponent | A | a | b | upper threshold |
| --- | --- | --- | --- | --- | --- |
| .708 | .7076 | .7075 | .138 | .6975 | 2.997812684743413134294002 |
| .711 | .7101 | .7100 | .150 | .6990 | 2.994308228672563079608971 |

As in the earlier conditional proof, the small-prime modulus reserve is .0001, so A+.0001 is strictly less than EH, and b<A. The roughness is P^-(r)>X^a and Omega(r)<=3, conditional on the corresponding distribution assumption. The second row strictly improves the earlier .714 level at the same .15 roughness; the first permits smaller roughness for a lower distribution level. Neither assumption is established.

## Scalar proof
Write Fbar=F_1/(2 exp(gamma)) and fbar=f_1/(2 exp(gamma)). For 0<s<=3, Fbar(s)=1/s. Integrating the classical linear-sieve differential equation gives exactly
    Fbar(s)=[1+integral_3^s log(t-2)/(t-1) dt]/s  (3<=s<=5).
For 4<s<=6, integrating the other equation gives
    fbar(s)=[log(3)+integral_3^(s-1) Fbar(v) dv]/s.
The integrand g(t)=log(t-2)/(t-1) is increasing on [3,5]: its derivative has numerator 1+1/(t-2)-log(t-2), at least 4/3-log(3)>0. Hence left/right rectangle quadratures bound its integral on a rational mesh. Fbar is nonincreasing; its right endpoints bound the integral in fbar from below. A fractional final cell is treated using the right endpoint of the enclosing mesh cell. Both lower ratios A/a lie in (4,6), and all outer Fbar arguments lie in (0,5).

Use integer fixed point at S=10^24 with mesh width 1/10000. For x in [1,3], put z=(x-1)/(x+1). The first 30 positive terms of 2 sum z^(2k+1)/(2k+1) give a lower bound on log(x). The omitted tail is <=2(1/2)^61/[61(1-1/4)]<10^-18. Round all intermediate lower values down and upper values up; adding 10^6 units at scale S covers that tail. This produces certified endpoint bounds, not floating-point evaluations. For the outer integral on each cell [l,r], (1/t-1/b) decreases and Fbar((A-t)/a) increases. Their product integral is at most (r-l)(1/l-1/b) times the upper bound for Fbar((A-r)/a). Above argument 3 the left endpoint of the inner mesh gives an upper bound by monotonicity of Fbar, and below 3 use the exact reciprocal. All divisions in the upper estimates round upward.

The previous sufficient threshold is
    T=2.0001/b-1+(Ibar+.00025)/(fbar(A/a)-.00025),
    Ibar=integral_a^b (1/t-1/b) Fbar((A-t)/a) dt.
The 40,000 outer cells per row and 20,000 inner cells provide strict T<3 for both rows, with positive denominators. See verify.js and receipt.json. This calculation uses the same analytic transfer as the pinned earlier paper; it does not independently verify that transfer or establish the assumed remainder bound. The earlier conditional squarefree/privacy removal and matching implications are unchanged if the hypotheses hold.

This is a conditional scalar optimization, not a registered solution, a new unconditional P3 theorem, a genuine prime witness at a prescribed root, or a Lean proof. Root/H1/H2 remain open. The gap to unconditional Bombieri–Vinogradov-level distribution remains substantial.
