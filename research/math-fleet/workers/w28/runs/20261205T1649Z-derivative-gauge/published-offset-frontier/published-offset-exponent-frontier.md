# Published interval upper bounds below the half-power signed cutoff

This is an addendum to signed-offset-exponent-frontier.md. For the same hypothetical finite positive derivative at a real centre, write D_a for the true ordered, horizon-clipped short-child weight at δ<T^a, J_a for its full unordered, unclipped continuous counterpart, and S_U for the original aggregate. Each row below gives D_a−LJ_a≥(ε−o(1))S_U. It preserves arbitrary parent and terminal denominator heights.

| Additional interval input | a | L | ε |
|---|---:|---:|---:|
| Iwaniec | 8/15 | 21/10 | 1/2500 |
| Iwaniec | 12/25 | 2 | 1/500 |
| Iwaniec | 9/20 | 19/10 | 1/1000 |
| Iwaniec | 2/5 | 3/2 | 1/100 |
| Iwaniec | 7/20 | 1 | 1/2000 |
| Iwaniec and Lou–Yao | 49/100 | 21/10 | 1/500 |
| Iwaniec and Lou–Yao | 23/50 | 2 | 1/240 |
| Iwaniec and Lou–Yao | 19/50 | 3/2 | 1/120 |
| Iwaniec and Lou–Yao | 17/50 | 1 | 1/200 |

The two groups make the dependence on the prime-counting input explicit. In particular, the second group forces the original factor 2.1 below a half-power offset. The earlier Montgomery–Vaughan and Guth–Maynard packet stands independently.

## Source statements

In Theorem 14 and the accompanying formulas in §6, p. 121, Iwaniec states that the number of primes in a forward interval of power length q^ζ is at most (2+o(1))q^ζ/[η(ζ)log q] for each fixed exponent, in the sense of an arbitrary fixed positive slack. The exponent-pair choices (1/2,1/2) and (1/6,2/3) give η=5ζ/3−2/9 and η=35ζ/27−2/27, respectively. That page also gives η=(1+ζ)/2 for ζ>1/2 from zeta-function methods. We use these published estimates as inputs. Iwaniec explicitly says that §6 states these results without proofs. [Iwaniec, Journal of the Mathematical Society of Japan, 1982](https://doi.org/10.2969/jmsj/03410095)

Lou and Yao's Theorem 1, display (1.14), p. 3 gives the upper multiplier 1.031 for backward intervals of length q^(6/11+ε) for fixed sufficiently small ε>0. Only this upper half is used. [Lou and Yao, Hardy–Ramanujan Journal, 1992](https://doi.org/10.46298/hrj.1992.124)

## Transferring a fixed-exponent theorem to a moving offset

For an exponent bin starting at t, put ζ=t−1/100000. In the exact prime-kernel proof we must bound a moving offset interval [D,(1+h)D] with D≥T^t, fixed h>0 and prime origin Q=1+xT. Its actual length hD is much larger than T^ζ. Tile it by successive forward intervals of length y^ζ starting at their left endpoints y, and majorize any last partial interval by one more tile. Since y is comparable to T, the overshoot O(T^ζ) is o(hD), uniformly over all such D. The theorem applies at every tile and log y=log T+O_x(1). There are only finitely many fixed exponents being used, so no uniform-in-ζ version of its statement is required. For the backward Lou–Yao estimate tile from the right, using any fixed exponent strictly between 6/11 and t, sufficiently near 6/11. This also leaves only o(hD) excess length. This argument permits use of the published multiplier for the original moving sums with any fixed Euler centre x.

On each bin take the minimum of the ordinary upper multiplier 2/t, the Iwaniec multipliers at ζ, and, for the second group when ζ>6/11, 1031/1000. For their fixed positive slack first take T→∞ then decrease the slack to zero. Use the same large-offset PNT cutoff 5667/10000 as in the earlier packet and the same arithmetic lower cutoff and enlarged parent set. With these substitutions the integrated quadratic (2) of that packet is unchanged in form. The attached checker uses 256 rational exponent bins, rounds each nonnegative integral coefficient upward to a grid of 10⁻¹², proves positivity for every real s≥2 by discriminant or positive derivative at 2, and records positive slack. No unverified empirical estimate is used in that calculation.

The remaining lower range includes extremely small and dispersed short offsets. These signed necessary conditions neither bound that range from above nor decide the original question.
