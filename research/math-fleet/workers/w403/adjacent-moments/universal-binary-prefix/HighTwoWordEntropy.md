# A conditional entropy bound for the two high forced words

In the high-second-word regime z=2^e w, a≡−w/21 mod2^d and v≡F(a)+c mod2^d, 0≤c≤96, as in [UnrestrictedThirdWordTails.md](UnrestrictedThirdWordTails.md). For each fixed R,e, the number of exceptional masks capable of collision is at most

    3200 (d+5)^3 · 2^(12d/25).

This concerns arbitrary middle digits and requires neither a small number of marks nor a periodic or separated pattern. The all-mask bound in [AllNarrowEntropy.md](AllNarrowEntropy.md) applies without the high valuation assumption.

Use the 22-state potential proved in [RepeatedSecondWordBlocks.md](RepeatedSecondWordBlocks.md). Put λ=d/R≤1/2, β=λ/(4−2λ), η=(4−λ)/(40−17λ), and S(b)=Σ_(i<d)(1+βi/d)b_i. At A_i=2R−d−1+i, the potential's weighted deduction gives positive ordinary coefficients (5/6)A_i+R+1 for w_i and 2(R+s)+i for v_i, with loss at most (1/3)ΣA_i+5R/3. The former coefficient dominates R(8/3−5λ/6)(1+βi/d) by 5/6≥(8/3−5λ/6)/(4−2λ). The latter is exactly R(4−2λ)(1+βi/d)−2. Consequently

    ΣS_ord−ΣT ≥ R[(8/3−5λ/6)S(w)+(4−2λ)S(v)−d(2/3−λ/6)]−2d−5R/3.

An equality has ΣS_ord−ΣT≤(d+5)log₂(d+5). Thus at least one of S(w),S(v) is ≤ ηd+log₂(d+5)+1 for d≥3 (R≥2d+2). Smaller d satisfy the final count trivially. For a fixed c there are at most two a for each v: F mod8 separates the two odd classes, and within either class its 2-adic difference valuation is ν₂(a−a')+1. Each w determines a uniquely. The preceding paper's relation x=7+2^s a gives no additional uncounted exceptional bits. Hence count the low-cost w once and the low-cost v at most 194 times, not assuming independence.

Tilt a low-cost word by 2^(−3S). The exponential rate of the count is at most

    3η + [log₂(9/8)+log₂(1+2^(−3(1+β)))]/2.

Indeed log₂(1+2^(−3t)) is convex, so the chord between its two endpoints bounds the sum on the d sites, with an excess <1 in the full sum from using i/d rather than midpoint samples. The derivative of the displayed rate in λ equals 84/(40−17λ)²−6/[(4−2λ)²(1+2^(3(1+β)))], which is nonnegative: 126(4−2λ)²≥(40−17λ)² follows by checking endpoints of the positive square-root linear forms. The maximum at λ=1/2 is 1/3+(1/2)log₂[(9/8)(1+1/(8√2))]<12/25; the strictly larger 7839/6400 in the logarithm satisfies 7839^75<2^22·6400^75. Including the tilt threshold, the chord endpoint and both word counts contributes at most 195·16(d+5)^3, as claimed.

Independently, writing t=popcount(w), u=popcount(v), the necessary area inequality in the cited article for w can be increased by 2(R+s)u+u(u−1)/2 from the third word. If t,u≥d/9, monotonicity permits replacing both by d/9. At R=2d its main quadratic coefficient is (11/81+126/9−14)/12=11/972; the remaining linear terms have absolute size ≤5d. It grows with R for d≥2^26, and already exceeds the factorial loss there. Smaller d are covered by the previous hundred-million theorem. Every surviving original high-word candidate thus has t<d/9 or u<d/9. Given any fixed h≥2 low bits of w, the corresponding F(a) mod 2^(h+1) is fixed, so the same simple union bound counts at most 195 Σ_(j<d/9) binom(d−h,j) completions. This subsidiary bound holds even with an adversarial prefix.

The replay exhausts 32,764 odd words and 196,584 literal weighted comparisons, separately checking the bounded fibers. This and the entropy estimate are mathematical necessary conditions, not complete registered proofs.
