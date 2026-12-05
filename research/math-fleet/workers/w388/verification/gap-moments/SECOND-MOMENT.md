# Second moments when a prime is added to a wheel

Let P be a positive period, let q be a prime coprime to P, and list the gaps between consecutive residues coprime to P in cyclic order as g_0,...,g_(m-1). Write S for the sum of the squares of those gaps and C for the sum of the products g_i g_(i+1). All subscripts below are cyclic. Let S' refer to the period qP.

Expanding the square of each new gap gives the exact identity

    S' = q S + 2 C + 2 Σ_i Σ_{k≥2} g_i g_(i+k)
                             · 1[q divides each of g_(i+1),...,g_(i+k-1)].

Across q copies, each old gap contributes its square q times. For two old gaps k positions apart, their product appears when the k intervening old units are all removed. For k=1 this happens in exactly one translate because P is invertible modulo q. For k≥2 it happens in exactly one translate if their residues agree, which is the divisibility condition in the sum. Among any m+1 consecutive old units, the first and last differ by P and cannot both be divisible by q. Thus a cross term can have k=m, but never k>m. This argument also covers a one-element old wheel.

If no old gap is divisible by q, the correction vanishes. If every run of deletions has length at most two, it equals 2 times the sum of g_(i−1)g_(i+1) over q-divisible g_i. In the setting 6 divides P and G(P)<4q of DivisorBarrier.lean, each such g_i equals 2q. The global maximum can be sensitive to the correction even when very few joins contribute.

For A=mS/P² and A'=(q−1)m S'/(qP)², Cauchy applied to the m numbers g_i+g_(i+1) gives m(S+C)≥2P². Positivity of the correction implies

    m S' ≥ (q−2)m S + 4P²,
    A' ≥ (q−1)((q−2)A+4)/q².

For consecutive primorials write D=max(0,4/3−A). The inequality gives D'≤(1−1/q)(1−2/q)D+4/(3q²). Iterating from any fixed prime, the initial contribution vanishes by divergence of the sum of reciprocal primes. The sum of the remaining errors is at most the tail of Σ4/(3q²), which tends to zero as the starting prime increases. Hence liminf A ≥ 4/3. This elementary lower estimate concerns the wheel transition. Hooley's limiting exponential distribution yields the stronger liminf A≥2 by truncating the square before taking limits. General moment estimates for reduced residues are classical. Sources are [Hooley (1965)](https://publi.math.unideb.hu/paper/2953) and [Montgomery and Vaughan (1986)](https://annals.math.princeton.edu/1986/123-2/p04).

The executable census checked the whole identity, including its numerical correction, for 384 extensions of squarefree periods; 63 had a positive correction. In ascending prime order it evaluated the full 23# wheel, containing 36,495,360 gaps, by streaming gap endpoints. The Lean file states the algebraic block partition identity and its consequence once the two phase counts are supplied. The cyclic counting proof and the asymptotic argument above are mathematical derivations. The registered maximum-gap asymptotic order remains open.
