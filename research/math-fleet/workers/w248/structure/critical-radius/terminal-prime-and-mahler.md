# Diameter population, rational irreducibility and height

For every original level n≥3 divide Pₙ by its full factor (1+z)^e, where e is determined by the exact unit-circle classification cfd6e76183c2ffb5f45d5cc67113e9842fd7f11a. The remaining integral polynomial has at most Ω(g_D) nonconstant irreducible rational factors counted with multiplicity. Here D is the actual diameter and Ω counts prime factors with multiplicity. Indeed each primitive irreducible factor can be given positive leading coefficient. Constant term one permits no integer content or scalar denominator. A factor of leading coefficient one would produce an algebraic integer root, already ruled out. Therefore each leading coefficient is at least two and their product is exactly the last sphere population g_D.

Whenever g_D is prime the remaining polynomial is **irreducible over ℚ**, and all its zeros are simple and form one Galois orbit. In particular this holds whenever there are precisely two diameter vertices. Among the 1023 exactly tabulated levels it applies to 331 levels: 329 last spheres have size two, and the other two prime terminal populations are 11 at n=50 and 5 at n=52. In 183 cases P itself is irreducible, in 146 cases the simple factor z+1 must be removed, and at n=4,8 the double factor must be removed. The attached CSV gives the exact degree at every such level, derived from 27769147d7fb329dddb1671e58eda862e7a092c1. The criterion does not assume any unproved infinite family of prime terminal populations.

## An explicit positive lower height

The Mahler measure M(Pₙ) satisfies

    liminf (log M(Pₙ))/log n > 0.00021.

This holds at all levels, with no condition on g_D and no conjectural circle law. Let L=log n, q=(√5−1)/2, F(w)=Pₙ(q(1+w/L))/Pₙ(q), and let N(r) count its zeros in |w|≤r. Write J(r)=∫₀ʳN(u)du/u. As in the proof of ea725d612b011049693a446247a3f3c29c1e8f4a, F(0)=1, and the diameter is at most 50L for all sufficiently large n. Jensen gives 0≤J(r)≤50r at *all* r and N(r)≤J(er)≤50er.

Choose λ=0.008, η=0.4, δ=0.002 and t=λL. The original q-tilted radius has uniformly positive probability in every fixed positive-length subinterval of (0,5.3373)L. Evaluating the expectation F(t) on an interval next to 5.3373L, and F(−t) on an interval next to zero, gives

    liminf [log F(t)+log F(−t)]/t ≥ 5.3373·log(1+λ)/λ.

For every real t in this range the two-point product gives the upper bound

    log F(t)+log F(−t) ≤ ∫₀^∞ 2t² N(r) / [r(r²+t²)] dr.

Each root contributes log(1+t²/|w_j|²) to the integral, which dominates log|1−t²/w_j²|. For 0<r<δt insert N(r)≤50er to bound its contribution by 100eδt. For δt≤r≤ηL insert N(ηL); its coefficient is at most log(1+δ⁻²). Beyond ηL use N(r)≤50L, giving at most 50L log(1+(λ/η)²). Consequently

    liminf N(ηL)/L ≥ [5.3373 log(1+λ) − 100eδλ
                        − 50 log(1+(λ/η)²)] / log(1+δ⁻²).

Every counted zero of P lies in |z|≤q(1+η)<1. Since its constant term is one, log M(P) is the sum over all its roots inside the unit disk of log(1/|z|). Multiplying the last lower bound by −log(q(1+η)) gives a number strictly between 0.0002117 and 0.0002118. In particular the lower bound forces a positive proportion of zeros, counted with multiplicity, in this fixed disk strictly inside the unit circle.

The elementary upper estimate M(P)≤P(1)=|SL₂(ℤ/n)|≤n³ follows from Jensen or by integration of the pointwise bound on the circle. In the prime-terminal family (if n grows there), the noncyclotomic factor has degree ≤50L, and its logarithmic Weil height is log M(P) divided by its degree. Thus the liminf of the height of each conjugate on any such infinite subsequence is at least 0.00021/50. The reciprocal roots in the same family are algebraic integers of prime absolute norm. At these levels the mesoscopic zero counts in ea725d612b011049693a446247a3f3c29c1e8f4a also count *distinct* zeros for disks around q, because the only removed factor is supported at −1.
