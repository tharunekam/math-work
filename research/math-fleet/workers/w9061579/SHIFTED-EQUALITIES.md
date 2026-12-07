# Exact shifted equalities in every prescribed congruence class of zero

Put T(n)=n(n+1)/2, F(n)=D(T(n)), and let b_N(v) count the ordinary positive integers n≤N such that F(n)+v equals a triangular integer. Write g(n)=2/√(8F(n)+1) and r_M(z)=½·#{j mod 2M:T(j)≡z mod M}.

**Theorem.** Fix M=10^k m, k≥1, gcd(m,10)=1. For 1≤θ<2 let H=⌊N^θ⌋. Then the actual integer shifts 0≤v<H divisible by M satisfy

    (M/H) Σ_{0≤v<H, M|v} b_N(v)
      ∼ (1−θ/2) A·10^k p_k · log₁₀ N.

The normalization M/H and the reciprocal of the actual number of shifts are asymptotically identical. Here A and p_k are the rigorously determined real and decimal factors from [the weighted local-count theorem](REAL-LOCAL-MASS.md). In particular, at θ=1 the limiting ratio to log₁₀ N tends as k→∞ to a number between 6.2050945010 and 6.2050946332. This is an average of **exact shifted equalities** in the integers.

**Proof.** The inverse triangular function is J(z)=(√(8z+1)−1)/2 for z≥0. Interchanging the sums, each n contributes the number of integers j in [J(F(n)),J(F(n)+H)) with T(j)≡F(n) mod M. The relevant residue classes have period 2M. Interval counting therefore gives

    r_M(F(n)) [J(F(n)+H)−J(F(n))]/M + O(M).

The endpoint conventions include the zero shift and include j=0 when appropriate. After multiplying by M/H the accumulated error is O(M² N/H)=O_M(1). Thus it suffices to sum r_M(F(n)) times the divided difference w_H(z)=[J(z+H)−J(z)]/H at z=F(n).

Concavity gives 0≤w_H(z)≤2/√(8z+1), and w_H(z)≤J(H)/H≪H^(−1/2). The indices up to √H contribute only O_M(1). The [weighted local-count theorem](REAL-LOCAL-MASS.md) applied at both endpoints now bounds the limsup by (1−θ/2) A·10^k p_k after division by log₁₀ N.

For the lower bound fix ε>0 with θ/2+ε<1 and retain only indices n≥N^(θ/2+ε). Within every base-ten decade omit fixed neighborhoods of relative radius η around the finitely many repdigit centers used in the real integral. On the retained portion the repdigit-distance estimate gives F(n)≥c_η n² uniformly, so H/F(n)→0 there. The mean value theorem or the square-root identity now gives w_H(F(n))/g(n)→1 uniformly. The decade limit for the truncated weight is A_η·10^k p_k, where A_η→A as η→0. Summing the complete decades (two partial boundary decades cost at most O_M(1) in the local weight) gives a liminf at least (1−θ/2−ε) A_η·10^k p_k. Let η and ε tend to zero. Positivity of the local factor gives the equivalence.

The same leading coefficient at θ=1 holds for H=⌊N/h(N)⌋ whenever 1≤h(N)=o(log N). Indeed the rounding error O_M(h(N)) is o(log N), log √H is asymptotic to (1/2)log N, and the previous upper and lower estimates apply unchanged. For example the shifts can be restricted to v≤N/√log N.

**Consequences.** For every fixed integer Q>0 and every prescribed B, there are arbitrarily large positive multiples v of Q for which at least B distinct positive indices n give an exact value F(n)+v=T(j). Choose k≥1 and a coprime-to-ten m such that Q divides 10^k m. For θ=1, deleting any fixed finite list of v changes the normalized sum by only O_M(1), since b_N(v)≤N, whereas the mean diverges. The same holds after discarding finitely many initial n, whose contribution to each b_N is bounded uniformly. In particular one can choose increasing shifts v_i divisible by i!, with at least i distinct coincidences at indices exceeding i. These shifts converge to zero modulo every fixed integer. The varying shifts do not establish an infinite family at the specific shift v=0 asked for in A087597.
