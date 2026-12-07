# A summable bound using the best divisor and the sizes of all remaining primes

Fix x in (0,1). In a dyad H=2ʲ let L=log H and h=log L. Take every squarefree positive successor label m whose largest prime is at most 2H and for which H<T_m≤2H, where T_m=1/(φ(m)/m−x). Use the usual potential

    U_m=(log m/log T_m + 1/4) T_m / [m(log T_m)²].

The following part of the potential has a finite total over all dyads, without any differentiability or rationality hypothesis on x.

Take λ=L/h² for sufficiently large H. Set w_p=min(1,λ/p), Z=∏_{p≤2H}(1+w_p). For each divisor b|m with b≤2H assign the penalty P(b)=1 if b≤√H. Otherwise let i be the least positive integer with b≤2ⁱ√H and put P(b)=4ⁱ(i+1)². Define

    S_H(m)=max_{b|m, b≤2H} [ log b − log P(b) + Σ_{p|m/b} min(log p,log λ) ].

Then

    Σ_j  Σ_{m in the dyad, S_H(m)≥L+log Z} U_m  < ∞.

The chosen divisor can depend on the whole prime factorization. The height and the cubic moment of the predecessor can be arbitrarily large. The cost log Z is O(L/h); the truncation is at log λ=h−2log h. All prime sizes enter together, and a divisor larger than √H can also be used, with the specified penalty.

## Proof

For each counted label choose one maximizing divisor b and write s=m/b. For fixed s, different choices of m give different b. The remaining Euler ratio R_s=φ(s)/s is at least R_m≥x. All R_b must belong to a single interval of length at most 1/(xH), since R_m=R_s R_b. Two distinct squarefree b have distinct Euler ratios: after canceling common factors, the largest prime in the symmetric difference cannot divide the decremented factors of any other remaining prime. Their rational denominators are at most b.

Among all b≤√H this gives at most O_x(1) choices, by spacing at least 1/H. In the band 2^(i−1)√H<b≤2ⁱ√H the spacing is at least 1/(4ⁱH), giving O_x(4ⁱ) choices. Thus for every fixed s the sum of 1/P(b) over its chosen insertions is at most C_x(1+Σ_{i≥1}(i+1)⁻²). This single uniform constant handles all divisor scales.

Write w(s)=∏_{p|s} w_p. The sum in S_H is log(s w(s)). On the selected set, b s w(s)≥H Z P(b), so H/m≤w(s)/(ZP(b)). Since b≤2H, the remaining height factor in U_m is O(1+log s/L). Summing insertions first gives a dyadic potential bound

    C_x/(L² Z) · Σ_{s squarefree, P⁺(s)≤2H} w(s)(1+log s/L)
    = C_x/L² · [1 + L⁻¹ Σ_{p≤2H} log p · w_p/(1+w_p)].

The product identity is exact and retains the logarithmic height weight. As w_p≤λ/p, the prime sum is O(λL) by Σ_{p≤2H}(log p)/p=O(L). Summing O_x((1+λ)/L²) over dyads gives convergence, because Σ_{j≥3}1/[j(log j)²] is finite. Also log Z≤λΣ_{p≤2H}1/p=O(λ h)=O(L/h). The same argument allows any deterministic λ(H)≥1 with Σ_j λ(2ʲ)/j² finite.

For example, labels possessing a divisor with 0.42L≤log b≤0.5L and at least 0.60L/h distinct other prime divisors exceeding L/h² have finite total potential, independently of all remaining primes. More generally any fixed excess over one in the sum of those two normalized quantities suffices. Smaller primes make an additional positive contribution according to their actual logarithms.

Subtracting this finite contribution preserves any divergent short-successor excess forced by a finite positive derivative. The proof leaves labels whose optimized score stays below the threshold; it does not decide the derivative in that remaining range. [Prior half-rank result](escaping-height-rank-filter.md) · [Successor potential](real-successor-prime-excess.md)
