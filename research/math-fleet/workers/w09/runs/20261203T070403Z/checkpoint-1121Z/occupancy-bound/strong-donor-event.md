# A quantitative lower bound for the common occupancy donor

Let n ≥ 4, m = n−1 and r = 2m. Throw r independent uniform balls into m boxes with occupancy vector K. Let B_h be the sum of the h smallest occupancies. Write E for the event B_h ≤ 2h(h−1)/n for every 1 ≤ h ≤ m−1.

**Theorem.** For every n ≥ 2501, P(E) > 3/8. If the original experiment uses n boxes and the distinguished minimum box must be empty, the probability of that restriction together with E is greater than 1/20.

## Four exact tests

Set H_j = Σᵢ(j−Kᵢ)₊. Sorting gives B_h = max_{j∈ℕ}(hj−H_j). For any j the sum of the deficits of the h smallest coordinates is at least hj−B_h, and choosing j at the h-th smallest coordinate gives equality. Therefore E requires and is implied by

    H_j ≥ max_{1 ≤ h ≤ n−2} [hj−2h(h−1)/n]      for every integer j ≥ 0.

For j = 1,2,3 this maximum is taken over integer h nearest to (nj+2)/4 after clamping to [1,n−2]. An equivalent integer threshold is the ceiling of this maximum. The continuous upper bound is

    T_j = nj²/8 + j/2 + 1/(2n).

For j ≥ 4 the maximum is attained at h = n−2, where it equals

    (j−2)n + 10−2j−12/n = jm−r + 8−j−12/n.

Taking h=m−1 in the original condition requires L=maxᵢ Kᵢ ≥ ceil(8−12/n). Conversely, this maximum test implies all the j ≥ 4 inequalities, since H_j=jm−r+Σᵢ(Kᵢ−j)₊ and Σᵢ(Kᵢ−j)₊ ≥ L−j. The j=0 test is automatic. Thus the three exact low thresholds and the maximum test characterize E in every dimension under consideration.

## The low thresholds

Let m ≥ 2500 and p_k = P(K₁=k), for K₁ distributed as Bin(2m,1/m). Using log(1−x) ≥ −x/(1−x) gives

    e⁻²(1−2/2499) ≤ (1−1/m)^(2m) = p₀ ≤ e⁻².

Together with 7.38 < exp(2) < 7.39 this gives .1352 < p₀ < .136. From p₁/p₀=2m/(m−1) and p₂/p₀=m(2m−1)/(m−1)², we have p₁,p₂ ≥ 2p₀ and upper bounds p₁ < .273, p₂ < .274.

For distinct boxes and a fixed j, the deficits (j−Kᵢ)₊ have nonpositive covariance. Conditional on K₁=s, K₂ has law Bin(2m−s,1/(m−1)). Its expected deficit increases with s, as seen by coupling the remaining draws. The first deficit decreases with s. The covariance of oppositely monotone functions of one variable is nonpositive, by taking an independent copy and expanding their product of differences. Consequently Var(H_j) ≤ m Var((j−K₁)₊).

The first and second moments of the single deficit are finite sums over k<j. For j = 1,2,3, the respective first moments are p₀, 2p₀+p₁, 3p₀+2p₁+p₂. The second moments are p₀, 4p₀+p₁, 9p₀+4p₁+p₂. They give the following bounds. All decimals here denote exact rationals.

| j | Lower bound on E H_j/m | Lower bound δ on (E H_j−T_j)/m | Upper bound v on Var(H_j)/m |
| --- | --- | --- | --- |
| 1 | .1352 | .0099 | .118 |
| 2 | .5408 | .0400 | .530 |
| 3 | 1.2168 | .0900 | 1.120 |

For the third column, T_j/m = j²/8 + (j²/8+j/2+1/(2n))/m, whose maximum occurs at m=2500. Cantelli's inequality bounds the probability of H_j<T_j by v/(v+mδ²). At m=2500 the three bounds are 4720/14521, 53/453, and 112/2137. They all decrease with m.

## The maximum

For m≥2500 the eight factors in p₈/p₀ = (1/8!)∏_{k=0}⁷ (2m−k)/(m−1) all exceed 1.997, so p₈ > .1352(1.997)⁸/8! > .00084. For any set of boxes S and i∈S, conditional on Kᵢ=s, the event that all boxes in S except i have occupancy <8 has probability increasing in s. This again follows by coupling the 2m−s uniform draws among the remaining boxes. The indicator of s<8 is decreasing. The same covariance argument gives

    P(all counts in S < 8) ≤ P(Kᵢ < 8) P(all counts in S except i < 8).

Iterating, P(L<8) ≤ (1−p₈)^m ≤ exp(−.00084m) ≤ exp(−2.1) < 1/8.

The union bound now gives

    P(Eᶜ) ≤ 4720/14521 + 53/453 + 112/2137 + 1/8 < 5/8.

When throwing into n boxes, conditioning that the distinguished box is empty gives the m-box experiment above. The probability of the conditioning is (m/(m+1))^(2m) ≥ e⁻² > 2/15 by log(1+1/m) ≤ 1/m. Hence the joint probability exceeds (3/8)(2/15) = 1/20.

## Small sizes and scope

E is feasible for every n≥4. Placing all balls in one box makes B_h zero throughout. The maximum threshold equals 5 at n=4, 6 at n=5,6, 7 at n=7,…,12, and 8 from n=13 onward. Exact enumeration of occupancy partitions gives P(E)=39/729 at n=4 and approximately .00276665 at n=13. The 3/8 lower bound therefore cannot extend to every small n.

The script `check.py` verifies all numerical constants using rational arithmetic and Taylor series bounds. Running `python3 check.py 20` reproduces `small-certificate.jsonl`. The enumeration counts labeled box and ball assignments exactly, independently compares the two event definitions on every occupancy partition, and confirms the total mass m^(2m). The decimal probability column is for display only. This proof supplies a donor-mass estimate. The coefficientwise comparisons that use that mass are separate results.
