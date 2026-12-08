# Size of the base-nine covering modulus

Consider W105's construction of represented integers whose least second restricted root is 3125. Let E be the first-exponent cutoff, and let M(E) be its combined coordinate modulus. Fix any positive integer d. If L₁(t) = log t and Lᵢ₊₁(t) = log Lᵢ(t), then for all sufficiently large E,

    log M(E) = O_d(E / (L₁(E) ··· L_d(E))).

This holds for every choice of eligible successors. The implicit constants can depend on the finite set of source primes and on d. The estimates concern the constructed family. The catalog conjecture asks for a representation of every integer greater than one.

## A congruence shared by all successor primes

Take a prime p congruent to 3 modulo 4. The number (3ᵖ + 1)/4 is 3 modulo 4, so it has a prime divisor q congruent to 3 modulo 4 with odd valuation h. For example, this follows by multiplying the prime powers in its factorization modulo 4. This q is odd, is different from 3, and divides 3ᵖ + 1. Its exact valuation in 9ᵖ − 1 is also h, since any common divisor of 3ᵖ + 1 and 3ᵖ − 1 divides 2. The order of 9 modulo q divides p. Order one would imply q divides 8, so the order is p.

Put z = (3^((p+1)/2) − 1)/2. Direct multiplication gives

    4(z² + z + 1) = 3(3ᵖ + 1).

Thus z³ is 1 modulo q. Also z is different from 1 modulo q, since otherwise q would divide 3. The order of z is exactly 3. It follows that q is 1 modulo 3, hence 7 modulo 12. For p > 3 the pairwise coprime integers 2, 3 and p all divide q − 1. In particular q ≥ 6p + 1 at every step of all 43 moving chains. No successor can be one of the finite offset blockers, all of which are 11 modulo 12. The stationary source 11 is excluded in the same way.

## The last predecessor controls the whole modulus

Write a single row's successive vertices q₀, q₁, … and its initial period m. Stop at the first index j for which

    m q₀ ··· qⱼ > 2E.

If j ≥ 1, let P = qⱼ₋₁. By minimality, m q₀ ··· qⱼ₋₁ ≤ 2E. At a nonsource vertex qᵢ with predecessor r, both qᵢʰ and qᵢ divide the positive integer (3ʳ + 1)/4. Each is at most 3ʳ, hence qᵢ^(h+1) ≤ 3^(2r). Since h ≥ 1 this also gives qᵢ ≤ 3ʳ. Thus the logarithm of the product of all nonsource moduli in this row is at most

    2 log(3) (q₀ + ··· + qⱼ₋₁) ≤ (12/5) log(3) P.

The geometric-series bound uses qᵢ₊₁ ≥ 6qᵢ. For j = 0 the nonsource product is empty. All source moduli are fixed squares, including the stationary modulus 121. The modulus for the finite blockers, 8 and 81 is also fixed.

## An effective finite-depth bound

Define U₀(S) = S and Uₐ₊₁(S) = 3^(Uₐ(S)) for integers S ≥ 1. Suppose j ≥ d+1. For every S ≥ 1 the last predecessor satisfies the alternative

    P ≤ U_d(S)   or   Sᵈ P ≤ 2E.

Indeed, if P > U_d(S), then qⱼ₋₂ > U_{d−1}(S), down to qⱼ₋₁₋d > S, by qᵢ₊₁ ≤ 3^(qᵢ). These d distinct preceding factors, together with P, occur in the pre-crossing product. Their product is at most 2E. For j ≤ d and j ≥ 1 one instead has P ≤ U_{d−1}(q₀). In particular this reasoning is uniform over the successor choices.

To retain the gain from each logarithm separately, use qᵢ ≥ log₃(qᵢ₊₁) at each of the d predecessor positions. For sufficiently large P their product is bounded below by a positive constant depending only on d times L₁(P) ··· L_d(P). Therefore

    P L₁(P) ··· L_d(P) = O_d(E).

If P ≥ √E, then L₁(P) ≥ L₁(E)/2, and for each fixed later iterate the ratio Lᵢ(P)/Lᵢ(E) is bounded below away from zero for large E. If P < √E, use √E · L₁(E) ··· L_d(E) = o(E). Either case gives the claimed bound on P. Rows with at most d predecessors contribute a bounded amount by the preceding tower estimate. Summing over the 43 moving rows and adding the fixed moduli proves the stated bound on log M(E).

## Consequence for the number of represented integers

Let N(X) count the integers X < n < 2X congruent to 7 modulo 8 whose least second restricted root is exactly 3125. Take E minimal with 9ᴱ > 2X. The coordinate construction and the collision estimate give N(X) ≫ X / (M(E)² (1+log X)) for large X. Substitution yields, for each fixed d and a constant C_d,

    N(X) ≥ X exp(−C_d log X / (L₂(X) ··· L_{d+1}(X)))

for all sufficiently large X. This refines the previously obtained X^(1−ε) bound for every fixed ε > 0. It does not give a positive-density estimate.

The construction, covering and collision proofs used here are in [the 3125 construction](least-second-3125.md) and [the dyadic counting argument](dyadic-abundance.md). This note is a mathematical proof on the research branch. A Lean certification of the quantitative counting statement remains outstanding.
