# Gaps in the possible exponents of 53

Suppose that 53 is the unique odd prime that divides a unitary perfect number n at least twice. Fix any nonnegative integer k. The formal target concerns the odd integers t for which the exponent of 53 in n could be 2ᵏt.

**Theorem.** Given positive M and any bound B, there is an odd integer d > B coprime to M such that no odd multiple of d can be such a t. Moreover, for every odd a, every positive even step s, and every block length L, there are arbitrarily large j for which all L integers a + s(j+i), 0 ≤ i < L, are impossible as cofactors at level k.

### Choosing the obstructing prime

Put K = 2ᵏ⁺¹. Let P be the product of 53 and all prime factors of M other than 2 and 3, with each factor included once. Choose q in the simultaneous residue classes

- q ≡ K + 1 modulo 2K,
- q ≡ 8 modulo 9,
- q ≡ 2 modulo P.

The moduli 2K, 9 and P are pairwise coprime, and each residue is a unit. The Chinese remainder theorem produces one reduced residue class. Dirichlet's theorem supplies a prime q in it larger than K(B+1)+1. Then d = (q−1)/K is odd and exceeds B. If an odd prime factor p of M divides d, then q ≡ 1 modulo p. The chosen classes give q ≡ 2 modulo p, including when p = 3. Therefore d is coprime to M.

Since 53 ≡ 1 modulo 4, quadratic reciprocity gives (53/q) = (q/53) = (2/53) = −1. Euler's criterion yields 53^(2ᵏd) ≡ −1 modulo q. This congruence persists when the exponent is multiplied by any odd u. If 2ᵏdu were the exponent of 53 in n, q would divide 53^(2ᵏdu)+1 and hence 2n. The prime q is odd and differs from 53, so it would occur exactly once in n. Its unitary divisor-sum component q+1 would then divide 2n. The congruence q ≡ 8 modulo 9 forces 9 to divide n, contradicting the assumption on 53.

### Why this yields long gaps

Suppose a congruence class x ≡ R modulo C already ensures that the first l terms x, x+s, …, x+(l−1)s are impossible, with s dividing C and R ≡ a modulo s. Choose a new forbidden divisor d coprime to C. The Chinese remainder theorem allows the additional congruence x ≡ −ls modulo d, while preserving the old class. The next term x+ls is an odd multiple of d, so it too is impossible. Starting with modulus s and iterating gives a full congruence class of starts for each length L. The class contains starts as far along the original progression as desired.

This conclusion allows other values of t to survive and supplies no uniform bound on the exponent of 2 in n. The [Lean source](../../../lemmas/CoprimeCofactorObstructions.lean) contains the prime selection, the reciprocity argument, the application to n and the long-gap theorem.
