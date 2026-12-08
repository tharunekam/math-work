# Simultaneous one-fifth, one-third and square-root logarithmic prime-free windows

Fix any finite set H of eligible original offsets F_i+F_j², a reduced arithmetic progression a mod Q, and an integer J≥1. There are c>0 and arbitrarily large prime roots m≡a (mod Q) with all of the following properties simultaneously. The threshold for displacement exponent α is R_α(m)=exp(c(log m)^α). In each assertion the residual is m²−d for a nonzero signed displacement d=v−h with v,h eligible and v≡h mod 2.

1. At **every original offset** h≤2m, any candidate with |d|≤R_(1/5)(m) has at least J distinct proper prime factors.
2. At **every original offset** h≤2m, every axis candidate with |d|≤R_(1/3)(m) has at least J distinct proper prime factors.
3. At all the **prescribed offsets** h∈H, every candidate of either type with |d|≤R_(1/3)(m) has at least J distinct proper prime factors.
4. At all h∈H, every **axis candidate** with |d|≤R_(1/2)(m) has at least J distinct proper prime factors.

Thus the simultaneous square-root logarithmic obstruction at every specified offset applies to genuine prime roots, includes Fibonacci-square offsets, and can be imposed in any fixed reduced prime progression, including any of the explicit highly selective axis-index classes. The all-offset one-fifth exponent originated in the earlier W47 full-shell result. The point of the extension is the two larger exponents at the *same* roots with simultaneous multiplicity, and their different unbounded quantifiers.

## Three sparse dictionaries

Take an auxiliary parameter T→∞ and B_1=exp(T^(1/5)), B_2=exp(T^(1/3)), B_3=exp(T^(1/2)), rounded up. For the smallest radius list every eligible signed displacement from all pairs of unrestricted shifts. There are O((log B_1)^4): the nonaxis height theorem 079fe63b13db134f460205bf0e910b403a0fe63e bounds every representing term by 27444067 B_1; for axes the larger ordinary term is ≤3B_1 or larger squared term ≤2B_1 by the minimum-gap estimates. Include both signs.

For the middle radius take all axis magnitudes of either type and both signs, together with every same-parity v−h of magnitude ≤B_2 with h∈H. Each homogeneous axis has two indices of size O(log B_2). For fixed h, v≤h+B_2 directly bounds both indices by O_H(log B_2). Thus there are O_H((log B_2)^2) entries. For the final radius retain only axis displacements possible at a member of H. The complete global classification at 1283452d9153d950d13e103492d14097ab62c3a5 and d1d8b6c2f8eb7bf30b8b61b34601cbf534403c0f puts all such alternatives into finitely many ordinary or squared Fibonacci lines and a finite exception set. Hence there are O_H(log B_3) entries. Write these three cardinality bounds as K_i≪_H(log B_i)^(e_i), with e_i=4,2,1. Their **weighted costs** all satisfy K_i log B_i≪_H T. Remove zero and duplicate entries if desired.

## Assigning distinct proper divisors in an arbitrary prescribed progression

For each group choose by Bertrand's postulate a prime ℓ_i between 4B_i and 9B_i. For large T this exceeds every |d| in its group, exceeds 2JK_i and is coprime to 8d. For each of the JK_i labels (d,j) assign a different integer u from 1 to JK_i. By CRT the two congruences

    q≡1 (mod 8|d|),         q≡−u (mod ℓ_i)

specify a reduced class. Linnik's least-prime theorem supplies an odd prime q in it with ℓ_i/2<q≪(8|d|ℓ_i)^A≪B_i^C, for absolute constants A,C. The lower bound follows from the least nonnegative representative modulo ℓ_i. This ensures q>2B_i and for large T q is coprime to the prescribed Q. Distinct labels give distinct q in each group. The ranges of q for different groups are disjoint for large T, because every fixed power of B_i is o(B_(i+1)). Quadratic reciprocity and the supplementary laws give (d/q)=1: q≡1 modulo 8 and every odd prime dividing |d|, with q∤d. Choose any nonzero square root a_q of d modulo q. Congruences m≡a_q force q|m²−d. Each designated q cannot divide the residual at a *different* signed displacement of its own group, since q>2B_i. In particular divisors assigned to the final group are private across all three groups after identifying equal displacements.

Choose an auxiliary prime R between 2(max q+B_3+Q+2) and twice that number. Impose m≡−1 modulo R, the prescribed m≡a modulo Q, and every separate m≡a_q modulo q. These moduli are coprime and the resulting class is reduced. Every positive prime in the class is at least R−1, so every designated divisor is proper in every positive m²−d under consideration. The log of the entire modulus is bounded by

    log Q + log R + O(J Σ_i K_i log B_i) ≪_(Q,H,J) T.

Apply Linnik a second time to this single reduced class. It gives a prime m with log m≤C_0 T; the new lower bound m≥R−1 tends to infinity. Choose c positive small enough that exp(c(log m)^α)≤B_i for the three corresponding exponents. Fixed original offsets eventually satisfy h≤2m and m²+h>450. This proves all four assertions. The central m² is independently composite. Primality beyond these restricted windows remains unresolved.

The only external analytic input is Linnik's uniform polynomial bound for the least prime of a reduced residue class. T. Xylouris, “On the least prime in an arithmetic progression and estimates for the zeros of Dirichlet L-functions”, Acta Arithmetica 150 (2011), 65–91, https://doi.org/10.4064/aa150-1-4 . No explicit numerical Linnik exponent is required. This is a written unbounded theorem, separate from the finite Lean and primality receipts.
