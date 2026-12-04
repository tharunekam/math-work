# Exact triangular inputs and triangular digit differences at every prescribed modulus

Let T(n)=n(n+1)/2 and let D be the integer read from the absolute differences of adjacent decimal digits, as in the canonical statement. For every modulus M≥1 there are infinitely many distinct *ordinary integer triangular inputs* m=T(n) whose digit difference D(m) is congruent to a triangular number modulo M. Both m and D(m) are unbounded. The construction can satisfy any finite collection of moduli simultaneously. It is not the root theorem: the new input depends on the modulus, and the output need not be triangular in the integers.

## An exact many-block identity

Choose t≥1 integer exponents e₁<⋯<eₜ so that all numbers 0,eᵢ,2eᵢ,eᵢ+eⱼ (i<j) are distinct and separated by at least four. Put Xᵢ=10^{eᵢ}, U=ΣXᵢ, V=ΣXᵢ², n=18(1+U), m=T(n). Expanding gives

    m = 171 + 333 ΣXᵢ + 162 ΣXᵢ² + 324 Σ_{i<j} XᵢXⱼ.

Each three-digit block is separated by at least one zero. Writing differences with both bordering zeros gives the strings 0·333·0 → 3003, 0·162·0 → 1542, and 0·324·0 → 3124. Multiplying D by ten accounts for the lower boundary digit position. The bottom block 171 has no digit below it and has a zero above: it contributes 1660 to 10D, as 0171 has differences 166. The highest block 162 has no zero above it, so subtract 1000Xₜ². Additivity of these disjoint digit contributions gives exactly

    10D(m) = 1660 + 3003U + 1542V + 1562(U²−V) − 1000Xₜ²
           = 1660 + 3003U + 1562U² − 20V − 1000Xₜ².

Several distinct sparse search parameters remain; the identity has no fixed common-discriminant assumption. It reduces a positive solution *in this family* to an ordinary square:

    5(8D(m)+1) = 6645 + 12012U + 6248U² − 80V − 4000Xₜ².

A square root of 8D+1 is odd and gives a triangular output. This criterion does not assert one exists for any given parameters.

## The local theorem

Write M=2ᵃ5ᵇq with gcd(q,10)=1. Take t=q (also when q=1). Choose N≥max(a,b)+2 divisible by the multiplicative order of 10 modulo q (any N suffices for q=1), with N≥4, and set eᵢ=N3^{i−1}. Sums needed above are unique by the base-three representations with one or two unit digits, or a single digit two. They differ by at least N. Modulo q all Xᵢ=1, U=V=t=0, Xₜ=1; the identity gives 10D≡660, so D≡66=T(11) modulo q. Modulo 2ᵃ5ᵇ, the individual terms carrying Xᵢ are divisible by 10ᴺ even after dividing once by 10, and D≡166 there.

Every integer is triangular modulo 2ᵃ: an integer of the form 8D+1, congruent to 1 modulo 8, has a square root modulo 2^{a+3}. This follows by induction: at level j≥3 the two odd lifts y and y+2^{j−1} differ in square by 2ʲ modulo 2^{j+1}. For odd y lift, the index z=(y−1)/2 has T(z)=(y²−1)/8≡D modulo 2ᵃ. Modulo 5, 8·166+1=1329≡4 has a nonzero root; the ordinary one-step linear lift of y² via its nonzero derivative 2y gives a root modulo every 5ᵇ. There is consequently an index z with T(z)≡166 modulo 5ᵇ (use z=(y−1)/2 in the odd modulus). For the joint result choose an index agreeing with the 2-adic index modulo 2^{a+1}, the 5-adic index modulo 5ᵇ, and 11 modulo q. These moduli are pairwise coprime; the extra power of two accounts for the period of triangular numbers. The Chinese remainder theorem now gives D(T(n))≡T(z) modulo M.

Arbitrarily large admissible N give strictly increasing input and output lengths. In fact the leading pair of digits of m is 16, so D has leading digit 5: its decimal length is precisely one less than that of m. Thus these examples do not rely on bounded, eventually zero, or exceptionally short outputs. A fixed finite congruence sieve on D alone cannot eliminate this family. The proof does not give a common integer witness for infinitely many moduli.

## Scope and prior work

The precursor Math04 frontier 3b8abd80546beb7ad54eab21bf4d2f08e04cfce5 constructed carry-language words for which *both* triangularity tests reduce to the same remaining ordinary-square condition. Its local squares and periodic obstructions are credited there. Here the input is exactly triangular from the outset; only the output is tested modulo the prescribed modulus, and its digit differences have a separate explicit multivariate identity. No priority beyond the compared records is asserted.
