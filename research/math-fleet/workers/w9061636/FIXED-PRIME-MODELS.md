# Fixed-exponent primitive solutions modulo every modulus

For every prime p≥113 and every positive integer M, there are positive pairwise-coprime integers X,Y,Z satisfying **all** side conditions of the registered divisibility step, with gcd(X,6)=1, such that X⁵+Y³ ≡ Zᵖ (mod M). This strengthens the earlier construction, which selected the prime after seeing the modulus. A finite collection of local tests can be combined by taking its least common multiple.

Choose e in {2,4,6,8} with ep≡4 (mod 5), and let V=2ᵉ and Y=Vᵖ. The four allowed e represent all nonzero classes modulo 5. Then Y≡1 (mod 3), while Y⁴≡2¹⁶≡11 (mod 25), since 2²⁰≡1 (mod 25).

Write 16530M=AB with A=2ᵃ3ᵇ smooth at 2 and 3, and gcd(B,6)=1. Here a,b≥1 and 2755=5·19·29 divides B. Use X=(2755B)² and C=X⁵+Y³. Then X≡1 (mod 6). C is odd and C≡2 (mod 3), so gcd(C,A)=1. Since φ(A)=A/3 has only 2 and 3 as prime factors, p is invertible modulo φ(A). Let u be its inverse. The congruence (Cᵘ)ᵖ≡C (mod A) follows from Euler's theorem.

Choose a positive Z by the Chinese remainder theorem with Z≡Cᵘ (mod A) and Z≡V³ (mod B). Modulo B, we have X⁵≡0 and (V³)ᵖ=Y³. The two congruences give Zᵖ≡X⁵+Y³ modulo AB, hence modulo M. The condition on Z modulo A makes it odd and coprime to 3. Every prime dividing X divides B, and gcd(V³,B)=1, so gcd(Z,X)=1. Since Y is a power of 2, gcd(Y,X)=gcd(Y,Z)=1. All remaining divisibility clauses follow from 2755∣X and from 5∣B. This construction uses exact positive integer coprimality, beyond primitive residues modulo M.

The included checker evaluates every registered side condition and the modular equation using exact integers for 72 prime exponents and 208 moduli, including high powers of 2, 3, 5, 29 and 113. These examples are reproducible evidence. The preceding general proof applies to every modulus and every prime ≥113. Formalization of the fixed-p theorem is in progress. The claimed task still requires the exact global equation.
