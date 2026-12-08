# Three original prime-witness sets are pairwise disjoint and globally nonaxis on a near-linear family of prime roots

Let P_h(m) contain every odd prime p occurring in the original eligible A154258 equations at m²+h, with unrestricted Fibonacci indices. There is an effective constant c>0 such that, for all sufficiently large X, at least

    c X^(1−8·10^(−27))

prime roots 23≤m≤X have the following two simultaneous properties.

* For each h∈{3,11,27}, every prime witness at the original input m²+h has nonaxis displacement.
* The three complete sets P₃(m), P₁₁(m), P₂₇(m) are pairwise disjoint.

These three original offsets all have ordinary coordinate 2, with squared Fibonacci values 1,9,25. Thus at each counted root any all-input existence proof must furnish three different genuine nonaxis primes. The assertion about the sets is unconditional and permits an empty set. The separate finite census 33705f35551d5982d0b2756be09b93b3e9342ddd proves that at seven explicitly listed roots through one million all three prime sets are nonempty and pairwise disjoint.

## The eight lines and the initial period

The exhaustive classification 18ccb0e33615bb4cdc390882fed98f82e911085c reduces every relevant axis prime and every possible pairwise shared prime to the ordinary residual m²+2−F_s, seven squared lines m²+c−F_t² (c=9,1,−2,−10,3,25,6), and twenty fixed polynomial exceptions. On a line with even c the index is divisible by three. On a line with odd c it is not. Commit ff77f1bda49fe7d7cbb489a0d9497557766f3bde independently verifies the common reduced class with 1648 prime factors, modulus of 7626 digits, and period

    L₀=2477998287746897228092094515200000,   A=oddpart(L₀)=151245012679864332769292878125.

The finite certificate tests 807468 congruences and every listed field and CRT residue. Apart from divisible residuals, the ordinary line leaves ±3 mod L₀; squared constants 9,1,25 leave respectively ±4, {±1,±2}, ±5 mod L₀/2. The other four squared lines leave no indices whatsoever. Each of the twenty exceptions has a fixed prime divisor. The last arithmetic gate is at q=3,391,489, with root 1,198,314 and matrix period 3,391,488; it removes the final two unwanted ordinary residues. The independent matrix replay reconstructs the full survivor sets from the recorded term data.

## The fifth primitive prime

Iterate L→2L with k=L/2, u=L/A. Choose primitive Fibonacci prime divisors at the five distinct ranks

    5u, 47u, 3u, 7u, 123u.

All five ranks divide L with odd quotient, are multiples of 16 and exceed 12. The first four are the ordinary and ±4, ±1, ±2 inductions proved in 8116582ab1df2bd915bc7875a4c2ac42761fc6ff. The field identities there apply also to the fifth prime q: Q^L=−I, Q^k has trace zero, and F_k²=−4/5 mod q. Hence −1/5 is a nonzero square. The unwanted lifts for the new square row are k±5 and 3k±5. By the Fibonacci–Lucas addition identity, their squares are −L₅²/5=−121/5 mod q. Impose

    m² ≡ −246/5 (mod q).

Indeed the row then has value −246/5+25+121/5=0. The assigned residue is a nonzero square. The rank divides q−(5/q), so q≡±1 mod 8·3·41. In either sign (2/q)=1. For each ℓ=3,41 the reciprocity and sign computation gives (ℓ/q)=1: the negative sign contributes the same (−1/ℓ) from q modulo ℓ and from the reciprocity factor. Thus 246=2·3·41 is a square, and −1/5 was already a square. The five chosen primes are distinct by their exact ranks. None occurs in the old modulus, whose fields have matrix periods dividing L; each new q has Q^L=−I. Combine all five new root residues with the old one by CRT. The four empty squared streams and all fixed polynomial divisibilities persist. This proves the induction at every doubled period.

## Counting actual prime roots

For the prescribed X choose the least j with X<F_(L_j/2−5). Below X the small remaining indices s=3, t=2,4,5 give m² on their respective rows. On the squared lines the next index has F_t≥m+1. Since m≥23 and c≤25, this cannot give a positive prime. On the ordinary line F_(L_j−3)>F_(L_j/2−5)²+2. No undiscarded positive prime occurs from the surviving indices.

The sum of the five rank multipliers is 185. Using q≤F_n<φⁿ and summing a geometric progression gives log M_j≤log M₀+(185/A)(L_j−L₀)log φ. Minimality of j and the Fibonacci growth bound give M_j≤C X^(740/A). For each of the 1648+5j modulus primes, equality of that prime with one of the eight lines can occur at only O(log X) positive roots: its varying Fibonacci term must be ≤X²+25, leaving O(log X) indices and at most one positive m per index. Each fixed polynomial adds at most one m per prime. Remove these O(log X log log X) roots so every covering divisor is proper. The full eight-line classification now gives both conclusions, even for arbitrarily large competing Fibonacci indices.

The reduced classes satisfy X≥M_j⁸ for all large X. Maynard's effective Theorem 3.2 gives every exponent below 1−1110/A for the remaining actual prime roots, since φ(M_j)≤M_j. Here 1110/A<8·10^(−27). The ineffective Theorem 3.3 yields every exponent below 1−740/A. References for Maynard and Carmichael's primitive-divisor theorem are in 8116582ab1df2bd915bc7875a4c2ac42761fc6ff. The arithmetic seed has an executable replay; this infinite argument is a written proof.
