# The same prime root forces two different original inputs off every Fibonacci axis

Let Z₃,₁₁(X) count prime roots 23 ≤ m ≤ X for which **both** even integers m²+3 and m²+11 have no odd prime residual at any ordinary or squared Fibonacci axis displacement. An axis distance is the absolute difference of two distinct Fibonacci numbers of indices ≥2 or of their squares. Both original labels qualify, with 3=F₃+F₂² and 11=F₃+F₄². Then, unconditionally and effectively,

    Z₃,₁₁(X) ≫ X^(1−2·10^(−18))

for all sufficiently large X. More precisely every exponent below 1−372/A works effectively, where A=351489625270242834375. This is a count for the intersection of the two exceptional sets. An unrestricted prime for either input is a separate question in the registered problem.

## One reduced class for both inputs

The fixed-offset axis classification (1283452d9153d950d13e103492d14097ab62c3a5, fixed-axis-exceptions.json) lists every possibility for a prime on an axis. At h=3 its common-coordinate residuals are m²+2−F_s for 3|s and m²+1−F_t² for 3∤t, with two extra residuals m²−2 and m²−4. At h=11 the ordinary line is the same, the square line is m²+9−F_t² for 3∤t, and the extras have constants 6,4,2,−24,−54. The indices start at two. Same-parity alternatives account for every odd prime because m is odd.

Commit 21a28e041abbdb92d937256abbf848ad43eca51b supplies the independent, executable finite certificate over the period L₀=2879403010213829299200000 and a single reduced residue modulo a 3123-digit odd squarefree modulus. Its 730 prime factors have verified Fibonacci matrix periods dividing L₀. The matrix replay uses trial division for each field and checks 205231 term congruences. Outside the following three sets at least one modulus prime divides the corresponding residual:

| line | permitted index classes |
| --- | --- |
| m²+2−F_s | ±3 mod L₀ |
| m²+9−F_t² | ±4 mod (L₀/2) |
| m²+1−F_t² | ±1, ±2 mod (L₀/2) |

The seven polynomial extras have permanent congruence divisors. The final certificate records each divisor separately. A divisible residual can equal its divisor, so the argument below counts and removes all such roots.

## Simultaneous induction with four primitive divisors

Let L=2ʲL₀, k=L/2, A the odd part of L₀, and u=L/A. The four distinct ranks are 5u, 47u, 3u and 7u. Each divides L with odd quotient, all are divisible by 16, and all exceed 12. For each rank n choose a primitive Fibonacci prime divisor q of F_n, which exists by Carmichael’s theorem. By primitivity n is the first positive index with q|F_n. The four primes are distinct and none is 2 or 5.

For the Fibonacci matrix Q, the identity F_n=F_(n/2)L_(n/2) gives trace L_(n/2)=0 modulo q, and det Q^(n/2)=1. Cayley–Hamilton therefore gives Q^n=−I, Q^L=−I and Q^(2L)=I. Because L/n is odd, Q^k is an odd power of Q^(n/2) and has trace zero. From L_k²−5F_k²=4 we obtain F_k²=−4/5 modulo q. In particular −1/5 has a nonzero square root. Every old modulus prime had period dividing L, so each new prime is fresh.

The order of the quotient of the two Binet roots equals n in the splitting field modulo q. Frobenius fixes that quotient or inverts it according to the Legendre symbol (5/q). Thus n divides q−(5/q). For n=5u we obtain q≡±1 modulo 5. Quadratic reciprocity gives (5/q)=1, hence q≡1 modulo n and −4 is a nonzero square. Set m²≡−4 modulo this prime. The unwanted residues s=L±3 modulo 2L have F_s=−2 since F₋₃=2. The prime divides m²+2−F_s at both indices.

For the squared streams pair (constant c, small index r, rank n) as (9,4,47u), (1,1,3u), (1,2,7u). The unwanted lifts are t=k±r or 3k±r modulo 2L. The identity 2F_(k+r)=F_k L_r+L_k F_r gives F_(k±r)²=−L_r²/5. The same square occurs at 3k±r. Set

    m² ≡ −(5c+L_r²)/5  (mod q).

The numerators are 94=2·47, 6=2·3 and 14=2·7 respectively. For each corresponding odd prime ℓ=47,3,7, the rank relation gives q≡±1 modulo 8ℓ. Both signs make (2/q)=1. When q≡1 modulo 8ℓ, quadratic reciprocity gives (ℓ/q)=1. When q≡−1 modulo 8ℓ, (q/ℓ)=(−1/ℓ) and the reciprocity sign is also (−1/ℓ), again giving (ℓ/q)=1. Consequently the assigned value is a nonzero square. Each new congruence divides precisely the required residual at every unwanted lift; possible additional coverage is harmless. The Chinese remainder theorem combines all four root choices with the old reduced class. This proves the table with L replaced by 2L in every generation.

## Counting true prime roots and excluding equality

Let M_j be the product modulus at level j. The four added primes are at most their Fibonacci numbers F_n<φⁿ. Summing over the preceding powers of two yields

    log M_j ≤ log M₀ + (62/A)(L_j−L₀) log φ.

For a large X take the least j with X<F_(L_j/2−4). Minimality and Binet give L_j log φ≤4 log X+O(1). Thus M_j≤C X^η with η=248/A. All small surviving indices yield m² (the only valid small indices on the third line include t=2), and the next permitted squared index has F_t>X. For any integer m≤X it then has F_t≥m+1, making the residual <3 when m≥23. The next permitted ordinary index starts at L_j−3. Writing v=L_j/2−4, F_(L_j−3)=F_(2v+5)>F_v²+2 by the Fibonacci doubling formula and monotonicity. This excludes a positive ordinary residual for all m≤X.

There remain true equalities to modulus primes. For a fixed modulus prime q and one of the three lines, equality fixes m² once the index is given. The requirement q≥3 and m≤X bounds the varying Fibonacci term by X²+9, leaving O(log X) indices. At most one positive m solves each remaining equation. Each polynomial extra similarly removes at most one root per divisor. The modulus has 730+4j prime factors, and the chosen j=O(log log X). Removing O(log X log log X) roots therefore excludes **all** equalities, including those involving old primes.

Maynard's effective Theorem 3.2 applies since the moduli grow, the classes are reduced, and X≥M_j⁸ eventually. Using φ(M_j)≤M_j, the resulting lower bound before the equality deletion is ≫X^(1−3η/2)/log X, with an effective constant. Subtracting the discarded roots and absorbing the logarithm gives every exponent below 1−372/A. Since 372/A<2·10^(−18), the stated exponent follows. The ineffective Theorem 3.3 likewise gives every exponent below 1−248/A.

References are Carmichael's Fibonacci primitive divisor theorem as stated by Pongsriiam, https://www.mathstat.dal.ca/FQ/Papers1/57-5/pongsriiam.pdf and J. Maynard, *On the Brun–Titchmarsh theorem*, Theorems 3.2–3.3, https://www.impan.pl/shop/en/publication/transaction/download/product/83060 . The seed has executable arithmetic certification. The infinite induction and distribution step here are written mathematics.
