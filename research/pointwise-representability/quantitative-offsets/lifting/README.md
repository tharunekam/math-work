# Simultaneous local representation for prescribed inputs

Session `sess-20261208-2234-4020`. This is a written proof. The programs in this directory independently check finite arithmetic. The general theorem has no Lean receipt here.

Let P be a finite set of primes congruent to 3 modulo 4. Call p>3 exceptional if both 3^(p−1) and 5^(p−1) are 1 modulo p². For these odd primes the condition is equivalent to the one using bases 9 and 25, since each smaller base to the power p−1 is 1 modulo p. We allow **up to four exceptional primes in P**. The set may contain any number of other inert primes and may include 3.

## Fixed-input theorem

Fix any integer n. Fix positive powers of four α,β, allowing 1. There exist b₀≥2, d₀≥0, and a shared period M≥1 depending only on P (the residues of b₀,d₀ may depend on n,α,β) such that for b=b₀+Mi,d=d₀+Mj with i,j≥0 every
R=n−α9ᵇ−β25ᵈ is either a unit at each p∈P, or has valuation exactly two there. More precisely, at each p the alternatives are p∤R or p²∣R and p³∤R. At any exceptional prime in P the construction gives the unit alternative.

One can take M to be the least common multiple of p²(p−1) over the ordinary primes in P and of p−1 over the exceptional primes. For an empty set take M=1. At 3 we only use periodicity of the second term and the fact that 9ᵇ is zero modulo 27 for b≥2.

For 4∤n the following choices ensure R is 1, 2 or 5 modulo 8. A coefficient 16 has dyadic exponent two, permitting subsequent variations in the high dyadic category.

| n mod 8 | (α,β) | R mod 8 |
|---|---|---|
| 1, 2, 5 | (16,16) | 1, 2, 5 respectively |
| 3, 6 | (1,16) | 2, 5 respectively |
| 7 | (1,1) | 5 |

If an odd residual 1 modulo 4 is preferred on every input, take respectively (4,4),(1,4),(1,1) as n is 1,2,3 modulo 4.

### Good primes in increasing order

Maintain five offsets α9^(b+j)+β25ᵈ, for j from zero through four. Start with b≥2. Process the ordinary primes in increasing order, preserving residues at previously processed prime cubes. Let m be the least common multiple of their totients, initially 1. Every prime divisor of m is smaller than the next prime p, so p∤m.

For a unit base g with g^(p−1)≢1 mod p² put H=m(p−1). The element w=g^H is 1 modulo p and different from 1 modulo p². Indeed, raising 1+pu with p∤u to m gives 1+mpu modulo p². Its powers run through every residue equal to 1 modulo p, taken modulo p³. To see this, w^p is 1+p²u' modulo p³ with p∤u' by the binomial theorem for odd p. The order of w modulo p³ is p². This proves the assertion since the subgroup has p² elements.

If precisely one offset has residual divisible by p, vary an exponent belonging to such a base g by Hk. This multiplies its corresponding summand by w^k and preserves the offset modulo p. Its coefficient and the original summand are units, so the new residual can be set to p² modulo p³. Each other residual retains its nonzero residue modulo p. When no residual is divisible, no lift is needed.

At p=3 all five first summands vanish modulo 27; if a lift is needed, change only d using base 25 (25²≡4 mod 9). All five then have the required valuation, and b remains completely free above the lower bound of two. At p=7 only 3 could have been processed earlier. The order of 9 modulo 7 is three. Fix d and vary b over three consecutive values, preserving the result at 3. Among the five positions the classes j=0 and j=1 modulo 3 each occur twice, and j=2 occurs once. At most two of the three rotations give a divisible residual in either repeated class. Choose the third rotation. Now at most one residual is divisible. Use the preceding lift if necessary, using base 9 since 9⁶≢1 modulo 49.

For p>7 the five first summands are pairwise distinct modulo p. An equality would force p to divide 9ʰ−1 for 1≤h≤4. The four factorizations are 2³, 2⁴·5, 2³·7·13 and 2⁵·5·41. Thus at most one residual needs a lift. One of the bases is suitable by the ordinary-prime assumption. After each prime increase m to lcm(m,p²(p−1)). Euler's theorem preserves every unit-base residue at the processed cubes, with the preceding special treatment of 3.

For each exceptional p, at most one position is divisible, by the same pairwise distinctness (3 and 7 are ordinary). Delete that position if present. With at most four deletions a position j remains. Absorb j into b, then freeze both exponents modulo M. Each of the ordinary-prime cube congruences and exceptional-prime unit conditions persists. This proves the theorem.

### Size and multiplicity for the same input

Fix t≥1. Choose an integer D≥2 with α9ᴰ≥β. Replace b₀ by its representative in [D,D+M−1] and d₀ by its representative in [0,M−1]. This preserves the proved conditions. Consider b=b₀+M(2t+i), d=d₀+Mj for 0≤i,j<t. Then β25ᵈ≤α9ᵇ since d<tM and 25<9². At each b, every offset lies in [α9ᵇ,2α9ᵇ], and the intervals for different b are disjoint. For a fixed b, distinct d give different values. In particular these t² offsets yield t² distinct positive residuals whenever

    n > 2α · 9^(D + 3tM − 1).

Thus a fixed finite sieve with up to four exceptional primes cannot obstruct any sufficiently large input with 4∤n. The threshold can be extremely large. The earlier branch bound t² times six or twenty-seven through prime 59 has a much smaller exponent coefficient; the present proof extends the prime range and allows arbitrarily many eligible prime powers.

### Consequence for arbitrary moduli

Let Q be any positive modulus whose inert prime divisors satisfy the same exception count, and let r be a fixed admissible class modulo 8. For any prescribed n≡r mod 8, apply the theorem to the inert primes of Q with the corresponding pair in the table. The resulting residual is a norm locally modulo each prime power in 8Q, without imposing a size bound on the exponents. For an odd split prime, lift a square root of −1 and solve the linear factorization (x+iy)(x−iy)=R using 1 and R. At an inert prime every unit is a sum of two squares modulo p by surjectivity of the norm from the multiplicative group of the field of p² elements. A coordinate is a unit and lifts to every higher prime power by Hensel's lemma. For valuation two, scale both coordinates by p. At 2, a number equal to 1 modulo 8 is a 2-adic square, and for one equal to 5 subtract 4 to reduce to this case. For class 2, first divide by 2 and then double a norm by 2(x²+y²)=(x+y)²+(x−y)². Chinese remaindering the two coordinates gives a solution modulo 8Q. One may add positive multiples of the modulus to obtain nonnegative coordinates.

The construction assembles local witnesses for an independently prescribed input, while an exact integer representation would require controlling the residual at all larger inert primes as well.

### Finite verification

`scan.cpp` uses an odd-only prime sieve and 128-bit intermediate products for modular powering through 100,000,000. `scan-100M.txt` records 2,880,950 inert primes, including 3. The only ordinary primes failing the base-9 test were 11 and 1,006,003. At these two primes the base-25 Fermat quotients modulo p were 3 and 63,012. No common exceptions occurred.

`replay.py` uses independent trial primality and Python modular exponentiation on bases 3 and 5 through 1,100,000. It also tests the two-digit constructive lifting algorithm with five offsets, four modeled exceptions, and every admissible n between 2 and 1536 inclusive. The complete parameters, number of inputs and timings appear in `replay.json`.

    g++ -std=c++17 -O3 -Wall -Wextra -Werror scan.cpp -o scan
    ./scan 100000000
    python3 replay.py

Dorais and Klyve report a wider published computation. Their exact limit for the base-3 search is 970,453,984,500,000. They list two base-3 exceptions through that limit; neither is a base-5 exception, as also checked directly above. Hence any finite set of inert primes through that limit qualifies, and a larger set qualifies if at most four of its primes fail both tests. This last numerical range uses their published computation. [Dorais and Klyve, §4.1 and Tables 2, 5 and 6](https://cs.uwaterloo.ca/journals/JIS/VOL14/Klyve/klyve3.pdf)
