# A uniform eight-prime bound for every positive input

Let R(n) denote all pairs s,t≥0 with n−F_s−F_t² positive and odd. Uniformly as n→∞, at least 146,280/313,600−o(1)=46.645408…%−o(1) of the pairs in R(n) give composite residuals. This includes inputs outside the specialized family F_(12k)+F_b². Among the eight primes used below, the constant is optimal. It bounds the proportion of prime-producing pairs from above, and does not claim any witness exists.

Use the eight-prime wheel and periods from UNIFORM-SPECIALIZED-COMPOSITE-DENSITY.md. The modulus M=1,267,551,285 has too many residues for a direct array at each divisor. Starting with period T=560, define c_P(r) to be the number of pairs s,t mod T with p∤r−F_s−F_t² for every prime p in prefix P. The exact inclusion-exclusion divisor tables are the same as before. Extending P by the next prime q adds only the signed terms for squarefree divisors involving q and earlier primes. Evaluate the q lifts of each current residue, pruning any whose c falls below 162,824. This is rigorous for finding the maximum at the final prefix: c is monotone nonincreasing under additional exclusions and an actual full-modulus residue with c=162,824 was independently established in the specialized calculation.

| Added prime | Prefix residues at or above threshold | Largest c |
| ---: | ---: | ---: |
| 3 | 3 | 225,400 |
| 5 | 10 | 180,320 |
| 7 | 10 | 176,400 |
| 11 | 38 | 176,400 |
| 13 | 59 | 169,440 |
| 29 | 494 | 169,440 |
| 41 | 4,050 | 168,704 |
| 71 | 57,191 | 167,320 |

The only maximizing residues r mod M are 363,930,211, 626,182,201 and 1,238,103,511. The verifier directly checks all 313,600 Euclidean gcd values at each maximum. Thus every input has at least 313,600−167,320=146,280 pairs blocked by these eight primes per period. Since the index parity condition depends only on s,t mod3 and gcd(3,560)=1, it preserves these proportions regardless of the parity of n.

For general n take v with F_v≤n<F_(v+1), and m the largest even integer at most v. Then F_(m−3)≤n≤F_(m+2). The lower and upper rectangles and boundary argument in the specialized note apply verbatim with these bounds, giving O_T(m) boundary pairs against a denominator of order m². Equation of the residual to one of the eight test primes itself is another O(m) exceptional pairs. For each of the three maximizing residues there are arbitrarily large integers n there, so the proportion blocked by precisely this wheel converges to 146,280/313,600 on those progressions. Other primes may give additional obstructions.
