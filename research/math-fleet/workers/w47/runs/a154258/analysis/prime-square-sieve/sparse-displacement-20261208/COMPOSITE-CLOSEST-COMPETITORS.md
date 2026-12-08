# Many original inputs have a full block of composite closest competitors, at every large prime root

Let S_m be the set of distinct eligible offsets at a prime square m². For each u choose genuine, distinct eligible shifts v of the same parity as u, ordered separately immediately below u and immediately above u. Then r=m²+u−v is an odd competitor of the original H2 equation. The following proportions force compositeness before a primality proof can use any of those candidates. The denominator is 26,880. Every lower bound holds for each sufficiently large prime m, up to an absolute O(1/log m) error in the proportion.

| Candidate shifts required to give only composite residuals | Smallest certified numerator over all prime-root residue classes | Largest numerator over those classes |
|---|---:|---:|
| All candidates at the nearest absolute distance | 11568 | 19262 |
| First 1 on each side | 8331 | 15415 |
| First 2 on each side | 4605 | 9519 |
| First 3 on each side | 1983 | 5805 |
| First 4 on each side | 779 | 4154 |
| First 5 on each side | 118 | 2505 |
| First 6 on each side | 72 | 2291 |
| First 7 on each side | 72 | 2225 |
| First 8 on each side | 0 | 1823 |

These are exact minima and maxima for detection using the seven primes 3,5,7,11,13,17,19, for unrestricted prime roots greater than 19. For the first seven each way the guaranteed proportion is 72/26880=3/1120. The nearest absolute distance, including both candidates at ties, is always eliminated on at least 11568/26880 of the inputs up to the stated error. The zero in layer eight means some residue classes escape universal detection using this particular wheel; primality is not inferred from escape.

## The full order of the neighbors

At fixed depth J, discard index pairs with min(i,j)<3J+2 or |i−2j|<6J+61. There are O_J(log m) discarded pairs. On each remaining pair keep the larger original summand fixed, and move the smaller index to the preceding/following J indices with the same Fibonacci parity. These are exactly the first J neighbors in their respective directions in the whole unbounded set S. Indeed with a=min(i,2j) each proposed neighbor has distance at most α^(a+6J). The four-term norm argument then has initial T≤a+6J+12, and the large original exponent exceeds T+48. Its zero cluster matches the original large summand or makes the competing shift equal to just that large summand, as proved in EXACT-NEIGHBORS-AND-SIX-ATOM-LAW.md at e5bdb08473a7e4808f5a54de1dde5b07c038bcd4. A shift equal to the large summand lies below even the Jth predecessor because all retained smaller terms are positive. All represented residuals in these fixed-depth lists exceed the wheel primes for sufficiently large m.

## Exact periodic computation and passage to the original shell

For smaller index k and exponent e in {1,2}, let h be a preceding or following same-parity index. The relevant exact residual is

    r=m²+F_k^e−F_h^e.

For a wheel prime q it is composite whenever m²≡F_h^e−F_k^e modulo q and r>q. The Fibonacci state periods for these seven primes are 8,20,16,10,28,36,18; the code exhausts consecutive states to the original pair (0,1) to obtain each. Their combined period together with 3 is 5040. Every choice of nonzero square residues of m modulo the seven primes is examined, in 12,960 cases. The integer root m itself may be in any of these cases. Also, CRT and Dirichlet's theorem realize every such square case for infinitely many prime m.

For each square case, smaller-index residue k and orientation e, the program asks for each individual residual to have some wheel divisor. These divisors can differ between neighbors. It intersects the Boolean decisions for the entire requested block. For the closest absolute distance it requires the preceding residual and, in the exactly tied ordinary class k≡1 modulo 3, also the following residual. The independently iterated scalar routine verifies both extremizers for each depth against the raw recurrence and divisibility equation.

The count is weighted 2 for k divisible by 3 and 3 otherwise because these are the numbers of allowed residue classes modulo 3 for the other Fibonacci index. Both possible orientations occupy equal-area exponent triangles; restricting k modulo 5040 has an O(log m) boundary error for the two-dimensional lattice. Consequently the normalizing denominator is 2·(5040/3)·(2+3+3)=26880. Distinct eligible offsets agree with their original index pairs away from O(log m) exceptions. This proves the asserted relative frequencies in every original shell and for the two-sided candidate ordering, not just in an unrelated modular sample.

Exact finite enumeration and scalar checks: 49538a5a6d56639db5adeceee4e36ac5d3c61d76 and 9103069760cb8962309a0ebfc76fbc6557d14c8f. The root conjecture and existence of a more distant competing prime remain open.
