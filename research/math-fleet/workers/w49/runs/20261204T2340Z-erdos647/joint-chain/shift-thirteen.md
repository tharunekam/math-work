# The thirteenth shift in the production progression

All current production endpoints are divisible by 52 and are 13 modulo 17. For any such n>13 let m=n−13. Then the thirteenth divisor budget holds if and only if

\[
 m=13\cdot17\cdot p,\quad 13^2\cdot17\cdot p,\quad\text{or}\quad 13\cdot17^2\cdot p
\]

for a prime p different from 13 and 17.

Write m=13^a 17^b u with a,b≥1 and gcd(u,221)=1. Both removed primes are 1 modulo 4. Since n≡0 modulo 4, u≡3 modulo 4, so u is greater than one and is not a square. The divisor count is (a+1)(b+1)τ(u). If it is at most 15, the factor (a+1)(b+1) is at least four and τ(u) is at most three. A composite nonsquare has at least four divisors, so u must be prime. Now (a+1)(b+1)≤7 leaves only (a,b)=(1,1),(2,1),(1,2). Conversely those cases have divisor count eight or twelve.

On this particular progression that reduces a potentially expensive divisor test to three possible prime cofactors and gives a targeted eighth prime condition for future construction. The current run tests this offset exactly whenever all earlier shifts pass. It does not require that the coefficient 221 occur only to the first power. The full problem also allows different progressions.

In completed shards 0 and 1, three endpoints passed shifts 1 through 12. Their counts at shift 13 were respectively 16, 192 and 32, all above 15. The individual factorizations and independent primality checks are in the shard receipts.
