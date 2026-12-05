# Five candidates suffice for the boundary sieve

The triangle construction needs a marker count d=r+ph, where r=(c−1) mod p and p is the least odd prime missing from g=c−m. Every prime below p must avoid m−1−d. The full construction in boundary-method.md uses inclusion–exclusion to find h. The following replacement works with one linear congruence and at most four single-residue obstructions.

## Four auxiliary primes

For every p≥29 there are distinct primes 5≤a<b<c′<d′<p with product P≥48p². For 29≤p≤44 take (13,17,19,23), whose product is 96,577. For 45≤p≤205 take (31,37,41,43), whose product is 2,022,161. For 206≤p<512 take (181,191,193,197), whose product is 1,314,423,991.

For p≥512 let n=floor((p−1)/16), so n≥31, 16n<p≤32n. Bertrand's postulate gives one prime in each of (n,2n], (2n,4n], (4n,8n] and (8n,16n]. Their product is at least 64n⁴≥48(32n)², because n²≥768. All four are less than p.

## The congruence and the five candidates

Each of the four primes divides g by the choice of p. They are distinct, so P divides g. Set M=2g/P, a positive integer coprime to p. Every prime q<p other than the four divides M. This is immediate for 2. If q is an odd prime below p outside the four, then q divides g and is coprime to P, so q divides g/P.

Since p is a unit modulo M, there exists 0≤h₀<M satisfying r+p h₀+2≡m modulo M. Consider h=h₀+Mj for j=0,…,4. For any q dividing M, m−1−r−p h is congruent to 1 modulo q. An auxiliary prime q outside M divides neither p nor M, so the five values of pMj have distinct residues modulo q, since q≥5. This prime rules out at most one j. Four primes cannot rule out all five choices. The surviving h is less than 5M and suppresses every prime below p. The prime p cannot divide m−1−r−p h because that difference is congruent to −g modulo p.

The coloring size inequalities from the earlier proof require g≥4p²(N+1) with N=5M. Since g≥P≥48p², and 2g=P M≥48p² M, we have 40p²(g/P)≤5g/6. Equivalently, 20p²M≤5g/6. Adding 4p²≤g/12 shows 4p²(5M+1)≤11g/12<g. This proves the whole unbounded stage without estimating the number of primes below p.

## The eight small primes

For the eight smaller candidate primes, choose a fixed base modulus M coprime to p. Put in M every prime below p except the displayed auxiliary list. If the list has s terms, the identical argument using j=0,…,s yields h<(s+1)M. Each auxiliary prime is at least s+1. In the first two rows there is no auxiliary prime and h₀ itself suffices.

| p | M | Auxiliary primes | Upper bound on h, exclusive | N in the finite certificates |
|---:|---:|---|---:|---:|
| 3 | 2 | none | 2 | 4 |
| 5 | 6 | none | 6 | 12 |
| 7 | 6 | 5 | 12 | 32 |
| 11 | 6 | 5, 7 | 18 | 80 |
| 13 | 6 | 5, 7, 11 | 24 | 192 |
| 17 | 6 | 5, 7, 11, 13 | 30 | 448 |
| 19 | 30 | 7, 11, 13, 17 | 150 | 1024 |
| 23 | 210 | 11, 13, 17, 19 | 1050 | 2304 |

Every bound here is below the cutoff already used by the 3,944 finite certificates. The same small-case evidence therefore applies in full.
