# Every minimum cover of a Fibonacci-square row, without a prime-size bound

For an even integer z, exactly four unordered triples of distinct odd prime residue classes cover every F_t² with t≥2 and z−F_t² odd. For odd z exactly fourteen triples do so. Each listed triple is compatible with its required parity by CRT. Every resulting entire progression contains no prime plus Fibonacci square, even allowing p=2. The search puts no upper bound on any possible covering prime. The largest prime that occurs in a genuine minimal cover is 47 for even z and 1103 for odd z.

| Parity of z | Complete list of (least nonnegative residue, even squarefree modulus) |
|---|---|
| Even | (142,966), (952,966), (1372,1974), (1936,6486) |
| Odd | (427,966), (667,966), (855,966), (931,1938), (1717,1938), (385,1974), (667,6486), (4819,6710), (85,10914), (2461,10914), (4579,12198), (12091,12198), (39487,46326), (85813,152214) |

Thus for every modulus with at most three distinct odd divisors that are prime, exact classification of all entirely missing progressions follows. For an even modulus M, a class a is entirely missing if and only if M is divisible by a displayed modulus m and a reduces to its displayed residue modulo m. For odd M, the two parity lifts must use exactly the same odd-prime classes. There is just one common triple, and hence the test is 987 divides M and a≡385 mod 987. For necessity, any coprime residual class at a fixed t gives infinitely many primes by Dirichlet. For sufficiency, the complete finite periods also rule out every modulus-prime equality.

## Why every possible prime appears in the finite calculation

Choose two disjoint finite sets of indices for which no two distinct odd prime classes cover the corresponding squares. For even z they are {2,4,5,8} and {7,10,13,16,20,28}. For odd z they are {3,9,12,15,24,36} and {6,21,27,48,60,72}. These assertions are checked by assigning the shifts to two groups, computing the odd gcd of all pair differences inside each group, and excluding every two-group assignment. When both gcds admit an odd prime, the only possible prime in each is 3.

In a full cover by three distinct primes, each of its columns must hit a shift in each of the two index sets: otherwise the remaining two would cover that whole set. Thus each column is (p,F_i² mod p), for some i in the first set, j in the second, and an odd p dividing (F_i−F_j)(F_i+F_j). The file gives complete prime factorizations of both much smaller factors. This argument leaves 46 candidate classes on 28 odd primes on the even side, or 126 classes on 77 odd primes on the odd side. Enumerate every unordered candidate triple on distinct primes. The first 18 eligible indices for even z, through t=28, or the first 36 for odd z, through t=108, eliminate every false triple. These test-range endpoints are sharp for the ordered eligible prefixes. The spurious triple (3,1),(5,4),(13,12) survives until the even-side test t=28, and (3,1),(17,13),(11128427,8902741) survives until the odd-side test t=108. Each genuine triple was then verified around its full period, and all potential exceptional primes were excluded throughout that period.

## A consequence for the two-index target

Every even-z triple in the table uses z≡1 mod 3. For every original input n and every ordinary index s with F_s≡n (mod 2) and F_s≢n−1 (mod 3), the row z=n−F_s cannot be covered by three distinct odd prime classes coming from z. In fact the first eighteen odd-valued Fibonacci squares, ending at index 28, already escape every three-prime assignment consistent with z. These are admissible original pairs: the squared Fibonacci number is odd and z is even. Once n−F_s≥F_28²+3, this one row has at least four distinct least prime factors among its positive residuals.

The ordinary index conditions occur in at least 5 of the 24 phase classes for even n and at least 10 of the 24 for odd n. Indeed the Fibonacci residues modulo 3 on a period of 8 have frequencies 2,3,3, and parity is governed by the independent index modulo 3. Thus the four-prime conclusion holds separately in a positive fixed fraction of ordinary rows, using only squared indices ≤28. The unrestricted conjecture requires an actual prime residual, which is stronger than this local conclusion.
