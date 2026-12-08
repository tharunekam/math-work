# Immediate ordinary successors of binary prime divisors

Suppose n is unitary perfect, 53 is its unique repeated odd prime, 13 divides n, and the exponent of 2 is 2m with m odd. If p = 2657 or 3761 divides m, at least four different primes in the binary component each supply an ordinary prime greater than **5,000,000**. If 3 divides m, the count doubles to eight per p. All the ordinary children counted here are different. The existence of n and both residual cases remain open.

Run `node verify.js` from this directory with a BigInt-capable Node.js runtime. The checker generates the finite catalog, verifies Fermat compositeness witnesses, and performs all integer divisibility tests.

| p | Index | Congruence matches | Exact tests | Divisors |
|---:|---:|---:|---:|---:|
| 2657 | 2657 | 111165 | 93207 | 0 |
| 3761 | 3761 | 110904 | 93813 | 0 |
| 2657 | 7971 | 222047 | 189958 | 0 |
| 3761 | 11283 | 222025 | 190825 | 0 |

## Binary factors

Write $z=2^p$ and $y=2^{(p+1)/2}$, so $y^2=2z$. The two coprime odd factors $A=z-y+1$ and $C=(z+y+1)/5$ multiply to $(z^2+1)/5$. The unnormalized factors differ by a power of two. The removed prime 5 occurs once because it is ordinary. Each prime q dividing AC has order 4p for the base 2. Its order divides 4p without dividing 2p, and an order of 4 would give q = 5.

When 3 divides m, $4^{3p}+1$ also divides the binary component. Its extra factor is $z^4-z^2+1=13UV$, with

$$U=z^2+z+1-y(z+1), \qquad V=(z^2+z+1+y(z+1))/13.$$

The two unnormalized factors are coprime. A common odd prime divisor would divide $z+1$ as well as $z^2+z+1$. The extra factor is coprime to $z^2+1$ because a shared prime would divide 3 and $z^2+1$ is 2 modulo 3. The prime 13 is simple. A prime q of UV has order 12p for the base 2. The other possibilities from $2^{6p}=-1\pmod q$ are 4, 4p and 12. The first two would put q in $z^2+1$, and order 12 gives the prime 13 among the divisors of $2^6+1=65$. The prime 53 has base-2 order 52 and occurs in none of the four factors.

The base-3 Fermat test fails on every normalized factor for both p. Each factor is squarefree by the unitary divisor-sum equation and therefore has at least two distinct primes.

## Child enumeration

Each ordinary prime divisor of 2n occurs once across all the unitary components. The binary component supplies 5, 5 supplies 3, and 13 supplies 7. Thus an ordinary prime other than 3 and 5 is 1 modulo 3. The compulsory ordinary primes 3, 5, 7 and 13 have abundancy product 128/65. An extra ordinary prime at most 64 would reach or exceed 2 before accounting for the other components.

Every selected binary seed q is 1 modulo 4p and 1 modulo 3. Write

$$(q+1)/2=S\,53^{2a}, \qquad S\,53^{2a}=1\pmod p.$$

Here S is squarefree. Its prime divisors are ordinary, 1 modulo 3, and different from 3, 5 and 7 by their known suppliers. Reducing the half-successor modulo 3 shows the exponent of 53 is even. The code includes the empty product S = 1.

Suppose all primes of S are at most the cutoff. For every such prime r, the ordinary odd factors of r+1 are smaller than r, simple, and have disjoint ordinary descendant trees because each ordinary prime has only one incoming supplier. The program generates these trees in rounds using all numbers $2^i53^j\prod s-1$, with i ≥ 1, j ≥ 0 and previously certified disjoint child trees s. The initial tree of 13 contains 13 and 7. The fixed incoming suppliers exclude 3, 5 and 7 as new children. Induction on r proves completeness when a round adds no primes. Trial division through the square root certifies each accepted prime.

There are 65 possible direct primes and 1,109,520 mutually compatible subsets. For the base factors $q<2^{p+1}$, and for the extra factors $q<2^{2p+1}$. If the exponent in this bound is E, then $a\le\lfloor E/10\rfloor$ since $53^2>2^{10}$. The code recomputes all residue classes $S=53^{-2a}\pmod p$, checks they are distinct over the whole range, and tests the exact candidate $q=2S53^{2a}-1$ against both factors. Zero divisors remain, so each seed requires a direct ordinary child above the cutoff. Two different binary seeds cannot supply a common ordinary child.
