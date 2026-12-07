# A first sign row must violate coprime multiplicativity

For the nine normalized signed partition factors, put $a_n=[x^n]F_1$ for $n\ge1$. For each $n$ having at least two distinct prime factors, let $q$ be the full power of its least prime factor dividing $n$ and put $t=n/q$. Call $n$ a failure of the identity $a_n=a_1a_q a_t$. There is no condition at prime powers.

| Integer-ternary product through degree | Minimum number of distinct failures in the first row through that degree |
|---:|---:|
| 59 | 1 |
| 67 | 2 |
| 71 | 3 |

The rest of the first row and the other eight complete rows are arbitrary. In particular an arbitrary sign times a multiplicative function on the positive integers cannot serve as the first row through degree 59. Ordinary multiplicativity here allows independent choices at every prime power. With no failures the canonical identities imply ordinary multiplicativity up to the global sign by induction over the prime-power factorization.

## Finite proof and positive checks

The logarithmic derivatives $U=xF'/F$ of $F_1$ and the entire product agree at all indices coprime to 210. The coefficient of a ternary target is zero when the restricted partition parity is even and one of the two signs otherwise. The first search recursively chooses the free signs and the target coefficients. At a split index it chooses either the prescribed coprime product or, if the budget permits, its opposite. It checks the rough coefficients using arithmetic modulo $2^{64}$. Emptiness over this modulus proves the ordinary integer impossibility. Searches to degree 137 close in 155759, 1532327 and 9224755 visits with failure budgets 0, 1 and 2 respectively. Their last surviving degrees are 58, 66 and 70.

The independent test instead fixes every possible set of exceptional indices first, forms the formal quotient of target by first row modulo 1000003, and requires the logarithmic derivative of that quotient to vanish at each rough index. It checks 1, 39 and 862 placements through 59, 67 and 71. Both searches agree on the three final surviving degrees. The Python verifier checks each saved positive pair using unrestricted integer arithmetic. The witnesses certify sharpness for the **necessary rough identities**. They do not establish product factorizations at the three preceding degrees.

Run **python3 -I replay.py**. The command requires Python 3 and a C++17 compiler named **g++**.
