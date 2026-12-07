# An explicit reduced progression obstructing bounded Fibonacci indices

For each integer B ≥ 2 let P be the product of primes up to B+1. Set A=P−1, D=A²−2, Q=PD and b=Q−A. Then 0<b<Q≤64^(B+1), gcd(b,Q)=1, and every positive m≡b mod Q satisfies that all integers from m²−B through m²+B are composite. The progression contains arbitrarily large prime roots by Dirichlet. This is a proof of a limitation on strategies for A154258. It leaves open the possibility of a prime representation with indices growing with the input.

Since P is even, A is odd. The two elementary gcd identities gcd(A,P)=1 and gcd(A,A²−2)=gcd(A,2)=1 prove the claim about the reduced class. The modulus estimate follows from D<P² and the usual inequality P≤4^(B+1). The chosen residue b is large enough to make all divisors below proper, even for its first representative.

The congruences for a root in the class are m≡1 mod P and m≡−A mod D. Thus P divides m²−1, and D divides m²−2. At m²+d for 1≤d≤B, any prime divisor of d+1 divides P and m²+d. At m²−d for 3≤d≤B, any prime divisor of d−1 divides P and m²−d. The values m²−1, m²−2 and m² themselves have proper divisors P, D and m.

For index bounds S,T and input offsets 0≤h≤H, choose B=max(2,H,F_S+F_T²). If i≤S and j≤T, the difference h−F_i−F_j² lies between −B and B. Hence the root progression above rules out every prime residual m²+h−F_i−F_j² with both indices in the box. The explicit upper bound on the modulus applies uniformly to all h in this interval.

The accompanying integer examples list the first prime root in each of six reduced classes, and one proper divisor at every point in its square window. For B=10 the first prime root is 73,894,296,631; for B=16 it is 399,146,489,532,150,361. All primality claims in those six rows were checked by exact trial division. The Lean file includes the progression, the arbitrary-prime-root corollary and the index-box implication. Its stock compiler receipt is pending.

Mathlib's primorial inequality is documented in [NumberTheory.Primorial](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Primorial.html). Stronger asymptotic gap theorems for prime powers have been established by [Maier and Rassias](https://jtnb.centre-mersenne.org/articles/10.5802/jtnb.1339/). The finite-modulus argument above gives a direct construction for the Fibonacci-index application and does not depend on those analytic results.
