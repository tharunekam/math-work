# A uniform asymptotic upper bound for the Wilson record index

Write P(t) for the product of the first t primes and a(n) for the first positive r with at least n prime divisors of r(r+1). The following argument gives

    for every integer K ≥ 2,  2K (a(n)+1) ≤ P(n−1) for all sufficiently large n.

In particular a(n)/P(n−1) tends to zero. The thresholds given by the proof are very large. The explicit five-prime certificate in the same directory is more effective at moderate n. The asymptotic argument here is a mathematical proof; a native Lean receipt for this full result has not been produced.

## 1. A one-sided subset-sum bound

Fix K≥2. Let B be a finite set of primes greater than K such that

    Σ(p∈B) 1/p > (K+1)(K+2)/2.

For each p choose any aₚ with 1≤aₚ<p. Some nonempty subset of the fractions aₚ/p has a sum with fractional part in (0,1/K].

For each x=aₚ/p, place the K+1 fractional parts of 0,x,…,Kx into the K half-open intervals of length 1/K. Two fall in the same interval. Subtracting gives integers b and q with 1≤q≤K and |qx−b|<1/K. Set δ=x−b/q. The integer qaₚ−bp is nonzero since p>K≥q, p is prime and p does not divide aₚ. Thus

    1/p ≤ q|δ| < 1/K.

Group the indices by q and by the sign of δ. Any q integer numerators b have a nonempty subset of at most q terms whose sum is divisible by q. This follows by comparing the q+1 successive prefix sums modulo q. For a fixed q, if its positive group has at least q elements, take such a subset. Its sum mod 1 is the sum of its positive errors, which is in (0,1/K). In the remaining case this entire positive group has total absolute error <1/K.

In the negative group, repeatedly remove a nonempty zero-sum subset of numerators modulo q while at least q elements remain. Each removed block has strictly positive total deficit (the sum of −δ), less than 1/K, and its sum of x equals an integer minus that deficit. Fewer than q indices are left over, with total deficit <1/K. If the combined deficit of the removed blocks is at least 1, stop at the first crossing of 1. Before that final block the deficit d lies strictly between 1−1/K and 1, since the last block has deficit <1/K. Those preceding blocks form a nonempty subset whose fractional part is 1−d∈(0,1/K). Otherwise the entire negative group has deficit <1+1/K.

If no desired subset exists, all terms with a given q consequently have total absolute error <1+2/K. Summing 1/p≤q|δ| gives an upper bound Σ(q=1..K)q(1+2/K)=(K+1)(K+2)/2, contradicting the choice of B.

## 2. Bounded multipliers for every coprime D

Set M=∏B. For each p use the inverse aₚ of D(M/p) modulo p, represented from 1 to p−1. The preceding result supplies a subset. Taking the least nonnegative representative of the sum of its aₚ(M/p) modulo M gives an integer j with

    0 < j ≤ M/K,    and    (jD)² ≡ jD (mod M).

Indeed jD is 1 modulo each selected prime and 0 modulo each other prime in B. Thus all B divide the consecutive product (jD−1)(jD).

## 3. Forcing an additional prime

Euler's divergence of the sum of prime reciprocals gives a suitable finite B after discarding the primes at most K and the prime 2. Put Q₀=8M−1. Its Jacobi symbols at −1 and 2 are −1 and +1, respectively, since Q₀≡7 modulo 8. For every p∈B, quadratic reciprocity gives (p/Q₀)=1: if p≡1 modulo 4, both reciprocity and (−1/p) have positive sign; if p≡3 modulo 4, both have negative sign. Here Q₀≡−1 modulo p. None of these numerators shares a prime factor with Q₀.

Write Q₀=Qv² with Q squarefree. These symbol values are unchanged on replacing the denominator Q₀ by Q, by multiplicativity in the denominator and coprimality. All prime factors of the odd Q lie outside B. For sufficiently large n, the first n−1 primes include 2, B, and all the prime factors of Q.

Remove 2 and B from this prefix, call the remaining set T, and write D=∏T=P(n−1)/(2M). It is coprime to M and divisible by Q. With j as in section 2, the positive number jD−1 is −1 modulo Q, so its Jacobi symbol is −1. If its prime factors were all in {2}∪B, its symbol would instead be +1. Hence it has a further prime p outside that set, necessarily also outside T because gcd(jD−1,D)=1.

The product (jD−1)(jD) contains every member of T, every member of B, 2, and p. These disjoint sets have (n−1)−1−|B|+|B|+2=n primes. The corresponding positive index jD−1 gives a(n)+1≤jD≤MD/K=P(n−1)/(2K). This proves the claim for all sufficiently large n.
