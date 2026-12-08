# Letting the prime cutoff grow with the prescribed input

Session `sess-20261208-2234-4020`. Write P(y) for all primes p≤y that are 3 modulo 4 and are ordinary in the sense of the [lifting theorem](README.md), together with any chosen set of at most four of the remaining inert primes up to y. The following statement is uniform in that choice and in the input.

Fix 0<a<1 and put y=a log log n. For every ε>0 and all sufficiently large n with 4∤n, at least (log n)^(2−2a−ε) distinct positive residuals from Sun's restricted offsets have even valuation at every p in P(y). The shapes can also be chosen so every one of the residuals is 1 modulo 4. If y tends to infinity with y=o(log log n), the corresponding bound is (log n)^(2−ε). If at most four inert primes up to y are simultaneously Wieferich for bases 3 and 5, P(y) can include all inert primes up to y. Larger primes still matter to the sum-of-two-squares criterion.

## Estimating the period

Let V(y) be the least common multiple of p−1 over primes p≤y. We first show log V(y)=o(y). All powers of primes of exponent at least two have aggregate von Mangoldt weight O(√y (log y)²) up to y, by summing the trivial bound y^(1/k) log y over 2≤k≤log₂ y. For a fixed δ>0, primes q≤δy contribute at most (δ+o(1))y by the prime number theorem. If q>δy divides p−1, then p=kq+1 for some positive integer k≤1/δ.

For each fixed k the number of primes q≤y with kq+1 prime is o(y/log y). To see this for even k, choose a fixed product of odd primes ℓ∤k. Apart from finitely many exceptions, the prime q avoids the unit residue −k⁻¹ modulo every such ℓ. The prime number theorem in fixed arithmetic progressions bounds the upper relative density among primes q by the product of (1−1/(ℓ−1)). This tends to zero as the list of ℓ grows, by divergence of the sum of reciprocals of primes. For odd k the same assertion is immediate by parity. Thus primes q>δy contribute o(y) in total for each fixed δ. Letting δ tend to zero proves the claim.

The period in the five-offset construction divides
$$
 V(y)\prod_{p\le y,\ p\equiv3\pmod4}p^2 .
$$
The prime number theorem in the two unit classes modulo four therefore gives log M ≤(1+o(1))y. The implied error depends only on y. The construction does not require knowledge of the factorization of the prescribed n.

For the three fixed parity-compatible shapes in the lifting theorem one can choose D=2 and α≤4. With t=⌊log n/(6M log 9)⌋ the explicit bound 2α·9^(D+3Mt−1)<n holds for sufficiently large n. For y=a log log n we have M≤(log n)^(a+o(1)), so t²≥(log n)^(2−2a−ε) eventually for each ε>0. For y=o(log log n) the period is at most (log n)^o(1). The t² residuals are distinct by the separated ranges of the first restricted square, as proved in the accompanying theorem.

The analytic inputs used in the period estimate are the prime number theorem in a fixed arithmetic progression and its ordinary case. For the prime-counting statement see [Kiran Kedlaya, *Notes on analytic number theory*, §5.4](https://kskedlaya.org/ant/chapter-5.html). The corresponding fixed-modulus log-weighted statement follows by partial summation. All auxiliary moduli are held fixed as y tends to infinity, before enlarging the finite set of test primes.
