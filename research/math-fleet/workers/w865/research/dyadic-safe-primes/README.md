# The primality assertion forces safe primes on a fixed progression

Let D_c(n) be the least positive modulus separating the n integers 2 c^{k(k−1)/2}, 1 ≤ k ≤ n. Suppose c ≡ 3 or 5 modulo 8, |c| ≤ n, n = 2^a, and a ≡ 203 modulo 360, a ≥ 203. If D_c(n) is prime, then it equals the **least safe prime at least 4n−1**, and it lies strictly below 8n. Here a safe prime is a prime p for which (p−1)/2 is prime. Whenever there is a safe prime in [4n−1,6n−6), the displayed identification holds unconditionally for every such signed base.

In particular the base-three primality assertion on these indices alone implies infinitely many safe primes, at least a constant times log X of them up to X, and an eventual upper bound of 2^361 for successive safe-prime ratios. The conjectured limit plays no part in this implication.

## The possible orders

For a unit of order t the triangular exponents distinguish a prefix of length
L(t) = min_{o odd dividing t} (t/o+(o−1)/2). This quantity is increasing under divisibility. For a derivation by opposite-parity factors of 2t see ../safe-and-fermat-prime-equivalence.md. For c ≡ ±3 modulo 8, the order modulo 4n is n: the 2-adic valuation of c²−1 is 3 and each successive squaring adds one. Since L(n)=n, the composite 8n separates the original prefix. If the least modulus p is prime, pigeonhole gives n ≤ p < 8n. It cannot divide c, since |c| ≤ n and equality would require an odd prime p equal to the power of two n.

Write M=p−1. Separation requires L(M) ≥ n > M/8. If 9 ≤ o ≤ M/64 is an odd divisor of M, then L(M)/M ≤ 1/9+1/128 < 1/8. Suppose the odd part of M exceeds 7. If all its prime factors were at most 7, multiplying them successively until first exceeding 7 produces a divisor between 9 and 49, which is impossible for M ≥ 3136. Thus some prime q > 7 divides M and q > M/64. Let h=M/q. If h ≥ 6, then L(M)/M < 64/M+1/12 < 1/8 at the present values of M. Since h is even, h is 2 or 4.

The case h=2 gives a safe prime. For h=4 the bound at o=q is (q+7)/2, so 8n−27 ≤ p < 8n. As p ≡ 5 modulo 8, p=8n−d with d in {3,11,19,27}, and q=2n−(d+1)/4. The remaining case M=b·2^e with b in {1,3,5,7} has exactly the candidate offsets j=e−a shown below, by n ≤ p < 8n.

## Fixed divisors of every alternative

For a ≡ 203 modulo 360 the following divisors apply in the order of the listed offsets. Every divisor f is prime and 2^360 ≡ 1 modulo f. The value divided is b·2^(a+j)+1.

| b | j | respective divisors |
|---|---|---|
| 1 | 0,1,2 | 3,17,3 |
| 3 | −1,0,1 | 7,5,61 |
| 5 | −2,−1,0 | 11,3,7 |
| 7 | −2,−1,0 | 3,37,3 |

For d=3,11,19,27 respectively, the divisors are 3 of q, 7 of p, 3 of p, and 3 of q. All tested integers exceed their recorded divisors. The companion verifier regenerates the offsets and checks every congruence using modular powers.

## Which safe prime occurs

For p=2q+1, L(2q)=(q+3)/2 for q ≥ 5, so p ≥ 4n−5. The sole integer congruent to 3 modulo 4 in [4n−5,4n−1) is 4n−5, divisible by 3 because a is odd. Conversely, at each safe prime p ≥ 4n−1, the hypotheses on c exclude 0 and ±1 modulo p. Its order is q or 2q, and L(q)=(q+1)/2 ≥ n. Consequently every such p separates, and minimality gives the exact least-safe-prime rule. If such a p is below 6n−6, the composite and nonunit estimates in ../signed-safe-prime-cover.md force D_c(n) to be prime, proving the unconditional clause.

Under the primality assertion these dyadic windows contain distinct safe primes for a=203+360i, i ≥ 0. Thus there are at least floor((log₂ X−206)/360)+1 below X for X ≥ 2^206. For any sufficiently large safe prime s, choose the first such a with 4·2^a−1 > s. Then s ≥ 4·2^(a−360)−1; the next guaranteed safe prime is less than 8·2^a. In particular the limsup of successive safe-prime ratios is at most 2^361. For the stated eventual bound itself, the endpoint 4·2^(a−360)−1 is composite: a−360 is odd and 2^(a−360+2)−1 has exponent divisible by 5 (205 modulo 360). Hence s ≥ 4·2^(a−360)+1 for large a, giving the strict ratio bound as well.

The argument is a necessary consequence of the conjecture and a sufficient finite-window criterion. The existence of a safe prime in each listed window remains open.
