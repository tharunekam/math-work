# Recovering all admissible origins by divisors

Write the marked coordinate as Z = N/D in lowest terms and write the three finite branch coordinates as 0,p,q with 0 < p < q. The marked point determines the origin u = Z/k for some integer k ≥ 2. An admissible origin has qDk < N. Its ratio at p is j = k(N−pD)/(N−pDk). Thus E = N−pDk is positive and divides k(N−pD). Multiplying by pD and using pDk = N−E proves E divides N(N−pD).

Factor N and N−pD separately. For every positive divisor E of their product, recover k = (N−E)/(pD). Keep the integers with k ≥ 2 and qDk < N. Test the exact ratios at p and q and take an integer square root of their product with k. The divisor condition is necessary, and the two exact divisions complete the integrality test.

On the eleven coordinates supplied by the elliptic-logarithm calculation for the rational isogeny class 21840f, there are 2,104 divisors and 27 candidate quotients. Seven yield three integral ratios. Six of their products are squares. The seventh gives coefficients (9,35,84) and input 10, which fails the square test. This independently checks the quotient elimination in the full classification. The bounds reducing the rational group to those eleven coordinates are documented in [AllOrigins21840f.md](../AllOrigins21840f.md).

Run `node verify.mjs` in this directory. The check uses integer arithmetic throughout.
