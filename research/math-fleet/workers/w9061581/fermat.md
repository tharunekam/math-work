# Exact cycle for every n = 2^h + 1

Let h ≥ 1 and n = 2^h + 1. For the exact first-return map in A226014, the h successive values before returning to 1 are

    n − 2^h, n − 2^(h−1), …, n − 2.

The first term equals 1. For j ≥ 2, doubling n − 2^(j−1) gives (n − 2^j) + n, and n − 2^(j−1) is odd. The final term n − 2 maps to 1 since (n − 2) + n = 2^(h+1). These h values are strictly increasing when h > 1, which proves the least positive return time is exactly h, also for h = 1.

Thus the first alternative n − 1 = c·2^x holds precisely when h is a power of 2: the equation is 2^h = h·2^x, and if h = 2^r its solution x = 2^r − r is positive. For h ≥ 2, n + 1 = 2(2^(h−1)+1) has an odd factor greater than 1. It follows that all potential composite counterexamples within n = 2^h + 1 have the form F_k = 2^(2^k) + 1. Their orbit condition always holds. The only remaining test is the registered base-10 period condition. The same large-scale family occurs for the related multiplicative-order sequence [A243050](https://oeis.org/A243050).

## Factor certificates for 25 Fermat indices

If q divides F_k and a positive odd u and a power of 2 called v satisfy y = 10^v mod q, y^u = 1 mod q and y ≠ 1 mod q, the order of y has an odd divisor greater than 1. Thus the order of 10 modulo q cannot be a power of 2. In particular 10^(F_k−1) cannot equal 1 modulo q, which rules out F_k. These modular certificates require no primality assumption on q. The integers u and v used below are the odd and power-of-two parts of q−1.

The accompanying script verifies each q divides F_k by computing 2^(2^k) modulo q. It then computes the two modular powers certifying the odd-order obstruction. This excludes every index from 5 through 32 except 20, 23 and 24. The displayed known factor 167772161 of F_23 passes the test, and this argument does not decide F_23. F_20 and F_24 had no factors in the cited table. The five smaller Fermat numbers F_0 through F_4 are prime.

The input factors are from [Catherine Cowie's Fermat number table](https://64ordle.au/fermat/small/), compiled from the work of Wilfrid Keller and the credited discoverers. The transcript records each divisor, power-of-two part of q−1, residue y and resulting status. Composite Fermat numbers of other indices and the remaining inputs to the full registered conjecture are open here.
