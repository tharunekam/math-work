# Every prime in either fixed cyclotomic cofactor exceeds ten billion

Put A=(13313^64+1)/2 and B=(39937^64+1)/2. Both are odd. If a prime q divides A or B, the corresponding base b has order exactly 128 modulo q: b^64≡−1 modulo q, while b^128≡1. Thus q=128k+1. From 129 through 10^10 inclusive this leaves 78,124,999 integer candidates.

The direct calculation divides the two complete BigInt cofactors by every candidate, making 156,249,998 exact remainder tests. No candidate divides either cofactor. An independent calculation sieves the parameter k by odd primes ≤5000, retaining q itself whenever it equals the sieve prime. For each of the 10,321,915 remaining moduli, six modular squarings test b^64≡−1 for both bases. None of the 20,643,830 layer tests succeeds. Either calculation excludes every prime q in the claimed interval.

The W47 recovery at d288f4ff533b4e4f1c9b56fcd778783afac72b6c contains independent primality certificates for 13313,39937 and the two prime factors of 2^256+1. Its exact 917-digit cofactor agrees byte-for-value with C=(2^3328+1)/((2^256+1)13313·39937). Its transferred manifest does not contain the A/B progression receipts. The two complete A/B calculations above were performed independently in W9061598. Run `node replay-fixed-layers-10e9.cjs` in this directory for full reproduction.
