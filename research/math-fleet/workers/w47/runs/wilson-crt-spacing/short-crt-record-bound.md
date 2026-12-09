# A uniform CRT modulus bound for the Wilson record problem

Let S consist of n ≥ 2 distinct primes, with product D. There is a positive
r with D dividing r(r+1) and n r ≤ D−1. At the first positive index m
realizing a specified n-prime support threshold, every eligible support
therefore satisfies D ≥ nm+1. The earlier registered modulus condition allowed
D=m, D=m+1, or D≥2m+1.

Order the primes in S. For k=0,…,n let x_k in [0,D−1] be the Chinese
remainder representative taking the value 0 at the first k primes and −1
at the other primes. They give n+1 distinct points, including D−1 and 0.
Some consecutive pair in increasing numerical order has gap g with n g ≤ D−1.
For example, partition the interval into n buckets of length floor((D−1)/n)+1
and take two elements in the same bucket.

In original chain order, every difference of representatives has entries 0
outside a nonempty block and a common sign inside the block. A gap from a proper
block has a zero coordinate and cannot equal 1. The only full-block pair has
gap D−1, also greater than one. Hence g≥2. According to its common sign, take
r=g or r=g−1. At each prime p, r is 0 or −1 modulo p, so their squarefree
product divides r(r+1).

There is a stronger record constraint if 2 belongs to S and n≥3. Apply the
same argument to the n−1 odd primes. Every product r(r+1) is already even. The
new witness therefore has all n prime divisors and 2(n−1)r≤D−2. Hence an
eligible support at a first record must satisfy D≥2(n−1)m+2.

`ShortGap.lean` contains the finite spacing and signed witness lemmas.
`OddShortGap.lean` combines them and proves the automatic parity refinement.
The full chain construction and exact registered-target assembly are being
worked on with the original Wilson worker. The two general lemmas alone do
not prove the conjecture about every later record index.

`audit-short-crt.js` is an independent BigInt implementation using CRT
basis elements, with consistency checks for every prime taken together.
Its 32,752 tests exhaust all supports of size at least two drawn from the first
fifteen primes. It separately verifies the stronger odd-product bound in
16,369 applicable cases. The formal theorem applies to arbitrarily large
supports; this finite audit cross-checks the construction.
