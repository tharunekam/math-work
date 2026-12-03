# Three mathematical research checkpoints

## Central binomial witnesses, OEIS A248125

For every positive integer $n$, there is a positive integer $m$ such that $m+n$ divides the sum of the central binomial coefficients at $m$ and $n$. The proof constructs a witness using two primes and checks the remaining small inputs exactly. An independent implementation reproduced all 396,739 finite cases. [Proof and original conjecture](a248125/README.md) · [Independent audit](a248125-review/README.md)

The stricter requirement $m<n$ holds for $67\le n\le10^7$, except 364 and 408, and for every $n\ge2^{2048}$. Exhaustive checks show that the two named exceptions have no smaller witness. The range $10{,}000{,}001\le n<2^{2048}$ remains unresolved. [Smaller-witness argument](a248125/strict-witnesses.md) · [Independent finite receipt](a248125-review/finite-receipt.json)

## Distinct prime factors of five consecutive integers, OEIS A396018

The first start with 21 distinct prime factors in the product is 14,086,369. With 22 it is 30,004,741. Exact factorizations already establish that both published values were too large. Two independent sieves agree on those minima. The segmented scan through 12,000,000,000 gives the first start with 27 distinct prime factors as 7,319,328,937. The conjecture that the sequence increases everywhere remains unresolved. [Results, certificates and reproduction](a396018/README.md)

## Splitting subspaces, MathOverflow 230767

An exhaustive scan of the 18 listed prime-base field triples found only the distinguished subfield after normalizing by a nonzero scalar. For instance, at $(q,n,m)=(2,4,3)$, 156 normalized subspaces passed the initial ratio test and only one satisfied all the splitting conditions. The general classification remains open. [Finite scan and method](mo230767/README.md)

These checkpoints contain written arguments, exact computational checks and their reproduction instructions. No complete target in this packet has a Lean acceptance verdict.
