# All solutions with at most five primes in m

Lehmer’s classification through six primes in n covers this range under n=3m. These computations independently reproduce it. [References](../20261205T1626Z-classical-support/classical-Lehmer-comparison.md)

The complete list of positive integers m with 4φ(m)=3m+1 and at most five distinct prime factors is

    1, 5, 85, 21845, 27874645, 1431655765, 2330987557377365.

Here the restriction is on m itself. There is no restriction on the prime factors of 4φ(m). The result has an elementary finite proof with exact trial division. In particular every other solution has at least six distinct primes.

The equation implies gcd(m,φ(m))=1, so m is squarefree. Arrange its primes increasingly. At a partial product d let A=4φ(d) and k=A−3d. If the missing t≥1 factors have product P and least prime p, the exact equation implies

    k = A [1−φ(P)/P] + 1/P.

All partial defects k are positive integers. Since the loss is at least 1/p, we get p>A/k. If t≥2, the loss is at most t/p and p/P<1. Hence kp≤tA+p/P<tA+1, giving p≤floor(tA/k). For one remaining prime equality instead gives the unique candidate p=(A+1)/k. Adjoining p changes d to dp and A to A(p−1). Start at d=1, A=4, k=1 and use the empty case m=1. For each of the lengths 1 through 5, the resulting finite search contains every possible increasing factorization. Each output is checked by multiplying the factors and their predecessors.

The accompanying Python program uses integer arithmetic and trial division only. At length five it encounters 1, 6, 25, 242 and 18,091 partial products at depths zero through four. The only solution of that length is 5·17·353·929·83623937. At length four the two solutions are 5·17·257·65537 and 5·17·353·929. There is one at each smaller length including zero. Run python3 five-factors-of-m.py to reproduce the transcript.
