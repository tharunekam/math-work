# Exact half-support enumeration

The shell enumerator groups each squarefree integer by its largest prime. Below that prime the smaller support is split into two parts. The initial ordering of the first-half Euler ratios uses approximations. Every neighboring pair is then checked by exact integer cross-products. If any pair is reversed, the code sorts the entire list by exact cross-products. Each second-half support gives one interval in that order on either side of the target. Prefix sums of reciprocal weights give its entire harmonic contribution.

For an exponent \(r/d\), the eligibility comparison is the integer inequality \(p^d |b\varphi(m)-am|^r\le(bm)^r\). The two shell endpoints are also tested as integers. Floating point supplies an initial search index. The code then moves in the exact monotone order until both neighboring positions certify the required boundary, including equality. Thus the starting approximation can change the runtime without changing the result.

The largest-prime decomposition is disjoint. If \(Q\) is the full primorial and the two half primorials are \(Q_1,Q_2\), a pair contributes
\[
 \frac{Q}{pQ_1Q_2}\frac{Q_1}{m_1}\frac{Q_2}{m_2}
 =\frac{Q}{pm_1m_2}.
\]
This proves the common-denominator weights. The separate smallest-half enumeration covers every pattern with no larger selected prime, including the empty support.

The reference comparison includes 64 exhaustive cases over four centres, four scales and four prime exponents. It also verifies all ten original linear-cutoff samples. Independent full integer binary searches and the corrected approximate-index search return identical counts and rational weights at H=384 and H=448. At H=512 the exact method counts 32,239,288 positive-shell patterns and 33,320,922 negative-shell patterns, using 42 possible primes. The normalized sums there are approximately 0.036871280911672466 and 0.04803563471377876.

These finite values establish the exact arithmetic samples. Whether the two signed normalized sums have a common finite positive limit remains unresolved.
