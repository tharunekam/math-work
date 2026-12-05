# Binary weight bounds on all invertible exponents

If 40 divides n and an invertible GF(2^n) power exponent d has differential uniformity at most four, then its binary Hamming weight is at least 39. Similarly 8 dividing n implies Hamming weight at least seven, excluding all cubic support throughout those dimensions.

For any subdegree r dividing n, the restriction is an invertible power on GF(2^r) of differential uniformity at most four. For even r every power permutation has uniformity at least four, since it restricts to either x or x² on GF(4), whose full derivative at one is constant. In particular the complete classification for uniformity four at r=40 also rules out lower uniformity. DEGREE40.md shows that only the inverse orbit survives. Its positive representatives modulo 2^40−1 are 2^40−1−2^j, for 0≤j<40; each has exactly 39 set bits.

Reduction of d modulo 2^r−1 cannot increase its binary weight. Place its set bits into r cyclic positions by folding indices modulo r. Each carry replaces two tokens at one position with one at the next position, preserving the residue and decreasing the token count. This terminates with at most one token at each position. For any nonzero residue this is the unique canonical binary expansion modulo 2^r−1. For zero, the ordinary representative also satisfies the inequality. Applying this at r=40 gives the stated lower bound. The bound concerns forward exponents and also applies to their compositional inverses, which have equal uniformity.

For r=8 the exhaustive check in degree8-base.csv uses primitive polynomial X^8+X^4+X^3+X²+1. All 128 unit exponents fall into 16 Frobenius orbits. The only survivor has canonical representative 127 and exact uniformity four. Each remaining orbit has a reproducible six-input certificate. The two independent field implementations reproduce all 15 rejections and the unique positive. The same carry proof gives the weight-seven lower bound. The prior W23 DensityWeight.lean already states binary_weight_mersenne_reduction_le and eight_divides_min_binary_weight. The r=40 corollary uses the additional full degree-40 classification.

```sh
c++ -O3 -std=c++17 subfield_sieve.cpp -o /tmp/a401119-base
/tmp/a401119-base 8 0x1d > degree8-base.csv
python3 check_base.py 8 0x1d degree8-base.csv
```
