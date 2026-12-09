# Positive density with many distinct prime summands in Sun's original problem

Let A(n) count the triples n=p+F_s+F_t² where p is an odd prime, s,t≥2 and at least one Fibonacci value is odd (OEIS A154258), and let B(n) count the distinct odd primes p occurring in its legal representations. Each of the next four sets has positive lower natural density.

1. Even n having more than 3.577 log n distinct prime summands.
2. Odd n having more than 3.635 log n distinct prime summands.
3. Even n satisfying A(n)<0.797 log n.
4. Odd n satisfying A(n)<0.870 log n.

In the first two statements all counted primes can simultaneously be required to lie in [n−n exp(−√log n),n), and both witnessing Fibonacci indices can be required to be at least √log n. The progression modulus is fixed and large; the density conclusions are asymptotic. The exact individual-input conjecture for all n≥5 remains open.

## A second moment for the full two-index family

Let r(m) count representations of m as a prime plus one positive Fibonacci value F_s with s≥2, and set r(m)=0 for m≤0. K. S. Enoch Lee proves that Σ_{m≤X}r(m)²≪X. In his Lemma 3 the original bound is O(X L_F²/(log X)²), with L_F=floor(log_φ X). This result covers the full Fibonacci sequence, and F_s is strictly increasing for s≥2. [Lee, On the sum of a prime and a Fibonacci number, Lemma 3](https://arxiv.org/pdf/1011.0173)

For n≤X, let T be the number of t≥2 with F_t²≤X. Then T=O(log X) and A(n)≤Σ_t r(n−F_t²). Cauchy–Schwarz followed by translation gives

    Σ_{n≤X} A(n)² ≤ T Σ_t Σ_{n≤X} r(n−F_t²)²
                  ≤ T² Σ_{m≤X} r(m)² ≪ X(log X)².

The implied constant is independent of the fixed arithmetic progression. There is no independence assumption between the prime translates.

## Retaining different primes without losing the leading term

Here is a short separation argument sufficient for the first moment. It also avoids requiring the stronger exact double-collision classification in the prior fleet research.

Take t≥3, write x=F_{t−2} and y=F_{t−1}. The identities

    F_t² = F_{2t−2}+x²,      F_{2t−1} = F_t²+y²

follow from Fibonacci doubling and F_t=x+y. Since y≤2x and F_t≤2y, they give

    9F_{2t−2} ≤ 8F_t²,       5F_t² ≤ 4F_{2t−1}.

The two bordering Fibonacci values are consecutive. Also F_{s+1}≥3F_s/2 for s≥2, as F_s≤2F_{s−1}. Thus any two different values from the union of the two axes {F_s:s≥3} and {F_t²:t≥3} differ by a factor at least 9/8. No value from one axis equals a value from the other. The Fibonacci-square case follows immediately by squaring adjacent ratios.

Keep only pairs whose smaller summand is strictly below one eighth of the larger. If M is the larger, its sum with the smaller summand lies in [M,9M/8). The intervals for different M are disjoint. From a retained sum one recovers its larger term and its axis, and then the smaller term and both indices. Hence all retained pairs give different shifts. For fixed s each discarded comparable pair has F_t² in [F_s/8,8F_s], an interval with endpoint ratio 64. Successive Fibonacci squares grow by at least 9/4, so there are at most seven such t. Discarding both initial axes of index 2 and all comparable pairs removes O(log X) pairs from the full rectangle. Each pair contributes at most π(X)=O(X/log X) possible primes. Consequently the first moments of the indexed and distinct-prime counts differ by O(X), globally and in any fixed progression. In particular the leading coefficient c(q,a) in the companion note holds for both.

## Simultaneously growing indices and primes near the input

Work on X/2<n≤X with L=log X. In addition retain only pairs with s,t≥√L and each of F_s,F_t²≤(X/4) exp(−2√L). Binet's formula shows that shortening either edge removes O(√L) indices. This costs O(L^{3/2}) pairs from the full rectangle, and thus O(X√L)=o(XL) total prime incidences. The comparable pairs just bounded cost only O(X). For a remaining pair, its smaller-distance condition and index bounds are valid on the whole dyadic block, and

    n−p = F_s+F_t² ≤ (X/2)exp(−2√L) ≤ n exp(−√log n).

Distinct pairs in the retained family give distinct p at every individual n.

Fix a residue a modulo q with c=c(q,a)>0. The first moment of the retained count G_X(n) over this block and progression is (c/(2q)+o(1))XL by subtracting the two full means at X and X/2. It is pointwise at most A(n). For b<c let J denote the block members in this progression with G_X(n)>b log n. All remaining members contribute at most (b/(2q)+o(1))XL. Thus Σ_J G_X(n)≥((c−b)/(2q)+o(1))XL. The second-moment bound and Cauchy–Schwarz yield |J|≫_{q,a,b} X for every sufficiently large X. This is positive lower natural density and proves the high side for the near-input, distinct-prime version. For b>c use the original first moment and log n≥log X−log 2 in the block. At least a fraction 1−c/b−o(1) of the block's members of the class satisfy A(n)<b log n, proving the low side. The exact local coefficients also describe limsup and liminf bounds.

## Independently counted progressions

The modulus Q and the period P=5040 are as in the companion note. In each of the four starting classes, one CRT coordinate was reconsidered at a time while keeping parity fixed. The final classes are stationary under all one-coordinate changes for their respective objectives. The density theorem needs only their counts. A separate bit-mask enumeration verified every one of the 25,401,600 index phases in each class.

| Parity and bound | Residue modulo Q | Admissible phases | Local coefficient |
| --- | --- | ---: | ---: |
| Even high | 6713851068828240920881273333084760680632352381656286 | 5754472 | 3.577736435 |
| Odd high | 11252218505098347075991242494972302722571358664786001 | 5847464 | 3.635552490 |
| Even low | 7041775984821203887119110061582504165672395904184010 | 1281446 | 0.796715328 |
| Odd low | 10186574146487985209696389133565584833460637614272745 | 1398028 | 0.869198028 |

The exact coefficient is Q times the admissible phase count divided by 2φ_E(Q)P²(log φ)². Rational verification of these more precise thresholds uses 0.4812118<log φ<0.4812119. The two-sided exponential bounds and all rational comparisons are recorded in `verify-density-thresholds.py`.

Reproduce the finite optimization and independent verification with:

    node optimize-classes.cjs refined-classes.json > optimized.json
    node verify-classes.cjs optimized.json
    python verify-density-thresholds.py optimized.json

This argument uses the fixed-modulus prime number theorem for its first moment and Lee’s proved second moment. It is a mathematical proof with exact finite computations. The Lean companion sources state finite and algebraic steps; their kernel status is recorded separately. [Earlier fleet work on exact shift collisions](https://github.com/tharunekam/math-work/blob/681511bdf83e0f4f845acdee080c40326decf285/research/math-fleet/workers/w47/runs/a154258/shift-collisions/EXACT.md)

An independent finite comparison at X=250,000,000 counts 8,955,755,389 indexed triples and 8,610,771,106 distinct input/prime incidences. The separated family supplies 6,474,865,424 of them. `node check-distinct-incidences.cjs` reproduces six cutoffs using exact Lehmer prime counting.
