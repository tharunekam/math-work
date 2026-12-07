# Excluding the entire 2,5,r support at positive unit defect

**Theorem.** There is no positive integer m with 4φ(m)=3m+1 whose left side is divisible by 5 and has at most three distinct prime divisors. In particular the exclusion of N=2^T·5^b·r^c holds for every choice of positive exponents and every third prime r distinct from 2 and 5.

**Allowed factors.** Put N=4φ(m)=3m+1. Then m is odd, and 3∤m because φ(m)/m=3/4+1/(4m)>3/4 whereas 3|m gives φ(m)/m≤2/3. Also 5∤m since 5|N. A third prime r cannot equal 3 because N≡1 mod 3. For each prime p|m the totient product formula gives p−1|φ(m). Thus when r is present every such p has the form 1+2^a5^e r^f with a≥1 and e,f≥0. The factors of m are counted once each in φ(m)/m=∏(1−1/p), irrespective of multiplicities. The bounds below even allow the candidate p=r.

**Exact finite computation with an infinite tail bound.** Use the rectangle 1≤a≤9, 0≤e≤4 and 0≤f≤3. In the pure 2,5 calculation take f=0 throughout. Retain each value p in the rectangle except 3, 5, and those with a proper divisor in {3,5,7,11,13,17,19}. The retained set C contains every eligible prime in the rectangle. Composite survivors can only reduce the product bound. The exterior reciprocal mass is at most

    E = (5/4)·[r/(r−1)]·(2^(−9)+5^(−5)+r^(−4)).

Indeed 1/p<2^(−a)5^(−e)r^(−f), the total geometric sum is (5/4)r/(r−1), and the three exterior strips have the respective fractions displayed. For the pure calculation omit r/(r−1) and the term r^(−4). Since the product of (1−u) for a finite list 0≤u≤1 is at least 1−Σu, a valid lower bound for the corresponding ratio is

    L = (1−E) ∏_{p∈C} (p−1)/p.

For pure factors the same calculation gives Σ 1/p ≤ E+Σ_{p∈C}1/p < 201/1000 and L>813/1000. If r≥19, all factors carrying r have total reciprocal mass less than or equal to Σ_{a≥1,e≥0,f≥1}2^(−a)5^(−e)r^(−f)=5/[4(r−1)]. Multiply the pure lower bound by 1−5/(4·18) for a bound uniform in r≥19. For smaller r the three-dimensional rectangle gives the following results. The stated numerators are rounded down using exact integer arithmetic.

| Family | Number retained in rectangle | Lower bound for ratio, in millionths |
|---|---:|---:|
| Pure 2,5 | 15 | 813042 |
| r=7 | 63 | 752900 |
| r=11 | 59 | 763607 |
| r=13 | 57 | 786695 |
| r=17 | 53 | 804873 |
| r≥19, using the pure rectangle | 15 | 756581 |

The companion file `five-support-certificate.py` computes these numbers with Python's exact fractions and checks the common threshold 271/360. The proof uses divisibility tests and geometric series only.

**Contradiction.** All three-base rows exceed 271/360 = 3/4+1/360, so the exact ratio forces m<90. On the other hand m>2 and φ(m) is even. Hence T≥3 and N≥8·5·7=280, giving m≥93. In the pure 2,5 case the stronger bound φ(m)/m>813/1000 forces m<4, while N≥8·5=40 gives m≥13. This covers every support containing 5 of cardinality at most three, since N is divisible by 4.

This paper result eliminates one fixed family of supports from the positive-unit-defect series at 3/4. Supports with at least three odd prime divisors and three-prime supports omitting 5 require further arguments.
