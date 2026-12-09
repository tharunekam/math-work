# The sharp radius after excluding the smallest square board

Fix a certified rank \(k\), let \(u=kz/(mn)\), and consider the matching-recurrence numerator \(P_{m,n}(mn u/k)\). On the real parameter region
\[
m,n\ge k,\qquad\max(m,n)\ge k+1,
\]
its sharp common open zero-free disk is attained precisely by the boards \((k+1,k)\) and \((k,k+1)\). Each of these two boards has a single zero on the bounding circle, at its positive real endpoint, and that zero is simple. Every other board in the region has no zeros even on the closed disk. In particular this yields the exact optimal bound for **all admissible integer boards other than the \(k\)-by-\(k\) board**. Arbitrarily small positive *real* perturbations of that square are outside this theorem's parameter region.

## Proof and scope

By symmetry, work with \(m=k+1+M,\ n=k+N,\ M,N\ge0\). The original triangular recurrence gives the previously certified polynomial \(V=k^d P_{m,n}(mn u/k)/(mn)^k\), with \(d=k(k-1)/2\). Substitute \(1+M\) for its first offset variable and re-expand by the binomial theorem. This affine change of variables is exact at every real \(M,N\). A separate univariate normalized-pivot recurrence reconstructs the full primitive polynomial both at the corner \((0,0)\) and the anchor \((1,1)\).

At the corner, let \(p\) be that primitive polynomial. The certificate isolates a sign change in a rational interval \((l,h)\) and gives a strictly negative upper bound on \(p'\) there by Taylor expansion at \(l\). Write \(\rho\) for the resulting simple real root. The finite set of denominator poles is disjoint from \([l,h]\), so the numerator zero is not canceled in the reduced rational function. It is a zero of the continuation past the first pole; it is not a claim of convergence of the defining exponential integral at that point.

Set \(A(s)=(1+s)^d V(M,N,\rho(s-1)/(s+1))\). For each integer \(0\le j<d\), every coefficient of \(M^aN^b\), \(0\le a,b\le2d\), in \([t^{2j}]|A(it)|^2\) is strictly positive. The top coefficient is the square of the real \(V(M,N,\rho)\), so it is nonnegative. In \(V(M,N,\rho)\) itself, the constant coefficient is zero by definition of \(\rho\) and all other coefficients are strictly positive, including those of \(M\) and \(N\). The finite imaginary axis parametrizes the bounding circle except for \(u=\rho\). Consequently the corner's only boundary zero is its real endpoint, and no other member of this whole quadrant has a boundary zero.

For completeness, the angular sign checks use rational endpoints and an explicit error bound, not rounded evaluations at the root. If \(V=\sum v_{abj}M^aN^bu^j\), put \(T=2^d\sum |v_{abj}|2^j\). On \(0\le r\le2\), the sum of absolute Cayley coefficients is bounded by \(T\), and that of their derivatives by \(dT\). At a lower rational bound on \(\rho\), floor every Cayley coefficient to a multiple of \(1/Q\). With \(E=(d+1)^3\) and refined interval width \(\delta\), the error in any squared-modulus coefficient is at most
\[
2dT^2\delta+2TE/Q+(E/Q)^2;
\]
for an endpoint coefficient use \(dT\delta+1/Q\). Each exact packed-integer minimum exceeds the appropriate bound. The coefficient separation in each packing is larger than twice the maximum possible absolute digit, so the recovered minimum is exact.

Integer Schur reduction at both radii \(l,h\) independently counts zeros of the corner and anchor polynomials. At \(h\) the counts are one (corner) and zero (anchor), with no boundary roots. At \(l\) both counts are zero. Thus the corner's unique root on or inside \(\rho\) is its simple positive root. The punctured parameter quadrant is path connected, and its boundary circles at \(\rho\) are zero-free. The argument principle keeps the interior count equal to that of the zero-free anchor throughout this region. Reflection in the parameter diagonal gives the other half of the asserted theorem.

The certificate records the exact polynomial, isolating interval, poles, strict Schur steps, angular minima, integer denominator, and outward error bounds. The rounded radii below are for orientation. The arguments concern exact finite-rank recurrence numerators, not an all-ranks Lean verdict.

## Reproduce

Install the dependencies of the sibling circle-family scripts (Python/SymPy for regeneration). The Python version performs the signed integer products internally. For higher ranks, the checked GMP implementation from that directory performs the same products with centered integer digits.

~~~sh
python rectangular_corner.py 5
g++ -std=c++17 -O2 ../circle-family/rank_circle_products.cpp -lgmpxx -lgmp -o fast-products
python rectangular_corner.py 7 ./fast-products
~~~


## Verified ranks

| Rank | Sharp radius after excluding the square | Angular signs | Endpoint signs | Exact data |
| ---: | ---: | ---: | ---: | --- |
| 3 | 1.244825231829425 | 147 | 15 | [certificate](RECTANGULAR_CORNER_3.json) |
| 4 | 1.117966976504927 | 1,014 | 48 | [certificate](RECTANGULAR_CORNER_4.json) |
| 5 | 1.070503389278179 | 4,410 | 120 | [certificate](RECTANGULAR_CORNER_5.json) |
| 6 | 1.047152502307561 | 14,415 | 255 | [certificate](RECTANGULAR_CORNER_6.json) |
| 7 | 1.033840030915969 | 38,829 | 483 | [certificate](RECTANGULAR_CORNER_7.json) |
| 8 | 1.025501263633815 | 90,972 | 840 | [certificate](RECTANGULAR_CORNER_8.json) |
| 9 | 1.019921429272097 | 191,844 | 1,368 | [certificate](RECTANGULAR_CORNER_9.json) |
| 10 | 1.015999604180146 | 372,645 | 2,115 | [certificate](RECTANGULAR_CORNER_10.json) |

The rank-three endpoint is, for example, the unique real root in its displayed interval of the cubic \(54-87u+45u^2-8u^3\). At every rank covered by the table, the interval is disjoint from the corner’s denominator poles.
