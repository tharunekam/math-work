# Exact number of sextic witness parameters in every binary field

Let I_g count the s in GF(2^g) satisfying the two binary trace conditions and having irreducible t³+(s²+s+1)t+(s+1)(s²+s+1) in ALL-SEXTIC.md. Each such s determines three conjugate degree-three elements and a six-input derivative fibre. This is the number of parameters in this construction; different parameters can give the same output.

For a polynomial P(T)=∏(1−α_iT), define S_g(P)=−Σ α_i^g. Use the following six polynomials in ascending coefficient order; they are also in curve-counts.json. Let A_g=S_g(P₁)−S_g(P₂)−S_g(P₃), B_g=S_g(R₁)−S_g(R₂)−S_g(R₃). The exact parameter count for every g≥1 is
```
12 I_g = 2(2^g+1) − 4 [2|g]
         −3(1+(−1)^g)(1−[3|g]) + 3A_g−B_g.
```

| Curve | Coefficients of Frobenius numerator |
|--|--|
| P₁ | 1, 1, 2 |
| P₂ = P₃ | 1, 2, 3, 4, 4 |
| R₁ | 1, 3, 6, 10, 12, 12, 8 |
| R₂ | 1, 3, 6, 11, 15, 18, 24, 36, 60, 88, 96, 96, 64 |
| R₃ | 1, 3, 6, 11, 21, 30, 42, 60, 84, 88, 96, 96, 64 |

The genera of the three Artin–Schreier curves on the projective s-line are 1,2,2, and the genera of the three corresponding double covers of the cyclic cubic are 3,6,6. For each, the smooth point count is exactly 2^g+1+S_g, because the underlying compact curve has genus zero and there is a single lifted point above each rational pole. Hence the first 2·genus power sums determine its entire numerator by Newton's identities. This establishes the all-g recurrence once those finite computations are certified.

The checker enumerates every s in degrees 1 through 16 using verified primitive binary polynomials. Splitting of the cyclic cubic at each unramified allowed s is tested by computing t^(2^g) modulo that cubic: it equals t precisely when all three roots are rational. Over s=1 the normalized fibre is split, as a simple rational root is present. The fibres over zero and infinity split precisely for 3|g, in both cases by the irreducible binary cubic X³+X+1. Each of the two geometric roots of s²+s+1 has one rational point above it if g is even. The checksum on the genus-zero cubic verifies that these fibre sizes sum to 2^g+1 in every tested degree. The finite character sums are accumulated with every pole omitted and the values at infinity included.

In the formula, when f is regular at s=0 it has value one, and h and f+h both have poles there. Each excluded s with P=0 contributes only the constant term of the indicator expansion. At s=1 and at infinity both character values are +1, hence the expanded indicator contributes zero. This gives 4H=2^g+1−2[2|g]−(1+(−1)^g)+A_g downstairs and 4J=2^g+1−2[2|g]−3[3|g](1+(−1)^g)+B_g on the cubic. The identity I_g=H−J/3 yields the displayed formula. The computations verify the expected Frobenius reciprocal symmetry and test each resulting linear recurrence through degree 16.

The first sixteen exact counts, starting at g=1, are 0, 0, 0, 4, 15, 0, 21, 48, 90, 160, 297, 696, 1391, 2800, 5550, 10560. In particular the degree-96 construction has 10,560 compatible parameters. The separate original-field certificates cover g=2,3,6 despite their empty parameter sets. Genuinely four-uniform g=1 remains the only mathematical exception in the full sextic theorem.

    node count-cyclic.js
