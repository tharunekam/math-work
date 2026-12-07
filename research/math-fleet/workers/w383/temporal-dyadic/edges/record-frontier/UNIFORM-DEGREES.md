# Uniform Newton degrees at the right boundary

The maximal temporal Newton degrees of one right-moving column, over all initial rows normalized at the black edge, are as follows for depths zero through 24.

```text
0, 1, 1, 2, 4, 7, 8, 16, 25, 32, 58, 63, 64, 128, 193, 256, 450, 512, 963, 1024, 1988, 2048, 4037, 4096, 8134
```

At each width the program visits every state of the normalized finite spatial prefix. The top column of each directed orbit gives a cyclic Boolean time word. Its degree is invariant under time shift since the smallest vanishing power of the time difference operator is invariant. For a word of dyadic length 2H, equal halves reduce the computation to the first H positions. Otherwise the degree is H plus the degree of the bitwise difference of its two halves, because the H-th finite difference is a shift by H plus the identity over the two-element field. The identically zero word has degree −1.

An independent subset Möbius transform verifies every separate cycle computation through depth 16. The influence of correlations between adjacent columns is already visible at depths two and eleven. The independent-degree envelope would allow degrees two and 64 at those columns, while the actual all-input maxima are one and 63. The degree-63 result also follows from the 64-step return and a finite witness of degree 63. At depths 12–24 the observed maxima attain the two-input OR envelope seeded by those tightened bounds. These are finite calculations on real moving columns; the stationary strict-interior nonlinear degree criterion remains open.
