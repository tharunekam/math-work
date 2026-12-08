# Erdős 1082(i), checkpoint 42

The one interrupted word from checkpoint 41, `0110100110220`, has 12 compatible assignments of squared-distance ranks. All 12 are impossible under the inherited 18-site, 13-diameter-endpoint assumptions. This completes the eight interrupted binary words. Of the original 179 words, 11 previously tested words still have 26 surviving assignments between them and 30 ternary words await testing.

The verifier reconstructs the three path components of orders 2, 5 and 6 and obtains 26 within-component pair distances. These fall into eight squared-length expressions. Two have fixed rank 2. For the tangent half-angle variables (x,y) of the inherited coordinate model, their equality gives

```
A(x) y² = B(x)
B(x) = 4 x² (1 − x²)²
A(x) = (1 + x²)³ − B(x).
```

The program checks this identity against the reconstructed distance polynomials. It also checks that (A) is positive on (0 < x < 1/4). Every other distance can then be written, up to a common nonzero scale, in the form (p(x)+q(x)y). Its vanishing implies (A p²−B q²=0).

For seven assignments, equal ranks require a polynomial that has no root in this interval. For the other five, four planar points require a three-vector Gram determinant to vanish. For a quartet with ambiguous ranks, the verifier takes the union of all compatible root sets using a polynomial least common multiple. It intersects constraints using polynomial gcd and counts real roots exactly. The JSON certificate records the particular equality or quartets for each assignment. Dropping other constraints enlarges the tested set and preserves each exclusion.

The receipt gives the original input, exact command, software versions, source and output hashes. This is an exact symbolic computation on a conditional case. The whole conjecture requires a Lean proof.
