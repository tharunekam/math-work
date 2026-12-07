# Converting complete coordinate-height bounds to complete signed-total bounds

Write T=|x+y+z| for the three odd substituted coordinates x,y,z, reflecting their signs together to make their sum positive. This reflection also changes the sign of the fixed cubic value N=210768. Their three pair semisums u,v,w have sum T and satisfy 24uvw=T³−T±N. For T≥125 this implies 27uvw>T³. If all three were nonnegative, arithmetic mean–geometric mean would give the reverse inequality. Because the product and total are positive, exactly two pair semisums are negative. Write those as −a,−b, with 0<a≤b. The third is T+a+b. Their product is C=ab(T+a+b), and the maximum absolute original coordinate is H=T+2(a+b).

Suppose every candidate obeys a≥A>0; a complete fixed-pair-sum census supplies this input. Put s=a+b. Then ab−A(s−A)=(a−A)(b−A)≥0. Multiplying by 4(T+s) gives
`A((H−A)²−(T+A)²) ≤ 4C`.
For any certified coordinate-height ceiling B≥A this yields H≤B whenever
`T³−T+210768 ≤ 6A((B−A)²−(T+A)²)`.
The left side increases and the right side decreases for T≥1. It therefore suffices to test the greatest T claimed, and the next odd T can be checked to verify sharpness of the numerical transfer criterion.

With A=65, B=64,000,000,000 gives all odd T from 125 through 116,898,167. B=128,000,000,000 gives 185,564,349; B=256,000,000,000 gives 294,565,119. Each entry is an implication conditional on independently completed exhaustive fixed-fiber and height runs. Existing small-total direct searches cover 1≤T<125. The bounds involve no assumption on the individual coordinate heights of witnesses with those totals; that is the conclusion derived from the inequality.

`HeightToTotal.lean` gives the sign test, the algebraic estimate, its monotone transfer to all smaller totals, and the exact three endpoint comparisons. `node research/fixed-sum-descent/height-to-total.mjs` independently computes the maximal odd endpoints with integer arithmetic.
