# A free first row around the public nine-factor signing

For unshifted degree 136, any flat signing must change at least eight already present signs in rows 2 through 9 compared with the public degree-135 input. Every sign in row 1 and every output coefficient is free. All four newly appearing signs at degree 136 are free as well. This is a neighborhood theorem for one specified input. The degree-136 existence problem remains open.

Fix the eight higher rows provisionally, padding their three fresh signs at degree 136 with +1, and denote their integer product by Q. For each degree n≥1, given all first-row signs a_1,…,a_{n−1}, the output is Q_n+Σ_{1≤j<n}a_j Q_{n−j}+a_n. Branch on both possible a_n and retain exactly the branches of absolute value at most one. At n=136 independently choosing signs in the new higher slots at weights 2,4,8 subtracts 2k for any 0≤k≤3, since all cofactors have constant one. The scalar test tries these possibilities. An indicated positive would be checked by a fresh nine-row BigInt convolution.

Enumerate the previously present higher-row sign flips in increasing weighted degree, with ties by weight. After the scalar tree dies at its first impossible degree d an untried flip of degree greater than d cannot change the failure. For a legal flip (w,e), the new higher-row product is Q−2sX^e Q/F_w(X^w), where s was its previous sign. Formal division by the constant-one row computes the cofactor exactly to the required degree. All surviving first-row prefixes through e−1 are identical before and after the flip and can be reused. The second implementation at radii up to four recomputes the scalar tree from its root at each trial and agrees with the optimized enumeration. At depth ≤136 all eight-row absolute coefficients are bounded by the unsigned eight-row product, whose maximum is 1,317,498. Its cofactors have the same bound, and even the unsimplified inner sums are safely exact in binary64. Raw nine-row positives use a separate integer multiplication.

| Maximum higher edits | Tested higher-row assignments including the unchanged input |
| --- | ---: |
| 1 | 245 |
| 2 | 1,780 |
| 3 | 10,439 |
| 4 | 46,846 |
| 5 | 177,880 |
| 6 | 595,887 |
| 7 | 1,804,340 |

At radius seven the six earliest-flip ranges (2–6, 7–10, 11–20, 21–39, 40–68, 69–135) respectively tested 723776, 210675, 223358, 189380, 182967, 274189 raw assignments. The unchanged input occurs in all six totals. A total of 9,601,776 scalar recursion steps was spent across the six independent partitions. Different raw assignments may induce the same higher cofactor.

There is a second check with a different type of freedom. Hold the product through 135 fixed, choose any two rows at weights a,b, and allow their entire words to change freely as long as their pair product stays equal through 135. The unit ratio between two possible versions of the first factor has only a-multiple exponents, and, by the equality of products, is also the inverse ratio of the b factors. It therefore lives on multiples of lcm(a,b) in the truncated series ring. At successive such exponents enumerate its coefficient by choosing either sign of the transformed first row; compute the inverse coefficient from the unit condition and check every affected residue of both rows before advancing. This is exhaustive for a single pair replacement. Breadth-first closure from the public signing under all 36 pairs contains exactly 64 raw assignments (368 directed nonidentity neighbor incidences). Every member reproduces the entire public output through 135 by explicit integer multiplication. With all four fresh positions omitted, their degree-136 offsets lie between −27 and −21, so none extends.

    node free-host-check.js public-135-input.json 3
    node free-host-check.js public-135-input.json 7
