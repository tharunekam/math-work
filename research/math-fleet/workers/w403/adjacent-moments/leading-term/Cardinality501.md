# Extension through cardinality 501

All odd ordinary and exceptional cardinalities at most 501 satisfy the factorial-moment inequality for arbitrary index heights and exceptional size at least three. The 41,584 cardinal pairs surviving the elementary symbolic exclusions reduce to 925 pairs, with 1,249 choices of minimum weight and product-exponent difference. The checker exhausts 373,236 prefixes. The largest exponent visited is 441. All 138 uses of the exact high-exponent fallback are included in the receipt. There were zero compatible equal prefixes and zero terminal collisions.

The formulas and directed rounding proof are in Cardinality301.md. The independent checker direct_cardinality.cjs uses unrounded full-degree integer moments. For a prefix of p assigned weights, r=n−p and product P, the leading-normalized lower bound times (d+n−1)! equals (d+r−1)! W_(d+r)(prefix)/P. The coefficient of the first unassigned reciprocal is given by replacing r with r−1 on the numerator. The ratio bound 4/(2M′−1) from Cardinality301.md therefore applies using only integer products and comparisons. When comparing the two sides the factor (3−1)!=2 and the prescribed difference of exponent sums are included explicitly.

The unrounded replay of all 701 cases through 301 independently visited 196,577 prefixes, with maximum exponent 334 and no collisions. Its node totals and maximum exponents matched for each individual case. The 501 result above uses the fixed-point checker and its exact fallback.

Run `node fixed_cardinality_301.cjs 501` for the 501 certificate, or `node direct_cardinality.cjs 301` for the completed direct replay.
