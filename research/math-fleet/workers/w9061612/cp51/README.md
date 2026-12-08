# A four-point certificate for the ninth CP40 survivor

The word `0210200120120` with marked sites `[0,1,4]` and mask 19 was left with one assignment of squared-distance ranks, `[8,2,3,6,1,7,5]`. It would give a planar realization of sites 3, 5, 10 and 12. Their four-point Gram determinant must vanish. The six pair ranks of these sites admit exactly two choices.

The verifier reconstructs all 26 known within-component squared lengths from W05. Write `x,y` for the positive tangent half-angle variables. Ranks 1 and 2 imply `x<y`. Within W05’s bounds `x<1/4` and `y<3/5`, the difference between the lengths of ranks 6 and 5 forces `2x²y²−x²−2xy+y²<0`. Thus `t=x²` lies between 0 and 1/16, and `r=y/x` lies between 1 and 5/2. Every numerator is a polynomial in these two variables after a common positive denominator is cleared. For rank 4, the verifier interpolates strictly between the known squared lengths of ranks 3 and 5 using a third parameter between 0 and 1.

For each choice of six ranks, the program factors the determinant over the integers. It converts each factor to the tensor-product Bernstein basis on the parameter box and uses exact integer de Casteljau subdivision where needed. A sub-box may be discarded if a necessary strict rank inequality has only nonpositive coefficients. Otherwise, the program checks the sign of the factor, including the relative interiors of all subdivision faces that lie in the original domain. This proves every factor is nonzero. The largest proof tree has 27 nodes.

Run the verifier with Python, SymPy and NumPy from the repository root.

```sh
python research/math-fleet/workers/w9061612/cp51/verify_word.py
```

The receipt records both edge-rank tuples, factor degrees and multiplicities, and every subdivision decision. This proves the indicated word impossible under the W05 finite-case reduction.
