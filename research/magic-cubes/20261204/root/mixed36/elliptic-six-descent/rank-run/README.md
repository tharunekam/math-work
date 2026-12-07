# Two known-point cubic-field auxiliary curves

For each of `h=57,868`, write `m=6h` and `a³=16889935468`. The exact integral cubic-field curve is `y²=x³−h a²(a−h)³`. Its named point is `(a(a−h), a(a−h)²)`. With `k=12N/m`, `β=108a²` and `δ=k−β`, multiply the two coordinates by `(β/h)²` and `(β/h)³` to recover the original model in the parent descent. The script checks these identities in the number field.

Run `sage -python rank_case.py 57` or `sage -python rank_case.py 868`. Each input has an independently verified nontorsion point. The two-descent asks whether the upper rank bound is below the cubic field degree 3. The run records Sage's version, model, parameters, output, group points, exit code, source commit and Docker digest. A timeout does not give an upper bound. A successful upper bound alone leaves subgroup-index and rational-image Chabauty computations. Coverage is restricted to these two auxiliary curves, out of the parity classes and covers in the parent notes.

Reference for the number-field interface and meaning of its return values: https://doc.sagemath.org/html/en/reference/arithmetic_curves/sage/schemes/elliptic_curves/ell_number_field.html
