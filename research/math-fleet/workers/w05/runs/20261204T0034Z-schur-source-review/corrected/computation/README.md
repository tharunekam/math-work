# Exact finite checks of the two-parameter Schur identity

Run the following from this directory with Python 3.8 or newer. The script uses only the standard library. The second command checks the full output against the captured run.

```sh
python3 check_identity.py
python3 check_identity.py | diff -u expected-output.txt -
```

The script directly evaluates both sides of
\[
\sum_\mu C_{\lambda\mu}\frac{(a)_\mu(b)_\mu}{H_\mu(N)_\mu}
=\frac{(a)_\lambda(b)_\lambda}{H_\lambda(N-a-b)_{\lambda'}} .
\]
Here \((u)_\mu=\prod_{(i,j)\in\mu}(u+j-i)\), \(H_\mu\) is the product of hook lengths, and \(C_{\lambda\mu}\) is the coefficient of \(s_\mu(x)\) in \(s_\lambda(x_i/(1-x_i))\).

At \(a=-m,\ b=n\), a partition wider than \(m\) or longer than \(n\) has a zero numerator. Each left-hand sum therefore runs over every partition of the finite rectangle \(m^n\). The code computes every \(C_{\lambda\mu}\) from a binomial-coefficient matrix by the Leibniz determinant formula. Specifically, the Schur bialternant gives the matrix entry
\[
 [X^{\mu_j+n-j}]X^{\lambda_i+n-i}(1-X)^{i-1-\lambda_i}
\]
in one-based indices. The code then multiplies by the hook and content factors and sums with rational arithmetic. It applies no containment or diagonal-length filter before computing the determinants. It checks those support properties afterward. It evaluates the right-hand side and the untransposed-denominator control independently of the sum.

| \(a\) | \(b\) | \(N\) | Partitions \(\lambda\) | Determinants | Shapes detecting the transpose |
|---:|---:|---:|---:|---:|---:|
| −4 | 1 | 11 | 5 | 25 | 3 |
| −3 | 2 | 29/2 | 10 | 100 | 6 |
| −4 | 3 | 19 | 35 | 1,225 | 27 |
| −3 | 4 | 37/2 | 35 | 1,225 | 27 |
| −4 | 4 | 97/3 | 70 | 4,900 | 54 |
| **Total** | | | **155** | **7,475** | **117** |

Each parameter triple covers every input partition in its rectangle. The largest includes shapes with diagonal lengths zero through four. For \((a,b,N)=(-4,3,19)\) and the diagonal-length-two shape \(\lambda=(3,2)\), the direct sum and the transposed denominator both give \(-1/399\). The untransposed denominator gives \(-3/1463\).

The script also checks the original ordinary-Schur expression at \(\lambda=(1)\). It recomputes all six relevant Schur coefficients by determinant and expands each summand through \(z^3\), \(z=1/N\). The left-hand coefficients are \((1,0,41)\) and the right-hand coefficients are \((1,0,0)\). Every larger partition first contributes in degree at least four.

These are finite exact checks. The general corrected identity and its coefficientwise specialization require a separate mathematical proof. This script makes no Lean or official-verification claim.
