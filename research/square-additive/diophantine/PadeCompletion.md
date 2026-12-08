# A rational quotient criterion for a fifth row and a fifth column

Start with a rectangle of four distinct rational row labels \(r_i\) and four distinct rational column labels \(c_j\) such that each of the sixteen sums is a rational square. A prospective fifth column \(C\) must make all four \(r_i+C\) squares. Form the monic quintic \(f(X)=(X+C)\prod_j(X+c_j)\), assuming \(C\) is new. Choose positive multiplicities \(m_i\) summing to six. There are four ways to repeat one row twice and six ways to repeat two different rows once. Prescribe a sign for each nonzero ordinate on \(y^2=f(X)\) at the marked rows. A zero ordinate may only occur with multiplicity one.

Suppose a reduced rational function \(G/H\) with \(\deg G\le3\) and monic linear denominator \(H\) interpolates the prescribed Taylor coefficients through order \(m_i-1\). Its denominator is a unit at each marked row by coprimality. Writing \(U=\prod_i(X-r_i)^{m_i}\), the degree-seven polynomial identity is
\[
    fH^2-G^2=U(X)(X-w)
\]
for a rational \(w\). Consequently all five \(w+c_j,w+C\) are rational squares. To verify this at a branch abscissa \(b=-c\), if no marked row equals \(b\) the identity reads \(G(b)^2=(w+c)\prod_i(r_i+c)^{m_i}\). If \(b\) is marked, coprimality implies \(H(b)\ne0\), since \(G(b)=0\). Differentiation gives \(f'(b)H(b)^2=(w+c)\prod_{r_i\ne b}(r_i+c)^{m_i}\). The derivative is the product of the other four entries in the marked row \(b\), all nonzero squares. This also proves a marked branch point is simple in the intersection. When \(w\) is a repeated nonbranch row it gives no fifth distinct row. If both the column and the residual row are new, all 25 cells satisfy the original rational square condition. Multiplication by a common square clears denominators of both labels and square roots. Translating opposite axes by opposite constants makes every label nonnegative since every sum is already nonnegative.

## Computing the possible parameters

For a prescribed signed jet at each row let \(V=v_5X^5+\cdots+v_0\) be its unique Hermite interpolant modulo \(U=X^6+u_5X^5+u_4X^4+\cdots\). The graph condition requires \(G\equiv H V\pmod U\). If \(v_5\ne0\), comparing coefficients gives
\[
 H=X+u_5-v_4/v_5,\qquad
 v_5v_3-u_4v_5^2+u_5v_4v_5-v_4^2=0.
\]
If \(v_5=0\), the same comparison forces \(v_4=v_3=0\). Then \(U\mid f-V^2\) contradicts the latter polynomial's degree five. After solving for the parameter, the implementation requires coprimality, verifies the original polynomial identity, and would check all 25 entries directly.

The expression above involves four radical generators \(z_i=\sqrt{C+r_i}\). Multiplying each interpolation coefficient by \(L=\prod_i(C+r_i)^{m_i-1}\) clears the variable denominators in the first two square-root derivatives. Its quadratic expression is invariant under simultaneous negation. Multiplying its eight conjugates therefore yields a rational polynomial, of degree at most 40. Branch parameters lost during differentiation are handled separately as described above. A rational root of this norm is a candidate and must still satisfy the original signed graph equations.

For a good odd prime, test each finite residue and the point at infinity on the column parameter line. The rows are normalized to include zero, so \(C\) itself is a rational square whenever the prospective column is valid. If its denominator is divisible by the prime, divide all ordinates and their derivatives by \(\sqrt C\). Each factor \(\sqrt{1+r_i/C}\) reduces to a sign, and \(1/(r_i+C)\) reduces to zero. This gives exactly the infinity specialization. A repeated support whose new square vanishes modulo the prime is conservatively retained. The local test is only a necessary condition. Each exclusion prime is independently checked by taking the determinant of the six original linear conditions in the four coefficients of \(G\) and the two homogeneous coefficients of \(H\). For a row of jet order \(k\), the last two columns are \(-Y_k\) and \(-(r_iY_k+Y_{k-1})\), with \(Y_{-1}=0\). This second calculation uses no Hermite-coefficient condition.

## Results

| Oriented four-by-four input | Contact patterns | Local rank obstructions | Exact norms | Rational parameter occurrences | Passed the four-square tests |
|---|---:|---:|---:|---:|---:|
| 33,710 taken from the 3,769-chart catalogue | 336,668 | 336,455 | 213 | 402 | 56 |
| 64,802 additional orientations from two graph and two primitive core lists | 647,844 | 647,550 | 294 | 588 | 0 |
| 98,512 distinct orientations | 984,512 | 984,005 | 507 | 990 | 56 |

All 56 square-compatible occurrences require repeating a simple branch point and fail the original contact requirement. No genuine fifth row and fifth column resulted. The unrestricted existence problem remains open.

For each of the 507 exceptional supports, the symbolic norm was a nonzero integral polynomial of degree 39 or 40. Rational roots were recovered using exact divisibility, finite-field tests and rational reconstruction. A separate pass removed every recorded rational root to full multiplicity using integer polynomial division and found a prime with no residual projective root in every case. The finite-field product of the eight original signed six-by-six determinants matched the independently computed symbolic norm up to the same nonzero scalar at three different column residues for each support, giving 1,521 comparisons. Two planted monic-quintic examples recovered exactly the prescribed contact pattern, cubic numerator, linear denominator, and residual root 25. The controls cover both multiplicity patterns. The planted quintics test the interpolation algebra and do not represent new square grids.

## Replay

The preceding immutable checkpoint `a7d0151d89cadd842bc2d6b0886f1d882832a456` and its referenced archives provide the charts and four extra rectangle lists. Extract the two previous record archives as in `FiveFactorCompletion.md`. The current compressed records also include every successful obstruction-prime assignment, exact parameter record, independent audit and control. Python 3.12, SymPy, a C++17 compiler and GMP suffice.

```sh
export PYTHONPATH="$PWD/../../rational-fifth-row"
tar -xf pade-records.tar.xz
g++ -O3 -std=c++17 pade_local.cpp -lgmpxx -lgmp -o pade-local
g++ -O3 -std=c++17 pade_matrix.cpp -lgmpxx -lgmp -o pade-matrix
for name in 3769 outer; do
  flag=()
  if [ "$name" = outer ]; then flag=(--only-extra); fi
  python pade_exact.py --input "pade-$name.json" --out "replay-$name-exact"
  python pade_audit.py --directory . --source "pade-$name.json" --exact "pade-$name-exact.json" --binary ./pade-matrix --out "audit-$name.json" "${flag[@]}"
done
python pade_controls.py --source pade-3769.json pade-outer.json --out controls.json
```

The original sieve can be regenerated with `pade_scan.py`. Pass the catalogue and the five previous chart lists in the order recorded in each input manifest. The outer run adds the four ordered compressed rectangle lists in its manifest and uses `--only-extra`. The catalogue run used 24 good primes per unresolved pattern and the outer run used 50.
