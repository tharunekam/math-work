# Second-reviewer audit of the complementary algebra artifacts

## Verdict and scope

**Pass at the mathematical/source-fidelity level.** The five statements in `DescentAudit.lean` faithfully encode the four generic vector identities and their two-consecutive-row implication from the previously reviewed descent. The Mahler minimal-degree argument is correct, and the displayed terminal minor has determinant exactly **+1**, as verified below by hand from the nine-letter prefix.

I did not compile Lean, run the Python replay, repeat a rank calculation, or inspect another reviewer's compilation process. Acceptance of a Lean compilation and its reported axiom dependencies remains with the already-running compilation. This note distinguishes source fidelity from that separate kernel-check outcome.

The formal scope remains **generic identities and a local implication only**. Neither the Lean source nor this audit formalizes the whole joint classification, the all-shift overlap-free input, any finite base, the Mahler power-series proposition, or the scalar Hankel conjecture.

## Reviewed artifacts and hashes

All four files are in `/workspace/scratch/7200d40d1004/shallit-complementary-review/algebra/`.

| File | SHA256 |
|---|---|
| `DescentAudit.lean` | `bd35cacd0394e5d07c20911db616995c124d22c5e55cddd276abff5b639a95d0` |
| `mahler_review.md` | `6d8b5aea7e8c9d57e14f92f02fb7f2661f433f8d24f25200c956ca8b6074415f` |
| `mahler_exact_audit.py` | `f2c0347bf5be6ded3baef9844519aed30f83041573ebce8416ce734c99fd31c4` |
| `mahler_exact_audit.json` | `c5731fa9962c94f1756e6057363493d849a840725dce1e4a279ebfc548995869` |

The descent statements were compared with the joint source previously audited at SHA256 `2eb920bf04518fc59aeee72261dfbc8077b8cfc1d4ad15004d2f723bf95f1170`. The Mahler review and JSON consistently identify their original source as SHA256 `81b8c2f0c9ce8d3175931ae61801368b2b933b4db294e9e9abd370d50701b6d4`; this second review checks the complete argument given in the complementary artifacts rather than re-auditing the original note.

## 1. Lean statement fidelity

The type `Profile := Fin 4 → ℚ` uses zero-based coordinates, so Lean coordinate 0 is the research note's letter-1 coordinate. Under this translation,

\[
\operatorname{evenMap}(x)=(x_1+x_3,x_2,x_4,0)=Ex,
\qquad
\operatorname{oddMap}(x)=(0,x_1+x_4,x_2,x_3)=Ox.
\]

These are exactly the digit transition maps for the stated substitution. The definitions of `yEven` and `yOdd` are consequently

\[
Y_0(t)=EU(t)+OV(t),\qquad
Y_1(t)=OU(t)+EV(t+1).
\]

The following mapping is exact.

| Lean declaration | Mathematical statement in one-based coordinates |
|---|---|
| `first_coordinate_identity` | \(U_1(t)=Y_{0,1}(t)-Y_{1,4}(t)\) |
| `third_coordinate_identity` | \(U_3(t)=Y_{1,4}(t)\) |
| `second_difference_identity` | \(U_2(t+1)-U_2(t)=Y_{0,2}(t+1)+Y_{0,4}(t+1)-Y_{1,1}(t)-Y_{1,3}(t)\) |
| `fourth_difference_identity` | \(U_4(t+1)-U_4(t)=Y_{0,1}(t)+Y_{0,3}(t+1)-Y_{1,2}(t)-Y_{1,4}(t)\) |
| `two_parent_rows` | If both \(Y_0\) and \(Y_1\) vanish at \(t\) and \(t+1\), then \(U(t+1)=U(t)\). |

The fifth theorem has sufficient hypotheses for every coordinate. The first and third identities give equality of the corresponding coordinates using the tests at both rows. The two difference identities give a zero difference for the remaining coordinates. The source proof follows precisely this componentwise argument.

The quantification over arbitrary natural-indexed sequences `u` and `v` is appropriate: these identities do not require that the sequences already arise from annihilating polynomials. To use the local theorem in the joint classification, a separate argument must instantiate `u = A(T)v`, `v = B(T)v` and identify the complete parent rows. No such instantiation, window arithmetic, B-window reindexing, common-period step, or recurrence propagation is asserted to be formalized here.

The source contains no `sorry`, admitted theorem, or custom axiom declaration. Its five `#print axioms` commands request information about the resulting theorems; the source alone does not establish what a successful compiler run will report. I make no claim about that pending output.

## 2. Mahler matrix and polynomial-row injectivity

For the indicator-series column \(A\), even and odd positions give

\[
A(z)=(E+zO)A(z^2)=M(z)A(z^2),
\]

where the displayed matrix in the review and replay is exactly

\[
M(z)=
\begin{pmatrix}
1&0&1&0\\
z&1&0&z\\
0&z&0&1\\
0&0&z&0
\end{pmatrix}.
\]

Expansion along its fourth row gives

\[
\det M=-z\det
\begin{pmatrix}1&0&0\\z&1&z\\0&z&1\end{pmatrix}
=-z(1-z^2)=z(z-1)(z+1).
\]

Therefore a nonzero polynomial row \(R\) has \(RM\ne0\). This uses invertibility over \(\mathbb Q(z)\), or equivalently the adjugate identity and the absence of zero divisors in \(\mathbb Q[z]\). It does not require the determinant to be a unit in the power-series ring.

## 3. Minimum-degree descent in formal series

Assume a nonzero polynomial row \(R\) satisfies \(R(z)A(z)=0\), and choose one minimizing the maximum degree \(D\) of its nonzero coordinates. Such a degree is a nonnegative integer, so the minimum exists.

Since \(\deg M\le1\), the nonzero row \(RM\) has maximum degree at most \(D+1\). Its unique parity decomposition is

\[
R(z)M(z)=R_0(z^2)+zR_1(z^2),
\qquad
\deg R_i\le\left\lfloor\frac{D+1}{2}\right\rfloor
\]

for every nonzero child. The even and odd parts of

\[
0=R(z)M(z)A(z^2)
=(R_0A)(z^2)+z(R_1A)(z^2)
\]

have disjoint coefficient supports. Thus each is zero, and injectivity of substitution \(z\mapsto z^2\) on formal power series gives \(R_0A=R_1A=0\).

At least one child is nonzero because \(RM\ne0\). Its degree is at least the minimal degree \(D\). Hence

\[
D\le\left\lfloor\frac{D+1}{2}\right\rfloor,
\]

which forces \(D\le1\). This descent is valid and does not assume that the series are analytic or that a convergence radius exists.

Every rational-function relation can be multiplied by a common nonzero polynomial denominator to give a nonzero polynomial-row relation. This is legitimate in \(\mathbb Q((z))\), where rational functions have their formal Laurent expansions. Thus excluding the polynomial case establishes the stated \(\mathbb Q(z)\)-independence.

## 4. Terminal minor: independent hand verification

The first eight letters are \(\mu^3(1)=12232314\). The next letter in \(\mu^4(1)\) is 2, so the required nine-letter prefix is

\[
1,2,2,3,2,3,1,4,2.
\]

For \(R_j=u_j+zv_j\), coefficient \(n\) of \(RA\) is \(u_{a(n)}+v_{a(n-1)}\) when \(n>0\), and it is \(u_1\) when \(n=0\). The selected rows therefore give precisely:

| Coefficient index | Equation |
|---:|---|
| 0 | \(u_1=0\) |
| 1 | \(u_2+v_1=0\) |
| 2 | \(u_2+v_2=0\) |
| 3 | \(u_3+v_2=0\) |
| 4 | \(u_2+v_3=0\) |
| 6 | \(u_1+v_3=0\) |
| 7 | \(u_4+v_1=0\) |
| 8 | \(u_2+v_4=0\) |

These equations agree entry for entry with `minor_matrix` in the JSON. They successively force

\[
u_1=v_3=u_2=v_1=v_2=u_3=u_4=v_4=0.
\]

The determinant's claimed sign can also be checked without running a determinant routine. Reorder the rows into coefficient-index order

\[
(0,6,4,1,2,3,7,8)
\]

and the columns into variable order

\[
(u_1,v_3,u_2,v_1,v_2,u_3,u_4,v_4).
\]

The resulting matrix is lower triangular with all diagonal entries equal to 1. Relative to the original row order \((0,1,2,3,4,6,7,8)\), the row permutation has seven inversions. Relative to the original column order \((u_1,u_2,u_3,u_4,v_1,v_2,v_3,v_4)\), the column permutation has nine inversions. Both signs are negative, so their product is positive. Consequently the original determinant is exactly **1**.

This establishes the terminal case directly and completes the mathematical independence proof. The proof only needs these eight coefficient equations and the nine-letter prefix.

## 5. Replay-script and JSON consistency

The script's morphism is correct, and six substitution iterations produce enough letters for the 32 coefficient rows it constructs. The indicator expressions match the equations above. The `n > 0` condition correctly makes the preceding-letter part of row zero vanish instead of using Python's negative-index access.

Taking pivot columns of `coefficients.T` selects independent rows of the original coefficient matrix. Extracting those rows gives the reported square minor. SymPy receives integer entries, so the rank and determinant operations in this script use exact arithmetic. The recorded pivot rows, matrix, determinant, and source hash are mutually consistent with the mathematical proof. This is a source/output consistency check; I did not rerun the script or independently certify its process exit status.

## 6. Consequences and the unresolved scalar estimate

The inhomogeneous characterization follows correctly by subtracting \((1-z)S\) times the all-ones row and using \(\sum_j A_j=1/(1-z)\). The shifted-series argument is also correct: from \(RB=0\), one gets \(RA=RU\), so the characterization makes \(R\) a scalar multiple of the all-ones row; the nonzero sum \(\sum_jB_j=1/(1-z)\) then forces that scalar to vanish.

For rational constant letter codings \(g\), the same-scale filter argument correctly gives

\[
g_j=jT(z)+(1-z)S(z).
\]

Subtracting two coordinates forces \(T\) to be constant and \(g\) to be affine in the numerical letter label. The conclusion about individual indicators follows. The argument can also be extended to any characteristic-zero constant field by repeating the same determinant proof over that field; no such extension is needed for the stated rational setting.

The final scalar-Hankel translation has the correct endpoint. If \(c_0,\ldots,c_d\) is a nonzero kernel vector, set

\[
Q(z)=\sum_{j=0}^d c_{d-j}z^j.
\]

Then the coefficients of \(QF_k\) at degrees \(d,d+1,\ldots,2d\) vanish. Removing its terms below degree \(d\) gives \(P\) with \(\deg P<d\) and

\[
\operatorname{ord}_z(QF_k-P)\ge2d+1.
\]

Rational independence excludes an identically zero relation of this form, but it does not supply a finite upper bound of \(2d\) on that order. The review correctly preserves this unresolved gap.

## Final assessment

No mathematical correction is required in the reviewed artifacts. The Mahler independence proof is self-contained in the substitution identities and explicit terminal minor. The Lean source is faithful to its declared local scope. Compilation, proof-kernel acceptance, and axiom reports must be stated from the actual compilation results, which were outside this second review. The full scalar Hankel conjecture remains unproved by these artifacts.
