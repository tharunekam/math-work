# Shifted sum and difference fibers at cardinality 52

Let \(T\subseteq\{0,\ldots,N\}\), \(k=|T|\), and suppose its ordered sum counts are at most \(B\). The W566 application uses \(N=328\), \(k=52\), \(B=7\), and every sum in \([0,328]\) is represented. Write

\[
r_s=\#\{(a,b)\in T^2:a+b=s\},\qquad D_t=\#\{(a,b)\in T^2:a-b=t\}.
\]

Both arrays are extended by zero. We have \(D_0=k\), \(D_{-t}=D_t\), and \(0\le D_t\le U_t=\min(k,N+1-|t|)\) when \(|t|\le N\). The existing relaxation represents \(r_s\) by indicators \(p_{s,v}=[r_s=v]\), and it has variables \(d_i=D_i\), \(e_i=D_i^2\) on positive differences. The rows below allow any integer \(1\le h\le2N\).

## Equality at a nonzero shift

For every integer \(h\),

\[
 C_h=\sum_{s=0}^{2N-h}r_s r_{s+h}
     =\sum_{t=-N}^{N-h}D_tD_{t+h} \qquad(0\le h\le 2N).
\]

The first sum counts ordered quadruples \((a,b,c,d)\in T^4\) with \((c+d)-(a+b)=h\). For each such quadruple the differences \(b-d\) and \(c-a\) differ by \(h\). Conversely an ordered pair of representations of those two differences determines all four entries. Thus the second sum counts each of the same quadruples once. In particular the terms with \(t=0\) or \(t+h=0\) are exactly \(kD_h\); when \(t=-(t+h)\) the product is exactly \(D_{|t|}^2\). The ordinary energy equation uses only \(h=0\). The projected pair flow constrains degrees of strict pairs. These rows count pairs of representations in fibers at two distinct indices.

## Explicit integer linear inequalities

Fix a sign \(\epsilon\in\{-1,1\}\). For each \(s\) define \(z_{s,i}=\sum_{v\ge i}p_{s,v}\), \(1\le i\le B\). On a set \(T\), these variables take values zero or one and \(r_s=\sum_i z_{s,i}\).

* For \(\epsilon=1\), choose either \(z_{s,i}\) or \(z_{s+h,j}\) as an upper bound for their product.
* For \(\epsilon=-1\), choose either \(0\) or \(1-z_{s,i}-z_{s+h,j}\) as an upper bound for the negative of their product.

Multiply by two and sum over \(i,j\). This gives a linear upper bound \(A_s\) for \(2\epsilon r_s r_{s+h}\). All choices can be made separately. At a fractional point the best upper bound in the first case uses the smaller marginal, and the second uses the smaller of its two affine bounds. Thresholds on each side are nested. Pairwise extremal couplings of the marginal distributions attain these bounds simultaneously for each fixed pair of sites by the monotone or antimonotone quantile coupling, respectively. Different pairs can have different extremizers.

On the difference side put \(u=D_t\) and \(v=D_{t+h}\). For any integer \(q\), the inequality \((z-q)(z-q-1)\ge0\) holds for integer \(z\). Substituting \(z=u+\epsilon v\) gives

\[
2\epsilon u v\ \ge\ (2q+1)(u+\epsilon v)-q(q+1)-u^2-v^2.
\]

The right side is linear in the existing first- and second-moment variables. For \(\epsilon=1\), two further lower bounds are \(0\) and \(2(U_{t+h}u+U_tv-U_t U_{t+h})\). For \(\epsilon=-1\), use \(-2U_{t+h}u\) or \(-2U_t v\). These follow by multiplying nonnegative bounds for \(u,v\). At the two zero indices and at the equal-absolute-value index, use the exact expressions above. Let \(L_t\) be any of the allowed lower bounds. Then

\[
\boxed{\displaystyle \sum_{t=-N}^{N-h}L_t-\sum_{s=0}^{2N-h}A_s\le0.}
\]

Each coefficient and its constant term are integers. The sign and shift apply to the entire row. The tangents, rectangle bounds and threshold choices may vary with the local pair. Finding these choices at a floating-point point cannot affect the validity of the row.

## Size‑52 replay

In the 17-way prefix split, branch 0 has a square-tangent-converged floating upper energy gap of 566.05004588 in the test relaxation. Evaluating all 656 positive shifts in both directions yields 636 strict violations above tolerance \(10^{-6}\). For \(h=2,\epsilon=-1\), the integer-decoded left side minus its right side is exactly \(29560781942542/10^{10}\) at the stored decimal approximation to that point. The neighboring \(h=1\) row gives \(28489222290452/10^{10}\). Four representative integer rows are included, with the denominator and full named coefficient vectors. A fractional violation on a rounded point establishes a separating inequality; the corresponding set-exclusion test additionally requires a negative, exactly certified energy gap.

`verify.py` uses only the Python standard library. It reconstructs all row coefficients independently, checks the scalar sum-side support on every integer pair in \([0,7]^2\) and each distinct difference-side support on its full integer rectangle, and replays the four rational residuals. For smaller models it counts the shifted quadruples directly, checks their equality against both correlations, and evaluates every stored complete row on every subset of its designated cardinality. For \([0,8]\) and cardinalities 1 through 7 the replay covers 501 different sets, 8,016 shifted quadruple identities, and 16,032 integer row evaluations. Every row holds. The largest true residual of the tested row family is zero in each of the seven cardinalities.

A matched run with 103 global rows lowers branch 0’s floating bound from 566.05004588 to 564.43223298. Three reoptimizations completed. The host stopped a fourth solve with exit 137, so the three completed results are the recorded comparison. All bounds remain positive.

There is also a blockwise formulation. Partition the aligned indices \(s=0,\ldots,2N-h\) into consecutive blocks \(I\). Introduce one free auxiliary per block with true value

\[
y_I=2\sum_{s\in I}\left(D_{s-N}D_{s-N+h}-r_s r_{s+h}\right).
\]

The equality gives \(\sum_I y_I=0\). For either sign enforce \(\sum_{s\in I}(L_{s-N}-A_s)\le\epsilon y_I\). The same whole row now decomposes into short sparse supports. The independent replay also verifies 45,090 such localized inequalities directly on the small sets, including the true auxiliary values. `block_optimization.py` tests shifts 1 and 2 with 12 indices per block. The results for each completed iteration appear in `blocks-0.jsonl`.

Run `python3 verify.py` from this directory to reproduce `validation.json`; no solver, cached target or network access is required. `optimize.py` reproduces the floating experiment with NumPy, SciPy and the W566 `size52-ranks`, `size52-refined`, `prefix-cutoff`, and `first-large` directories alongside this directory. Run `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 optimize.py --branch 0 --rounds 3 --per-round 40`. `export_receipt.py` rebuilds both compressed row certificates from its first saved reference point. The sampled size‑52 points are discovery data. The exact inequalities and checker receipts apply to all corresponding sets.
