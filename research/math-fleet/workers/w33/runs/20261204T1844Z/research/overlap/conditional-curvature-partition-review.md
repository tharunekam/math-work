# Independent review: conditional curvature on subcube partitions

Reviewed file: `../geodesics/CONDITIONAL_CURVATURE_PARTITIONS.md`.
The derivation, coefficient `2^(-4/3)`, boundary count, entropy identity,
and explicit scope all check. No correction is required. This review
does not claim a Lean verification or establish the partition hypothesis
for arbitrary extremizers.

The starting piece bound is

\[
e_A\le\frac{|A|}{4}
 \left[d_A+\sqrt{d_A}+(d_A V_A)^{1/3}\right].
\]

The stated cubic implication is also sound: if `M^3<=d(M+V)` and
`M>sqrt(d)`, then with `x=M-sqrt(d)>0`,

```
M^3-dM = x^3+3 sqrt(d) x^2+2d x >= x^3,
```

giving `M<=sqrt(d)+(dV)^(1/3)`. Dimensions zero and one are covered
by the separate conventions in the reviewed note.

For an arbitrary partition into axis-aligned subcubes, every vertex of
A has exactly `k_A=n-d_A` ambient edges leaving A. Hence the number of
ambient edges crossing between pieces is exactly
`(1/2) sum_A |A|k_A`, and the number retained is at most this value.
This argument does not need a common fixed-coordinate set or a
decision-tree representation of the partition.

With vertex weights `w_A=|A|/2^n`, the internal dimension term and the
boundary term combine into `1/2+E[k]/(2n)`. Concavity gives

\[
\sum_Aw_A\sqrt{d_A}\le\sqrt{n-\mathbb E k},
\qquad
\sum_Aw_A(d_AV_A)^{1/3}
 \le\left(\sum_Aw_Ad_AV_A\right)^{1/3}.
\]

Using `V_A=binom(d_A,2) chi_A` with chi_A=0 in dimensions at most one,

\[
d_AV_A\le n^3\chi_A/2.
\]

After division by `2n`, the last contribution is exactly bounded by
`2^(-4/3)(E chi)^(1/3)`. Thus the reviewed conclusion is

\[
\rho\le\frac12+\frac{\mathbb E k}{2n}
 +\frac1{2\sqrt n}
 +2^{-4/3}(\mathbb E\chi)^{1/3},\qquad n\ge1.
\]

Finally, each geometric subcube weight is exactly `2^(-k_A)`, so its
piece-label Shannon entropy in bits equals `E[k]`. This uses the
subcube geometry; it is not a boundary assertion for arbitrary vertex
partitions of low entropy.

The asymptotic sufficient condition `E[k]=o(n)` and `E[chi]->0`
therefore yields only `limsup rho<=1/2`, unless a separate lower bound
is supplied. The reviewed note correctly preserves this distinction
and correctly identifies finding such partitions as an unproved
hypothesis for arbitrary global extremizers.
