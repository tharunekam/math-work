# Exact boundary excursions and a finite-height spectral trace hierarchy

This note continues `CONTIGUOUS_NEWTON_REDUCTION.md` for the saturated case `n=k≤m`. It uses that note's uniform isospectral matrix `C=A−qℓ` on the `N=k(k−1)/2` states `(s,h)`, where `s,h≥1` and `s+h≤k`. The uniform disk bound remains open. These are ordinary algebraic proofs and exact consistency checks, not Lean or official-checker receipts.

## 1. The signed boundary block has a closed formula

Write

\[
 F_s=\sum_{a=1}^s\frac a{m-a},\quad F_0=0,
 \qquad
 G_{s,r}=\sum_{a=r+1}^s\frac1{a+1}.
\]

Let `H` be the principal block of `C` on the states `(s,1)`, `1≤s≤k−1`. The whole block, including its lower triangular entries, is

\[
 \boxed{
 H_{s,r}=\begin{cases}
 -\dfrac{rF_s}{s(s+1)},&s<r,\\[6pt]
 \dfrac{r(1-F_{r-1})+
  \dfrac{2r^2(r+1)}{m-r}G_{s,r}}{s(s+1)},&s\ge r.
 \end{cases}}\tag{1}
\]

Here is an induction proof that avoids a matrix inversion. Fix a boundary input `(r,1)`. The initial `T` step in `A=(I−K)⁻¹T` can reach only heights one and two, and subsequent `K` steps can only decrease height. At height two, the exact propagation is

\[
 A_{(s,2),(r,1)}
 =\frac m{m-r}\frac{r^2(r+1)}{s^2(s+1)(s+2)}
 \quad(r\le s),\tag{2}
\]

provided that `(s,2)` is an available state. Indeed, at `s=r` the entry is `v_r/(r+2)`, and each next stage multiplies it by `(s−1)²/[s(s+2)]`. This product telescopes to (2).

For the height-one response `a_s=A_((s,1),(r,1))`, multiplication of its recurrence by `s(s+1)` gives, for `s>r`,

\[
 s(s+1)a_s-(s-1)s a_{s-1}
 =\frac{sr}{m-s}
 +\frac{2r^2(r+1)}{(m-r)(s+1)},
 \qquad r(r+1)a_r=\frac{rm}{m-r}.
\]

Summing this identity and subtracting
`q_(s,1)ℓ_(r,1)=rF_s/[s(s+1)]` gives (1). For `s<r`, triangularity of `A` gives the other case directly.

Thus the signed part of the problem is an explicit matrix built from two one-dimensional cumulative sums. No conjectured positivity is hidden in this formula.

## 2. Every excursion kernel is positive and strictly causal in the stage

Partition the state space into the boundary `h=1` and the interior `h≥2`:

\[
 C=\begin{pmatrix}H&U\\ V&W\end{pmatrix}.
\]

The three blocks `U,V,W` are nonnegative. They agree with the corresponding blocks of `A`, because the rank-one feedback `qℓ` is supported entirely on the boundary.

There is a stronger height restriction:

\[
 \boxed{A_{(s,h),(r,g)}=0\quad\text{if }h>g+1.}\tag{3}
\]

The matrix `T` increases height by at most one. The matrix `K` never increases height from its input, so neither does any power of `K`. Their product proves (3). In particular `V` is supported only on height-two rows, and its entries are exactly (2).

The chosen ordering by stage and then height makes `A` lower triangular. More specifically, a passage from an interior state to a boundary state must strictly increase stage: a same-stage interior column comes after the boundary row and cannot contribute. Passage from the boundary into the interior cannot decrease stage. Therefore, for every `j≥0`,

\[
 \boxed{UW^jV\text{ is nonnegative and strictly lower triangular
 in the boundary stage index.}}\tag{4}
\]

The exact Schur complement is

\[
 \det(I-uC)=\det(I-uW)
 \det\left(I-uH-\sum_{j\ge0}u^{j+2}UW^jV\right).\tag{5}
\]

This is an identity of formal power series, and an analytic identity for `|u|<1`: all diagonal entries of `W` are at most one. Thus the delayed boundary-return kernels have nonnegative coefficients and strict stage causality. The immediate boundary matrix `H` remains signed.

## 3. A uniform height cutoff for every fixed spectral trace

For a positive integer `r`, set `d=max(1,r−1)`, and let `C_≤d` be the principal submatrix on states with `h≤d`. Put

\[
 \alpha_{s,h}=\frac{mh}{(m-s)(s+h)}.
\]

Then

\[
 \boxed{\operatorname{Tr}C^r
 =\operatorname{Tr}(C_{\le d})^r
  +\sum_{h>d}\alpha_{s,h}^{\,r}.}\tag{6}
\]

To prove this, expand each `C=A−qℓ` factor in a closed-walk expression for the trace. A term with no feedback factor is a closed walk of the triangular matrix `A`, hence is a diagonal loop. A term with at least one feedback factor visits height one. If it also reaches a height `H≥2`, it needs at least `H−1` upward steps, at least one step returning to height one, and at least one feedback step. This uses (3), and totals at least `H+1` steps. No length-`r` feedback walk can therefore reach `H>r−1`. All omitted contributions in (6) are the diagonal loops asserted there.

For fixed `r`, the interacting matrix in (6) has only `O(kr)` states instead of `O(k²)`. When implementing it directly from `K,T`, retain height `d+1` while computing the needed columns of `(I−K)⁻¹T`, then take the principal `h≤d` block. An initial `T` step from height `d` can reach `d+1` before subsequent `K` steps return downward; truncating `K,T` at height `d` would incorrectly discard that contribution.

The first two nontrivial cases illustrate both the usefulness and the limit of the excursion signs:

\[
 \operatorname{Tr}C^2
 =\operatorname{Tr}H^2+\sum_{h\ge2}\alpha_{s,h}^2,\tag{7}
\]

because `Tr(UV)=0` by (4). Also

\[
 \boxed{\operatorname{Tr}C^3
 =\operatorname{Tr}H^3+\sum_{h\ge2}\alpha_{s,h}^3
 -3\sum_{a<b}q_{a,1}\ell_{b,1}(UV)_{b,a}.}\tag{8}
\]

The block trace identity gives `Tr H³+Tr W³+3Tr(HUV)+3Tr(UWV)`. Equation (4) makes the last term zero. In the remaining term, only the upper triangular entries of `H` meet the strictly lower triangular `UV`; these entries are `−q_(a,1)ℓ_(b,1)`. This proves (8). Thus the first genuine interior excursions contribute with a nonpositive sign. Nonnegative excursion kernels alone do not supply nonnegative total traces; a global comparison with the positive diagonal budget is still needed.

## 4. A canonical mixed-degree Darboux basis also retains a sign obstruction

This records a fixed two-dimensional basis construction, rather than a fitted similarity. For the original off-diagonal coordinates of size `r`, normalize

\[
 f_{i,j}=\frac{i-j}{(m)_j}x_{i,j},
\]

form the polynomial `∑_(i,j) f_(i,j) X^jY^(r−i)`, and substitute `X=Z−1`. Its degree is at most `r−1`. The leading row of the already proved zero-chain vector `z_a` becomes a nonzero multiple of `Z^(a−1)Y^(r−a)`. The projection of the whole zero chain onto the degree-`r−1` homogeneous polynomials is therefore invertible.

Normalize that projection to the identity. This defines, uniquely, one polynomial for each degree-`r−1` monomial, with lower-degree corrections and lying in the zero-chain span for `(r,m,n)`. Now use these normalized zero-chain polynomials for every smaller size `r=1,…,k` as a single degree-ordered basis for the size-`k` system. Its highest-degree subspace is the exact zero chain; the lower-degree quotient is consequently a canonical Darboux candidate.

It still does not give a nonnegative or a diagonally weighted coordinate contraction. At `k=m=n=4`, with quotient monomials ordered

\[
 (1,Y,Z,Y^2,ZY,Z^2),
\]

the quotient has entry `C_(1,Y)=−1/36` and diagonal `C_(ZY,ZY)=4/3`. The full exact matrix and the basis transformation are saved in `boundary-excursions.json`. The latter diagonal alone rules out an induced weighted coordinate one- or infinity-norm at most one in this basis. It does not rule out a different non-diagonal Gram form.

A separate direct monotonicity test also fails. Normalize the boundary coordinates by the positive vector `q`, take successive boundary differences, and leave interior coordinates unchanged. This sends `q` to the first boundary coordinate, but at the four-square it turns the positive matrix `A` into a matrix with entry `−55/832` from `(1,2)` to `(3,1)`. Thus that particular weighted Siegmund-type difference is not a positivity-preserving dual.

## Remaining obligation

The exact signed boundary formula and finite-height trace hierarchy are uniform structural results. Neither the delayed positivity, the cumulative-coordinate attempts, nor the canonical nested zero-chain basis proves `Tr C^r≥0` for all `r` or `ρ(C)≤1`. The separate second-trace proof supplied by another fleet agent is compatible with (7); this note does not re-prove or silently extend it to higher orders.
