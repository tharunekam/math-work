# A degree-three obstruction to the prior block-marginal countermodel

This is an exact obstruction to one particular probabilistic relaxation. It is **not** an upper bound for Sidon sets and does not establish any improvement to the Erdős–Turán error exponent.

## Necessary inequality

Let `x_i` indicate membership in a Sidon subset of the integer interval `{0,...,N-1}`, and put

\[
r_1=\sum_{i=0}^{N-2}x_i x_{i+1}.
\]

Distinct positive differences give `r_1 <= 1` pointwise. Consequently every probability distribution supported on Sidon sets satisfies

\[
\mathbb E[x_z r_1]\le\mathbb E[x_z]\qquad(0\le z<N).
\]

After the Boolean reductions `x_z^2=x_z`, this uses moments of degree at most three.

## The older pair-marginal construction

For an integer `t >= 2`, define

\[
B=t^2(t+1)+1,
\quad N=tB,
\quad r=t+1,
\quad k=tr,
\quad z=(B-1)/2.
\]

`B` is odd because `t^2(t+1)` is even. Partition the cyclic set of `N` sites into `t` consecutive blocks of `B` sites, with a uniformly random cyclic partition offset. In each block independently choose exactly `r` sites uniformly. Offsets modulo `B` suffice because shifting by `B` merely permutes the blocks.

This is the block-sampling distribution described in the earlier agent brief. Its samples need not be Sidon. The purpose of this calculation is to test whether it survives the stronger conditional inequality above.

Put `p=r/B`. For distinct sites occupying block multiplicities shown below, the selection probability is:

| Occupancy type | Probability |
|---|---|
| `2` | `r(r-1)/(B(B-1))` |
| `11` | `p^2` |
| `3` | `r(r-1)(r-2)/(B(B-1)(B-2))` |
| `21` | `r(r-1)/(B(B-1)) * p` |
| `111` | `p^3` |

Types `2` and `11` apply when `z` equals one of the two endpoints of the adjacent pair; the other types apply to three distinct sites.

## Exact partition counts

Consider all `B` offsets and all ordinary adjacent pairs `(i,i+1)`, `0 <= i <= N-2`. For any `1 <= z <= B-2`, the multiplicity counts for `{z,i,i+1}` are:

| Type | Count |
|---|---|
| `2` | `2(B-1)` |
| `11` | `2` |
| `3` | `(B-1)(B-3)+z` |
| `21` | `B(B-1)(t-1)-z+2B-3` |
| `111` | `B(t-2)` |

These sum to `B(N-1)`, as required.

Here is a direct boundary count. The block containing `z` has `B-1` cyclic internal adjacent pairs for each offset. It crosses the omitted ordinary edge `(N-1,0)` for exactly `B-1-z` offsets, so it contributes `(B-1)^2+z` ordinary internal pairs over all offsets. Of these, `2(B-1)` contain `z`; subtracting gives the type-`3` count. Across all offsets there are `(N-1)(B-1)` same-block ordinary pairs, so the ones in another block contribute `B(B-1)(t-1)-z` to type `21`. The two boundaries of the block containing `z` contribute `2B-1` ordinary pairs; exactly two contain `z`, leaving another `2B-3` type-`21` pairs. The remaining ordinary block-boundary pairs have type `111`, totaling `N-2B=B(t-2)`.

For the unconditioned pair statistic, each ordinary adjacent pair is within a block for `B-1` offsets and crosses a block boundary for one offset. Thus

\[
\mathbb E[r_1]
=\frac{N-1}{B}\left[
(B-1)\frac{r(r-1)}{B(B-1)}+p^2\right].
\]

### A shorter derivation isolating the omitted boundary edge

Let `r_1^cyc` include all `N` cyclic adjacent pairs. This distribution is invariant under cyclic translations and always has exactly `k=tr` selected sites. Therefore `E[x_z r_1^cyc]` is independent of `z`, and summing over `z` shows

\[
\mathbb E[x_z r_1^{\mathrm{cyc}}]
=\frac{k}{N}\mathbb E[r_1^{\mathrm{cyc}}]
=p\,\mathbb E[r_1^{\mathrm{cyc}}].
\]

Since `r_1=r_1^cyc-x_{N-1}x_0`, the localizer margin is

\[
\mathbb E[x_zr_1]-p
=p\big(\mathbb E[r_1^{\mathrm{cyc}}]-1\big)
-\mathbb E[x_{N-1}x_0x_z].
\]

For `1<=z<=B-2`, the three boundary-near sites `N-1,0,z` lie in one block for `B-1-z` offsets and in two blocks for `z+1` offsets. Consequently, writing `p_3` and `p_{21}` for the corresponding probabilities in the table,

\[
\mathbb E[x_{N-1}x_0x_z]
=\frac{(B-1-z)p_3+(z+1)p_{21}}{B},
\quad
\mathbb E[r_1^{\mathrm{cyc}}]
=\frac{N}{B}\big[(B-1)p_2+p^2\big].
\]

This gives the same exact margin as the full partition-count table and makes the boundary source of the violation explicit. The symbolic equality of these two derivations is saved in `block-localizer-symbolic.json`.

## All-parameter violation

Substituting `B=t^2(t+1)+1`, `r=t+1`, and `z=(B-1)/2` into the preceding exact counts gives

\[
\mathbb E[r_1]-1
=-\frac{t^3+2t^2+2t+2}{(t^3+t^2+1)^3}<0,
\]

while

\[
\mathbb E[x_zr_1]-\mathbb E[x_z]
=\frac{(t+1)(t^5-3t^3-t^2+t+1)}
{t(t^3+t^2-1)(t^3+t^2+1)^3}>0.
\]

Positivity for every integer `t >= 2` follows from the identity

\[
t^5-3t^3-t^2+t+1
=t^3(t-2)(t+2)+t^2(t-1)+t+1.
\]

Thus the adjacent-difference marginal passes its cap, but conditioning on occupancy at a boundary-near site violates a valid degree-three Sidon inequality for **every** member of this block-model family.

For the smallest parameter `t=2`, the exact witness is

\[
B=13,\quad N=26,\quad r=3,\quad k=6,\quad z=6,
\]

\[
\mathbb E[r_1]=2175/2197,
\quad\mathbb E[x_6]=3/13,
\quad\mathbb E[x_6r_1]=11175/48334,
\]

and the violation is `21/48334`.

The script `test_block_localizer.py` independently classifies offsets and adjacent pairs using exact rational arithmetic. Its saved results include `t=2,...,6`; the universal statement above follows from the displayed partition counts and algebra, not extrapolation from those finite tests.

## Interpretation

The old pair-marginal construction cannot be reused unchanged as an obstruction to a moment relaxation containing these conditional constraints. This does not prove that adding the constraints improves the asymptotic exponent: a different distribution or a repaired relaxation might still provide an obstruction. The violation tends to zero with `t`, so its quantitative strength also needs separate analysis.
