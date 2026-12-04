# A single-stage pencil and a complete classification for the third stage

This is a separately verified extension of `STAGE_OPERATOR_ALGEBRA.md`. It concerns a stage-isolation profile, not the harmonic matching profile. It supplies a closed characteristic formula at an arbitrary isolated stage and completely classifies the third stage for every integer long side `m≥3`.

## 1. A rank-one perturbation of a bidiagonal matrix

Fix a stage `i`, `1≤i≤k≤m`, give it unit weight, and give all other stages zero weight. In the common unreduced numerator matrix `B_i`, only the stage-`i` columns are nonzero. Its nonzero characteristic modes can therefore be obtained from its `i` by `i` principal stage block.

With all other weights zero, the cost transform at departure from stage `i` already equals the final transform. In the original recurrence this follows because each later zero-weight diagonal equation reads `L_(j,j)=L_(j−1,j−1)`. The required output row on stage `i` is consequently `d_i`, the diagonal-elimination row from `SPECTRAL_REDUCTION.md`.

Let `c_(i,j)` be the array at zero weight, and use the factorial change of variables `W=diag((m)_j)`, `0≤j<i`. Define

\[
 \alpha_j=\frac{i-j}{m-j},\qquad v_j=\frac{c_{i,j}}{(m)_j},
 \qquad D_i=(I+S)\operatorname{diag}(\alpha_j),
\]

where `S` is the lower shift. The unnormalized within-stage transfer block is `D_i` in these coordinates. The alternating output satisfies

\[
 d_iW=(m)_i\big((-1)^{i-j+1}\big)_{j=0}^{i-1},
 \qquad (d_iW)D_i=(m)_{i-1}e_i^T.
\]

Thus the complete active numerator block is the explicit last-column feedback

\[
 \boxed{E_i=D_i-(m)_{i-1}v e_i^T.}\tag{1}
\]

In particular the negative part of this isolated block is confined to its last column. The characteristic polynomial follows from the determinant lemma and lower bidiagonal inversion:

\[
 \det(zI-E_i)=\prod_{j=0}^{i-1}(z-\alpha_j)
 +(m)_{i-1}\sum_{l=0}^{i-1}v_l
   \left(\prod_{j=l}^{i-2}\alpha_j\right)
   \left(\prod_{j=0}^{l-1}(z-\alpha_j)\right).\tag{2}
\]

All possible zero modes are retained in (2). Isolating a stage does not require an arbitrary choice of a minimal realization. These formulas include the stage `i=m`, since every divisor `m−j` has `j<i`.

## 2. An independent direct calculation for `i=3`

At entry into the third stage the population is one, two, or three. Write `q_1,q_2,q_3` for its probabilities. The two older particles survive to this entry individually with probabilities `(m−2)/m` and `(m−2)/(m−1)`. Both survive with probability

\[
 q_3=\frac{(m-1)(m-2)}{m^2}.
\]

Their sum of survival probabilities minus `2q_3` gives `q_2`, and normalization gives `q_1`. Explicitly,

\[
 q_1=\frac{3m-2}{m^2(m-1)},\qquad
 q_2=\frac{(m-2)(3m-2)}{m^2(m-1)}.
\]

The third stage has departure rate `s=m−3`. Starting with `h` particles, its unit-weight transform satisfies

\[
 F_0=1,\qquad F_h=\frac{s+hF_{h-1}}{s+h-uh}.
\]

For `m=3` this directly gives the infinite-horizon answer `F_h=(1−u)^(−h)`. Multiplying `∑q_hF_h` by its common denominator `∏_(h=1)^3(1−uh/(s+h))` yields

\[
 1-\tau u+\delta u^2,\qquad
 \boxed{\tau=\frac{3m-2}{m(m-1)},\qquad
 \delta=\frac{2m+1}{m^2(m-1)}.}\tag{3}
\]

The independent original-pencil calculation from (1) gives the same full active characteristic `z(z²−τz+δ)` symbolically in `m`.

## 3. Complete real-spectrum and power-trace classification

The discriminant of the nonzero-mode quadratic is

\[
 \tau^2-4\delta=\frac{m^2-8m+8}{m^2(m-1)^2}.
\]

For integer `3≤m≤6` there is a nonreal conjugate pair. For every integer `m≥7` there are two distinct positive real roots, because the discriminant is positive and their sum and product are positive. Hence all positive power traces of this isolated profile are strictly positive for `m≥7`.

For the remaining four integers, the recurrence `T_0=2`, `T_1=τ`, `T_r=τT_(r−1)−δT_(r−2)` gives the following exact first negative power traces:

| `m` | First negative order | Exact trace |
| --- | --- | --- |
| 3 | 5 | `−343/7776` |
| 4 | 6 | `−1633/1492992` |
| 5 | 8 | `−265471/25600000000` |
| 6 | 13 | `−3481261939/996451875000000000` |

Thus all power traces of the isolated third stage are nonnegative **if and only if `m≥7`**. This is a sharp statement about this particular profile. In particular it demonstrates concretely that all-power-trace positivity is a sufficient but unnecessary condition for a disk spectral bound.

## 4. A sharp spectral-radius bound despite the negative traces

For every integer `m≥3`, the nonzero modes satisfy

\[
 \boxed{\rho(E_3)<\frac2m,\qquad
 \sup_{m\ge3}m\rho(E_3)=2.}\tag{4}
\]

For the nonreal pair, its squared modulus is `δ<4/m²`, equivalent to `m>5/2`. For real roots, `2/m` is to the right of their midpoint because `τ/2<2/m`. Direct substitution gives

\[
 (2/m)^2-\tau(2/m)+\delta=\frac1{m^2(m-1)}>0,
\]

so `2/m` is strictly to the right of both roots. Finally the scaled characteristic of `mE_3` tends to `x²−3x+2` as `m→∞`; the larger real root consequently tends to two. This proves sharpness of the uniform constant in (4).

The bound is stronger than the isolated stage's maximum pole scale `3/m`. It is not being substituted for the unresolved statement about the weighted sum of all stages.
