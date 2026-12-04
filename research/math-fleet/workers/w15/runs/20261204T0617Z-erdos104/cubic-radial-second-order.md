# A seven-point obstruction to extending the prescribed radial motions

The integer cubic construction gives exactly `ceil(k²/2)` triples on `2k+1`
points. With the prescribed radial point velocities, the five triples on
the labels `−3,…,3` already prevent a simultaneous second-order unit-distance
motion. The certificate below allows an independent arbitrary second-order
correction to every point and every center.

## Counts and first derivatives

Let `T={−k,…,k}`, `k≥1`. Use all unordered triples of distinct labels with sum
zero. A triple containing zero is `{-j,0,j}`, giving `k` choices. Every
other triple, up to an overall sign, contains two distinct positive labels
`1≤i<j` with `i+j≤k`. There are `floor((k−1)²/4)` such pairs. Thus the edge
count is `k+2 floor((k−1)²/4)=ceil(k²/2)`. Distinct vertices determine at
most one third vertex.

The degree of `t` is

\[
 d(t)=\tfrac12\bigl(2k+1-|t|-\mathbf1_{2\mid t}
       -2\mathbf1_{2|t|\le k}+2\mathbf1_{t=0}\bigr).
\]

Indeed, there are `2k+1−|t|` ordered solutions to `x+y=−t`. Remove
`x=y`, `x=t`, and `y=t`, correcting their common intersection at `t=0`.
The minimum degree is `ceil(k/2)`, attained at `t=±k`. For `0<|t|≤k/2`,
the formula gives `2d(t)≥2k−floor(k/2)−2`, which is at least `2ceil(k/2)`
for `k≥4`. For `|t|>k/2`, `|t|+1_{2 divides t}` is nondecreasing in `|t|`,
so the minimum on that range is at `k`. Finally `d(0)=k`, and direct
substitution covers `k=1,2,3`.

Write `d_t=√(1+t²)`, `u_t=(1,t)/d_t`, `r_t=t³/d_t` and `v_t=r_t u_t`.
For a triple `e={x,y,z}` put `b_e=xyz`, `m_e=x²+xy+y²` and
`w_e=(b_e,m_e)`. Its labels are exactly the three roots of
`T³−m_e T−b_e`, so the velocity `w_e` determines the triple. For the
paths `p_t(s)=u_t+s v_t` and `c_e(s)=s w_e`,

\[
 \|p_t(s)-c_e(s)\|^2-1
 =\frac{2s}{d_t}(t^3-b_e-m_et)+s^2\|v_t-w_e\|^2.
\]

The linear term vanishes exactly for the named incidences. On an edge the
quadratic coefficient is `(m_e−b_e t)²/(1+t²)`. For these integer labels
this coefficient is strictly positive. If `m_e=b_e t`, the cubic identity
gives `m_e=t⁴/(1+t²)=t²−1+1/(1+t²)`, which is nonintegral for `t≠0`.
At `t=0` it would require `m_e=0`, impossible for a distinct real
zero-sum triple. For each fixed `k` the points remain in strictly convex
position for all sufficiently small `s`: the functional `p↦u_t·p`
strictly exposes `u_t` at `s=0`, and its finitely many strict inequalities
persist. These paths are first-order incidence data.

## Exact second-order certificate for the radial velocities

Allow the paths to have quadratic coefficients `a_t` and `c'_e` in `R²`,
respectively, so that `p_t=u_t+s v_t+s²a_t+o(s²)` and
`c_e=s w_e+s²c'_e+o(s²)`. A vanishing quadratic residual on an incidence
requires

\[
 2(a_{t,1}+t a_{t,2}-c'_{e,1}-t c'_{e,2})
       +\frac{(b_e t-m_e)^2}{\sqrt{1+t^2}}=0.                 \tag{1}
\]

For an ordered triple `x<y<z`, the weights `(y−z,z−x,x−y)` annihilate
every affine function of the label, including the center correction in
(1). The table gives integer multiples of those rows. The last column
lists the corresponding integer coefficients times `(b_e t−m_e)²` in
the same vertex order. It makes the certificate reproducible by elementary
integer arithmetic.

| `e` | `b_e` | `m_e` | Row multiplier | Weights `w_{e,t}` after multiplication | `w_{e,t}(b_e t−m_e)²` |
|---|---:|---:|---:|---|---|
| `(−3,0,3)` | 0 | 9 | −1 | `(3,−6,3)` | `(243,−486,243)` |
| `(−3,1,2)` | −6 | 7 | 3 | `(−3,15,−12)` | `(−363,2535,−4332)` |
| `(−2,−1,3)` | 6 | 7 | 3 | `(−12,15,−3)` | `(−4332,2535,−363)` |
| `(−2,0,2)` | 0 | 4 | −6 | `(12,−24,12)` | `(192,−384,192)` |
| `(−1,0,1)` | 0 | 1 | 15 | `(−15,30,−15)` | `(−15,30,−15)` |

At each of the seven labels, the weights sum to zero across rows. This
cancels all point corrections in (1), including arbitrary tangential
components of the second-order point corrections. Collecting the last
column by `|t|=0,1,2,3` leaves `−840, 5040, −8280, −240`. Therefore (1)
would force the following scalar to vanish:

\[
 -840+\frac{5040}{\sqrt2}-\frac{8280}{\sqrt5}-\frac{240}{\sqrt{10}}
 =24(105\sqrt2-69\sqrt5-\sqrt{10}-35)<0.
\]

The strict sign follows already from `105²·2=22050<23805=69²·5`.
This proves the obstruction for `k=3` and, by restriction, for larger
integer-label families containing these seven prescribed velocities.

## Allowing different first-order tangential velocities

For arbitrary tangential first velocities write
`v_t=r_t u_t+τ_t e_t`, with `e_t=(−t,1)/d_t`. On a triple the cubic
identity gives `w_e·e_t=m_e d_t−t⁴/d_t`. Put `q_t=τ_t+t⁴/d_t`. The
quadratic norm term is now `(q_t−m_e d_t)²`. Multiplication by `d_t`
reduces the second-order system to

\[
 H_t+m_e B_t+m_e^2 D_t=2(c'_{e,1}+tc'_{e,2}),
 \quad D_t=d_t^3,\quad B_t=-2d_t^2q_t,\quad
 H_t=2(a_{t,1}+t a_{t,2})+d_tq_t^2.
\]

Here `B_t` ranges freely with `τ_t`, and `H_t` ranges freely via `a_t` at
fixed `B_t`. Applying each triple's affine annihilator `L_e` gives exactly
`L_e(H)+m_e L_e(B)+m_e² L_e(D)=0`. The five-row table above certifies
the prescribed value `τ_t=0`. A certificate valid for all tangential
first velocities must also cancel the free `B_t` columns.
