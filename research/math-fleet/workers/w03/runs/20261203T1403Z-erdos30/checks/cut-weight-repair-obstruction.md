# Nonuniform partition offsets do not repair the original block model

## Exact scope

Keep the original block-family parameters

\[
B=t^2(t+1)+1,\quad N=tB,\quad r=t+1,\quad k=tr,
\qquad t\ge2.
\]

The modification allowed here is an arbitrary probability distribution `w_s`, `0<=s<B`, on the cyclic partition offset. Given an offset, choose exactly `r` sites uniformly and independently in each of the `t` blocks of length `B`. The sample cardinality stays exactly `k`.

This note proves that this **cut-only** modification cannot satisfy every degree-three Sidon localizer. It does not cover changing the block occupancies, conditioning on selected sites, nonuniform sampling within a block, or arbitrary third-moment/pseudomoment repairs. It is not an upper bound for Sidon sets.

For every `t>=4`, three explicitly selected adjacent-difference localizers already give an analytic separating inequality. The two remaining parameters `t=2,3` have separately verified exact rational certificates. No universal conclusion is extrapolated from finite LP output.

## Conditional margin for a fixed partition

Write

\[
p=\frac rB,\qquad
p_2=\frac{r(r-1)}{B(B-1)},\qquad
p_3=\frac{r(r-1)(r-2)}{B(B-1)(B-2)}.
\]

For a site `z`, let

\[
e_z=\mathbb E[x_zr_1]-p,
\qquad r_1=\sum_{i=0}^{N-2}x_ix_{i+1}.
\]

Every distribution supported on Sidon sets satisfies `e_z<=0`. The one-point mean is `p` at every site even when the offset weights are nonuniform.

For a fixed partition, let `S,C` be the numbers of ordinary adjacent pairs lying in one block or crossing blocks. For the block containing `z`, let `A_z` count its internal ordinary adjacent pairs and let `C_z` count pairs crossing exactly one of its boundaries. Finally, let `s_z,c_z` count same-block/cross-block adjacent pairs incident to `z`. Direct expansion of two- and three-site inclusion probabilities gives

\[
e_z=p(p_2S+p^2C-1)
 +(p_3-pp_2)A_z+(pp_2-p^3)C_z
 +(p_2-p_3)s_z+(p^2-pp_2)c_z.
\tag{1}
\]

This formula is the basis of the exact coefficient matrices used in the finite certificates. It involves no subset enumeration.

## A boundary profile valid for every offset law

Define

\[
\begin{aligned}
I={}&p\big((N-t-1)p_2+tp^2-1\big)
 +(B-1)(p_3-pp_2)+2(pp_2-p^3)+2(p_2-p_3),\\
U={}&pp_2-p_3,\\
V={}&p^2-pp_2-p_2+p_3.
\end{aligned}
\]

For `1<=z<=B-2`, equation (1) simplifies exactly to

\[
e_z=I+U\sum_{s=z+1}^{B-1}w_s+V(w_z+w_{z+1}).
\tag{2}
\]

To see this, first take a nonzero offset. There are `N-t-1` ordinary same-block adjacent pairs and `t` crossing pairs. The block crossing the removed cyclic edge `(N-1,0)` has one fewer internal ordinary pair than the other blocks. A site in the first `B-1` positions belongs to this wrapped block precisely when `s>z`, giving the `U` term. It is incident to a block boundary precisely when `s=z` or `s=z+1`, replacing one same-block incident pair by a crossing pair and giving `V`. For offset zero, the ordinary same-pair count increases by one and the first block has one fewer crossing boundary; these changes cancel in (1), leaving the same baseline `I`.

At the additional site `z=B-1`, the exact formula is

\[
e_{B-1}=I+V(w_0+w_{B-1}).
\tag{3}
\]

Under reflection of the whole interval, offset `s` becomes `-s` modulo `B`. Since `B` is odd, put `m=(B-1)/2`. Applying (2) to `m` and its reflected site gives

\[
e_m+e_{N-1-m}
=2I+U(1-w_0)+2V(w_m+w_{m+1}).
\tag{4}
\]

No symmetry of the offset weights is assumed.

## Three-localizer separator for every `t>=4`

Substitution of the family parameters gives

\[
I=-\frac{3t^5+7t^4-t^3-8t^2+1}
{t(t^3+t^2-1)(t^3+t^2+1)^3},
\]

\[
U=\frac{2(t^2+t-1)}{(t^3+t^2-1)(t^3+t^2+1)^2}>0,
\]

\[
V=\frac{(t^2+t-1)(t^3+t^2-2t-1)}
{t(t^3+t^2-1)(t^3+t^2+1)^2}>0.
\]

In particular `U/V=2t/(t^3+t^2-2t-1)`. Combining (3) and (4),

\[
\begin{aligned}
e_m+e_{N-1-m}+\frac UV e_{B-1}
&=2I+U+\frac UV I
 +2V(w_m+w_{m+1})+Uw_{B-1}\\
&\ge 2I+U+\frac UV I.
\end{aligned}
\tag{5}
\]

The right side is

\[
G(t)=\frac{2P(t)}
{t(t^3+t^2-1)(t^3+t^2+1)^3(t^3+t^2-2t-1)},
\]

where

\[
P(t)=t^9-10t^7-8t^6+18t^5+14t^4-13t^3-8t^2+2t+1.
\]

For `t=h+4`, the numerator polynomial has the expansion

\[
\begin{aligned}
P(h+4)={}&h^9+36h^8+566h^7+5088h^6+28722h^5\\
&+105078h^4+247315h^3+356764h^2+279890h+86601.
\end{aligned}
\]

Thus `G(t)>0` for every integer `t>=4`. The three coefficients on the left side of (5) are nonnegative. If all individual Sidon localizers held, that side would be at most zero, a contradiction. This proves the cut-only obstruction for every `t>=4`.

Moreover, `G(t)~2t^(-7)` and `U/V~2t^(-2)`. This gives an explicit scale for this separating combination, not a bound on the number of deletions or total variation required by a different repair.

## The two remaining parameters

For `t=2` and `t=3`, `cut-weight-repair-t2-d1.json` and `cut-weight-repair-t3-d1.json` contain nonnegative rational weights on the constraints `e_z<=0` at `d=1`. Each certificate was evaluated with exact rational arithmetic at every one of the `B` offsets and has strictly positive value everywhere. Hence no mixture of the offsets can satisfy all those constraints.

These are finite exact certificates for the two stated parameters, not evidence extrapolated to larger ones. Combining them with (5) covers the whole original `t>=2` family.

The all-distance files for `t=2,3` give additional exact separating certificates; they are not required once the adjacent-distance certificates are used. The extra finite `t=4,6` experiments are diagnostics superseded by the all-parameter proof above.

## Distinguishing other repair questions

The unmodified uniform-cut model has midpoint violation asymptotic to `t^(-7)` in `E[x_zr_1]-E[x_z]`, or `t^(-5)` after dividing by `E[x_z]~t^(-2)`. Its adjacent-pair marginal slack is asymptotic to `t^(-6)`. These are different quantities.

Tiny moment violations alone do not prove that conditioning or deleting only a negligible number of selected sites will repair all constraints. The present argument rules out only offset reweighting with otherwise unchanged sampling. It does not analyze occupancy mixtures, site-dependent selection laws, or the boundary-dependent pseudomoment parameterizations being considered separately by the upper agent.
