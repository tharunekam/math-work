# Contiguous feedback, a complete one-feedback obstruction, and a boundary-block reduction

This continues `SPECTRAL_REDUCTION.md` and `SCHUR_GRAM_FRONTIER.md`. All statements below are ordinary exact algebra and probability derived from the recorded queue representations. No Lean run, official checker acceptance, or proof of the full zero-free conjecture is claimed.

The new residual process used in Section 4 is the independently developed owner result in `saturated-residual-chain.md`. Its source and verification-script hashes are recorded in the companion receipt. This note does not replace that probabilistic derivation.

Use `1≤k≤min(m,n)`, `R=mn/k`, `D=k(k+1)/2`, and `N=k(k−1)/2`. Let `C` denote the `N`-dimensional quotient already constructed, and let `p(z)=det(zI−C)`.

## 1. Natural pair diagonals and a strict real endpoint

For `a,b≥0` with `a+b≤k−2`, set

\[
 d_{a,b}=\frac{R(k-a-b-1)}{(m-a)(n-b)}.
\]

There are exactly `N` such numbers. They obey the uniform identities and inequalities

\[
 \boxed{\operatorname{Tr}C=\sum_{a,b}d_{a,b},\qquad
 \det C=\prod_{a,b}d_{a,b},\qquad
 0<d_{a,b}\le\frac{k-1}{k}<1.}\tag{1}
\]

The determinant identity is the factorization in the preceding Schur note. Here is a direct proof of the trace identity from the queue, without importing a separate expectation theorem. Let `μ_i` be the expected number of survivors after stage `i`. With `ν_i=m−i` and `h_i=n−k+i`, the expected survivor count and expected cost in stage `i` are

\[
 \mu_i=\frac{m-i}{m-i+1}(\mu_{i-1}+1),\qquad
 \mathbb E[\text{stage cost}]
 =\frac{\mu_{i-1}+1}{(m-i+1)h_i}.
\]

These formulas also hold at the infinite final horizon `i=m=k`: all particles die, and each contributes its mean-one lifetime divided by `n`. Solving the survivor recurrence gives

\[
 \mu_{i-1}+1=(m-i+1)\sum_{a=0}^{i-1}\frac1{m-a},
\]

and hence

\[
 \mathbb E[\text{matching cost}]
 =\sum_{a+b<k}\frac1{(m-a)(n-b)}.
\]

The pole trace is `R∑_(a+b<k)(k−a−b)/[(m−a)(n−b)]`. Subtracting the linear coefficient of `log F(Ru)` gives (1). Each `d_(a,b)` decreases as `m` or `n` increases. At `m=n=k`, the asserted bound follows because

\[
 (k-1)(k-a)(k-b)-k^2(k-a-b-1)
 =k(a+b)+(k-1)ab\ge0.
\]

These are precisely `R` times the reciprocal diagonal entries of the unscaled `J` matrix for `(k−1,m,n)`. Its stage factors are `n−k+i+1`, one larger than the early blocks of the original `J` matrix.

### The numerator is strictly positive at the real endpoint

Let `P(u)=det(I−uC)`. The positive queue-path expansion gives

\[
 P(1)=\sum_\sigma\pi_\sigma\prod_{v\notin\sigma}(1-\alpha_v),
 \qquad 0<\alpha_v\le1.
\]

All terms are nonnegative, and at least one is positive. To see this, choose the path with no particle deaths before the final stage. Every stage horizon before the final stage has positive rate and can occur first with positive probability. If `m>k`, finish by the last stage horizon; if `m=k`, let all particles die in the final infinite-horizon stage. The states with `α=1` are exactly:

| Parameters | States of the physical queue with `α=1` |
| --- | --- |
| `m>k`, `n>k` | Final state `(k,k)` |
| `m>k`, `n=k` | Top states `(i,i)` |
| `m=k`, `n>k` | Every positive-population state in the final stage |
| `m=n=k` | The union of the top states and the final stage |

The chosen path visits every listed state. All omitted factors are strictly positive, proving

\[
 \boxed{P(1)=p(1)>0.}\tag{2}
\]

Combined with the all-power-trace criterion in the preceding note, (2) would strengthen its conditional conclusion to `ρ(C)<1`. The premise `Tr(C^r)≥0` for every positive integer `r` remains unproved.

## 2. An explicit early-coordinate feedback operator

Write `Jhat=R J`, `qhat=R q`, and

\[
 \widehat g=(-1)^{k-1}\frac{(m)_k(n)_k}{k!}.
\]

Split the `D` coordinates into the first `N` coordinates (rows `1,…,k−1`) and the last `k` coordinates (row `k`). Let `J_E` be the early principal block of `Jhat`. Define

\[
 Q_k(z)=\prod_{j=0}^{k-1}\left(z-\frac{n(m-j)}{k-j}\right),
 \qquad
 f=\frac{\ell Q_k(\widehat J)\big|_E}{\widehat g}.
\]

Then the matrix

\[
 \boxed{H_E=J_E-\widehat q_E f}\tag{3}
\]

represents `R C⁻¹` on the zero-output subspace, in its early coordinates. In particular `C_E=R H_E⁻¹` has the same characteristic polynomial as `C`.

Here is why these coordinates are legitimate for all parameters, including `m=k`. The zero-output subspace is

\[
 V=\bigcap_{r=0}^{k-1}\ker(\ell\widehat J^r).
\]

Let `J_b` be the last diagonal block and `W=diag((m)_j)_(0≤j<k)`. Its inverse in these factorial coordinates is

\[
 T=(W^{-1}J_bW)^{-1}
 =\frac1n(I+S)\operatorname{diag}\left(\frac{k-j}{m-j}\right),
\]

where `S` is the lower shift. All subdiagonal entries of `T` are nonzero. For the last-block output row `ℓ_b`,

\[
 (\ell_bW)T=\frac{(m)_k}{n(m-k+1)}e_k^T.
\]

Multiplying the last-block observation matrix on the right by `W T^k` therefore gives a nonzero scalar times the reversed list of rows `e_kᵀT^r`, `0≤r<k`. This is invertible: the lower bidiagonal matrix `T` has nonzero subdiagonal, so these rows have successive nonzero pivots from right to left. Thus the last `k` coordinates in `V` are uniquely determined by the early `N` coordinates.

On `V`, `ℓJhat^k` can be replaced by `ℓQ_k(Jhat)`, because all the lower observation rows vanish. The last block of `ℓQ_k(Jhat)` is zero by Cayley–Hamilton on `J_b`. Restricting the sparse-feedback operator from the first reduction now gives (3), without solving for those dependent coordinates explicitly.

There is a particularly simple exact denominator in the rank-one inversion. With `A_E=J_E⁻¹`,

\[
 \boxed{1-fA_E\widehat q_E=\frac{n^k}{(n)_k}.}\tag{4}
\]

Indeed, the matrix determinant lemma identifies the left side with `det(H_E)/det(J_E)`. The previous determinant formula gives

\[
 \frac{\det H_E}{\det J_E}
 =\frac{\det J_b}{|\widehat g|}
 =\frac{n^k(m)_k/k!}{(m)_k(n)_k/k!}.
\]

Consequently

\[
 C_E=R\left[A_E+
 \frac{(n)_k}{n^k}(A_E\widehat q_E)fA_E\right].\tag{5}
\]

The truly contiguous matrix `J_+` for `(k−1,m,n)` satisfies

\[
 J_+=\operatorname{diag}\left(\frac{h_i+1}{h_i}\right)J_E,
 \qquad h_i=n-k+i,
\]

with each factor repeated `i` times. The determinant ratio of its inverse to `A_E` is

\[
 \prod_{i=1}^{k-1}\left(\frac{h_i}{h_i+1}\right)^i
 =\frac{(n)_k}{n^k}.
\]

Thus (5) and the contiguous inverse have the same determinant, and their traces agree by (1). Equality of these two invariants does not establish similarity. The explicit early-coordinate inverse remains signed: for `(k,m,n)=(3,4,5)`, in factorial coordinates it is

\[
 \begin{pmatrix}
 4/15&-17/15&4/15\\
 1/15&11/20&1/15\\
 7/45&31/180&32/45
 \end{pmatrix}.
\]

The script `contiguous_feedback.py` verifies the exact inversion and denominator symbolically for `k=3,4`; its JSON output records the full formulas.

## 3. Every ordering fails for a single positive last-row feedback at the four-square

Consider the proposed positive realization with an upper bidiagonal matrix `A`, diagonal `d_1,…,d_N`, and superdiagonal entries one:

\[
 M=A(I+e_Nv^T),\qquad v_N=v_{N-1}=0.
\]

The determinant lemma gives

\[
 \det(zI-M)=\mathcal D(z)
 -z\sum_{j=1}^{N-2}v_j\prod_{i<j}(z-d_i),
 \quad \mathcal D(z)=\prod_i(z-d_i).
\]

Therefore the vector entries `v_j` are exactly the Newton coefficients of

\[
 E(z)=\frac{\mathcal D(z)-p(z)}z.
\]

The trace and determinant identities ensure that `E` is a polynomial of degree at most `N−3`. Nonnegative Newton coefficients would produce a nonnegative matrix, but no ordering works for `k=m=n=4`.

In that case the natural nodes are

\[
 \{3/4,2/3,2/3,1/2,1/2,4/9\},
\]

and exact computation gives

\[
 p(z)=z^6-\frac{127}{36}z^5+\frac{365}{72}z^4
 -\frac{3307}{864}z^3+\frac{13}8z^2-\frac38z+\frac1{27},
\]

\[
 E(z)=\frac{17}{216}z^3-\frac{389}{2592}z^2
 +\frac{59}{648}z-\frac{11}{648}.
\]

This obstruction has a short complete proof, without relying on an enumeration. The required values and derivatives are

| Node `x` | `E(x)` | `E′(x)` |
| --- | --- | --- |
| `4/9` | `119/157464` | `25/5832` |
| `1/2` | `1/1152` | `0` |
| `2/3` | `1/2916` | `−1/243` |
| `3/4` | `1/10368` | `−13/10368` |

The only permissible first two nodes giving a nonnegative first divided difference are the pair `{4/9,1/2}` or the repeated pair `{1/2,1/2}`. This follows from the displayed values, their strict ordering, and the available multiplicities. Their sum is at most one. For any possible third node `z≤3/4`, the second divided difference of the cubic is

\[
 E[x,y,z]=\frac{17}{216}(x+y+z)-\frac{389}{2592}
 \le-\frac1{81}<0.
\]

Thus every ordering has a negative Newton coefficient. The companion exact script independently enumerates all 180 distinct orderings: 144 fail at the first divided difference and the remaining 36 fail at the second. This rules out this one-feedback model, including positive superdiagonal rescalings. It does not rule out several feedback channels or a different nonnegative realization.

## 4. The residual Newton system gives an isospectral matrix with one signed boundary block

Now restrict to the saturated case `n=k`, so `R=m`. The owner has proved

\[
 F(mu)=(1-u)^{-k}\mathcal R(u),
\]

where `mathcal R` is the transform of the nonnegative residual from its pending-parent process. Its factorial-coordinate recurrence is

\[
 (s+h-u v_s h)c_{s,h}
 =u v_s c_{s,h-1}
 +s\left(\frac{s-1}s\right)^h
  \left[c_{s-1,h}+\frac{s-1}m(h+1)c_{s-1,h+1}\right],
 \qquad v_s=\frac m{m-s}.
\]

Only the `h≥1`, `s+h≤k` equations use `v_s`; therefore every divisor `m−s` in this reduction is positive, even at the square endpoint. The `h=0` equations give

\[
 c_{s,0}=1+\sum_{r=1}^{s-1}\frac r m c_{r,1},
 \qquad \mathcal R(u)=1+\sum_{r=1}^{k-1}\frac r m c_{r,1}.
\]

Use exactly the `N` states `(s,h)`, `s,h≥1`, `s+h≤k`, ordered by `s` and then `h`. Define nonnegative matrices and vectors as follows; entries not specified are zero:

\[
 K_{(s,h),(s-1,h)}
 =\frac{s}{s+h}\left(\frac{s-1}s\right)^h,
\]

\[
 K_{(s,h),(s-1,h+1)}
 =\frac{s}{s+h}\left(\frac{s-1}s\right)^h
  \frac{s-1}m(h+1),
\]

\[
 T_{(s,h),(s,h)}=\frac{v_s h}{s+h},\qquad
 T_{(s,h),(s,h-1)}=\frac{v_s}{s+h}\quad(h>1),
\]

\[
 T_{(s,1),(r,1)}=\frac{v_s}{s+1}\frac r m\quad(r<s),
 \qquad b_{s,1}=\frac{v_s}{s+1},\qquad \ell_{s,1}=\frac s m.
\]

Terms with `s−1=0` in `K` vanish. Then, with `A=(I−K)⁻¹T` and `q=(I−K)⁻¹b`,

\[
 c=u(I-uA)^{-1}q,\qquad
 \mathcal R(u)=1+u\ell(I-uA)^{-1}q
 =\frac{\det(I-uC_{\mathrm{new}})}{\det(I-uA)},
 \quad\boxed{C_{\mathrm{new}}=A-q\ell.}\tag{6}
\]

This matrix is uniformly isospectral to the old quotient `C` for all `m≥k`, `n=k`. Indeed, `A` is lower triangular with diagonal

\[
 \alpha_{s,h}=\frac{mh}{(m-s)(s+h)}.
\]

These are exactly the old poles indexed by `a=s≥1`, `b=k−s−h`. The omitted `a=0` poles are `k` copies of one, removed by the independent Gamma factor. Thus the two rational formulas have the same common denominator and the same numerator. Both numerator matrices have size `N`, giving equality of their characteristic polynomials. This argument does not require claiming equality of Jordan forms or absence of pole-zero cancellations.

There is more localization than a general rank-one subtraction suggests. The vector `q` is supported only on `h=1`: `K` cannot increase `h` from an input, and `b` is supported there. Its entries satisfy

\[
 q_{s,1}=\frac m{(m-s)(s+1)}+\frac{s-1}{s+1}q_{s-1,1},
\]

so

\[
 \boxed{q_{s,1}=\frac{m}{s(s+1)}
       \sum_{r=1}^s\frac r{m-r}.}\tag{7}
\]

Consequently **every negative entry of `C_new` lies in its `h=1` by `h=1` boundary block**. All other blocks are entrywise nonnegative. The boundary diagonal simplifies to

\[
 \boxed{(C_{\mathrm{new}})_{(s,1),(s,1)}
 =\frac{1-\sum_{r=1}^{s-1}r/(m-r)}{s+1}.}\tag{8}
\]

This diagonal is already negative at `(k,m,s)=(4,4,3)`, where it equals `−1/12`. A positive diagonal rescaling of these coordinates therefore cannot yield an entrywise nonnegative realization.

At `k=m=3`, states `[(1,1),(1,2),(2,1)]` give the especially small example

\[
 C_{\mathrm{new}}=
 \begin{pmatrix}
 1/2&0&-1/2\\
 1/2&1&0\\
 5/18&2/9&1/6
 \end{pmatrix}.
\]

The direct tail coordinates `y_s=∑_(r≥s)(r/m)c_(r,1)`, leaving `h>1` coordinates unchanged, do not remove the obstruction. At this example the transformed matrix has entries `−41/36`, `−3/2`, and a diagonal entry `−7/18`. This validates the failure of that particular cumulative-coordinate proposal; it does not rule out a more general graded or two-particle dual.

## Scope of the new progress

The uniform results here are the trace identity, the strict endpoint numerator, the early-coordinate feedback formula and its exact inversion denominator, the complete obstruction to a single Newton feedback, and the boundary-block localization of an alternative saturated zero matrix. A proof that this signed operator has spectral radius at most one, a uniformly positive Gram form, or a nonnegative realization is still required. The saved finite exact checks validate the implemented identities; they do not substitute for that missing theorem.
