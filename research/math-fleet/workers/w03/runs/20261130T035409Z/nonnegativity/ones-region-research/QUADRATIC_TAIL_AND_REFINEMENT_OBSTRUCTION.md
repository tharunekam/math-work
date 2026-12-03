# A uniform quadratic positivity threshold and a refinement obstruction

Date: 2026-11-30 UTC. Repository: `tharunekam/open-math-agents` only.

## Results and scope

Write `Q_(r,n)` for the exact logarithmic-cycle component in the normalized
catalogue coefficient, with an even number `r` of parts. Let

\[
\alpha_\delta=\frac{2+(-1)^\delta}{3}
=\begin{cases}1,&\delta\text{ even},\\1/3,&\delta\text{ odd}.
\end{cases}
\]

**Theorem 1 (all-excess quadratic threshold).** For every integer
`delta>=1` and every even integer `r>delta` satisfying

\[
9(r-\delta+1)\ge16\delta(\delta-1),
\tag{1}
\]

one has the explicit lower bound

\[
\boxed{
Q_{r,r+\delta}\ge
\frac{\alpha_\delta}
{10\cdot2^\delta\delta!\,(r-\delta)!}>0.}
\tag{2}
\]

In particular, the simple sufficient condition

\[
\boxed{r\text{ even},\qquad r\ge2\delta^2}
\tag{3}
\]

works for every `delta>=1`. For `delta=0`, the separate exact identity
`Q_(r,r)=1/r!>0` holds for every even `r>=2`.

This improves the earlier sufficient fixed-excess threshold
`r>=delta+3*2^delta*delta!*p(delta)` to a bound quadratic in the excess.
It is uniform in both parameters: the excess may grow with the cycle
count, rather than being fixed before a limit is taken. No search over
excesses or experimental extrapolation is used in its proof.

**Theorem 2 (one-step obstruction).** For every even `r>=24`, the
partition

\[
\lambda_r=(6,6,6,5,5,1^{\,r-5})
\tag{4}
\]

lies in the proposed ones-present region `n=r+23<2r` and has a negative
normalized moment. Every elementary nontrivial refinement replacing a
pair `(k,1)` by two parts `(a,b)`, where `a,b>=2` and `a+b=k+1`, also has
a negative moment. Thus a uniform argument assigning each negative
partition to a positive immediate refinement cannot work, even in this
region.

**Theorem 3 (a two-step compensating pair).** For every even `r>=8`, the
sum of the two individual contributions from `lambda_r` and

\[
\rho_r=(6,6,5,5,2,2,4,1^{\,r-7})
\tag{5}
\]

is strictly positive. The latter partition is reached by two elementary
refinements. This shows exactly the limited nature of the one-step
obstruction; it does not give a global assignment of compensators.

The full region `r>delta` remains unresolved by this report. The results
do not prove general nonnegativity of the catalogue quantity and make no
novelty or Lean-verification claim. Earlier frozen reports and the D30
certificate are unchanged.

## 1. Definitions and exact finite normalization

Use the definitions proved in
[LOG_MOMENT_REDUCTION.md](../LOG_MOMENT_REDUCTION.md) and
[FIXED_EXCESS_DIAGONALS.md](../FIXED_EXCESS_DIAGONALS.md). For `n>=2` and
prime `q>n`, let

\[
M_n=n\prod_{p\le n}p,\qquad
S_n=\prod_{p\le n}(1+1/p),
\]

\[
b(n,q)=\frac12\sum_{d\mid M_n}\frac{M_n}{d}
\bigl([X^n]\Phi_d+[X^n]\Phi_{dq}\bigr),\qquad
e_n=\frac{b(n,q)}{n\prod_{p\le n}(p+1)}.
\]

All prime products are over primes. For a partition with positive parts
`k_1,...,k_r` and multiplicities `m_k`, write

\[
z_\lambda=\prod_k k^{m_k}m_k!,\qquad
\mathcal M_n(\lambda)=\frac1{S_n}\sum_{d\mid M_n}
\frac{\prod_i c_d(k_i)}d,
\qquad
c_d(k)=\sum_{a\mid\gcd(d,k)}a\mu(d/a).
\]

For even `r`, the exact component and total are

\[
Q_{r,n}=\sum_{\substack{\lambda\vdash n\\\ell(\lambda)=r}}
\frac{\mathcal M_n(\lambda)}{z_\lambda},\qquad
e_n=\sum_{\substack{2\le r\le n\\r\text{ even}}}Q_{r,n}.
\tag{6}
\]

These formulas have the ordinary cyclotomic sign convention at `d=1`
handled in degrees `n>=2`, and there is no extra `r!` in the partition
sum. Positivity of a component does not alone imply positivity of the
complete sum.

Now let `n=r+delta`, `r` even, and `r>delta>=1`. Every partition in (6)
contains a one: if all its `r` parts were at least two, their total would
be at least `2r>r+delta`.

Its `s` parts larger than one can be written as `k_i=a_i+1`, where
`alpha=(a_1,...,a_s)` is a partition of `delta`. Let `t_a` be the
multiplicity of `a` and put

\[
\nu_p=\#\{i:p\mid k_i\},\qquad
J_p=\frac{p+(-1)^{\nu_p}(p-1)^{\nu_p}}{p+1}.
\tag{7}
\]

The presence of a one forces the minimum valuation at every prime to
zero. Therefore only local divisor exponents zero and one can contribute
to the finite moment, and

\[
\mathcal M_{r+\delta}(\lambda)
=\prod_{p\mid\operatorname{lcm}(k_i)}J_p.
\]

Every omitted prime contributes one, including primes newly admitted as
`r` increases. Thus the following weight is independent of even `r`:

\[
W(\alpha)=
\frac{\prod_p J_p}
{(\prod_i k_i)(\prod_a t_a!)},\qquad
B_{\delta,s}=\sum_{\substack{\alpha\vdash\delta\\\ell(\alpha)=s}}W(\alpha).
\tag{8}
\]

The factor for the `r-s` ones is separate, giving

\[
Q_{r,r+\delta}=\sum_{s=1}^{\delta}\frac{B_{\delta,s}}{(r-s)!}.
\tag{9}
\]

The argument below bounds the total negative partition mass in this
identity, and never assumes all `B` coefficients are nonnegative.

## 2. The prime-two factor is exactly determined by the excess

For a non-one part `k`, the integer `k-1` is odd exactly when `k` is
even. Since `delta=sum_i(k_i-1)`, one has `nu_2 = delta (mod 2)`.
Equation (7) at two consequently gives

\[
J_2=\frac{2+(-1)^{\nu_2}}3=\alpha_\delta.
\tag{10}
\]

This remains valid when no non-one part is even: both sides then equal
one. The factor is strictly positive and is the same for every excess
pattern. It must be factored out before the absolute-value estimate;
discarding it would unnecessarily lose a factor of three for odd
excesses.

The unique pattern with `s=delta` consists of `delta` twos. Its exact
positive contribution is

\[
T_{\delta,r}=
\frac{\alpha_\delta}{2^\delta\delta!\,(r-\delta)!}.
\tag{11}
\]

Every other pattern can be refined to this one by repeatedly replacing
`(k,1)` with `(2,k-1)` for `k>=3`. The number of required ones is

\[
j=\sum_i(k_i-2)=\delta-s.
\tag{12}
\]

The original partition has `r-s` ones, so `r>delta` leaves at least one
after all `j` replacements. This observation explains the common
positive comparison term, but the individual refinement steps need not
improve the sign, as Theorem 2 shows.

## 3. A uniform bound for the absolute weights

For every odd prime and every `nu>=0`,

\[
\left|\frac{p+(-1)^\nu(p-1)^\nu}{p+1}\right|
\le\frac{p+(p-1)^\nu}{p+1}\le(p-1)^\nu.
\tag{13}
\]

The last inequality follows from `(p-1)^nu>=1`. Let

\[
u(k)=\frac{\prod_{p\mid k,\ p\text{ odd}}(p-1)}k.
\]

Multiplying (13) over odd primes, and retaining (10), gives

\[
|W(\alpha)|\le
\frac{\alpha_\delta\prod_i u(k_i)}{\prod_a t_a!}.
\tag{14}
\]

For every integer `k>=2`,

\[
\boxed{u(k)\le\frac12\left(\frac43\right)^{k-2}.}
\tag{15}
\]

At `k=2` and `k=3` this is equality. At `k=4`, the left side is `1/4`
and the right side is `8/9`. For `k>=5`, the left side is at most one,
whereas the right side is at least `32/27>1`. This proves (15) for all
integers in its domain without a finite-range inference.

Using (12) and `s=delta-j`, equation (14) becomes

\[
|W(\alpha)|\le
\frac{\alpha_\delta\,2^{-s}(4/3)^j}{\prod_a t_a!}
=\frac{\alpha_\delta\,2^{-\delta}(8/3)^j}{\prod_a t_a!}.
\tag{16}
\]

The sum of `1/prod_a t_a!` over unordered partitions of `delta` into
`s` positive parts is `binom(delta-1,s-1)/s!`: each partition has
`s!/prod_a t_a!` ordered versions, and the number of ordered compositions
is `binom(delta-1,s-1)`. Consequently

\[
\boxed{
\sum_{\substack{\alpha\vdash\delta\\\ell(\alpha)=\delta-j}}
|W(\alpha)|\le
\alpha_\delta2^{-\delta}\left(\frac83\right)^j
\frac{\binom{\delta-1}{j}}{(\delta-j)!}.}
\tag{17}
\]

This estimate retains the multiplicity factorials. That retention is
what removes the factorial growth from the earlier coarse threshold.

## 4. Negative patterns cost at least three units of deficit

If `W(alpha)<0`, some odd-prime factor in (7) is negative, since (10)
is positive. Its exponent `nu_p` must be odd and at least three:
even `nu_p` gives a positive numerator, while `nu_p=1` gives numerator
one. Thus at least three non-one parts are divisible by an odd prime
`p>=3`. Each such part has `k_i-2>=1`. It follows that

\[
W(\alpha)<0\quad\Longrightarrow\quad j=\delta-s\ge3.
\tag{18}
\]

In particular, all patterns of deficits zero, one, and two have positive
weight. This conclusion concerns the deficit `j`, not the excess
`delta` itself.

Let `R=r-delta>0`, and let `N_(delta,r)` be the sum of the absolute
values of all negative individual partition contributions to (9).
Combining (17) and (18), and dividing by the positive term (11), yields

\[
\frac{N_{\delta,r}}{T_{\delta,r}}
\le\sum_{j=3}^{\delta-1}
\left(\frac83\right)^j
\frac{(\delta)_j\binom{\delta-1}{j}}
{(R+1)(R+2)\cdots(R+j)}.
\tag{19}
\]

The sum is empty when its upper limit is below three. Since

\[
(\delta)_j\le\delta^j,\qquad
\binom{\delta-1}{j}\le\frac{(\delta-1)^j}{j!},\qquad
\prod_{i=1}^j(R+i)\ge(R+1)^j,
\]

we obtain the data-free bound

\[
\boxed{
Q_{r,r+\delta}\ge T_{\delta,r}
\left(1-\sum_{j=3}^{\delta-1}\frac{y^j}{j!}\right),
\qquad y=\frac{8\delta(\delta-1)}{3(r-\delta+1)}.}
\tag{20}
\]

This holds for every even `r>delta>=1`, without a sign hypothesis on any
lower `B` coefficient. Positive partition contributions other than
(11) were simply discarded in obtaining this lower bound.

## 5. Proof of the quadratic threshold

Condition (1) is exactly `y<=3/2`. For `j>=3`, successive terms of
`y^j/j!` have ratio at most

\[
\frac{3/2}{j+1}\le\frac38.
\]

The first possible term is at most `(3/2)^3/3!=9/16`. A geometric-series
bound therefore gives

\[
\sum_{j=3}^{\delta-1}\frac{y^j}{j!}
\le\frac{9/16}{1-3/8}=\frac9{10}.
\tag{21}
\]

The same bound is valid for an empty sum. Substituting (21) into (20)
proves (2).

If `r>=2delta^2` and `delta>=1`, then `r>delta`. Moreover

\[
9(r-\delta+1)-16\delta(\delta-1)
\ge2\delta^2+7\delta+9>0.
\]

Thus the simpler condition (3) implies (1), proving the corollary. In
terms of the original pair `(r,n)`, it supplies a positive region
`0<=n-r<=sqrt(r/2)` for even `r>=2`, with the zero-excess case included
separately. This region is smaller than the full proposed wedge `n<2r`,
but it is a uniform infinite extension beyond any fixed finite strip.

## 6. Exact obstruction to positive immediate refinements

For (4), the excess is
`3*(6-1)+2*(5-1)=23`, independently of `r`. Its only relevant primes
are two, three, and five. Their counts are `(3,3,2)`, so

\[
J_2=\frac13,\qquad J_3=-\frac54,\qquad J_5=\frac72,
\qquad \mathcal M(\lambda_r)=-\frac{35}{24}.
\tag{22}
\]

Every nontrivial elementary refinement must choose `k=5` or `k=6`.
Up to interchanging the new parts, there are exactly four possibilities:

| Replaced pair | New pair | Non-one parts after replacement | Moment |
|---|---|---|---:|
| `(6,1)` | `(2,5)` | `(6,6,5,5,5,2)` | `-413/72` |
| `(6,1)` | `(3,4)` | `(6,6,5,5,3,4)` | `-35/24` |
| `(5,1)` | `(2,4)` | `(6,6,6,5,2,4)` | `-5/72` |
| `(5,1)` | `(3,3)` | `(6,6,6,5,3,3)` | `-29/72` |

Each row also has `r-6` ones. When `r>=24`, at least one remains,
so (7) applies and all listed moments are independent of `r`.
For example, the first row removes the negative prime-three factor
but creates a negative prime-five factor: its local factors are
`1/3`, `7/4`, and `-59/6`. In every row the full denominator in (6)
is positive, so negativity of the moment is negativity of the
individual contribution.

These exhaust all nontrivial replacements, proving Theorem 2. The
trivial replacements with a new part one leave the partition unchanged
and cannot help. A nonnegative combination of immediate refined
contributions is likewise negative unless every coefficient is zero.
The obstruction does not exclude compensating by other patterns,
multiple refinements, or an aggregate inequality such as (20).

## 7. A precise two-step compensation lemma

Starting from (4), make the replacements
`(6,1)->(2,5)` and then `(5,1)->(2,4)`. The resulting partition is (5).
For every even `r>=8`, both partitions have a one, and direct local
evaluation gives

\[
\mathcal M(\rho_r)=\frac{49}{24}>0.
\]

The multiplicity factors are exactly

\[
z_{\lambda_r}=64800(r-5)!,\qquad
z_{\rho_r}=115200(r-7)!.
\]

Writing `C_lambda=M(lambda)/z_lambda`, their ratio is

\[
\frac{C_{\rho_r}}{|C_{\lambda_r}|}
=\frac{63}{80}(r-5)(r-6).
\tag{23}
\]

Since the smallest allowed even `r` is eight, this ratio is at least
`189/40>1`. More explicitly,

\[
C_{\lambda_r}+C_{\rho_r}
=\frac{7}{311040(r-5)!}
\left(\frac{63}{80}(r-5)(r-6)-1\right)>0.
\tag{24}
\]

This proves Theorem 3. It is a two-pattern identity for each `r`; it
does not assert that this compensator can be allocated without overlap
to every negative partition. The factorial gain from consuming two
ones explains why this particular compensation is strong even though
every immediate child of the starting partition was negative.

## 8. Reproducible checks and remaining problem

`verify_targeted_identities.py` verifies only the exact constants and
patterns used above: the exceptional small `k` values in (15), the
geometric bound `9/10`, the polynomial threshold identity, all four
refinement moments, the positive two-step moment, and both denominator
constants. Its output is `TARGETED_EXACT_RESULT.json`. It performs no
range scan, no new coefficient survey, and no Lean invocation. The
universal statements are proved by the inequalities and finite pattern
classification in this report, not inferred from those checks.

The full ones-present region still asks for positivity when
`delta<r` but (1) fails. The exact negative pattern demonstrates that
availability of ones alone does not make a direct single-refinement
sign pairing possible. The all-excess bound instead controls the total
negative mass by one common positive partition, with enough factorial
gain when `r` is quadratic in `delta`. A proof of the larger wedge
would need a sharper aggregate estimate or a globally valid allocation
of positive refinements. No such allocation or full wedge theorem is
claimed here.
