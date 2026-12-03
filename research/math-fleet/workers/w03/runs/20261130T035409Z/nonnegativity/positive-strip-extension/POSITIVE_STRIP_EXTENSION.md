# A086811: a uniform positive strip through excess 30

Date: 2026-11-30 UTC. Repository: `tharunekam/open-math-agents` only.

**Result.** For every even integer `r >= 2` and every integer `delta` with
`0 <= delta <= 30`, the complete logarithmic-cycle component satisfies

\[
\boxed{Q_{r,r+\delta}>0.}
\tag{1}
\]

Together with the previously proved unconditional positivity of `Q_{2,n}`,
this implies

\[
\boxed{b(n,q)>0\quad\text{for every }2\le n\le34
\text{ and every prime }q>n.}
\tag{2}
\]

The proof uses exact rational certificates for finitely many polynomials,
each of which certifies infinitely many even cycle counts. It does not infer
an infinite statement from sampling values of `n`. The accompanying verifier
reconstructs the arithmetic by a different partition enumeration and local
moment formula, and verifies the polynomial identities coefficientwise.
This is an ordinary mathematical proof with reproducible exact computation;
it has not been checked by Lean. Independent peer review is pending at
authoring. No novelty, full nonnegativity, or full catalogue claim is made.

## 1. Exact normalization and earlier proved inputs

The definitions and local identities are those of the frozen
[LOG_MOMENT_REDUCTION.md](../LOG_MOMENT_REDUCTION.md) and
[FIXED_EXCESS_DIAGONALS.md](../FIXED_EXCESS_DIAGONALS.md). Here they are stated explicitly so the new argument is
self-contained.

For `n >= 2`, put

\[
P_n=\prod_{p\le n}p,\qquad M_n=nP_n,\qquad
S_n=\prod_{p\le n}(1+1/p),
\]

with products over primes. The exact catalogue expression is

\[
b(n,q)=\frac12\sum_{d\mid M_n}\frac{M_n}{d}
\bigl([X^n]\Phi_d+[X^n]\Phi_{dq}\bigr),
\qquad q>n\text{ prime}.
\tag{3}
\]

Define

\[
e_n=\frac{b(n,q)}{n\prod_{p\le n}(p+1)},\qquad
c_d(k)=\sum_{a\mid\gcd(d,k)}a\mu(d/a).
\]

For a partition `lambda` of `n` with positive parts `k_1,...,k_r` and
multiplicities `m_k`, set

\[
z_\lambda=\prod_{k\ge1}k^{m_k}m_k!,\qquad
\mathcal M_n(\lambda)=\frac1{S_n}\sum_{d\mid M_n}
\frac{\prod_i c_d(k_i)}d.
\]

For even `r`, the complete component is

\[
Q_{r,n}=\sum_{\substack{\lambda\vdash n\\\ell(\lambda)=r}}
\frac{\mathcal M_n(\lambda)}{z_\lambda},\qquad
e_n=\sum_{\substack{2\le r\le n\\r\text{ even}}}Q_{r,n}.
\tag{4}
\]

These are exact finite rational formulas. They follow from
`F_d = product_(a|d) (1-X^a)^mu(d/a)`, its formal logarithm
`-sum_(k>=1) c_d(k) X^k/k`, and the even exponential
`(F_d + F_d^(-1))/2`. The prime `q>n` gives the inverse through degree `n`.
At `d=1`, `F_1=1-X` differs in sign from `Phi_1=X-1`; both have zero
coefficient in degrees `n>=2`. The factor relating `e_n` to `b(n,q)` is
strictly positive. There is no additional `r!` in (4): grouping ordered
tuples in the exponential already produces the multiplicity factorials.

For each prime, write

\[
m=\min_i v_p(k_i),\qquad s=\#\{i:v_p(k_i)>m\}.
\]

The exact local factor is

\[
J_p(k_1,\ldots,k_r)=
\frac{p+(p-1)^r\sum_{t=0}^{m-1}p^{t(r-1)}
+(-1)^s(p-1)^s p^{m(r-1)}}{p+1},
\qquad
\mathcal M_n(\lambda)=\prod_{p\mid\operatorname{lcm}(k_i)}J_p.
\tag{5}
\]

The finite prime-power cutoff is exact: `m <= v_p(n)` because the parts sum
to `n`; hence `v_p(M_n)=v_p(n)+1` includes every possibly nonzero exponent
through `m+1`. Above that exponent one part has Ramanujan value zero.
Primes dividing no part contribute one.

The earlier quadratic theorem proves `Q_{2,n}>0` for all `n>=2`. In that
case every local factor equals `(p^(m+1)+1)/(p+1)` when the two valuations
are equal, or `1/(p+1)` when they differ, so every quadratic summand is
strictly positive. This theorem is used for the full-index corollary (2).

## 2. One finite partition list for each excess

Fix `delta>=1` and even `r>delta`. A partition of `r+delta` into `r` parts
has `s<=delta<r` parts larger than one. Subtracting one from those parts
gives a partition

\[
\alpha=(a_1,\ldots,a_s)\vdash\delta.
\]

The full partition consists of the parts `a_i+1` and `r-s` ones. Write
`t_a` for the multiplicity of `a` in `alpha` and
`nu_p(alpha)=#{i:p divides a_i+1}`. Because a one is present, each local
minimum valuation is zero. Formula (5), using even `r`, gives

\[
j_p(\alpha)=\frac{p+(-1)^{\nu_p}(p-1)^{\nu_p}}{p+1},\qquad
W(\alpha)=
\frac{\prod_{p\mid\operatorname{lcm}(a_i+1)}j_p(\alpha)}
{\left(\prod_i(a_i+1)\right)\left(\prod_a t_a!\right)}.
\]

Define the rational coefficients

\[
B_{\delta,s}=\sum_{\substack{\alpha\vdash\delta\\\ell(\alpha)=s}}
W(\alpha).
\tag{6}
\]

Every new prime included in `M_(r+delta)` or `S_(r+delta)` as `r` grows
divides none of the fixed non-one parts and contributes `j_p=1`. Thus
these coefficients really are independent of the even cycle count `r`.
The additional multiplicity factor for the ones is `(r-s)!`, so

\[
Q_{r,r+\delta}=\sum_{s=1}^{\delta}\frac{B_{\delta,s}}{(r-s)!},
\qquad r>\delta,\quad r\text{ even}.
\tag{7}
\]

For a variable `x`, let `(x)_s=x(x-1)...(x-s+1)` denote the falling
factorial and define

\[
P_\delta(x)=\sum_{s=1}^{\delta}B_{\delta,s}(x)_s.
\tag{8}
\]

This is a rational polynomial of degree at most `delta`, and (7) gives
`r! Q_(r,r+delta)=P_delta(r)` in its stated range. Its top coefficient is
positive: only the excess partition of all ones has length `delta`, giving

\[
B_{\delta,\delta}=
\frac{1}{\epsilon_\delta 2^\delta\delta!},\qquad
\epsilon_\delta=\begin{cases}1,&\delta\text{ even},\\3,&\delta\text{ odd}.
\end{cases}
\tag{9}
\]

The lower `B` coefficients need not be positive. For example, ten of them
are negative at excess 30. The proof below retains these signed
coefficients exactly.

## 3. A polynomial certificate for every even cycle count in the tail

Let `r0` be an even integer strictly greater than `delta`. Define

\[
f_\delta(t)=P_\delta(r_0+2t),\qquad
A_{\delta,j}=\Delta^j f_\delta(0)
=\sum_{h=0}^j(-1)^{j-h}\binom jh P_\delta(r_0+2h).
\tag{10}
\]

Here `Delta f(t)=f(t+1)-f(t)`. The Newton identity for a polynomial of
degree at most `delta` is

\[
f_\delta(t)=\sum_{j=0}^{\delta}A_{\delta,j}\binom tj.
\tag{11}
\]

For completeness, the rational polynomials `binom(t,j)=(t)_j/j!` form a
basis in degrees through `delta` because their degrees are distinct and
their leading coefficients are nonzero. The identity
`Delta binom(t,j)=binom(t,j-1)` and the values at zero show successively
that the coefficient of this basis element is `Delta^j f(0)`. This proves
(11) as a polynomial identity, not just at the finitely many arguments
used to obtain its coefficients.

Consequently, the finite conditions

\[
A_{\delta,0}>0,\qquad A_{\delta,j}\ge0\quad(1\le j\le\delta)
\tag{12}
\]

imply `f_delta(t)>0` for every integer `t>=0`, since all the binomial
coefficients there are nonnegative. Every even `r>=r0` has the form
`r=r0+2t`. Equations (7), (8), and (11) therefore prove

\[
Q_{r,r+\delta}>0\quad\text{for every even }r\ge r_0,
\qquad
Q_{r,r+\delta}\ge\frac{A_{\delta,0}}{r!}.
\tag{13}
\]

The second formula is an explicit positive lower bound. The certificate
uses the smallest possible even base

\[
r_0=\begin{cases}\delta+2,&\delta\text{ even},\\
\delta+1,&\delta\text{ odd}.
\end{cases}
\tag{14}
\]

It verifies the stronger condition `A_(delta,j)>0` for every `j`, for
each `1<=delta<=30`. As a structural check, (9) gives
`A_(delta,delta)=1/epsilon_delta`, and the data have exactly that value.

## 4. The finite boundary uses actual partitions with no one

Formula (7) cannot simply be applied to `r<=delta`: the stratum `s=r`
has no ones and its local minimum valuation may be positive. For an even
boundary value `2<=r<r0`, define

\[
H_{\delta,r}=
\sum_{\substack{\alpha\vdash\delta\\\ell(\alpha)=r}}
\frac{\mathcal M_{r+\delta}(a_1+1,\ldots,a_r+1)}
{\left(\prod_i(a_i+1)\right)\left(\prod_a t_a!\right)}.
\]

This moment is calculated by the full valuation formula (5). Partitions
with fewer than `r` non-one parts do have a one, so they still use (6).
Partitions with more than `r` non-one parts cannot occur. Therefore the
exact boundary identity is

\[
\boxed{
Q_{r,r+\delta}=H_{\delta,r}
+\sum_{1\le s<r}\frac{B_{\delta,s}}{(r-s)!}.}
\tag{15}
\]

Equivalently, sum (7) only over `s<=r` and add the correction
`H_(delta,r)-B_(delta,r)`. This correction is stored explicitly in the
certificate. All 225 boundary values for the 30 excesses are strictly
positive. They include 14,318 actual no-one partition evaluations, of
which 1,222 differ from their hypothetical ones-present weight.

The distinction matters quantitatively. At `delta=30`, `r=4`, the
aggregate correction is

\[
H_{30,4}-B_{30,4}=-\frac{288245539}{12108096000}.
\]

After this correction, the actual component is still strictly positive:

\[
Q_{4,34}=
\frac{55708452657785225438053}{20194621537591885063680000}>0.
\tag{16}
\]

No hypothetical ones-present value is substituted for this actual
boundary coefficient.

## 5. Exact certificate and its verification

The file `strip_certificate.json` contains every `B_(delta,s)`, every
Newton coefficient `A_(delta,j)`, every boundary value, and every nonzero
no-one correction. All values are reduced exact rational strings.

The complete finite certificate has:

| Item | Count |
|---|---:|
| Excesses `delta=1,...,30` | 30 |
| Excess partitions, enumerated once each | 28,628 |
| Strictly positive Newton coefficients | 495 |
| Strictly positive actual boundary coefficients | 225 |
| Actual no-one partitions evaluated | 14,318 |
| Nonzero no-one corrections | 1,222 |

For example, the new excess-eight tail has `r0=10` and the exact Newton
coefficient list

\[
\left(
\frac{46556261}{241920},
\frac{193693537}{604800},
\frac{770977519}{1814400},
\frac{312082999}{725760},
\frac{31801589}{103680},
\frac{123943}{864},
\frac{671}{16},
\frac{95}{12},
1\right).
\]

At excess 30, `r0=32`, the first coefficient is

\[
A_{30,0}=
\frac{1517469668398471084989681754074779720920469}
{44667271701707235059249971200000}>0,
\]

the last coefficient is one, and all 29 intervening coefficients are
positive. The certificate contains their complete values.

`certify_positive_strip.py` reuses the previously reviewed excess
partition code and computes Newton coefficients by exact forward
differences. The standalone `verify_strip_certificate.py` uses a distinct
descending partition recursion and computes each local moment as the
finite sum

\[
\frac{p}{p+1}\sum_{a=0}^{m+1}
\frac{\prod_i c_{p^a}(k_i)}{p^a},
\]

with explicit prime-power Ramanujan values. It imports no project
arithmetic functions. It reconstructs `B` and the actual boundary sums,
and checks (11) coefficient by coefficient in the ordinary power basis:
one side is formed from `product_(h<s)(r0+2t-h)`, the other from
`product_(h<j)(t-h)/j!`. Thus verification does not reuse the generator's
forward-difference algorithm. Both programs use arbitrary-precision
integers and `fractions.Fraction` exclusively.

Reproduce from this directory with:

```sh
python certify_positive_strip.py --max-excess 30
python verify_strip_certificate.py
```

The resulting `verification_result.json` records a PASS for every exact
identity and sign condition. This is author-run arithmetic verification;
it is not represented as independent peer review or kernel verification.

The frozen certificate SHA256 is
`964c7476c77ee4388bb12450c39065ae9c9a10598f15ced750456ec9b277fb6a`.
The accompanying `MANIFEST.json` binds the report, scripts, certificate,
verification result, and earlier source inputs.

## 6. Proof of the strip and the complete-index corollary

For `delta=0`, the only partition with `r` parts and sum `r` consists of
ones. Its normalized moment is one, and `Q_(r,r)=1/r!>0` for every even
`r>=2`.

For each `1<=delta<=30`, equations (10)–(14) and the exact coefficient
certificate prove positivity for every even `r>=r0`. Equation (15) and
the exact boundary certificate prove positivity for the remaining even
`2<=r<r0`. These two disjoint ranges exhaust every allowed even cycle
count. This proves (1).

Now take `2<=n<=34`. The quadratic component `Q_(2,n)` is strictly
positive by its unconditional theorem. Every other component in (4) has
even `r>=4` and excess `delta=n-r`, hence `0<=delta<=n-4<=30`. It is
strictly positive by (1). Thus the finite sum (4) is strictly positive.
Multiplication by `n product_(p<=n)(p+1)>0` proves (2), for every
admissible prime `q`.

The range through 34 uses the unconditional quadratic theorem. The strip
alone, without that earlier result, immediately gives the slightly
smaller complete-index range through 32.

## 7. Scope and remaining sign problem

The strip contains infinitely many components because `r` is unbounded.
It proves more than a finite check of the full coefficients, while the
corollary about complete coefficients has the explicit finite range
`2<=n<=34`. No assertion is made about other excesses. The [independently checked negative
complete fourth-order component at `n=106`](../independent_review/COMPLETE_FOURTH_106_REVIEW.json) has excess 102 and is
consistent with this theorem. In particular, this proof does not assume
that every even-cycle component is always nonnegative.

The earlier frozen reports, including their negative moments and support
grouping obstructions, are unchanged. The new input here is the exact
Newton positivity certificate, coupled to the corrected boundary
formula. Further extension would require additional exact certificates
or a new uniform sign inequality; it does not follow merely from the
positive top coefficient or from the current finite strip.
