> Readable display copy of [MARKED_ONE_BRIDGE.md](MARKED_ONE_BRIDGE.md). The frozen reviewed source and its hash are preserved. This copy replaces only 3 carriage-return bytes immediately before `m` with the two literal TeX characters `\r`, restoring `\rm`. `DISPLAY_COPY.json` records both byte identities.

# The signed prime-extension coefficient marks one-parts

## Result

The signed coefficient `tau_k` in the aggregate prime-extension identity
has an exact interpretation in the existing logarithmic partition model.
Let

\[
W_n=\sum_{\substack{\lambda\vdash n\\\ell(\lambda)\ {\rm even}}}
 \frac{m_1(\lambda)\,\mathcal M_n(\lambda)}{z_\lambda}
\qquad(n\ge2),
\]

where `M_n(lambda)` is the full normalized Ramanujan moment, `z_lambda`
is the cycle denominator, and `m_1` is the number of parts equal to one.
Then

\[
\boxed{W_n=-\alpha_n\tau_{n-1},\qquad
\alpha_n=\frac{2+(-1)^n}{3}.}
\tag{1}
\]

In particular, for every odd positive `k`,

\[
\boxed{\tau_k=-W_{k+1}.}
\tag{2}
\]

The weighting is the number of ones. This is not the unweighted sum of
partitions that merely contain at least one one.

There is a second exact bridge obtained by introducing falling-factorial
polynomials from the existing fixed-excess coefficients. For every even
`r>=2` and every `delta>=0`,

\[
\boxed{W_{r,r+\delta}
=\frac{P_\delta(r-1)}{(r-1)!}.}
\tag{3}
\]

Here `W_(r,n)` restricts `W_n` to partitions of length `r`. Unlike the
unmarked fixed-excess formula for the complete component, (3) holds even
when `r<=delta`: marking annihilates the no-one stratum, and integer
falling factorials annihilate all nonexistent patterns. These are exact
identities. They assert no sign of the complete marked sum or of `tau`.

## 1. Inputs and definitions

The logarithmic normalization is the one in the same-repository
[`NONNEGATIVITY_REDUCTIONS.md`](https://github.com/tharunekam/open-math-agents/blob/73d94c27c5b29b2a1b3be86110e3b24dc54e4656/research/math-fleet/workers/w07/runs/20261130T035513Z/math/NONNEGATIVITY_REDUCTIONS.md),
Git blob `9a7923b33cea52fc5e7e2dd0f355cbb2a6599c65`. It gives

\[
C_d(x)=\prod_{j\mid d}(1-x^j)^{\mu(d/j)},\qquad
\ell_d(x)=\log C_d(x)=-\sum_{j\ge1}\frac{c_d(j)}j x^j,
\]

\[
c_d(j)=\sum_{a\mid\gcd(d,j)}a\mu(d/a),\qquad c_d(1)=\mu(d).
\tag{4}
\]

For the actual degree `n>=2`,

\[
M_n=n\prod_{q\le n}q,\quad D_n=\prod_{q\le n}(1+1/q),
\quad
\mathcal M_n(\lambda)=\frac1{D_n}
 \sum_{d\mid M_n}\frac1d\prod_{a\in\lambda}c_d(a).
\tag{5}
\]

Products in `q` range over primes, and repeated parts appear repeatedly
in the product over `lambda`. Also
`z_lambda=product_j j^(m_j) m_j!`.

The signed average and its stabilization are defined and proved in
[PRIME_EXTENSION_IDENTITY.md](../prime-extension/PRIME_EXTENSION_IDENTITY.md),
SHA-256 `c8af3001f034d4c960841123b075f5db3d3aa7b26bf5057dacc7ccca7fca8022`.
For a positive odd modulus `L`, with `D(L)=product_(q|L)(1+1/q)`,

\[
\mathcal T_L(k)=\frac1{D(L)}\sum_{d\mid L}\frac{\mu(d)}d
 [x^k]\sinh\ell_d(x),\qquad
\tau_k=\mathcal T_{P_k}(k),
\]

where `P_k` is the product of the odd primes at most `k`. If `L`
contains all those primes, `T_L(k)=tau_k`; prime powers and extra primes
larger than `k` do not change this signed coefficient.

The fixed-excess `B` coefficients below are those defined in
`nonnegativity-research/ones-region-research/QUADRATIC_TAIL_AND_REFINEMENT_OBSTRUCTION.md`,
frozen SHA-256
`4fd7efc3bb83dcf2b108943027a3f63c5fd93035817b886017562998deebcd97`.
This note introduces `P_delta` from those coefficients in (9). The cited
positivity estimates are not reproved or invoked as a sign premise here.
This note proves a derivative and polynomial-evaluation interface.

## 2. A derivative in the number of ones

Introduce independent formal variables `t,u`, and replace the linear
logarithmic term by its marked version:

\[
\ell_d(x;u)=\ell_d(x)-\mu(d)(u-1)x.
\]

The coefficient of `x` is now `-mu(d)u`, while every higher coefficient
is unchanged. Define

\[
\mathscr A_L(x;t,u)=\frac1{D(L)}\sum_{d\mid L}\frac1d
  \bigl(\cosh(t\ell_d(x;u))-1\bigr),
\]

\[
\mathscr T_L(x;t)=\frac1{D(L)}\sum_{d\mid L}\frac{\mu(d)}d
  \sinh(t\ell_d(x)).
\]

Both expressions lie in `Q[t,u][[x]]` after introducing `u` where needed:
each positive-degree coefficient uses only finitely many terms of cosh
or sinh. Formal differentiation with respect to `u` gives

\[
\boxed{\left.\frac{\partial\mathscr A_L}{\partial u}\right|_{u=1}
=-tx\,\mathscr T_L(x;t).}
\tag{6}
\]

This is differentiation with respect to the one-part marker, not with
respect to `x`. Differentiation in `x` would also mark larger parts.

For even `r>=2`, expanding `ell_d^r/r!` and grouping equal parts gives

\[
[x^nt^r]\mathscr A_L(x;t,u)
=\sum_{\substack{\lambda\vdash n\\\ell(\lambda)=r}}
 \frac{u^{m_1(\lambda)}}{z_\lambda}\,
 \frac1{D(L)}\sum_{d\mid L}\frac1d
 \prod_{a\in\lambda}c_d(a).
\tag{7}
\]

The sign from (4) is positive because `r` is even. There is no additional
`r!` after grouping compositions into partitions. Applying (6) to (7)
and then setting `t=1` proves that `-T_L(n-1)` is precisely the
`m_1`-weighted even-partition sum over this odd modulus.

For comparison, the unweighted ones-present block is obtained by
`A_L(x;t,1)-A_L(x;t,0)`. The derivative at one in (6) is generally a
different quantity.

### Equivalent append-one proof

Each term of `sinh ell_d` uses an odd number of logarithmic factors, so
its Ramanujan-product expansion has a minus sign. Append a part one to
an odd-length partition `nu` of `k`; the result is an even-length
partition `lambda` of `k+1` containing a one. This correspondence is
bijective after removing one one in the reverse direction. Since
`c_d(1)=mu(d)` and

\[
z_\lambda=(m_1(\nu)+1)z_\nu,\qquad
\frac{m_1(\lambda)}{z_\lambda}=\frac1{z_\nu},
\]

the twisted signed odd-order sum is exactly the negative marked even
sum. This independently explains the sign and the multiplicity in (6).

## 3. The local moments and the prime-two normalization

The twist also has a direct Euler-product interpretation. If `s` is
odd and `a_1,...,a_s` are positive integers, set
`nu_q=#{i:q|a_i}`. The factor `mu(d)` retains only squarefree divisors.
At a prime `q|L`, the local divisor choices are one and `q`, with

\[
c_q(a)=\begin{cases}q-1,&q\mid a,\\-1,&q\nmid a.\end{cases}
\]

Because `s` is odd,

\[
\mu(q)\prod_{i=1}^s c_q(a_i)
=(-1)^{\nu_q}(q-1)^{\nu_q}.
\]

Consequently,

\[
\boxed{\frac1{D(L)}\sum_{d\mid L}\frac{\mu(d)}d
 \prod_{i=1}^s c_d(a_i)
=\prod_{q\mid L}
 \frac{q+(-1)^{\nu_q}(q-1)^{\nu_q}}{q+1}.}
\tag{8}
\]

This is exactly the same local factor as for the even tuple obtained by
appending a one. It is not generally positive: `nu_3=3` gives `-5/4`.

Now consider an even-length partition of `n` containing a one in the
full moment (5). Its one-part forces `mu(d)` as a factor, so all
nonsquarefree divisors vanish. In particular only local exponents zero
and one occur at two, regardless of the exponent of two in `M_n`.
If `nu_2` counts its even parts, the normalized local factor is

\[
\frac{2+(-1)^{\nu_2}}3.
\]

The number of odd parts has parity `n`, while the total number of parts
is even, so `nu_2` has the same parity as `n`. Thus this local factor is
the constant `alpha_n` for every relevant partition. All odd-prime
factors are exactly the odd-divisor moments in (7) with `L=O_n`.

The signed cutoff stabilization gives
`T_(O_n)(n-1)=tau_(n-1)`. Multiplying the marked odd-divisor identity
from Section 2 by `alpha_n` proves (1). In particular no extra factor of
two, `r!`, or degree is required. At `n=2`, the sole partition `(1,1)`
gives `W_2=2/2!=1`, consistently with `tau_1=-1`.

## 4. Fixed-excess polynomials evaluate the marked sum at one lower argument

Fix an even `r>=2`, put `n=r+delta`, and let `delta>=0`. For a partition
with at least one one, let its `s` parts larger than one be
`k_i=a_i+1`, where `alpha=(a_1,...,a_s)` is a partition of `delta`.
Let `t_a` be the multiplicities in `alpha`. The local factors in (8),
including two in the full moment, depend only on these non-one parts
and on the fact that `r` is even. They do not depend on the positive
number `r-s` of ones. Use the existing `B` coefficients and define the
falling-factorial polynomial `P_delta` by

\[
B_{\delta,s}=\sum_{\substack{\alpha\vdash\delta\\\ell(\alpha)=s}}
 \frac{\prod_q J_q(\alpha)}
      {(\prod_i(a_i+1))(\prod_a t_a!)},
\qquad
P_\delta(X)=\sum_{s=0}^{\delta}B_{\delta,s}(X)_s,
\tag{9}
\]

where `(X)_s=X(X-1)...(X-s+1)` and `J_q` is the factor in (8).
Use `B_(0,0)=1`, `P_0=1`, and `B_(delta,0)=0` for `delta>0`.

Only `s<=r-1` has a one to mark. Its contribution to `W_(r,r+delta)` is

\[
\frac{(r-s)B_{\delta,s}}{(r-s)!}
=\frac{B_{\delta,s}}{(r-s-1)!}.
\]

Therefore, without assuming `r>delta`,

\[
W_{r,r+\delta}
=\sum_{s=0}^{\min(\delta,r-1)}
  \frac{B_{\delta,s}}{(r-s-1)!}.
\tag{10}
\]

For integer `r-1>=0`, `(r-1)_s=0` when `s>=r`. For the remaining
indices, `(r-1)_s/(r-1)!=1/(r-s-1)!`. Equation (10) is therefore exactly
(3). No factorial at a negative integer is used. The no-one stratum
`s=r` is zero because of its marker, so its different actual local
moment never requires a boundary replacement. Indices `s>r` represent
no partition and vanish in the polynomial evaluation as well.

It follows that the entire signed coefficient has the finite exact form

\[
\boxed{\tau_{n-1}=-\frac1{\alpha_n}
 \sum_{\substack{2\le r\le n\\r\ {\rm even}}}
 \frac{P_{n-r}(r-1)}{(r-1)!}\qquad(n\ge2).}
\tag{11}
\]

This evaluation at `r-1` must not be identified with an odd-cycle
component `Q_(r-1,n-1)`. The polynomial coefficients in (9) belong to
the original even-moment model. Likewise, positivity already proved
only at even arguments of `P_delta` does not by itself establish
positivity at the odd argument `r-1`. A separate bound may be applied to
this same polynomial, but the change of argument needs justification.

## 5. Consequence for the actual upper-half-prime correction

Let `D_m` denote the smaller-modulus quarter defect from the frozen
prime-extension note:

\[
\mathcal D_m=\frac1{D(O_m)}\sum_{d\mid O_m}\frac1d
  \left(h_d(2m)-\frac14h_d(m)\right).
\]

Each prime `p` in `m<p<=2m` is odd in that note, so `2m-p` is odd.
Substituting (2) into its exact correction formula yields

\[
\boxed{A_{2m}(1)-\frac14A_m(1)
=\mathcal D_m-
 \sum_{\substack{m<p\le2m\\p\ {\rm odd\ prime}}}
 \frac{W_{2m-p+1}}{p+1}.}
\tag{12}
\]

Every marked degree `2m-p+1` is even, at least two, and at most `m`.
Thus a possible bound for the quarter comparison is a comparison of
`D_m` with these smaller-degree marked masses. Formula (12) gives the
exact required accounting; it does not establish either side's sign or
a domination bound. Even proving all `W_n>=0` would only determine that
adjoining these upper-half primes loses that marked mass; it would not
by itself prove the quarter comparison.

The already known partition `(1,3,3,3)` illustrates why no termwise
positivity is assumed. At degree ten, its full moment is `-5/4`, its
cycle denominator is `162`, and its one-count is one. It contributes
`-5/648` to `W_10`. Removing the one gives the corresponding positive
individual term `5/648` in the signed coefficient `tau_9`. These are
individual contributions, not the signs of the complete sums.

## Scope

This note proves formal identities and their normalization. It uses
only same-repository input and existing local partition definitions.
There was no coefficient scan, native check, remote mutation, new
positivity premise, or unrelated source access. General sign and the actual
universal quarter inequality are not proved by this work.
`SOURCE_BINDING.json` and `MANIFEST.json` record exact input and packet
identities; independent review is recorded separately.
