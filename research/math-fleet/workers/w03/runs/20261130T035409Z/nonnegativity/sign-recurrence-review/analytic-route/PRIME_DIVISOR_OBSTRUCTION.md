# A prime-divisor obstruction to termwise quarter-dilation

## Result and scope

The common-modulus formulation of the proposed inequality
`A_(2m)(1) >= A_m(1)/4` is exact, but its individual divisor summands need
not be nonnegative. For every odd prime `p`, the actual summand `d=p` at
`m=(p+1)/2` has defect **`-5/8`**. Each fixed odd prime also gives infinitely
many negative divisor summands. This rules out proving the comparison by
coefficientwise positivity separately for every divisor.

The same prime-divisor defect series is strictly positive for every real
`0<x<1`. Thus real pointwise positivity, including a rational square formula,
does not establish the coefficient inequality needed here.

Neither statement refutes the proposed inequality for the complete average.
At the smallest example, `m=2`, the negative `d=3` term is outweighed by
`d=1`, and the exact complete defect is `1/8 > 0`.

## 1. Existing identities and the overlap check

The read-only w10 snapshot used for this note is commit
`5a3cc8cda0e20156416a12fe9af58b5c9c5ecc02` in
`tharunekam/open-math-agents`. Its
[`STATE.json`](https://github.com/tharunekam/open-math-agents/blob/5a3cc8cda0e20156416a12fe9af58b5c9c5ecc02/research/math-fleet/workers/w10/STATE.json)
records continued nonnegativity work separately from verified all-index
integrality. The current cross-order packet still contains the unchanged
[`TWO_ADIC_TRANSFER.md`](https://github.com/tharunekam/open-math-agents/blob/5a3cc8cda0e20156416a12fe9af58b5c9c5ecc02/research/math-fleet/workers/w10/runs/20261130T040152Z/cross-order-research/TWO_ADIC_TRANSFER.md),
Git blob `a9867301ec8eafb699661d9b81582566fd1931ef`, SHA-256
`da9f1869feee60abe3aa4a22857693c4e90f299932d7cbc3c6e63552f06ab624`.
Its existing results are the full-order transfer, odd-prime cutoff
stabilization, and a negative all-even-part block at degree 14. This note
uses those identities without reproving or claiming them as new. The
prime-divisor obstruction below is a different block obstruction and was
not present in the inspected cross-order packet. No literature novelty
claim is made.

The separate sharp dyadic criterion remains conditional: nonnegative odd
base values and `A_(2m)(1) >= A_m(1)/4` would imply the desired full scalar
sign. The earlier check of the already published degree-2-through-32 table
found sixteen positive quarter-dilation defects; that finite observation is
not extended here. This note also does not use or duplicate the separate
partition excess-strip or ones-present-wedge arguments.

Write, as formal series over the rationals,

\[
C_d(x)=\prod_{j\mid d}(1-x^j)^{\mu(d/j)},\qquad
H_d(x)=\frac{C_d(x)+C_d(x)^{-1}}2-1.
\]

Each `C_d` has constant term one, so its inverse exists. At the scalar
specialization `t=1`, this `H_d` equals the source's
`cosh(log C_d)-1`. In particular `H_d(0)=0`, and every coefficient used below
has positive degree. Put

\[
h_d(k)=[x^k]H_d(x),\qquad
\Delta_d(m)=h_d(2m)-\frac14h_d(m)\quad(m\ge1).
\tag{1}
\]

For the source's odd modulus and normalizer,

\[
O_n=\operatorname{oddpart}(n)\prod_{3\le p\le n}p,
\qquad D_n^{\rm odd}=\prod_{3\le p\le n}(1+1/p),
\]

where products range over primes, equation (6) of the transfer note, with
`u=m` and `n=2m`, gives the exact common-modulus identity

\[
\boxed{A_{2m}(1)-\frac14A_m(1)
=\frac1{D_{2m}^{\rm odd}}
  \sum_{d\mid O_{2m}}\frac{\Delta_d(m)}d.}
\tag{2}
\]

Indeed, the degree-`m` average can be evaluated over `O_(2m)`, and
`[x^(2m)]H_d(x^2)=[x^m]H_d(x)`. Every weight in (2) is positive. Formula
(2) is a finite sum identity; no analytic convergence argument is required.

## 2. Exact coefficients for one odd prime

Let `p` be an odd prime. Its two-divisor Möbius product is

\[
C_p(x)=\frac{1-x^p}{1-x}=\sum_{i=0}^{p-1}x^i,
\qquad
C_p(x)^{-1}=\frac{1-x}{1-x^p}
=\sum_{a\ge0}(x^{ap}-x^{ap+1}).
\tag{3}
\]

Consequently, for every integer `k>0`,

\[
\boxed{h_p(k)=\frac12\left(
  \mathbf1_{k<p}+\mathbf1_{p\mid k}
  -\mathbf1_{k\equiv1\pmod p}\right).}
\tag{4}
\]

At `k=1`, the first and last indicators cancel, so there is no degree-one
exception hidden in (4). At all other positive degrees its value belongs
to `{-1/2,0,1/2}`. Formula (4) follows by extracting coefficients in (3),
not by fitting numerical values.

### Universal first negative term

Take `m=(p+1)/2`. Since `p>=3` is odd, `m` is an integer and `2<=m<p`.
Thus the first indicator in (4) is one at `m`, while the other two are zero:
`h_p(m)=1/2`. At `2m=p+1`, only the final indicator is one, giving
`h_p(2m)=-1/2`. Therefore

\[
\boxed{\Delta_p((p+1)/2)=-\frac12-\frac18=-\frac58.}
\tag{5}
\]

This divisor genuinely occurs in (2): `p<=2m=p+1`, so `p` appears in the
prime product defining `O_(2m)` and therefore divides that modulus. Its
weighted contribution to the numerator of (2) is `-5/(8p)`.

More generally, replacing the coefficient `1/4` in (1) by any real `c>=0`
gives `-(1+c)/2` at this same example. Changing to another nonnegative
comparison constant cannot repair a proof that requires every divisor term
to be nonnegative.

### Infinite negative family and exact periodic tail

For each fixed odd prime `p`, take

\[
m=(p+1)/2+ap\qquad(a\ge1).
\]

Now `m>=p`, `m` is congruent to neither zero nor one modulo `p`, and
`2m` is congruent to one. Equation (4) gives `h_p(m)=0` and
`h_p(2m)=-1/2`, so

\[
\boxed{\Delta_p((p+1)/2+ap)=-\frac12\quad(a\ge1).}
\tag{6}
\]

All these divisors also occur in their actual ambient moduli since `p<=2m`.
For completeness, the entire periodic tail for `m>=p` is

| Residue of `m` modulo `p` | `Delta_p(m)` |
| --- | ---: |
| `0` | `3/8` |
| `1` | `1/8` |
| `(p+1)/2` | `-1/2` |
| every other residue | `0` |

The displayed residues are distinct because `p>=3`; multiplication by two
is invertible modulo `p`. Each row follows directly from the two indicator
formulas for `h_p(m)` and `h_p(2m)`. The sum over one period is zero.
This is a universal residue calculation, not an extrapolation from a scan.

## 3. Pointwise real positivity still holds

The identity

\[
H_p(x)=\frac{(C_p(x)-1)^2}{2C_p(x)}
=\frac{(x-x^p)^2}{2(1-x)(1-x^p)}
\tag{7}
\]

is exact. For `0<x<1`, the polynomial in (3) satisfies
`C_p(x)>C_p(x^2)>1`. The function
`f(u)=(u+u^(-1))/2-1` is strictly increasing for `u>1`: for `u>v>1`,

\[
f(u)-f(v)=\frac{u-v}{2}\left(1-\frac1{uv}\right)>0.
\]

Thus `H_p(x)>H_p(x^2)>0`, and in particular

\[
\boxed{H_p(x)-\frac14H_p(x^2)>0\qquad(0<x<1).}
\tag{8}
\]

All rational denominators here are positive on that real interval. Yet
(5) says the coefficient of `x^(p+1)` in the very same series is `-5/8`.
Consequently, proving pointwise positivity on `(0,1)`, or displaying (7)
as a rational square, cannot justify coefficientwise positivity. Any such
step would need an additional valid coefficient argument, which (5) rules
out for individual prime divisors.

## 4. The complete smallest example is positive

At `m=2`, the common modulus is `O_4=3` and `D_4^odd=4/3`, so the only
divisors are one and three. Since `C_1=1-x`,

\[
H_1(x)=\frac{x^2}{2(1-x)}.
\]

The exact coefficients are

| Divisor `d` | `h_d(2)` | `h_d(4)` | `Delta_d(2)` | `Delta_d(2)/d` |
| --- | ---: | ---: | ---: | ---: |
| `1` | `1/2` | `1/2` | `3/8` | `3/8` |
| `3` | `1/2` | `-1/2` | `-5/8` | `-5/24` |

Hence

\[
A_2(1)=\frac12,\qquad A_4(1)=\frac14,\qquad
A_4(1)-\frac14A_2(1)
=\frac{3/8-5/24}{4/3}=\boxed{\frac18}.
\tag{9}
\]

These values agree with the existing table transformation, but (9) is
independently obtained here from the two explicit polynomials and their
formal inverses through degree four.

A small general cancellation lemma is also available. For any `m>=2`,
`Delta_1(m)=3/8`. Equation (4) implies `Delta_p(m)>=-5/8`; therefore the
two-divisor subblock satisfies

\[
\boxed{\frac{\Delta_1(m)+\Delta_p(m)/p}{1+1/p}
\ge\frac{3p-5}{8(p+1)}>0.}
\tag{10}
\]

At `m=1`, both defects are `1/2`, so that subblock is again positive.
The pair `p=3,m=2` attains the lower bound in (10). This is only a
two-divisor subblock lemma: a full modulus may contain many primes and
composite divisors, and its single `d=1` weight cannot be allocated in full
to every prime simultaneously.

## 5. What a successful comparison still has to prove

The exact remaining sufficient comparison is

\[
\sum_{d\mid O_{2m}}\frac{\Delta_d(m)}d\ge0\qquad(m\ge1).
\tag{11}
\]

Equations (5) and (6) show that a proof of (11), if true, must use
cancellation between distinct divisors or another representation of the
complete sum. A useful proposed decomposition would have to assign every
divisor weight exactly once and control composite-divisor contributions;
the elementary positive pair in (10) alone does not provide that
decomposition. Odd-base nonnegativity remains a separate requirement of
the sufficient dyadic criterion.

No inequality for the complete sequence beyond the already known finite
example is proved here. In particular there is no all-index sign claim,
catalogue closure, Lean verification, broad numerical search, or claim
that the sufficient quarter comparison is necessary for the desired sign.

## Reproduction and evidence

`verify_prime_obstruction.py` uses only standard-library exact rational
arithmetic. It constructs the inverses of `1-x` and `1+x+x^2` through
degree four by the formal reciprocal recurrence, checks each inverse by
convolution, extracts the two rows of (9), and checks a positive real
evaluation of the `p=3` defect at `x=1/2`. It does not assume formula (4)
as its coefficient calculator and performs no degree or prime scan.
The universal statements (4)--(8) and (10) are the ordinary proofs above,
not claims inferred from this finite certificate.

`SOURCE_SNAPSHOT.json` binds the same-repository read-only overlap check;
`EXACT_WITNESS.json` records the arithmetic output. `MANIFEST.json` binds
the local packet. Any independent review is recorded separately with its
own exact source identities.
