> Readable display copy of [FULL_COEFFICIENT_106.md](FULL_COEFFICIENT_106.md). The frozen reviewed source and its hash are preserved. The body replaces exactly two carriage-return-plus-`m` sequences with literal TeX `\rm`; this provenance banner is additional. `DISPLAY_COPY.json` records both byte identities.

# The full coefficient at the known fourth-order stress case 106

## Exact outcome

The complete normalized catalogue coefficient at index 106 is

\[
\boxed{
e_{106}=\frac{28769568774539206967}{788792245221685985280}>0.}
\tag{1}
\]

This uses every prime at most 106 and all prime powers in the prescribed
modulus. It is compatible with the previously proved negative complete
fourth-order component `Q_(4,106)`: the sum of all the other even orders
is positive and larger in magnitude. The actual quarter defect from the
required base index 53 is positive as well:

\[
\boxed{
A_{106}-\frac14A_{53}
=\frac{96355459405732115443}{3943961226108429926400}>0.}
\tag{2}
\]

This is one predetermined structural stress case and its necessary
degree-53 base. It is not a new interval of verified degrees or a general
sign theorem. No fourth-order partition enumeration was repeated; the
existing exact certificate and independent review are hash-bound inputs.
The frozen degree-77 packet remains unchanged.

## 1. Normalization and complete moduli

For `n>=2`, write

\[
\Pi_n=\prod_{p\le n}p,\quad M_n=n\Pi_n,\quad
D_n=\prod_{p\le n}(1+1/p),
\]

\[
C_d(x)=\prod_{a\mid d}(1-x^a)^{\mu(d/a)},\qquad
H_d(x)=\frac{C_d(x)+C_d(x)^{-1}}2-1.
\]

As in the already established coefficient bridge,

\[
e_n=\frac1{D_n}\sum_{d\mid M_n}\frac{[x^n]H_d(x)}d,
\qquad
b(n,q)=n\prod_{p\le n}(p+1)e_n
\tag{3}
\]

for every prime `q>n`. The exceptional normalization `C_1=1-x`
does not affect the degree-`n` catalogue coefficient for `n>=2`.
Subtracting one in `H_d` likewise affects only the constant term.

At index 106 the complete prime list is

\[
2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,
71,73,79,83,89,97,101,103.
\]

Thus `M_106` has exponent two at both 2 and 53 and exponent one at
every other listed prime. In particular, it is not a squarefree modulus.
The exact normalizers and scales are

| Quantity | Exact value |
| --- | --- |
| `M_106` | `2542391294066074186306891293701379389998260` |
| `D_106` | `11127650247945144324398776320000/2155833692439375586827486305647` |
| `prod_(p<=106)(p+1)` | `123801167235014219383860918985791897600000` |
| `106*prod_(p<=106)(p+1)` | `13122923726911507254689257412493941145600000` |

For the base index, `M_53=1727225399291072370690`, and
`53*prod_(p<=53)(p+1)=7743069741762006220800`.
The certificate also records both primorials and both odd-prime
normalizers explicitly.

## 2. Squarefree calculation with every relevant prime retained

Let `h_n` be the same normalized average as in (3), but over the
squarefree divisors of `Pi_n`. For squarefree `d`, put

\[
R_d=C_d^{\mu(d)},\qquad F_d=R_d^{-1}.
\]

Then `H_d=(R_d+F_d)/2-1`. The frozen degree-complete factorization
conditions on a selected product `b` of the small primes, and averages
the remaining primes through the exact factors

\[
\begin{aligned}
\mathbb E[R_D]&\equiv
\sum_b\frac{R_b(x)}{bD_S}
\prod_{p\in T}\frac{p+F_b(x^p)}{p+1},\\
\mathbb E[F_D]&\equiv
\sum_b\frac{F_b(x)}{bD_S}
\prod_{p\in T}\frac{p+R_b(x^p)}{p+1}
\pmod{x^{n+1}}.
\end{aligned}
\tag{4}
\]

Here every two distinct primes in `T` have product greater than `n`.
There is no deletion of large-prime factors from the average. The proof
and conditional variant of (4) are in the separately frozen
[degree-complete U/V packet](../diagonal-uv-balance/DEGREE_COMPLETE_UV_BALANCE.md).

The exact coefficient calculations give

\[
h_{106}=\frac{4493275300551819623}{74414362756762828800},
\qquad
h_{53}=\frac{1753484317}{36404121600}.
\tag{5}
\]

At 106, small-prime thresholds 10 and 13 give the same result, using
respectively 16 and 64 cores. At 53, thresholds 7 and 11 agree, using
16 and 32 cores. These are cross-checks of the same two required
coefficients, not a search over coefficient degrees.

## 3. Every prime-power correction at 106

Use `h_m[A]` for the complete squarefree mean conditional on including
the primes in `A`. A forced prime greater than `m` does not change
that coefficient, but its probability factor must still be retained.
The exact simultaneous prime-power accounting from the U/V packet is

\[
e_n=\sum_{a\mid n}
\frac{h_{n/a}[\{p:p\mid a\}]}
{a\prod_{p\mid a}(p+1)}.
\tag{6}
\]

It follows by writing `d=a*r`, where `r=rad(d)`, using
`C_d(x)=C_r(x^a)`, and retaining `a|n` and `rad(a)|r`.

At prime index 53 the only extra dilation is 53, and its degree-one
coefficient is zero. Therefore

\[
\boxed{e_{53}=h_{53}=\frac{1753484317}{36404121600}>0.}
\tag{7}
\]

At index 106, (6) has exactly four terms:

| Dilation `a` | Lower degree | Forced primes | Conditional mean | Contribution |
| ---: | ---: | --- | --- | --- |
| 1 | 106 | none | `h_106` | `h_106` |
| 2 | 53 | 2 | `-3*e_53` | `-e_53/2` |
| 53 | 2 | 53 | `1/2` | `1/5724` |
| 106 | 1 | 2, 53 | `0` | `0` |

For the second row, `C_(2d)(x)=C_d(-x)` for odd `d`. At odd degree
53, conditioning on including 2 therefore gives the negative of the
mean excluding 2. The unconditional prime-2 probabilities are `2/3`
and `1/3`, so the forced mean is `-3*h_53=-3*e_53`.
For the third row, prime 53 exceeds degree two and is inert for the
conditional coefficient; the complete degree-two squarefree mean is
`1/2`. Its prefactor is still `1/(53*54)`.

These facts are checked directly by the conditional version of (4),
without imposing their signs as assumptions. Summing the four rows gives

\[
\boxed{e_{106}=h_{106}-\frac12e_{53}+\frac1{5724}.}
\tag{8}
\]

The correction itself is negative:

\[
e_{106}-h_{106}
=-\frac{92260518401}{3858836889600}<0.
\tag{9}
\]

Substitution of (5) and (7) into (8) gives the positive full value in
(1). Multiplying by the exact positive scale in (3) yields the integer
catalogue value

\[
\boxed{b(106,q)=478631552188126630534789579763708067840000}
\]

for every prime `q>106`. For the necessary base case,
`b(53,q)=372961927410354487296` for every prime `q>53`.
These are exact ordinary-arithmetic evaluations of this pair of
indices, not new native compiler receipts.

## 4. The actual odd-modulus quarter defect

Use the same definitions as the frozen full 2-adic transfer:

\[
O_n=\operatorname{oddpart}(n)\prod_{3\le p\le n}p,\qquad
D_n^{\rm odd}=\prod_{3\le p\le n}(1+1/p),
\]

\[
A_n=\frac1{D_n^{\rm odd}}
\sum_{d\mid O_n}\frac{[x^n]H_d(x)}d.
\tag{10}
\]

At odd degree 53, the squarefree odd-prime mean is `3*h_53`; the
additional power of 53 has a zero degree-one contribution. Hence
`A_53=3*e_53`.
At even degree 106, averaging over the presence or absence of prime 2
does not change the squarefree mean. The odd modulus still contains the
additional power of 53, contributing `1/5724`. Thus

\[
\begin{aligned}
A_{53}&=\frac{1753484317}{12134707200},\\
A_{106}&=h_{106}+\frac1{5724}
=\frac{238832612806623873619}{3943961226108429926400}.
\end{aligned}
\tag{11}
\]

The verifier separately computes the odd squarefree means with prime 2
removed from the product and from the normalizer, checking both parity
conversions before adding these power terms. In particular, (11) is not
an average over `O_53` mistakenly reused for degree 106.

Equations (8) and (11) give

\[
A_{106}-\frac14A_{53}
=e_{106}-\frac14e_{53}
=\frac{96355459405732115443}{3943961226108429926400}>0.
\tag{12}
\]

This verifies the actual quarter inequality for the step `53 -> 106`.
Equivalently, the full dyadic transfer reads

\[
e_{106}=\frac14e_{53}
 +\left(A_{106}-\frac14A_{53}\right),
\]

with both terms on the right positive here. Nothing in this calculation
asserts the quarter inequality for other indices.

## 5. Exact reconciliation with the negative fourth-order component

The frozen logarithmic reduction uses this same normalized `e_n` and
has the exact finite decomposition

\[
e_n=\sum_{\substack{2\le r\le n\\r\ {\rm even}}}Q_{r,n},
\qquad
Q_{r,n}=\frac1{D_n}\sum_{d\mid M_n}
\frac{[x^n](\log C_d(x))^r}{r!d}.
\tag{13}
\]

There is no further `D_n`, `r!`, or catalogue scaling to apply when
subtracting the existing fourth-order value from (1).

Write

\[
K=362323737671952045531017870469653322530394732933561028386350544445361995776000000.
\]

The existing w10 certificate, independently reproduced previously by
the root reviewer over all 8,505 four-part partitions, gives

\[
Q_{4,106}=
-\frac{795980688003721797219361125442100656127118237094876034660696202765136692072899}{K}<0.
\tag{14}
\]

The exact complete cross-order remainder is now

\[
\boxed{
\sum_{\substack{2\le r\le106\\r\ {\rm even},\ r\ne4}}Q_{r,106}
=e_{106}-Q_{4,106}
=\frac{14010991044338733581047514635092270216103773155982985651728355917627702253629149}{K}>0.}
\tag{15}
\]

It exceeds `-Q_(4,106)` by the positive full value (1). This establishes
the required total compensation at the known negative-order example.
It does not infer positivity of any individual component among the
remaining orders, and it does not weaken the existing counterexample to
componentwise fourth-order positivity.

## Verification, inputs, and limits

The executable `verify_full_coefficient_106.py` binds and reuses the
unchanged integer-polynomial engine from the degree-77 packet, SHA256
`1ab5362bf3728cd244adb8973562b6b17a8b0e5e671bf612480477f7ce5f39a5`.
It checks two core thresholds for each required index, evaluates all four
dilation terms at 106, directly averages over the odd prime sets, and
checks the integer catalogue scalings. Only the needed lower-degree
one and two boundary values occur besides indices 53 and 106.

The already published fourth-order inputs are:

- w10's [COUNTEREXAMPLE_106.json](https://github.com/tharunekam/open-math-agents/blob/4b975a949271ed3f354c75fb25891e224b587d54/research/math-fleet/workers/w10/runs/20261130T040152Z/fourth-order-counterexample/COUNTEREXAMPLE_106.json),
  saved in the existing research packet as
  `w10-counterexample-106-input.json`, SHA256
  `c0027a6f8c40b34f2b08e53e91c0f8d25786bf46206b7e29f4764059ba2fafe9`.
- The existing root review
  `independent_review/COMPLETE_FOURTH_106_REVIEW.json`, SHA256
  `8368b7b62e074f096ab9a4673e7f3e8abd6e04c13852f255c1c32f9be05fd349`.
  The new script requires its exact fourth-order fraction to match the
  w10 input before subtracting it.
- `LOG_MOMENT_REDUCTION.md`, Sections 1 and 2, for (3) and (13), and the
  existing `TWO_ADIC_TRANSFER.md`, SHA256
  `da9f1869feee60abe3aa4a22857693c4e90f299932d7cbc3c6e63552f06ab624`,
  for the odd-average definitions and transfer interpretation.

The saved result is `FULL_COEFFICIENT_106_RESULT.json`. All new files
and exact input identities are recorded in `MANIFEST.json` for a
separate independent review. These computations do not rerun the known
fourth-order enumeration, use floating-point arithmetic to determine a
sign, inspect another project, mutate GitHub, or invoke Lean. General
nonnegativity has not been proved by this work.
