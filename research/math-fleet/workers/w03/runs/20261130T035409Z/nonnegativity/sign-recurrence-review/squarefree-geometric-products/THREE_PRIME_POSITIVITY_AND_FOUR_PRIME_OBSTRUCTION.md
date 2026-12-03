# Three-prime geometric positivity and a four-prime obstruction

## Results and boundaries

For a positive squarefree odd integer `d`, use the constant-one
cyclotomic normalization and define

\[
C_d(x)=\prod_{e\mid d}(1-x^e)^{\mu(d/e)},\qquad
U_d(x)=\frac{C_d(x)^{\mu(d)}}{1-x}.
\tag{1}
\]

**Theorem 1.** If `d` has at most three distinct prime factors, every
coefficient of `U_d` is a nonnegative integer. For three distinct
primes `p,q,r`, there is the explicit counting representation

\[
\boxed{
U_{pqr}(x)=
\frac{
 (\sum_{a=0}^{q-1}x^{pa})
 (\sum_{b=0}^{r-1}x^{qb})
 (\sum_{c=0}^{p-1}x^{rc})}
 {1-x^{pqr}}.}
\tag{2}
\]

**Theorem 2.** Positivity of these individual series fails with four
odd primes:

\[
\boxed{[x^{77}]U_{1155}(x)=-6,
\qquad1155=3\cdot5\cdot7\cdot11.}
\tag{3}
\]

The degree was obtained from the exact prime-adjunction identity and
the numerator support of `U_105`, not by scanning coefficients.
The displayed example establishes that three is the largest prime-count
bound guaranteeing positivity of every such individual series. It does
not assert that every four-prime series has a negative coefficient, or
that 77 is the first negative degree of this example.

The corresponding normalized weighted average over all divisors of
1155 is still positive at this same degree:

\[
\boxed{[x^{77}]\left(
 \frac1{D(1155)}\sum_{d\mid1155}\frac{U_d(x)}d\right)
=\frac{29}{128}>0,\qquad
D(L)=\prod_{p\mid L}(1+1/p).}
\tag{4}
\]

Thus (3) obstructs individual-divisor positivity, not aggregate
positivity. Neither (2) nor (4) proves a sign for the full cyclotomic
average or its quarter-dilation comparison. Section 6 gives the exact
algebraic distinction.

## 1. Source overlap and scope

The same-repository input was checked at these immutable snapshots:

- w10 `96c1569854090874e2fe296785bb217dbc508f45`, including
  [`PRIME_POWER_REDUCTION.md`](https://github.com/tharunekam/open-math-agents/blob/96c1569854090874e2fe296785bb217dbc508f45/research/math-fleet/workers/w10/runs/20261130T040152Z/prime-power-sign-reduction/PRIME_POWER_REDUCTION.md),
  blob `a8488c1f7368f445ae8786fca6dc0e11b81f21ef`, and
  [`FINITE_MODULUS_OBSTRUCTION.md`](https://github.com/tharunekam/open-math-agents/blob/96c1569854090874e2fe296785bb217dbc508f45/research/math-fleet/workers/w10/runs/20261130T040152Z/finite-modulus-obstruction/FINITE_MODULUS_OBSTRUCTION.md),
  blob `c122a7dc9869613d92bfe1e3cecd7e3921570271`.
- w07 `75fe60b44c9b73913f62e6a7142aade8dd1f9cc0`, including
  [`REPEATED_ONES_AND_CORRELATION_BARRIERS.md`](https://github.com/tharunekam/open-math-agents/blob/75fe60b44c9b73913f62e6a7142aade8dd1f9cc0/research/math-fleet/workers/w07/runs/20261130T035513Z/math/REPEATED_ONES_AND_CORRELATION_BARRIERS.md),
  blob `8f59cecca33508c9165bd4ac20875608c3406482`.
- The local same-project ordinary Euler support/lcm obstruction in
  `nonnegativity-research/LOG_MOMENT_REDUCTION.md`, Section 7.1, and
  the subsequent gcd-primitive regrouping note.

The binary cyclotomic/semigroup calculation is already used by w10.
That work proves full-average positivity for moduli with at most two
distinct primes and separately refutes unrestricted full-average
positivity at a much larger fixed modulus. Neither result is claimed
again here as new work.

The w07 repeated-one series uses the opposite Möbius exponent:
`C_d^(-mu(d))`. Its finite-prime average, its repeated-Euler-ones
interpretation, and its logarithmic-derivative obstruction are distinct
from the present `U_d`. This note does not repackage those facts or
the negative Euler support/lcm group. It studies the individual
geometric representation in (1) and one exact weighted discriminator.
There is no literature novelty assessment or general-sign claim.

## 2. The squarefree inclusion-exclusion identity

For squarefree `d` and every divisor `e`,

\[
\mu(d/e)=\mu(d)\mu(e),\qquad\mu(d)^2=1.
\]

Raising the finite product for `C_d` to the exponent `mu(d)` therefore
gives

\[
C_d(x)^{\mu(d)}=\prod_{e\mid d}(1-x^e)^{\mu(e)}.
\]

Removing its `e=1` factor proves

\[
\boxed{U_d(x)=\prod_{\substack{e\mid d\\e>1}}
 (1-x^e)^{\mu(e)}.}
\tag{5}
\]

All negative exponents mean formal inverses of constant-one series.
For the empty prime set, `d=1`, the product is empty and `U_1=1`.

## 3. Complete positive representations for at most three primes

For one prime,

\[
U_p(x)=\frac1{1-x^p}.
\]

For two distinct primes,

\[
U_{pq}(x)=\frac{1-x^{pq}}{(1-x^p)(1-x^q)}
=\frac{\sum_{a=0}^{q-1}x^{pa}}{1-x^q}.
\tag{6}
\]

Its coefficients count representations `n=pa+qb` with `0<=a<q` and
`b>=0`. Because `p,q` are coprime, there is at most one such
representation, and reducing the `p` multiplicity modulo `q` shows
that this is the indicator series of the numerical semigroup generated
by `p,q`.

For three primes, (5) is

\[
U_{pqr}(x)=
\frac{(1-x^{pq})(1-x^{pr})(1-x^{qr})}
 {(1-x^p)(1-x^q)(1-x^r)(1-x^{pqr})}.
\]

Pair the numerator at `pq` with the denominator at `p`, the numerator
at `qr` with the denominator at `q`, and the numerator at `pr` with
the denominator at `r`. Each ratio is a finite geometric sum. This
proves (2), and hence all coefficients are nonnegative integers.

More explicitly, the coefficient at degree `n` counts tuples

\[
0\le a<q,\quad0\le b<r,\quad0\le c<p,\quad h\ge0,
\qquad n=pa+qb+rc+pqrh.
\tag{7}
\]

Unlike the two-prime case, these counts can exceed one. No claim that
the three-prime series is the indicator of a numerical semigroup is
needed.

Call the finite numerator in (2) `B_(p,q,r)`. Its degree is

\[
pq+qr+pr-p-q-r
=pqr-1-(p-1)(q-1)(r-1)<pqr.
\tag{8}
\]

Each of its factors is reciprocal, so its coefficients satisfy
`[x^j]B=[x^(deg B-j)]B`. Formula (2) then also proves that the
coefficients of `U_(pqr)` are periodic with period `pqr`, starting at
degree zero, with one period consisting of `B` followed by zeros.

For a squarefree odd modulus `L` with at most three prime divisors,
every divisor has the above property. Its weighted average
`D(L)^(-1) sum_(d|L) U_d/d` is consequently coefficientwise
nonnegative too. This is an aggregate consequence confined to this
prime-count family and this particular series.

## 4. An exact four-prime obstruction without a degree search

If `D` is squarefree and `p` is prime with `p` not dividing `D`, put
`R_D=C_D^(mu(D))=(1-x)U_D`. The standard prime-extension identity
`C_(Dp)=C_D(x^p)/C_D(x)` and `mu(Dp)=-mu(D)` imply

\[
\boxed{U_{Dp}(x)=
\frac{U_D(x)}{(1-x^p)U_D(x^p)}.}
\tag{9}
\]

Take `D=105=3*5*7` and `p=11`. Since `mu(105)=-1`, equation (9)
can be written

\[
U_{1155}(x)=U_{105}(x)C_{105}(x^{11}).
\tag{10}
\]

From (2),

\[
U_{105}(x)=\frac{B(x)}{1-x^{105}},\qquad
B(x)=
(1+x^3+x^6+x^9+x^{12})
(1+x^5+x^{10}+x^{15}+x^{20}+x^{25}+x^{30})
(1+x^7+x^{14}).
\tag{11}
\]

Here `deg B=56`. Through degree 104, `U_105` equals `B`.
Therefore its coefficients at 77 and 66 vanish. Reciprocity gives
`[x^55]B=[x]B=0`. Counting the bounded triples in (11) gives

\[
[x^0]B=1,\qquad [x^{11}]B=1,\qquad [x^{22}]B=3.
\tag{12}
\]

For degree 11 the unique exponent triple is `(a,b,c)=(2,1,0)`.
For degree 22 the three triples are `(4,2,0)`, `(0,3,1)`, and `(1,1,2)`,
in the ranges `a<5,b<7,c<3`.

The Möbius product also gives

\[
C_{105}(x)=
\frac{(1-x^3)(1-x^5)(1-x^7)(1-x^{105})}
 {(1-x)(1-x^{15})(1-x^{21})(1-x^{35})}.
\]

Consequently,

\[
C_{105}(x)\equiv
1+x+x^2-x^5-x^6-2x^7\pmod{x^8}.
\tag{13}
\]

Extracting degree 77 in (10) now needs only (12), the three support
zeros, and (13):

\[
\begin{aligned}
[x^{77}]U_{1155}
&=[x^{77}]U_{105}+[x^{66}]U_{105}+[x^{55}]U_{105}\\
&\quad-[x^{22}]U_{105}-[x^{11}]U_{105}-2[x^0]U_{105}\\
&=0+0+0-3-1-2=\boxed{-6}.
\end{aligned}
\]

This proves (3) directly. It rules out interpreting every `U_d` as
a counting series with nonnegative multiplicities. The four-prime
divisor is not excluded by the degree constraints of the original
model: all of `3,5,7,11` are at most 77, so `1155` divides `O_77`.
Nevertheless `U_d` is an auxiliary series, and its negative coefficient
does not assert a negative term or total for the original `H` average.

## 5. Complete weighted cancellation at the same fixed endpoint

For clarity, the coefficient at degree 77 for each of the sixteen
divisors of 1155 is

| Divisor `d` | `[x^77]U_d` |
| --- | ---: |
| `1,3,5` | `0` for each |
| `7,11` | `1` for each |
| `15,21,33,35,55,77` | `1` for each |
| `105,165` | `0` for each |
| `231` | `2` |
| `385` | `4` |
| `1155` | `-6` |

The proper-divisor entries follow from the geometric counting
representations, while the last entry is (3). Equivalently, every
entry can be computed directly at this fixed degree from (5), as
the exact certificate does independently. Thus

\[
\sum_{d\mid1155}\frac{[x^{77}]U_d}d=\frac{522}{1155},
\qquad
D(1155)=\frac{2304}{1155}.
\]

This proves (4). The negative four-prime contribution is offset by
proper-divisor contributions with their actual weights; none is
reused. The example neither proves nor refutes coefficientwise
positivity of this averaged `U` series at other degrees or moduli.
The modulus 1155 is also smaller than the prescribed `O_77`, so (4)
is not a computation of the catalogue's degree-77 value.

## 6. Relation to the diagonalized squarefree averages

For squarefree `L`, define

\[
\overline U_L=\frac1{D(L)}\sum_{d\mid L}\frac{U_d}d,
\qquad
V_L=\frac1{D(L)}\sum_{d\mid L}\frac{C_d^{-\mu(d)}}d.
\]

The latter is the inverse-exponent mixture from the existing repeated-one
work. The two diagonalized series in the prime-extension note satisfy

\[
G_L+T_L=(1-x)\overline U_L,\qquad G_L-T_L=V_L,
\]

and hence

\[
\boxed{\mathcal H_L(x)=G_L(x)-1
=\frac{(1-x)\overline U_L(x)+V_L(x)}2-1.}
\tag{14}
\]

If `u_n=[x^n]overline U_L` and `v_n=[x^n]V_L`, then for `n>=1`,

\[
\mathcal H_L(n)=\frac{u_n-u_{n-1}+v_n}{2}.
\tag{15}
\]

Thus even nonnegativity of both sequences would require a further
balance `u_n+v_n>=u_(n-1)` to establish the `H` sign. Moreover,
`V_L` averages the individual inverses; it is not the reciprocal of
the averaged series `(1-x)overline U_L`. The separate correlation
barriers therefore remain relevant.

Already for a single odd prime, `U_p` is nonnegative while
`[x^(p+1)]H_p=-1/2`. This known individual-divisor example directly
rejects any implication from individual `U` positivity to individual
`H` positivity. No implication for the actual quarter-dilation
comparison is asserted. Formula (14) itself concerns squarefree
moduli; applying it inside the catalogue requires the existing
prime-power accounting as well.

## Verification and scope

`verify_fixed_four_prime_coefficient.py` evaluates only the predeclared
endpoint `d=1155,n=77` and its sixteen divisors. It constructs the
positive three-prime numerator, verifies its exact symmetry/support,
computes (13) from the Möbius product, and obtains `-6` by (10).
It independently obtains each target coefficient directly from (5)
and compares proper-divisor coefficients with the counting formulas.
The weighted result is exactly `29/128`.

Truncated coefficient arrays used for those operations are intermediate
arithmetic, not a search over degrees or moduli. No minimum, first
negative degree, or extended coefficient range is reported. The
universal at-most-three-prime theorem is proved by (2), rather than
inferred from the certificate. There was no Lean invocation, remote
mutation, external project source, or claim that general sign or the
quarter inequality has been proved by this work. Source and result
identities are recorded separately in this packet.
