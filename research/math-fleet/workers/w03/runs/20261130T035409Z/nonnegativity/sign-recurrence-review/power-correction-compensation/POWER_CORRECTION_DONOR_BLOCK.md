# A disjoint actual donor block for one prime-power loss

## 1. Result and scope

Let `p<q<2p` be odd primes, `n=pq`, and `r=q-p`. The exact
prime-power formula isolates the loss `-W_(q-p+1)/(p+1)^2`.
The complete marker `W` can have signed components. This note does not
assume a sign for that sum. It pays its component with exactly
`r=q-p` logarithmic parts:

\[
W_{r,r+1}=\frac1{6(r-2)!}>0.
\tag{1}
\]

**Designated-component compensation theorem.** For every balanced odd
prime pair with `p>=2049`, a specified subset of squarefree partition
contributions at the actual degree `pq` has total strictly greater than

\[
L_{p,r}:=\frac{W_{r,r+1}}{(p+1)^2}.
\tag{2}
\]

If `r=2`, the subset is the squarefree contribution of the one
partition `(p^2,2p)`, and the payment holds for every such pair without
a threshold. If `r>=4`, the subset is the squarefree contribution of

\[
\lambda=(p^2,2p,p^{r-2})
\]

together with the 1024 distinct refinement partitions

\[
\rho_a=(pa,p(p-a),a,p-a,2p,p^{r-3}),\qquad1\le a\le1024.
\tag{3}
\]

In a partition, `p^(r-2)` means `r-2` copies of the part `p`, while
the part `p^2` is the integer square. Each refinement has length `r+2`
and total `pq`.

The refinements have gcd one, so their actual full contributions equal
their squarefree contributions and are strictly positive. After applying
the actual negative power correction to the original partition, the
original-plus-refinements block is also strictly positive. These are
two distinct balances: the reservoir comparison uses the **squarefree**
original contribution, while the second conclusion uses its corrected
actual contribution.

None of these partitions has a prime part above `n/2`, so this block
does not reuse the donors in the separate upper-half-prime compensation
theorem. The threshold follows from one predeclared positive arithmetic
sum, not a scan of catalogue coefficients. At the already studied index
`77=7*11`, all three available refinements also pay the designated loss.

This is a positive block theorem and a payment of one specified marked
component. It does not pay the complete `W_(r+1)` loss, assert a sign
for the remaining partitions, or prove the full coefficient nonnegative
for all these semiprimes. General nonnegativity has not been proved by
this work.

## 2. Exact balanced-semiprime normalization

Retain the degree-complete definitions

\[
\Pi_n=\prod_{\ell\le n}\ell,\quad M_n=n\Pi_n,\quad
D_n=\prod_{\ell\le n}(1+1/\ell),
\]

\[
C_d(x)=\prod_{j\mid d}(1-x^j)^{\mu(d/j)},\quad
H_d=(C_d+C_d^{-1})/2-1,\quad
e_n=\frac1{D_n}\sum_{d\mid M_n}\frac{[x^n]H_d}{d}.
\]

Write `h_m[A]` for the complete squarefree mean at degree `m`
conditional on including the primes in `A`, and `h_m=h_m[empty]`.
The previously proved simultaneous accounting is

\[
e_n=\sum_{a\mid n}
\frac{h_{n/a}[\{\ell:\ell\mid a\}]}
{a\prod_{\ell\mid a}(\ell+1)}.
\tag{4}
\]

For a prime index, `e_p=h_p`. The full marked-one identity is
`t_k=-W_(k+1)`, where `t_k` is the stabilized squarefree mean of
`(C_d^mu(d)-C_d^(-mu(d)))/2`. For `p<q<2p`, the forced-prime
recurrence therefore gives

\[
h_q[\{p\}]=e_q-\frac p{p+1}W_{q-p+1}.
\]

Forcing `q` at degree `p` is inert, and the degree-one term is zero.
Applying (4) to the four divisors of `pq` proves

\[
\boxed{e_{pq}=h_{pq}+
\frac{e_q}{p(p+1)}+\frac{e_p}{q(q+1)}-
\frac{W_{q-p+1}}{(p+1)^2}.}
\tag{5}
\]

Every required prime is retained. The complete marker includes prime
two; there is no further factor `1/3` in (5). Neither `e_p,e_q` nor
the complete `W` is assumed positive.

For `r=q-p`, the only partition of `r+1` with `r` parts is
`(2,1^(r-1))`. Its normalized moment is `1/3`: its single even
part gives the prime-two factor `(2-1)/3`, and every other local
factor is one. Its one-count marker and cycle denominator give

\[
W_{r,r+1}=\frac{r-1}{2(r-1)!}\frac13=\frac1{6(r-2)!},
\]

proving (1). The other even lengths in `W_(r+1)` are not included.

## 3. A precise actual-family failure of the direct donor

Assume `r>=4`. Then `p>=7` and `4<=r<=p-1`. For an even-length
partition `eta`, let its actual contribution be

\[
w_n(\eta)=\frac{\mathcal M_n(\eta)}{z_\eta},\qquad
\mathcal M_n(\eta)=\frac1{D_n}\sum_{d\mid M_n}
\frac1d\prod_{k\in\eta}c_d(k),
\]

where `c_d(k)` is the Ramanujan sum and
`z_eta=prod k^(m_k) m_k!`. A superscript `sf` restricts the same
average to squarefree divisors, with the same prime normalizer.

For `lambda=(p^2,2p,p^(r-2))`, only primes 2 and `p` affect the
normalized moment. Its local factor at 2 is `1/3`. At `p`, the
squarefree factor is `[p+(p-1)^r]/(p+1)`. The additional `p^2`
branch contributes `-(p-1)p^(r-1)/(p+1)` to that local factor:
`c_(p^2)(p^2)=p(p-1)` and `c_(p^2)(p)=c_(p^2)(2p)=-p`, with
the weight `1/p^2` and denominator `1+1/p` retained. The `q^2`
branch vanishes because the parts are not all divisible by `q`.
All other required primes normalize to one.

Put `S=p+(p-1)^r`. Since `z_lambda=2p^(r+1)(r-2)!`,

\[
s_{p,r}:=w^{\rm sf}_{pq}(\lambda)
=\frac{S}{6(p+1)p^{r+1}(r-2)!}>0,
\tag{6}
\]

\[
\boxed{w_{pq}(\lambda)=
\frac{S-(p-1)p^{r-1}}
{6(p+1)p^{r+1}(r-2)!}<0.}
\tag{7}
\]

For the strict sign, the numerator is
`p-(p-1)(p^(r-1)-(p-1)^(r-1))`. The difference in parentheses
is at least `3(p-1)^2` for `r>=4`, and `3(p-1)^3>p`.
Thus the same squarefree partition alone is an insufficient donor in
this actual family.

Its exact power correction is

\[
w_{pq}(\lambda)-s_{p,r}
=-\left(1-\frac1{p^2}\right)L_{p,r}.
\tag{8}
\]

The difference `L_(p,r)/p^2` is the matching positive contribution
from the `(p,2,1^(r-2))` term of `e_q/[p(p+1)]` in (5).
Our refined theorem pays the larger amount `L_(p,r)` itself, without
borrowing this positive term.

There are infinitely many eligible pairs for the direct-donor failure:
consecutive primes satisfy `q<2p` by Bertrand's theorem, and their
gaps cannot eventually all equal two, since three successive odd
numbers separated by two include a multiple of three. No fixed
prime-gap conjecture is used.

## 4. Positive refinements and exact multiplicities

Take `rho_a` in (3) for `1<=a<p/2`. It replaces `p^2` and one
`p` by `pa,p(p-a),a,p-a`, preserving the total and increasing the
even length by two. Since `gcd(a,p-a)=1`, each odd prime other than
`p` dividing `a(p-a)` occurs in exactly two new parts. Exactly two
of the four new parts are even; together with the retained `2p`,
the prime-two incidence count is three, and its factor stays `1/3`.
Exactly `r` parts are divisible by `p`, an even count, so its factor
is again `S/(p+1)`.

The retained copies of `p` and the coprime small parts make the total
gcd one. Thus every nonsquarefree divisor product vanishes. In
particular, these donors have no further power correction.

Define

\[
K(m)=\prod_{\substack{\ell\mid m\\\ell\ {m odd\ prime}}}
\frac{\ell^2-\ell+1}{\ell+1}\ge1.
\tag{9}
\]

The full moment of `rho_a` is `S*K(a(p-a))/[3(p+1)]`. Its
denominator is

\[
z_{\rho_a}=2p^r a^2(p-a)^2(r-3)!c_a,
\qquad c_a=\begin{cases}
r-2,&a=1,\\2,&a=2,\\1,&a\ge3.
\end{cases}
\tag{10}
\]

For `a=1`, the new `pa` merges with the retained copies of `p`;
for `a=2`, it duplicates the retained `2p`. These are the only
coincidences for `p>=7` and `a<p/2`. Consequently

\[
\boxed{\frac{w_{pq}(\rho_a)}{s_{p,r}}
=\frac{p(r-2)K(a(p-a))}{a^2(p-a)^2c_a}>0.}
\tag{11}
\]

The largest part of `rho_a` is `p(p-a)>p^2/2`, which determines
`a`. All allowed donors are distinct, and none has the part `p^2`.
The balanced semiprime factorization determines `p,q` uniquely at
this target index, so the claimed block does not reuse a recipient.
Allocating these donors to other negative source partitions is not
asserted and would require a new disjointness proof.

All parts of this block that can exceed `n/2` are composite. The
possibly prime parts `a,p-a,p` are at most `p<n/2`. Thus the block
is disjoint from all upper-half-prime-part donor blocks and belongs
to the remainder of the existing actual-cutoff compensation theorem.

## 5. Uniform payment from one positive arithmetic constant

Fix `A>=3` and suppose `p>=2A+1`. Let `D_A(p,r)` be the total
ratio in (11) for `1<=a<=A`. Coprimality gives
`K(a(p-a))=K(a)K(p-a)>=K(a)`. The first ratio exceeds `1/p`,
the second exceeds `(r-2)/(8p)`, and each `a>=3` ratio exceeds
`(r-2)K(a)/(p*a^2)`. Therefore

\[
\boxed{D_A(p,r)>
\frac{1+(r-2)T_A}{p},\qquad
T_A=\frac18+\sum_{a=3}^{A}\frac{K(a)}{a^2}.}
\tag{12}
\]

For the single predeclared `A=1024`, exact arithmetic gives

\[
\boxed{T_{1024}\ge\frac{2773519}{1000000}>2.}
\tag{13}
\]

Direct prime factorization evaluates (9). A second implementation
uses the divisor-convolution identity `K(m)=sum_(d|m)c(d)`, where
`c(1)=1`, `c(d)=prod_(ell|d)ell(ell-2)/(ell+1)` for odd squarefree
`d`, and `c(d)=0` otherwise. Every value agrees. Rounding each of
the 1022 positive terms downward to a multiple of `10^(-6)` gives
the integer total `2648519`; adding the exact `1/8` proves (13).
This is an exact lower-bound certificate. No smaller cutoff was
searched or required, and no catalogue coefficients enter this sum.

The loss-to-source ratio satisfies

\[
\frac{L_{p,r}}{s_{p,r}}-1
=\frac{p^{r+1}}{(p+1)(p+(p-1)^r)}-1
<\left(1+\frac1{p^2-1}\right)
\left(\frac p{p-1}\right)^{r-1}-1.
\tag{14}
\]

For `p>=23` and `4<=r<=p-1`, the last expression is less than
`(2r-3)/p`. Subtract that affine bound. The resulting function of
real `r` is convex, so its two endpoint bounds suffice.

At `r=4`, set `x=1/(p-1)<=1/6`. We have `(1+x)^3-1<=4x`
and `(1+x)^3<2`, hence

\[
\left(1+\frac1{p^2-1}\right)
\left(\frac p{p-1}\right)^3-1
<\frac4{p-1}+\frac2{p^2-1}<\frac5p.
\]

The final inequality is `p^2-6p-5>0`, valid for `p>=7`.
At `r=p-1`, `(1+1/(p-1))^(p-2)<e<11/4` gives

\[
\left(1+\frac1{p^2-1}\right)
\left(\frac p{p-1}\right)^{p-2}-1
<\frac74+\frac{11}{4(p^2-1)}<2-\frac5p.
\]

The last inequality follows from `1-20/p-11/(p^2-1)>0`.
At `p=23` this expression is `121/1104`, and it increases
thereafter. The elementary exponential-series estimate
`e<8/3+5/96=87/32<11/4` supplies the stated bound on `e`.

Convexity proves the estimate throughout the interval. For `p>=2049`,
equations (12)--(14) now imply

\[
D_{1024}(p,r)>\frac{2r-3}{p}>
\frac{L_{p,r}}{s_{p,r}}-1.
\]

Multiplying by the positive `s_(p,r)` yields the claimed reservoir:

\[
\boxed{s_{p,r}+\sum_{a=1}^{1024}w_{pq}(\rho_a)>L_{p,r}.}
\tag{15}
\]

By (8), the actual original-plus-refinements block is consequently
positive as well. This is an effective infinite-family block theorem
without evaluating any complete coefficient in that family.

### The gap-two boundary

For `r=2`, no refinements are defined or needed. Here
`S=p^2-p+1` and `(p+1)S=p^3+1`, so

\[
\boxed{s_{p,2}-L_{p,2}=\frac1{6p^3(p+1)^2}>0.}
\tag{16}
\]

This compares the **squarefree** source to the loss. Its actual
corrected contribution is instead `1/[6p^3(p+1)]>0`, and is not
asserted to exceed that loss. Equation (16) holds for every balanced
twin-prime pair. Together with (15), it proves the designated-component
payment for every balanced odd pair whose smaller prime is at least
2049.

## 6. Exact block at the already studied degree 77

At `p=7,q=11,r=4`, the source has squarefree weight `1303/1613472`,
actual weight `-755/1613472`, and power correction `-1/784`.

| `a` | Actual refinement partition | Ratio to squarefree source |
| ---: | --- | ---: |
| 1 | `(42,14,7,7,6,1)` | `49/144` |
| 2 | `(35,14,14,7,5,2)` | `49/200` |
| 3 | `(28,21,14,7,4,3)` | `49/288` |

The ratios sum to `1813/2400`. Since `W_(4,5)=1/12`, the
designated loss is `L_(7,4)=1/768`, and exact summation gives

\[
\boxed{s_{7,4}+\sum_{a=1}^3w_{77}(\rho_a)-\frac1{768}
=\frac{447439}{3872332800}>0,}
\tag{17}
\]

\[
\boxed{w_{77}(\lambda)+\sum_{a=1}^3w_{77}(\rho_a)
=\frac{550339}{3872332800}>0.}
\tag{18}
\]

The checker obtains these weights from the literal Ramanujan divisor
sum, separately from formulas (6) and (11). Their combined part support
uses only primes `2,3,5,7`. The relevant full modulus for these
partition moments is therefore `2*3*5*7^2=1470`, with the same
prime-support normalizer as the squarefree modulus 210. Every other
prime required by the degree-77 cutoff normalizes to one; the extra
`11^2` branch vanishes per partition. This is an exact reduction of
these four moments, not a replacement of the complete degree-77
average by a small modulus. No full coefficient was recomputed.

## 7. An infinite actual family of negative dilation summands

The frozen degree-complete calculation gave `h_11[{7}]=-1/12`.
For every integer `k>=1`, let `n=11*7^k` and `a=7^k`. Formula
(4) then contains the exact dilation summand

\[
\boxed{\frac{h_{11}[\{7\}]}{7^k(7+1)}
=-\frac1{96\cdot7^k}<0.}
\tag{19}
\]

All required primes up to the full degree remain present; nonforced
primes above 11 are inert for this lower coefficient. The restriction
`k>=1` is essential: `k=0` gives `a=1`, which does not force 7.
This is one whole dilation summand, not one divisor coefficient, the
total correction, or a sign claim for `e_(11*7^k)`.

## 8. Remaining obligation, sources, and verification

The allocation pays one positive component `W_(r,r+1)` of (5).
The other components of `W_(r+1)` are still signed and unallocated.
Other partitions and the remaining terms of (5) are uncontrolled in
general. Extending the construction would require new weight estimates
and an allocation preventing donor reuse. The threshold 2049 is
sufficient and is not claimed optimal.

The normalization, conditional recurrence, degree-77 conditional value,
and simultaneous power formula come from the frozen
[degree-complete U/V packet](../diagonal-uv-balance/DEGREE_COMPLETE_UV_BALANCE.md),
SHA256 `f52e2a987780a6591b6759ce200ff6ea6fe5f94e779b1391c855f6296f1da727`.
The complete marker identity is from the revised
[marked-one packet](../marked-one-bridge-reviewed/MARKED_ONE_BRIDGE.md),
SHA256 `32213c4e5268f90a47df09530f72c9ee91d2c7259b0c75fc04a6f7e2b0f1ac7c`.
The nonoverlap statement uses `ACTUAL_CUTOFF_COMPENSATION.md`, SHA256
`1461be3667626b6bde4ce2f35264d6e588fc73899e9f3901ead0228bac044474`.
These same-repository inputs are published in the actual-cutoff
checkpoint at commit `b08702192719d7539f333f5aa3bb0af4f3ea2413`.

The donor construction and ratios were derived in this continuation.
Root checked the original loss and multiplicities and supplied the
negative-dilation corollary. The math agent checked the partition
formulas, suggested the positive-constant approach, and supplied the
gap-two boundary. Those contributions are part of the derivation,
not independent final approval; a separate noncontributor review is
requested.

`verify_power_donor_block.py` computes the one predeclared positive
constant at `A=1024`, cross-checks it by divisor convolution, and
checks only the four displayed degree-77 partitions by finite
Ramanujan sums. Its result is `POWER_DONOR_RESULT.json`.
`MANIFEST.json` binds all files and exact inputs. No broader coefficient
scan, adaptive cutoff search, external project access, remote write,
Lean invocation, complete sign proof, or novelty claim is made.
