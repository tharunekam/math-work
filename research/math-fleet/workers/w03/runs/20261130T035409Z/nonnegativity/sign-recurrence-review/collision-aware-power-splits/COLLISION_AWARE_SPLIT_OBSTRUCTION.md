# Exact collision rule and a complete paired-split obstruction

## Result and scope

At the balanced prime pair `p=7,q=13`, take the positive marked
partition `mu=(1,1,2,3)` of `q-p+1=7`. Its actual lifted partition
is `(49,21,14,7)` of 91. Allow **every** paired split obtained by
choosing a part `b` of `mu` after removing one one, and every unordered
split `p=a+(p-a)`. There are exactly nine distinct donor partitions.

Even the best subset of these donors fails to make the actual source
block nonnegative. The exact maximum is

\[
\boxed{-\frac{75989}{11616998400}<0.}
\tag{1}
\]

This rules out a uniform source-by-source payment theorem using only
this paired-split family at every balanced pair. It does not contradict
the frozen fixed-excess theorem, which has a large explicit threshold.
It is not a negative value of the full coefficient `e_91`, a complete
cycle-order sum, or the complete marked-loss reservoir. Allocation
between different sources or a different refinement operation remains
possible. No further target search is used.

## 1. A collision-aware rule for the complete finite family

Use the degree-complete moments and weights from the frozen
[fixed-excess allocation](../fixed-excess-power-allocation/FIXED_EXCESS_POWER_ALLOCATION.md).
For balanced odd primes `p<q<2p`, let `mu` have even length `s`,
degree `N=q-p+1`, and at least one one. Put `nu=mu-{1}`. Its source
is

\[
\lambda_\mu=(p^2,p\nu).
\]

For **any distinct part value** `b` of `nu` and
`1<=a< p/2`, define

\[
\rho_{\mu,b,a}
=(pa,p(p-a),ba,b(p-a),p(\nu\setminus\{b\})).
\tag{2}
\]

The upper-half restriction removes only the duplication between `a`
and `p-a`. Repeated occurrences of the same `b` do not define extra
unlabelled donors. They are already reflected in the multiplicity
factor below.

Let `eta=nu-{b}`, `m=m_b(nu)`, `h_a=m_a(eta)`, and
`h_(p-a)=m_(p-a)(eta)`. Exact factorial accounting gives

\[
\boxed{
\frac{z_{\lambda_\mu}}{z_{\rho_{\mu,b,a}}}
=\frac{pm}
 {b\,a^2(p-a)^2(h_a+1)(h_{p-a}+1)}.}
\tag{3}
\]

The two new `p` multiples are distinct; their only possible collisions
are with the corresponding retained `p` multiples. The two new
non-`p` parts are distinct and cannot collide with any `p` multiple.
These are all factorial corrections. In fact the two collision counts
cannot both be positive, since that would require
`sum(eta)>=a+(p-a)=p`, whereas `sum(eta)=q-p-b<p`.

Injective recovery does **not** require the collision counts to vanish.
In a donor, the two parts not divisible by `p` have gcd `b`; dividing
them by `b` gives `a,p-a`. Remove those two parts and one occurrence
each of `pa,p(p-a)`, divide the remainder by `p`, and restore `1,b`.
This recovers `mu,b,a` uniquely even when the removed values had other
copies. Thus (2) is injective across all sources, choices of `b`, and
canonical split parameters. The donor gcd is one, so its full and
squarefree moments agree.

### Exact sign criterion

Write

\[
J_\ell(j)=\frac{\ell+(-1)^j(\ell-1)^j}{\ell+1},
\qquad j_\ell=\#\{x\in\mu:\ell\mid x\}.
\]

The factor at two is unchanged: its incidence increases by two.
Prime `p` still has exactly `s` divisible parts, so its squarefree
factor is unchanged as well. At an odd prime `ell!=p`, put
`epsilon_ell=1_(ell|a(p-a))`. Since `gcd(a,p-a)=1`, the new count is

\[
j'_\ell=\begin{cases}
j_\ell+2\epsilon_\ell,&\ell\nmid b,\\
j_\ell+1+\epsilon_\ell,&\ell\mid b.
\end{cases}
\tag{4}
\]

No `J_ell(j)` vanishes. For an odd prime it is negative exactly when
`j` is odd and at least three. Therefore the sign of the donor moment
relative to the original moment is `(-1)^f`, where `f` is the number
of primes in the following disjoint union:

\[
\{\ell\text{ odd}:j_\ell=1,\ \ell\mid a(p-a)\}
\ \cup\
\{\ell\text{ odd}:\ell\mid b,\ j_\ell\ge2,
\ \ell\nmid a(p-a)\}.
\tag{5}
\]

This allows an even number of local sign reversals. The fixed-excess
CRT rule is a sufficient way to make this union empty; it is not a
necessary condition for positivity. The finite obstruction below uses
the exact criterion and includes every positive donor, so it is not
caused by excluding a favorable residue class.

## 2. The one predetermined actual source

Take `p=7,q=13,N=7,mu=(1,1,2,3)`. At two and three the original
moment factors are respectively `1/3` and `1/4`; all other factors
are one. Hence

\[
\mathcal M_7(\mu)=\frac1{12},\quad
z_\nu=6,\quad \beta_\mu=\frac1{72},\quad
L_\mu=\frac{\beta_\mu}{(p+1)^2}=\frac1{4608}.
\]

The lifted source is `(7,14,21,49)`, with denominator `z=100842`.
Its squarefree and actual moments are `1303/96` and `-755/96`, giving

\[
s_\mu=\frac{1303}{9680832},\qquad
w_{91}(\lambda_\mu)=-\frac{755}{9680832}.
\tag{6}
\]

The actual moment uses the full modulus `91*Pi_91`, including the
`7^2` and `13^2` branches. The former changes the source; the latter
vanishes. Every donor has gcd one, so its nonsquarefree branches
vanish. All primes through 91 remain in the normalization. For these
partitions the unused primes have local factor one; they are not
dropped from the definition.

## 3. Exhausting all nine donors, with collisions retained

The distinct part values of `nu=(1,2,3)` are `b=1,2,3`; the only
canonical parameters are `a=1,2,3`. The following table gives the
complete family and each exact contribution divided by `s_mu`.

| `b` | `a` | Donor partition, in increasing order | Weight / `s_mu` |
|---:|---:|---|---:|
| 1 | 1 | `(1,6,7,14,21,42)` | `-35/36` |
| 1 | 2 | `(2,5,14,14,21,35)` | `49/400` |
| 1 | 3 | `(3,4,14,21,21,28)` | `-35/288` |
| 2 | 1 | `(2,7,7,12,21,42)` | `-35/144` |
| 2 | 2 | `(4,7,10,14,21,35)` | `49/400` |
| 2 | 3 | `(6,7,8,21,21,28)` | `-35/576` |
| 3 | 1 | `(3,7,7,14,18,42)` | `-35/216` |
| 3 | 2 | `(6,7,14,14,15,35)` | `343/1200` |
| 3 | 3 | `(7,9,12,14,21,28)` | `-35/432` |

Only `a=2` gives positive contributions. At prime three the old count
is one. For `a=1,3`, three divides `a(7-a)`, so (4) changes this
count to three for every `b`, and the moment becomes negative. For
`a=2`, the count stays one when `b=1,2` and becomes two when `b=3`.
Other odd-prime changes preserve positivity in these three cases.

For the positive donors, the denominator ratios (3) are respectively
`7/200,7/200,7/600`. The moment ratios are `7/2,7/2,49/2`.
The repeated 14 in the first and third positive donor supplies a
factor of two in (3); omitting it would change the conclusion.

All nine listed partitions are distinct. The companion check also
recovers each exact `(mu,b,a)` from its non-`p` parts, so there is
no reuse hidden in the sum.

## 4. Exact maximal payment and its limits

Since all nine weights are nonzero and every donor is available at
most once, the maximum over all donor subsets is obtained by taking
the three positive rows. Their sum relative to the squarefree source
is

\[
\frac{49}{400}+\frac{49}{400}+\frac{343}{1200}
=\frac{637}{1200}<\frac{755}{1303}.
\]

Together with (6) this proves (1). The stronger designated reservoir
comparison also fails:

\[
\boxed{s_\mu+
\sum_{\text{positive donors}}w_{91}(\rho)-L_\mu
=-\frac{127439}{11616998400}<0.}
\tag{7}
\]

The two deficits differ by `L_mu/p^2=1/225792`, exactly as the
established power correction requires. For completeness, adding all
nine donors instead gives `-10565081/46467993600`; adding negative
donors cannot improve the maximum (1).

The obstruction is sourcewise and concerns this precise paired-split
family. It does not rule out a larger donor family, payment between
different marked sources, or the eventual fixed-excess allocation.
No value or sign of `e_91` is computed or inferred.

## 5. Evidence and attribution

`verify_nine_donor_obstruction.py` evaluates this one declared source
and its complete nine-element donor family using the literal
prime-power Ramanujan divisor formula. It retains every cutoff prime,
checks source normalization, full/squarefree donor equality, the exact
collision factor, local incidence ratios, injective recovery, distinct
partitions, and the two maximal deficits. It does not enumerate all
partitions of 91 or any coefficient-index range.

The collision-factor observation was supplied by the math agent while
reviewing the continuation; the present sourcewise obstruction was
derived from it. Root independently checked the proposed scalar sum
before the literal-moment certificate was frozen. These are disclosed
contributions, not an independent review of this packet.

The exact input is the unchanged fixed-excess report, SHA256
`75f386ca801e965fff764314a29a01d60490639bb8924656c0a431d7725cba77`.
`MANIFEST.json` binds this report, checker, result, and prior source.
This is ordinary exact mathematics; no Lean, full nonnegativity,
historical novelty, or remote-mutation claim is made.
