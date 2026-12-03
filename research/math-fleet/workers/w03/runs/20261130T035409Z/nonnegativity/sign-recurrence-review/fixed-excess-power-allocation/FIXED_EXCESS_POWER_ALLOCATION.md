# Disjoint allocation for every fixed excess

## 1. Statement and remaining scope

Fix an integer `D>=1`. There is an explicit finite threshold `P_D`
such that, for every pair of odd primes `P_D<=p<q<2p`, one can
simultaneously allocate disjoint squarefree partition contributions at
degree `pq` to all the marked components with excess at most `D`.
The complete length-two marked component is covered separately, for
every balanced odd pair without a threshold.

The allocation includes sources with exactly one one. It allows the
individual source moments and the complete marked components to have
either sign. The refinements are assigned only to positive-moment
sources; negative-moment sources already have positive actual lifts.

For a fixed even prime gap `k=q-p`, take `D=max(1,k-3)`. Once
`p>=P_D`, the allocation covers the **complete** marked loss
`W_(k+1)/(p+1)^2` in the balanced-semiprime power formula. This is a
conditional statement about every prime pair satisfying these bounds,
not a claim that infinitely many pairs exist for a particular fixed gap.

The allocated complement in the squarefree mean can still be signed.
The result therefore does not prove `e_(pq)>=0` in general. Section 9
states the exact remaining terms. The threshold is effective but very
large and is not proposed as a practical computational cutoff.

All previous packets are unchanged. No coefficient-index scan or large
derived table is used; the uniform allocation is proved symbolically.

## 2. Degree-complete normalization and marked sources

For `n>=2`, use

\[
\Pi_n=\prod_{\ell\le n}\ell,\quad M_n=n\Pi_n,\quad
D_n=\prod_{\ell\le n}(1+1/\ell),
\]

\[
C_d(x)=\prod_{j\mid d}(1-x^j)^{\mu(d/j)},\quad
H_d=(C_d+C_d^{-1})/2-1,\quad
e_n=\frac1{D_n}\sum_{d\mid M_n}\frac{[x^n]H_d}{d}.
\]

Let `h_n` restrict the same normalized average to squarefree divisors.
The established balanced-semiprime identity is

\[
\boxed{e_{pq}=h_{pq}+
\frac{e_q}{p(p+1)}+\frac{e_p}{q(q+1)}-
\frac{W_N}{(p+1)^2},\qquad N=q-p+1.}
\tag{1}
\]

Here `W_N` is the complete one-count marker in the full normalized
logarithmic partition model, including prime two. Its component with
even length `s` is

\[
W_{s,N}=\sum_{\substack{\mu\vdash N\\\ell(\mu)=s}}
\frac{m_1(\mu)\mathcal M_N(\mu)}{z_\mu}.
\]

We use `mu` for a partition and the standard `mu(d)` for the Möbius
function only when an integer argument is displayed. Put `k=q-p`,
so `N=k+1` is odd and `k<p`. A marked source is a partition `mu`
of `N` with even length `s>=2` and `t=m_1(mu)>=1`. Remove one
one to obtain `nu`, and set

\[
\beta_\mu=\frac{\mathcal M_N(\mu)}{z_\nu}
=\frac{t\mathcal M_N(\mu)}{z_\mu},\qquad
\lambda_\mu=(p^2,p\nu).
\tag{2}
\]

There is one unlabelled source partition per `mu`; the factor `t`
in (2) already accounts for the indistinguishable marked ones.
The parts of `nu` are less than `p`, and `lambda_mu` has total
`pq`, length `s`, gcd `p`, and a unique part `p^2`.

Because `mu` contains a one, its normalized moment is the finite
squarefree product

\[
\mathcal M_N(\mu)=\prod_{\ell\le N}J_\ell(j_\ell),\qquad
J_\ell(j)=\frac{\ell+(-1)^j(\ell-1)^j}{\ell+1},
\quad j_\ell=\#\{a\in\mu:\ell\mid a\}.
\tag{3}
\]

The factor at two is always positive. At an odd prime, the factor is
negative exactly when `j` is odd and at least three; it is never zero.
Thus the source sign is an explicit local property, not an assumed sign
of a complete coefficient.

Write `S_s=p+(p-1)^s`. Direct prime-power accounting gives

\[
s_\mu:=w^{\rm sf}_{pq}(\lambda_\mu)
=\frac{S_s}{(p+1)p^{s+1}}\beta_\mu,
\tag{4}
\]

\[
w_{pq}(\lambda_\mu)=
\frac{S_s-(p-1)p^{s-1}}{(p+1)p^{s+1}}\beta_\mu.
\tag{5}
\]

Only the `p^2` branch can change this moment from its squarefree
value; every other nonsquarefree branch vanishes. In particular, with
`L_mu=beta_mu/(p+1)^2`,

\[
\boxed{w_{pq}(\lambda_\mu)-s_\mu
=-\left(1-\frac1{p^2}\right)L_\mu.}
\tag{6}
\]

For `s>=4`, the numerator in (5) is negative. Indeed,
`p^(s-1)-(p-1)^(s-1)>=3(p-1)^2`, so
`S_s-(p-1)p^(s-1)<0`. Consequently a negative `beta_mu`
already gives a positive actual source. Also
`(p+1)S_s<p^(s+1)`, so for such a negative source

\[
s_\mu>L_\mu.
\tag{7}
\]

It needs no donor, even for the signed reservoir comparison.

## 3. Complete length-two component

The sole length-two marked source is `mu=(1,k)`. Its moment and
marked value are positive:

\[
\mathcal M_N(1,k)=\prod_{\ell\mid k}\frac1{\ell+1},\qquad
\beta_{(1,k)}=W_{2,N}=\frac1{k\prod_{\ell\mid k}(\ell+1)}.
\]

Its lift is `(p^2,pk)`. Since
`(p+1)(p^2-p+1)=p^3+1`, equations (4)--(6) show

\[
\boxed{s_{(1,k)}-L_{(1,k)}=\frac{L_{(1,k)}}{p^3}>0,}
\tag{8}
\]

\[
\boxed{w_{pq}(p^2,pk)=\frac{p+1}{p^3}L_{(1,k)}>0.}
\tag{9}
\]

No second one, bound on the excess, or large-`p` threshold is needed.
The reservoir comparison in (8) uses the squarefree source; its actual
corrected value in (9) is a different quantity.

## 4. General paired split, including a source with only one one

Now fix a source with `s>=4`, excess `delta=N-s<=D`, and
`beta_mu>0`. Let `M=D+1`. Every nonone part of `mu` is at most
`M`, and the number of its nonone parts is at most `D`.

Choose a part `b` of `nu` deterministically:

- If `t>=2`, take `b=1`.
- If `t=1`, take the smallest nonone part of `mu`.

Let `m=m_b(nu)>=1`. Then `b<=M`. For a parameter `a` with
`M<a<p/2` and `p-a>M`, replace the source parts `p^2,pb` by
four parts to obtain

\[
\rho_{\mu,a}=
\bigl(pa,p(p-a),ba,b(p-a),p(\nu\setminus\{b\})\bigr).
\tag{10}
\]

The total remains `pq` and the length is `s+2`. Exactly two parts
are not divisible by `p`, namely `ba,b(p-a)`. Since
`gcd(pa,p(p-a))=p` but `p` divides neither of those two parts,
the donor gcd is one. Its full and squarefree moments therefore agree.

### Local signs and the necessary congruences

For an odd prime `ell!=p`, let `j` be its old incidence count in
`mu`, and let `epsilon` indicate whether it divides `a(p-a)`.
As `gcd(a,p-a)=1`, `epsilon` is zero or one. The new count is

\[
j'=\begin{cases}
j+2\epsilon,&\ell\nmid b,\\
j+1+\epsilon,&\ell\mid b.
\end{cases}
\tag{11}
\]

Prime two always gains exactly two incidences, whether `b` is odd
or even. Its factor in (3) is unchanged. Prime `p` has precisely
`s` divisible parts in the donor, so its positive squarefree factor
is again `S_s/(p+1)`.

Let

\[
B=\prod_{\substack{\ell\le M\\\ell\ {m odd\ prime}}}\ell.
\]

All odd primes appearing in `mu` divide `B`. Impose the compatible
congruences

\[
a\equiv u_{\mu,p}\pmod B,\qquad
u_{\mu,p}\equiv
\begin{cases}
0\pmod\ell,&\ell\mid b\text{ and }j_\ell\ge2,\\
2p\pmod\ell,&\text{otherwise}
\end{cases}
\tag{12}
\]

for each prime `ell|B`. The Chinese remainder theorem supplies this
class. It may be a nonunit class; that is allowed.

If `ell|b` and `j=1`, (12) makes `epsilon=0`, giving `1->2`
with positive ratio `J_ell(2)/J_ell(1)=ell^2-ell+1`.
If `ell|b` and `j>=2`, the chosen zero residue gives `j->j+2`,
which preserves the sign. Every other background count is unchanged.
This excludes the dangerous `1->3` change.

For even `j>=0`, and also for odd `j>=3`,

\[
\frac{J_\ell(j+2)}{J_\ell(j)}\ge J_\ell(2)
=\frac{\ell^2-\ell+1}{\ell+1}\ge1.
\tag{13}
\]

For even `j`, cross-multiplication reduces (13) to
`ell*((ell-1)^2-1)*((ell-1)^j-1)>=0`. For odd `j>=3`, the
ratio of the two negative factors exceeds `(ell-1)^2`, which in
turn exceeds `J_ell(2)`.

Define `K(z)=prod_(odd ell|z)J_ell(2)` as in the earlier donor
packet. Equations (11)--(13) show that the donor moment has the same
sign as the source moment, and its ratio to the original squarefree
source moment is at least

\[
K(a)K(p-a)\ge K(a).
\tag{14}
\]

This remains valid when `a` shares background primes with `b`:
those are precisely the forced zero classes in (12), and (13) supplies
their `K` factors. For all new odd primes the old count is zero and
the new count is two.

### Denominators

The inequalities `a,p-a>M` ensure that neither new `p` multiple
collides with a retained `p` multiple. The two non-`p` parts are
distinct and cannot collide with a `p` multiple, even if one exceeds
`p`. Removing `b` from `nu` gives
`z_nu=b*m*z_(nu-b)`, and hence

\[
\frac{z_{\lambda_\mu}}{z_{\rho_{\mu,a}}}
=\frac{pm}{b\,a^2(p-a)^2}.
\tag{15}
\]

Combining (14)--(15) yields the positive donor lower bound

\[
\boxed{
\frac{w_{pq}(\rho_{\mu,a})}{s_\mu}
\ge\frac{pmK(a)}{b\,a^2(p-a)^2}
>\frac{mK(a)}{bp\,a^2}.}
\tag{16}
\]

## 5. No donor reuse, even across different source profiles

The construction is injective on all pairs `(mu,a)` to which it is
applied. Given a donor at this `p`, find its two parts not divisible
by `p`. Their gcd is `b`, and dividing them by `b` gives the pair
`a,p-a`; the smaller is `a` because `a<p/2`.

Remove those two parts and one occurrence each of `pa,p(p-a)`.
Divide the remaining parts by `p`, then restore the parts `1,b`.
This recovers `mu` uniquely. The recovery uses divisibility by `p`,
not whether a part is smaller than `p`.

Thus distinct profiles, lengths, excesses, values of `b`, or parameters
cannot claim the same donor. No separate parameter sets for each
profile are necessary. Every source has gcd `p`, while every donor has
gcd one, so sources and donors do not collide either. The source lift
itself is injective by removing its unique `p^2` part and recovering
`mu` from the remaining `p` multiples.

No block here has an upper-half prime part. Every large part has an
explicit composite factorization; any possible prime part is at most
`p`. The allocation is therefore disjoint from the previously allocated
upper-half-prime-part blocks as well.

## 6. One effective uniform supply of admissible parameters

The supply must work uniformly for all profiles and for every residue
class in (12), including nonunit classes. Set

\[
C=M(2D+1),\qquad L=\max(B,M,5).
\]

Choose an integer `X>L` such that

\[
\log\log(X+1)>B^2C+\log L+2,
\tag{17}
\]

put `A=BX`, and take

\[
P_D=\max(23,2A+1).
\tag{18}
\]

This is effective: for example, a ceiling of
`exp(exp(B^2*C+log L+3))` is a sufficient `X`. No such enormous
integer or table is materialized in this packet.

For each prime `ell` with `L<ell<=X`, choose the unique integer
`c_ell` in `1,...,B` satisfying

\[
c_\ell\ell\equiv u_{\mu,p}\pmod B,
\qquad a_\ell=c_\ell\ell.
\tag{19}
\]

For `B=1`, use `c_ell=1`. Since `ell>B`, this congruence is
solvable whether or not `u` is a unit. We have
`M<a_ell<=A<p/2` and `p-a_ell>M`.
The parameters are distinct: equality for two different primes larger
than `B` would force one to divide the other's multiplier, at most
`B`, which is impossible.

Moreover, `K(a_ell)>=J_ell(2)>=ell-2`, and `c_ell<=B`, so

\[
\sum_{L<\ell\le X}\frac{K(a_\ell)}{a_\ell^2}
\ge\frac1{B^2}\sum_{L<\ell\le X}
\left(\frac1\ell-\frac2{\ell^2}\right)>C.
\tag{20}
\]

The last inequality has an elementary proof. The finite Euler product
is at least `H_X>=log(X+1)`, and

\[
\log\prod_{\ell\le X}(1-1/\ell)^{-1}
\le\sum_{\ell\le X}\frac1\ell+\frac12.
\]

Indeed, the terms of order at least two in the logarithm are bounded
by `sum_(m>=2)1/[2m(m-1)]=1/2`. Removing primes at most `L`
costs at most `sum_(m=2)^L1/m<=log L`, and
`2*sum_(m>L)1/m^2<=2/L`. Consequently the prime sum in (20) is at
least

\[
\log\log(X+1)-\frac12-\log L-\frac2L>B^2C
\]

by (17) and `L>=5`. This proves a uniform supply without a prime
progression theorem, coefficient scan, or enumeration of CRT classes.

## 7. Paying every source in the fixed-excess collection

The elementary bound from the frozen donor proof is

\[
\frac{L_\mu}{s_\mu}-1
<\left(1+\frac1{p^2-1}\right)
\left(\frac p{p-1}\right)^{s-1}-1
<\frac{2s-3}{p}
\tag{21}
\]

for positive `beta_mu`, `p>=23`, and `4<=s<=p-1`.
It follows by convexity in `s`, checking `s=4` using
`p^2-6p-5>0`, and `s=p-1` using `e<11/4` and
`1-20/p-11/(p^2-1)>0`. The precise endpoint proof is unchanged
from the earlier packet. The range holds here because `s<=k<p`.

The budget constant `C` was chosen to handle both multiplicity cases.
If `t>=2`, let `v=s-t` be the number of nonone parts. Then
`v<=D`, `b=1`, and `m=t-1`, so

\[
\frac{b(2s-3)}m
=2+\frac{2v-1}{t-1}\le2D+1\le C.
\]

If `t=1`, then `s-1<=D`, `b<=M`, and `m>=1`, giving

\[
\frac{b(2s-3)}m\le M(2D-1)<C.
\]

Summing (16) over the distinct parameters in (19), and using (20),
therefore proves

\[
\sum_{L<\ell\le X}
\frac{w_{pq}(\rho_{\mu,a_\ell})}{s_\mu}
>\frac{mC}{bp}\ge\frac{2s-3}{p}.
\]

By (21), every positive-moment source satisfies the strict reservoir
comparison

\[
\boxed{s_\mu+
\sum_{L<\ell\le X}w_{pq}(\rho_{\mu,a_\ell})>L_\mu.}
\tag{22}
\]

Its actual corrected block is positive too: by (6), it exceeds
`L_mu/p^2>0`. For a negative-moment source, (7) gives the reservoir
comparison without any donors, and (5) gives its positive actual value.
Zero sources, if allowed in this formulation, contribute zero.

## 8. Simultaneous fixed-excess theorem

Let `I_D(N)` consist of all marked partitions of `N` with even
length at least four and excess at most `D`. Define the squarefree
reservoir `R_D(p,q)` to contain:

- The squarefree lift of the complete length-two marked component.
- The squarefree lift of each source in `I_D(N)`.
- The actual gcd-one donors (19) for each positive-moment source in
  `I_D(N)`, and no donors for negative-moment sources.

All these are distinct literal partition contributions inside `h_(pq)`.
Define the marked budget

\[
\mathcal W_D(N)=W_{2,N}
+\sum_{\substack{s\ge4\ {m even}\\N-s\le D}}W_{s,N}.
\]

Summing (8), (22), and (7) proves

\[
\boxed{R_D(p,q)-\frac{\mathcal W_D(N)}{(p+1)^2}>0
\qquad(p\ge P_D).}
\tag{23}
\]

This holds regardless of the signs of the complete marked components.
Replacing every squarefree source in this block by its actual corrected
source, while retaining the same donors, also produces a strictly
positive actual block. These are separate comparisons; the matching
positive pieces already contained in `e_q` must not be counted again.

The statement applies simultaneously to every fixed excess at most `D`,
not just to partitions with many ones. Its only uniform restriction is
the displayed threshold on `p`.

## 9. Complete marked-loss payment for each fixed gap

Fix an even `k>=2` and take `D=max(1,k-3)`. If `q=p+k` is prime
and `p>=P_D`, every even marked length at least four has
`delta=k+1-s<=k-3<=D`. Together with the complete length-two
component, the budget in (23) is exactly `W_(k+1)`. Thus

\[
\boxed{R_D(p,p+k)-\frac{W_{k+1}}{(p+1)^2}>0.}
\tag{24}
\]

No claim is made that there are infinitely many prime pairs of this
particular gap. Equation (24) holds for every eligible pair that exists.

The exact remaining sign problem is visible by rewriting (1):

\[
\begin{aligned}
e_{pq}={}&(h_{pq}-R_D(p,q))\\
&+\left(R_D(p,q)-\frac{W_{k+1}}{(p+1)^2}\right)
+\frac{e_q}{p(p+1)}+\frac{e_p}{q(q+1)}.
\end{aligned}
\tag{25}
\]

Only the second parenthesis is proved positive here. The squarefree
complement can be signed, and the general signs of the prime-index
means have not been proved by this work. The actual corrected-block
positivity is not an additional term to add to (25), since that would
reuse matching contributions from `e_q`.

## 10. Two fixed arithmetic checks and the unrestricted-split obstruction

The uniform proof is symbolic. The companion checker evaluates only
two declared partition profiles at the balanced pair `p=13,q=19`.
It uses the finite prime-power Ramanujan formula and every prime up
to the required degree. No complete coefficient is computed.

First, `mu=(1,1,2,3)` has moment `1/12`. The unrestricted choice
`b=1,a=6` produces the actual partition

\[
(91,78,39,26,7,6)\vdash247.
\]

Prime three changes from incidence one to incidence three. Its factor
changes from `1/4` to `-5/4`, and the donor's full moment is

\[
-\frac{4461035}{1344}<0.
\]

There are no relevant multiplicity collisions, so this isolates a real
local-sign obstruction to the unrestricted split. The residue condition
(12) excludes this parameter.

Second, `mu=(1,2,2,2)` has only one one and moment `1/3`.
The choice `b=2,a=5` gives

\[
(104,65,26,26,16,10)\vdash247.
\]

Its two non-`p` parts are 10 and 16, with gcd 2. Thus recovery
finds `b=2,a=5` even though 16 exceeds `p`. Its full moment is
`20749/12>0`. The exact denominator ratio is `39/3200`, and
the donor-to-squarefree-source contribution ratio is `273/6400`.
This parameter satisfies (12) for the degree-three excess profile.
The check verifies the construction and recovery; it does not assert
that this single donor pays its source or that the huge uniform
threshold holds at `p=13`.

## 11. Provenance and limits

The normalization, prime-power identity, and marked relation are the
unchanged inputs from the degree-complete U/V and revised marked-one
packets. The source lift and convex payment bound are from
`POWER_CORRECTION_DONOR_BLOCK.md`, SHA256
`b25046c9f5cc506765c4e009b90643274f5810bfd029a88858b49b11655c8a9c`.
The generic split, congruence rule, recovery, and uniform simultaneous
allocation are the present continuation. The earlier effective
one-component threshold 2049 remains unchanged and is much sharper
for that special case.

Root contributed the complete length-two boundary, generic ratio and
budget checks, and the fixed-gap interpretation. The math agent checked
the local-incidence and recovery conditions, including the need for
`p>2M`. These are disclosed derivation contributions; final approval is
requested from a separate noncontributor reviewer.

`verify_generic_split_fixtures.py` records only the two checks in
Section 10 in `GENERIC_SPLIT_FIXTURES.json`. It does not materialize
the enormous symbolic threshold, scan coefficient indices, or infer
the uniform theorem from finite tests. `MANIFEST.json` binds all
new files and exact prior inputs. The project scope is exclusively
`tharunekam/open-math-agents`; no remote write, Lean invocation,
complete sign proof, or historical novelty claim is made.
