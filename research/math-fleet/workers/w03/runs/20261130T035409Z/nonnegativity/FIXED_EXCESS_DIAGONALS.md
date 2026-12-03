# A086811: effective positivity on every fixed-excess diagonal

Date: 2026-11-30 UTC. Repository scope: `tharunekam/open-math-agents` only. This is a new complementary mathematical report. The previously reviewed `LOG_MOMENT_REDUCTION.md` is unchanged.

## Statement and scope

Let `Q_{r,n}` denote the contribution with an even number `r` of logarithmic factors in the exact normalized catalog coefficient `e_n`, as defined below. For each fixed integer excess `delta>=1`, this report proves that `Q_{r,r+delta}` is strictly positive for every sufficiently large even `r`, with an effective threshold and an explicit positive normalized limit.

More precisely, there are explicitly computable rational numbers `B_{delta,s}`, for `1<=s<=delta`, such that, for every even `r>delta`,

\[
Q_{r,r+\delta}=\sum_{s=1}^{\delta}\frac{B_{\delta,s}}{(r-s)!}.
\tag{1}
\]

The leading coefficient is

\[
\boxed{
b_\delta:=B_{\delta,\delta}=
\begin{cases}
\dfrac{1}{2^\delta\delta!},&\delta\text{ even},\\[5pt]
\dfrac{1}{3\cdot2^\delta\delta!},&\delta\text{ odd}.
\end{cases}}
\tag{2}
\]

Define the finite rational constants

\[
C^-_\delta=\sum_{s=1}^{\delta-1}\max(0,-B_{\delta,s}),\qquad
C^{\rm abs}_\delta=\sum_{s=1}^{\delta-1}|B_{\delta,s}|.
\]

Then

\[
\boxed{
Q_{r,r+\delta}\ge
\frac{b_\delta-C^-_\delta/(r-\delta+1)}{(r-\delta)!}}
\tag{3}
\]

and

\[
\boxed{
\left|(r-\delta)!\,Q_{r,r+\delta}-b_\delta\right|
\le\frac{C^{\rm abs}_\delta}{r-\delta+1}.}
\tag{4}
\]

Consequently,

\[
\lim_{\substack{r\to\infty\\r\text{ even}}}
(r-\delta)!\,Q_{r,r+\delta}=b_\delta>0,
\tag{5}
\]

and strict positivity holds as soon as

\[
r>\delta,\quad r\text{ even},\quad
r-\delta+1>C^-_\delta/b_\delta.
\tag{6}
\]

Let `p(delta)` be the number of integer partitions of `delta`. A completely explicit sufficient condition, requiring no computation of the `B` coefficients, is

\[
\boxed{
r\text{ even},\qquad
r\ge\delta+3\cdot2^\delta\delta!\,p(\delta).}
\tag{7}
\]

For excess zero, the separate exact identity is `Q_{r,r}=1/r!` for every even `r>=2`.

These are statements about the components whose cycle counts grow with the index and whose excess stays fixed. They do not prove positivity for a fixed cycle count at all indices, do not prove positivity of every `Q_{r,n}`, and do not prove nonnegativity of the complete catalog coefficient at all indices. No novelty or Lean-verification claim is made.

## 1. Exact connection to the catalog normalization

For `n>=2` and a prime `q>n`, put

\[
P_n=\prod_{p\le n}p,\quad M_n=nP_n,\quad
S_n=\prod_{p\le n}(1+1/p),
\]

and use the catalog definition

\[
b(n,q)=\frac12\sum_{d\mid M_n}\frac{M_n}{d}
\bigl([X^n]\Phi_d+[X^n]\Phi_{dq}\bigr).
\]

All prime products are over primes. Set

\[
F_d(X)=\prod_{a\mid d}(1-X^a)^{\mu(d/a)},\qquad
e_n=\frac{b(n,q)}{n\prod_{p\le n}(p+1)}.
\]

Here `F_1=1-X=-Phi_1`, whereas `F_d=Phi_d` for `d>1`. Since every prime dividing `d|M_n` is at most `n`, one has `q` not dividing `d`, and

\[
F_{dq}(X)=F_d(X^q)/F_d(X)\equiv F_d(X)^{-1}\pmod{X^{n+1}}.
\]

The exceptional sign at `d=1` has zero coefficient in degree `n>=2`. Therefore

\[
e_n=\frac1{2S_n}\sum_{d\mid M_n}
\frac{[X^n](F_d+F_d^{-1})}{d}.
\tag{8}
\]

This normalization is a finite rational identity. The multiplier relating `e_n` to `b(n,q)` is positive, and the expression is independent of the choice of prime `q>n`.

Define the Ramanujan sum by

\[
c_d(k)=\sum_{a\mid\gcd(d,k)}a\mu(d/a).
\]

Formal expansion gives

\[
L_d:=\log F_d=-\sum_{k\ge1}\frac{c_d(k)}kX^k,
\qquad
\frac{F_d+F_d^{-1}}2=\sum_{j\ge0}\frac{L_d^{2j}}{(2j)!}.
\]

For a partition `lambda` of `n` with positive parts `k_1,...,k_r` and multiplicities `m_j`, define

\[
z_\lambda=\prod_{j\ge1}j^{m_j}m_j!,\qquad
\mathcal M_n(\lambda)=\frac1{S_n}\sum_{d\mid M_n}
\frac{\prod_{i=1}^{r}c_d(k_i)}d.
\]

For even `r`, coefficient extraction yields

\[
Q_{r,n}=\sum_{\substack{\lambda\vdash n\\\ell(\lambda)=r}}
\frac{\mathcal M_n(\lambda)}{z_\lambda},\qquad
e_n=\sum_{\substack{2\le r\le n\\r\text{ even}}}Q_{r,n}.
\tag{9}
\]

The signs from `L_d` cancel because `r` is even. Grouping ordered tuples accounts for the multiplicity factorials in `z_lambda`; no further `r!` belongs in (9). All coefficient calculations are finite. This is the same normalization as Sections 1–3 of the frozen logarithmic reduction.

## 2. Fixed excess gives a finite coefficient list

Fix `delta>=1` and even `r>delta`, and write `n=r+delta`. In a partition of `n` into `r` positive parts, let `s` be the number of parts larger than one. Since each such part uses at least one unit of excess, `1<=s<=delta<r`. Hence at least one part is one.

Subtracting one from each of the `s` non-one parts gives a unique partition

\[
\alpha=(a_1,\ldots,a_s)\vdash\delta,
\quad a_i\ge1.
\]

Conversely, every such partition gives the full partition with non-one parts `k_i=a_i+1` and `r-s` ones. Let `t_a` be the multiplicity of the excess part `a` in `alpha`. For each prime, put

\[
\nu_p(\alpha)=\#\{i:p\mid a_i+1\}.
\]

The one in the full partition makes the local divisor calculation especially simple. In a product of Ramanujan sums, a divisor divisible by `p^2` contributes zero, because `c_{p^a}(1)=0` for `a>=2`. Thus only squarefree divisors contribute. Multiplicativity in the divisor and the values

\[
c_p(k)=\begin{cases}p-1,&p\mid k,\\-1,&p\nmid k\end{cases}
\]

show that the local normalized factor is

\[
j_p(\alpha)=
\frac{1+p^{-1}(-1)^{r-\nu_p}(p-1)^{\nu_p}}{1+p^{-1}}
=\frac{p+(-1)^{\nu_p}(p-1)^{\nu_p}}{p+1}.
\tag{10}
\]

The last equality uses even `r`. Every prime `p<=n` occurs at least once in `M_n`, so the squarefree local sum is present with no missing exponent. Higher exponents of `M_n` cannot change this computation because they already give zero.

If `p` divides none of the non-one parts, then `nu_p=0` and `j_p=1`. This includes every new prime admitted into `S_n` and `M_n` as `r` grows. The primes that can contribute nontrivially divide one of `a_i+1<=delta+1`. Thus the normalized moment is exactly

\[
\mathcal M_n(\lambda)=
\prod_{p\mid\operatorname{lcm}(a_1+1,\ldots,a_s+1)}j_p(\alpha),
\tag{11}
\]

and it is independent of even `r` in the stated range. This explicitly checks the normalization as the prime cutoff changes; no limiting product is being suppressed.

Define

\[
W(\alpha)=
\frac{\displaystyle\prod_{p\mid\operatorname{lcm}(a_i+1)}j_p(\alpha)}
{\displaystyle\left(\prod_{i=1}^s(a_i+1)\right)
 \left(\prod_{a\ge1}t_a!\right)},
\qquad
B_{\delta,s}=\sum_{\substack{\alpha\vdash\delta\\\ell(\alpha)=s}}W(\alpha).
\tag{12}
\]

The full denominator `z_lambda` has the additional factor `(r-s)!` from the ones. Substituting (11)–(12) into (9) proves (1).

The strict condition `r>delta` matters: when `r=delta`, the pattern of all twos can have no one, and its normalized moment need not equal the local formula (10).

## 3. The top coefficient is positive

The only partition of `delta` into `delta` positive parts is `alpha=(1,...,1)`. Its non-one parts are `delta` twos. The sole relevant prime is two, and

\[
j_2=\frac{2+(-1)^\delta}{3}.
\]

The non-one denominator is `2^delta delta!`. Therefore

\[
B_{\delta,\delta}=\frac{2+(-1)^\delta}{3\cdot2^\delta\delta!},
\]

which proves (2). Other coefficients can be negative; their signs are not being assumed.

For `delta=0`, there is only the partition into `r` ones. If `r>=2` is even, its normalized moment is one: the squarefree divisor sum is exactly `S_r`. Its denominator is `r!`, proving `Q_{r,r}=1/r!`.

## 4. Factorial domination, error bound, and positivity

Put `t=r-delta>=1`. For `s<delta`,

\[
\frac{(r-\delta)!}{(r-s)!}
=\frac1{(t+1)(t+2)\cdots(t+\delta-s)}
\le\frac1{t+1}.
\tag{13}
\]

Multiplying (1) by `(r-delta)!`, retaining the positive top coefficient, dropping other nonnegative terms, and applying (13) to each negative term proves (3). Applying the triangle inequality instead proves (4). The right side of (4) tends to zero for fixed `delta`, proving (5). The strict inequality in (6) makes the numerator in (3) positive, proving eventual positivity.

This argument does not require positivity term by term or even positivity after grouping by `s`. It uses the extra factorial denominator of every `s<delta` contribution.

## 5. A fully explicit threshold

For `nu>=0` and a prime `p`, write `A=(p-1)^nu>=1`. Equation (10) gives

\[
|j_p|\le\frac{p+A}{p+1}\le A,
\]

where the last inequality is equivalent to `p<=pA`. Consequently,

\[
\left|\prod_pj_p(\alpha)\right|
\le\prod_p(p-1)^{\nu_p}
=\prod_{i=1}^s\prod_{p\mid a_i+1}(p-1)
\le\prod_{i=1}^s(a_i+1).
\]

After division by the denominator in (12),

\[
|W(\alpha)|\le\frac1{\prod_a t_a!}\le1.
\tag{14}
\]

The negative part of a sum is at most the sum of the absolute values of its summands. Summing (14) over excess partitions therefore gives

\[
C^-_\delta\le C^{\rm abs}_\delta\le p(\delta).
\tag{15}
\]

In fact `p(delta)-1` also bounds both constants, since the top partition is omitted; the simpler bound in (15) suffices. Since `b_delta>=1/(3*2^delta*delta!)`,

\[
\frac{C^-_\delta}{b_\delta}
\le K_\delta:=3\cdot2^\delta\delta!\,p(\delta).
\]

If `r>=delta+K_delta`, then `r-delta+1>=K_delta+1>K_delta`, so (6) holds strictly. This proves (7), including strict positivity at the stated boundary whenever that boundary is even. If the boundary is odd, use the next even integer.

The same estimate in (4) gives the explicit error bound `p(delta)/(r-delta+1)` without computing any `B` coefficients. These bounds are intentionally coarse; exact finite coefficients often give much smaller thresholds.

## 6. A signed example: excess seven

For excess seven, the exact coefficients in increasing order of `s` are

\[
\left(
\frac1{24},\frac{577}{15120},\frac{67}{4320},
-\frac{29}{155520},\frac{37}{41472},\frac1{138240},
\frac1{1935360}
\right).
\tag{16}
\]

The negative fourth entry comes from the three patterns of four non-one parts:

| Non-one parts | Weight `W` |
|---|---:|
| 2, 2, 2, 5 | 1/4320 |
| 2, 2, 3, 4 | 1/1152 |
| 2, 3, 3, 3 | -5/3888 |

Their sum is `-29/155520`. Thus positivity of every `B_{delta,s}` would be false, even though the present theorem applies. Here

\[
C^-_7=\frac{29}{155520},\qquad
\frac{C^-_7}{b_7}=\frac{3248}{9}.
\]

Condition (6) proves `Q_{r,r+7}>0` for every even `r>=368`. This is a sufficient threshold from this particular bound, not a claim that smaller even `r` fail. The fully explicit partition-number bound uses `p(7)=15`, giving the much larger sufficient first even value `29,030,408`.

## 7. Reproducibility and remaining scope

Run the small standard-library certificate from this directory:

```text
python fixed_excess_certificates.py
```

It enumerates only excess partitions through `delta=12`, verifies the top formula and coefficient bounds, compares (1) with the original full-partition moment definition at two small even cycle counts for each excess, and checks a subset directly against finite weighted divisor sums. It also verifies (16), both excess-seven thresholds, and sample instances of the exact error and lower bounds. It writes `fixed_excess_certificates.json` with exact rational values and source hashes. These checks document arithmetic and normalization; the universal assertions follow from Sections 2–5, not from a finite range.

The complete coefficient remains the sum over all even `r` in (9). Fixed-excess positivity controls a region near `r=n`, with a threshold depending on the excess. It leaves components with unbounded excess outside that region and does not provide a lower bound for their sum. The exact aggregate remainder condition in Section 6 of `LOG_MOMENT_REDUCTION.md` therefore remains the relevant unresolved obligation for the complete nonnegativity statement.

### Provenance

- Exact catalog statement: `statements/oeis-a086811.lean` at repository commit `b3743aa0cd21735bb579165c817724ee1893bde2`, blob `31c3f3fbfa261b0c95488b7a0810278c0473b284`.
- Normalization and prior local-factor derivation: `LOG_MOMENT_REDUCTION.md`, SHA256 `6fbc2791fe7355a791dbd7a049ad5f3facd587e774e6f16c4ae7950a03b0e17f`. The current proof specializes and rederives the local factor in the presence of a one.
- Exact-arithmetic helpers: `explore_groups.py`, SHA256 `7aae303d95d216cb859ccdfd8d059f53ac0bc97a5cababbda1dc6d5963d13e15`; `certificates.py`, SHA256 `61089525de5d9af9f15d65cd1927253ab4522a0e42939999f34ce66faeac5433`.
- No new literature claim is used. The mathematical theorem here does not depend on whether a later source resolves the full conjecture.
