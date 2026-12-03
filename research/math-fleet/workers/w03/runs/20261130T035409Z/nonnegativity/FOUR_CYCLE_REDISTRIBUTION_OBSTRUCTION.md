# A086811: a uniform obstruction to a four-cycle compensation route

Date: 2026-11-30 UTC. Scope: complementary ordinary mathematics for `tharunekam/open-math-agents`. This report does not alter the frozen integrality, logarithmic, fixed-excess, or excess-seven work.

## Result and its meaning

For every prime `p>=5`, consider all partitions of `3p+1` into four positive parts that contain both a part equal to one and a part equal to `p`. The sum of their exact four-cycle contributions is strictly negative. More precisely, if that sum is `Gamma_p`, then

\[
\boxed{
\Gamma_p\le
-\frac{p(p-1)(p-5)+2}{6p^3(p+1)}<0.}
\tag{1}
\]

The group contains the negative partition `(1,p,p,p)` and **every** redistribution of two of its `p`-parts that keeps the remaining `1,p` fixed. All the redistributed partitions have positive moments, but their combined contribution is still insufficient. Thus a proof of `Q_{4,n}>=0` cannot be obtained by asserting that each such complete redistribution group is nonnegative.

This is an infinite family of rigorously negative subgroups, not a counterexample to the full four-cycle contribution or the catalog coefficient. It identifies a specific failure of a natural compensation scheme and the amount of compensation that must come from outside that group. No novelty, full-target, or Lean-verification claim is made.

## 1. Exact normalization and the complete local sign classification

Retain the exact definitions in `LOG_MOMENT_REDUCTION.md`:

\[
M_n=n\prod_{p\le n}p,\qquad
S_n=\prod_{p\le n}(1+1/p),
\]

\[
\mathcal M_n(k_1,k_2,k_3,k_4)
=\frac1{S_n}\sum_{d\mid M_n}\frac1d
\prod_{i=1}^4 c_d(k_i),
\quad
c_d(k)=\sum_{a\mid\gcd(d,k)}a\mu(d/a).
\]

For a four-part partition `lambda` with multiplicities `m_j`, its contribution is

\[
w(\lambda)=\frac{\mathcal M_n(\lambda)}{z_\lambda},
\qquad z_\lambda=\prod_j j^{m_j}m_j!,
\quad
Q_{4,n}=\sum_{\substack{\lambda\vdash n\\\ell(\lambda)=4}}w(\lambda).
\tag{2}
\]

The full coefficient is `e_n=sum_{r even}Q_{r,n}`, and `b(n,q)=n*prod_{p<=n}(p+1)*e_n` for `n>=2` and prime `q>n`. The discussion below concerns only the four-cycle component in this exact normalization.

At a prime `p`, put `m=min_i v_p(k_i)` and `s=#{i:v_p(k_i)>m}`. Since a minimum is attained, `0<=s<=3`. The local factor is

\[
J_{p,m,s}=\frac{N_{p,m,s}}{p+1},\qquad
N_{p,m,s}=p+(p-1)^4\sum_{t=0}^{m-1}p^{3t}
  +(-1)^s(p-1)^s p^{3m}.
\tag{3}
\]

The complete sign classification is:

| Condition | Sign of local factor |
|---|---|
| `s=0` or `s=2` | positive |
| `s=1,m=0` | positive, equal to `1/(p+1)` |
| `s=1,m>=1` | negative |
| `s=3,m=0,p=2` | positive, equal to `1/3` |
| `s=3,m=0,p>=3` | negative |
| `s=3,m>=1` | negative |

To verify the less immediate rows, the numerators satisfy

\[
N_{p,m+1,s}=p^3N_{p,m,s}
 -(p-1)(4p^2-2p+1).
\tag{4}
\]

For `s=1`, one has `N_{p,0,1}=1` but

\[
N_{p,1,1}=1-3p(p-1)^2<0.
\]

Equation (4) then preserves negativity. For `s=3`, the initial numerator is `p-(p-1)^3`, negative for `p>=3`; when `p=2`, the next numerator is `-5`, and (4) again preserves negativity. The even-`s` rows follow directly from (3).

This distinction matters in a uniform argument: exactly three higher-valuation parts are the only negative type for tuples of greatest common divisor one, because then every local minimum is zero. For unrestricted tuples, the `m>=1,s=1` obstruction also occurs; `(2,2,2,4)` has moment `-5/3`. It cannot be silently removed from a proof about all `Q_{4,n}`.

## 2. The complete group retaining the parts one and p

Fix a prime `p>=5`, and let

\[
\mathcal G_p=\{\lambda\vdash3p+1:
\ell(\lambda)=4,\ 1\text{ and }p\text{ occur as parts}\},
\qquad
\Gamma_p=\sum_{\lambda\in\mathcal G_p}w(\lambda).
\]

Every element of this group has a unique representation as the multiset

\[
\lambda_a=\{1,p,a,2p-a\},\qquad 1\le a\le p.
\tag{5}
\]

Indeed, removing one occurrence of `1` and one occurrence of `p` leaves two positive parts summing to `2p`; take `a` to be the smaller one. If another `p` occurs, both remaining parts equal `p`, giving only the case `a=p`. Thus the group has exactly `p` partitions, including all possible redistributions of those two parts.

Every tuple in (5) has a one, so all local minima are zero. Equation (3) reduces to

\[
j_\ell=\frac{\ell+(-1)^{\nu_\ell}(\ell-1)^{\nu_\ell}}{\ell+1},
\qquad \nu_\ell=\#\{\text{parts divisible by }\ell\}.
\tag{6}
\]

The normalized moment is the product of these factors over primes dividing a part; all other primes contribute one.

## 3. One negative term and all of its positive redistributions

For `a=p`, only the prime `p` occurs in the three non-one parts. Therefore

\[
\mathcal M_{3p+1}(1,p,p,p)=\frac{p-(p-1)^3}{p+1},
\]

and the three equal `p`-parts contribute the multiplicity factorial `3!`. The negative term is exactly

\[
w(\lambda_p)=
-\frac{(p-1)^3-p}{6p^3(p+1)}.
\tag{7}
\]

For `1<=a<p`, the following local facts are exhaustive:

- At `p`, exactly the retained part `p` is divisible, giving `j_p=1/(p+1)`.
- At two, `a` and `2p-a` have the same parity, while `1,p` are odd. Thus the number of divisible parts is zero or two, and in both cases `j_2=1`.
- An odd prime `ell!=p` cannot divide both `a` and `2p-a`, since it would divide their sum `2p`. It also divides neither retained part. Consequently it divides either zero parts, giving factor one, or one part, giving factor `1/(ell+1)`.

It follows that every redistributed moment is positive and satisfies

\[
0<\mathcal M_{3p+1}(\lambda_a)\le\frac1{p+1}.
\tag{8}
\]

For `2<=a<p`, all four parts are distinct, so the denominator is `p*a*(2p-a)`. At `a=1`, there are two ones, producing an extra factor `2!`. Dropping that extra factor only increases an upper bound. Hence

\[
0<\sum_{a=1}^{p-1}w(\lambda_a)
\le\frac1{p(p+1)}\sum_{a=1}^{p-1}\frac1{a(2p-a)}.
\tag{9}
\]

Write `H_m=sum_{j=1}^m1/j`. The exact identity

\[
\sum_{a=1}^{2p-1}\frac1{a(2p-a)}=\frac{H_{2p-1}}p
\]

follows by partial fractions. Pairing the terms `a,2p-a` and removing the midpoint `a=p` gives

\[
\sum_{a=1}^{p-1}\frac1{a(2p-a)}
=\frac12\left(\frac{H_{2p-1}}p-\frac1{p^2}\right).
\]

Thus the complete positive mass is bounded by

\[
\sum_{a=1}^{p-1}w(\lambda_a)
\le\frac{pH_{2p-1}-1}{2p^3(p+1)}.
\tag{10}
\]

## 4. Uniform negativity, including the endpoint p=5

Combining the exact negative term (7) with (10) yields

\[
\Gamma_p\le
\frac{3pH_{2p-1}-3-\bigl((p-1)^3-p\bigr)}{6p^3(p+1)}.
\tag{11}
\]

For every integer `p>=5`, a deliberately simple harmonic bound is enough:

\[
H_{2p-1}\le 1+\frac12+\frac{2p-3}{3}
=\frac{2p}{3}+\frac12\le p-1.
\tag{12}
\]

The first inequality bounds each summand after `1/2` by `1/3`. Substitution into (11) gives

\[
\begin{aligned}
\Gamma_p
&\le\frac{3p(p-1)-3-(p^3-3p^2+2p-1)}{6p^3(p+1)}\\
&=-\frac{p^3-6p^2+5p+2}{6p^3(p+1)}\\
&=-\frac{p(p-1)(p-5)+2}{6p^3(p+1)}<0.
\end{aligned}
\]

The final numerator is at least two even at `p=5`; no asymptotic qualification is required. This proves (1).

## 5. Exact smallest example and the excluded prime three

At `p=5`, the entire group is:

| Partition of 16 | Normalized moment | Contribution to `Q_{4,16}` |
|---|---:|---:|
| 1, 1, 5, 9 | 1/24 | 1/2160 |
| 1, 2, 5, 8 | 1/6 | 1/480 |
| 1, 3, 5, 7 | 1/192 | 1/20160 |
| 1, 4, 5, 6 | 1/24 | 1/2880 |
| 1, 5, 5, 5 | -59/6 | -59/4500 |

The four positive terms sum to `89/30240`, and the whole group is

\[
\Gamma_5=-\frac{7687}{756000}<0.
\]

The uniform bound gives the weaker but still negative upper bound `-1/2250`. The restriction `p>=5` is real: at `p=3`, the analogous complete group has contributions `1/720`, `1/96`, and `-5/648`, whose sum is `53/12960>0`.

The certificate script `four_cycle_obstruction_certificate.py` verifies these eight explicit moments directly from finite weighted Ramanujan divisor sums, checks their cycle denominators and exact totals, and records the source hashes. It writes `four_cycle_obstruction_certificate.json`. The infinite assertion is proved by (5)–(12), not by a scan of primes or indices.

## 6. The resulting mathematical obligation

Let the complementary sum at these indices be

\[
R_p=\sum_{\substack{\lambda\vdash3p+1,\ \ell(\lambda)=4\\
\lambda\notin\mathcal G_p}}w(\lambda).
\]

Then `Q_{4,3p+1}=R_p+Gamma_p`. In particular, nonnegativity of the whole four-cycle contribution requires

\[
R_p\ge-\Gamma_p\ge
\frac{p(p-1)(p-5)+2}{6p^3(p+1)}.
\]

A successful compensation proof must therefore bring in partitions outside the class that retains both `1` and `p`; it must change at least one of those retained parts. It must also address the positive-common-gcd negative local factors from Section 1 when treating arbitrary partitions. This report does not claim that these larger compensations are impossible, and it does not establish the sign of `Q_{4,n}` uniformly.

### Source binding

- `LOG_MOMENT_REDUCTION.md`: SHA256 `6fbc2791fe7355a791dbd7a049ad5f3facd587e774e6f16c4ae7950a03b0e17f`.
- `explore_groups.py`: SHA256 `7aae303d95d216cb859ccdfd8d059f53ac0bc97a5cababbda1dc6d5963d13e15`.
- `certificates.py`: SHA256 `61089525de5d9af9f15d65cd1927253ab4522a0e42939999f34ce66faeac5433`.

All formulas here are derived in the displayed finite normalization. No additional literature claim or unverified identification of a historical formula is needed.
