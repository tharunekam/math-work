# A086811: eventual negativity of the complete group containing a prime part

Date: 2026-11-30 UTC. Scope: complementary ordinary mathematics for `tharunekam/open-math-agents`. All previously frozen reports remain unchanged.

## Main result

Let `Q_{4,n}` have the exact finite catalog normalization from `LOG_MOMENT_REDUCTION.md`. For a prime `p`, define

\[
\Xi_p=
\sum_{\substack{\lambda\vdash3p+1,\ \ell(\lambda)=4\\
p\text{ occurs as a part of }\lambda}}
\frac{\mathcal M_{3p+1}(\lambda)}{z_\lambda}.
\]

The condition means that a part is **equal to** `p`; it is not a condition merely on divisibility. Then

\[
\boxed{\lim_{\substack{p\to\infty\\p\text{ prime}}}p\,\Xi_p=-\frac16.}
\tag{1}
\]

In particular, this complete prime-part group is eventually strictly negative. A deliberately coarse, fully explicit bound is

\[
\boxed{\Xi_p<-\frac5{64p}<0
\quad\text{for every prime }p\ge2^{48}.}
\tag{2}
\]

Thus even allowing arbitrary redistribution of the other three parts while retaining just one part equal to `p` cannot produce a nonnegative group for all primes. A uniform proof of `Q_{4,n}>=0` would have to bring compensation from partitions with **no part equal to `p`** at these indices.

This is a stronger obstruction to a local grouping method than the earlier negative subgroup retaining both `1` and `p`. It is not a counterexample to `Q_{4,n}>=0` or to the full catalog nonnegativity conjecture. The proof is analytic and arithmetic; no large prime or index scan is used. No novelty or Lean-verification claim is made.

## 1. Normalization and prime-local kernels

For a partition `lambda=(k_1,...,k_4)` of `n`, let

\[
M_n=n\prod_{\ell\le n}\ell,\quad
S_n=\prod_{\ell\le n}(1+1/\ell),\quad
\mathcal M_n(\lambda)=\frac1{S_n}\sum_{d\mid M_n}\frac1d
\prod_{i=1}^4 c_d(k_i),
\]

where prime products are over primes and `c_d(k)=sum_{a|gcd(d,k)}a*mu(d/a)`. As usual,

\[
z_\lambda=\prod_jj^{m_j}m_j!,\qquad
Q_{4,n}=\sum_{\substack{\lambda\vdash n\\\ell(\lambda)=4}}
\frac{\mathcal M_n(\lambda)}{z_\lambda}.
\tag{3}
\]

Every partition occurring in `Xi_p` has greatest common divisor one: its common divisor divides the part `p`, but cannot equal `p` because the total `3p+1` is not divisible by `p`. Consequently the local minimum valuation at every prime is zero. The exact local factor is

\[
j_{\ell,\nu}=\frac{\ell+(-1)^\nu(\ell-1)^\nu}{\ell+1},
\qquad
\nu=\#\{i:\ell\mid k_i\}.
\tag{4}
\]

This follows from the local Ramanujan sums: the zero minimum valuation kills all exponents at least two, and the remaining normalized sum is `(1+ell^(-1)*product c_ell(k_i))/(1+ell^(-1))`. Evenness of the number of parts gives (4). Primes absent from all parts contribute one, so the product does not depend on any unused primes introduced by the cutoff `n`.

For positive integers `a,b,c`, define two auxiliary kernels

\[
K_3(a,b,c)=\prod_\ell j_{\ell,\nu_\ell(a,b,c)},
\qquad
K_2(a,b)=\prod_\ell j_{\ell,\nu_\ell(a,b)},
\tag{5}
\]

where `nu_ell` counts divisible entries and factors with count zero are one. These are precisely the normalized four-part moments of `(1,a,b,c)` and `(1,1,a,b)` respectively, understood at their own totals. Formula (5), which has no changing cutoff, is what is used below.

## 2. Two elementary kernel bounds

### 2.1 A least-common-multiple bound for the triple kernel

For `nu=1`, the local factor is `1/(ell+1)<=1`. For `nu>=2`,

\[
|j_{\ell,\nu}|
\le\frac{\ell+(\ell-1)^\nu}{\ell+1}
\le\ell^{\nu-1}.
\]

The last inequality follows from `(ell-1)^nu<=ell^nu` and `ell<=ell^(nu-1)`. If `nu` of the three integers `a,b,c` are divisible by `ell`, then

\[
v_\ell(abc)-\max(v_\ell(a),v_\ell(b),v_\ell(c))\ge\nu-1
\]

when `nu>=1`. Multiplying the local bounds gives

\[
\boxed{
\frac{|K_3(a,b,c)|}{abc}\le\frac1{\operatorname{lcm}(a,b,c)}.}
\tag{6}
\]

No sign assumption on `K_3` is made.

### 2.2 A greatest-common-divisor bound for the pair kernel

For a prime dividing exactly one of `a,b`, the factor in `K_2` is `1/(ell+1)`. For a prime dividing both, the factor is

\[
j_{\ell,2}=\frac{\ell^2-\ell+1}{\ell+1}\le\ell.
\]

Every factor is positive. Therefore

\[
\boxed{0<K_2(a,b)\le\operatorname{rad}(\gcd(a,b))
\le\gcd(a,b).}
\tag{7}
\]

## 3. An elementary bound for a ternary reciprocal-lcm sum

Write `H_N=sum_{j=1}^N1/j`. For every positive integer `N`,

\[
\boxed{
\sum_{\substack{a,b,c\ge1\\a+b+c=N}}
\frac1{\operatorname{lcm}(a,b,c)}\le H_N^7.}
\tag{8}
\]

If no such triple exists, the left side is zero. Otherwise put

\[
g=\gcd(a,b,c),\quad
a'=a/g,\ b'=b/g,\ c'=c/g,
\]

\[
u=\gcd(a',b'),\quad v=\gcd(a',c'),\quad w=\gcd(b',c').
\]

Because `gcd(a',b',c')=1`, the integers `u,v,w` are pairwise coprime. Thus one can write uniquely

\[
a=guvA,\quad b=guwB,\quad c=gvwC
\]

with positive integers `A,B,C`. Prime by prime, at most two of `a',b',c'` have positive valuation, so

\[
\operatorname{lcm}(a,b,c)=guvwABC.
\tag{9}
\]

The construction is canonical and injective. All six integers `u,v,w,A,B,C` are at most `N`, and `g|N`. Dropping the additive equation and all coprimality constraints only increases the positive sum. Hence

\[
\sum_{a+b+c=N}\frac1{\operatorname{lcm}(a,b,c)}
\le\left(\sum_{g\mid N}\frac1g\right)
\left(\sum_{j=1}^N\frac1j\right)^6
\le H_N^7,
\]

as asserted. This rough bound is enough because it grows only as a power of a logarithm.

## 4. Split the group by the multiplicity of p

The part `p` can occur once, twice, or three times. Four occurrences would have sum `4p>3p+1` for `p>1`. Write

\[
\Xi_p=U_p+V_p+T_p
\]

for those three disjoint classes.

### 4.1 The unique term with three copies of p

This is `(1,p,p,p)`, with exact contribution

\[
T_p=-\frac{(p-1)^3-p}{6p^3(p+1)}.
\tag{10}
\]

In particular, `p*T_p` tends to `-1/6`.

### 4.2 Exactly one copy of p

The other three parts satisfy `a+b+c=2p+1` and are not equal to `p`. Each is at most `2p-1`, so none is divisible by `p`. At `p`, the local factor is therefore `1/(p+1)`; at every other prime, the retained part `p` has the same divisibility pattern as a one. Thus the full moment is `K_3(a,b,c)/(p+1)`.

Because the retained `p` occurs exactly once, grouping ordered triples accounts for all other multiplicity factorials by a factor `1/3!`. Hence the exact expression is

\[
U_p=\frac1{6p(p+1)}
\sum_{\substack{a+b+c=2p+1\\a,b,c\ge1,\ a,b,c\ne p}}
\frac{K_3(a,b,c)}{abc}.
\tag{11}
\]

Applying the triangle inequality, (6), and (8), then enlarging to all positive triples, gives

\[
\boxed{|U_p|\le\frac{H_{2p+1}^7}{6p(p+1)}.}
\tag{12}
\]

The signed subtotal `U_p` has not been assumed nonnegative.

### 4.3 Exactly two copies of p

The remaining parts satisfy `a+b=p+1` and neither equals `p`. Put

\[
j_{p,2}=\frac{p^2-p+1}{p+1}\le p.
\]

Their moment is `j_{p,2}*K_2(a,b)`. The two identical `p`-parts supply `2!`; replacing the unordered pair by an ordered sum supplies another `2!`. This also correctly handles the case `a=b`. Thus

\[
V_p=\frac{j_{p,2}}{4p^2}
\sum_{\substack{a+b=p+1\\a,b\ge1,\ a,b\ne p}}
\frac{K_2(a,b)}{ab}>0.
\tag{13}
\]

For the strict positivity statement here, `p>=3` suffices, since an allowed pair then exists. The subsequent theorem only concerns larger primes. By (7), one may enlarge this positive upper bound to all pairs and use `gcd(a,p+1-a)=gcd(a,p+1)`.

For `N>=2`, symmetry gives

\[
\sum_{a=1}^{N-1}\frac{\gcd(a,N)}{a(N-a)}
=\frac2N\sum_{a=1}^{N-1}\frac{\gcd(a,N)}a.
\]

Since `gcd(a,N)<=sum_{d|gcd(a,N)}d`, interchanging the finite sums shows

\[
\sum_{a=1}^{N-1}\frac{\gcd(a,N)}a
\le\sum_{d\mid N}H_{N/d-1}\le\tau(N)H_N.
\]

Here `H_0=0`. Pairing divisors around `sqrt(N)` gives `tau(N)<=2*sqrt(N)`. Substitution into (13), with `N=p+1`, proves

\[
\boxed{0<V_p\le\frac{H_{p+1}}{p\sqrt{p+1}}.}
\tag{14}
\]

The excluded pairs containing `p` are reintroduced only after replacing the summands by a positive upper bound; they are not counted as part of `V_p` itself.

## 5. Quantitative approximation and the explicit negative range

Equations (12)–(14) give the quantitative approximation, for every prime `p>=3`,

\[
\boxed{
|\Xi_p-T_p|\le E_p:=
\frac{H_{2p+1}^7}{6p(p+1)}+
\frac{H_{p+1}}{p\sqrt{p+1}}.}
\tag{15}
\]

The elementary integral bound `H_N<=1+log N` implies `p*E_p` tends to zero, since fixed powers of a logarithm grow more slowly than any positive power of their argument. Combining this with (10) proves the limit (1).

For a completely explicit range, let `x_0=2^48`. For `p>=x_0`,

\[
H_{2p+1}<3+\log p,\qquad H_{p+1}<2+\log p.
\]

The first uses `2p+1<=3p` and `log 3<2`; the second uses `p+1<=2p` and `log 2<1`. The functions

\[
f(x)=\frac{(3+\log x)^7}{x},\qquad
g(x)=\frac{2+\log x}{\sqrt x}
\]

are decreasing on this range: their derivative signs are the signs of `4-log x` and `-log x`, respectively. Indeed `log x_0=48 log2>=24>4`, using `log2>=1/2` from the integral over `[1,2]`.

Since `log x_0<48`,

\[
f(p)\le f(x_0)<\frac{51^7}{2^{48}}
<\frac{64^7}{2^{48}}=\frac1{64},
\]

and

\[
6g(p)\le6g(x_0)<\frac{300}{2^{24}}<\frac1{64}.
\]

Consequently,

\[
6pE_p\le
\frac{H_{2p+1}^7}{p+1}+\frac{6H_{p+1}}{\sqrt{p+1}}
<\frac1{32}.
\tag{16}
\]

For `p>=7`, the magnitude of the negative term satisfies

\[
6p|T_p|=\frac{(p-1)^3-p}{p^2(p+1)}\ge\frac12,
\]

because twice its numerator minus `p^2(p+1)` is `p^2(p-7)+4p-2>=0`. Equations (15)–(16) now yield

\[
\Xi_p\le T_p+E_p
<-\frac1{12p}+\frac1{192p}
=-\frac5{64p},
\]

which proves (2). The threshold is an effective consequence of coarse estimates and is not claimed to be optimal.

## 6. Small certificate, limitations, and the next required compensation

No finite scan establishes the eventual negative sign. The accompanying script instead checks the multiplicity decomposition at the single prime `p=5`, where the complete larger group is actually positive:

\[
U_5=\frac{127}{26880},\qquad
V_5=\frac7{450},\qquad
T_5=-\frac{59}{4500},\qquad
\Xi_5=\frac{14453}{2016000}>0.
\]

This confirms why the current theorem has an eventual qualification: the smaller subgroup retaining both `1,5` is negative, while allowing the retained one to change can compensate it at this small prime. The universal estimates prove that this compensation becomes inadequate for sufficiently large primes.

`four_cycle_prime_part_certificate.py` verifies the ten group partitions directly from the weighted divisor definition, checks both ordered-sum multiplicity identities, and verifies the canonical lcm parametrization for the 45 ordered positive triples summing to 11. It also checks the integer inequalities in the explicit threshold calculation. The script writes `four_cycle_prime_part_certificate.json`. These are small arithmetic checks of the proof's interfaces, not evidence extrapolated to large primes.

If

\[
R'_p=\sum_{\substack{\lambda\vdash3p+1,\ \ell(\lambda)=4\\
p\text{ does not occur as a part}}}
\frac{\mathcal M_{3p+1}(\lambda)}{z_\lambda},
\]

then `Q_{4,3p+1}=R'_p+Xi_p`. Nonnegativity of this complete four-cycle sum would require `R'_p>=-Xi_p`; in particular, `R'_p>5/(64p)` in the explicit range. Moreover, by (1), the amount needed from outside the prime-part class is asymptotic to `1/(6p)` along primes.

A broader grouping could still supply this compensation. The present proof neither rules it out nor establishes a uniform sign for `Q_{4,n}`. Other full-partition classes can also have positive common greatest common divisor and the additional negative local type identified in the preceding obstruction report; those remain part of the unrestricted problem.

### Source binding

- `LOG_MOMENT_REDUCTION.md`: SHA256 `6fbc2791fe7355a791dbd7a049ad5f3facd587e774e6f16c4ae7950a03b0e17f`.
- `FOUR_CYCLE_REDISTRIBUTION_OBSTRUCTION.md`: SHA256 `044487d27759473741cbf44a14f6c6404c31b008087b7dbabc8b85cf2e833f89`.
- `explore_groups.py`: SHA256 `7aae303d95d216cb859ccdfd8d059f53ac0bc97a5cababbda1dc6d5963d13e15`.
- `certificates.py`: SHA256 `61089525de5d9af9f15d65cd1927253ab4522a0e42939999f34ce66faeac5433`.

The proof uses only the displayed finite normalization and elementary arithmetic and real-variable bounds. It adds no claim about the current literature status of the full conjecture.
