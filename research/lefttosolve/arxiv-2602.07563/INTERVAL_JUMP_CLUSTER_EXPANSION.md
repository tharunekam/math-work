# A cluster expansion for the full transform on nonsaturated comparable boards

Let $Y=(mn/k)C$ for the minimum size-$k$ matching cost $C$ on the independent
unit-exponential board. Put $F(u)=\mathbb E e^{uY}$. Suppose $m>k$ and set
\[
 s_j=m-j,\quad w_j=\frac{mn}{k(n-k+j)},\quad W=w_1,\quad
 h=(m-k)/k,\quad H=\sum_{j=1}^k s_j^{-1},\quad B=1+\tfrac52 H .
\]
Define the explicit radius
\[
 R=\frac1W\min\left\{\frac14,\,
       \frac{e^{-B}}3\min(1,2h/5)\right\}.
 \tag{1}
\]
On $|u|\le R$ the full physical transform has an absolutely convergent
connected-graph expansion for the logarithm with value zero at the origin,
and $|\log F(u)|\le [1+\log(4/3)]k$. In particular
\[
 F(u)\ne0,\qquad
 |\kappa_d(Y)|\le [1+\log(4/3)]\,k\,d!\,R^{-d}\quad(d\ge1).
\]
When $(1+\epsilon)k\le m\le Lk$ and $n\ge(1+\epsilon)k$, (1) gives
a positive radius depending only on $\epsilon,L$: use $H\le1/\epsilon$,
$h\ge\epsilon$, and $W\le L(1+1/\epsilon)$. In particular on **every**
$m=n=2k$ board one can use $R_*=e^{-7/2}/30$. Transposition is available
before imposing these hypotheses. The comparison with the earlier
[uniform shrinking disk](uniform-complex-tilt.md) concerns its rank
dependence on this subfamily. This result does not reach $|u|<1$.

## Condition on the physical stage clocks

Use the [physical death queue](all-dimensions-fixed-order-traces.md).
There are independent horizon times $T_j\sim\operatorname{Exp}(s_j)$, one
new rate-one particle at the start of each stage, and independent particle
lifetimes. A surviving particle earns $w_j$ per unit time in stage $j$,
and payment ends after the last horizon. Condition on all the $T_j$.
For a particle born in stage $i$ let $X_i$ be its conditional transform,
and put $X_{k+1}=1$. Conditional independence gives $F=\mathbb E\prod_iX_i$.
Set $a_j=1-u w_j$, $K_j=1/a_j$ and $K_{k+1}=1$. Integrating over the
first lifetime gives
\[
 X_i=K_i+(X_{i+1}-K_i)e^{-a_iT_i}.
\]
Thus each birthplace either contributes the constant $K_i$ or chooses one
interval $I=(i,j)$ covering stages $i,\ldots,j-1$, $i<j\le k+1$.
After division by $\prod K_i$ the activity of that interval is
$z_{ij}=(K_j-K_{j-1})/K_i$. Indeed the telescoping formula is
\[
 X_i/K_i=1+\sum_{j=i+1}^{k+1}z_{ij}
                 \exp\!\left(-\sum_{\ell=i}^{j-1}a_\ell T_\ell\right).
\]
If a configuration of chosen intervals covers stage $\ell$ exactly
$N_\ell$ times, averaging gives $\prod_\ell s_\ell/(s_\ell+a_\ell N_\ell)$.
This is a finite representation of the entire transform. For $q=|u|W\le1/4$,
$\Re a_\ell\ge3/4$, $|a_\ell|\le5/4$. Taking $w_{k+1}=0$, the profile
is nonincreasing and the sum of its successive differences after $i$ is
$w_i$. Hence, for every birthplace,
\[
 \sum_{j>i}|z_{ij}|
 \le\frac{1+q}{(1-q)^2}|u|w_i\ \le\ 3q=:\lambda .
 \tag{2}
\]

## A gas of intervals and horizon jumps

Represent a horizon by points $(\ell,t)$ with measure
$\nu_\ell(dt)=e^{-s_\ell t}dt/t$, first restricting to $t\ge\eta>0$.
Distinct interval choices with the same birthplace have pair factor zero
(this includes repetitions of the very same choice in the gas).
An interval covering $\ell$ and a jump $(\ell,t)$ have pair factor
$e^{-a_\ell t}$. All other pair factors equal one. The interval measure has
the discrete complex masses $z_{ij}$, and the jump measure is $\nu_\ell$.
Write each pair factor as $1+\zeta$. These factors have modulus at most one.

Let $Z_\eta$ be the grand partition function, summed over ordered point
lists with factor $1/N!$. For a fixed allowed interval configuration,
summing freely over jump points and dividing by the empty Poisson
normalization gives
\[
 e^{-\sum_\ell\nu_\ell([\eta,\infty))} Z_\eta
 =\sum_{\text{allowed intervals}}\ \prod z_{ij}
 \exp\!\left(\sum_\ell\int_\eta^\infty
        (e^{-N_\ell a_\ell t}-1)e^{-s_\ell t}\,\frac{dt}{t}\right).
 \tag{3}
\]
The interval sum is finite. As $\eta\downarrow0$, the stage integral tends
to $\log[s_\ell/(s_\ell+N_\ell a_\ell)]$ with its branch continued from
zero occupation. This follows by integration in a real parameter increasing
from 0 to $N_\ell$ and then integration of the exponential in $t$.
Consequently the left side of (3) tends to $F/\prod K_i$.

## Absolute convergence with a rank-independent criterion

Use Theorem 1, equations (3) and (4), in Daniel Ueltschi,
[Cluster expansions and correlation functions](https://arxiv.org/pdf/math-ph/0304003).
For finite complex activity measure $\mu$ and $|1+\zeta|\le1$, it suffices
to give nonnegative $b$ satisfying
$\int |\zeta(x,y)|e^{b(y)}d|\mu|(y)\le b(x)$ and
$\int e^b\,d|\mu|<\infty$. The theorem identifies the partition function
with the exponential of the absolutely convergent connected-graph sum.
Its bound with one vertex fixed is $e^{b(x)}$, including the single vertex.

Take $b(I)=B$ for intervals and $b(\ell,t)=v t$ for jumps, where
$v=(5/4)k\lambda e^B$. Equation (1) implies
$\lambda e^B\le\min(1,2h/5)$ and hence $v\le(m-k)/2$.
For $\Re a\ge0$ the identity
$1-e^{-at}=\int_0^t a e^{-a x}\,dx$ gives $|1-e^{-at}|\le(5/4)t$ here.
A jump interacts with intervals from at most $k$ birthplaces, so (2) bounds
its weighted interaction integral by $(5/4)t\,k\lambda e^B=vt$.
For an interval the competing choices at its birthplace contribute at most
$\lambda e^B$. Its interactions with jumps contribute at most
\[
 \tfrac54\sum_{\ell\ {\rm covered}}\int_0^\infty
                  e^{-(s_\ell-v)t}\,dt
 \le\tfrac52\sum_{\ell=1}^k s_\ell^{-1}.
\]
The total is at most $B$. The truncated measure has a finite exponential
integral since $v<s_\ell$ for every stage.

Subtract the one-jump terms from the connected expansion of $\log Z_\eta$;
these are exactly the normalization in (3). Every remaining connected
term has at least one interval, as jumps have no mutual interaction.
The sum of absolute integrated connected terms is at most
$\sum_{i,j}|z_{ij}|e^B\le k\lambda e^B$: distinguish any interval vertex
and apply the theorem's fixed-vertex estimate, counting a term once for
each possible distinguished interval. This bound does not depend on the
cutoff. As $\eta$ decreases the domains in the corresponding absolute
integrals increase, so the connected sum including arbitrarily small jumps
converges absolutely by monotone convergence on absolute values. Equation
(3) now gives the claimed exponential identity for the actual $F$.
The homogeneous connected series vanishes at $u=0$ after the subtraction.

For the logarithm branch, the cutoff expressions are analytic inside the
radius, using the connected expansion on strictly smaller disks.
Equivalently, their normalized partition functions converge locally
uniformly to $F/\prod K_i$ by the finite interval formula (3).
The bounded normalized logarithms form a normal family, and every
subsequential limit has exponential $F/\prod K_i$ and value zero at
the origin. The limit is unique. The interval-root bound and
$|\sum_i\log K_i|\le-k\log(1-q)$ give the stated logarithm bound.
Cauchy's estimate on disks tending up to $R$ gives the all-order
cumulant bound.

The signed interval activities and the connected-graph coefficients
may be complex. The zero-free certificate comes from absolute convergence.
Small activity in (2) is essential to the demonstrated parameter range.
In particular the factors $1/(1-u w_j)$ can individually have poles
inside the full unit disk outside that range. Extending this representation
through those poles, or proving full-disk convergence there, requires
a different normalization or estimate.

## Exact replay of the interval identity

The [standalone checker](check_interval_jump_expansion.mjs) enumerates
all interval choices at 324 rational real or complex evaluations across
54 integer boards with $1\le k\le5$. The total number of interval
configurations visited was 62,712. The resulting averages agreed exactly
with a separately implemented backward conditional holding recursion
for the full transform. Some test arguments lie outside (1) to check the
finite representation independently of the sufficient convergence bound.
The test uses Gaussian rationals and supplies no extrapolation in rank.
