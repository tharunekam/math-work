# A marked zero-free seed at every short queue prefix

Let $p$ be an integer with $0\le p\le m/48$. In the physical death
queue stop after the first $p$ finite horizons. At stage $i$ the horizon
has rate $s_i=m-i$, each living particle dies at rate one, and one newborn
arrives at the start of the stage. Let the reward rate per living particle
be any deterministic $w_i\ge0$ satisfying $i w_i\le m$. Write $Y_p$ for
the accumulated reward and $Q_p$ for the number of survivors at the cutoff.
Then the **actual joint marked transform**
\[
 E_p(y)=\mathbb E[e^{uY_p}(1+y)^{Q_p}]
\]
is nonzero whenever $|u|\le1/512$ and $|1+y|\ge1/2$. In particular it is
nonzero throughout the closed mark disk $|y|\le1/3$. The matching prices
$w_i=mn/[k(n-k+i)]$ satisfy the hypothesis whenever $n\ge k$ and $i\le k$,
including both saturation limits. The proof places no bound on any
individual $w_i$ independent of $m$. The empty prefix has transform one.

## An exact expansion that does not divide by a particle price

Write $x=1+y$, $a_\ell=1-u w_\ell$, and condition on all independent
horizon times $H_\ell\sim\mathrm{Exp}(s_\ell)$. Particle lifetimes are
independent rate-one exponentials. Factoring the contribution of one
particle born at $i$ according to its survival or its death stage gives
\[
 x\exp\left(-\sum_{\ell=i}^p a_\ell H_\ell\right)
 \left[1+\frac1x\sum_{j=i}^p H_j\int_0^1
          \exp\left(r a_j H_j+\sum_{\ell>j}a_\ell H_\ell\right)\,dr\right].
\]
Here $r$ is the fraction of stage $j$ remaining after its death. The
bracket follows by integrating the rate-one lifetime density. The mark
$x$ is paid precisely by a particle surviving the cutoff.

Multiply these factors over births. Each birth either makes no correction,
or chooses a death endpoint $j\ge i$ with variable $r\in[0,1]$. Define
\[
 t_\ell=s_\ell+\ell a_\ell=m-u\ell w_\ell,\qquad
 c_\ell=-a_\ell/t_\ell,\qquad z_j=(x t_j)^{-1}.
\]
For a configuration of endpoints let $d_\ell$ be the number ending at
$\ell$, and $N_\ell$ the sum of $1$ for endpoints earlier than $\ell$ and
of their variables $r$ for endpoints equal to $\ell$. Thus
$0\le N_\ell\le\ell$. Integrating the independent horizon times by the
integer Gamma integral gives
\[
 E_p(y)=x^p\prod_{\ell=1}^p\frac{s_\ell}{t_\ell}\ Z,\qquad
 Z=\sum_{\text{at most one endpoint per birth}}
 \int \prod_{\rm endpoints}(z_j\,dr)
      \prod_{\ell=1}^p d_\ell!\,(1+c_\ell N_\ell)^{-1-d_\ell}.       \tag{1}
\]
Indeed the exponent rate at stage $\ell$ is $t_\ell-a_\ell N_\ell$.
Its real part is at least $s_\ell-|u|\ell w_\ell>0$. All rates $t_\ell$
are nonzero. In particular (1) is regular when some $a_\ell=0$.

## Represent the factorials and the powers in (1)

At each target stage $j$, the factor $d_j!$ counts permutations of the
birth labels assigned to it. Split each permutation into disjoint cycles.
A correction particle $P$ of the resulting gas is a directed cycle on
$s=|P|\ge1$ distinct birth labels from $\{1,\ldots,j\}$, with common
target $j=j(P)$. Each label carries a variable $r\in[0,1]$ and an
additional variable $v\ge0$ with density $e^{-v}dv$. Let $T(P)$ be the
sum of its $v$'s. Define
\[
 L_\ell(P)=0\ (\ell<j),\qquad
 L_j(P)=\sum_{i\in P}r_i,\qquad L_\ell(P)=s\ (\ell>j).
\]
The sum of $L_\ell(P)$ over chosen cycles is $N_\ell$. Distinct cycles
overlapping in a birth label have hard-core interaction. The single-cycle
measure is its product of $z_j\,dr\,e^{-v}dv$ multiplied by
$\exp[-c_j L_j(P)T(P)]$. Between disjoint cycles the pair potential is
\[
 U(P,P')=c_{j(P)}L_{j(P)}(P')T(P)+c_{j(P')}L_{j(P')}(P)T(P').
\]
Consequently all $v$ integrals for cycles ending at $j$ give precisely
$(1+c_jN_j)^{-d_j}$. The extra factor $(1+c_\ell N_\ell)^{-1}$ for each
stage is represented by independent jump particles $(\ell,t)$ with measure
$e^{-t}dt/t$, no mutual interaction, and potential
$U(P,(\ell,t))=c_\ell L_\ell(P)t$. Restrict jump sizes initially to
$\tau\le t\le A$, $0<\tau<A<\infty$. Divide their grand partition function
by the free jump partition function. For any allowed cycle configuration
their contribution is then
$\exp[\sum_\ell\int_\tau^A(e^{-c_\ell N_\ell t}-1)e^{-t}dt/t]$.
This tends to the desired product when the cutoffs are removed.
A set of disjoint directed cycles is an unordered set of particles, so
the standard $1/n!$ in the grand partition function gives exactly the
permutation counts in (1).

## Verify the stable cluster criterion

Use Poghosyan and Ueltschi, [Theorem 2.1, Assumptions 1 and
2′](https://arxiv.org/pdf/0811.4281). These require stability with
one-particle function $b$ and the integral bound
$\int|\bar U(P,P')|e^{d(P')+b(P')}d|\mu|(P')\le d(P)$;
$\bar U$ is $1$ on hard-core conflicts and is the potential elsewhere.
Write
\[
 g_\ell=2|u|/\ell+2/m,\quad
 \kappa=\max_{\ell\le p}\ell g_\ell<1/20,\quad
 G_j=\sum_{\ell=j}^p g_\ell .
\]
Since $|t_\ell|\ge m(1-|u|)$, we have $|c_\ell|\le g_\ell$ and
$|z_j|\le9/(4m)$. Use $b(P)=\kappa T(P)$ and $b(\ell,t)=\kappa t$.
On a nonconflicting tuple, total coverage at stage $\ell$ is at most
$\ell$. Summing the possible attractive part of the pair potentials
at each cycle's $T(P)$ and at each jump's $t$ proves stability.
Tuples with a hard-core conflict have zero total Boltzmann factor.
The separate absolute value of the single-cycle self factor in its
measure is at most $e^{\kappa T(P)}$.

Set
\[
 d(P)=s(1/2+2G_j)+T(P)/8,\qquad d(\ell,t)=t/8 .
\]
For counting weighted cycles, the measure $e^{d+b}|d\mu(P)|$ is bounded
by a product at fixed labels and target. Including the self bound, the
$v$ density is dominated by $e^{-(1-1/8-2\kappa)v}dv$ per label.
The inverse rate is at most $4/3$. Integration of an additional $T(P)$
in this product envelope costs at most $(4/3)s$. The integrated envelope
per label is bounded by
\[
 \alpha_j=\frac6m(p/j)^{1/128}.
\]
In fact $G_j\le(1+\log(p/j))/256+2p/m$ and
$\exp(1/2+2/256+4/48)<2$. Multiplying by $9/(4m)$ and $4/3$ proves the
bound. In particular $j\alpha_j\le6p/m\le1/8$.

For a fixed birth label, cycles of length $s$ ending at $j$ and containing
it number at most $j^{s-1}$: fix that label as the first position of the
directed cycle. Their total integrated envelope over all targets is at most
\[
 \sum_{j=1}^p\frac{\alpha_j}{1-j\alpha_j}
 \le\frac87\,\frac{6p}{m}\frac{128}{127}<\frac16,
\]
using $\sum_{j=1}^p(p/j)^\theta\le p/(1-\theta)$. At a single target $j$,
summing instead over its possible distinguished labels shows that the
total length-weighted envelope of cycles ending there is at most
$j\alpha_j/(1-j\alpha_j)\le1/7$. The total $T$-weighted envelope
ending there is at most $4/21$. At stage $\ell$, the total coverage-weighted
envelope of all cycles is at most $\ell/6$: a contributing cycle
has target at most $\ell$ and all its labels are at most $\ell$.

For a rooted cycle $P$ at $j$, hard-core conflicts contribute at most
$s/6$. Its interactions with jumps contribute at most
$(5/4)sG_j$, since $1/(1-1/8-\kappa)<5/4$. Its interactions with other
cycles contribute at most
\[
   (4/21)sG_j+ g_j(j/6)T(P).
\]
The first term counts the other cycles' endpoint variables at each
stage covered by $P$, the second their coverage at $j$. Their sum with
the preceding bounds is below $d(P)$. At a rooted jump $(\ell,t)$,
the bound is $g_\ell(\ell/6)t\le\kappa t/6\le d(\ell,t)$.
The criterion therefore holds. The additional required integrability of
$e^{d+2b}$ holds on the jump cutoffs; cycle measures are finite there
even for unbounded $v$, since $1/8+3\kappa<1$.

After removing isolated free jumps, every connected graph contains a cycle
particle. Distinguishing such a vertex and using the theorem's fixed-root
estimate (2.9) under Assumption 2′ bounds the absolute log sum by
$\int e^{d+b}|d\mu(P)|\le p/6$. The bound is uniform in both jump cutoffs.
Upon taking $\tau\downarrow0$, $A\uparrow\infty$, the normalized partition
function converges to $Z$ in (1): for each allowed set the jump integral
gives the logarithm of $(1+c_\ell N_\ell)^{-1}$, and the cycles' endpoint
marks are integrable since $\Re(1+c_\ell N_\ell)\ge1-\kappa$. More explicitly
one can sum over the finite endpoint configurations and integrate their
$v$ variables first; for fixed $m,p$ the remaining jump factors are bounded
uniformly in the $r$ variables by integrating
$|e^{-c_\ell N_\ell t}-1|e^{-t}/t$ with $|c_\ell N_\ell|\le\kappa$.
Thus $|Z|\ge e^{-p/6}>0$, proving the marked seed.

The proof concerns short prefixes, including uniformly at both rectangular
saturation endpoints. Its use in a full-transform theorem requires a
separate propagation estimate for the stages after the cutoff.

## A finite exact replay without continuous integration

For an assignment of endpoints let $b_\ell$ count the endpoints at stages
strictly less than $\ell$. At each target stage the $r$ variables enter
only its own total coverage. Successive integration, or the finite
difference of the reciprocal function, gives
\[
 d!\int_{[0,1]^d}
 (1+c(b+r_1+\cdots+r_d))^{-1-d}\,dr
 =\frac{d!}{\prod_{h=0}^{d}(1+c(b+h))}.
\]
For example, to integrate successively use the difference of consecutive
inverse powers; the final partial-fraction sum of $1/(1+c(b+h))$ is the
displayed product. The identity at $c=0$ follows directly. Substituting
this formula in (1) gives an entirely rational endpoint enumeration
against which to check the original marked queue recursion.
