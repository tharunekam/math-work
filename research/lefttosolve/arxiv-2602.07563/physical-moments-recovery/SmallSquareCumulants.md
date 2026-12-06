# Two adjacent cumulant suggestions on the small square boards

Wästlund’s §4.2, immediately following Conjecture 10, gives a possible log-concavity property for $\kappa_p/p!$ and proposes two quantitative bounds on perfect matching squares. The sign conjecture concerns $\kappa_p$ itself. The two adjacent suggestions have different outcomes already in small ranks.

## Factorial-normalized cumulants eventually have strict log-convexity

On the one-edge board the cost is a unit exponential, so $\kappa_p/p!=1/p$. For example $(1/2)^2<1\cdot(1/3)$, violating the usual log-concavity inequality. More generally, fix an integer board of rank one, two, or three. Let $R$ be the nearest pole of its rational transform in the original scale and $h$ its multiplicity. This is a positive real pole. All other distinct poles are farther from the origin; every zero is strictly farther as well, by Wästlund’s Proposition 15 for rank three and by the direct formulas at ranks one and two. His power-sum formula (35) implies, for some $\theta\in(0,1)$ depending on the board,
$$
 a_p=\kappa_p/p!=\frac{R^{-p}}{p}\big(h+O(\theta^p)\big).
$$
Consequently, for $p\ge2$,
$$
 \frac{a_{p-1}a_{p+1}}{a_p^2}
   =\frac{p^2}{p^2-1}\big(1+O(\theta^{p-1})\big)>1
$$
once $p$ is sufficiently large. This follows since $p^2\theta^{p-1}\to0$. The adjacent log-concavity suggestion therefore fails on every one of these boards at all sufficiently large orders.

## The perfect-square lower and upper bounds at ranks one through three

For a square of side $k$, set $H_p=k^p\kappa_p(C_{k,k,k})/(p-1)!$. The two proposed bounds are $k\le H_p\le2k$. For $k=1$, $H_p=1$, and for $k=2$ equation (35) gives $H_p=3-2^{-p}$. These settle both endpoint ranks at all orders.

For $k=3$ the normalized numerator at $t=3s$ is $1-(5/3)s+(8/9)s^2-(1/6)s^3$. The normalized denominator poles are $1$ with multiplicity five and $4/3$ with multiplicity one. Denote the power sum of the three reciprocal normalized zeros by $S_p$. The exact root bound proved in [RankThreeZeros.md](RankThreeZeros.md) gives $|S_p|<3(6/7)^p$. Thus
$$
 H_p=5+(3/4)^p-S_p .
$$
For $p\ge9$, $(3/4)^p+3(6/7)^p\le8719702667253/10578455953408<1$. This gives $4<H_p<6$. For $p=1,\ldots,8$ the exact values below lie strictly between 3 and 6:

| $p$ | $H_p$ | $p$ | $H_p$ |
|---|---|---|---|
| 1 | $49/12$ | 5 | $1193129/248832$ |
| 2 | $73/16$ | 6 | $530659/110592$ |
| 3 | $8185/1728$ | 7 | $172190585/35831808$ |
| 4 | $99233/20736$ | 8 | $2071320385/429981696$ |

The values follow by Newton’s identities, with $S_0=3$, $S_1=5/3$, $S_2=(5/3)^2-2(8/9)$ and $S_p=(5/3)S_{p-1}-(8/9)S_{p-2}+(1/6)S_{p-3}$ for $p\ge3$. This proves the published two-sided numerical suggestion on every square of sides one through three for every positive integer order. The normalized cumulants also satisfy $H_p\to5$ on the $3\times3$ board.

Johan Wästlund, *Moment generating functions in combinatorial optimization: Bipartite matching*, §4.2 and formula (35). [Original two suggestions](https://arxiv.org/html/2602.07563v1#S4.SS2).
