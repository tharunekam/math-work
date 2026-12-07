# Individual power cutoffs for the larger endpoint

For an infinite Sidon set $S\subseteq\mathbb N$, each represented positive difference $d$ has a unique increasing pair $a_d<b_d$ with $b_d-a_d=d$. For integers $m\ge1$, let $E_m(W)$ count the differences $0<d<W$ satisfying the strict integer inequality
$$
b_d^m<d^{m+1}.
$$

If the increasing enumeration of $S$ satisfies $a(2^j)\le D(j+1)4^j$ at every dyadic rank, $E_m(W)/W$ has positive lower limit for every fixed $m$. Consequently, if this lower limit vanishes for even one $m\ge1$, the registered Erdős 1191(i) lower limit for $S$ is zero. Since $b_d^m<d^{m+1}$ means $b_d<d^{1+1/m}$, a counterexample would need positive lower density under every fixed superlinear power $d^{1+\varepsilon}$. The bound depends on the chosen exponent. [Power endpoint count](PowerEndpointDensity.lean) · [Registered lower-limit conclusion](PowerEndpointCase.lean)

## Proof from the finite difference budget

Fix $D,m$. For large $k$, put
$$
P=4^{2mk},\qquad W=(D+1)(3mk+1)P,\qquad T=W4^k.
$$
For $0\le r\le k$, the rank cap places at least $2^{2mk+r}$ marks below $W4^r$. Apply the block difference budget to $F=S\cap[0,T)$. Write $B=|F|$ and let $\Delta$ count its represented positive differences below $W$. The budget gives
$$
(k+1)P\le4B+8\Delta.
$$

Eventually $2(D+1)(3mk+1)\le4^k$. With $Q=4^{2k}$, this gives $2T\le PQ$, where $Q^m=P$ and $Q\le P$. Thus $2T\le P^2$ and $T^m\le P^{m+1}$. Distinct positive differences in $F$ give $B(B-1)\le2T$, so $B\le2P$. For every counted difference $d>P$, its upper endpoint lies below $T$, hence
$$
b_d^m<T^m\le P^{m+1}<d^{m+1}.
$$
Discarding labels at most $P$ gives $\Delta\le P+1+E_m(W)$. For $k\ge47$, the two estimates imply $(k+1)P\le16E_m(W)$.

At these widths, $W\le16(D+1)(3m+1)E_m(W)$. The widths increase, and their consecutive ratio is at most $(3m+1)4^{2m}$. Monotonicity of $E_m$ therefore gives $W\le16(D+1)(3m+1)^2 4^{2m}E_m(W)$ at every sufficiently large integer width. [Integer scale bounds](PowerEndpointScales.lean)

## Relation to the localized estimate and the threshold example

Under the eventual growth hypothesis $|S\cap[0,t)|\ge c\sqrt{t/\log t}$ with $c>0$, equation (6) of the localized estimate gives a sharper numerical bound. Put $\gamma=1+1/m$ and choose $1<\alpha<\beta<\gamma$. The differences with $d^\alpha<a_d<d^\beta$ have lower density at least $c^2\log(\beta/\alpha)/(6\log4)$. For all large such $d$, $b_d=a_d+d<d^\beta+d<d^\gamma$. Taking $\alpha\downarrow1$ and $\beta\uparrow\gamma$ gives
$$
\liminf_{W\to\infty}\frac{E_m(W)}{W}\ge\frac{c^2\log(1+1/m)}{6\log4}.
$$
This constant follows from the paper estimate. [Localized difference density, equation (6)](localized-difference-density.md)

In the quadratic-block perfect difference set, every positive difference occurs, and the square cutoff $m=1$ has positive lower density even after multiplying $d^2$ by an arbitrary fixed positive constant. For every $m\ge2$, the corresponding lower density is zero while the upper density is at least $1/16$. Thus the finer power criterion detects the zero critical lower limit in this example, despite the positive proportions along infinitely many widths. [Endpoint threshold and block construction](EndpointThreshold.md)
