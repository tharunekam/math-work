# Square-free edge events along mixing coordinate flips

Let commuting measure-preserving involutions $R_i$ and measurable
edge events $X_i$ satisfy $R_iX_i=X_i$ and

$$
 \mu(X_i\cap R_jX_i\cap X_j\cap R_iX_j)=0\qquad(i\ne j).
$$

Suppose a sequence of distinct coordinates is mixing on the probability
space in the following precise two-point sense: for every pair of
measurable events $D,E$, along that sequence

$$
 \mu(D\cap R_iE)\longrightarrow\mu(D)\mu(E).
$$

**Theorem.** The edge probabilities along this sequence have limsup at
most one half. This hypothesis concerns only the coordinate flips in
the sequence; it places no independence assumption on the edge events.

**The limiting weighted pairs.** Choose a subsequence with edge
probabilities tending to their limsup $p$ and set $f_i=\mathbf1_{X_i}$.
We may work on the countably generated factor spanned by all translates
of all $X_i$ under the countable group of involutions. It contains
every event in the square-free constraints and inherits the mixing
assumption.

For a bounded function $H$ on pairs, consider

$$
 L_i(H)=\int H(x,R_i x)f_i(x)\,d\mu(x).
$$

On rectangle indicators from a countable generating algebra, pass to a
further subsequence where all these numbers converge. The analogous
unweighted functionals converge to product measure on every step
function from the rectangle algebra by mixing. Since $0\le f_i\le1$,
for each such step function $H$ the limit of $L_i(H)$ has absolute
value at most $\int|H|\,d(\mu\otimes\mu)$. These step functions are
dense in $L^1(\mu\otimes\mu)$. The continuous extension is therefore
integration against a function $0\le W(x,y)\le1$. For any measurable
rectangle, the same convergence to the integral against $W$ follows
by approximating its two sides in measure. The resulting error in the
weighted functionals is at most the sum of the two approximation
errors, by measure preservation. We only require this convergence on
rectangles.

Because $R_i$ is an involution and $R_if_i=f_i$, exchanging $x$ and
$R_i x$ preserves each weighted pair measure. Thus $W$ is symmetric.
Set $f(x)=\int W(x,y)\,d\mu(y)$. Testing rectangles with second side
the whole space gives $f_i\rightharpoonup f$ in $L^2(\mu)$ along the
same subsequence. In particular $\int f\,d\mu=\iint W\,d\mu^2=p$.

**The square inequality.** Fix an index $k$ in the subsequence.
For $i\ne k$ the set $S=X_k\cap R_iX_k$ is invariant under $R_k$ by
commutativity and $R_kX_k=X_k$. On $S$, square-freeness gives
$f_i+R_kf_i\le1$. Therefore
$2\int_S f_i\,d\mu\le\mu(S)$. Taking the limit in $i$ gives

$$
 2\iint W(x,y) f_k(x)f_k(y)\,d\mu(x)d\mu(y) \le \mu(X_k)^2.
$$

Now $f_k\otimes f_k$ converges weakly to $f\otimes f$ on product
space. On a test rectangle its two integrals factor, and boundedness
gives the assertion for general $L^2$ tests by density. With $W$ as
test, the resulting inequality is

$$
 2\iint W(x,y) f(x) f(y)\,d\mu(x)d\mu(y)\le p^2.                    \tag{1}
$$

**The three-edge path inequality.** Assume $p>0$ and put the
probability density $W/p$ on $(x,y)$. Both marginals have density
$f/p$. Points where $f=0$ have zero marginal probability. For
$Z=f(x)f(y)$, Cauchy–Schwarz gives

$$
 \mathbb E[Z^{-1/2}]
 \le\sqrt{\mathbb E[1/f(x)]\,\mathbb E[1/f(y)]}
 =\mu(\{f>0\})/p \le 1/p .
$$

By Jensen, $(\mathbb E Z)^{-1/2}\le\mathbb E[Z^{-1/2}]$. Thus
$\mathbb E Z\ge p^2$ and $\iint W(x,y)f(x)f(y)\,d\mu^2\ge p^3$.
Combined with (1) this gives $2p^3\le p^2$, or $p\le1/2$.
The case $p=0$ is immediate.

For example, an iid process indexed by the group
$\bigoplus_i\mathbb F_2$ with the ordinary shifts by its distinct
basis vectors has this mixing property. For cylinder events depending
on finitely many variables, their coordinate sets and the translated
coordinate sets are disjoint eventually. Approximation by cylinder
events gives the property for all measurable events and for any
shift-equivariant measurable factor. The theorem therefore applies
to square-free edge assignments on these systems.

A general invariant law for a limit of finite cube graphs need not
have mixing coordinate flips. The compact-action result and the
mixing result provide two sufficient conditions on such a law.
