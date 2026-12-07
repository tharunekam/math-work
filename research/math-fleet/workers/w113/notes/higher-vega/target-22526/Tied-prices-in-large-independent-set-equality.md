# A necessary linear structure for equality in the large-independent-set half bound

Let $G$ be any finite triangle-free graph with normalized nonnegative real weights. Write $m$ for the least unordered half energy and let $a$ be the maximum independent-set mass, with $3/8\le a<1/2$. Fix **any** maximum-weight independent set $I$. Put $h=1/2-a$ and let $p_y=w(N(y)\cap I)$ be the price of an outside vertex.

**If $m=ah/2$, then some positive-weight $x\in I$ has at least $h$ outside neighbour mass entirely at the exact price $a/2$.** Every occupied outside vertex has price strictly greater than $h$. One optimal half consists of all of $I$ and a subweight of mass $h$ on those tied-price neighbours of $x$. At $a=2/5$, equality in the sparse-half inequality therefore requires at least $1/10$ of neighbours simultaneously incident to $x$ and having $I$-neighbourhood of mass exactly $1/5$. All these assertions apply to each choice of maximum independent set.

The following quantitative version measures a failure of that equality condition. Suppose every occupied outside price exceeds $h$, and let $0<\varepsilon\le a/2$. Define
$$
T_\varepsilon=\{y\notin I:a/2-\varepsilon<p_y\le a/2\},\qquad
\lambda=\left(h-\max_{x\in I,\ w_x>0}w(N(x)\cap T_\varepsilon)\right)_+ .
$$
Then
$$
m\le\frac{ah}{2}-\frac34\left(\frac{\varepsilon\lambda}{a+\varepsilon}\right)^2.
$$
If there is an occupied outside site with price at most $h$ and mass $\gamma$, put $z=\min(\gamma,h)$. In that case $m\le ah/2-z^2/2$. Both statements allow arbitrary real capacities and give an actual half.

## Proof

The greedy part of the large-independent-set argument starts by adding the entire affordable site or filling the half. Its marginal price stays fixed because there is no loop. If it fills the half, the gain from $ah/2$ is at least $h(a/2-h)\ge h^2/2$, since $a\ge3/8$. Otherwise continue adding affordable sites until a half is complete or all remaining occupied prices exceed $h$. If its mass is $u<1/2$ at this stop, the two original analytic continuations have upper bounds $V(u)$ and $U(u)$ as explicitly derived in the physical-price paper. Both equal $ah/2$ at $u=a$. Their first and second derivatives at the left endpoint are respectively $3/4-2a\le0,-1$ and $(1-3a)/2\le-1/16,-3/8$; their second derivatives are constant. As $u-a\ge z$ and $z\le1/8$, each gains at least $z^2/2$. These constructions use only triangle-freeness, the independent-set maximum and the initial cheap site. The finite physical incidence restrictions are needed only in the subsequent stronger five-coordinate bound. [Original triangle-free large-independence argument, §4.5](https://arxiv.org/pdf/2104.09406) · [Fully expanded bounds and signed identities](https://github.com/tharunekam/math-work/commit/3ebb644452e98f04f7b61dc26189ac304fae6f96)

Assume now that every outside price is greater than $h$. The high-price set with $p_y>a/2$ is independent, since any two of its vertices have a positive-weight common neighbour in $I$. Thus at least $2h$ outside mass has price at most $a/2$. Choose a subweight $D$ of precisely this mass with prices in $(h,a/2]$. For positive $x\in I$ let $E_x=N(x)\cap D$, an independent subweight.

If some $E_x$ has mass at least $h$, then at least $\lambda$ of it lies outside the price band $T_\varepsilon$. Select $h$ from $E_x$ using at least $\lambda$ of that outside-band mass. Adding it to $I$ gains at least $\varepsilon\lambda$ below $ah/2$. This dominates the claimed squared bound since $\varepsilon\lambda\le(a/2)h\le a^2/6$.

If every $E_x$ has mass less than $h$, sample $x$ proportionally to its mass in $I$, take $I$ and $E_x$, and fill uniformly on $D-E_x$ to finish the half. Writing
$$
X=\frac1a\sum_y D_y p_y=\mathbb E_x[w(E_x)],
$$
the squared calculation in the source gives expected cost at most $ah/2-3(h-X)^2/4$. Its only inputs are triangle-freeness for $E_x$, weighted Mantel on $D-E_x$, $h<p_y\le a/2$ for the second moment, and $\mathbb E[w(E_x)^2]\ge X^2$. Let $q$ be the $D$-mass outside $T_\varepsilon$. As $\sum D_y=2h$, one has $a(h-X)=\sum D_y(a/2-p_y)\ge\varepsilon q$. Each $E_x$ has mass at most $h-\lambda+q$ whenever $\lambda>0$. Averaging and eliminating $q$ yields $h-X\ge\varepsilon\lambda/(a+\varepsilon)$. The case $\lambda=0$ is the original weak inequality. This proves the quantitative bound.

At equality the first branch excludes every occupied cheap initial site. Since the graph is finite, choose $\varepsilon>0$ so small that the near-price band comprises exactly those occupied outside sites at price $a/2$. The quantitative bound forces $\lambda=0$. Thus some positive $x\in I$ has at least $h$ neighbour mass at that price. Those vertices are independent and each has identical marginal cost to the independent set $I$, giving an actual optimizer of the stated form.

A balanced five-cycle realizes the assertion: a maximum independent set consists of two nonconsecutive fifths and an adjacent site with price one fifth supplies the required tenth of another class. The conclusion also applies when $G$ has additional nonadjacent twins or zero-weight sites.
