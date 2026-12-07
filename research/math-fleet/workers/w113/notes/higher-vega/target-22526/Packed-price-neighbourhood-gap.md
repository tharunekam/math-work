# A dimension-independent quantitative saving from disjoint neighbourhoods

Let $G$ be a finite triangle-free graph with nonnegative real weights totalling one. Work on its occupied vertices. Fix any maximum-weight independent set $I$ of mass $a$, where $3/8\le a\le2/5$, and put $h=1/2-a$. Write $\beta$ for the least unordered energy of a half. For each occupied outside site $y$, record its actual neighbourhood pattern $P_y=I\cap N(y)$ and price $p_y=w(P_y)$. Each observed pattern is nonempty by maximality of $I$.

Call an observed pattern $P$ **packed** for this statement if two disjoint observed outside patterns are both contained in $P$, or two such patterns are both contained in $I\setminus P$. Let $u$ be the lesser of $h$ and the smallest total outside mass of any observed pattern. Sites with the same pattern count together. Let $d$ be the smallest distance $|a/2-w(P)|$ over the observed patterns that are not packed, with $d=+\infty$ if all are packed. Define $q=\min(u,2d)$. Then

$$
\beta\ \le\ \frac{ah}{2}-\frac{q^2}{108}.
$$

In particular every weighting with $q>0$ and $2/5-a\le 5q^2/81$ has a genuine half of cost strictly less than $1/50$. The hypothesis is checkable from the actual graph and weights without fixed ambient dimension. One sufficient structural variant is that every nonsingleton, non-cosingleton observed pattern is packed. In that case it is enough that each coordinate in the owner be at most $a/2-q/2$ and every observed outside pattern have total weight at least $q$, with $0<q\le h$. No lower bound on each individual's weight is necessary when several sites have the same neighbourhood in $I$.

## Cheap classes and the quantitative estimate

The elementary bound at $q=0$ is the ordinary large-independent-set inequality. Assume $q>0$. If an observed pattern has price at most $h+q/4$, its entire outside class is independent because it shares a common occupied neighbour in $I$. Start the half at $I$ and add as much of that class as possible up to mass $h$. This adds mass $z\ge q$ and costs at most $(h+q/4)z$. All further additions at current marginal cost at most $h$ may proceed exactly as in the usual greedy proof. Compared with adding this first class at price at most $h$, the one extra term in the cost bound is at most $qz/4$. The proof only uses subsequent marginal prices and the new total chosen mass. The prescribed initial class can be filled in any order since it is independent.

For completeness, if the half is completed during these additions, its cost is at most $h^2+qz/4$. The baseline saves $h(a/2-h)\ge h^2/2$ over the first term since $a\ge3/8$. Otherwise, let $v$ denote the resulting starting-set mass for the usual two continuations. Then $v-a\ge z$. Without the initial surcharge their two quadratic upper bounds $V(v),U(v)$ coincide at $ah/2$ when $v=a$. Their derivatives there are $3/4-2a\le 0$ and $(1-3a)/2\le-1/16$, and their second derivatives are respectively $-1$ and $-3/8$. Hence the first saves at least $(v-a)^2/2$ and the second at least $(v-a)/16\ge z^2/2$, since $z\le h\le1/8$. In each of the three cases the remaining saving after the surcharge is at least $z^2/2-qz/4\ge q^2/4$. [Physical derivation of both continuations](https://github.com/tharunekam/math-work/commit/3ebb644452e98f04f7b61dc26189ac304fae6f96) · [Original large-independence estimate](https://arxiv.org/pdf/2104.09406)

It remains to consider the case where every outside price exceeds $h+q/4$. For a packed pattern, the side containing the two disjoint observed patterns has mass strictly larger than $2h+q/2\ge a/2+q/2$. Its complementary side is strictly below $a/2-q/2$. By definition, every unpacked pattern also has distance at least $q/2$ from $a/2$. Thus the price interval $(a/2-q/2,a/2]$ contains no outside mass. In the quantitative neighbourhood theorem take $\varepsilon=q/2$ and $\lambda=h$. It gives a saving of at least
$$
\frac34\left(\frac{qh}{2a+q}\right)^2\ \ge\ \frac{q^2}{108},
$$
because $h\ge1/10$ and $2a+q\le 2a+h=a+1/2\le9/10$. This proves the claimed bound. Finally, at $a=2/5-x$ the baseline equals $1/50+3x/20-x^2/2$. If $x>0$ and $x\le5q^2/81$, the first-order surplus is at most $q^2/108$ and the remaining quadratic is strictly negative. At $x=0$ the explicit saving is already strict. [Quantitative weighted neighbourhood theorem](https://github.com/tharunekam/math-work/commit/8d998787c157aaa33ccb7412f683548e5b891a57)

## Original higher Vega applications

On the full original Vega graphs of indices 3 through 8, respectively 24, 33, 42, 51, 60, and 69 of their inclusion-maximal independent sets have every potentially tied nonsingleton/non-cosingleton pattern packed. On each such maximum-weight owner, the preceding structural variant gives a concrete strip below $2/5$. The six remaining owner possibilities in each of those graphs still obey the graph-independent formula using their actual unpacked prices. The separate integer certificates give strictness at exactly $2/5$ for all full-positive owners of indices 3 through 8. The sixteen-site theorem additionally covers arbitrary zero coordinates. [Exact sixteen-site result](https://github.com/tharunekam/math-work/commit/785ca35c7d2e27be79102205e04439d65a4b4a3a) · [Five higher full-positive results](https://github.com/tharunekam/math-work/commit/e2a266a80cfd5b7ca5529a0d027ce78a57a9d17a)
