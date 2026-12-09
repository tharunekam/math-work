# A four-face bound for paired coordinate directions

Let $G\subset Q_{2m}$ be square-free and suppose its mean degree is at least $m$. Fix any perfect matching of the $2m$ coordinate directions into $m$ pairs. At a uniformly chosen odd-parity vertex let $M$ count pairs with precisely one retained edge. For $X$ the degree at a uniform vertex of either parity,

$$\mathbb E(X-m)^2\le \frac m2+3m\mathbb E M,\qquad \frac{D}{2^{2m}}\le\frac{3m}{2}\mathbb EM.$$

Consequently a perfect pairing with $\mathbb EM=o(m)$ gives a subquadratic defect bound. In particular, if every pair has zero or two retained edges at every odd vertex then $D\le0$. There is no condition on interactions between different pairs or on the complexity of the odd-side choices. Either side of the bipartition can play the role of the odd side.

**Full stars inside a coordinate face.** For any $k$ specified axes the probability, on the odd side, that all $k$ are retained is at most $1/k$. In each $k$-face, two odd vertices with all $k$ edges at both vertices cannot share a neighbor within the face. Otherwise their distance is two and their other common neighbor completes a square. Thus their sets of $k$ even neighbors are disjoint among the $2^{k-1}$ even vertices. Apply this with two axes and with the four axes of any two matched pairs.

**Odd-side moment.** Let $T$ count doubly retained pairs on that side. The bounds just proved are $\mathbb ET\le m/2$ and $\mathbb ET^2\le\mathbb ET +m(m-1)/4$. The mean degree is the same on both parities since every edge has one endpoint in each. Write it as $m+\mu$ with $\mu\ge0$. The degree on the odd side is $2T+M$, giving $2\mathbb ET=m+\mu-\mathbb EM$. For $U=2T-m$ this yields

$$\mathbb EU^2\le m+2(m-1)(\mathbb EM-\mu)\le m+2m\mathbb EM.$$

Also $T+M\le m$, so $2UM+M^2\le2mM$. The odd-side contribution is therefore $\mathbb E_{\rm odd}(X-m)^2\le m+4m\mathbb EM$.

**Even-side moment.** Let $T'$ count doubly retained pairs at an even vertex $v$. For each such pair $i,j$, at least one of its odd neighbors $v^i,v^j$ has just one of the paired edges. Otherwise all four edges of the square would be present. Charge the double pair at $v$ to one such odd neighbor. For a given odd vertex and mismatched pair there is a unique retained edge from that pair and therefore a unique even endpoint to which this charge could belong. Summation gives $\mathbb E T'\le\mathbb E M$. Now $Y=X-m$ on the even side satisfies $|Y|\le m$ and $Y_+\le T'$, so

$$\mathbb E_{\rm even}Y^2\le m\mathbb E_{\rm even}|Y|=m(2\mathbb E_{\rm even}Y_+-\mu)\le2m\mathbb EM.$$

Averaging the two parities gives the first inequality. The degree identity $2D/2^{2m}=\mathbb E(X-m)^2-m/2$ gives the second.

**Limit of the criterion.** The audited square-free regular cores in dimensions $4^t$ are strictly above half density and are star optima. In each coordinate square, the product of its four edge signs is $-1$. The two incident sign products at opposite corners consequently have product $-1$. On either parity there is exactly one mismatched corner among the two corners of every such square. For every fixed axis pair its odd-side mismatch probability is therefore $1/2$, so *every* perfect pairing has $\mathbb E M=m/2$. These cores have $D=0$. They show that density and star optimality do not guarantee a useful pairing. [Audited construction and star proof](../erdos86-density-star/no-uniform-linear-defect.md)
