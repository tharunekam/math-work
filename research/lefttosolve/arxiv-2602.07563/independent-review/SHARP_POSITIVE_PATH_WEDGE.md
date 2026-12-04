# A zero-free wedge from finite positive holding paths

Let $F(u)$ denote the normalized queue continuation on an $m\times n$ board with $2\le k\le m,n$, where the original integral argument is $z=(mn/k)u$. The explicit queue expansion is a convex sum of products of $(1-a u)^{-1}$, with $0\le a\le1$ and at most $L=2k-1$ holdings per path. At every $u\ne1$ satisfying
$$
     |\arg(1-u)|<\frac{\pi}{2k-1},
$$
the continuation is nonzero. On the catalog disk the same statement applies to the registered exponential integral. In particular that integral is nonzero whenever $|z|<(mn/k)\sin(\pi/(2k-1))$.

Set $t=1-u$, $\theta=\arg t$ and $c=e^{-iL\theta/2}$. Each monomial $ct^j$ has positive real part for $0\le j\le L$. The denominator of each path is a product of the affine factors $(1-a)+at$. Expanding shows it is a positive linear combination of these monomials after multiplication by $c$; its unrotated polynomial coefficients sum to one. Thus its inverse has positive real part after multiplication by $c^{-1}$, since $\Re(v^{-1})=\Re v/|v|^2$ for $v\ne0$. The weighted mixture has the same strict separator. If $|u|<\sin(\pi/L)$, then $\Re t>0$ and $|\sin\theta|\le|1-t|=|u|$. This last inequality is the distance from $1$ to the line through $0$ and $t$, or follows by squaring from $|1-t|^2-\sin^2\theta=(|t|-\cos\theta)^2$. Monotonicity of sine on $[0,\pi/2]$ gives $|\theta|<\pi/L$.

Both constants are sharp within the class of positive holding mixtures of length at most $L\ge3$. Take $\theta=\pi/L$, $t=\cos\theta\,e^{i\theta}$ and $u=1-t$. Then $|u|=\sin\theta$ and $t^L=-(\cos\theta)^L=-b<0$. Combine an empty path of weight $1/(1+b)$ with a path of $L$ unit scales of weight $b/(1+b)$. Its transform is $(1+b/t^L)/(1+b)=0$. This example concerns generic path mixtures. The full matching disk remains open.
