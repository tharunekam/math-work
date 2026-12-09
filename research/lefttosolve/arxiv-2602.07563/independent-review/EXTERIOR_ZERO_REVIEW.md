# Review and sharpened exterior estimate

I checked [the exterior bound and half-plane count](../exterior-zero-free.md) at SHA-256 `98c11d7339e5744405311fef862150069ac724bfa1a3abb1d9f0683c99159c2e`. The Bonferroni comparison identifies the leading coefficient exactly. If the optimum cost is a minimum over matchings, its negative exponential is the maximum of the corresponding weights. Each distinct pair of matchings uses at least $k+1$ edges jointly. The geometric mean of the two weights therefore has expectation $O_{m,n,k}(s^{-k-1})$, including overlaps. The sum of all single expectations bounds the maximum from above for every $s>0$. With $R=mn/k$ this gives both
$$
 A_0=\lim_{s\to\infty}s^kF(-s)=|\mathcal M|R^{-k}>0,
 \qquad F(-s)\le A_0s^{-k}.
$$
The path expansion has $k\le L\le2k-1$ positive holdings and $1/k\le\alpha\le1$. Hence $A_0$ is also the sum of $p\prod_h\alpha_h^{-1}$ over paths of length exactly $k$. I checked the positive coefficient bound and the original exterior comparison against these statements. The tilted Jensen estimate in each half-annulus is uniform at all radii: its center $1-r$ is always below one and the tilted scales remain in $[0,1]$. The [cleared-polynomial center bound](CLOSED_DISK_LOCAL_JENSEN.md) includes any cancellation at $u=1$. Combining the two estimates verifies the stated $O(k\log(2k))$ count in the closed half-plane $\Re u\le1$.

A direct comparison with the transform on the real axis improves the exterior radius. Let $v=|s|>2k$. For a length-$L$ path put $a_\gamma=p_\gamma\prod_h\alpha_h^{-1}$, $j=L-k$. Its contribution to $s^kF(-s)$ is
$$
 a_\gamma s^{-j}\prod_h(1+1/(s\alpha_h))^{-1}.
$$
For $j=0$ subtract its leading constant and use the absolutely convergent product of geometric series. The error in its product is at most $\prod_h(1-1/(v\alpha_h))^{-1}-1$. For $j>0$ the absolute product bound has no subtractive term. Summing yields
$$
 \left|s^kF(-s)/A_0-1\right|
 \le \frac{v^k}{A_0}\sum_\gamma p_\gamma\prod_h(v\alpha_h-1)^{-1}-1
 \le \frac{v^k}{A_0}F(-(v-2k))-1
 \le \left(\frac{v}{v-2k}\right)^k-1 .
$$
The middle inequality uses $v\alpha-1\ge1+(v-2k)\alpha>0$ from $\alpha\ge1/k$. Consequently every numerator zero satisfies
$$
 |u|\le \frac{2k}{1-2^{-1/k}}\sim \frac{2}{\log 2}k^2.
$$
For $k\ge2$ the simpler strict bound $|u|<4k^2$ follows from $(1-1/(2k))^k>1/2$ by strict Bernoulli. All poles of the original denominator lie in $[1,k]$, so the same exterior conclusion applies to the cleared polynomial. For $k=1$ it is constant.
