# First-return drift and necessary divergence at real centres

Root-proposed extension, independently reviewed. **PASS.** This paper addendum uses the positive-tree argument of Git blob 801079ec0ead7050bcc019bab60976647564732b and the strict right-fibre criterion (1) in blob 177efee12f60db2908df6577cf53f55c2f48fc24. Their original statements are unchanged.

Fix any real $0<x<1$. On squarefree positive integers $n$ with $d_n=\varphi(n)-xn>0$, set $A_n=\varphi(n)/d_n>1$ and $W_n=1/[d_n\log^2(2A_n)]$. Call $n$ eligible when $P^+(n)<A_n$, using $P^+(1)=1$. The series of $W_n$ over eligible nodes converges if and only if the series of landing weights $W_{nq}$ converges over immediate eligible-to-eligible edges with $0<q-A_n<\sqrt{A_n}$. If $F'_+(x)=r$ exists and $0<r<\infty$, **both series diverge**.

For a prime $q>P^+(n)$, the exact recursion is $d_{nq}=q d_n-\varphi(n)=d_n(q-A_n)$. A child is positive just when $q>A_n$. In that case $A_{nq}=A_n(q-1)/(q-A_n)$ and
$$
 \frac{W_{nq}}{W_n}=\frac1{q-A_n}
       \left(\frac{\log(2A_n)}{\log(2A_{nq})}\right)^2.
$$
The child is eligible just when also $q<A_n+\sqrt{A_n^2-A_n}$. At $q=A_n$ its defect is zero. All ratios, the ineligible potential, its drift and exit-reward estimates, and the unrestricted-prime far-edge Brun–Titchmarsh bound in the cited proof depend only on these identities, $A_n$, and the largest prime. None uses integrality or a lower bound of one on the positive defect. For fixed $x$ the exceptional eligible vertices with $A_n\le B$ are finite, since every prime of $n$ is $<B$; each individual $W_n$ there is finite. The root $1$ is positive and eligible. The compact-exception and compressed-depth summation therefore prove exactly the same equivalence. At $x=a/b$ in lowest terms the new $A_n$ is unchanged and the new $W_n$ equals $b$ times the original weight for the raw defect $b\varphi(n)-an$.

For a prime $p$ let $R_{p-}$ be the pre-$p$ Euler prefix and $M(p-)=\prod_{v<p}(1-1/v)$. The strict statistic is $K_p=p\Pr(x<R_{p-}<xp/(p-1))$. Its exact finite expression is
$$
 \frac{K_p}{p}=M(p-)\!\!\sum_{\substack{n\ {\rm squarefree},\ d_n>0\\P^+(n)<p<A_n}}
                         \frac1{\varphi(n)}.
$$
Indeed each available pattern contributes $M(p-)/\varphi(n)$. At $r_n=\varphi(n)/n>x$ the strict upper window inequality is $p(r_n-x)<r_n$, exactly $p<A_n$. Both inequalities remain strict even when $x$ or the upper window endpoint is attained. A pattern with $d_n=0$ does not enter this statistic and cannot have positive descendants.

The strict right-fibre criterion gives $K_p\to xr>0$ for a finite positive right derivative, hence $\sum_p K_p/p=\infty$. By nonnegative rearrangement,
$$
 \sum_p\frac{K_p}{p}
   =\sum_{d_n>0}\frac1{\varphi(n)}
                   \sum_{P^+(n)<p<A_n} M(p-)
   \ \ll\ \sum_{\substack{d_n>0\\P^+(n)<A_n}} W_n .
$$
For the uniform upper bound on the inner sum, split $\sum_{p\le A}M(p-)$ at $\sqrt A$. It is at most $\sqrt A+\pi(A)M(\sqrt A)\ll A/\log^2(2A)$ for large $A$ by the prime counting upper bound and Mertens' product estimate. A fixed adjustment handles all $1<A$ below that range. Restricting to eligible nodes loses no nonempty inner sums. Tonelli's identity holds in the extended nonnegative reals and needs no integrability assumption. This proves the required divergence of the full eligible series and then the close-landing series.

The conclusion is necessary only. It supplies no point with a finite positive derivative and no proof of universal convergence of the close series. The hereditary exponent $1/10$ from the $3/4$ arithmetic subtree has not been transferred to general real centres, nor does divergence of the full series imply divergence of that particular subtree.
