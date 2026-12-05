# Hard-core susceptibility and residual common neighbors

W121, Erdős 165. All graphs here are finite, simple and undirected. The results below are finite-graph identities, an equality classification, a stability estimate, and a restricted class of examples. The uniform asymptotic Ramsey upper bound remains open.

**Updated status.** The uniform high-minimum-degree ratio is false, as shown in 2026 by Zheng et al. Our [minimum-degree transfer](HubTransfer.md) gives an independent proof and a stronger conclusion for irregular graphs. The susceptibility identity below remains valid. Only estimates restricted to candidate Ramsey-extremal graph sequences can still lead to the root by this route. [Zheng et al., Appendix C.3](https://arxiv.org/pdf/2608.16977).

Davies, Jenssen, Perkins and Roberts give the activity integral of the variance, conjecture that the maximum-to-average independent-set size ratio is at least $2-o_d(1)$ at minimum degree $d$, and show that this conjecture would imply the Ramsey upper coefficient $1/2$. We use their variance route. [Source, Conjecture 2 and Lemma 1, pp. 10–11](https://arxiv.org/pdf/1606.01043).

## Exact susceptibility remainder

Take a graph on at least one vertex. At activity $x>0$, give an independent set $I$ probability $x^{|I|}/Z(x)$. Write $K=|I|$. Let $R$ consist of all unoccupied vertices with no occupied neighbor, $r=|R|$, and $e=e(G[R])$. Put $m=\mathbb E K$, $v=\operatorname{Var}K>0$, and
$$ H=\min_{a,b}\mathbb E(r-a-bK)^2. $$
This is the mean square error in predicting extension count from size by an affine function. Then
$$
\frac{m}{v}=1+x+\frac{x^2}{m}(2\mathbb E e-H). \tag{1}
$$

Deleting an occupied vertex gives $\mathbb E[K f(K)]=x\mathbb E[r f(K+1)]$. In particular $m=x\mathbb E r$ and $x\operatorname{Cov}(K,r)=v-m$. Deleting two ordered distinct occupied vertices gives $\mathbb E[K(K-1)]=x^2\mathbb E[r(r-1)-2e]$. For $D=K-xr$, substitution gives $\mathbb E D=0$, $\operatorname{Cov}(K,D)=m$, and $\mathbb E D^2=(1+x)m+2x^2\mathbb E e$. Orthogonal projection of $D$ onto the centered size gives residual variance $x^2H$. This proves (1).

In particular $v/m\ge[1+x+2x^2\mathbb E e/m]^{-1}$. Equality holds exactly on disjoint unions of cliques of a common order. Indeed, $H=0$ makes $r$ affine in $K$ at every independent set, since all independent sets have positive mass. The empty set and the singletons give $r=n-(d+1)K$ and all vertex degrees equal $d$. For nonadjacent $u,v$, the value at $\{u,v\}$ forces $N(u)\cap N(v)=\varnothing$. An induced path of length two precludes this, so each component is a clique. Conversely equal-order cliques give the displayed affine relation. In triangle-free graphs equality occurs precisely for edgeless graphs and for graphs consisting of disjoint edges covering all vertices.

## A bound on the regression error at all levels

For $i_2>0$ unordered nonadjacent pairs in $G$, define
$$ W=\mathbb E\sum_{\substack{\{u,v\}\subset R\\uv\notin E(G)}} |N(u)\cap N(v)\cap R|^2. $$
Then
$$ H\ \ge\ \frac{1}{i_2}\left(\frac{x}{1+x}\right)^2 W. \tag{2} $$

For addable, nonadjacent $u,v$, the residual sets after the additions remove their respective closed neighborhoods in $R$. Inclusion–exclusion shows that the mixed difference over $I,I+u,I+v,I+u+v$ of $r$ equals $|N(u)\cap N(v)\cap R|$. Every affine function of $K$ has mixed difference zero. Let $g=r-a-bK$ attain $H$ and denote its four values by $g_0,g_u,g_v,g_{uv}$. Weighted Cauchy–Schwarz yields
$$ x^2(g_0-g_u-g_v+g_{uv})^2\le(1+x)^2(g_0^2+xg_u^2+xg_v^2+x^2g_{uv}^2). $$
Sum over pairs and average over $I$. Each power of $x$ converts the base probability to that of the indicated corner $J$. The coefficient on $g(J)^2$ is exactly the number of unordered nonedges in $J\cup R(J)$, which equals $\binom{K+r}{2}-e$. A pair contributes at the bottom corner when both vertices are absent, a middle corner when one is present, and the top corner when both are present. This coefficient is bounded by $i_2$, proving (2). The sharper intermediate inequality retains its correlation with $g^2$.

Triangle-freeness gives $\sum_{\{u,v\}\subset R,\ uv\notin E} |N(u)\cap N(v)\cap R|=\sum_{w\in R}\binom{\deg_R w}{2}$. Cauchy–Schwarz therefore bounds the sum of squared codegrees below by the square of this wedge count divided by the number of nonedges in $R$ whenever that denominator is positive.

A check on the small levels is available for a $d$-regular graph with nonedges. Write $p_j=\Pr(K=j)$, and let $c$ be the common-neighbor count of a uniform unordered nonedge in $G$. The regression error satisfies
$$ H\ge p_2\operatorname{Var}(c)+\frac{(\mathbb E c)^2}{p_0^{-1}+4p_1^{-1}+p_2^{-1}}. $$
The conditional means of $r$ at sizes $0,1,2$ have second difference $\mathbb E c$. Apply weighted Cauchy–Schwarz to their deviations from an affine line. The term for the conditional variance at size two adds independently. If $G$ is triangle-free, $\mathbb E c=d(d-1)/(n-1-d)$ by counting wedges. Small-level masses can be tiny. Formula (2) samples all sizes.

## The exact factor-two threshold and its finite obstruction

Finite differentiation gives $d\log m/d\log x=v/m$. Also $m(x)\to\alpha(G)$ as $x\to\infty$. Consequently
$$
\log\frac{\alpha(G)}{2m(1)}
=\int_1^\infty \left[\frac{v}{m}-\frac1{1+x}\right]\frac{dx}{x}
=\int_1^\infty\frac{x^2 v\,[H-2\mathbb E e]}{(1+x)m^2}\frac{dx}{x}. \tag{3}
$$
Thus a negative-part integral tending to zero uniformly with the minimum degree would suffice for the DJPR conjecture. More precisely the lower bound $\int [\cdots]\,dx/x\ge-o_d(1)$ suffices even if its integrand changes sign. Bounding only $W$ in (2) has not established this estimate.

For $K_{t,t}$ let $y=(1+x)^t$, $p=x/(1+x)$, and $s=1/(2y)$. The partition function is $2y-1$, $\alpha=t$, and $m=tp/(1-s)$. In particular
$$ \frac vm-\frac1{1+x}=-\frac{tps}{1-s}<0. $$
The minimum degree is $t$, which can be arbitrarily large. The correction in (3) is negative at every activity here, and its integral is exactly $\log(1-2^{-t-1})$. This gives $\alpha/m(1)=2-2^{-t}$.

There is a nonbipartite family with the same sign. Replace each vertex of $C_5$ by $t$ independent twins and make consecutive classes complete to each other. Then $Z=5y^2-5y+1$, $\alpha=2t$, and $m/p=t(10y^2-5y)/(5y^2-5y+1)$. Differentiating the last quotient in $y$ gives a numerator $-5(5y^2-4y+1)$ before the positive factor $t$, so $v/m<1/(1+x)$ at every $x$. At $x=1$ the ratio is $2-(10y-4)/(5y(2y-1))$, where $y=2^t$. These examples rule out a zero-error pointwise susceptibility improvement even at arbitrarily large minimum degree. They have large independent sets compared to their orders and do not describe the sparse Ramsey-extremal regime.

## A subclass satisfying the asymptotic ratio

Suppose $G$ is any graph obtained by replacing the vertices of a base graph by independent classes of twins, with each replaced edge yielding all edges between its classes. Class sizes $t_i$ may vary. Put $t=\min_i t_i$. Conditional on the set $S$ of nonempty classes in $I$, each active class has a Bernoulli-$p$ subset conditioned to be nonempty, with mean $t_i p/[1-(1+x)^{-t_i}]$. The union of classes in $S$ is independent. Hence
$$
m(x)\le\frac{p}{1-(1+x)^{-t}}\mathbb E\sum_{i\in S}t_i
\le \frac{p}{1-(1+x)^{-t}}\alpha(G).
$$
At $x=1$ this proves $\alpha(G)/m(1)\ge2-2^{1-t}$, uniformly over base graphs. It includes growing base graphs provided their smallest twin class also grows.

More generally put $U=\bigcup_{t_i<t_0}V_i$ for a chosen cutoff $t_0\ge1$, $\delta=\alpha(G[U])/\alpha(G)$, and $h=p/[1-(1+x)^{-t_0}]$. Each small active class contributes at most its size. Each large active class contributes at most $h$ times its size. Their combined size is at most $\alpha(G)$. Thus $m/\alpha\le h+(1-h)\delta$. This covers graphs whose small twin classes together carry a negligible fraction of a maximum independent set. General graphs can be twin-free; large minimum degree alone does not imply this condition.

## Verification and scope

The companion script uses rational arithmetic at activities $1/2,1,2$. It enumerates all 1,099 labeled graphs on one through five vertices, including 439 triangle-free graphs. It checks (1), the equality classification, both versions of the four-corner bound, and the regular-graph small-level estimate. The independent-set enumerations of $K_{t,t}$ and $C_5$ blow-ups for $t=1,2$ independently reproduce the closed means. Higher-size formula checks cover $t=5,16$.

The companion Lean file checks the residual mixed difference, the weighted four-corner inequality and the algebraic regression identity on the existing pinned toolchain. Every printed axiom list consists of standard Lean axioms only. The weighted finite measure, reindexing step, equality classification, differentiation, and the all-graph asymptotic estimate have different statuses. The first four have paper arguments above. The final uniform high-minimum-degree estimate in (3) is false, as explained in the update above. No exact root proof or proof submission follows from this checkpoint.
