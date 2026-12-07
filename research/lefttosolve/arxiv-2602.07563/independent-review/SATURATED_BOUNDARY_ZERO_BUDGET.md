# Only order k closed-disk zeros for singly saturated boards of fixed aspect

Let $k\ge2$, $n=k<m$, $g=m-k$, $K=k-1$, and $h=g/(g+1)$. For the true matching numerator, the number of zeros in the closed conjectured disk $|u|\le1$, including multiplicity, is at most
$$
 \left\lfloor\mu\right\rfloor,\qquad
 \mu=\frac{mk}{g}\sum_{j=1}^K\frac{1-h^j}{j}
          -\frac{kK}{g}+k(1-h^K)
 \le\frac{kK(m-1)}{g(g+1)} .
$$
Consequently the count is $O_\epsilon(k)$ whenever $m\ge(1+\epsilon)k$, including the case with the two dimensions transposed. On the portion $\Re u\le1$, the cleared numerator also has no zeros for $|\Im u|<1/\mu$. The finite saturated board $m=k$ is outside this argument.

I checked the [nonsaturated path bound](../path-count-near-unit.md) at SHA-256 `e77d8daa932916af2683b58adf795031d69cd6a895ad74878c080f2cd3ebbef5`. Each of the two deficit inequalities follows by maximizing the pivot along the appropriate coordinate edge. Both give exact endpoint inequalities. A path strictly increases $i+d$, and visiting the entire first edge before traversing the last row attains $1+B_m(y)+B_n(y)$. The small and large tilted-scale estimates, the dyadic splitting of intermediate deficits, and the final summation are uniform. At $n=k$ a path can have $k$ exact unit holdings on its initial edge. The saturated proof below first removes their Gamma factor at the level of the true law.

## Positive boundary tilt and the count of zeros

By the [independent column-minimum decomposition](../saturated-half-plane.md), the normalized matching cost is $G+D$ with $G$ independent Gamma$(k,1)$ and $D\ge0$. Let $R(u)=E e^{uD}=(1-u)^k F(u)$. For $m>k$ the residual transform is finite and analytic on a neighborhood of one. For example its [finite parent-thinning chain](../saturated-residual-chain.md) has strictly subunit nonzero holding scales $mq/[(m-s)(s+q)]$ on the reachable states $1\le s<k$, $q\le k-s$. Indeed the denominator minus the numerator is $s(m-s-q)>0$. Also $R(1)>0$. There are exactly $k$ unit pivots of the full denominator, one at death count zero in each stage. All other pivots have modulus below one since $m>k$. Thus the cleared numerator is positive at one and its zeros in the rest of the closed disk agree with those of $R$.

Write $\mu=R'(1)/R(1)=E_1D$ for the mean under the probability tilt by $e^D/R(1)$. The function $f(z)=R(1-z)/R(1)$ is analytic and bounded by one in the right half-plane, with $f(0)=1$, $f'(0)=-\mu$. For each zero $\xi$ with $\Re\xi>0$, dividing by $(z-\xi)/(z+\bar\xi)$ preserves the bound by one. This follows by applying Schwarz's lemma after mapping the half-plane conformally to the unit disk with $\xi$ sent to zero, and filling the removable singularity. Divide out any finite list of zeros, repeated with their multiplicities. At positive real $t$ tending to zero, take logarithms of the resulting modulus inequality:
$$
 -\mu t+O(t^2)=\log f(t)
 \le\sum_\xi\log\left|\frac{t-\xi}{t+\bar\xi}\right|
 =-t\sum_\xi\frac{2\Re\xi}{|\xi|^2}+O(t^2).
$$
Every zero $u$ with $|u|\le1$, $u\ne1$, gives $\xi=1-u$ with $\Re\xi>0$ and $2\Re\xi\ge|\xi|^2$. Thus each such zero consumes at least one unit of the budget $\mu$. For the strip statement, under the real tilt at $t\le1$ one has $E_tD\le E_1D$, since the derivative of the tilted mean is its variance. Hence $|R(t+iy)/R(t)-1|\le |y|E_tD<1$ at the claimed width.

## Exact mean at the endpoint

Use the finite [spacing endpoint expansion](../rectangular-extremum/HIGH_ASPECT_UNIQUENESS.md) in $x=m(u-1)$. For each birth $1\le b\le K$ choose an endpoint $j_b\in\{0,\ldots,b\}$. The weights are $p_{b,0}=\lambda_1$, $p_{b,j}=\lambda_{j+1}-\lambda_j$ if $0<j<b$, and $p_{b,b}=1-\lambda_b$, where $\lambda_s=(1+x/m)s/(x+s)$. Write $H_s=k-s$ and $h_s=\#\{b:j_b<s\le b\}$. Then
$$
 R(u)=\sum_J\left(\prod_b p_{b,j_b}\right) T_J(x),\qquad
 T_J(x)=\prod_{s=1}^K\left(1-\frac{(s+x)h_s}{s(m-s)}\right)^{-1}.
$$
At $x=0$ all endpoint weights vanish except for $j_b=0$. This all-zero configuration has $h_s=H_s$, $T_0(0)=R(1)>0$, and $T_0'(0)/T_0(0)=g^{-1}\sum_{s=1}^K(k-s)/s$, with prime here denoting $x$ differentiation. A single nonzero endpoint $j_b=j$ reduces each of the first $j$ occupancies by one and gives $T_J(0)/T_0(0)=h^j$. Multiple nonzero endpoints contribute zero to the first derivative. For $0<j<b$ the weight has derivative $1/[j(j+1)]$ at zero, and for $j=b$ it has derivative $1/j-1/m$. Summing over the $K-j+1$ eligible births gives $k/[j(j+1)]-1/m$. The derivative of the all-zero weight cancels the sum of the nonzero derivatives before the spacing ratios are applied. It follows that
$$
 \mu=\frac{m}{g}\sum_{s=1}^K\frac{k-s}{s}
 -m\sum_{j=1}^K\left[\frac{k}{j(j+1)}-\frac1m\right](1-h^j).
$$
Use $1-h^j=(1-h)\sum_{l=1}^j h^{l-1}$ and $1/[j(j+1)]=1/j-1/(j+1)$ to get
$$
 k\sum_{j=1}^K\frac{1-h^j}{j(j+1)}
      =k(1-h)\sum_{l=1}^K\frac{h^{l-1}}l-(1-h^K),\qquad
 \sum_{j=1}^K(1-h^j)=K-g(1-h^K).
$$
Substitution gives the displayed exact mean. Finally $1-h^j\le j/(g+1)$ in the logarithmic sum and $1-h^K\le K/(g+1)$ in the last term give the advertised upper bound.
