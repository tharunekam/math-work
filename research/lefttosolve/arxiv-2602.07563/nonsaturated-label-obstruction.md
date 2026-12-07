# An obstruction on the actual nonsaturated stage transforms

Fix integers $k\ge4$, $b=n-k\ge1$. There are a real $u\in(0,1)$ and a threshold $m_0$ such that for every integer $m\ge m_0$, the normalized transforms $Z_i=\sum_{d=0}^iQ_{i,d}$ through stages $0\le i\le k$ have a **negative fourth falling-factorial coefficient** as a function of $i$. In fact, for each fixed $(k,b)$ the same $u$ and $m_0$ can give negative coefficients at every even degree $4\le\ell\le k$.

This rules out a direct transfer of the saturated positive labelled-word expansion to these actual transforms. Any sum of nonnegative ambient-independent weights on words or structures using subsets of $[i]$, invariant under relabelling and compatible under inclusions, has nonnegative falling-factorial coefficients. Group the weights by the number of labels used and choose their support in $\binom i\ell$ ways. This argument still applies to constructions with a fixed auxiliary set of $b$ ghost labels, after summing over which ghosts are used. The obstruction concerns this choice of normalization and ambient compatibility. It permits signed activities, ambient-dependent weights, or a different reference factor. It is not a zero of the matching MGF.

## Expansion on the fixed finite grid

Write $p_\ell(i)=(i)_{\underline\ell}$, $M f(i)=if(i)$, and $T=i\nabla$, so $Tp_\ell=\ell p_\ell$. Set $a_i=(n/k)i/(b+i)$. On functions supported at $i\ge d\ge1$ the normalized recurrence is
$$
 H_d(u)Q_d=\eta\{dM Q_d+M(M-d+1)Q_{d-1}\},
 \qquad H_d(u)=T-u\,a(M)(T-d),\qquad \eta=1/m .
$$
The operator $a(M)$ acts by pointwise multiplication by $a_i$. These triangular equations follow by multiplying the stage recurrence by $i(1-a_i u)$. The relevant support is preserved, including at $i=d-1$, and $Q_0=1$. At $(u,\eta)=(0,0)$ the restricted diagonal entries of $H_d(u)-\eta dM$ are $\ell$ for $d\le\ell\le k$. Its inverse is therefore analytic in $(u,\eta)$ near this point on the finite grid. Successive substitution gives $Q_d=O(\eta^d)$ and
$$
 Z_i=1+\eta A_i(u)+O(\eta^2),\qquad H_1(u)A=M^2{\bf1}.
$$
The error is uniform over the fixed grid. The orders follow from the explicit factor $\eta$ in each injection and regularity of every inverse, without assuming any norm contraction away from this neighborhood.

At $u=0$, $A=p_1+\tfrac12p_2$ because $i^2=p_1+p_2$. Differentiating the equation yields
$$
 A'(0)=\tfrac12 T^{-1}(a(M)p_2).
$$
For $\ell\ge3$, the coefficient of $p_\ell$ in $a(M)p_2$ is $\Delta^{\ell-2}a_2/(\ell-2)!$ by Newton interpolation on $i-2$, since $p_2(i)(i-2)_{\underline j}=p_{j+2}(i)$. As $a_i=(n/k)(1-b/(b+i))$,
$$
 [p_\ell] A'(0)=\frac{\Delta^{\ell-2}a_2}{2\ell(\ell-2)!}
   =\frac{(-1)^{\ell-1}(n/k)b}{2\ell(b+2)(b+3)\cdots(b+\ell)} .
$$
Here $\Delta^j(x^{-1})=(-1)^j j!/[x(x+1)\cdots(x+j)]$. In particular the fourth derivative coefficient is $-(n/k)b/[8(b+2)(b+3)(b+4)]$. The corresponding coefficients of $A(0)$ vanish. Hence every specified even coefficient of $A(u)$ is strictly negative for sufficiently small fixed positive $u$. There are only finitely many such coefficients. The preceding $\eta$ expansion and linearity of interpolation transfer their signs to $Z$ for all sufficiently small positive $\eta$, as claimed.

For an exact finite check at $k=4,n=5,m=1000,u=1/4$, applying the original triangular queue recurrence and taking $\Delta^4 Z_0/4!$ gives
$$
 -1372857721155627824491/2073595503100397491688598216 .
$$
The existence theorem above applies to every $k\ge4$ and $b>0$. The example simply supplies a specific interior witness.

## An exact positive coupling that survives

The earlier death queue gives a multivariate dimension transformation at the level of random costs. Couple all $n=k+b$ by using the same sequence of jumps and exponential holding times; its event rates depend on $k,m$ and the current population, independently of $n$. In the dimensionless cost $X_b=(mn/k)C_{k,m,n}$ the contribution of stage $i$ is $a_i$ times the corresponding contribution to $X_0=m C_{k,m,k}$. Thus
$$
 X_b=\sum_{i=1}^k a_i V_i,\qquad X_0=\sum_{i=1}^k V_i
$$
in a common coupling with $V_i\ge0$. It gives pointwise monotonicity in $b$ of the coupled costs, since $a_i$ decreases in $b$ for $i<k$ and $a_k=1$. A diagonal zero-free result for the joint transform alone does not control this multivariate specialization.

One can also factor out a common gamma random variable. A discrete queue path with $d$ deaths has $k+d$ holding factors (include a zero-reward holding when the population is empty). Write each as an independent unit exponential multiplied by its stage scale $\beta_h\in[0,1]$ for the saturated problem. Pad the list to $2k$ independent unit exponentials using zero scales, independently of the path. Their sum $G\sim\operatorname{Gamma}(2k,\mathrm{rate}\ 1)$ is independent of their normalized Dirichlet weights and of the path. If the holding belongs to stage $i(h)$, set $B_b=\sum_h a_{i(h)}\beta_h E_h/G$, with zero weights for the padded entries. Then $0\le B_b\le B_0\le1$ in this coupling, $G$ is independent of the entire vector $(B_b)_b$, and
$$
 E e^{uX_b}=E(1-uB_b)^{-2k},\qquad |u|<1 .
$$
This representation assumes $m>k$ so every stage has a finite positive stopping rate, as in the stated obstruction. A distributional argument beyond positivity of $B_b$ would be required for disk zero-freeness. For example, for $r\ge3$ a Bernoulli scaling of $\operatorname{Gamma}(r,1)$ gives $1-p+p(1-u)^{-r}$. Taking $p/(1-p)=2^{-r}$ produces the interior zero $u=1-\tfrac12e^{\mathrm i\pi/r}$. Thus arbitrary positive mixtures of these zero-free gamma transforms do not preserve the disk.
