# Homogeneous signed square counts at the maximum density

For a square-free spanning subgraph of the $n$-cube, $n\ge2$, let $p_i$ be the fraction of direction-$i$ edges retained and let $\mu_i=2p_i-1$. For $i\ne j$, let $w_{ij}$ be the fraction of $ij$ squares that are empty minus the fraction containing exactly two opposite edges. Let $p$ and $s$ be the averages of $p_i$ and $w_{ij}$ over axes and distinct ordered pairs, respectively.

**Theorem.** Let $p_*$ be the cofinal maximum density, and $s_+$ the largest limiting signed square statistic at density $p_*$. There are graphs in every sufficiently large dimension with $(p,s)\to(p_*,s_+)$. Every sequence with this convergence satisfies
$$
 \frac1n\sum_i|\mu_i-(2p_*-1)|^2\longrightarrow0,\qquad
 \frac1{n(n-1)}\sum_{i\ne j}|w_{ij}-s_+|^2\longrightarrow0,\qquad
 s_+\ge (2p_*-1)^2.
$$
The first assertion about the direction means holds for every density-maximizing sequence, independently of its signed square statistic. The entire theorem applies within any nonempty class in arbitrarily large dimensions closed under coordinate-face restriction and relabeling. In particular, if the cofinal maximum exceeds $1/2$, it can be approached by graphs on which almost every pair of axes has the same strictly positive limiting excess of empty over opposite-only squares.

## Finite signed Gram matrix

At a uniformly random vertex $x$, let $X_i(x)\in\{-1,1\}$ indicate the status of its direction-$i$ edge, using $1$ for retained. Put $C_{ii}=1$ and $C_{ij}=w_{ij}$ for $i\ne j$. Summing $X_iX_j$ over the four corners of one $ij$ square gives $4$ for an empty square, $-4$ for an opposite-only square, and $0$ in every other allowed case. Hence $C=\mathbb E[XX^{\mathsf T}]$ and $\mu=\mathbb E X$. For any real weights $a_i$,
$$
 a^{\mathsf T}(C-\mu\mu^{\mathsf T})a
  =\operatorname{Var}\left(\sum_i a_iX_i\right)\ge0.
$$
If $S$ is a mask of directions to retain, replace each row outside $S$ by the parity of all the bits other than its own (either phase). On every transverse square these two parallel parity edges have opposite statuses. Thus no square involving a replaced row can be empty, opposite-only, or full. The mean of each replaced row is zero. For a random mask with inclusion probabilities $\theta_i$, the new expected direction means are $\theta_i\mu_i$ and the new expected off-diagonal entries are $\Pr(i,j\in S)w_{ij}$. The new diagonal stays one. In particular for independent choices and $D=\operatorname{diag}(\theta_i)$ the expected matrix is $DCD+I-D^2$. The parity assertion requires $n\ge2$.

A limiting version holds under a common relabeling for which the step matrices converge in cut norm to $W$ and the mean profiles converge weakly against bounded tests to $\mu$. For every bounded measurable real $f$,
$$
 \iint W(u,v)f(u)f(v)\,du\,dv\ \ge\ \left(\int\mu(u)f(u)\,du\right)^2 .
$$
At finite size this is the Gram inequality applied to averages of $f$ in the axis cells. Rectangle approximation, or the cut-norm bound for bounded test functions, gives the limit. The extremal result below works entirely with finite matrices and needs no assumption of graphon convergence.

## Existence and restrictions

Let $K_m$ be the convex hull of the individual $(p,s)$ for the chosen class in dimension $m\ge2$, and $K=\bigcap_mK_m$. A random coordinate facet samples the two statistics without bias, so these compact sets are nested. Let $P_m=\max_{K_m}p$, which decreases to $p_*=\max_Kp$. The point $(p_*,s_+)$ is defined by maximizing $s$ on the face $p=p_*$ in $K$.

This endpoint has individual realizations within the class in every dimension. Express it as a mixture of dimension-$n$ graphs. For $\tau_n=\sqrt{P_n-p_*}+1/\sqrt n$, the mixture mass where $p<p_*-\tau_n$ is at most $(P_n-p_*)/(P_n-p_*+\tau_n)=o(1)$. Since $|s|\le1$, there is a graph in the complementary set with $s\ge s_+-o(1)$. Any cluster point of its statistics is in $K$ and has $p=p_*$, hence $s\le s_+$. This also proves existence without assuming the class is closed under unions of layers.

For an arbitrary set $S$ of $m\ge2$ axes, write $p_S$ and $s_S$ for the corresponding averages restricted to these axes. Fixing the outside bits uniformly gives $(p_S,s_S)\in K_m$. In particular $p_S\le P_m$. For every sequence with $p\to p_*$ and each fixed $\eta>0$, only $o(n)$ axes have $p_i\ge p_*+\eta$, since the collection of such axes would otherwise itself have $p_S\ge p_*+\eta$ and $|S|\to\infty$. The bounded positive deviations therefore have vanishing mean. The negative deviations have vanishing mean too because the mean of $p_i-p_*$ tends to zero. Boundedness upgrades this to mean-square convergence.

It follows that $p_S\to p_*$ uniformly over $|S|\ge an$ for any fixed $a>0$. By nested compactness, uniformly over the same sets $s_S\le s_++o(1)$: a violation would give a point of $K$ with first coordinate $p_*$ and second coordinate strictly larger than $s_+$. Below we consider a sequence with $s\to s_+$.

## From subset upper bounds to mean-square rigidity

Let $\mathbf1$ be the all-ones vector, $J=\mathbf1\mathbf1^{\mathsf T}$, $C(S,T)=\mathbf1_S^{\mathsf T}C\mathbf1_T$ and $\alpha=\mathbf1^{\mathsf T}C\mathbf1/n^2$. Then $\alpha=(1-1/n)s+1/n\to s_+$, and the Gram identity gives $\alpha\ge(2p-1)^2$.

For $|S|\ge an$, $C(S,S)=|S|+|S|(|S|-1)s_S$. For smaller sets, $|C(S,S)|\le |S|^2$. Sending $a$ to zero after $n$ tends to infinity gives
$$
 e_n=\max_{S}\left[\frac{C(S,S)}{n^2}-s_+\left(\frac{|S|}{n}\right)^2\right]_+\longrightarrow0.
$$
Put $q=|S|/n$, $z_S=\mathbf1_S-q\mathbf1$. Exactly,
$$
 z_S^{\mathsf T}Cz_S=(1-q)C(S,S)+qC(S^c,S^c)-q(1-q)C([n],[n]).
$$
The leading $s_+$ terms cancel. Since $C$ is positive semidefinite,
$$
 0\le\epsilon=\max_S z_S^{\mathsf T}Cz_S/n^2\le e_n+\tfrac14|\alpha-s_+|\longrightarrow0.
$$

A finite estimate converts this to a statement about individual axis pairs:
$$
 \frac{\|C-\alpha J\|_F^2}{n^2}\le 4\epsilon+4\alpha\sqrt\epsilon .
$$
Let $P=I-J/n$ and $A=PCP$. For any realized edge-sign vector $X$, its positive coordinates form a set $S$ and $PX=2z_S$. Thus $X^{\mathsf T}AX\le4\epsilon n^2$. Averaging this inequality yields the crucial stronger estimate for the doubly centered matrix,
$$
 \|A\|_F^2=\operatorname{tr}(AC)=\mathbb E[X^{\mathsf T}AX]\le4\epsilon n^2 .
$$
Here $\operatorname{tr}(AC)=\operatorname{tr}(A^2)$ by $P^2=P$ and cyclicity.

Decompose $C=\alpha J+A+h\mathbf1^{\mathsf T}+\mathbf1h^{\mathsf T}$ with $h=PC\mathbf1/n$ orthogonal to $\mathbf1$. Gram Cauchy–Schwarz gives $\|h\|_2^2\le\alpha\|A\|_{\mathrm{op}}$: for any unit $t$, square $(Pt)^{\mathsf T}C\mathbf1/n$ and bound it by $(t^{\mathsf T}At)\alpha$. Since $\|A\|_{\mathrm{op}}\le\|A\|_F$, and the three nonconstant summands are mutually Frobenius-orthogonal,
$$
 \|C-\alpha J\|_F^2=\|A\|_F^2+2n\|h\|_2^2
 \le4\epsilon n^2+4\alpha n^2\sqrt\epsilon .
$$ The constant matrix is Frobenius-orthogonal to $C-\alpha J$, so replacing $\alpha$ by $s_+$ adds exactly $(\alpha-s_+)^2$ to the normalized squared error. Removing the diagonal proves the theorem.

One consequence is a criterion for a restriction-closed class to have cofinal density at most $1/2$. It suffices that for every $\delta>0$ there are $\eta>0$ and $n_0$ such that every graph in the class of dimension $n\ge n_0$ and density at least $1/2+\delta$ has a fraction at least $\eta$ of distinct axis pairs with $w_{ij}\le0$. The limiting theorem by itself permits strictly positive homogeneous signed bias. This note does not establish the unrestricted half-density bound.

## Every fixed rooted-star pattern

The same extremal choice controls all fixed rooted patterns, even after testing against an arbitrary bounded function of the root. Write $d(x)=\sum_iX_i(x)/n$. For independent uniform roots $x,y$ put $K(x,y)=\sum_iX_i(x)X_i(y)/n$. Squaring the centered inner product of the two row-sign vectors yields
$$
 \mathbb E_{x,y}|K(x,y)-d(x)d(y)|^2=\|PCP\|_F^2/n^2\le4\epsilon.
$$
Fix $r\ge1$ and any $f$ on vertices with $|f|\le1$. For a tuple $I=(i_1,\ldots,i_r)$ of independent uniform axis labels put
$$
 M_I(f)=\mathbb E_x f(x)\prod_{a=1}^rX_{i_a}(x),\qquad m_r(f)=\mathbb E_x f(x)d(x)^r.
$$
Averaging $M_I(f)$ gives $m_r(f)$. Squaring and independently sampling two roots gives the exact variance and its uniform bound
$$
 \mathbb E_I|M_I(f)-m_r(f)|^2
 =\mathbb E_{x,y} f(x)f(y)\left(K(x,y)^r-d(x)^r d(y)^r\right)
 \le 2r\sqrt\epsilon .
$$
The final inequality uses $|a^r-b^r|\le r|a-b|$ on $[-1,1]$. The fraction of tuples with repeated labels is $O(r^2/n)$, so the asymptotic conclusion also holds for uniformly sampled distinct axes.

In particular, for almost every ordered distinct $r$-tuple the joint law of its incident edge statuses at a uniform root approaches in total variation the following common law: sample a root $x$, then sample $r$ independent Bernoulli statuses with success probability $\deg(x)/n$. This comparison uses the empirical degree distribution in the same finite graph and requires no limit law for that distribution. Indeed, each pattern indicator is $2^{-r}\prod_a(1+\sigma_aX_{i_a})$ with fixed signs $\sigma_a$. Its Fourier expansion has finitely many terms, each controlled by the moment inequality. The same statement holds after restricting the root to a predetermined vertex event of probability bounded away from zero, using that event's conditional degree distribution. The exceptional axis tuples may depend on the event. For a fixed finite list of events or patterns a union bound suffices.

The accompanying Python replay exhausts the square-free $3$-cube and checks the square interpretation of the Gram matrix, the variance identity for all ternary coefficient vectors, the exact formula for every mask and both finite Frobenius estimates, and the higher-moment variance identity at orders three and four with two different root tests. All checks use exact integer or rational arithmetic.
