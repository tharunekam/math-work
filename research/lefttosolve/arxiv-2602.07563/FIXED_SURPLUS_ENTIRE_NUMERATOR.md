# The entire edge numerator and the first interior pole at every fixed surplus pair

Fix nonnegative integers $a,b$ and put $m=k+a$, $n=k+b$. Use the normalization $t=k^2(1-u)$ and the symmetric physical residual $S_k^{a,b}$ from [the fixed-surplus edge profile](FIXED_INTEGER_SURPLUS_EDGE_PROFILE.md). Write
$$
 \lambda_{i,d}=bi+ad+id=(a+i)(b+d)-ab,\qquad i,d\ge1,\qquad p=1+a+b .
$$
The edge profile $S$ extends meromorphically to the entire plane. Its only candidate poles are $-\lambda_{i,d}$, with order bounded by the number of representations of the same $\lambda$. Its **first interior pole**, at $-p$, is simple, with exact residue
$$
 \operatorname{Res}_{t=-p}S(t)=-p\,E_a(p)E_b(p),\qquad
 E_c(p)=(1+c)^{1-p/c}\quad(c>0),\qquad E_0(p)=e^{-p}.                  \tag{1}
$$
In particular the physical natural numerator has a real zero strictly beyond the first pole $u=1$ at distance $O_{a,b}(k^{-2})$ at every sufficiently large rank. There is a positive constant $r_{a,b}<1+a+b$ such that
$$
 k^2\min\{|u-1|: P_{k,k+a,k+b}(u)=0\}\ \longrightarrow\ r_{a,b}.        \tag{2}
$$
Here $P$ is the unreduced numerator retaining all positive-population pivot factors. Thus the microscopic scale is sharp for every fixed pair of rectangular surpluses, including the singly saturated case and the literal square. Equation (2) identifies the limiting radius by an entire function below. It does not assert that the closest zero is real. For $a=b=0$ stronger identification of that particular zero was [established separately](SQUARE_LIMITING_ZERO.md).

## Regularize all interior poles simultaneously

For $i,d\ge1$, $i+d<k$ the only zero of the interior pivot has $t=-\lambda_{i,d}^{(k)}$, with
$$
 \lambda_{i,d}^{(k)}
 =\frac{(m/k)bi+(an/k)d+id}{(mn/k^3)(k-i-d)} .
$$
At $i+d=k$ the pivot has zero coefficient of $t$ and positive constant. For fixed indices the positive numbers $\lambda_{i,d}^{(k)}\to\lambda_{i,d}$. At every sufficiently large rank they are at least $id/2$. Thus any compact set meets poles only from a fixed finite list of candidate sites.

On compact sets avoiding the discrete set of limiting poles, the same bounded-array argument as for (3) of the edge profile gives locally uniform convergence to $S$ throughout. In detail a compact set has $|t|\le R$. In the interior-pivot modulus bound replace $1/4$ by $2R$ using the reverse triangle inequality. All sufficiently large $d$ retain the geometric barrier. For $d<D$ and all sufficiently large $i$ the ratio of the horizontal numerator to the pivot remains bounded strictly below one. At the finitely many remaining sites the limiting pivots stay bounded away from zero by the compact-set hypothesis. This proves the same geometric summability and bounded uniqueness even on compact subsets arbitrarily far to the left. The identical argument applies to fixed entries with intermediate rows deleted, avoiding only poles of sites that can feed those entries.

Put $E(z)=(1+z)e^{-z}$ and form
$$
 W_k(t)=\prod_{i,d\ge1,\ i+d<k}E(t/\lambda_{i,d}^{(k)}),\qquad
 W(t)=\prod_{i,d\ge1} E(t/\lambda_{i,d}).
$$
The bound by $id/2$ and $\sum_{i,d}(id)^{-2}<\infty$ give $W_k\to W$ locally uniformly, with the usual multiplicities for an absolutely convergent genus-one product. Each individual monotone recursion path visits each site at most once. Hence $N_k=W_kS_k$ is an entire function. Equivalently $N_k$ is a positive constant times the natural numerator at $u=1-t/k^2$, times a nowhere-zero real exponential. This last statement follows directly from the boundary product $J$: every remaining physical positive-population factor has the form $(1-c)(1+t/\lambda_{i,d}^{(k)})$ with interior holding price $0<c<1$. The $q=0$ pivots have no spectral factor.

On the complement of the candidate poles, $N_k$ tends locally uniformly to $N=WS$. On any disk whose boundary avoids the candidate set, the maximum principle applied to $N_k-N_l$ shows convergence throughout that disk. Thus $N$ is entire, $N(0)=1$, and $S=N/W$ gives the claimed meromorphic continuation and pole-order bound.

## The residue of the nearest interior pivot

The only site with $\lambda=p$ is $i=d=1$. Every site with $i\ge2$ is analytic near $t=-p$, since its ancestors have $i'\ge i$. Write $h_i=y_{i,1}(-p)$ for $i\ge2$. The limiting recurrence gives
$$
 (b+1)(i-1)h_i=(bi-p)h_{i+1}-p .
$$
The bounded solution can be obtained by iterating to infinity, since $|bi-p|/[(b+1)(i-1)]\to b/(b+1)<1$. For $b>0$ its value at two is
$$
 h_2=-\frac{p}{b+1}
 \sum_{j\ge0}\frac{(2-p/b)^{\overline j}}{(j+1)!}\left(\frac b{b+1}\right)^j
 =-\frac{p}{b+1}\int_0^1(1-bx/(b+1))^{p/b-2}dx
 =-\frac p{p-b}[1-E_b(p)] .
$$
The rising factorial includes the value one at degree zero. For $b=0$ the same iterated series is $-p\sum_{j\ge0}(-p)^j/(j+1)!=e^{-p}-1$, giving the same formula with $E_0$. Substitution at the singular site gives
$$
 \operatorname{Res}_{-p}y_{1,1}=(b-p)h_2-p=-p E_b(p).
$$
For $d\ge2$ the only singular predecessor has $i=1,d-1$. Its residue is multiplied at the next site by $[a(d-1)-p]/[(a+1)(d-1)]$. Summing these transfers through every $d$ gives the extra factor
$$
 \sum_{j\ge0}\prod_{h=1}^j\frac{ah-p}{(a+1)h}
 = E_a(p)
$$
by the binomial series for $a>0$ and the exponential series for $a=0$. The summation of residues follows by integrating the geometric majorant on a small circle around $-p$ that avoids other poles. This proves (1) and the pole is genuine.

## Zeros at finite rank

$S(0)=1$ while $S(t)\to-\infty$ as real $t\downarrow-p$ from the right. $W$ is positive between $-p$ and zero. Choose any real $t_0\in(-p,0)$ with $N(t_0)<0$. For all sufficiently large ranks $N_k(t_0)<0$ and $N_k(0)>0$. The intermediate value theorem produces a real natural numerator zero in $1<u<1+|t_0|/k^2$.

The zero set of the nonzero entire function $N$ is discrete and has a point in $(-p,0)$, so its distance $r_{a,b}$ to zero is positive, attained, and strictly below $p$. Any closed disk of smaller radius is eventually free of zeros of $N_k$ by uniform convergence. A small contour around a nearest zero transfers its multiplicity to $N_k$ by Rouché's theorem. This proves (2), including convergence along the full sequence of ranks. More generally the complete microscopic zero multiset converges on each bounded domain with a zero-free boundary.
