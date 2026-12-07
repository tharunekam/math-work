# A finite cyclic concentration criterion for Erdős 39

Fix increasing exponents $a_i$ with $a_{i+1}/a_i\to1$ and $\log(i+2)=o(a_i)$. Put $L_i=2^{a_i}$ and $P_H=2L_H+1$. For a set $S$ of residues write $Q_S(L)=\max_x|S\cap(x+[0,L))|$. Here all arcs consist of consecutive residues. A cyclic Sidon set has at most one ordered representation of every nonzero difference.

The lower counting exponent in Erdős 39 is equivalent to the following finite assertion. There are losses $\delta_i\to0$ such that for every cutoff $H$ there exists a single cyclic Sidon set $S_H\subset\mathbb Z/P_H\mathbb Z$ satisfying
$$
Q_{S_H}(L_i)\ge L_i^{1/2-\delta_i}\qquad (0\le i\le H).
$$
Each scale may attain its maximum on a different arc. There is no consistency requirement between cutoffs.

Suppose first that an infinite integer Sidon set has the asserted counting exponent. Its portion in $[0,L_H)$ is still Sidon on reduction modulo $P_H$, since the range of all its signed differences has diameter less than $P_H$. The initial arcs give the required lower counts for all sufficiently large indices. For finitely many initial indices one can relax the lower bound to one and use a singleton template at a cutoff preceding the first member of the infinite set.

Conversely choose a maximizing subset $T_i\subset S_H$ in an arc of length $L_i$. Set $w_i=1/((i+1)(i+2))$ and $r_i=\lfloor w_i|T_i|\rfloor$. For every subfamily $J$,
$$
\sum_{i\in J}r_i\le\left(\sum_{i\in J}w_i\right)\left|\bigcup_{i\in J}T_i\right|\le\left|\bigcup_{i\in J}T_i\right|.
$$
Hall's marriage theorem applied to $r_i$ copies of each index supplies pairwise disjoint subsets of the original marks with these cardinalities. Unwrap each selected arc into $[0,L_i)$ and translate it to $[L_i,2L_i)$. Equality of two positive integer differences implies equality of the corresponding ordered modular differences in $S_H$. Distinct source pairs cannot give this equality. The resulting blocks are individually Sidon and have mutually disjoint internal differences. A zero quota may be replaced by a singleton, which introduces no difference. The lower exponents survive division by the reciprocal weights and integral rounding, uniformly in $H$. The existing finite branching and label-coding argument now gives one infinite integer Sidon set with the asserted counting exponent. [Sparse block criterion](sparse-anchor-criterion.md)

## Choosing an owner for each difference

Let $C_i$ be finite nonempty integer Sidon blocks indexed by a finite set. Write $D_i$ for the set of positive differences within block $i$ and $k_i=|C_i|$. Choose integer budgets $0\le e_i\le|D_i|$. One can assign each positive difference to at most one of its blocks, leaving at most $e_i$ unassigned to block $i$ among the differences in $D_i$, if and only if every subfamily $J$ satisfies
$$
\sum_{i\in J}(|D_i|-e_i)\le\left|\bigcup_{i\in J}D_i\right|.
$$
Indeed, take $|D_i|-e_i$ copies of each index $i$ on the left of a bipartite graph, each with neighborhood $D_i$. The displayed inequalities are Hall's marriage conditions. It suffices to test whole groups of copies, since taking fewer copies can only reduce the demand from a fixed set of indices. A matching covering the left side assigns the requested owners. An assignment in turn gives the inequalities by counting distinct owned differences.

Draw an edge in $C_i$ for every pair whose difference was not assigned to $i$. There are at most $e_i$ edges because each block is Sidon. There is an independent set of at least $k_i^2/(k_i+2e_i)$ vertices: in a uniform vertex ordering, keep a vertex if it precedes every neighbor. Cauchy--Schwarz bounds the expected number kept by $\sum_v(1+\deg v)^{-1}\ge k_i^2/(k_i+2e_i)$. Independent sets selected in different blocks have disjoint positive differences, since a surviving difference must belong to its unique owner.

For prescribed sparse exponents $a_i$ with consecutive ratios tending to one, it suffices to exhibit at every finite cutoff raw blocks of size $k_i\ge2^{a_i/2-o(a_i)}$ and budgets $e_i\le k_i2^{o(a_i)}$ satisfying Hall's inequalities; the errors must be uniform across cutoffs and the raw blocks must lie in their prescribed dyadic intervals. These bounds give the same exponent after retaining the independent sets, so the existing compactness and label-coding arguments apply. Conversely, any family of already separated blocks satisfies every inequality with zero budgets. Constructing suitable raw families remains unproved.

## A low-frequency requirement for a common template

Let $S\subset\mathbb Z/N\mathbb Z$ contain $s$ points. For $F(j)=\sum_{x\in S}\exp(2\pi ijx/N)$, a unit $u$ modulo $N$, and $m=|S\cap(x_0+u[0,M))|$, put $R=\lfloor N/(4M)\rfloor$. If $R\ge2$ then
$$
\frac{4}{\pi^2}Rm\le s+(R-1)\max_{1\le j<R}|F(ju^{-1})|.
$$
The nonnegative Fejér kernel $K_R(y)=R^{-1}|\sum_{l=0}^{R-1}\exp(2\pi ily/N)|^2$ is at least $4R/\pi^2$ for $0\le y<M$. This follows from the sine quotient and $Ry/N\le1/4$, with the value $R$ at zero. The Fourier expansion has constant coefficient one, and its nonconstant nonnegative coefficients sum to $R-1$. Sum $K_R(u^{-1}(x-x_0))$ over the template and apply the triangle inequality.

For a cyclic perfect difference set with $N=q^2+q+1$ and $s=q+1$, expanding $|F(j)|^2$ and using that every nonzero ordered difference occurs once gives $|F(j)|^2=q$ for $j\ne0$. Thus its intersection with any such progression of length $M\le N/8$ has size $O(M/\sqrt N+N^{1/4})$. Any subset inherits this occupancy bound. For $M=N^{\theta+o(1)}$ and fixed $1/2<\theta<1$, both terms have exponent strictly below $\theta/2$. Such a template cannot supply the required earlier block by selecting marks from one affine progression.

For a general cyclic Sidon template let $U$ be the set of nonzero residues missing as ordered differences, and put $h=|U|=N-1-s(s-1)$. For $j\ne0$ the same expansion gives
$$
|F(j)|^2=s-1-\sum_{d\in U}\exp(2\pi ijd/N)\le s-1+h.
$$
The Fejér estimate therefore implies $Q_S(M)\ll sM/N+\sqrt{s+h}$ for $M\le N/8$. If an arc of length $M=N^{\theta+o(1)}$ contains $N^{\theta/2-o(1)}$ marks for fixed $1/2<\theta<1$, then $s=O(\sqrt N)$ and $sM/N=N^{\theta-1/2+o(1)}$ as an upper bound. Hence $h\ge N^{\theta-o(1)}$. At a large cutoff in the cyclic criterion the consecutive exponent ratios supply such an arc for every fixed $\theta<1$ above one half. It follows that $\log h/\log N\to1$. In particular no fixed $\varepsilon>0$ permits covering every nonzero residue except $O(N^{1-\varepsilon})$ along an unbounded subsequence of admissible templates.

## Frequency bands required by all-scale concentration

In the Fejér estimate the frequencies with $|j|\le T$ contribute at most $(2T+1)s$ in absolute value. If this is at most $2Rm/\pi^2$, the modes with $T<|j|<R$ must contribute at least $2Rm/\pi^2$. Their nonnegative Fourier weights sum to at most $R$ and are each at most one. Therefore one coefficient in that band has magnitude at least $2m/\pi^2$ and weighted Cauchy--Schwarz gives
$$
\sum_{T<|j|<R}|F(ju^{-1})|^2\ge 4Rm^2/\pi^4.
$$

Take a fixed $0<\alpha<1$ and length $M=N^{1-\alpha+o(1)}$ in a cyclic template of order $N$ and size $s=O(\sqrt N)$. Suppose an arc of that length contains $m\ge N^{(1-\alpha)/2-o(1)}$ marks. For any $0<\eta<\alpha/2$, choose $T=\lfloor N^{\alpha/2-\eta}\rfloor$. Then $Ts=o(Rm)$. The band from $T$ to $R=N^{\alpha+o(1)}$ contains a coefficient of magnitude $N^{(1-\alpha)/2-o(1)}$, and squared Fourier mass at least $N^{1-o(1)}$. At a large cutoff in the criterion above, $a_{i+1}/a_i\to1$ provides an index with $L_i=P_H^{1-\alpha+o(1)}$ for each fixed $\alpha$. Thus an admissible template must show these concentrations in arbitrarily many pairwise disjoint power-frequency bands, by choosing a finite set of well-separated $\alpha$ values.

For an infinite solution one may take $S=A\cap[0,N)$ modulo $N$ at each cutoff. Its ordinary Sidon property gives $s=O(\sqrt N)$; the Fourier estimate itself does not require modular Sidonicity. Apply the preceding bound at $\alpha=1/k$ and $\eta=1/(4k)$, then take $k=k(N)\to\infty$ sufficiently slowly. At every sufficiently large cutoff there must be a frequency $j_N\to\infty$ with $j_N=N^{o(1)}$ and $|F(j_N)|\ge N^{1/2-o(1)}$. These necessary Fourier conditions leave open the existence of finite templates attaining the arc concentrations simultaneously.
