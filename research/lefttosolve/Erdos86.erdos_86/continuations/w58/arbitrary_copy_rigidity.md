# Density and vacancy under arbitrary edgewise aggregation of independent copies

Let $H_n\subseteq Q_n$ be square-free with ordinary edge density $p_n\ge1/2+\varepsilon$, for fixed $\varepsilon>0$. Take $k_n\ge1$ independent uniform cube-isometric images. On each edge in direction $i$ use an arbitrary deterministic Boolean function $f_i$ of the $k_n$ input edge flags. The rules may vary with the input graph, dimension and direction. The resulting graph may have squares. Suppose a subsequent repair, allowed to inspect the entire realization, gives a square-free graph while editing an expected weighted edge fraction $\eta_n=o(1)$. The direction weights $\pi_i$ sum to one and $\alpha_n=\max_i\pi_i=o(1)$.

**Theorem.** Write $\mu_n$ for the expected weighted density before repair. Then $\mu_n\le p_n+o(1)$. If $\mu_n\ge p_n-o(1)$, there is a deterministic input index $t_n$ such that the expected weighted fraction of edges on which the repaired graph disagrees with copy $t_n$ tends to zero. The expected weighted vacancy changes by $o(1)$ as well. The conclusion holds for arbitrary growth of $k_n$.

Vacancy here samples two independent direction indices with law $\pi$ and a uniform root, assigning zero vacancy mass on repeated indices. The bound for the change is four times the expected weighted edge disagreement. For uniform directions and ordinary distinct-axis square sampling the correction factor is $n/(n-1)$. The theorem concerns independent relabellings and direction-specific rules applied to individual edges. It leaves the unrestricted near-extremal replacement problem open.

## The physical square law

Write $P$ for the law of the four labelled sides of an input square, arranged into its two parallel pairs. The four bits have common marginal $\operatorname{Ber}(p)$, and different input copies give independent columns of this law. The geometric bounds in [the square-pattern argument](exchangeable_copy_repair.md) give a uniform $a=a_\varepsilon>0$ such that zero and every three-edge pattern have probability at least $a$. In addition, either all four singletons have probability at least $a$, or at least one weight-two pattern has probability at least $a$. This uses the square's rotation and reflection symmetry. The same six-pattern argument bounds each side's maximal correlation with its three partners by $\rho_\varepsilon<1$. We use $p\le2/3$ in the triangle argument. This holds eventually on every such sequence by either the elementary estimate in [the three-cube calculation](three_cube_degree_defect.md) or Baber's published upper bound $0.60318$ on limiting square-free edge density. [Baber, *Turán densities of hypercubes*](https://arxiv.org/abs/1201.3587).

For direction rules write $d_P(i,j)$ for their fourfold expectation under independent $P$ columns, using $f_i$ on the two parallel sides and $f_j$ on the others. This is defined also at $i=j$ as a probability-space test. Its directional average satisfies
$$
        \mathbb E_{i,j}d_P(i,j)\le\alpha+4\eta .                 \tag{1}
$$
On distinct axes each full output square must meet an edit, and each of the four side positions has weighted edge marginal at most the unrestricted sampling measure when counted together with the distinct-axis indicator. The diagonal costs at most $\alpha$.

## Regularity on a common bounded set of input copies

The following uniform transfer applies to a fixed number of functions of any number of independent binary copy columns. Equip each single side with the Bernoulli-$p$ orthonormal Fourier basis. For $\xi>0$ there are $h\in\mathbb N$, $\tau,\kappa>0$ such that four functions with means at least $\xi$ and
$$
        \operatorname{Inf}^{\le h}_a f
        =\sum_{S\ni a,\ |S|\le h}\widehat f(S)^2\le\tau
                  \quad\hbox{on every copy }a                     \tag{2}
$$
have fourfold $P$-expectation at least $\kappa$. The constants depend only on $\varepsilon,\xi$. To see this, first fix the low-influence threshold and positive lower bound of the distinct-function hitting theorem for four means at least $\xi$. Next choose $s<1$ close enough to one that separately smoothing all factors by $T_s$ costs less than half that lower bound. This bound is uniform: for a single side and the other three, the tensor conditional-expectation operator contracts its degree-$d$ subspace by at most $\rho_\varepsilon^d$ into orthogonal subspaces indexed by the same coordinate sets. Thus a single replacement costs at most $\sup_{d\ge1}(1-s^d)\rho_\varepsilon^d$ by Cauchy–Schwarz, also with the other factors already smoothed. Finally choose $h$ so $s^{2(h+1)}$ is smaller than half the threshold and $\tau$ smaller than the other half. Then every ordinary coordinate influence of $T_sf$ is small by Parseval. The low-influence theorem uses the minimum *marginal* atom, here at least $1/4$. [Hązła, Holenstein and Mossel, Theorem 15](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2016.34).

Given $m$ functions and $u>0$, there is one set $C$ of at most $B=B(\varepsilon,\xi,m,u)$ copy indices such that, for each function, with marginal probability at least $1-u$ over its bits on $C$, its restriction satisfies (2). For a function $g$ use energy $V(g)=\sum_S 2^{-|S|}\widehat g(S)^2$, lying in $[0,1]$ for $[0,1]$-valued $g$. Revealing one bit $a$ increases expected restricted energy by exactly $\sum_{S\ni a}2^{-|S|}\widehat g(S)^2$. This follows by averaging the constant and centered-bit terms of each restricted coefficient. Revealing further bits cannot decrease expected energy. If a row has more than $u$ irregular marginal assignments on the current $C$, choose one offending copy coordinate for each irregular assignment, then add all those choices for that row at once. Its expected energy gains at least $u2^{-h}\tau$. The sum over the $m$ rows can gain this much fewer than $1+m2^h/(u\tau)$ times. A round adds at most $2^{|C|}$ coordinates. Starting with $C=\varnothing$ gives the required finite bound independently of $k$. When no coordinates remain all restricted influences are zero.

For each row let $J$ accept exactly the assignments on $C$ which satisfy (2) in the remainder and whose restricted mean is at least $\xi$. Then $\Pr(f=1,J=0)\le u+\xi$. For a set $R$ of square patterns each having $P$-probability at least $a$, any $R$-word on $C$ for which all four corresponding $J$ values are one implies $d_P(i,j)\ge a^B\kappa$: prescribe these columns, then use (2) on the untouched columns. There is also a uniform comparison with any other square law $Q$ on $R$ with the same four binary marginals. Namely, for every $z>0$ there is $b_z>0$, independent of $k$, the rows and $p$ in the given range, such that
$$
             d_Q(i,j)\ge z\quad\Longrightarrow\quad d_P(i,j)\ge b_z.   \tag{3}
$$
Take $\xi,u<z/9$ and the common set for the two row functions. The union of the four false-negative events costs at most $4(u+\xi)<z$ under $Q$ by its marginals. A surviving accepted tuple supplies the $R$-word on $C$. By (1), the mean $Q$ test is consequently $o(1)$ whenever $Q$ has this support and these marginals. This argument allows singular laws $Q$.

## A weight-two pattern and a triangle test

Suppose a labelled weight-two pattern $w$ has mass at least $a$. In each copy draw a triple $(X,Y,Z)$ with probability $1-3p/2$ on $000$ and $p/2$ on each of $011,101,110$. Put $Y,Z$ on the two occupied sides of $w$ and $X$ on each other side. This law has binary marginals $p$ and is supported on zero, $w$, and two three-edge patterns. Thus (3) applies. Each of the pair channels $X$ to $Y$ or $Z$ is the product noise operator $T_\lambda$ with
$$
                \lambda=\frac{1-2p}{2(1-p)}\in[-1/2,0).
$$
The constant, a standardized bit and its independent products have corresponding eigenvalues $1,\lambda,\lambda^{|S|}$. This is the triangle-free biased-measure argument of Filmus, Golubev and Lifshitz, applied here to two direction rules with repeated or interleaved positions. [*High dimensional Hoffman bound and extremal combinatorics*, Theorem 1.5](https://doi.org/10.5802/alco.190).

Set $F(x)=\sum_i\pi_i f_i(x)$, $\mu=\mathbb E F$, and $G(x,y)=\sum_i\pi_i f_i(x)f_i(y)$. For $[0,1]$-valued $h$ with mean $m$, Fourier expansion gives
$$
 2\langle h,T_\lambda h\rangle-m\ \ge\
 2(1-\lambda)m(m-p)
 +2(\lambda^3-\lambda)\sum_{|S|\ge2}\widehat h(S)^2
 +2(-\lambda)\,\mathbb E[h(1-h)].                                 \tag{4}
$$
Indeed $\lambda^3$ is the smallest eigenvalue above level one, and $(1-2\lambda)/[2(1-\lambda)]=p$.

If $w$ is parallel, the two duplicated slots belong to one direction. Upon averaging directions the $Q$ test equals $\mathbb E F(X)G(Y,Z)$ using $f_i^2=f_i$. Since $G(Y,Z)\ge F(Y)+F(Z)-1$, this is at least $2\langle F,T_\lambda F\rangle-\mu$. Formula (4) shows $\mu\le p+o(1)$. At $\mu\ge p-o(1)$ it gives both $\mathbb E F(1-F)=o(1)$ and vanishing squared Fourier mass above level one, since $p\ge1/2+\varepsilon$. Rounding $F$ to its nearer Boolean value gives a Boolean rule of mean $p+o(1)$ with the same vanishing-tail property. Its expected disagreement from an arbitrary row drawn with weight $\pi$ is at most $2\mathbb E F(1-F)=o(1)$.

If $w$ is adjacent, its two duplicated slots belong to different directions. The average $Q$ test is now $\mathbb E G(X,Y)G(X,Z)$. Both factors are at most $F(X)$, hence
$$
 G(X,Y)+G(X,Z)-F(X)
 \le \min(G(X,Y),G(X,Z))\le\sqrt{G(X,Y)G(X,Z)} .
$$
Taking expectations bounds the square root of the average $Q$ test below by $2\sum_i\pi_i\langle f_i,T_\lambda f_i\rangle-\mu$. Summing (4) shows $\mu\le p+o(1)$. At near-equality it also gives $\operatorname{Var}_i(\mathbb E f_i)=o(1)$ and $\sum_i\pi_i\sum_{|S|\ge2}\widehat f_i(S)^2=o(1)$.

For clarity, the degree-one stability used in both cases is uniform on $p\in[1/2+\varepsilon,2/3]$. If a Boolean rule has mean $p+o(1)$ and tail $\sum_{|S|\ge2}\widehat f(S)^2=o(1)$, its linear projection $L$ has bounded eighth moment by the bounded standardized bits and Hoeffding's inequality. Interpolation and $f^2=f$ give $\|L^2-L\|_2=o(1)$. Its two-coordinate coefficients are $2\widehat f(\{i\})\widehat f(\{j\})$. Since the first-level norm squared stays bounded below, all but $o(1)$ of it lies at one index. Rounding the corresponding single-bit conditional expectation of $f$ gives $o(1)$ disagreement with a one-bit function. The constants and negative dictator have means bounded away from $p$, so the function is a positive coordinate projection. This argument applies in weighted probability in the adjacent case. Rows close to projections of different copies give an actual full square with probability at least $(2p-1)^2$ minus the four disagreement probabilities: on each of the two distinct copies both parallel sides are present with probability at least $2p-1$. By (1) all but $o(1)$ direction weight selects the same projection.

## The singleton alternative

Suppose that zero, all singletons and all three-edge patterns have mass at least $a$. Sample four direction labels independently from $\pi$. For fixed $t>0$ apply the common-set construction with $\xi=u=t$ to these four functions. Except on an event of probability $o_t(1)$ over their labels, the labels are distinct and all six tests have $d_P<a^B\kappa$, by (1). On that event the four tables $J$ are exactly pairwise compatible with the pattern set of zero, one and three edges. Each table misses at most $2t$ of its original row's accepts.

We recall the finite compatible four-table result from [the independent-copy density argument](copy_aggregation_price.md). Compressing each Boolean table upwards in one bit preserves compatibility for these patterns: at a zero side of a would-be violating column, both old values are available and any other three bits admit a completion. Each compression increases the $p$-mass by $(2p-1)$ times the probability the row changes. The fully compressed tables satisfy the four-set intersection condition, since every nonfull column can be extended to a three-edge column. At equal direction weights $1/4$, their average mass is at most $p$, and if their loss tends to zero all four approach one common coordinate projection. The quantitative proof is uniform in the number of bits. Telescoping the compression changes transfers this stability back to the four original tables when $p\ge1/2+\varepsilon$. Thus for each compatible sample $\overline{\mu(J)}\le p$, where the bar denotes its four-direction average, and a sample with small loss $p-\overline{\mu(J)}$ has small average disagreement from one projection.

The false-negative bounds give $\mu\le p+2t+o_t(1)$ after averaging directions. Let $t$ tend to zero. If $\mu\ge p-o(1)$, the nonnegative table loss on compatible samples has expectation at most $2t+o_t(1)$, counting loss only on that event. The average disagreement of the original rows from their tables on that event has the same type of bound: it equals the average of $\mu(J)-\mu(f)$ plus twice the false-negative mass, and the exceptional samples cost $o_t(1)$. Take $n\to\infty$ followed by $t\downarrow0$. Four independent sampled directions then approach a single common projection in probability. A diagonal choice of tolerances gives the equivalent sequential statement. Two different projections have disagreement $2p(1-p)$ bounded below. Assign each row its nearest projection, breaking ties consistently. Almost every four-tuple now selects the same label, because a tuple approximating one projection well has that unique nearest label in every position. If the masses of the labels are $c_j$, then $\sum_j c_j^4\to1$, forcing $\max_j c_j\to1$. The assigned projection for a typical direction has vanishing disagreement. This supplies $t_n$ also in the singleton case.

The unedited graph consequently agrees in mean with the selected copy up to $o(1)$, and the additional repair changes at most $\eta_n$. Taking subsequences in the two alternatives proves the assertion for all inputs in the stated regime.

The companion exact replay checks the triangle channel, both labelled square placements, the spectral lower bound and the common-coordinate energy identity on small truth tables. The asymptotic transfer and rigidity theorem use the proofs above and the cited low-influence result.

## Vanishing full-square frequency and nonidentical inputs

Both the positive-gap argument and [the half-density, positive-vacancy theorem](half_density_copy_rigidity.md) use the editing assumption only to deduce (1). Hence the same conclusions about the *unedited* output hold whenever its expected weighted fraction of full squares tends to zero, even without any given square-removal procedure. In the near-density-preserving case, replacing the output by the selected input itself then gives a square-free repair with vanishing expected weighted edit cost. This deduction is specific to the aggregation model.

There is also a version for independent inputs with potentially different global graphs. Suppose the labelled square law $P_{n,l}$ of every independently relabelled input $l$ is within $b_n\to0$ in total variation of a common reference square law $P_n$. The reference may be an actual square-free input law in either regime of these two theorems. No bound on $k_n b_n$ is required. Write $p_n$ for the reference edge density. If the aggregated output has vanishing expected weighted full-square frequency, its expected density is at most $p_n+o(1)$. At equality up to $o(1)$, the same conclusion holds with a deterministic choice among the supplied, possibly nonisomorphic input graphs.

To verify this, couple a physical column $X_l$ of law $P_{n,l}$ maximally with a reference column $Y_l$ of law $P_n$, independently across $l$. Average each coupling over square symmetries so that its one-bit channel is common to all sides. Each coordinate's marginal bit correlation $\lambda_l$ tends to one uniformly, since the bit disagreement is at most $b_n$ and the reference biases stay away from zero and one. The two positive completions establishing the uniform one-side versus rest correlation bound persist in every physical column for large $n$. The tensor proof of the smoothing estimate above still applies to these independent nonidentical columns. Choose $q_n\uparrow1$ so slowly that $(\max_l(1-\lambda_l^2))/(1-q_n)\to0$. For each side define
$$
       g_i(Y)=\mathbb E[T_{q_n}f_i(X)\mid Y],
$$
using the respective product marginals. On support $S$ the conditional-expectation channel has singular value $\prod_{l\in S}\lambda_l$ between the corresponding normalized binary product bases. Therefore
$$
 \mathbb E|T_{q_n}f_i(X)-g_i(Y)|^2
 \le \max_l(1-\lambda_l^2)\sup_{d\ge1}d q_n^{2d}=o(1)
$$
uniformly in $i$. The reference fourfold test on $g_i$ has vanishing average; replacing each physical factor by its smoothing and then by $g_i$ costs $o(1)$. Their individual marginal means are unchanged. Round to $h_i=\mathbf1_{\{g_i\ge t_n\}}$ with $t_n\downarrow0$ slowly enough to preserve vanishing full tests, using the factor $t_n^{-4}$. The rounded mean is at least the original mean minus $t_n$. The reference theorem bounds the rounded output density by $p_n+o(1)$ and, in case of near equality, gives one reference coordinate $t$ with vanishing weighted mean Hamming disagreement. At equality $\mathbb E|h_i-g_i|$ averaged over $i$ goes to zero by the clipping estimate in the half-density proof.

To transfer this agreement back, sample $X'$ by independently $q_n$-retaining or marginally resampling the bits of $X$. Since $Y_t$ is Boolean, $\mathbb E|g_i(Y)-Y_t|=\Pr(f_i(X')\ne Y_t)$. The event $X'_t\ne Y_t$ has probability at most $1-q_n+b_n$. The word $X'$ has the physical product marginal. Thus the original output agrees in expected weighted Hamming distance with the *actual* input at index $t$ up to $o(1)$, also when different supplied graphs have disparate higher-order statistics.

Without the closeness assumption, independent identically distributed random square-free input graphs give a further immediate instance of the original theorem. Their single-column law is the common mixture of their square laws. All marginal and square-count inequalities used to obtain positive patterns persist under mixing, using Jensen for the quadratic vacancy bound. The expectation is over both independent graph choices and their independent isometries, and the chosen input index is deterministic.

## Dependence on position

A further version allows a different *deterministic* rule $f_{x,i}$ for each direction $i$ at each even vertex $x$. The flag of an unoriented edge uses the rule at its even endpoint. Sample $x$ uniformly on the even shore and $i,j$ independently from $\pi$, and put $y=x+e_i+e_j$ over $\mathbb F_2$. Use the product marginal of the copy bits to measure rule disagreement. Suppose
$$
 \zeta=\mathbb E_{x,i,j}\Pr(f_{x,i}\ne f_{y,i})=o(1).
$$
Then the preceding density bound still holds. At density preservation there are deterministic copy labels $t(x)$ such that the expected weighted edge disagreement with the local rule “read input $t(x)$” vanishes. The expected vacancy difference from the input law also vanishes. The labels satisfy
$$
  2p(1-p)\Pr(t(x)\ne t(y))
  \le 2\,\mathbb E_{x,i}\Pr(f_{x,i}\ne X_{t(x)})+\zeta
$$
for identically distributed copies. This includes a partition into arbitrarily many position classes whose boundary is crossed with probability $o(1)$ in this two-coordinate walk.

Indeed freezing all four side rules at $x$ leaves the weighted edge marginal unchanged. For distinct axes the error in a full-square or empty-square test is bounded by the two changed rules, giving at most $2\zeta$ after averaging. Uniform isometries give the same physical column law at every fixed square. The resulting mean full-square probability, first averaged over axes and then over $x$, tends to zero. For all but a vanishing fraction of $x$ the local full probability tends to zero with an appropriate common cutoff. The sequence form of the preceding homogeneous theorem gives a uniform $o(1)$ upper excess in density over these good vertices: otherwise take one violating vertex from a subsequence and apply the theorem there. If the global density is near the upper bound, the local density loss also tends to zero in probability. Apply the rigidity assertion by the same subsequence selection and integrate the bounded local errors. On a frozen square the four projections now read the same copy $t(x)$, whose vacancy law is independent of the deterministic choices of $x$ and $t(x)$. Finally, the displayed label-switch inequality is the triangle inequality between the two projection functions through $f_{x,i}$ and $f_{y,i}$, using stationarity of the uniform even vertex for every pair $i,j$.

Different locations may genuinely require different input labels. In the uniform-axis case take two independent copies and select $t(x)=1+x_1$. Within either coordinate-one facet all transverse edge flags then come from one copy. Erasing the first direction costs $1/n$ and leaves two square-free facets. With independent axis sampling, $\Pr(t(x)\ne t(y))=2(n-1)/n^2$, or exactly $2/n$ conditional on distinct directions. The variation bound is an equality with zero local projection error. Either fixed input nevertheless has expected whole-graph edge disagreement $p(1-p)$ before the $1/n$ repair, because the two copies disagree with probability $2p(1-p)$ and half the even vertices choose each label. This example applies to any nondegenerate input density, conditionally also in the regimes of the two rigidity theorems.

The finite spatial replay enumerates all two-label assignments of even vertices in dimensions three, four and five, and checks the exact independent-bit disagreement on every two-coordinate transition.
