# Quadratic switching of square patterns and exact obstructions to row XOR

Write $f_i(x)\in\mathbb F_2$ for the indicator of the edge in direction $i$ at $x$; it ignores $x_i$. Let $p$ be the fraction of cube edges retained and $v$ the fraction of empty coordinate squares. There are two distinct questions: which given edge signs can be switched to cover the cube's squares, and whether some unrelated sequence of graphs can attain the unrestricted extremal density with $v\to0$.

## What one quadratic vertex switch achieves

Switch the signing by the vertex phase $Q(x)+b\cdot x$, with $Q(x)=\sum_{i<j}x_ix_j$ and arbitrary $b\in\mathbb F_2^n$. The new edge indicator is
$$
 f'_i(x)=f_i(x)+\sum_{j\ne i}x_j+b_i .
$$
On every $ij$-square each parallel pair changes its agreement status: equal entries become opposite, and opposite entries become equal. Odd faces stay odd; old empty or parallel-two faces become adjacent-two. If the original graph is square-free, the only faces that can now be empty or full are the old adjacent-two faces. On each of these faces the two new parallel pairs are constant. Write $c_i,c_j$ for the new pair values before the phases $b_i,b_j$ are added. Preventing a full square forbids the single pair of bits $(1+c_i,1+c_j)$. Thus exact square-freeness after this switch is a 2-SAT instance (one binary clause per old adjacent-two face). Simultaneous coverage and square-freeness ask for the parity equations $b_i+b_j=1+c_i+c_j$ on those faces. In particular every graph with no adjacent-two or full squares switches to a covered, square-free graph by every choice of $b$. More generally independent uniform phases have expected full- and empty-face densities both equal to one quarter of the original adjacent-two face density.

For $\sigma_i=2f_i-1$ and the transverse sign $\chi_{\neg i}(x)=(-1)^{\sum_{j\ne i}x_j}$, the new mean retention in row $i$ is $(1+(-1)^{b_i}\mathbb E[\sigma_i\chi_{\neg i}])/2$. An original positive bias need not be preserved. For example, the axis-major $Q_4$ mask **e7dbe77e** has all 24 square faces of size three and edge density $3/4$. All four transverse coefficients vanish, so every quadratic-plus-linear switch above has density exactly $1/2$. Signed block composition with this mask as the inner signing likewise kills the transverse coefficient in every row: the outer sign uses the block parity vector and ignores its own block, and the inner row has zero transverse coefficient. Repeated composition has dimension $4^k$, all squares odd, and mean sign $2^{-k}$ since the outer and inner means multiply. The switch loses its entire $1/(2\sqrt n)$ excess at each such dimension.

## Locking a prescribed square pattern

Take a square face in directions $i,j$ and prescribe any of its 15 nonfull patterns. Select four distinct additional axes, one for each side. Keep each required one-edge directly; replace each required zero-edge by the three-edge detour in its designated axis. The four base vertices and all intermediate vertices used by these detours are distinct. The graph on these sites consists of a single cycle of length $4+2z\ge6$, where $z$ is the number of zero-edges. Keep these cycle edges and erase all other edges incident to these sites. The implanted component is square-free. In every square-free supergraph its four base edges still have exactly the prescribed pattern: each of the prescribed missing edges already has a retained three-edge detour. The set of possible sites for the gadget, allowing any prescribed pattern, has at most 12 vertices.

## Arbitrary independent low-degree row additions can all be prohibited

For each direction let $\mathcal C_i$ be a prescribed family of at most $A$ Boolean functions independent of its own bit, including zero. Assume each nonzero member has density at least $\delta>0$. For sufficiently large $n$, put
$$
 m=\left\lceil \frac{15}{\delta}\big(2\log A+\log(4n)\big)\right\rceil .
$$
If $nm=o(2^{n/2})$, every square-free $H\subset Q_n$ admits a square-free modification $\widetilde H$ differing on at most $O(nm/2^n)$ of host edges with the following property:

**For every square-free supergraph $G\supseteq\widetilde H$, the only tuple $(L_i)\in\prod_i\mathcal C_i$ for which $(f_i^G+L_i)_i$ is square-free is the all-zero tuple.**

Use at most $\lceil n/2\rceil$ unordered axis pairs covering all directions. For each pair choose $m$ independent uniform parallel square faces, each with a uniformly marked corner, and independent uniform nonfull patterns. Fix the four distinct auxiliary axes for each axis pair before sampling and assign them to the four sides relative to the marked corner. On a square where one of the two additions changes any edge, the four values obtained by complementing their four addition bits constitute a nonfull pattern. If this pattern is planted, those four edges are all present after the additions. For any pair of codewords with at least one nonzero member, the chance of such a square is at least $\delta$: a random corner of a random parallel face is uniform on the cube. Conditional on that event the planted pattern is the required one with probability $1/15$. For this pair of words the chance of missing all $m$ tests is at most $\exp(-m\delta/15)$. A union bound over the axis pairs and at most $A^2$ codeword pairs per test yields failure probability at most $1/4$.

For each sampled face the distribution of its possible gadget sites is invariant under cube translations. Two independent such sets therefore have expected intersection size at most $144/2^n$. The probability of any collision is $O(n^2m^2/2^n)=o(1)$. Choose an outcome with no collision and all tests successful, then implant the locked cycles. The normalized edit bound follows since there are $O(nm)$ sites and each meets $n$ host edges. Every nonzero tuple has a nonzero codeword in some tested pair. Locks continue to prohibit that tuple even after adding arbitrary edges subject to square-freeness. In particular, beginning at an edge-density maximizer and greedily saturating the modification gives an ordinarily saturated near-maximizer with this rigidity.

For functions of binary algebraic degree at most $d$, one can take
$$
 A=2^{\sum_{j=0}^{d}\binom{n-1}{j}},\qquad \delta=2^{-d}.
$$
For the latter bound, a top monomial of degree $k$ has a nonzero $k$-fold coordinate difference, so every coset of its $k$ coordinate axes meets the support. For $d=o(n)$ both $m$ and $nm$ are $2^{o(n)}$. Therefore **a $2^{-n+o(n)}$ fraction of edits can prohibit every nontrivial simultaneous collection of independent degree-$d$ row additions**, including all quadratic vertex switches and all independent row complements when $d\ge1$. This tests exact preservation; the planted witnesses occupy only a vanishing part of the cube and do not rule out a further small repair after switching.

## Many complicated row changes in any macroscopic replacement

Use all $\binom n2$ pairs in the preceding construction. This costs one extra factor $n$ in the number of sites and still costs only $2^{-n+o(n)}$ of host edges for degree $d=o(n)$. If $G'$ is any square-free graph and $G$ any square-free extension of the implanted graph, write $L_i=f_i^{G'}+f_i^G$. Any two differences in their respective codes must now both be zero. In particular, among the changed directions at most one can have an allowed difference. A vacancy change of magnitude $\Delta$ requires at least $\Delta n/2$ changed directions, since a fixed direction belongs to fraction $2/n$ of all geometric squares. This forces at least $\Delta n/2-1$ row differences of algebraic degree greater than $d$.

There is also a version for codes containing functions of arbitrarily small density. In a tested pair forbid only codeword pairs for which at least one difference has density at least a specified $\delta>0$. The planted witness probability is still at least $\delta/15$ for each such pair. The number of tests can be much larger if collisions are prevented as the faces are sampled. At each step, choose a fresh uniformly marked face subject to its set of possible gadget sites avoiding all earlier such sets. If there are $T$ tests altogether, the unconditional collision probability at any step after any history is at most $144T/2^n$: every possible site of a uniform marked face is uniform on the host. If $144T/2^n\le\delta/2$, conditioning leaves a probability at least $\delta/2$ that some edge receives a nonzero addition from a fixed tested pair with a heavy member. The conditional success probability, after drawing the independent pattern, is at least $\delta/30$. The probability of missing one fixed pair over its $m$ tests is therefore at most $\exp(-m\delta/30)$ despite the dependence between draws.

Fix $0<\eta\le1$. Divide the directions into disjoint sets of size at most $K=\lceil8/\eta\rceil$, using $\lceil n/K\rceil$ sets, and test every pair within each set. With $\delta=\eta/2$, take $m$ so that $\binom K2\lceil n/K\rceil A^2\exp(-m\delta/30)<1$. The total number of tests is $T=O_\eta(n(\log A+\log n))$. Suppose any square-free $G'$ differs from a square-free extension $G$ at relative edge Hamming distance at least $\eta$. At least $\eta n/2$ directions have row difference of density at least $\delta$: otherwise their weighted average, with equal axis weights, is less than $\eta$. In each part at most one such heavy row difference is in the code, since two affordable heavy rows would give a full square on one of the implanted faces. Thus at least $\eta n/2-\lceil n/K\rceil$ directions both change at positive mass and have their difference outside the code.

For example use all Boolean circuits of at most $S_n$ gates on the $n-1$ transverse input bits, with arbitrary binary Boolean gates. Specifying the two inputs and one of 16 gate tables for each gate, and an output, gives $\log A=O((S_n+1)\log(n+S_n))$. If
$
n(S_n+1)\log(n+S_n)=o(2^n),
$
the construction costs $o(1)$ of the host edges. In particular one may take $S_n=\lfloor2^n/(n^2\log n)\rfloor$. For every fixed vacancy decrease $\Delta>0$, edge Hamming distance is at least $\Delta/4$: every changed empty-face indicator meets an edited edge and each cube edge belongs to $n-1$ squares. Taking $\eta=\Delta/4$ yields near-maximizers from which every such square-free replacement has $\Omega_\Delta(n)$ positive-mass row differences of circuit complexity greater than $S_n$. Starting at a near-maximizer, the subsequent saturation changes only $o(1)$ of host edges, since its edge count is bounded by the unrestricted maximum. Thus both near-optimal density and every fixed local motif density survive the implantation and saturation. Exact complexity remains compatible with small Hamming approximations.

## Finite replay

The independent program enumerates all 15 square-free local patterns and all 240 corner/phase choices and checks the four-cube loss example. In a deterministic 14-cube instance, 375 protected faces test all pairs of affine additions on two control bits that ignore their own axis, along a seven-pair axis cover. After planting, it greedily saturates the actual graph, checks every remaining missing edge has a detour and every one of the 372,736 squares is square-free. All 375 planted patterns persist. The 393 nonzero test-code pairs have 1,167 explicit full-square witnesses. The asymptotic circuit-size result uses the sampling argument above.

The unrestricted existential replacement question remains equivalent to the cofinal sparse-witness problem. On its compact limiting maximum-density face vacancy attains a minimum. A strict vacancy decrease that preserves that density at each positive-vacancy minimizer would already prove vanishing minimum, even without a uniform contraction factor. The switching obstruction above concerns proposed operations on a given graph and leaves unrelated replacements open.

## Sharp row noise bounds from the switched Gram matrix

The following estimates permit all edge patterns, including a full square. For each unordered axis pair let $a_{ij}$ be the fraction of its squares with two adjacent edges, and let $c_{ij}$ be the fraction with either zero, four, or two parallel edges. Let $a,c$ be the corresponding averages. Put $\sigma_i=2f_i-1$. Let $B$ be any symmetric binary matrix on the axes, with zero diagonal, and put $\tau_i=\sigma_i\chi_{B_i}$, where $\chi_{B_i}$ denotes the Walsh character on row $i$ of $B$. These signs result from the vertex quadratic having Hessian $B$. The Gram matrix $G_{ij}=\mathbb E(\tau_i\tau_j)$ has diagonal one and obeys
$$
 |G_{ij}|\le M_{ij},\qquad
 M_{ij}=\begin{cases}a_{ij}& B_{ij}=1,\\ c_{ij}& B_{ij}=0,\end{cases}
 \quad M_{ii}=0.
$$
Indeed on a fixed $ij$-square the two incident signs are functions of opposite bits, so their four-corner product average vanishes unless both parallel pairs are constant. The quadratic switch toggles their agreement statuses simultaneously when $B_{ij}=1$. The magnitude of the surviving corner average is one.

Consequently, for any real vertex function $g$ of uniform $L^2$ norm one,
$$
 \sum_i|\mathbb E(g\tau_i)|^2\le1+\|M\|_{\rm op}.
 \tag{1}
$$
To see this apply Cauchy--Schwarz to $\langle g,\sum u_i\tau_i\rangle$ for unit $u$, and use $u^\mathsf T G u\le1+|u|^\mathsf TM|u|$. In particular if $a=0$ the transverse-parity-switched rows are orthonormal.

Draw an axis $i$ uniformly, then a set $S$ with probabilities $\widehat{\sigma_i}(S)^2$. This is a probability distribution by Parseval and $i\notin S$. Let $K=|S|$. For $0\le l\le n-1$, and $n\ge2$,
$$
 \mathbb E\frac{\binom K l}{\binom{n-1}l}
 \le\frac1{l+1}+\min\{\sqrt a,\,la/2\}.                            \tag{2}
$$
On a uniformly random $(l+1)$-face apply (1) to $g=1$, with $B$ having all off-diagonal entries one. Write $m=l+1$ and $a_F$ for the adjacent-two fraction on the face. The sum of squared transverse coefficients is at most $1+\sqrt{m(m-1)a_F}$ by the Frobenius norm, since $a_{ij,F}^2\le a_{ij,F}$. It is also at most $1+\binom m2 a_F$: decompose $M$ into its individual symmetric pair matrices, each of norm $a_{ij,F}$. Average over the face and divide by $m$, using $\mathbb E a_F=a$ and concavity for the square root. For $m=1$ the trivial bound is equality. To identify the left side, fix the free axes $J$ and $i\in J$. Averaging the squared restricted coefficient for $J\setminus\{i\}$ over the exterior bits gives precisely $\sum_{S\supseteq J\setminus\{i\}}\widehat\sigma_i(S)^2$, by orthogonality of the exterior characters. Averaging $J$ proves (2). With $B=0$ the same argument bounds $\mathbb E\binom{n-1-K}l/\binom{n-1}l$ with $c$ in place of $a$.

Let $y$ be a $\rho$-correlated copy of the uniform root $x$, so each bit is independently kept with probability $\rho$ and otherwise resampled fairly. For the transverse switch $\tau_i=\sigma_i\chi_{\neg i}$,
$$
 \frac1n\sum_i\mathbb E[\tau_i(x)\tau_i(y)]
 \le\frac{1-\rho^n}{n(1-\rho)}
       +\min\{\sqrt a,\,(n-1)(1-\rho)a/2\},\qquad 0\le\rho<1.      \tag{3}
$$
The left side is $\mathbb E\rho^{n-1-K}$. Expand $\rho^{n-1-K}=\sum_l\binom Kl (1-\rho)^l\rho^{n-1-l}$ and apply (2), equivalently averaging over $l\sim\mathrm{Bin}(n-1,1-\rho)$. The uniform benchmark arises from $\mathbb E[1/(l+1)]$. The bound also holds for the original rows $\sigma_i$ after replacing $a$ by $c$. These statements concern autocorrelation of the individual rows; the directions may have unrelated means and Walsh supports.

All the bounds $1/(l+1)$ for $a=0$ are attained simultaneously by the triangular signing $\sigma_i=\chi_{\{1,\ldots,i-1\}}$. For each axis pair exactly one parallel pair changes, so every square has odd size. The degree $K$ is uniform on $0,\ldots,n-1$. Whenever $a=0$, equality in (3) at a single $0<\rho<1$ forces equality of every factorial moment in (2), as the binomial coefficients in the mixture have positive weights. Factorial moments determine the distribution of $K$, so it must then be this uniform distribution. The first degree moment moreover satisfies the exact identity
$$
 \mathbb E[K/(n-1)]=(1+a-c)/2.                                    \tag{4}
$$
Indeed the normalized first Walsh moment is the mean probability that a row changes across another axis. The two per-face change indicators total zero on the three types comprising $c$, one on an odd face, and two on an adjacent-two face. Thus finite equality for $a=0$ forces $c=0$ as well.

There is an analogous cofinal rigidity statement. If $a_n\to0$, take any fixed $u>0$ and $\rho_n=1-u/n$ in sufficiently large dimensions. Saturation of (3) in the limit, meaning that the left side tends to $(1-e^{-u})/u$, is equivalent to $K/(n-1)$ converging in law to the uniform distribution on $[0,1]$. Indeed every subsequential limit has its $l$th moment bounded by $1/(l+1)$ for fixed $l$, using (2) and the elementary approximation of normalized falling powers by ordinary powers. Its transverse noise is $\int e^{-u(1-t)}d\mu(t)$. All coefficients of this exponential series in $t$ are strictly positive, so equality with the uniform integral forces all moments to coincide with the uniform moments. Polynomial approximation on $[0,1]$ determines the measure. The converse follows by continuity. In particular the empty, opposite-two and full frequencies all tend to zero by (4). This supplies a sufficient vacancy criterion under the specified adjacent-face and noise hypotheses. It does not show that an unrestricted extremizer satisfies them.

The spectral replay covers every Boolean edge assignment in dimensions two and three. On the three-cube it checks 98,304 Hessian pair entries, 98,304 exact face/global Fourier projection identities, and 24,576 finite factorial-moment inequalities. All 96 three-cube equality tests at noise correlation $1/2$ have uniform row-level mass and only odd faces.
