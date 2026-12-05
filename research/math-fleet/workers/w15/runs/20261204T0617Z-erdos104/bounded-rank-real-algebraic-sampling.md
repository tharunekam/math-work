# Effective specialization of bounded-rank planar configurations

Let a nonempty joint sign condition on $s$ integer polynomials in $k$ real variables be given. Suppose $k$ and the maximum polynomial degree $d$ are fixed, and all coefficients have bit size $\tau=O(\log(2n))$. Then one can realize the entire sign condition in a single number field $K\subset\mathbb R$ of bounded degree, with coordinate logarithmic heights $O(\log(2n))$ and one integer $1\le q\le (2n)^{O(1)}$ such that all coordinates multiplied by $q$ lie in $\mathcal O_K$. The implied constants depend only on $k,d$ and the coefficient bit-size constant. In particular they do not depend on $s$. A polynomial bound on $s$ bounds the overall enumeration cost when $k,d$ are fixed.

## The precise sampling theorem

In *Algorithms in Real Algebraic Geometry*, second edition, §13.1, Basu, Pollack and Roy give Algorithm 13.2 (Sampling), its complexity analysis on printed pp. 513–514, and Theorem 13.11 on p. 514. For integer input, the real univariate representation of an individual sample has degree $(O(d))^k$ and coefficient bit size at most $\tau d^{O(k)}$. The proof on p. 514 explicitly bounds the sizes after substituting rational values for the two infinitesimals. This is the relevant step for a sample in the real field itself. Their Theorem 13.16 concerns rational samples for *strict* conditions. Conditions that include equations require the algebraic statement. [Basu–Pollack–Roy, p. 514, Theorem 13.11 and preceding analysis](https://www.cs.umd.edu/~gasarch/COURSES/752/S26/slides/AlgorithmsInRealAlgGeom.pdf#page=519).

Choose an output sample satisfying the specified signs. It has the form $x_i=g_i(t)/g_0(t)$ for a single real root $t$ of $f$ with $g_0(t)\ne0$. In particular $K=\mathbb Q(t)$ has degree at most $\deg f$. Write $D$ for a fixed upper bound for the degrees of all these polynomials, and $H$ for a common absolute coefficient bound, enlarged to $H\ge2$. Here $D=O_{k,d}(1)$ and $H\le(2n)^{O_{k,d}(1)}$ with the bit-size constant understood.

Let $a$ be the leading coefficient of $f$ and $\alpha=at$. If $m=\deg f$, the polynomial $a^{m-1}f(T/a)$ is monic and integral, so $\alpha\in\mathcal O_K$. Put $b_i=a^Dg_i(t)$. Each $b_i$ is an integral polynomial in $\alpha$. Every conjugate of $t$ is also a root of $f$ and has modulus at most $1+H$ by the elementary Cauchy root bound. Thus each conjugate of each $b_i$ has modulus at most $(D+1)H^{D+1}(1+H)^D$. For nonzero $b_0$, the field norm gives one positive rational integer

$$
q=\big|N_{K/\mathbb Q}(b_0)\big|\le(2n)^{O_{k,d}(1)}.
$$

The quotient $q/b_0$ is an algebraic integer (use the constant term of its monic characteristic polynomial). Consequently every $qx_i=(q/b_0)b_i$ is integral. For every embedding, every conjugate of $q/b_0$ is bounded by the product of the corresponding bounds for the other conjugates of $b_0$. Together with the archimedean bounds for $b_i$, this also bounds all conjugates of $qx_i$, giving logarithmic Weil heights of the $x_i$ of order $O_{k,d}(\log(2n))$. Any integral linear combination of the $x_i$ with polynomially bounded integer coefficients has the same common denominator and a polynomial bound at every embedding.

The sampled field has a specified real embedding. Other embeddings need not be real. For instance, the sign condition $x^3=2$ cannot be realized in a totally real field. A unit-circle counting argument using this specialization must allow complex conjugates at the other archimedean embeddings, or separately establish total reality for the particular incidence system.

## Incidences and remaining scope

For a normalized GAP $P\subset\{\sum_{j=1}^r u_j v_j\}$ with fixed rank $r$, integer coordinates $u_j$ of magnitude at most $n^C$ and real planar generators $v_j$, there are $k=2r$ real parameters. Translation may be removed. Squared distances and determinants of point differences are integer polynomials in the generator coordinates of bounded degree and coefficient bit size $O_{r,C}(\log(2n))$. Preserving their signs preserves distinctness and noncollinearity when recorded. For a designated noncollinear triple $A,B,R$, its unit circumradius equation is the degree-six equation

$$
|B-A|^2|R-A|^2|R-B|^2-4\det(B-A,R-A)^2=0.
$$

The circumcenter of each such triple has coordinates given by polynomial numerators of degree at most three divided by twice its nonzero determinant. For distinct designated centers, inequality of their two quotient coordinates can be encoded by positivity of the sum of squares of the two cross-multiplied coordinate differences. Its degree is at most ten. This preserves a separate designated unit circle for each source circle. Only polynomially many sign constraints are needed even if every pair of designated centers is compared. A bound for the specialized configuration therefore bounds the number of chosen circles in the original. Individual circumcenters need not themselves share the generator denominator.

## Related work

Green and Ruzsa's Theorem 1.1 places every planar set with $|P+P|\le K|P|$ inside a coset progression of rank $d(K)$ and cardinality at most $f(K)|P|$. The ambient additive group $\mathbb R^2$ has no nontrivial finite subgroup, so their definition reduces to a proper generalized arithmetic progression. Every side length is consequently at most the total cardinality. For fixed $K$, this verifies the required polynomial bounds on coefficient coordinates without changing their actual geometry. [Green and Ruzsa, Theorem 1.1](https://arxiv.org/pdf/math/0505198#page=2).

Currier and Solymosi, *Many unit distances requires many directions*, Corollary 2.10, explicitly show that a single circle meets an $n$-element bounded-rank generalized arithmetic progression in $n^{o(1)}$ points. Their input is Mei-Chu Chang's factorization bound for generalized arithmetic progressions. This directly controls the maximum number of contacts on a single circle. The Erdős 104 statistic counts the number of circles with at least three contacts. The former bound alone permits quadratically many three-contact circles. [Currier and Solymosi, Corollary 2.10](https://arxiv.org/pdf/2504.04208#page=3).

Mpouralntinio's Left to Solve research note 1015405, posted December 2, 2026 at 20:53:57 UTC, records an earlier specialization to a real number field without fixed dimension, and a separate totally real bounded-degree arithmetic estimate. The note states $M(P)\le C L^{3/2}+L$ for points in $K^2$, with $K$ totally real, where $L$ is a sum over marked points of products of split-prime denominator-depth factors times the number of roots of unity in $K(i)$. Its stated polynomial-denominator consequence is $n^{3/2+o(1)}$. This is a project research note and should be attributed as such. The public note gives no proof that arbitrary specializations are totally real. [Dated note archived on W15](https://github.com/tharunekam/math-work/blob/4c0bace286fcd8c93f5f9c75982e7d7ded73ac6d/research/math-fleet/workers/w15/runs/20261204T0617Z-erdos104/site-prior-work.json).

The searches in this review found these directly related results. No claim of priority or exhaustive literature coverage follows.

## Consequence of a uniform per-point GAP estimate

Assume the arithmetic argument establishes the following uniform bound: in a set contained in a rank-$r$ progression with integer coefficient widths at most $n^C$, the number of three-rich circles through any specified mark is at most $n^{o_{r,C}(1)}$. Specialization must preserve meaningful incidences and center distinctions, as above. A bound only on the total number of circles needs further reasoning for this consequence.

Let $P$ contain $n$ arbitrary real marks. Suppose a subset is covered by $t$ bounded-rank progression blocks with polynomially bounded coordinate widths; let $m$ be the number of uncovered marks. No agreement among the blocks' generators or origins is needed. For each fixed pin $p\in P$ and two blocks $B_i,B_j$, the union $\{p\}\cup B_i\cup B_j$ lies in one progression of rank at most $2r+2$. Translate by $p$ and adjoin the two block origins as extra generators with coefficient range $\{0,1\}$. This progression may be improper, but provides a legitimate coordinate presentation for the sampling argument. Consequently at most $n^{o_{r,C}(1)}$ circles contain this pin and two **other** marks in the two indicated blocks. Every rich circle with at least two covered contacts is counted by some pin and block pair. Every other rich circle uses at least two uncovered marks, with at most two circles per pair. Therefore

$$
M(P)\ \le\ n^{1+o_{r,C}(1)}t^2+m(m-1).
$$

In particular, $t\le n^{1/2-\gamma}$ for any fixed $\gamma>0$ and $m=o(n)$ suffice for the unrestricted conclusion on this sequence of point sets. Reversing the argument gives a structural condition on any hypothetical dense family of actual rich circles. Fix a doubling bound $D$ and $\gamma>0$. Greedily remove subsets of size at least $n^{1/2+\gamma}$ and doubling at most $D$. There are at most $n^{1/2-\gamma}$ removed blocks, each lying in a progression with uniform rank and widths by Green–Ruzsa. Hence all but $o(n^2)$ rich circles have at least two contacts in the remainder, and if $M(P)\ge\delta n^2$, that remainder contains at least $(\sqrt{\delta}-o(1))n$ marks. By construction it contains no further large subset with doubling at most $D$. The conclusion supplies two remainder contacts; a third may lie in a removed block.
