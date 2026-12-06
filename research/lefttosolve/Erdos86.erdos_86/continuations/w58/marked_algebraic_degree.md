# Degree excess forces row complexity under a common vertex weight

Let \(f_i(x)\) be the retention indicator in direction \(i\) at \(x\)
of a square-free \(Q_n\). Fix \(d\ge0\) and \(\eta>0\).
There are finite constants \(L=L(d,\eta)\), \(K=K(d,\eta)\)
with the following property. Take an arbitrary vertex weight
\(0\le w(x)\le1\), common to the rows, and arbitrary
\(\mathbb F_2\)-polynomial approximants \(h_i\) of multilinear degree
at most \(d\) omitting their own axes. Put
\(e_i=\Pr(f_i\ne h_i)\). Fewer than \(K\) axes satisfy
\[
     \mathbb E[w(f_i-\tfrac12)]-Le_i\ge\eta .                       \tag{1}
\]
The approximants need not jointly describe a square-free graph.
The constants are independent of the ambient dimension, the weight,
and the chosen approximants.

For any direction weights \(\pi_i\) summing to one, let
\(s_\pi(x)=\sum_i\pi_i f_i(x)\), \(\alpha=\max_i\pi_i\) and
\(\bar e=\sum_i\pi_i e_i\). Applying (1) with
\(w=\mathbf1\{s_\pi>1/2\}\) gives
\[
   \mathbb E(s_\pi-\tfrac12)_+
       \le \eta + K\alpha/2+L\bar e .                               \tag{2}
\]
In particular, the degree fraction of a uniform vertex exceeds
\(1/2+\epsilon\) on a vanishing fraction of roots whenever
\(\alpha\to0\) and the rows have vanishing mean error from
degree-\(d\) polynomials for a fixed \(d\). If the mean density also
tends to \(1/2\), then \(s_\pi\to1/2\) in \(L^1\). Conversely a
positive mass at \(1/2+\epsilon\) forces a positive mean Hamming error
from every fixed-degree family. At least a positive total weight of
individual rows has positive approximation error bounded away from zero.

## Marked descent on coordinate faces

We use two earlier results: the algebraic homogenization in
[bounded-degree rows](bounded_degree_rows.md) and the uniform
upper-tail estimate (5) in [direction-dependent ordered profiles](direction_dependent_vacancy_price.md).
Here the weight \(w\) may depend on the entire actual graph.
It need have no polynomial or symmetry representation.

Fix a power of two \(q>d\), \(q\ge2\). At descent level \(k\) consider
approximants \(h_i=g_i(P_i,S_i)+A_i\) over \(\mathbb F_2\), where
\(P_i,S_i\) are the counts of ones before and after \(i\) modulo \(q\),
and \(A_i\) has degree at most \(k\) and ignores \(i\).
Write \(\eta_k=\eta/2^{d-k}\). At level zero all approximants have
direction-dependent ordered count profiles. Choose \(m\ge2\)
large enough that for every square-free ordered-profile graph on
\(Q_m\) its uniform degree fraction \(s\) satisfies
\(\mathbb E(s-1/2)_+<\eta_0\). Such \(m\) exists by the ordered
tail estimate, or by integrating that bound. Set \(K_0=m\) and
\(L=m2^m\), retaining this same penalty at all levels.

Suppose \(m\) individually marked scores met threshold \(\eta_0\)
at level zero. Retain those \(m\) coordinates. On a face obtained
by fixing all others, if every approximating row agrees everywhere
with its actual row, the graph is square-free and ordered. Its
mean marked score is at most \(\mathbb E(s-1/2)_+<\eta_0\).
On a face with at least one error, mean Hamming error is at least
\(1/(m2^m)\) and the positive part of the unpenalized mean score
is at most \(1/2\). The penalty makes the score strictly negative.
Uniformly averaging the restricted scores over outside assignments
is exactly the original mean of the selected scores. This gives a
contradiction and establishes the base count.

At positive level \(k\), take
\[
 N_k=\max\{k+1,\ 1+\lceil K_{k-1}/\eta_k\rceil\},\qquad
 K_k=R_{k+1}(2^{k+1},N_k),
\]
where \(R_t(c,m)\) is a finite multicolor hypergraph Ramsey number.
If \(K_k\) rows met (1) with threshold \(\eta_k\), color each
increasing \((k+1)\)-tuple by its \(k+1\) top coefficients:
in the marked row take the coefficient of the monomial on the other
\(k\) axes. Choose a homogeneous \(N_k\)-set among those rows.
On each restricted face the degree-\(k\) terms supported inside
this selection depend only on the number of their variables before
the row. They are sums of products of elementary symmetric
functions on the before and after coordinates. For \(a<q\),
\(e_a=\binom{|x|}{a}\bmod2\) depends only on \(|x|\bmod q\),
by \((1+T)^q=1+T^q\) over \(\mathbb F_2\).
The top terms therefore enter the ordered profile; every degree-\(k\)
term using a frozen axis contributes to the residual of degree
at most \(k-1\). The old profile remains ordered since freezing
only adds constants to its counts.

The outside average still preserves the selected mean score,
including the same restricted weight and every Hamming-error penalty.
Choose a face where it is at least \(\eta_k\). By the induction
hypothesis fewer than \(K_{k-1}\) of its rows reach
\(\eta_{k-1}=\eta_k/2\). Every row score is at most \(1/2\).
The mean is therefore at most
\(\eta_k/2+K_{k-1}/(2N_k)<\eta_k\), a contradiction.
Starting with \(g_i=0\) proves (1) with \(K=K_d\).
Other axes outside the initially selected rows may be arbitrary.
For (2), sum the penalized scores with weights \(\pi_i\), bound each
exceptional positive score by \(1/2\), and restore the error term.

## Consequence for signed vacancy

Let \(v_{ij}\) be the proportion of empty \(ij\)-squares and
\(o_{ij}\) that with exactly two parallel retained sides.
Put \(v_\pi=\sum_{i\ne j}\pi_i\pi_j v_{ij}\), with \(o_\pi\)
defined analogously. Averaging the product
\((2f_i-1)(2f_j-1)\) over the four corners gives \(1\) on an
empty face, \(-1\) on a parallel two-edge face, and zero on the
other square-free types. Consequently
\[
 \mathbb E(2s_\pi-1)^2=\sum_i\pi_i^2+v_\pi-o_\pi .
\]
Since \(u^2+u\le2u_+\) on \([-1,1]\), the finite conclusion is
\[
 2p_\pi+v_\pi-o_\pi
 \le 1-\sum_i\pi_i^2+4\eta+2K\alpha+4L\bar e .                      \tag{3}
\]
For fixed algebraic degree and vanishing mean approximation error
the limiting signed price is at most one. At limiting density one
half, empty squares and parallel two-edge squares have the same
limiting frequency, allowing both to have positive density. This
covers square-free graphs with [balanced quadratic rows](balanced_quadratic_vacancy.md)
of unbounded private parity rank. The unrestricted sparse-vacancy
witness requirement remains open.
