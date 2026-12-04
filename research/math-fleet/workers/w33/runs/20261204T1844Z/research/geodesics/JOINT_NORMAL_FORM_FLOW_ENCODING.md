# Exact finite extended formulation for the joint normal form

This is a finite encoding and a bounded-search aid. Solver timeouts or
uncertified infeasibility reports are not mathematical exclusions.

Let `N=2^n`, `M=N/2`, and choose the fixed integer

\[
B=(2n-1)M+1.
\]

Use Boolean edge variables `x_e`, exact Boolean adjacent-wedge variables
`z_(v,i,j)=x_(v,i)x_(v,j)`, and exact Boolean parallel-link variables
`l_(i,t,u)` for the conjunction of the two transverse edges between
neighboring direction-i sites t,u. Each conjunction is imposed by the
three usual linear AND inequalities. Every coordinate square has sum
of its four edge variables at most three.

## 1. A linear certificate for a full-direction lexicographic optimum

For a fixed direction i, orient its bipartite site link graph from even
site parity to odd site parity. Put a nonnegative continuous variable
`f_(i,t,u)` on each possible oriented link, with

\[
0\le f_{i,t,u}\le BM\,l_{i,t,u}.
\]

At every site `t={v,v+i}`, impose the node capacity

\[
\sum_{\text{links incident to }t}f_{i,t,u}
 +\sum_{j\ne i}\{x_{v,j}+x_{v+i,j}\}\le B-1.
\tag{1}
\]

The sum on the left after the flows is the outside-degree sum. Thus
the node capacity is exactly `B-w_i(t)`, where
`w_i(t)=r_i(v)+r_i(v+i)+1`. These variables describe a feasible flow
through a source-even-site-odd-site-sink network: the source and sink
arc flows are the incident link-flow sums. No additional conservation
variables are required.

Let m be the total edge count, m_i the direction-i count, and let

\[
W_i=\sum_v\sum_{j\ne i}z_{v,i,j}.
\]

The current independent set of sites has added-edge weight `m_i+W_i`.
Its weight in the cardinality-dominating objective `B-w_i` is therefore

\[
(B-1)m_i-W_i.
\]

The total weight of all M sites is

\[
(B-1)M-2m+2m_i.
\]

Consequently the single linear equality

\[
\boxed{\quad
\sum_{t\to u}f_{i,t,u}+2m+(B-3)m_i-W_i=(B-1)M
\quad}
\tag{2}
\]

says that the flow value equals total site weight minus current
independent-set weight. Any feasible flow is bounded by the weight of
every vertex cover, so (2) proves that the current independent set has
maximum weight. Since `B>sum_t w_i(t)`, maximum weight is exactly
maximum cardinality followed by minimum added-edge weight, hence by
minimum degree energy. Conversely, the integral bipartite min-cut
theorem supplies such a flow whenever the current set is optimal.
Thus the certificate is exact, including the energy tie-breaker.

Continuous flow variables are sufficient: feasibility alone gives the
weighted-cover bound. Every numerical candidate must nevertheless be
reconstructed and checked independently as an exact finite graph.

## 2. The individual directional objective is linear too

With `Q_i=2D_i` as in the diagnostics note, the identity

\[
\boxed{\quad
Q_i=2W_i+(4-2n)m_i-2m+(n-1)M
\quad}
\tag{3}
\]

follows from `sum_v d(v)1_(i retained at v)=2m_i+W_i`.
Thus `Q_0>=2` is a linear integer constraint. A positive Q_0 requires
an empty face involving direction zero. Translation and permutation
of the other coordinates allow that face to be fixed at the origin in
directions zero and one without loss of generality.

The global condition `D>=1` is also linear in the adjacent-wedge
variables through the usual face/degree identity.

## 3. Adding the exact single-star lexicographic conditions

For every vertex v and every proposed star S, write k=|S| and put
`A=4n^2+1`. For a legal replacement, require

\[
A(d(v)-k)+E(H^{v,S})-E(H)\ge0.
\tag{4}
\]

The degree-energy change of one star has absolute value less than
`4n^2`, so (4) is exactly cardinality optimality followed by minimum
energy. Expanding squares replaces all products by adjacent wedges.
Illegal proposed stars are relaxed by adding a large positive multiple
of the number of chosen direction pairs whose two opposite edges are
both retained. That count is a sum of the already defined opposite
vertex wedge variables and is zero exactly for a legal star.

The implementation uses the previously audited star encoding from
`../overlap/minvar_star_milp.py`, with the flow constraints (1)--(2)
added independently. Direct finite verification, not the solver's
floating-point feasibility tolerance, determines whether any exported
candidate is a genuine counterexample.
