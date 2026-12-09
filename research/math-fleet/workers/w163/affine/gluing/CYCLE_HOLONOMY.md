# Cycle holonomy criterion for gluing local binary potentials

This note sharpens the tree-gluing lemma in `TREE_GLUING.md`: for a connected overlap nerve, the complete obstruction is a class in its first cohomology with coefficients in \(\mathbb F_2\).

## Setup

Let \(X\) be a finite set, \(E\subseteq\binom X2\), and \(g:E\to\mathbb F_2\). Let \((X_i)_{i\in I}\) cover the endpoints of all edges in \(E\), with every edge of \(E\) contained in some \(X_i\). Let \(N\) be the intersection graph: \(ij\in E(N)\) iff \(X_i\cap X_j\ne\varnothing\). Assume \(N\) is connected. For each \(ij\in E(N)\), assume the graph induced by \(E\) on \(X_i\cap X_j\) is connected (a singleton is permitted). Also assume (a) the graph induced by \(E\) on each \(X_i\) is connected, and (b) for every \(x\in X\), the subgraph of \(N\) induced by \(I_x=\{i:x\in X_i\}\) is connected. Finally assume local primitives \(p_i:X_i\to\mathbb F_2\) exist, so \(g(xy)=p_i(x)+p_i(y)\) on every edge contained in \(X_i\).

For an oriented nerve edge \(i\to j\), define \(\delta_{ij}\in\mathbb F_2\) by
\[
p_i(x)+p_j(x)=\delta_{ij}\quad(x\in X_i\cap X_j).
\]
This is well-defined: along every overlap edge \(xy\), the difference at \(x\) plus the difference at \(y\) is \(g(xy)+g(xy)=0\), and connectedness propagates equality. Also \(\delta_{ji}=\delta_{ij}\).

## Theorem (exact cycle criterion)

A global primitive \(p:X\to\mathbb F_2\) exists if and only if the sum of \(\delta\) along every cycle of \(N\) is zero.

### Proof

If a global primitive exists, then on each \(X_i\), the functions \(p_i\) and \(p|_{X_i}\) differ by a constant on every connected component of the constraint graph induced on \(X_i\). In the intended application each \(X_i\)'s constraint graph is connected; under this additional local connectedness, write that constant as \(c_i\). Then \(\delta_{ij}=c_i+c_j\), and every cycle sum vanishes.

Conversely, suppose every cycle sum vanishes. Fix a root \(i_0\) and set \(c_{i_0}=0\). For any vertex \(i\), define \(c_i\) as the sum of \(\delta\) along any path from \(i_0\) to \(i\). The cycle condition makes this path-independent and gives \(c_i+c_j=\delta_{ij}\) on every nerve edge. Set \(q_i=p_i+c_i\). Then \(q_i=q_j\) on every overlap. Hence \(p(x)=q_i(x)\), for any \(i\) with \(x\in X_i\), is well-defined; every constraint edge is covered by some \(X_i\), so \(g(xy)=p(x)+p(y)\). QED.

### Important qualification

The converse needs only connected overlaps and the cycle condition. The forward implication as stated needs each local constraint graph on \(X_i\) connected to ensure that the restriction of a global primitive differs from \(p_i\) by one constant. Without that, a local piece with several constraint components has several independent gauge constants, and the correct obstruction is a gain-graph system on those components rather than a single bit per nerve edge. This distinction is essential; the simplified cycle criterion must not be applied to disconnected local pieces.

## Consequence for the sixteen-point program

The tree case has no cycle conditions and is automatically glueable. For a cyclic nerve satisfying both local connectedness conditions and connected overlaps, one only needs to compute a basis of the cycle space and evaluate the holonomy bits on that basis. Thus the gluing obstruction has dimension exactly the cycle rank \(|E(N)|-|V(N)|+1\), rather than one independent compatibility test per pair of pieces.

The remaining hard combinatorial task is unchanged: prove that the minimal odd-circuit support at sixteen points admits such a cover with connected local pieces/overlaps, or show that the six-point constraints force the cycle-holonomy vector to vanish. This note does not assert that decomposition and is not a proof of Erdős 161(i).
