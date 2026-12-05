# Local unique sinks, narrow degree bands and edit distance

Orient each retained cube edge from its even endpoint to its odd endpoint and each missing edge in the reverse direction. Write \(O_i(x)\) for the outgoing indicator at \(x\). The retained edge indicator in direction \(i\) is \(O_i(x)+\pi(x)\) over \(\mathbb F_2\), where \(\pi\) is parity. Normalized edge-edit distance equals the average normalized Hamming distance between outmaps. Both endpoints of an edited edge record the change.

For any integers \(k\ge3,t\ge1\), put \(n=k^t\) and \(r=(k-1)^t\). There is a square-free subgraph \(H\subseteq Q_n\) with the following properties.

* Every face of dimension less than \(k\), including every translate, has exactly one sink under the induced orientation. Every square has at least one retained edge and no square contains precisely two opposite retained edges.
* Each direction retains exactly half its edges. At every vertex \(x\), \(|2d_H(x)-n|/n\le\sqrt{2(r+2)\log(2)/n}\).
* Its normalized edge-edit distance from **every** orientation with a unique sink in every face (a USO) is at least \(1/2-\sqrt{r\log(2)/(2n)}\).

Take a sequence with \(k\to\infty\) and \(t/k\to\infty\). The rank ratio \(r/n=(1-1/k)^t\) tends to zero. These graphs meet every fixed-dimensional unique-sink condition eventually, have vanishing uniform relative degree deviation and have edit distance tending to one half from the nearest USO. One half is the largest possible asymptotic distance to this class: choose independently on each axis whichever constant oriented direction agrees with at least half the edges. The resulting orientation has exactly one sink in every face.

## Construction and proof

Index the directions by \((\mathbb Z/k)^t\). With \(P\) the matrix whose row \(a\) has its 1 in column \(a+1\), form \(A=(I+P)^{\otimes t}\) over \(\mathbb F_2\). Its diagonal is 1 and its rank is \(r\), because the nullspace of \(I+P\) is the constants and ranks multiply under tensor product. For a phase \(b\in\mathbb F_2^n\), use outmap \(O(x)=Ax+b\). Flipping bit \(i\) toggles \(O_i\), so this is an orientation. Each row of \(A\) has weight \(2^t<n\). Thus the linear part of \(O_i+\pi\) is nonzero and has coefficient zero on \(i\). It is balanced even after fixing bit \(i\).

Whenever an off-diagonal entry \(A_{ij}\) is 1, the move \(i\to j\) adds 0 or 1 in each residue coordinate and adds 1 in at least one coordinate. A closed walk of positive length less than \(k\) cannot have any such move: each sum of increments lies between 0 and \(k-1\) and must vanish modulo \(k\). On every \(S\) with \(|S|<k\) the directed support off the diagonal is acyclic. A topological ordering therefore makes the principal matrix \(A[S,S]\) triangular with diagonal 1. On any \(S\)-face, having no outgoing edges in \(S\) is an invertible system in the free variables, regardless of the frozen values or phase. On a full or empty square the two equal-parity corners are sinks. On a square with two opposite retained edges the orientation is a directed cycle. This excludes all three types.

To choose the phase, put \(C=\mathrm{im}\,A\). For a uniform random \(b\) and each fixed \(c\in C\), \(2|b+c|-n\) is a sum of \(n\) independent unbiased signs. Hoeffding's bound and a union over \(2^r\) words give
\[
 \Pr[\max_{c\in C}|2|b+c|-n|>u]\le 2^{r+1}\exp(-u^2/(2n)).
\]
The choice \(u=\sqrt{2n(r+2)\log 2}\) makes the right side one half. At every vertex, parity either preserves or complements the outmap when computing its retained degree. Hence such a phase suffices throughout the cube.

Finally let \(U\) be any USO. For each set of axes \(S\), count the solutions \(O_U(x)\cap S=\varnothing\) by assigning one sink to each \(S\)-face. There are \(2^{n-|S|}\). Thus for uniform \(x\), the distribution of \(O_U(x)\) agrees with uniform on every event of being disjoint from \(S\). Inclusion-exclusion determines every atom, so \(O_U(x)\) is uniform on all \(2^n\) patterns. The outmap of \(H\) belongs to \(b+C\). For independent uniform \(Y\), the expected distance to \(b+C\) bounds the unnormalized mean edit distance from below. For a fixed \(c\), the signed score \(n-2|Y+b+c|\) is a sum of \(n\) independent unbiased signs, with exponential moment at \(\theta>0\) bounded by \(\exp(n\theta^2/2)\). Log-sum-exp and Jensen bound the expected maximum score by \(r\log(2)/\theta+n\theta/2\). Minimization yields \(\sqrt{2nr\log 2}\), proving the distance bound for every phase.

These graphs have density exactly one half. The conclusion rules out repair by changing a vanishing fraction of edges into an all-dimensional USO under these hypotheses. The unrestricted Erdős 86 upper bound remains open. Unique sink orientations and their outmap characterization were studied by [Szabó and Welzl](https://page.mi.fu-berlin.de/szabo/PDF/uso.pdf).
