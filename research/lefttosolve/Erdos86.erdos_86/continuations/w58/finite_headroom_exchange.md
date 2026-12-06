# Exact multiplicity packing at half density

Let \(H,K\) be cube graphs on the same \(Q_n\), of edge densities \(p,k\), with \(K\) square-free and \(d=k-p>0\). Write \(E=n2^{n-1}\). Fix \(0<\tau<d/2\) and an integer \(q\) with \(4E\exp(-2q\tau^2)<1\). There exist \(q\) isometric copies of \(H\) and \(q\) isometric copies of \(K\) such that all input physical edge multiplicities can be reassigned into subgraphs of the corresponding \(K\)-copies. Suppose further \(k>\tau\). Every child can simultaneously lose, as a fraction of all host edges, at most
\[
 k\,\frac{d+2\tau}{k-\tau}+\sqrt{\frac{\log(2q)}{2E}}                    \tag{1}
\]
from its template. Its vacancy is at most the template vacancy plus four times this loss. Density, vacancy and multiplicity refer to actual cube graphs.

Choose the two sets of isometries independently and uniformly. At every physical edge \(e\) let \(c_e,d_e\) count occupied source and template slots. They have marginal binomial laws of parameters \((q,p)\) and \((q,k)\). Hoeffding's inequality and the union bound give a joint outcome with \(|c_e/q-p|\le\tau,\ |d_e/q-k|\le\tau\) everywhere. Thus \(c_e\le d_e\). Choose a uniform \(c_e\)-subset of the \(d_e\) available slots, independently at each physical edge, and move the original occupied slots there. This is a permutation of the slots at each edge. It deletes no input occupancy. Each chosen slot belongs to a square-free template. At any template edge its deletion probability is \(1-c_e/d_e\le(d+2\tau)/(k-\tau)\). For a fixed child these deletion tests are independent over physical edges. Applying the elementary bounded-sum Hoeffding estimate, normalized by all \(E\) edges, and then the union bound over \(q\) children proves (1). Deleting one edge affects at most \(n-1\) geometric squares. The ratio of edge count times \(n-1\) to square count is four.

## Covered templates with a positive finite excess

For every \(n\ge2\) there is a covered square-free template of density at least
\[
 \frac12+\frac{\mathbb E|\xi_1+\cdots+\xi_n|}{2n}
 =\frac12+\frac{\binom{n-1}{\lfloor(n-1)/2\rfloor}}{2^n},               \tag{2}
\]
where \(\xi_i\) are independent uniform signs. Give each direction \(i\) the sign \((-1)^{\sum_{j<i}x_j}\). Its product on every square is negative. Multiply all incident edge signs by an independent uniform sign at each even vertex, then choose each odd vertex sign to maximize its incident sum. The \(n\) neighbors of an odd vertex are distinct, so its optimized sum has the distribution of the absolute sign sum. Some choice of even signs therefore gives (2), retaining all positive edges. Vertex switching does not affect the negative product around any square, so every square has one or three retained edges. The displayed binomial identity follows by writing the first absolute moment as \(n\mathbb E[\xi_1\operatorname{sgn}(\sum_i\xi_i)]\), with ties assigned either sign, and conditioning on the other signs. The excess in (2) is asymptotic to \(1/\sqrt{2\pi n}\).

In using (1) we also need the template density to tend to \(1/2\). In fact *every* covered square-free \(Q_n\) has \(k\le1/2+1/(2\sqrt n)\): write \(\sigma_i(x)\) for the incident sign. For any two directions, the average of \(\sigma_i\sigma_j\) over a square is at most zero in a covered square-free graph (it is \(-1\) on two opposite retained edges, and zero otherwise). Jensen gives \(n^2(2k-1)^2\le\mathbb E(\sum_i\sigma_i)^2\le n\). In particular the template selected in (2) has upper excess of the required order.

Suppose \(p_n\to1/2\), and for some fixed \(c<1/\sqrt{2\pi}\) the input satisfies \(p_n\le1/2+c/\sqrt n\) eventually. Choose the template in (2), then \(d_n\ge c'/\sqrt n\) for some \(c'>0\) and \(d_n=o(1)\). Take \(\tau=c'/(3\sqrt n)\). There is a choice \(q=O_c(n^2)\) satisfying the finite condition. Formula (1) gives \(o(1)\) loss and hence, uniformly over every one of the \(q\) children, density tending to one half and vacancy tending to zero. **This includes every exactly half-density input, with arbitrary directional functions.** If \(p_n-1/2=O(1/\sqrt n)\), the individual vacancy and density errors are \(O_c(1/\sqrt n)\). No square-freeness of the source is required in this packing theorem. It preserves exact aggregate multiplicities. Individual directional counts may change.

The finite density comparison is essential to this construction. It does not give sparse children for unrestricted superhalf near-extremizers. The [strictly subhalf construction](forced_parallel_exchange.md) instead obtains the optimal nonzero vacancy \((1-2p)^2\) at every fixed \(p<1/2\).

## Exact exchanges without random sampling

For any two graphs on \(Q_n\) with exactly the same number of edges, use the group formed by the even translations and a cyclic permutation of the \(n\) axes. Its \(n2^{n-1}\) elements act sharply transitively on the physical edges. Indeed the cyclic permutation aligning specified source and target axes is unique. The even endpoints of the resulting source and target edges then determine the unique even translation. Thus, at each physical edge, the source and target group orbits have the same multiplicity, equal to the common edge count of one graph. Permuting slots realizes the entire target orbit exactly. When source and target already have the same count in each direction, the \(2^{n-1}\) even translations alone suffice. If the target is square-free all of these exact outputs are square-free. This argument allows copies to repeat when a graph has symmetry.

## Exact coverage by reserving matched edge changes

The vacancy in the preceding half-density result can be made **exactly zero in every child**, at the cost of allowing \(O(n^3)\) copies. For every fixed \(0\le c<1/\sqrt{2\pi}\), all sufficiently large \(n\), and every input graph with
\[
 |p-\tfrac12|\le c/\sqrt n,
\]
there exist that many isometric copies whose physical edge multiplicities can be reassigned exactly into covered square-free children. Each child has density \(1/2+O(1/\sqrt n)\), and their average density equals \(p\) exactly. At \(p=1/2\) every child's density differs from \(1/2\) by at most \(1/n\).

First consider even \(r\) baseline slots. In \(r/2\) of them use the graph \(P\) whose row in direction \(i\) is the parity of all transverse bits; in the other half use \(P^c\). Every square has two adjacent baseline presences and two adjacent baseline omissions. Suppose the desired changes of multiplicity at each physical edge are integers \(\delta_e\) with \(|\delta_e|\le r/(2n)\). For positive \(\delta_e\), place \(\delta_e\) parallel requests on \(e\) in the half of the slots omitting that edge. Separately for each half, these requests form a bipartite multigraph of maximum degree at most \(r/2\). A proper \(r/2\)-edge-coloring assigns the additions to slots, so that every slot gains a matching. For \(\delta_e<0\), color the \(-\delta_e\) deletion requests independently in the half retaining \(e\). Each slot loses a matching as well. The edge-coloring assertion follows by filling the degree deficits of both equally sized parts to \(r/2\) using auxiliary edges and repeatedly removing perfect matchings by Hall's theorem. Auxiliaries are discarded afterward.

No square can become full, since both originally missing edges would have to be added and they meet at a vertex. No square can become empty, since both originally present edges would have to be deleted and they also meet. The per-edge multiplicity adjustment is exact. A matching has at most \(2^{n-1}\) edges, so the net change in any slot is at most \(1/n\) of the host.

For the stated density window choose a covered template from (2) or its complement, on the same side of one half as \(p\), with density \(k\). Put \(\theta=|p-1/2|/|k-1/2|\). For all sufficiently large \(n\), \(\theta\le1-\kappa\) for a constant \(\kappa>0\) depending only on \(c\). For even \(q\) let \(m\) be the nearest even integer to \(\theta q\) and put \(r=q-m\). Take \(m\) independently isometric fixed templates and the \(r\) baseline slots just described. At a given edge the total provisional occupation is \(r/2+D_e\), \(D_e\sim{\rm Bin}(m,k)\). Its mean differs from \(qp\) by at most one. The actual source count \(C_e\) over \(q\) independent isometric copies has law \({\rm Bin}(q,p)\).

Choose \(q=C_\kappa n^3+O(1)\) even. Hoeffding's bound gives \(|C_e-qp|\le r/(8n)\) and \(|D_e-mk|\le r/(8n)\) simultaneously over all \(n2^{n-1}\) physical edges with positive probability, for \(C_\kappa\) sufficiently large. The second bound is automatic at \(m=0\). Hence \(|C_e-(r/2+D_e)|\le r/(2n)\). Absorb the discrepancies entirely inside the \(r\) slots using the two matching colorings. The other \(m\) covered copies are unchanged. At every physical edge the resulting occupied count is exactly \(C_e\), which realizes the required reassignment by permutations of its actual source slots. At \(p=1/2\) take \(m=0\).

For the half-density case alone, the simple finite sufficient condition for even \(q\) is
\[
 2n2^{n-1}\exp[-q/(2n^2)]<1
\]
by applying Hoeffding directly with tolerance \(q/(2n)\) to every original edge count. This applies to all exactly half-density source graphs, regardless of square contents or algebraic structure.

## Exactly balanced directional counts in every child

At exact half density there is an alternative to matching coloring: each child can be kept equal to a full transverse parity graph in all but one direction. In particular its flexible direction may be assigned arbitrarily while retaining exact coverage and square-freeness. We use this freedom to balance every individual directional count.

Choose \(q\) divisible by \(2n\) and put \(h=q/(2n)\). Partition the \(q\) parity slots into \(n\) groups of \(2h\) slots each, with \(h\) of each baseline phase in every group. In group \(i\) allow changes only in direction \(i\). Suppose the source multiplicities satisfy \(|c_e-q/2|\le h\). At an edge \(e\) in direction \(i\) the other groups already contribute exactly \(q/2-h\), so fill exactly
\[
 d_e=c_e-q/2+h\in\{0,\ldots,2h\}
\]
of the \(2h\) available slots. Cycle through those slots consecutively as the \(i\)-edges are processed. Because \(d_e\le2h\), a slot is never used twice at a single edge. Whenever \(\sum_{e\parallel i}c_e=q2^{n-2}\), this assigns exactly \(2^{n-2}\) flexible \(i\)-edges to every child of that group: the total number assigned is \(h2^{n-1}\), a multiple of \(2h\). All its other rows already have that count. Every square has two different directions, so at least one of its parallel pairs still belongs to a fixed parity row and contributes exactly one edge.

If the input has density \(1/2\) in each direction, independent uniform **translations alone** give the required expectation \(q/2\) on every physical edge, and the required total in each direction holds identically. If only its overall density is one half, prescribe each of the \(n\) cyclic coordinate rotations equally often and translate the copies independently. At each physical edge the \(q\) indicators are then independent, potentially with different probabilities, and their mean sum equals \(q/2\). The same cyclic prescription makes the total in each direction exactly \(q2^{n-2}\) before any random choices. In both cases the preceding Hoeffding bound gives admissible multiplicities with \(q=O(n^3)\). Hence all \(q\) covered square-free outputs have exactly half the cube's edges in **every** direction, while every physical edge retains its exact original ensemble multiplicity. This need not equal \(q/2\) on individual edges. See the [sharp lower bound for imposing that additional equality](antiperiod_rigidity.md).

The replay implements the cyclic filling on every one of the 924 half-density graphs in \(Q_3\), including all 216 directionally balanced graphs using translations only.
