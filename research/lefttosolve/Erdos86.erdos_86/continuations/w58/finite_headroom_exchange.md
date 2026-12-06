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
