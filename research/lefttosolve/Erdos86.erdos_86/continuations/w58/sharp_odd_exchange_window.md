# The sharp density window for exact odd-square exchanges

Fix \(0<\delta<1\). For all sufficiently large \(n\), any graph on the edges of \(Q_n\) with
\[
 |2p-1|\le (1-\delta)/\sqrt n
\]
has \(O_\delta(n^2)\) isometric copies that can be reassigned, edge by edge with exact integer multiplicities, into the same number of graphs odd on every square. The scalar degree bounds in *integer_odd_star_realization.md* hold throughout this enlarged window. In particular a bounded exponential moment of \(|D-np|/\sqrt n\) on either shore suffices for \(O_\delta(n\log(2n))\) copies. Individual children may have different directional counts. Every child is square-free and has vacancy zero.

The coefficient one in the signed density window is optimal: a covered square-free graph has signed mean at most \(1/\sqrt n\) in absolute value. On a four-edge face, writing \(a,b,c,d\) in cyclic order for its edge signs, the sum of the products at the four corners is \((a+c)(b+d)\le0\). Averaging over pairs gives \(\mathbb E(2D-n)^2\le n\); Jensen gives the stated upper bound for each child and its complement. Exact physical reassignment preserves the average density.

## An odd template with controlled degree at every vertex

Put \(r=\lfloor\sqrt{n-1}\rfloor,\ k=r^2+1\). Wang's near-square construction supplies an odd signing of \(Q_k\) with mean signed degree \(r\). If \(A=2D-k\), direct cancellation of the cross terms on odd squares gives \(\mathbb EA^2=k\). Thus \(\mathbb E(A-r)^2=1\). Since \(k\) and \(r\) have opposite parity, \(A\) equals either \(r-1\) or \(r+1\) at every vertex. This uses the exact near-square theorem and its first two moments. [Lujia Wang, *The frustration index of fully frustrated hypercubes*, Theorem 1.1](https://arxiv.org/abs/2611.14906)

Copy its signs unchanged across the \(n-k\) new coordinates. In each added axis use the parity of all bits preceding it, with the old bits ordered first. Every square involving an added coordinate has odd sign product: the higher-index row changes across the earlier axis and the earlier row ignores the higher index. Each added row has zero mean. The resulting signed mean degree is \(r=\sqrt n-O(1)\) and the signed degree at every vertex differs from \(r\) by at most \(1+n-k=O(\sqrt n)\). Write \(b_K=r/n\) for its global signed edge mean. Use its complement if the desired signed mean is negative.

## Exact packing

Take \(q\) divisible by four; sample the source in duplicated pairs of independent isometries as in the scalar sampling theorem. Choose a multiple of four \(j\) within four of \(q|2p-1|/b_K\), rounding down. Put \(L=q-j\). For sufficiently large \(n\), \(L\ge\delta q/2\). Sample \(j/2\) independent isometries of the signed template of the chosen sign, repeating each twice. These \(j\) slots are already odd graphs. The remaining \(L\) slots will correct the difference between their physical counts and those of the \(q\) sources.

At a physical odd vertex the unnormalized residual star mean divided by \(L\) has expectation \((q(2p-1)-j\,\operatorname{sgn}(2p-1)b_K)\mathbf1/L\), with norm \(O(1/L)\). The random coordinate permutations of the template have uniformly subgaussian transverse projections, conditional on the originating vertex, by the slice estimate in *integer_odd_star_realization.md*. Its scalar projection centered along \(\mathbf1/\sqrt n\) is uniformly bounded by the displayed degree bound. Consequently after division by \(q\) the centered template deviation has Euclidean norm at most \(c\delta\) on every odd star simultaneously with high probability whenever \(q\ge C_\delta n\). This statement permits \(j=0\) or \(j\ll q\): the tail for the sum of \(j/2\) samples at threshold \(c\delta q\) is bounded by \(2\exp(-c'\delta^2q^2/j)\) for any fixed unit projection. The union covers a constant-radius net and all odd vertices.

For the source samples the same transverse bound holds. The scalar estimate (A) in the preceding reference, or its bounded exponential moment specialization, controls the centered source deviation uniformly by \(c\delta\) after division by \(q\). Since \(q/L\le2/\delta\), the signed residual star divided by \(L\) lies in \(B_2/(2\sqrt3)\subset\frac12 Z_n\) at every tested vertex, on choosing \(c\) small enough. This also puts each residual physical count in the permitted interval. The counts are even and \(L\) is divisible by four. The interior integer theorem realizes all of them with \(L\) odd graphs once \(L\ge Cn\log(2n)\). This proves, for retained-degree variance \(v_D\) on a chosen shore, the sufficient bound
\[
 C_\delta\left(n\log(2n)+\frac{n^{3/2}}{\log(1+n^{3/2}/v_D)}\right),
\]
with the fraction omitted when \(v_D=0\). In particular the unconditional bound is \(O_\delta(n^2)\). The coordinated degree-averaging version follows by using the source ensemble in batches, while repeating single template isometries in pairs.

## Exponential obstruction at the exact endpoint

Let \(n=4^t,\ d=(n+\sqrt n)/2\). A covered output at this density must have degree \(d\) at every vertex by equality in the moment bound. If the average of several covered outputs is at this density, every output reaches it and is \(d\)-regular. Thus any permissible source ensemble must already have average physical degree exactly \(d\) at every vertex. This permits an exponential lower bound for arbitrary inputs even when their normalized edge distance to a covered extremizer is exponentially small.

Start with a regular odd-square graph of degree \(d\), as in *covered_square_prices.md*. At the zero vertex select a currently missing axis \(i\). Add that edge to \(e_i\), and delete a previously retained edge in a distinct axis \(j\) at \(e_i\). Require all the selected axes in the successive pairs to be distinct. After \(s\) pairs the zero vertex originally had \(n-d\) missing choices and at most \(2s\) used axes. At its chosen neighbor the base graph has \(d\) retained directions, and axis \(i\) was originally absent. Thus one can choose \(k\ge\lceil(n-d)/2\rceil\) pairs. The modifications involve \(2k\) physical edges. The total size is unchanged. The only degree deviations are \(+k\) at zero and \(-1\) at each of the \(k\) two-bit words \(e_i+e_j\) with disjoint supports.

In any successful \(q\)-tuple of isometries let \(C\) be the set of distinct images of zero. Every negative mark must lie in \(C\), since the sum of all degree deviations vanishes pointwise. For every \(x\in C\), choose one occurrence of that center. It has \(k\) witnesses in \(C\) whose nonempty difference supports with \(x\) are pairwise disjoint. Reveal coordinates in fixed order in the binary prefix tree of \(C\). Each witness gives a branching node on the path to \(x\) at its first differing coordinate. These \(k\) coordinates are distinct. Collapsing unary nodes leaves at least \(k\) branches on every root-to-leaf path. Hence \(|C|\ge 2^k\), and \(q\ge2^k\). This proves \(q\ge 2^{(n-\sqrt n)/4}\) on inputs differing from a genuine optimum by only \(O(n)\) edges. Modified inputs in this endpoint obstruction may contain full squares. The source graph in the positive packing theorem is arbitrary as well.

For the degree-flattening condition alone the lower bound on this particular perturbation is exact: translating by all sums of the \(k\) disjoint masks makes the center and each negative mark uniform on the same affine subspace. This observation does not produce a covered reassignment. If proximity to a covered optimum is dropped, take as the regular base all edges in a fixed set of \(d\) directions. Match every one of the \(n-d\) omitted directions to a distinct included direction. The same lower bound then has \(k=n-d\), giving \(2^{(n-\sqrt n)/2}\).

The independent finite replay constructs the modified \(Q_4\) and \(Q_{16}\) graphs, checks their exact degrees and every physical square, and checks the disjoint-support prefix bound on all nonempty subsets of \(Q_4\). It also tests the upper construction's integer residual and template mixture in small dimensions. The unrestricted limiting cofinal sparse-vacancy assertion remains open.

## One edge below the endpoint

The obstruction remains superpolynomial strictly inside the feasible density range. In the power-of-four construction delete another \(b\ge1\) retained edges, without adding any. Write \(N=2^n\) and keep the \(k\) disjoint pairs per center of the original perturbation. Suppose \(q\) isometries of the modified source admit covered outputs. On each covered child \(G\) the Gram bound \(\sum_x (2D_G(x)-n)^2\le nN\) implies
\[
 \sum_x(D_G(x)-d)^2\le \sqrt n\sum_x(d-D_G(x)).
\]
Summing over all children, the right side equals \(2qb\sqrt n\). Degrees are integers, so this also bounds the sum of the absolute deviations from \(d\).

Let \(\mu\) be the distribution of the positive center of a uniformly chosen source copy. Given a sampled center, choose an occurrence there uniformly, then choose one of its \(k\) two-bit negative marks uniformly. This defines a transition \(P\) on the centers, with transitions allowed to end outside their set \(C\). On vertices outside \(C\), extend the transition by any uniform collection of \(k\) disjoint two-bit masks. The extra \(b\) deletions per copy contribute a nonnegative endpoint-count vector of total \(2qb\). Before those extra deletions the summed physical degree deviation is exactly \(qk(\mu-\mu P)\). Therefore
\[
 \|\mu-\mu P\|_{\rm TV}\le b(\sqrt n+1)/k=:\alpha .
\]
Total variation contracts under every Markov transition. Thus \(\mu P^t(C)\ge1-t\alpha\).

For any initial law, target \(y\), and \(t\ge1\) with \(2t\le k\), the same walk satisfies
\[
 \Pr(X_t=y)\le 2^t(2t/k)^{t/2}.
\]
In fact such a path stays at Hamming distance at most \(2t\) from \(y\) at every time. A step missing all current discrepancies increases that distance by two. A step touching a discrepancy lowers it by at most two, so at least half the steps must touch a discrepancy. Conditional on a vertex of distance at most \(2t\), at most \(2t\) of the disjoint masks can do so, for each candidate collection individually and hence also for any mixture of collections. For any specified set of at least \(t/2\) times, success on those times while the process stays within distance \(2t\) has probability at most \((2t/k)^{t/2}\) by successive conditioning. Union over subsets of times proves the bound.

With \(t=\lfloor k/[2b(\sqrt n+1)]\rfloor\ge1\), the mass of \(C\) after \(t\) steps is at least \(1/2\). Therefore
\[
 q\ge |C|\ge \tfrac12\bigl(k/(8t)\bigr)^{t/2}.
\]
In particular, deleting just one more edge gives \(q\ge\exp(\Omega(\sqrt n\log n))\), although the input's density is strictly below the exact covered maximum. For \(b=o(\sqrt n)\) the bound is superpolynomial as well. These examples retain the arbitrary-input qualification of the preceding section. Their empirical directional and degree deviations are concentrated on exponentially few physical edges and vertices, respectively.

Exact covered exchanges of some finite size do exist here. The even translations and cyclic rotations of the axes act transitively on edges. Average the source over this group and average a rational mixture of the regular odd template and its complement over the same group, matching their common expected density to that of the source. Repeating finite ensembles to clear denominators makes their physical multiplicities equal on every edge. The lower bound concerns the number of copies required.
