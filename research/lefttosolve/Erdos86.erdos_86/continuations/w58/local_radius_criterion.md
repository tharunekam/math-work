# Why fixed-radius degree tests cannot certify the half-density conjecture

Write \(p_n=\operatorname{ex}(Q_n,C_4)/(n2^{n-1})\). Uniform face restriction makes \((p_n)\) nonincreasing; let \(p_*=\lim_n p_n\). Below all subgraphs are spanning and square-free, and all degrees refer to the full subgraph, not to the edges induced by the ball.

For every positive integer \(r\) and every \(N\ge162r^3\), there is a graph on \(Q_N\) with
$$
 d(y)/N \ \ge\ 1/2+1/(18r)
 \qquad\text{at every } y \text{ within Hamming distance } r \text{ of a specified root.}
$$
For each fixed \(r\), the limiting lower bound improves to \(1/2+1/(9r)\). Thus a universal pointwise test involving a nonnegative normalized average of degrees in a *fixed* ball cannot prove \(p_*=1/2\). The locality matters: the constructed graph can have very low density on the whole cube.

## Replicate the old graph with balanced inner cubes

For a block of \(s\ge1\) labels, retain all edges from its origin. Choose a tournament on the \(s\) labels with every outdegree at least \(\lfloor(s-1)/2\rfloor\); for odd \(s\) orient cyclically by half the nonzero residues, and for even \(s\) delete one vertex from a regular tournament on \(s+1\) labels. Retain the edge from singleton \(i\) to pair \(ij\) just when \(i\to j\), and no higher edges. Every root square is broken by the tournament orientation and every higher square has a missing top edge. This block graph has degree \(s\) at weight zero and at least \(s/2\) at weight one. At every weight \(w\), its degree is therefore at least \(b(1-w/2)\) for any integer \(1\le b\le s\); at weights at least two the right side is nonpositive.

Partition \(N\) coordinate labels into \(k\) blocks of sizes \(b=\lfloor N/k\rfloor\) or \(b+1\), where \(N\ge k\). Send a vertex to the \(k\)-bit vector of block parities. For an old square-free graph \(H\) on \(Q_k\), retain an edge in block \(i\) precisely if the projected \(i\)-edge is retained in \(H\) and the edge in the block's own coordinates belongs to its balanced inner graph. A square within one block cannot survive because the inner graph is square-free. A square between two blocks projects to a genuine square in the outer cube and cannot survive either.

Suppose the radius-\(r\) ball around the old origin has minimum degree \(d\). At a new vertex in that ball the parity image still has weight at most \(r\). Sum the block lower bounds over all retained old directions at the image: their initial contribution is at least \(bd\) and their total block weight is at most \(r\). The new ball has minimum degree at least \(b(d-r/2)\). In particular the normalized optimum among such balls has a limit \(\rho_r\) as \(N\to\infty\): cloning each finite optimizer gives \(\liminf_N a_{N,r}/N\ge(a_{k,r}-r/2)/k\) for each \(k\); now let \(k\) run along a subsequence attaining the upper limit. Translation permits any prescribed root.

## A seed with enough degree to pay for the nonzero blocks

For \(t=2^j,\ j\ge1\), set \(k=t^2\). There is a square-free regular graph on \(Q_k\) of degree \((k+t)/2\). The classical power-of-four cube construction is attributed to Brass, Harborth and Nienborg; see [Conlon, *An extremal theorem in the hypercube*, p. 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r111/pdf/). We include the regular-signing proof needed here, without a priority claim.

Give retained edges sign \(+1\) and other edges sign \(-1\). In \(Q_4\), the axis-major mask `e7dbe77e` has three retained edges at each vertex and an odd number of retained edges in each square; both finite facts are replayed below. Given two signings of this kind on \(Q_a,Q_b\), replace each of the \(a\) axes by a \(b\)-coordinate block. Multiply the outer sign in direction \(i\) at the parity image by the inner sign in direction \(j\) inside block \(i\). Within a block, the outer sign is constant over the square (an edge sign ignores its own bit), so the product of all four edge signs remains \(-1\). Across blocks, each inner factor occurs twice, leaving just the outer square's product \(-1\). If both signed row sums are constant, the signed row sum of the product is their product. Tensoring the \(Q_4\) example therefore gives signed degree \(t=\sqrt k\), as claimed.

Choose the least power of two \(t\ge3r/2\), so \(3r/2\le t<3r\). The product \((2t-3r)(t-3r)\le0\) is exactly
$$
 \frac{(k+t)/2-r/2}{k} \ge \frac12+\frac1{9r}.
$$
Use this regular seed in the block construction. Rounding down to the smallest block size loses less than \(k<9r^2\) degrees from the unrounded bound. If \(N\ge162r^3\) this loss is less than \(N/(18r)\), proving the uniform finite result. This gives local positive excess even for \(r=o(N^{1/3})\), with the guaranteed excess tending to zero when \(r\to\infty\).

## An exact complementary identity with a growing radius

For \(1\le r<N\), choose \(r\) free axes uniformly through a prescribed root \(x\), then choose a uniform vertex \(Y\) of that rooted face. Its distance from \(x\) has distribution \(\operatorname{Bin}(r,1/2)\); given its distance it is uniform on that sphere. Let \(A_{N,r}\) be the maximum over \(H,x\) of \(\mathbb E[d_H(Y)/N]\). Then
$$
 p_N\ \le\ A_{N,r}\ \le\ (1-r/N)p_{r+1}+(r/N)p_r.
$$
For the lower bound use any maximizing global graph and average the root itself uniformly. The realized \(Y\) is uniform on \(Q_N\). For the upper bound, after choosing \(Y\), choose an independent uniform host direction. With probability \(r/N\) it lies inside the sampled face; its edge from \(Y\) is then uniform in that face. Otherwise adjoining this direction produces a uniform rooted \((r+1)\)-face with a uniform distinguished direction. The root-side endpoint is uniform in the other \(r\) bits, so this also samples a uniform edge of the enlarged face. The conditional expected edge densities give the two terms above.

In exact integer form, with \(F_S(x)\) the rooted face on axes \(S\), the same calculation is
$$
\sum_{|S|=r}\sum_{y\in F_S(x)}d_H(y)
 =2\sum_{|S|=r}|E(H[F_S(x)])|
   +\sum_{|U|=r+1}|E(H[F_U(x)])|.
$$
For an edge in the last sum its axis tells which axis to remove from \(U\), and its endpoint on the root side of that axis is counted once. The integer replay checks this equality with no square-free assumption in the counting argument.

In particular \(A_{N,r(N)}\to p_*\) for **every** \(r(N)\to\infty\) with \(r(N)<N\), even if the radius tends to infinity arbitrarily slowly. The same squeeze applies if the binomial layer weights are optimized among all nonnegative probability distributions, independently for each \(N,r\): each such test still dominates \(p_N\) after averaging the center, and the explicit binomial test gives the common upper bound. Consequently the half-density conjecture is equivalent to a \(1/2+o(1)\) upper bound for this rooted local average at one growing radius. For a fixed \(r\), the balanced block construction shows that even the optimized tests have limiting inferior at least \(1/2+1/(9r)\). This excludes any fixed-radius proof of this particular form, not proofs that use other face statistics, signed coefficients, or relations between different roots.
