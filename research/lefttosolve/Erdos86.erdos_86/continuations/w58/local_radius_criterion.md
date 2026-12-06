# Why fixed-radius degree tests cannot certify the half-density conjecture

Write \(p_n=\operatorname{ex}(Q_n,C_4)/(n2^{n-1})\). Uniform face restriction makes \((p_n)\) nonincreasing; let \(p_*=\lim_n p_n\). Below all subgraphs are spanning and square-free, and all degrees refer to the full subgraph, not to the edges induced by the ball.

For every positive integer \(r\) and every \(N\ge1296r^3\), there is a graph on \(Q_N\) with
$$
 d(y)/N \ \ge\ 1/2+1/(36r)
 \qquad\text{at every } y \text{ within Hamming distance } r \text{ of a specified root.}
$$
For each fixed \(r\), the limiting lower bound improves to \(1/2+1/(18r)\). Thus a universal pointwise test involving a nonnegative normalized average of degrees in a *fixed* ball cannot prove \(p_*=1/2\). The locality matters: the constructed graph can have very low density on the whole cube.

## Replicate the old graph using stars

Partition \(N\) coordinate labels into \(k\) blocks of sizes \(b=\lfloor N/k\rfloor\) or \(b+1\), where \(N\ge k\). Send a vertex to the \(k\)-bit vector of block parities. For an old square-free graph \(H\) on \(Q_k\), retain an edge in block \(i\) precisely if the projected \(i\)-edge is retained in \(H\) and the two bit strings in the \(i\)-th block form an edge of the star centered at the all-zero string. A square on two labels in one block cannot survive, since the star is acyclic. A square on labels in distinct blocks projects to a genuine square and hence cannot survive either. This proves square-freeness of the whole lifted graph.

At a vertex of weight at most \(r\), at most \(r\) blocks are nonzero and its parity image has weight at most \(r\). Every retained old direction among the zero blocks contributes all of that block's edges. If a radius-\(r\) ball in \(H\) has minimum degree \(d\), the new ball has minimum degree at least \(b(d-r)\). In particular the normalized optimum among such balls has a limit \(\rho_r\) as \(N\to\infty\): cloning each finite optimizer gives \(\liminf_N a_{N,r}/N\ge(a_{k,r}-r)/k\) for each \(k\); now let \(k\) run along a subsequence attaining the upper limit. Translation permits any prescribed root.

## A seed with enough degree to pay for the nonzero blocks

For \(t=2^j,\ j\ge1\), set \(k=t^2\). There is a square-free regular graph on \(Q_k\) of degree \((k+t)/2\). The classical power-of-four cube construction is attributed to Brass, Harborth and Nienborg; see [Conlon, *An extremal theorem in the hypercube*, p. 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r111/pdf/). We include the regular-signing proof needed here, without a priority claim.

Give retained edges sign \(+1\) and other edges sign \(-1\). In \(Q_4\), the axis-major mask `e7dbe77e` has three retained edges at each vertex and an odd number of retained edges in each square; both finite facts are replayed below. Given two signings of this kind on \(Q_a,Q_b\), replace each of the \(a\) axes by a \(b\)-coordinate block. Multiply the outer sign in direction \(i\) at the parity image by the inner sign in direction \(j\) inside block \(i\). Within a block, the outer sign is constant over the square (an edge sign ignores its own bit), so the product of all four edge signs remains \(-1\). Across blocks, each inner factor occurs twice, leaving just the outer square's product \(-1\). If both signed row sums are constant, the signed row sum of the product is their product. Tensoring the \(Q_4\) example therefore gives signed degree \(t=\sqrt k\), as claimed.

Choose the least power of two \(t\ge3r\), so \(3r\le t<6r\). The product \((t-3r)(t-6r)\le0\) is exactly
$$
 \frac{(k+t)/2-r}{k} \ge \frac12+\frac1{18r}.
$$
Use this regular seed in the star construction. Rounding the block sizes loses less than \(k<36r^2\) degrees from the unrounded bound. If \(N\ge1296r^3\) this loss is less than \(N/(36r)\), proving the uniform finite result. This argument gives local positive excess even for radii tending to infinity with \(r=o(N^{1/3})\); the guaranteed excess then tends to zero.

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

In particular \(A_{N,r(N)}\to p_*\) for **every** \(r(N)\to\infty\) with \(r(N)<N\), even if the radius tends to infinity arbitrarily slowly. The same squeeze applies if the binomial layer weights are optimized among all nonnegative probability distributions, independently for each \(N,r\): each such test still dominates \(p_N\) after averaging the center, and the explicit binomial test gives the common upper bound. Consequently the half-density conjecture is equivalent to a \(1/2+o(1)\) upper bound for this rooted local average at one growing radius. For a fixed \(r\), the star construction shows that even the optimized tests have limiting superior at least \(1/2+1/(18r)\). This excludes any fixed-radius proof of this particular form, not proofs that use other face statistics, signed coefficients, or relations between different roots.
