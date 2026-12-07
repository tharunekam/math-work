# Equality for arbitrary real weights on Andrásfai hosts

Let \(A_d\) have \(3d-1\) vertices in cyclic order, with adjacency differences \(d,\ldots,2d-1\). For a probability weighting \(w\) of a finite graph, \(m(w)\) is the least **unordered** edge mass \(\sum_{ij\in E}s_i s_j\) of a half, where \(0\le s_i\le w_i\) and \(\sum_i s_i=1/2\).

**Theorem.** If the positive support of a finite simple weighted graph admits a homomorphism into any \(A_d\), then \(m(w)\le1/50\). Equality holds exactly for complete blow-ups of a five-cycle on the occupied vertices, with each of the five cyclic classes of weight \(1/5\). For a full positive weighting on \(A_d\) with \(d\ge3\) and least site mass \(\delta\), the quantitative estimate is
\[
        m(w)\le \frac{(2-3(d-2)\delta/5)^2}{200}<\frac1{50}.
\]
No minimum-degree condition is required.

## Full positive support

Write \(n=3d-1\), \(\alpha\) for the maximum mass of an independent set, \(g_i=\sum_{j\sim i} w_j\), and \(\rho=\sum_i w_i g_i=2\sum_{ij\in E}w_iw_j\). The finite common-seam interval inequality for arbitrary real Andrásfai capacities gives \(m(w)\le\rho^2/8\). Its proof assigns a site an interval of length \(w_i\). In mass coordinates, the forward distance \(a(x)\) to the first subsequent neighbour has mean \(b=(1-\rho)/2\). Starting at a minimum of the periodic primitive of \(a-b\) gives \(\int_u^{u+h}a(x)\,dx\ge bh\) for every \(h\). In an interval of length \(1/2\), the starting points contributing forward edges form a prefix, of length \(h\). Their total contribution is at most \((1/2-b)h-h^2/2\le\rho^2/8\). This counts each actual edge once. The detailed source specifies the choice of seam and the endpoint convention. [Original arbitrary-weight interval proof](https://github.com/tharunekam/math-work/blob/3538dc6e8614e04fee105dab4dde867d33c35842/research/math-fleet/workers/w113/notes/higher-vega/minimum-degree/Five-cycle-stability.md)

Every neighbourhood is independent, so \(g_i\le\alpha\). Since \(A_d\) is \(d\)-regular, \(\sum_i g_i=d\). Subtracting the nonnegative terms from \(\alpha\) gives
\[
 \rho=\alpha-\sum_i w_i(\alpha-g_i)
       \le\alpha-\delta((3d-1)\alpha-d).
\]
Set \(t=\alpha-2/5,\ D=(d-2)\delta/5,\ \lambda=1-(3d-1)\delta\), so \(0\le\lambda\le1\) and \(\rho\le2/5-D+\lambda t\). If \(t\le2D/5\), then \(\lambda t\le2D/5\), also when \(t<0\). Thus \(m(w)\le(2/5-3D/5)^2/8\). This is the displayed estimate.

In the remaining case \(t>2D/5\) one has \(\alpha>2/5\). If \(\alpha\ge1/2\), an independent half has zero energy. For \(2/5<\alpha<1/2\), Razborov's Theorem 3.6 gives
\[
 m(w)\le\frac{\alpha(1/2-\alpha)}2
       =\frac1{50}-\frac{3t}{20}-\frac{t^2}{2}
       <\frac1{50}-\frac{3D}{50}
       \le\frac{(2/5-3D/5)^2}{8}.
\]
The theorem applies to triangle-free graphs with independence mass at least \(3/8\). For rational capacities, replace each site by an independent fibre of the corresponding size, with even total population. A real weighting in this range is a limit of such rational weightings. Independent-set mass is continuous, and compactness of the feasible half vectors transfers the upper bound. Since \(0<D\le(d-2)/(5(3d-1))<1/15\), the quantitative upper bound is strictly below \(1/50\). [Razborov, *More about sparse halves in triangle-free graphs*, Theorem 3.6](https://people.cs.uchicago.edu/~razborov/files/halves.pdf)

## Empty sites and the equality case

For \(d\ge2\) rotate an omitted site of \(A_d\) to 0. Map its remaining sites \(1,\ldots,3d-2\) into \(A_{d-1}\) by
\[
                        f(i)=i-1-\lfloor i/d\rfloor.
\]
The values lie in \(0,\ldots,3d-5\). For an edge \(i<j\), put \(r=j-i\in[d,2d-1]\). The difference \(f(j)-f(i)\) is \(r\) minus one or two. At \(r=d\) that subtracted term is one. At \(r=2d-1\), one has \(1\le i\le d-1\), so the subtracted term is two. The intermediate values already lie in the required range after subtraction. Thus every image difference is in \([d-1,2d-3]\).

Push the physical capacities along their given homomorphism, reducing the index at each unused host colour. Pull a quotient half back by selecting the same fraction in every occupied fibre. The selected mass is preserved and the original unordered energy is at most the quotient energy. A full smallest host of index at least three gives the strict inequality above. Index one is bipartite. Index two is \(C_5\). The registered Vega13 equality theorem applies to all \(C_5\)-colourable graphs since the first five sites of Vega13 induce a five-cycle (in cyclic order \(0,2,4,1,3\)). In particular it covers arbitrary positive weights and missing edges between occupied fibres.

For completeness, if a complete cyclic quotient has five classes of weight \(1/5\), but the source is missing an edge between classes \(i\) and \(i+1\), take all of classes \(i\) and \(i+3\) and half of class \(i+1\). The cost is \(1/50\) minus half the positive total weight-products of its missing edges in that pair. Conversely, in a complete balanced five-class blow-up, minimizing over the five selected class masses reduces to an extreme half by two-coordinate concavity. Such a half uses two full classes and half a third; its minimum unordered cost is \(1/50\). [Original equality theorem and five-class argument](https://github.com/tharunekam/math-work/blob/c4ab6fac075b0885dd570397eb5a604dc8658514/research/math-fleet/workers/w113/release/all-weightings/Vega13-equality.md)

Bedenknecht, Mota, Reiher and Schacht proved the weak \(1/50\) result for graphs homomorphic to Andrásfai graphs. The strict positive-support estimate above uses the registered density inequality and the deficit in the weighted average of the neighbourhood masses. [Bedenknecht, Mota, Reiher and Schacht, Theorem 1.2](https://www.math.uni-hamburg.de/home/schacht/2019/Andrasfai.pdf)

## The two twelve-site Vega16 targets

Both masks 22526 and 24542 have twelve one-site deletions. Ten deletions per mask map to the exact labelled Vega13 in its original equality theorem. The four remaining graphs embed bijectively into proper spanning subgraphs of \(A_4\). Therefore **every weighting with at least one absent site on either target is sparse, with equality exactly on the balanced complete five-cycle blow-ups**. This includes the shared support of eleven sites \(1,2,3,4,6,7,8,9,10,12,14\), whose Vega13 colours in that order are \(4,9,0,1,2,3,10,5,6,8,12\).

| Original target | Deleted physical site giving an \(A_4\) map | Resulting mask |
|---|---|---|
| 22526 | 8, 10 | 22270, 21502 |
| 24542 | 10, 14 | 23518, 8158 |

`Rigid-eleven-site-maps.json` contains all 24 positive map witnesses. `verify_rigid_eleven_sites.mjs` independently reconstructs the two literal Vega graphs and the three finite target graphs, checks every forward edge, and compares the 28 edges transcribed from the original Vega13 equality theorem. It exhausts assignments into Vega13 and \(A_3\) for the four exceptional masks. The finite fold regression verifies 499,950 edge images at indices 2 through 100. The displayed floor-function proof establishes the result at every index. The two twelve-site all-positive interiors require separate arguments.
