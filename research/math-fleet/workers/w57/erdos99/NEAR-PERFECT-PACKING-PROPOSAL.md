# Almost every site can be covered by disjoint almost-unit triangles

This is a proposed mathematical argument. The local lattice reconstruction and covering estimates await Lean verification.

Let $A$ be a finite one-separated planar configuration of diameter $D\ge160$, with $n=|A|\ge\pi D^2/(2\sqrt3)$. Let $t_\delta(A)$ be the maximum number of pairwise vertex-disjoint triangles all of whose side lengths are in $[1,1+\delta]$. For $0<\delta\le1/20$, every integer $k\ge4$ such that $M=8k+12$ satisfies $16M^2\delta\le1/16$ gives the finite estimate
$$
 0\le 1-\frac{3t_\delta(A)}n
 \le \frac8k+\frac{9(4M+2\sqrt2 k+1)^2}{D\delta}. \tag{1}
$$
In particular, along every sequence with $D\to\infty$, $\delta\to0$ and $D\delta\to\infty$, the proportion of sites covered by a maximum disjoint family tends to one. The upper bound in (1) is $O((D\delta)^{-1/3}+\sqrt\delta)$ with universal constants. This applies to every global diameter minimizer along that sequence of tolerances. The argument below is a mathematical proof. Its local lattice reconstruction and grid covering have not been checked in Lean.

## Local degree

Give two sites an edge when their distance is at most $1+\delta$. The annulus estimate gives degree at most six. Call a site good if its degree is six. Write $b$ for the number of other sites and $e$ for the number of edges. Handshaking and the disk-overlap estimate give
$$
 b\le 6n-2e \le \frac{2n(2D+2/\sqrt3)}{D^2\Delta(\delta)}
 <\frac{9n}{D\delta},
 \qquad \Delta(\delta)\ge(12/25)\delta.
$$

At a good point, list the six edge directions cyclically. If $u,v$ are the respective unit directions of two edges, each of their neighbors is within $\delta$ of the radius-one direction endpoint. Hence $|u-v|\ge1-2\delta$. Every cyclic angular gap is at least $2\arcsin(1/2-\delta)\ge\pi/3-3\delta$. This last estimate follows because the derivative of arcsine is at most $2/\sqrt3$ on $[0,1/2]$. With any chosen edge as reference, the counterclockwise angle to the $j$th other edge differs from $j\pi/3$ by at most $15\delta$. Indeed the sum of its $j$ gaps is at least $j\pi/3-3j\delta$, and the complementary $6-j$ gaps give the upper bound $j\pi/3+3(6-j)\delta$.

## Reconstruction around a root

Fix a site $o$ such that all sites within $2M$ of it are good. Rotate a unit triangular lattice to make one of its six unit directions coincide with one chosen edge direction at $o$, and translate its origin to $o$. Write $e_1,e_2$ for its unit generators meeting at $60^\circ$. Its six primitive directions are $\pm e_1,\pm e_2,\pm(e_1-e_2)$.

Every lattice walk of at most $M$ unit steps beginning at $o$ has a lifted walk of actual edges. For the first step take the neighbor with the corresponding cyclic index relative to the chosen edge. At a later step, use the incoming edge, read backward, as the reference. Take the outgoing neighbor with the cyclic index dictated by the lattice turn, allowing the reverse edge for a backtracking step. All visited sites stay within $(1+\delta)M<2M$ of $o$. The angular error in step $j$ is at most $15j\delta$, by induction and the preceding cyclic-angle bound. For any unit vectors, chord distance is at most their angular separation. Since the length error in one step is at most $\delta$, the displacement error accumulated in a walk of length $m\ge1$ is at most
$$
  \sum_{j=1}^m(\delta+15j\delta)\le16m^2\delta.
$$

Put $\varepsilon=16M^2\delta\le1/16$. All lifted walks ending at a given lattice vertex $z$ of word distance at most $M$ terminate within $\varepsilon$ of $z$. They terminate at the same site, since distinct sites are separated by at least one and $2\varepsilon<1$. Denote that site by $P_z$. Distinct $z$ have distinct $P_z$ because distinct lattice points are also at least one apart. If $z,z'$ are adjacent and the word distance of $z$ is at most $M-1$, appending that last step proves that $P_zP_{z'}$ is an actual graph edge. In particular the local transfer incurs no increase in the prescribed edge tolerance.

Every site $x$ in the same axis-parallel square of side $k$ as $o$ equals some $P_z$ for a lattice point of word distance at most $M-3$. To see this, round both of the coordinates of $x-o$ in the possibly rotated $(e_1,e_2)$ basis to their nearest integers. The resulting $z$ satisfies $|x-z|\le\sqrt3/2$, since the squared norm of $u e_1+v e_2$ is $u^2+uv+v^2$ for $|u|,|v|\le1/2$. Each lattice coordinate of $z-o$ has magnitude at most $(2/\sqrt3)|z-o|$, so its word distance is at most $(4/\sqrt3)(\sqrt2 k+1)<M-3$. Finally $|P_z-x|\le\varepsilon+\sqrt3/2<1$, forcing equality.

## Disjoint cover

The unit triangular lattice admits a partition into elementary triples. Take all translates of $\{0,e_1,e_2\}$ by the kernel of
$$
  i e_1+j e_2\longmapsto i+2j\pmod 3 .
$$
The three representatives have distinct residues, so the translates partition all vertices. In the neighborhood reconstructed above, the two other vertices of the triple containing $z$ are each at graph distance one from $z$ and have word distance at most $M-2$. The three corresponding actual sites therefore form an actual triangle at tolerance $\delta$. The assignments for different lattice triples are disjoint by injectivity.

Translate the square grid of side $k$ uniformly modulo one grid square. A fixed site has probability at most $8/k$ of lying within distance two of any grid line, by a union bound over the two coordinates. Fix a translation with at most $8n/k$ such boundary sites. Ignore every occupied grid square having at least one site within $2M$ of a bad site. Each site in an ignored square is within $2M+\sqrt2 k$ of a bad site. A unit-separated set has at most $(2R+1)^2$ sites in any radius-$R$ disk, by packing disjoint open radius-$1/2$ disks in the concentric radius-$(R+1/2)$ disk. Thus at most $(4M+2\sqrt2 k+1)^2 b$ sites are in the ignored squares.

In each remaining occupied square choose any site as the root. For every site more than two from all its grid lines, take its transferred elementary triple. Both companion vertices lie in that square because their distances from the site are at most $1+\delta<2$. Take each resulting triple once. Within the square the family is disjoint by the lattice partition, and families in separate squares are disjoint by containment. Every uncovered site either belongs to an ignored square or is in the grid boundary layer. This proves (1).

For the stated rate choose the integer part of $\min((D\delta)^{1/3},1/(200\sqrt\delta))$. This tends to infinity under the hypotheses, so eventually it is at least four. There $M\le11k$ implies $16M^2\delta\le16\cdot121/200^2<1/16$. The first term of (1) is $O((D\delta)^{-1/3}+\sqrt\delta)$, and $k\le (D\delta)^{1/3}$ bounds the second by $O((D\delta)^{-1/3})$. The conclusion concerns triangles at positive tolerance; it does not force an exactly unit triangle.
