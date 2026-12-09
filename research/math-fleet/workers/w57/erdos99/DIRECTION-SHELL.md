# Integer direction coefficients on one circle

Let $u_1,\ldots,u_m$ represent all unoriented unit-edge directions of a finite triangle-free minimum-diameter packing of $n\ge3$ points at unit separation. Its connected core $C$ has the original diameter $D$ and at least $D$ distinct unordered diameter chords. The $2k$ oriented vectors of its $k$ diameter chords are distinct, by strict convexity as in W57DisplacementCluster.card_vectors.

Suppose $1$ together with the $m(m-1)/2$ numbers $u_i\cdot u_j$, $i<j$, is linearly independent over the rationals. Every core diameter vector has an integer coefficient vector $a$ because a unit path connects its endpoints. Its squared length satisfies
$$
D^2=\sum_i a_i^2+2\sum_{i<j}a_i a_j(u_i\cdot u_j).
$$
Subtracting the expansions for any two diameter vectors and using independence proves that the coefficient-square sum $S$ and every off-diagonal product $a_i a_j$ are common to all coefficient vectors. Choose one coefficient vector for each displacement. Distinct displacements have distinct coefficient vectors.

If all off-diagonal products vanish, each coefficient vector is supported at a single index. Since $D>0$, its nonzero coefficient is $D$ or $-D$, and $D$ is an integer. Each unordered diameter chord has a different direction, and this direction is an original unit direction. Consequently $m\ge k\ge D$.

Otherwise fix $i,j$ for which the product is nonzero, and one solution $x$. For another solution $y$, we have $y_i\ne0$. Its value determines each $y_t$ for $t\ne i$ via the fixed products. Moreover
$$
y_i^2(S-y_i^2)=\sum_{t\ne i}(y_i y_t)^2=x_i^2(S-x_i^2).
$$
Hence $y_i^2\in\{x_i^2,S-x_i^2\}$, giving at most four possibilities for $y_i$. This bounds the number of oriented diameter vectors by four and yields $D\le2$. The argument permits repeated roots and zero coordinates. W57.DirectionShell.nonaxial_card_le_four gives the standalone finite coefficient bound.

For $D>2$, rational independence therefore forces an **integer diameter and at least $D$ distinct original unit directions**, each parallel to a different diameter chord of the connected core. In particular $D\le\max(2,m)$. The standard density bound gives $n\le\frac{\pi}{2\sqrt3}(\max(2,m)+2)^2$. For three independent directions this implies $n\le22$.

Consequently every triangle-free optimizer with $D>2$ and either nonintegral $D$ or fewer than $D$ unit directions satisfies an exact nontrivial rational linear relation among $1$ and the indexed pairwise directional cosines. The proof applies to every such original placement regardless of whether its integer direction group is discrete.
