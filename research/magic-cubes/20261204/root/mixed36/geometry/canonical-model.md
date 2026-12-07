# The projective fourfold of additive cube grids is of general type

Work over the complex numbers. In projective eight-space let $X$ be cut out by the four independent additive rectangle equations on the cubes of the nine coordinates. It is four-dimensional. The coordinatewise cubing map is finite and flat, and the additive locus downstairs is a projective four-plane. The nine distinct coordinate hyperplanes restrict to distinct hyperplanes in this plane. The eight ratios of linear coordinates to a fixed ninth coordinate are independent modulo cubes, by their valuations along the eight corresponding hyperplanes. The resulting Kummer extension is a field of degree $3^8$, so the inverse image is irreducible and generically reduced. As a complete intersection it is Cohen–Macaulay and hence reduced. Its dualizing sheaf is $\mathcal O_X(3)$ by adjunction.

## Local models

For a point of $X$, let the graph of zero coordinates be the corresponding subset of edges of $K_{3,3}$. In terms of the additive vertex potentials, zero coordinates are exactly the edges whose endpoint potentials coincide. Each connected component of this graph is therefore complete bipartite. At nonzero coordinates cubing is étale. Locally one can solve the linear cycle constraints involving nonzero cube values, then recover their roots étale locally. The remaining equations are exactly the cycle relations in the cubes on the zero graph, with the remaining parameters smooth. More explicitly, on the additive plane the projection to the zero-edge coordinates has image the additive space of that subgraph: any compatible vertex potentials on the subgraph extend to the six vertices. A nonzero coordinate can be used to choose an affine chart at the point. This yields the following list.

- A forest has no cycle equation and the point is smooth.
- A $K_{2,2}$, possibly with an extra disjoint edge, has one cubic equation on four coordinates. The germ is a smooth one-dimensional factor times the affine cone over the smooth diagonal cubic surface.
- A $K_{2,3}$ or $K_{3,2}$ is the entire set of edges outside one row or column. Three nonzero entries on that row or column have the same cube, giving $6\cdot3^2=54$ projective points. At each the germ is the affine cone on the two independent strip cubics in projective five-space.
- The full graph is excluded in projective space. This exhausts the proper cycle-containing closed subgraphs. In particular the singularities have codimension at least two and $X$ is normal.

The projective base of the last cone is the threefold of additive $2\times3$ cube strips. The same argument by zero-edge subgraphs shows that its only singularities are nine points, corresponding to the three choices of two zero columns and the three phase ratios for the nonzero column. At each, the germ is the affine cone over the smooth cubic surface in projective three-space.

## Resolution and canonical sections

Blow up the 54 vertices. The blowup of the homogeneous strip cone is the total space of the tautological line bundle on its projective base. Its singular locus is the disjoint union of the line fibers over the nine singular base points. Together with the ordinary $K_{2,2}$ strata away from the vertices these give smooth curve centres. Locally each singularity is a smooth curve times the vertex of the cubic-surface cone; blowing up the curve resolves it. The curve centres meet the first exceptional divisors transversely and have generic points outside them.

At a strip-cone vertex, ambient dimension six and the two cubic multiplicities give discrepancy $6-1-3-3=-1$. In the transverse four-dimensional ambient space to the curve centres the cubic multiplicity gives discrepancy $4-1-3=0$. The second blowups add no multiplicity to the pullbacks of the first exceptional divisors. Thus the canonical bundle on the resolution has class $3H-\sum E_i$, with the sum over the 54 vertex divisors and $H$ the pulled-back hyperplane class.

The quadric monomial $x_{11}x_{22}$ vanishes at each of the 54 points, since the two coordinates are in different rows and different columns. Multiplying by each of the nine projective coordinates gives regular canonical sections. Their ratios recover the projective coordinates on the dense open where the monomial is nonzero. The canonical map is consequently birational and the smooth projective model has Kodaira dimension four.

Kobayashi–Ochiai finiteness for dominant meromorphic maps to a fixed general-type target now implies that the dominant rational self-maps form a finite group: powers of any one repeat and dominance permits cancellation, so some power is the identity. A dominant rational map from a fixed product $Z\times\mathbf P^1$ cannot vary with the second coordinate, since precomposing with automorphisms of that factor would give infinitely many dominant maps. These conclusions constrain methods that would sweep out the fourfold. They allow individual rational points and isolated curves. [Kobayashi and Ochiai, Invent. Math. 31 (1975), 7–16](https://doi.org/10.1007/BF01389863).

This is an independently reviewed argument in algebraic geometry. It is not a Lean proof of the existence or nonexistence of the requested square.

## Canonical model and volume

In fact the 18 quadrics $x_{ij}x_{kl}$ for unordered disjoint edge pairs generate $\mathcal I_S(2)$, where $S$ is the reduced set of the 54 vertices. If none of these monomials is nonzero, all support edges pairwise intersect and hence lie in one bipartite star; on $X$ these are exactly the 54 points. At each such point all six zero coordinates generate the local maximal ideal. Each of those coordinates occurs in one of the quadrics multiplied by a unit from the surviving star. They give the full ideal there.

It follows that the first blowup $Y$ is the graph of the quadric map. Its embedding into $X\times\mathbf P^{17}$ restricts $\mathcal O(1,1)$ to $3H-\sum E_i=K_Y$, so this divisor is very ample. The second-stage resolution is crepant, giving canonical singularities on $Y$. The remaining strata can be counted explicitly: nine choices of zero block and nine choices of the two phase ratios give 81 smooth Fermat cubic curves. Six vertices lie on each, and nine branches pass through each vertex before blowing it up. On the first exceptional divisor $H$ is trivial, and $E_i^4=-9$ since its projective base is a cubic-cubic intersection. Hence the canonical volume is

$$K_Y^4=3^4\cdot81-54\cdot9=6075.$$

This computation concerns the ambient projective variety and places no height bound on individual rational points.
