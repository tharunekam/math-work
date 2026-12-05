# An exact-triangle conclusion for optimizers supported on a triangular lattice

Let A be a planar diameter minimizer among n-point sets of attained minimum distance 1, and let D denote its diameter. Put κ=π/(2√3). Fix one translated and rotated unit triangular lattice L. If A has no equilateral triangle of side 1, the number m of its points on L obeys
$$
 m\ \le\ \tfrac23\kappa(D+4)^2
 \ \le\ \tfrac23(n-1)+\tfrac{16}{3}\kappa D+\tfrac{32}{3}\kappa .
$$
In particular, for n≥500, if every point lies on a single such lattice then A contains an **exact** equilateral triangle of side 1. More generally a family of triangle-free global minimizers can put at most a fraction 2/3+O(n^{-1/2}) on any one unit triangular lattice.

**Why the factor two thirds appears.** Write b(i,j)=i u+j v in a unit triangular basis, so |u|=|v|=|u−v|=1. Classify integer indices by i+2j modulo 3. For every base index of residue zero take its three vertices b, b+u, b+v. These elementary triangles partition the entire lattice: a vertex of residue one has the unique base obtained by subtracting u, and residue two has the unique base obtained by subtracting v. Rigid motions preserve this partition and all its distances.

Complete every group touched by A∩L to its three vertices. If there are g touched groups, the completion has exactly 3g sites and is 1-separated. Triangle-freeness gives m≤2g. Every completed site is within distance 1 of some original site, so the completed set has diameter at most D+2. The established finite packing bound for any 1-separated set of diameter d is κ(d+2)². Hence m≤(2/3)κ(D+4)². The second inequality uses the existing minimizing-diameter bound κD²≤n−1. The same argument counts disjoint triangles: if there are t fully occupied groups, m≤2g+t, so at least m−(2/3)κ(D+4)² of the partition's disjoint triangles are present.

For the explicit threshold, the canonical disk-area lower bound πn≤4(D+1)² gives D>18 when n≥500, using π>3. For D≥18 the quadratic inequality 3D²>2(D+4)² holds. Indeed, its difference is (D−18)(D+2)+4. If m=n and the packing were triangle-free, its upper bound would give n<κD², contradicting n≥κD²+1. The threshold serves the stated implication, without any optimality claim for 500.

These estimates do not assume that all points have lattice coordinates unless m=n is explicitly used. The original problem also includes configurations whose points lie off every fixed triangular lattice. Small perturbations of a triangular lattice illustrate why extending an exact lattice-membership argument to those configurations needs an additional rigidity result. [Packing bound](https://github.com/factory-ahmet-demirbas/erdos99-reduction/blob/6ac62e9246e8433fd5cec887b956282201c992be/SRC/Reduction/DensityBound.lean) [Prior diameter estimate](https://github.com/factory-ahmet-demirbas/erdos99-reduction/blob/6ac62e9246e8433fd5cec887b956282201c992be/writeup/erdos99.md)
