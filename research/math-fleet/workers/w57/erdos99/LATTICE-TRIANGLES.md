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

### Sharper threshold and multiple grains

The same inequalities give an explicit threshold of **283** for the all-lattice implication. One has κ<907/1000, using π<3.1416 and √3>1.732. If D≤17.63, the completion bound gives n≤(2/3)(907/1000)(21.63)²<283. If D≥17.63, then D²−16D−32 is increasing and is at least −3.2631, so
$$
 3+\kappa(D^2-16D-32)\ \ge\ 3-(907/1000)(3.2631)\ >\ 0 .
$$
This contradicts the conjunction $3n\le2\kappa(D+4)^2$ and $n\ge\kappa D^2+1$. The elementary cutoff 500 above avoids using a sharp bound for π.

The fraction estimate also applies to several exact crystalline regions in different orientations. Suppose their counted sites are all in A and the distance from every counted site in one region to every counted site in another is at least 3. Complete each group within its own oriented lattice. Completed sites are within 1 of their respective originals, so sites added in distinct regions stay at least 1 apart. The union of all completions is a single packing of diameter at most D+2. Thus the same inequality applies to the sum of the numbers of counted sites across all these regions, with no multiplier for the number of regions. In a triangle-free global minimizer, at least about a third of the sites must lie outside any such collection, up to a boundary error of order D.

### Prior work and a sharper face count

Hanchu Huang's December 2026 preprint gives a two-thirds bound on occupancy of any unit triangular lattice in a triangle-free minimizer and the full-lattice implication at n≥179. Huang's argument uses residue classes and Voronoi cells. The 283-site argument above provides an independent, weaker version of that finite cutoff. [Huang, Theorem 1.3 and section 5](https://hexagonmath.org/2612.00404v1)

A direct count of elementary faces gives a stronger finite estimate. Let X be the sites of A lying on a chosen isometric copy of the unit triangular lattice. Assume X contains no unit equilateral triangle. Every site in X is incident to six elementary closed triangular faces. Every such face contains at most two sites of X: the only lattice sites it contains are its three vertices, which form a unit triangle. At least 3|X| distinct faces therefore touch X. Their interiors are disjoint. Each face has area √3/4 and lies within distance 1 of any one of its vertices. The whole union has diameter at most D+2. The planar isodiametric inequality gives the improved estimate
$$
 3|X|\frac{\sqrt3}{4}\le\frac{\pi}{4}(D+2)^2,\qquad
 3|X|\le 2\kappa(D+2)^2 .
$$
This estimate holds for every finite lattice subset of diameter at most D without a unit triangle. For an optimizer, it implies $3|X|\le2(n-1)+8\kappa D+8\kappa$. It also applies to a collection of differently oriented lattice subsets whose original sites have mutual separation at least 3 across different subsets. Their touched-face unions stay at least 1 apart, and each still lies within distance 1 of A.

**Every lattice-supported global minimizer with n≥68 contains a unit triangle.** For an independent rational check, κ<907/1000 and one can split at D=8.55. If D≤8.55, the improved bound yields $n\le(2/3)(907/1000)(10.55)^2<68$. If D≥8.55, absence of a triangle would give $3n\le2\kappa(D+2)^2$, whereas global optimality gives $3n\ge3\kappa D^2+3$. The two inequalities are incompatible: $D^2-8D-8$ is increasing on this interval and its value at 8.55 is −3.2975, whence $3+\kappa(D^2-8D-8)\ge3-(907/1000)(3.2975)>0$. This cutoff still requires the stated lattice support; the subset inequality makes quantitative progress when arbitrary sites are also present.
