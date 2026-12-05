# Varying the angle of a rhombic lattice

This calculation treats a triangle-free family outside the unit triangular lattice. Write p(i,j)=i u+j v, where the two basis vectors have length 1 and u·v=a with 0<a<1/2. Every nonzero lattice difference has length at least 1, and the only unit differences are ±u and ±v. For a finite configuration A with fixed integer labels in this lattice, its squared diameter as a function of the varying parameter t is exactly
$$
 F(t)=\max_{(i,j)\in A-A}(i^2+j^2+2tij),\qquad 0<t<\tfrac12.
$$
Here A−A denotes differences of the original integer labels. Retaining those labels and varying t preserves minimum distance exactly 1 if it was attained in A. Hence a true diameter minimizer at parameter a is also a local minimum of this convex piecewise-linear F.

* If all maximizing label differences have ij>0, slightly decreasing t strictly decreases the diameter. If they all have ij<0, slightly increasing t does so. Finitely many nonmaximizers have a strict gap at a, so these tests rigorously exclude global optimality.
* If two maximizing differences have different products, their equality makes $a$ rational with reduced denominator at most $2|ij-i'j'|$. If a maximizing difference has product zero, D is an integer. If no maximizing difference has product zero, local optimality forces maximizing products of both signs. Consequently **the squared diameter of any such global minimizer is rational**. At an irrational a its diameter is an integer and **all** diameter chords are along the two generating lines. In fact F is constant on a neighborhood in that case: all maximizing slopes vanish and there are finitely many other affine branches.
* For a noncollinear configuration in the last case, nearby parameter values give infinitely many noncongruent equal-diameter configurations. Some realized label difference has nonzero product; otherwise the labels would all lie on one coordinate axis line. There are finitely many differences. After further shrinking the parameter interval, the value of a selected nonconstant affine branch has fixed position in the sorted list of squared distances (identical branches may be grouped). This list is a congruence invariant. The unit graph remains unchanged and triangle-free throughout that interval.

There is also a scale constraint on the rational-slope case. Write s=√(1−a²), s₀=√3/2 and κ=π/(2√3). The centered fundamental parallelogram of the rhombic lattice has area s and fits inside the unit disk about its center. The union of the cells centered on A has area |A|s and diameter at most D+2. Planar isodiametry gives $|A|s\le\pi(D+2)^2/4$. For an actual global minimizer $|A|\ge\kappa D^2+1$. Thus
$$
 s/s_0\le(1+2/D)^2,\qquad
 \tfrac12-a\le 4(s-s_0)\le8\sqrt3(1/D+1/D^2).
$$
The first bound uses κs₀=π/4. The second uses $(s-s_0)(s+s_0)=(1/2-a)(1/2+a)$ and $s+s_0\le2$. If $a=p/q$ in lowest terms then $q\ge D^2/(16\sqrt3(D+1))$. In the two-different-maximizing-products case, $q\le 16D^2/3$: taking perpendicular projections onto either generating direction's normal gives $|i|,|j|\le D/s\le2D/\sqrt3$ for any diameter difference.

The affine tests permit opposite maximizing slopes at a rational shear and an axial plateau at an irrational shear. The following nonaffine motion removes the plateaus and, for large diameter, all cases with only two contact directions.

[Lean-checked rhombic contact classification](lean/W57Rhombic.lean) [Lean-checked cardinality–diameter bound](lean/W57LatticeMean.lean)

## Bending the generating chains

For a finite set with coordinates p(i,j), replace the embedding by $p'(i,j)=U_i+V_j$. Choose the consecutive steps of each chain to have length exactly 1. This preserves **all** the original unit contacts whenever their only directions are the two coordinate axes. A sufficiently small deformation preserves the strict inequalities for all original noncontacts and all original nondiameter pairs. In particular, for an axial-only diameter of integer length k≥2, alternating the two small angles +ε and −ε along each chain shortens every such chord strictly: the chord is now the sum of k unit vectors that do not all point in the same direction. This excludes every irrational shear with D>1 from being optimal.

Here is the bound that removes the rational-shear case as well for large D. Let E denote all diameter endpoints in the lattice set, and h=|E|. Mark their integer coordinate levels on both chains. Fix λ<1 close to 1. On each gap of k≥2 unit steps between consecutive marked levels bend two of the steps by opposite angles, leaving the other k−2 steps straight. Choosing $\cos\alpha=1-k(1-\lambda)/2$ makes the net vector exactly λk times that axis's generating vector. Leave each one-step gap straight. Complete the chains outside the range of their marked levels by straight unit steps. If an axis has just one marked level, its contribution to a diameter difference is zero, and that whole chain may stay straight.

For each old diameter vector w, the new displacement is
$$
 w'=\lambda w+(1-\lambda)e,\qquad \|e\|\le 2(h-1).
$$
The two coefficients of e count signed one-step gaps between the endpoint coordinates. There are at most h−1 such gaps per axis, and both generating vectors have length one. Thus if 2(h−1)<D **all** diameter chords shorten strictly. At λ→1 each p' converges to p, allowing the finitely many strict inequalities to be maintained.

### A uniform count of extreme endpoints

Suppose the two unit basis directions make an acute or right angle in [60°,90°]. The full generated lattice is 1-separated. For z=iu+jv this follows since the squared length is at least $i^2+j^2-|ij|$, an integer ≥1 whenever (i,j)≠(0,0). Every diameter endpoint is exposed in the convex hull, as in the unit-path argument. When h≥3, the oriented edges of the strictly convex polygon with vertices E are distinct lattice vectors: their directions are distinct as one goes round the polygon. There are at most 441 lattice vectors of length ≤10, since their disjoint open half-unit disks fit in the disk of radius 10.5. Longer edges each consume more than 10 units of perimeter. A convex planar body of diameter D has perimeter at most πD by the projection formula. Consequently
$$
 h\le 441+\pi D/10 .
$$
For D≥2400 this gives $2(h-1)<D$, using π<22/7. The case h=2 satisfies the same last inequality directly. This proof is uniform in the generators; a covolume deficit depending on the shear is unnecessary.

## Consequence for unrestricted global minimizers

**For D≥2400, the diameter-spanning contact component of every planar global minimizer uses at least three distinct unoriented unit-edge directions.** Other sites of the minimizer can have arbitrary coordinates and arbitrary unit-contact directions. For example the theorem applies for all n≥8,000,000, by the canonical inequality πn≤4(D+1)².

First apply the component translations from the [diameter path argument](DIAMETER-PATH.md). For a sufficiently small positive displacement the entire unit graph remains the same and all diameter pairs are internal to its unique diameter-spanning component B. In particular every distance from B to the other components is strictly between 1 and D. If B uses two directions in the angular range [60°,90°], choose any of its sites as origin. Since B is connected its sites have integer coordinates in the corresponding unit basis. The construction just given deforms B, preserves all its unit contacts, and strictly reduces every diameter chord in B. Take the deformation small enough to leave all other sites fixed and all the required strict inequalities intact. This gives a globally smaller diameter at the same cardinality.

For two directions with smaller acute angle, orient the two unit generators u and v toward their common bisector. No vertex of B can have two incoming neighbors or two outgoing neighbors: such neighbors in distinct directions would lie at distance $2\sin(\theta/2)<1$. The strictly increasing projection along every oriented edge prevents cycles. Hence the finite connected component is one monotone chain whose forward steps are u or v. Its only diameter chord joins its ends, since adjoining a forward step strictly increases the norm of any nonempty partial sum of forward steps. A small rotation of the suffix about any interior vertex can strictly reduce the end-to-end length: the prefix and suffix sum vectors are both nonzero, make an angle less than π, and their mutual angle can be increased. The one-direction case is the same straight-chain argument. D>1 ensures an interior vertex. Again, finite slack preserves all other constraints.

Three directions alone do not force an equilateral triangle: a connected ring of unit edges can have many directions with no three mutually unit-distant sites. What is still required in the general problem is a mechanism forcing three edges among the same three sites.

Archit Das's September 2026 preprint treats rigid counterexamples contained in a two-direction rhombic lattice and convex tilings by unit rhombi. The chain-bending calculation here applies to the single diameter-spanning component of an arbitrary optimizer and does not impose rigidity, a convex tiling, or lattice restrictions on the other sites. [Das, *Stress, rigidity and rhombic reductions for an Erdős minimum-diameter problem*](https://doi.org/10.5281/zenodo.22768362)
