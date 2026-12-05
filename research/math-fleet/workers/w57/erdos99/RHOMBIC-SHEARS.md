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

These are necessary conditions for the proposed examples. A rational shear in the shrinking range may have two diameter chords with opposite products. An irrational shear can have an axial diameter and a plateau. Neither case gives a globally optimal example, and the resulting arithmetic restrictions alone exclude neither as a class. The arguments also depend on a single rhombic lattice and do not imply the unrestricted Erdős statement.

[Lean-checked rhombic contact classification](lean/W57Rhombic.lean) [Lean-checked cardinality–diameter bound](lean/W57LatticeMean.lean)
