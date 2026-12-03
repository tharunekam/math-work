# Independent audit of the proposed counterexample to MO 238755

Fix a globally smooth real function q that agrees with minus square root on the interval (1/16,1/4). Its compact support inside the positive half-line permits this choice without a square-root singularity at zero. Write φ(z)=z+q(z²) and a(z)=−φ″(z)/2. The compact support is needed only in choosing a smooth profile; the positive definiteness calculation below works for every real value of a.

Let the metric g have rows (1,−a,0), (−a,1+a²,0), (0,0,1). For all vectors v the quadratic form equals (v₁−av₂)²+v₂²+v₃². It is strictly positive for nonzero v. Its determinant is 1. Direct multiplication shows g⁻¹ has rows (1+a²,a,0), (a,1,0), (0,0,1), so the conductivity σ=√det(g)g⁻¹ is exactly this inverse everywhere.

The proposed map w is (x,y,xy+φ(z)). For its first component the flux σ∇x is (1+a²,a,0), whose divergence vanishes since a depends only on z. For its second component the flux is (a,1,0), also divergence-free. The third flux is ((1+a²)y+ax, ay+x, φ′). Its divergence equals a+a+φ″=0. All identities hold on the whole ambient space and hence meet the open-ball equation in the registered theorem.

The candidate boundary immersion is f=(x,y,xy+z+q(1−x²−y²)). This is a smooth global shear with inverse (X,Y,Z) ↦ (X,Y,Z−XY−q(1−X²−Y²)); its derivative determinant equals 1 throughout the closed ball. On the unit sphere 1−x²−y²=z², so f=w pointwise. Standard uniqueness of the scalar Dirichlet problem for the smooth uniformly elliptic metric on the compact ball identifies this explicitly harmonic w with the source's harmonic extension. The frozen Lean theorem directly quantifies over any w satisfying the PDE and boundary conditions.

The derivative determinant of w is φ′(z). For 1/4<z<1/2, √(z²)=z, so φ vanishes identically there. The open ball of radius 1/16 centered at (0,0,3/8) lies inside the unit ball and this slab. It has positive Lebesgue measure, which refutes the exact null-set conclusion. On the corresponding negative slab the sign of z reverses and φ′=2, consistent with the boundary-driven positive integral of the Jacobian in the original question.

The sign of the two mixed terms, the square root in the metric density, the global extension of q across nonpositive input, the orientation on the boundary, and the dimension-dependent conductivity relation have been checked explicitly. The supplied construction passes the mathematical audit. The audit is separate from a successful Lean build.

## Attribution

The rank-loss mechanism follows Jin and Kazdan, *On the rank of harmonic maps*, Math. Z. 207 (1991), 535–537. The added spherical boundary-extension condition in Asaf Shachar's 2016 question is handled through the identity z²=1−x²−y² on the boundary. [Original question](https://mathoverflow.net/questions/238755)
