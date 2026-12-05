# Fixed normal directions for nonsingular active cubics of any dimension

Assume the smooth Euclidean cubic field and quartic midpoint equation of MovingPlaneRigidity.md. On an open set let U(x) be its active support (the image of its product), of constant rank r>0 and positive codimension. Assume the restriction of the cubic to U(x) is projectively nonsingular over the complex numbers at every x. Equivalently its gradient coordinates have no common nonzero complex zero. Then locally U is a fixed subspace, all its normal directions annihilate the full field derivative, and every differentiated cubic has zero normal slots. In particular **any one nonzero constant normal vector gives exactly the fixed direction required in W100 H2.H1 on this open set**. These hypotheses are open within a constant-rank stratum.

The geometric reductions in MovingPlaneRigidity.md work in every rank. Let P project orthogonally onto U, let n be normal, set Mv=(dP_v)n on U, and put F(v)=C(v,v). The normal-output equations give dP_n=0 and

    5 ⟨MF(x),F(x)⟩ − 4 ⟨C(Mx,x),F(x)⟩ = 0.

Complexify with the bilinear inner product, choose an orthonormal real basis, and form the homogeneous ideal

    I=(F₁(x)−t x₁, …, Fᵣ(x)−t xᵣ) in S=ℂ[x₁,…,xᵣ,t].

Modulo I one has F=t x. Cubic symmetry gives ⟨C(Mx,x),x⟩=⟨Mx,F(x)⟩. Consequently the displayed identity gives t²⟨Mx,x⟩∈I. The only common zero of I and t is the origin by projective nonsingularity. Thus the ordered sequence (F₁−t x₁,…,Fᵣ−t xᵣ,t) is a homogeneous system of parameters in the Cohen–Macaulay polynomial ring S. In particular it is regular, and t is a nonzerodivisor modulo I. It follows that the homogeneous quadratic ⟨Mx,x⟩ lies in I. Since the generators all have degree two, it is a constant linear combination of them. Comparing the coefficients of t xᵢ forces every coefficient to vanish. Therefore M is skew-adjoint. Using the homogeneous system of parameters gives this conclusion directly, without any reducedness assumption on the idempotent scheme. [Regular sequences and Cohen–Macaulay rings, Stacks Project](https://stacks.math.columbia.edu/tag/00N7)

As in the moving-plane proof, skewness and dP_n=0 make P a Euclidean Killing tensor. Its trace and squared norm both equal r, so the componentwise Laplacian and the sum-of-squares identity force dP=0. On a small ball U is therefore a fixed subspace and the differentiated cubic vanishes whenever any cubic slot is in U⊥.

For a fixed normal n write T=DC[n] on U. The U-output equation and its scalar derivative again give C(v,T(v,v))=0. The Jacobian matrix of F is twice L_v where L_v(w)=C(v,w). Its determinant does not vanish identically. Indeed the quadrics Fᵢ form a homogeneous system of parameters in ℂ[x₁,…,xᵣ], so they are algebraically independent. For example the absence of a projective common zero makes the coordinate ring finite over ℂ[F₁,…,Fᵣ] by homogeneous degree induction, giving transcendence degree r. The characteristic-zero Jacobian criterion now gives the assertion. Equivalently the gradient of a smooth cubic defines a finite polar map of projective space. [Wang, §2, smooth cubic polar maps](https://research-explorer.ista.ac.at/download/17447/17454/2024_JourLondonMathSoc_Wang.pdf)

The real determinant polynomial is therefore nonzero on a nonempty real open set, where T(v,v)=0. Polynomial continuation and polarization give T=0, as required. A field of full active rank may have nonsingular projective cubic and has no normal direction. The independent generic injectivity theorem in OrthogonalCubicRigidity.md addresses such full-rank fields when the entire quartic jet matrix is injective.

These reductions complement JD Jones's midpoint rigidity theorem. Their analytic conclusions are stated here on constant-rank neighborhoods; no claim of an unrestricted rank-independent proof of H2.H1 is made.
