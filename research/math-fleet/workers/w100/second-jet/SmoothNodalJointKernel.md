# Smooth and nodal cubics in the coupled normal equations

Let E be a real Euclidean space of dimension d, let C be a full-support symmetric cubic product, and put F(x)=C(x,x), f(x)=〈F(x),x〉/3. Thus ∇f=F. The algebraic geometry below uses the complexification of E and the complex bilinear extension of its metric. A projective singularity [p] means F(p)=0. At an ordinary node the Hessian 2C_p has kernel ℂp. A node is nonisotropic when 〈p,p〉≠0.

Consider the midpoint scalar normal equation

    5〈MF,F〉=4〈C_x Mx,F〉.

For a second symmetric cubic D write G(x)=D(x,x). The other normal equation is

    C_xG−2D_xF+2C_x²Mx+5C_xMF−2C_(Mx)F=0.

**Smooth case.** If the complex projective cubic is nonsingular, the scalar solutions are precisely the maps anticommuting with all C_x. Each such M has exactly one symmetric-cubic partner in the joint equations, D(x,y)=−MC(x,y)/3.

**Nodal case.** Suppose d≥3, the projective singular set is finite and nonempty, and every singularity is a nonisotropic ordinary node. Then the scalar equation alone forces M=0. The full joint kernel is zero.

The smooth conclusion describes the whole kernel in all dimensions. By the orthogonal factor classification, its dimension is the number of indecomposable orthogonal factors that are real parts of complex cubics for an orthogonal complex structure. The previously proved smooth and nodal scalar theorems give skew-adjointness; the new step identifies exactly which skew maps survive.

## Two degrees of Jacobian syzygies

In an orthonormal basis write the coordinate quadrics of F as F₁,…,F_d. A homogeneous relation is a polynomial vector U with ΣUᵢFᵢ=0. A Koszul relation is a polynomial combination of Fⱼeᵢ−Fᵢeⱼ. In coefficient degree two such combinations are exactly BF for a constant skew matrix B. In coefficient degree one there are no nonzero Koszul relations.

For a smooth projective cubic the gradient quadrics have only the origin as common affine zero. They form a homogeneous system of parameters in the polynomial ring, hence a regular sequence. Koszul exactness shows that every relation is Koszul.

For the nodal case, a homogeneous relation **whose components vanish at every projective node** is Koszul. This consequence of the Jacobian syzygy criterion of Dimca and Sticlaru also has the following direct proof in this setting. Take d−1 generic constant complex linear combinations g₁,…,g_{d−1} of the quadrics and complete them to an invertible change of generators by g_d. Since the base locus is finite, the first d−1 cut out a finite projective complete intersection Y. One can choose them successively to avoid the positive-dimensional components left at each stage. At each base node the differentials of the quadrics span its cotangent space by the Hessian rank condition. Thus the chosen d−1 differentials can simultaneously be taken independent at all base nodes. Each such point is a reduced simple point of Y.

Transform the relation contragrediently to a relation ΣVᵢgᵢ=0. Its last coefficient V_d vanishes on Y as a scheme. At residual points g_d is a unit in a local trivialization and V_dg_d=0. At each base node the component vanishes and the local scheme has length one. The homogeneous ideal J=(g₁,…,g_{d−1}) is saturated since its quotient is a positive-dimensional Cohen–Macaulay complete intersection. Hence V_d belongs to J. Subtract Koszul relations involving g_d to remove V_d; regularity of the first d−1 then gives only Koszul relations on the remaining generators. The Koszul submodule is unchanged by the invertible change of generators. Over the reals the degree-two representation BF can be taken real by averaging a complex B with its conjugate.

## Splitting a scalar solution

Under either hypothesis the earlier scalar skewness theorem gives M* = −M. Put U(x)=C_x Mx. The scalar equation yields 〈U(x),F(x)〉=0. In the nodal case differentiating this equation at a base node gives 〈C_p Mp,C_p v〉=0 for every v, hence C_p²Mp=0. The symmetric operator C_p is invertible on p⊥ since its kernel is the nonisotropic line ℂp. Thus U(p)=0. The syzygy result in either case gives a constant real skew map B such that C_x Mx=BF.

Polarize this last identity and take adjoints:

    C_(Mx) + C_x M = 2B C_x,
    C_(Mx) − M C_x = −2 C_x B.

Subtraction shows that N=(M−2B)/3 anticommutes with all C_x. Put H=M−N. Since C_x Nx=−NF, we obtain

    C_x Hx=(B+N)F=HF/2.

Pair with x and use the skew-adjointness of H. Cubic symmetry gives 〈F,Hx〉=−〈F,Hx〉/2. Thus Hx is a linear Jacobian syzygy. In the nodal case, differentiating at a node gives C_p Hp=0, so Hp is a multiple of p. Skew-adjointness and 〈p,p〉≠0 force that multiple to vanish. The linear syzygy is Koszul in either case and therefore zero. This proves H=0 and M=N.

Conversely anticommutation on a full-support cubic forces skew-adjointness and C_x Mx=−MF, which gives the scalar equation. The previously established anticommuting-sector theorem gives the unique symmetric D=−MC/3 satisfying the vector equation.

At a nonisotropic ordinary node the preceding work gives C_p Mp=0 and hence Mp=0. For arbitrary y the anticommutation and input symmetry give

    C(p,My)=−M C(p,y)=C(Mp,y)=0.

Thus the complexified image of M lies in ker C_p=ℂp. A skew matrix in characteristic zero has even rank, so M=0. The full-support elimination theorem then gives D=0.

## Sources and scope

- [The midpoint normal equations derived from JD Jones's quartic](../midpoint-packaging/compact-f7/coupled-normal-quartic/RankFourCoupledNormalQuartic.md)
- [Smooth scalar skewness](../quartic-rigidity/NonsingularActiveCubic.md) and [nodal scalar skewness](../quartic-rigidity/NodalSupportRigidity.md)
- [Anticommuting solutions and uniqueness](AnticommutingNormal.md)
- [The Stacks Project, Koszul regular sequences](https://stacks.math.columbia.edu/tag/062D)
- [A. Dimca and G. Sticlaru, Syzygies of Jacobian ideals and weighted homogeneous singularities](https://doi.org/10.1016/j.jsc.2015.11.003)

These are pointwise algebraic classifications. The smooth hypothesis and the nodal hypothesis are imposed on the complex projective hypersurface, even when the tensor entries are real. The conclusions do not assert existence of a nonconstant midpoint field. This proof has not been formalized in Lean.

## Exact examples

The companion scalar-matrix check evaluates the quartic on an integer simplex and reduces the rows modulo 1009. Its nine measured nullities agree with the classifications. The coupled complex example uses the real part of z₁³+z₁z₂²+z₂³, a smooth binary complex cubic, and has scalar nullity one. The separated two-variable Fermat example has nullity two. The singular examples include xyz and the family zΣuᵢ²+Σ(i+1)uᵢ³ in real dimensions 3 through 7. Each member of the latter family has a unique complex projective singular point [u:z]=[0:1]. Indeed z=0 leaves no projective solution, and for z≠0 each uᵢ/z is zero or a nonzero real number; Σ(uᵢ/z)²=0 forces every uᵢ to vanish. The Hessian transverse to the resulting nonisotropic node is nonsingular. The general arguments above apply in all stated dimensions independently of the numerical checks.
