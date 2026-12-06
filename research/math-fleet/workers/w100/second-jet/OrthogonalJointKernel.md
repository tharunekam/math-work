# Orthogonal factors and the radical in the coupled normal equations

Let C be a totally symmetric cubic on a finite-dimensional real Euclidean space E. Write Cₓy=C(x,y), using the metric to identify the last slot with an output. For another symmetric cubic D, let F=Cₓx and G=Dₓx. Let K(C) be the real vector space of pairs (M,D) satisfying the two polynomial identities

    5〈MF,F〉 = 4〈CₓMx,F〉,
    CₓG − 2DₓF + 2Cₓ²Mx + 5CₓMF − 2C_(Mx)F = 0.

The arguments are pointwise. The equations come from the normal and active projections of JD Jones's midpoint quartic. The original derivation, the earlier scalar block theorem and the full-support elimination used below are linked at the end.

Write Z for the radical of C and decompose Z⊥ as an orthogonal sum of full-support cubic factors Eᵢ. A single factor is allowed, even when no splitting is known. Then

    K(C) = (⊕ᵢ K(C|Eᵢ)) ⊕ Hom(E,Z) ⊕ Sym³(Z*).

Each summand is embedded by orthogonal extension by zero, with the obvious inclusion of Z-valued maps. In particular the dimension is the sum of the factor dimensions, dim(E)dim(Z), and binomial(dim(Z)+2,3).

## Full support

First suppose Z=0 and E=U⊕V is an orthogonal cubic sum. Write M in blocks. The previously proved scalar block argument kills the off-diagonal blocks. Indeed, the (3,1) coefficient of the scalar equation at x=u+v forces

    〈Cᵁ_u (M_UV v), Fᵁ(u)〉=0.

For w=M_UV v this says the directional derivative of ‖Fᵁ‖² along w vanishes identically. The polynomial ‖Fᵁ(u+tw)‖² is therefore constant. Its fourth coefficient gives Cᵁ(w,w)=0, and the remaining second coefficient is 4‖Cᵁ(u,w)‖². Thus w belongs to the zero radical of Cᵁ. Interchanging the two factors proves M is block diagonal.

Restrict both equations to U and project to U. The only components that survive are M_UU and the cubic D restricted to three U inputs. They solve the two equations of U. Similarly the diagonal restrictions on V solve its two equations. Conversely these two pairs, extended by zero and added, solve the ambient equations. Subtracting their extensions leaves a solution with M=0. The full-support elimination theorem says the only symmetric cubic H with CₓH(x,x)−2HₓF=0 is H=0. Thus all mixed slots of D vanish. Finite induction gives the assertion on Z⊥.

## Radical directions

Put A=Z⊥. The span of F(A) is A: polarization gives every product C(u,v), and a vector orthogonal to all products is in the radical by symmetry. In the scalar identity at x=u+z, the term linear in z is the directional derivative of ‖F(u)‖² along the A projection of Mz. The preceding line argument forces that projection to vanish. Thus M preserves Z. Its entire Z-valued output is invisible in the equations, including the Z component of MF. Subtraction of its projection to Hom(E,Z) leaves just an endomorphism of A.

The pair restricted and projected to A again solves the active equations on A. Subtract its orthogonal extension. We are left with M=0 and D having zero A³ component. For ζ∈Z let Tζ be the self-adjoint operator on A defined by 〈Tζu,v〉=D(ζ,u,v), with D in its scalar three-slot convention. The Z projection of CₓG−2DₓF=0, paired with ζ and evaluated at x=u+z, gives

    〈Tζu,F(u)〉 + D(z,ζ,F(u)) = 0.

Taking z=0 and then subtracting gives the two terms separately zero. Since F(A) spans A, the AZ² component of D vanishes. The A projection of the same vector equation, to first order in z, is

    C_u Tz u = Tz F(u).

Differentiating 〈Tz u,F(u)〉=0 in an arbitrary direction now gives Tz F(u)+2C_u Tz u=0. Consequently Tz vanishes on F(A), hence on all of A. This disposes of A²Z. An arbitrary Z³ component solves the equations because every product of C has active output and C vanishes on Z. This proves the formula, including C=0.

## Complete binary classification

For a nonzero full-support binary cubic the joint kernel is one-dimensional exactly when the scalar cubic f(x)=〈C(x,x),x〉 is harmonic. In every other full-support binary case the joint kernel is zero. In the exceptional case the solutions are M=tJ and D(x,y)=−tJC(x,y)/3 for a right-angle rotation J.

Indeed the scalar binary theorem in MovingPlaneRigidity proves that M is skew for every full-support binary cubic. If it is nonzero then M=tJ, and the scalar equation gives d‖F‖²(x)[Jx]=0. Thus ‖F‖ is constant on the unit circle. Writing h(θ)=f(cos θ,sin θ), polar differentiation and ∇f=3F give 9h²+(h')² constant. Differentiation gives h'(9h+h'')=0. The trigonometric polynomial h' cannot vanish identically since a constant odd h would be zero. Analyticity now gives h''+9h=0, so f is a real linear combination of Re(x+iy)³ and Im(x+iy)³. Conversely such a nonzero cubic produces a complex multiple of the conjugate-square product. Its multiplication operators anticommute with J, and the anticommuting-sector theorem gives exactly the stated D. Full-support elimination covers M=0. In one active dimension direct substitution in the scalar equation forces M=0 and elimination gives D=0.

It follows that for any orthogonal sum of active blocks of dimensions one or two, the active part of the joint kernel has one generator per harmonic binary block. Radical contributions have precisely the dimensions above. This classifies the algebraic solution space, without asserting realizability by a varying tensor field.

## Dependencies

- [The two normal equations](../midpoint-packaging/compact-f7/coupled-normal-quartic/RankFourCoupledNormalQuartic.md)
- [Scalar block splitting](../quartic-rigidity/OrthogonalSumSupport.md)
- [Scalar binary skewness](../quartic-rigidity/MovingPlaneRigidity.md)
- [Full-support elimination](SymmetricCubicElimination.md)
- [Anticommuting solutions](AnticommutingNormal.md)
