# Full coupled normal kernel for a reducible cubic

Let C be a full-support real Euclidean cubic in dimension d≥3. Write f for its homogeneous polynomial, F=∇f and H=Hess f. Suppose the complexification of f is reducible. The only solution (M,D) to the two midpoint normal equations is (0,0).

This completes the scalar-horizontal case left by the earlier linear-factor calculation. The assertion concerns the joint system: the scalar normal equation can admit non-skew maps for reducible cubics.

A real cubic reducible over the complex numbers has a real linear factor up to scalar. If the remaining factor is irreducible quadratic, conjugation preserves the unique linear factor. If all three factors are linear, conjugation pairs the non-real lines with multiplicity and fixes a line. Choose an orthonormal coordinate z along the real linear functional. On the horizontal space with coordinate x write

    f(x,z)=z(xᵀAx+2z hᵀx+c z²),
    M(x,z)=(Nx+uz, pᵀx+ℓz).

The earlier linear-factor theorem makes M skew-adjoint in the full coupled system. It also proves M=0 when the horizontal symmetric quadratic matrix A is invertible and nonscalar, or has positive corank one and is nonzero. Full support forces ker A∩h⊥=0, so no other nonzero singular A occurs. If A=0 the cubic only uses z and hᵀx, contradicting d≥3 and full support.

It remains to treat A equal to a nonzero scalar matrix. Scaling the two tensors consistently, normalize A=I. The horizontal component of the active equation at z=0, calculated in the linear-factor theorem, gives

    N+2hpᵀ=(5ℓ/4)I.

Skew-adjointness gives ℓ=0, u=−p and N skew. Since hpᵀ has rank at most one and a real skew matrix has even rank, N=0 and hpᵀ=0. If p=0 then M=0. Otherwise h=0 and f=z(|x|²+c z²).

For skew M the scalar identity is exactly d|F|²(X)[MX]=0. Put a=|x|² and b=z². Here

    |F|²=a²+(6c+4)ab+9c²b²,
    da[MX]=−2z(pᵀx),    db[MX]=2z(pᵀx).

The factor 2z(pᵀx) is a nonzero polynomial. Cancelling it shows that ∂_b|F|²−∂_a|F|² vanishes identically. The coefficient of a yields 6c+4=2, hence c=−1/3, and the coefficient of b also vanishes. Consequently |F|²=(a+b)². The corresponding cubic product, with the gradient convention of the linear-factor paper, is eikonal up to scaling. The eikonal classification gives joint kernel zero in every dimension d≥3. In the other branches where M was already zero, the full-support cubic elimination gives D=0 as well.

In active dimension two the binary theorem gives the precise exception: the harmonic cubics have a one-dimensional coupled kernel and the other full-support binary cubics have none. With inactive directions, the radical splitting theorem describes the additional free components.

## Complete ternary classification

For any full-support real ternary cubic the joint kernel is zero except for the following orthogonal normal form:

    f(x,y,z)=s z³ + Re(α(x+iy)³),       s∈ℝ∖{0}, α∈ℂ∖{0}.

In that case its dimension is one. The generator acts by a right-angle rotation on the plane, by zero on its orthogonal line, and has partner D=−MC/3.

For a projectively smooth cubic, the [smooth kernel theorem](SmoothNodalJointKernel.md) identifies all solutions with anticommuting operators. On an indecomposable factor a nonzero such map induces an orthogonal complex structure. Thus the only possible nonzero factor in real dimension three is a binary plane, with an orthogonal one-dimensional complement. The [binary classification](OrthogonalJointKernel.md) makes its cubic harmonic and gives exactly the displayed form. Conversely these forms have full support and are smooth over the complex numbers: the last component of their gradient forces z=0, and the two derivatives of a nonzero harmonic binary cubic have no common projective zero.

A reducible ternary cubic has already been handled above. An irreducible singular plane cubic has a unique singular point: the line through two would have total intersection multiplicity at least four and would be a component. Conjugation therefore fixes the singular point, which has a real representative and is nonisotropic. A rank-two tangent cone gives an ordinary node, for which the nodal kernel theorem applies. At a rank-one tangent cone the explicit cuspidal calculation in [TernarySupportRigidity.md](../ternary-support/TernarySupportRigidity.md) already proves M=0 for every positive definite Euclidean metric. A zero tangent cone would make the cubic depend on only two coordinates. Thus every full-support singular ternary case has M=0, and full-support elimination gives D=0.

## Dependencies

- [The linear-factor theorem and horizontal matrix identity](../midpoint-packaging/compact-f7/coupled-normal-quartic/linear-factor/LinearFactor.md)
- [Classification of the eikonal system](EikonalNormal.md)
- [Elimination of the second cubic](SymmetricCubicElimination.md)
- [Binary and radical cases](OrthogonalJointKernel.md)

The argument uses the midpoint normal equations from JD Jones's quartic. It is a mathematical proof and has not been formalized in Lean.
