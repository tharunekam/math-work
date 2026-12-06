# Moving orthogonal summands of a quartic midpoint field

A smooth field of real Euclidean symmetric cubics on a connected open set is constant if it satisfies the quartic midpoint equation and every value is an orthogonal sum of cubics on spaces of dimension at most two. The binary forms are arbitrary. The number, ranks, coefficients and axes of the summands may vary with the point.

More generally, suppose a smooth orthogonal decomposition into full-support summands is given locally and the two normal equations of each summand force its normal-motion operator to be skew. Then every summand projector is parallel. Each restricted field satisfies its intrinsic quartic on the affine slices of its fixed summand and has zero derivative in transverse directions.

## Normal identities for an active complement

First work on a fixed full support \(E=A\oplus B\) with a smooth orthogonal cubic decomposition \(C=C_A+C_B\). Let \(P\) project onto \(A\) and \(J_v=DC[v]\). For \(n\in B\) and \(a,u,v\in A\), differentiation gives
\[
 J_a(n,u,v)=C_A((dP_a)n,u,v).
\]
The derivative of the \(A\)-summand projects the single \(B\)-slot into \(A\). The \(B\)-summand has two zero slots and makes no contribution. Put \(Ma=(dP_a)n\), let \(D=J_n|_{A^3}\), and write \(F=C_A(u,u)\).

For the quartic \({\cal O}(x)=2C_xJ_x(x,x)+5J_{C(x,x)}(x,x)-4J_x(x,C(x,x))\), the \(n\)-component at \(u\) is
\[
 5\langle MF,F\rangle-4\langle C_A(Mu,u),F\rangle=0 .
\]
Half the coefficient of \(t\) in the \(A\)-component at \(u+tn\) is
\[
 (C_A)_uD(u,u)-2D(u,F)+2(C_A)_u^2Mu
     +5(C_A)_uMF-2C_A(Mu,F)=0 .
\]
Indeed \(C(u+tn,u+tn)=F+t^2C_B(n,n)\). The additional outer \(C_B\) product that could occur in the first summand points into \(B\). This proves both normal identities even for an active complement. The [integer verifier](verify-moving-orthogonal-summands.mjs) substitutes arbitrary rotating nonzero summands and arbitrary intrinsic first derivatives.

The skew property on \(A\) yields \(\langle(dP_u)n,u\rangle=0\). Applying the same reasoning to \(B\) with projector \(I-P\) gives \(\langle(dP_n)u,n\rangle=0\). Since \(dP\) is self-adjoint and interchanges the summands, \(\langle(dP_w)w,w\rangle=0\) for \(w=u+n\). The Euclidean Killing equation follows by polarization. Its trace yields zero divergence because the trace of \(P\) is constant. Taking another divergence gives \(\Delta P=0\); the Laplacian of its constant squared norm then gives \(dP=0\). [Projector calculation](../quartic-rigidity/MovingPlaneRigidity.md)

A complement consisting of several factors inherits the joint skew property from its factors. In the scalar normal equation the input bidegrees \((3,1)\) and \((1,3)\) kill the off-diagonal motion between two full-support factors by constancy of the norm of a quadratic gradient on lines. Once the motion is block-diagonal, restricting both normal equations to each summand gives its own joint normal condition. [Orthogonal sum calculation](../quartic-rigidity/OrthogonalSumSupport.md)

For fixed \(P\), the active equation gives \((C_A)_uD(u,u)-2D(u,C_A(u,u))=0\). The full-support elimination theorem yields \(D=0\), so every transverse derivative of the \(A\)-summand vanishes. On affine slices parallel to \(A\), restriction of the original quartic gives the intrinsic equation. [Full-support elimination](SymmetricCubicElimination.md)

## Smooth selection from pointwise decompositions

On each open patch of constant total active rank, first apply the total-support calculation. For normal \(n\), its projector has zero derivative along \(n\); the normal skew property for the total active cubic gives the other half of its Killing identity. Thus the total support is locally fixed. The same full-support elimination kills its transverse derivatives. A rank-zero patch is immediate.

On the fixed active space the self-adjoint endomorphisms commuting with every \(C_x\) can be moved between any two slots of the cubic, by self-adjointness and cubic symmetry. The full-support trilinear centroid is commutative: moving two endomorphisms through the three slots in opposite orders gives equality of their compositions by the zero radical. Its self-adjoint part is therefore a commuting unital algebra of self-adjoint operators. Simultaneous orthogonal diagonalization and polynomial interpolation at a member separating its distinct joint characters give the orthogonal joint projectors. Their ranges are the orthogonally indecomposable factors. Any additional orthogonal splitting would supply another commuting projector.

The self-adjoint centroid is the kernel of a smoothly varying linear system. Its dimension is locally constant on an open dense union of patches by the maximum-rank minor argument in each open subset. On such a patch it is a smooth vector subbundle. Choose at a point a centroid member with \(k\) distinct eigenvalues, where \(k\) is this algebra's dimension, and extend it to a smooth local section. Shrink so its \(k\) spectral clusters stay disjoint. None can split because a member with more than \(k\) distinct eigenvalues would have more than \(k\) independent powers in the algebra. Its spectral projectors are smooth, for instance by contour integration around the clusters. This gives smooth local choices of the indecomposable summands. They refine any given pointwise orthogonal decomposition, so their dimensions are at most two under the theorem's hypothesis.

## Conclusion for arbitrary binary and line factors

For any essential real binary cubic its scalar normal equation forces skewness, including the repeated-root case. For a real line the equation forces the motion to vanish. Every orthogonal sum of these cubics therefore has the required normal property. On the dense regular patches the individual factors are fixed and every transverse derivative vanishes. On the affine slices the planar intrinsic theorem gives zero tangential derivative; the one-dimensional conclusion also follows immediately by substitution. Thus \(DC=0\) on a dense open subset, hence everywhere by continuity. Connectedness proves constancy. [Binary normal calculation](../quartic-rigidity/MovingPlaneRigidity.md) · [Planar intrinsic theorem](../quartic-rigidity/PlanarCubicRigidity.md)

A weaker hypothesis already produces a fixed direction. Suppose one nonzero factor on a regular patch has dimension at most two, while all the other factors have the joint normal skew property. All the summand subspaces are locally fixed. The low-dimensional summand is constant by the preceding argument, and all factors have zero transverse derivatives. Thus any fixed unit vector \(e\) in that summand satisfies \(DC[e]=0\), and every \(DC[v]\) vanishes when a cubic slot is \(e\). This gives the fixed-direction conclusion used in W100 H2.H1 even when no intrinsic constancy theorem for the other summands is available.

The intrinsic fourth-order identity used here is due to JD Jones in work on the Euclidean dual-midpoint conjecture of Frank Nielsen and Kazuki Okamura. The proof above uses this identity alone. [Nielsen and Okamura, Conjecture 9.1](https://arxiv.org/abs/2609.07551)

The [verification output](moving-orthogonal-summands-verification.json) records the independent normal coefficient tests. The general moving-summand theorem has not yet been formalized in Lean.
