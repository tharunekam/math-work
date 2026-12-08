# Augmented homogeneous jet rank and a holomorphic route without analytic graph upgrades

Status: staged Lean candidates and paper argument, not native checked.
Input worker head 1f70125c6a3a6dbd75c039ba4569b3cc04a47c72. The existing W863ComplexAtlas (dc3754104e8f8b691d0beef0862edf19b73047c6) already contains the normalized immersion argument, so use that module instead of introducing another rank proof. Its derivative result is still subject to native verification.

Let q=g/g_j on the open set where the j-th homogeneous coordinate is nonzero in a registered chart. Then q_j=1 and Dq_j=0. The augmented map

    J_p : C x C^d -> C^(n+1)
    (a,v) |-> a q(p) + Dq(p)v

is injective: the j coordinate recovers a, and injectivity of Dq recovers v. Consequently the matrix with columns q, Dq(e_1), ..., Dq(e_d) has rank d+1, including d=0. Its transpose (without conjugation) represents the simultaneous value and first derivative of the homogeneous linear section. It is surjective and admits a nonsingular (d+1)-column coefficient minor. This provides a direct incidence route in the original parameter charts, not needing local graph reparametrization to establish generic regularity.

For a fixed choice I of d+1 coefficient indices and complement J, let M_I(p) and M_J(p) be the corresponding blocks of the transposed jet matrix. On the open subset where det M_I is nonzero the singular coefficients are exactly

    c_J = b,   c_I = -M_I(p)^(-1) M_J(p) b.

This formula is exact in both directions. The chart itself has complex dimension d and the free coefficient space has complex dimension (n+1)-(d+1)=n-d, so the parameter space has complex dimension n. Its differentiable map into C^(n+1) has Lebesgue-null image by the lower-dimensional image argument. There are finitely many choices of I per chart; take a countable subcover of the original registered charts using their relative open images and second countability of X. Thus all singular coefficients in all charts are contained in a countable union of null sets. Exclude zero as well (the singleton is null in C^(n+1)). A coefficient outside this union gives a nonzero linear section whose zeros, if any, are regular.

For the differentiability required by the incidence map, no multivariate AnalyticAt upgrade is needed: W863HolomorphicDerivative.coordinate proves the complex differentiability of each first derivative entry on the original open finite product. Normalized q is holomorphic on the nonvanishing open subset by the quotient rule, and the same result applies there. The inverse matrix entries are rational functions in these entries with denominator det M_I, hence differentiable on the chosen open subset. Restrict scalars to R. A subsequent holomorphic implicit-function argument can use W863HolomorphicCharts.complex_smooth and the C^1 complex inverse theorem; it does not need the analytic-order version for the registered differentiability condition. The new graph jet adapter also removes the independent analyticity premise in the earlier graph route, should that route be needed for other comparisons.

This paper reduction still requires Lean minor selection, differentiability of the explicit inverse block, the general-index null-image adapter, countable subcover, and integration with the registered geometry. It does not prove the divisor is nonempty, that the actual algebraic/scheme support has the required properties, or any Chern, period or lifting comparison. Neither new module is in active checker inputs. No kernel verdict claimed.
