# Arbitrary holomorphic lift: complex-linear tangent factorization

Staged source, no native verdict. This implements the missing arbitrary-lift coordinate step in one-way-registered-period-comparison.md without the complex inverse function theorem or a coordinate minor. It differs from W863ComplexAtlas.transition (transitions between two registered immersion charts) and W863TangentFactorization.chart_factor (only a real-linear factor).

Let g:U -> C^(n+1) be any HolLiftInto, possibly nonimmersive, in any parameter dimension e. Let G=projPt ∘ g and c be a registered chart at G(u). Its coordinate v=c.coord ∘ G is continuous at u, by the existing continuous-on-subset composition argument. The chart section identity c.geom(v(t))=G(t) holds on a neighborhood of u. Choose a nonzero coordinate j of c.z(v(u)); equality of nonzero projectors implies g(u)_j ≠ 0. Normalization q_j(w)=w/w_j yields the germ equality affineMap(c,j) ∘ v = q_j ∘ g. Both outer ratio maps are complex differentiable at their respective base points. The derivative of affineMap(c,j) is injective by the registered immersion, as established in the existing W863ComplexAtlas.affineMap_injective source.

Let B be a continuous complex-linear left inverse of that derivative, supplied by finite dimensionality. Mathlib's pointwise inverse chain rule HasFDerivAt.of_comp_of_leftInverse gives Dv=B ∘ D(q_j ∘ g) over C, requiring only continuity of v and the germ equality, not an inverse function theorem or smooth inverse assumption. Applying the real chain rule to the projector chart yields

    D_R G(u) = D_R c.geom(v(u)) ∘ restrictScalars_R(D_C v(u)).

In particular D_C v(u)(z w)=z D_C v(u)(w) for every complex z. This is precisely the additional complex-linearity needed to transfer the pure-type scaling relation from a chosen intrinsic chart to every HolLiftInto in the registration; the older real-linear factorization suffices for tangent closedness but not this unit-complex scaling argument.

The three staged declarations normalize the arbitrary lift, show local complex differentiability, and produce the complex-linear factor for the actual real projector derivative. The proof mirrors the existing chart transition and real tangent factor code. The intrinsic form extension, de Rham evaluation comparison, harmonic representatives, and algebraic support realization remain unproved. The earlier source dependencies and the new module have not been checked on the pinned Lean toolchain. No new accepted declarations are counted; active checker inputs are untouched.
