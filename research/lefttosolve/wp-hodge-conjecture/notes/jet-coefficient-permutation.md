# Homogeneous coefficient transport for analytic graph atlases

Status: paper reduction and staged Lean source; no kernel verdict. Parent 3b94df9cc2c891f82bbae959fa4f6141db56b511.

In a normalized homogeneous chart choose the denominator coordinate, d pivot
coordinates and m remaining coordinates. An ordering of all these coordinates
is a bijection from K = Option (Fin d ⊕ Fin m) to the global homogeneous index
set. Fix one reference ordering. Each chart ordering then differs from that
reference by a permutation p of K, including when its denominator differs.

A coefficient y is encoded by its entries on K. Its local coefficient is
y_local(i) = y(p(i)); its inverse transport is y_global(i) = y_local(p⁻¹(i)).
These are mutually inverse, real differentiable (indeed complex linear) and
preserve zero. This is exactly the direction of transport in
exists_nonzero_analytic_jet_avoider. The staged adapter proves these properties
by products of coordinate evaluation maps, not by a choice of arbitrary
differentiable inverses.

For the actual projective section, let H(X) = Σ_j Y_j X_j. If X_r ≠ 0,
H(X)/X_r = Y_r + Σ_{j≠r} Y_j (X_j/X_r).
Once the chosen pivot ratios serve as chart parameters z, the remaining ratios
are the analytic graph functions f_i(z). This normalized section is exactly
graphSection f (permuteCoeff p y), up to the finite sum reindexing. On chart
overlap the normalized sections differ by the nowhere-zero analytic factor
X_r/X_s. At a common zero, the product rule cancels the derivative of that
factor, so regularity is invariant under change of frame (and under invertible
coordinate derivative). Thus no independent point-dependent transformation of
the global coefficient is needed. The same selected nonzero global coefficient
avoids all singular jets in the countable graph atlas, conditional on existence
of that atlas.

Remaining: construct actual graph charts from the registered SmoothProj and
HolLiftInto predicates; formalize the finite-sum reindexing and frame product
rule; connect analytic regularity to algebraic smoothness, nonempty divisor
and registered support/period comparisons. No claim of the registered H1/H2
theorem or new kernel acceptance. Active checker inputs are unchanged.
