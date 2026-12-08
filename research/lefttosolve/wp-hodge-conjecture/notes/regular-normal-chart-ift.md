# Regular-level chart by an ambient rank-one correction

The split normal direction from the preceding checkpoint can be used without introducing a normed kernel subtype, its completeness instance or a product continuous-linear equivalence. Let E be a complex Banach space, s a section in local coordinates, z₀ a zero, L its strict derivative at z₀, and w with Lw=1. Define

    F(z) = (z-z₀) + (s(z) - (Lz-Lz₀)) w.

Then F(z₀)=0, L(F(z))=s(z) for every z, and D F(z₀)=Id because the scalar correction has derivative L-L=0. The ordinary Banach inverse function theorem produces an open partial homeomorphism e with forward map F. Its source contains z₀, its target contains 0, and

    e '' (source(e) ∩ {z | s(z)=0}) = target(e) ∩ {y | Ly=0}.

For the reverse inclusion use x=e.symm(y), the right inverse identity on target(e), and L(F(x))=s(x). This identifies the local zero set exactly rather than merely giving an inclusion or a dimension estimate. A complex C¹ section with the indicated derivative is strictly differentiable, so the same conclusion applies. The inverse function theorem also gives inverse regularity under the smooth hypotheses; only the homeomorphism and exact set transport are formalized here.

Four standalone candidate theorems are staged in W863NormalChart.lean. They use pinned Mathlib's strict derivative arithmetic and inverse-function theorem, not the other unverified jet modules. The nonzero derivative/normal direction is a hypothesis; the previous jet-avoidance development supplies it conditionally. Actual chart restriction, holomorphic inverse regularity on a neighborhood, algebraic smoothness, and Chern/support/period comparisons remain. No native compiler acceptance is asserted. No active checker inputs were changed.
