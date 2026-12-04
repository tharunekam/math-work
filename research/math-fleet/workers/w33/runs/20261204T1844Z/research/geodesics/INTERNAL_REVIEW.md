# Internal review of the mixed-loss derivation

The root agent independently reviewed the ordinary proof in
`MIXED_FOUR_SET_LOSS.md` and `MIXED_SCALAR_RECURRENCE.md` on 2026-12-04.
This is an internal mathematical review, not a Lean certificate or external
peer review.

The review checked the two normalized local configurations, the completion
of missing root tournament arcs, the four earlier-defect multiplicities,
and injectivity of charging a surviving marked four-set to its second-layer
defect incidence. A separate Boolean enumeration agreed with all four
transitive completions and the unique cyclic completion.

For the scalar argument, it checked the exact two-step path count and the
identity for F, all three falling-factorial normalization coefficients,
the finite error 1/(18m), the sum-of-squares sign range, and the explicit
coefficient difference in the three-step loss comparison. It also checked
the positive error65/[216(m-3)], the sign thresholdm>=78, and uniform
iteration at a fixed cutoff before taking either limit. The final
low-dimensional suffix is controlled by monotonicity; it is not covered by
an unjustified asymptotic approximation.

One wording issue was corrected before publication: the displayed O(m^3)
and O(m) expansions require d=2m/3+O(1). A mere ratio limit gives the
corresponding little-o bounds. The exact finite proof uses neither
concentration assumption.

The resulting ordinary geodesic bound is (6841/23328)^(1/3). The graph
counting and asymptotic derivation have not been fully formalized in Lean.
This does not prove the requested density1/2 theorem and does not improve
the published edge-density upper bound. No priority or novelty claim is
made.
