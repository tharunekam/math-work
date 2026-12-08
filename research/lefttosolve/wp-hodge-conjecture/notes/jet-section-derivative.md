# From graph jets to regular complex zeros

This is a conditional analytic adapter for the R2.H1 smooth-divisor route, not a verification of the registered theorem. It connects the existing countable coefficient-avoidance construction to an actual differential of a local section.

Let a chart trivialization and a reordering of the chosen section basis give the local function
`s_a(z) = c + Σ_l v_l z_l + Σ_i b_i f_i(z)`.
Assume each scalar graph component has complex Fréchet derivative `A_i(z)`. Then the derivative of the local section is the continuous complex-linear map
`L = Σ_l v_l pr_l + Σ_i b_i A_i(z)`.
On the coordinate axis `e_l`, it evaluates to
`L(e_l) = v_l + Σ_i b_i A_i(z)(e_l)`.
Thus if the actual value and derivative both vanish, the previously defined `SingularJet` holds for `D_li(z)=A_i(z)(e_l)`. The contrapositive gives a nonzero derivative at every zero of a coefficient vector avoiding all singular jets. No converse or coordinate-basis expansion is required.

A nonzero complex-linear functional to C is surjective: choose w with L(w) ≠ 0, then L((t/L(w))w)=t for every t. The complex implicit function theorem therefore yields a smooth complex hypersurface near every zero (or an empty locus). For d=0 the derivative is always zero, so jet avoidance gives an empty zero locus rather than a negative-dimensional hypersurface.

The chartwise argument applies to a single global coefficient supplied by the existing `exists_global_nonsingular_jet_w863`, assuming graph functions and the coordinate-derivative entries have the stipulated real differentiability, the charts cover the variety, and the global coefficient transports are correct. Nonzero section frame factors do not affect regularity at zeros: differentiating a product u*s at s=0 gives u*Ds, with u nonzero. This is why the local analytic test suffices for the smooth-divisor argument even when chart frames differ.

Staged source: `staging/relative-support/W863JetSectionDerivative.lean`. Three theorem candidates: actual derivative, coordinate evaluation, and nonvanishing derivative at a jet-avoiding zero. Pinned Mathlib source signatures inspected for finite derivative sums, addition of a constant, and left multiplication by a constant. This does not establish native elaboration.

Remaining: actual affine graph charts from the very ample embedding, algebraic-to-analytic frame and coefficient transport, derivative regularity, complex IFT and algebraic smoothness comparison, and the existing Chern, cap, period, singular-support and polarized lifting comparisons. Keep these inputs out of the active ordinary H2 checker closure.
