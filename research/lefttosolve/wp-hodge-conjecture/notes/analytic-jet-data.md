# Analytic atlas: automatic derivative data and nonzero hyperplane coefficient

This removes three redundant hypotheses from the preceding conditional analytic graph-atlas theorem: the real differentiability of the graph map, the separately supplied complex derivatives, and the real differentiability of their matrix entries.

For every analytic scalar coordinate f_i, the actual complex Fréchet derivative Df_i is analytic at the same point, by the complete-target analytic derivative theorem. Evaluation of Df_i on a fixed coordinate vector is complex differentiable by continuous-linear-map application; restriction of scalars yields real differentiability. Coordinatewise real differentiability of f_i yields real differentiability of the finite tuple f. No independent derivative regularity data is needed.

Apply the existing countable singular-jet avoidance with D_{li}(z)=Df_i(z)(e_l). A zero coefficient satisfies every singular jet at every point. If the atlas has even one point and the local transports send zero to zero, the selected global coefficient cannot be zero. Hence the same selection is an actual nonzero homogeneous linear-form coefficient, not a vacuous choice. At each zero, a failed derivative equation gives a pivot and the prior analytic level parametrization.

This remains conditional on the supplied countable open graph atlas and differentiable inverse coefficient transports. The theorem does not construct a projective embedding, prove a nonempty zero divisor, restrict the returned ambient neighborhood inside the input chart, establish algebraic smoothness, or prove the support/period comparison. A nonzero homogeneous coefficient does not by itself establish that its section has a zero on the embedded variety. All three declarations are staged, with no native verdict. Active stock inputs unchanged.

Pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474:
- FDeriv/Analytic.lean d73e96d56424df78a4dc3c4dcb66dba0f562b90a: AnalyticAt.differentiableAt and AnalyticAt.fderiv.
- FDeriv/RestrictScalars.lean ccf673194c5f3d7374eb67214d2a2bf6caabc64c: DifferentiableAt.restrictScalars.
- FDeriv/CompCLM.lean ff3a7d7f2560e470029aa067dd762c0ab36bd522: DifferentiableAt.clm_apply.
- FDeriv/Prod.lean dbb096bfa9f7d1da7712283b81ccc0926e872a73: differentiableAt_pi.
- FDeriv/Const.lean a35d81e96fb6e07aaba3d95e3bf5243ce323942b: differentiableAt_const.
