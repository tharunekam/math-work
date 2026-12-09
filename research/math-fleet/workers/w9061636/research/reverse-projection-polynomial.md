# Reverse projection and actual norm audit

The original abscissa satisfies an explicit degree-six polynomial over any field containing the second abscissa and the Frey parameters. Eliminating the original ordinate produces a factor of the original abscissa. The new theorem cancels this factor only on the actual generic chart, where that abscissa is nonzero. Its leading coefficient is (24 - 8*r)*z, which is nonzero in characteristic zero when r^2 = 5 and z is nonzero.

The exact integral certificate was independently expanded with arbitrary-precision integer coefficients in seven variables. Its residual has zero terms. The accompanying Lean source contains six audit roots and no placeholders. Native elaboration remains pending.

The second projection's degree has not been identified by this elimination. The degree-six relation supplies the original abscissa's algebraicity, which can be combined with the original ordinate's quadratic relation and the actual correspondence field's generators to prove finiteness.

An independent pinned-API static review of FiveFractionSquareNorm and FiveCorrespondenceIrreducible at 3622fa5 confirmed the fraction representation orientation, nonzero-divisor norm reflection, integral square descent, coordinate discriminant, and final quadratic coefficient match. Native acceptance remains pending. The actual native failure in the prerequisite FivePolynomialSquareGap was repaired at a389ce2.
