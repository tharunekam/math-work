# Boundary of the real correspondence

The source uses the Frey sextic
`s^6 + 10*A*s^3 + 12*B*s + 5*A^2` and a parameter `r^2 = 5`.
The point `(s,v) = (0,r*A)` lies on this curve. At this point the displayed affine correspondence equation vanishes for every second abscissa `z`, and the displayed second-ordinate denominator also vanishes for every `z`.

The new module proves six identities and consequences.

- The point satisfies the exact Frey equation.
- The quadratic correspondence vanishes for all `z`.
- The second-ordinate denominator vanishes for all `z`.
- The numerator becomes `2*(r+1)*(3*B*z - 5*A^2)`.
- The norm factor becomes `2*(5-r)*A`.
- Over a characteristic-zero domain with `A ≠ 0`, this norm factor is nonzero.

The last two facts demonstrate the role of the separate nonzero-abscissa hypothesis in the existing denominator theorem. The new file imports the existing norm module and uses its exact definitions.

## Global normalization obligation

The chosen global object is the normalization of the irreducible generic component. The affine relation has a vertical fibre over `(0,r*A)`. For a smooth Frey curve with `A ≠ 0`, this fibre is an entire one-dimensional component of the unsaturated affine equation. Passing from the function-field construction to the global divisor correspondence therefore requires the selected generic component and extensions of its two projections across this boundary and the points at infinity.

A full divisor push–pull construction must then define the induced maps on divisor classes and verify compatibility with principal divisors. If a common-open class group is used, the effect of the excluded points must be included in its class comparison. The boundary identities record the exact point and exact numerators needed for that extension.

## Source identities and independent replay

The core polynomial definitions were read at math-work commit `e8945c3a858570846b39516d2ea1895fcf94082a` from `research/math-fleet/workers/w9061636/lean/FiveRealCorrespondencePolynomials.lean`.
Their SHA-256 is `6d2d0ad050ac48f340595dd717d2f382dd793d393af61851130ac66e4955e457`.

The norm source was read at commit `b076682d25de93be24bfdfa48a47119c02cc4372` from `research/math-fleet/workers/w9061636/lean/FiveRealCorrespondenceNorm.lean`.
Its SHA-256 is `9acc1255642483be5b379ee18316845d53b8a8edd0f59a7ec780a768ba1f6f82`.

The new boundary source SHA-256 is `29df8533cbf1ce7a0d4daac948fd4c7cef54a906034453262c8795002b310416`. It has six axiom audit commands and zero proof placeholders. Native Lean verification is pending.

The independent replayer parses the exact polynomial definitions and both norm certificate expressions from those source files. Sparse multivariate integer-polynomial normalization gives zero residual terms for both existing norm certificates and all five new boundary identities. The existing norm certificate has 35 terms on each side. The weighted denominator certificate has 12 terms on each side. The characteristic-zero nonvanishing conclusion uses `r ≠ 5`, which follows from `r^2=5`.

Run the standalone replay with the core, norm and boundary source paths as its three arguments.
