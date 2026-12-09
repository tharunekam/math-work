# A six-point obstruction in the ten-endpoint leaf diagram

The complete rank candidate in diagram 198 with old penultimate mask 253 is

    357998764357998763589987378998678992456245242

Its zero-based sites 0, 3, 4, 6, 8, 9 have normalized eight-level word 576421676577230. Write s0<...<s7 for those squared distance levels. The eleven mixed Gram minors listed in the certificate have an integer linear combination equal to

    2*(s2-s1)*(s7-s6)*(s7-s5).

Each mixed minor vanishes for planar points. All three displayed differences are strictly positive, giving a contradiction. The certificate was independently checked coefficient by coefficient with BigInt arithmetic. It uses eleven coefficients in {-2,-1,1,2}, and its positive gap polynomial contains only g2*g6*g7 and g2*g7^2.

Leaf198SixPoint.lean instantiates the existing general MixedGram.minor_zero theorem and proves the resulting polynomial identity with linear_combination. Its exact sources and coefficient certificate are at 57a1faab600532964c15346cee24bcc40b95d755. The Lean module contains zero proof holes and awaits native verification. The ordinary candidate rejection is complete. The surrounding ten-endpoint searches remain in progress.

The checker reuses the previously accepted PlanarGram and MixedGram modules. Their native acceptance at source cc23f70f46b9a13cad761e8c8bb482cf66646e8c is recorded by run 47508894349, job 145639367872. The current companion workflow checks the new helper with those dependencies and preserves its complete compiler output and objects.
