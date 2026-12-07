# The marked translation of distance 113 at level 21,932,293

At j=7 of the rational-third family, the actual signed point T^7310764 in SL₂(ℤ/21932293) has distance 113. The opposite central sign and the projective image have the same distance. Exactly 40 signed integral representatives congruent to the positive finite target attain this minimum. The full signed generator alphabet has 26,306,674,688 shortest strings per central sign; the projective alphabet has 102.

All sixteen disjoint lanes of the integral congruence census ran at cutoff 113. The lane is |W₂₁|/21932293 modulo sixteen. Their observed normalized candidate counts, in order, were

    19769020, 13375291, 6547035, 16025648, 6766850, 13508142, 9188204, 13804526, 7914765, 13390903, 6672912, 16030679, 9716793, 13509148, 6976349, 13822464.

This gives **187,018,729** diagonal-normalized nontriangular candidates. The observed numbers of full minimizing matrices, also in lane order, were

    0,12,0,0,0,0,0,0,0,0,0,12,0,16,0,0.

Each occupied lane attained minimum 113, and the others found no word of length at most 113. The entry cutoff is 614214961824721. The largest quadratic root modulus is floor(H/n)=28005049, so its square and twice its square are below 2^53; the other Hensel/CRT integer products also lie in the exact Number range (the original entry bound is below 2^50). Each accepted lift's determinant and residue are independently checked again with BigInt.

The explicit 6j−2 construction in 06f0acc9dffd9a4f21421881a273e6d6e4ac52c9 independently produced exactly the same 40 distinct signed integral matrices in the same lane distribution. The word-count formula b238c3a97981d0767f01627635b4029f2c96da8d therefore gives all finite shortest strings, (15·7−7)2²⁸=26306674688 per central sign and 16·7−10=102 projectively. This checks a named marked point and its sign/inverse counterparts.

Run node verify-third-translation-family.mjs 7 followed by an optional lane argument to reproduce the enumeration. The Seventh-level packet preserves the per-lane minimum, multiplicity and complete candidate count. The separate verify-third-translation-multiplicity.mjs and verify-third-translation-signed-spellings.mjs check the integral parameterization and string counts.
