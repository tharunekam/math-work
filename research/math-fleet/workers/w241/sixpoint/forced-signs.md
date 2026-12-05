# Two forced signs in the H2 configuration

Take six ordered points a < b < c < d < e < f. Suppose the coloring satisfies the packet rule, has no true chain on five points, and has signs abc = true, bcd = false, and def = true. Then bce = false.

If bce were true, the packet on bcde would start false, true, forcing cde = true. The packet on cdef now has true first and last signs, so cef = true. The three consecutive triples abc, bce, cef would make a true five-point chain on a,b,c,e,f.

Apply this implication to 6,7,9,10,11,12 to get g(7,9,11) = false. The packet on 7,8,9,11 contains false in its first and third positions, forcing g(7,8,11) = false too. The original 16-point hypotheses supply the needed three signs and g(7,8,9) = false. Neither joined-chain assumption enters this deduction.

The independent six-point enumeration in `forced_signs.mjs` checks all 1,048,576 colorings. All 143 satisfying the five hypotheses obey the conclusion. Omitting any single hypothesis admits a counterexample. `forced-signs.json` records model counts and exact witness masks. Run `node forced_signs.mjs` to reproduce the table.

`ForcedSigns.lean` is a standalone formalization. Its dedicated Lean 4.33.1 checker verifies both statements and prints their axiom dependencies. These supporting lemmas are separate from the five submitted proof sources.
