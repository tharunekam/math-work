# Sierpiński Egyptian fractions, nontrivial residues modulo 13

The new canonical hypothesis H2 asks for a decomposition of 5/p when p is prime, p is 1 modulo both 180 and 7, p exceeds 18001, and p is not 1 modulo 13. Additional hypotheses constrain six linear factors.

Write p = 1260k + 1. The residue k = 0 modulo 13 is excluded by p not congruent to 1. The residue k = 1 implies that 13 divides p, which is impossible for a prime greater than 18001. For the eleven remaining residues, use the polynomial denominators recorded in canonical proof blob f5c8f16842dcc4fb4ef2b8c47f960f4e64b2ff15. Check each polynomial identity 5xyz = p(xy+xz+yz) and positive denominators directly. The parent reduction exposes decomposition_of_identity. This establishes the new H2 without a split on the factor (5p+1)/6.

The two older proof files are rooted at R1.H2.R1.H1.R1.H2 and R1.H2.R1.H2.R1.H2. They supply the denominator families and include stronger intermediate lemmas. The new file must use the new parent module and its exact H2 declaration.
