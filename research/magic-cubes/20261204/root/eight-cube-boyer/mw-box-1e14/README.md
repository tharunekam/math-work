# Finite Boyer coefficient search through 10^14

Assume the all-height three-class certificate of the sibling Mordell–Weil sieve, with modulus M=1,352,045,494,800. Write n=c+Mt, where c is the zero vector or one of the first two basis vectors. For the coefficient bound |nᵢ|≤100,000,000,000,000, every one of the three offset boxes is exactly −73≤tᵢ≤73. The code checks each endpoint with BigInt. This covers all (200,000,000,000,001)⁴ vectors in the original basis box.

For each center, the search first enumerates all t modulo q for q=17,23,29. At each supporting prime it tests the full reduction coset of n modulo Mq by projection onto H/(Mq)H, using the notation of the sibling certificate. It traverses every bounded offset with an allowed residue modulo 17 and then looks up its residues modulo 23 and 29. These stages leave 6,381,511, 74,508, and 2,813 actual coefficient vectors respectively.

Direct reduction of those remaining vectors at p=127,157,181,223,283,313,337,349,379 leaves exactly (0,0,0,0), (0,1,0,0), and (1,0,0,0). Their affine cube rows are the two originally retained rows; the zero vector is the point at infinity. The source accepts signed coefficients in every direct test and checks finite-field periodicity using the actual orders of the generator translations on each quotient.

Two exact finite-curve implementations produced the identical raw receipt. The standalone program evaluates Weierstrass slopes in one mode and homogeneous chords/tangents on the original Fermat cubic in the other.

    node finite-box.cjs weierstrass > run1.json
    node finite-box.cjs fermat > run2.json
    cmp run1.json receipt.json
    cmp run2.json receipt.json

The all-height premise is certified in the separate five-file tree with Git object ID `ace7a06c978967ce75f6d7ee5eae7b08651c16be`. This additional box computation imposes no upper bound on the roots of other completions.
