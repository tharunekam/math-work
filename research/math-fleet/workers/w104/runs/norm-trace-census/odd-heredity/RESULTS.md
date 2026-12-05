# Original fibres for inverse-ground shifts of order five or seven

Put q=2^(hg), where h=5 or 7. Let d_j be the unique exponent modulo q²−1 that is 1 modulo q+1 and −2^(gj) modulo q−1. Each d_j is a permutation exponent; its inverse is d_(h−j). Differential uniformity is measured at increment one. The two permutations have identical complete spectra. Indeed, for any nonzero output y of the d derivative, scaling x^d by 1/y sends its input fibre bijectively to an inverse-permutation fibre at output y^(−1/d). This association permutes the nonzero targets. Zero has an empty fibre for each permutation.

| h | g | Bounds for j=1,…,h−1 | Evidence |
|---|---|---|---|
| 5 | 1 | 4,6,6,4 | Exact full counts |
| 5 | 2 | 12,10,10,12 | Exact full counts |
| 5 | 3 | 14,16,16,14 | Exact full counts |
| 5 | 4 | ≥20,≥12,≥12,≥20 | Explicit peak fibres from the quadratic subfield |
| 5 | 5 | ≥10 for all four | Original fibres |
| 5 | 7 | ≥12 for all four | Direct ten-point orbit and two additional inputs in E |
| 5 | 8 | ≥12 for all four | Original fibres |
| 7 | 1 | 8,8,6,6,8,8 | Exact full counts |
| 7 | 4 | ≥16,≥14,≥16,≥16,≥14,≥16 | Original fibres and degree56-complete-binary.json in the earlier quintic/original packet |

In degree 30 the direct exponents are 536723452 and 535805920. Exactly 910 of the 2^30 targets attain 14 inputs in the first case, and exactly 180 attain 16 inputs in the second. Each histogram sums to 2^30 and its weighted sum also equals 2^30. The full histograms and attaining inputs are in degree30-spectra.json. To reproduce them, compile full_spectrum.cpp with a C++17 compiler and optimization and run the executable with arguments 3 5 1 and 3 5 2. The program takes both ground coefficients in the polynomial model chosen in the output, partitions the imaginary input coefficient into Frobenius orbits, and enumerates all real input coefficients modulo exchanging x and x+1. For each representative it rotates to every input-coefficient conjugate for which the imaginary output coefficient is its orbit minimum. Recording these fibres and weighting each canonical output coefficient by its orbit length gives the whole spectrum. A second traversal recovers original points at the maximum. A direct independent tower exponentiation checks each point. small-spectra.json holds the smaller exact results. The small-census.mjs script recomputes them directly.

The two-point gains for degree 56 relative to the fourteen-point fibres, and for degree 80 relative to the ten-point fibres, use original inputs in E=GF(2^(2g)). On E, d_j restricts to −2^g because the ground residue reduces to −1 modulo 2^g−1 and the unit-circle residue to one modulo 2^g+1 (h is odd). For nonzero y and x outside {0,1}, its derivative therefore gives the Artin–Schreier equation x²+x=y^(−2^g). The two E solutions, where present and distinct from the existing points, enlarge the same physical fibre. The bits in binary-packets.json give every point and independently verify its original power derivative. In degree 80, j=2 and its inverse both have at least 32 distinct targets with at least ten inputs, including at least 16 with twelve or more. Each base output has a Frobenius orbit of length 16. The additional ten-point packet uses a disjoint orbit in the same binary basis.

## Transfer to infinitely many degrees

For each row at g0 and each positive odd s coprime to h, the bound at j'≡sj modulo h in that row holds at g=g0 s for d_j. Indeed, q0=2^(h g0) satisfies q0−1 dividing q−1 and q0+1 dividing q+1. On the subfield of size q0² the first CRT condition is therefore inherited, and the ground residue reduces to −2^(g0 j'); these CRT conditions uniquely specify the restricted exponent. All original input pairs in that subfield persist. For example, for every odd s coprime to five, the four order-five shifts at ambient degree 30s have at least 14 inputs, and the shifts for which sj≡2 or 3 modulo five have at least 16. The upper bounds claimed as exact in the table apply at the displayed base degrees.

Run `python3 ../quintic/original/verify_binary.py binary-packets.json` for 276 original derivative values. Recovered fibres give unconditional lower bounds; exhaustiveness at degree 30 comes from the full-field enumeration described above.

## Reconstructing the exact restricted peaks

The earlier quadratic-subfield output count can be made constructive on every original point. With the notation and complete counting formula in ../quintic/GENERAL-ODD.md, choose a trace-one element η in k, let w²+w=η, and choose u in k with u²+u=C+η. Write the squared target as Y=p(u+w). For each counted (r,W) put T=rW. The unique original input is the square root in L of (u+w+T)/(W+T). The separate inputs in E are checked directly. The two ground coefficients of the output identify a specific target. The original permutation and its inverse are then transported to a single ordinary binary polynomial basis and re-evaluated.

In dimension 40 at j=1, eight distinct targets outside k in E attain the restricted peak 20. At j=2, sixteen such targets attain 12. In dimension 24 for h=3, g=4, j=1, eight such targets attain 14. The reciprocal exponents have the same target counts since the correspondence y↦y^(−1/d) preserves E and k. These are exact maxima on E outside k and lower bounds over L. In particular the order-three shifts at ambient degree 24s have at least 14 inputs whenever s is odd and coprime to three. The two order-five shift pairs at degree 40s inherit the bounds 20 and 12 with the orientation rule above. Run `node reconstruct-peaks.mjs` to reproduce the counts, the point sets and the field conversions, or the independent binary verifier on peak-binary.json for all 92 original values.

## Degree 70

The two degree-70 direct searches, at j=1 and 2, each recover ten points in the original relative tower. Two additional points in E solve the Artin–Schreier equation at each common output. Direct evaluation in the binary modulus listed in degree70-binary.json gives twelve original inputs at both exponents and at both reciprocal exponents, 48 values in total. These bounds persist at degree 70s for each odd s coprime to five. The raw tower points are kept as decimal strings to avoid loss of integer precision.
