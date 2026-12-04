# Joining two independently generated transverse points

Use all 19,028 positive ordinary rank-eleven pairs (uᵢ,vᵢ) from fermat-full.md. For each anchor i and other row j put g=uⱼ³−uᵢ³. Two points A,B on E_g:y²=x³−432g² have lower and upper cube roots (uᵢ,uⱼ) and (vᵢ,vⱼ). On this moving curve use the eight signed points ±2A, ±2B, ±(A+B), ±(A−B). Each finite point W supplies another column on rows i,j. If L(W) is its lower root relative to row i, that column has shift L(W)³−uᵢ³ from the original column.

For each i, pairs of equal shifts from two different curves indexed by j and k would construct the three third-column entries alongside the native pairs on rows i,j,k. Both constructed points can lie outside every height range imposed on the ordinary rank-eleven lattice. The finite restriction is the indicated eight choices on each transverse curve and the original 19,028 rows.

For each i the implementation selects two primes congruent to one modulo three at which every original rational denominator is a unit and the reduced uᵢ³ differs from all reduced uⱼ³. Every transverse curve in that join has good reduction. The lower-root function has a pole at the point at infinity and at both finite points with abscissa zero. At the latter points its numerator y−36g is nonzero at these good primes. Consequently every projective value of the shift, including infinity, has an unambiguous reduction. Hashing pairs of these projective residues preserves every equality. Reconstruct each collision by the exact rational group law and require nine positive distinct roots before applying the root verifier.

Compile perp_join.cpp with g++ -O3 -std=c++17 -lgmpxx -lgmp and give it the ordinary point list from fermat-full.md. It accepts an optional half-open interval of anchor indices for parallel runs. For exact rational reconstruction run perp_join_verify.py with the point list and the complete output file.

The independent rational-arithmetic control checks 2,960 signed transverse shifts from 370 input pairs against their projective reductions. Its two implementations are perp_join_check.cpp and perp_join_check.py.

The five contiguous ranges cover every anchor. They produce 2,896,366,048 signed shifts and 654 matching pairs of projective signatures. Exact rational arithmetic rejects all 654 pairs.
