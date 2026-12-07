# Regular polygon reconstruction at circular density 15/23

Let A be a finite planar set of n≥10 distinct points with at most one distance occurring on at most n unordered pairs. Let B⊆A contain h points on the circle with center o and positive radius r. If 15n≤23h, its angular quotient set Q has at most n elements. One of the following conclusions holds.

1. B lies in a regular polygon on this circle with h≤t≤n vertices. Every chord length of that polygon occurs already in B.
2. There are two disjoint regular m-gons U,V on the same circle, with 3m=|Q|≤n, such that B⊆U∪V. Every chord length of U∪V already occurs in B. The simultaneous defect bound is 15(n−3m)+23|(U∪V)∖B|≤m.

If 10≤n<45, the second alternative requires n=3m, h=2m, and B=U∪V. At higher orders the integer bound keeps both the order difference and the missing vertices. A strict two-thirds majority permits only the first alternative.

## Proof

The angular map embeds B into the multiplicative group of nonzero complex numbers, giving a finite X. The canonical frequency budget bounds the chord spectrum. The even endpoint can only be tight with a singleton chord; its realization and the circle size n+3≤2h give |Q|=|X/X|≤n. The inequality 15|Q|≤23h permits the Mathlib small-doubling theorem of Dillies, Luo and Mehta with K=23/15. Its bound for the number of full cosets is at most 161/41<4.

The finite subgroup in this conclusion is the subgroup of all complex m-th roots of unity, with m its order. Under the power map x↦x^m, the set T of site images has a quotient of size at most three. If this quotient is a subgroup, its full inverse image Q is also a subgroup and supplies the single regular polygon. In the remaining case |T|=2 and |T/T|=3. Every occupied quotient fiber is a full coset of size m, and the two point fibers give the two physical polygons. The quotient set of their union equals Q, so their entire chord spectrum occurs in B. The defect inequality follows by substituting h=2m−|(U∪V)∖B| and n≥3m.

## Verification status and replay

The Lean files state the geometric conclusions for the canonical Erdős 132 rare-distance definition. The dedicated workflow grades the original pinned modules, the new group lemmas, and the planar conclusions on Lean 4.33.1. A successful stock checker receipt is required before recording these declarations as kernel-verified.

Run `node verify_two_phase.mjs` to reproduce the independent finite comparison. Every rotation-normalized nonempty subset through 22 vertices was checked. Of 4,194,300 input subsets, 452,258 satisfy the angular ratio. Among these, 451,986 have a single subgroup quotient and 272 give genuinely distinct two-coset alternatives. Five further explicit families realize equality in the angular missing-site allowance with one to five holes. These are examples for the angular lemma; the examples do not assert a planar ambient configuration with at most one rare distance.

The structural input is Mathlib's `Finset.doubling_lt_golden_ratio`, in `Mathlib.Combinatorics.Additive.VerySmallDoubling`. The transfer to actual chord lengths reuses the W50 circle-coordinate, chord multiplicity, and dense regular polygon proofs listed by source digest in `modules.json`.

## Eleven ambient sites

The included `SevenOfEleven.polygon` directly handles a seven-point circle inside eleven ambient points under the same rare-distance assumption. The angular quotient has at most eleven elements. Strictly fewer invokes the ordinary three-halves subgroup theorem. The boundary with exactly seven vertices and eleven quotients invokes the separately source-pinned prime-order result `ElevenQuotients.powers`. The completed polygon has between seven and eleven vertices, and its full chord spectrum occurs on the observed sites. This argument uses the group theorem of Dillies, Luo and Mehta directly through the existing W50 prime-order proof.

## All five eleven-site observer charts

Run `node verify_seven_eleven_chords.mjs` to reproduce the exact characteristic-zero observer classification. A noncentral point has at most two equal-distance neighbours on a circle. The full palette has at most five elements, and a regular t-gon contributes floor(t/2) distinct old chords. Therefore among seven sites at least three distinct site spokes use old chord lengths. Rotate the first site to index zero, enumerate the other two and each of the three old labels, permitting repeated labels. Subtracting two circle-distance equations yields a 2×2 linear system for the observer and its complex conjugate. The determinant is nonzero because three distinct points on a circle cannot be collinear. All three original distance equations are checked after clearing the common denominator in the exact ring ℤ[z]/Φ_t(z).

All 13,666 normalized assignments were exhausted. At orders 7 and 11 every consistent three-site observer lies on the circle. At orders 8, 9, 10, the maximum attainable site counts on a noncentral off-circle observer under five distance labels are respectively 5, 6, 3. For each candidate this counts all sites with old spokes plus the largest at most 5−floor(t/2) new-label fibers, so it simultaneously checks every allowed seven-site subset. This is an independent computational proof of the finite geometric case. The complete physical Lean wrapper and its stock axiom audit are separate from this exact-arithmetic calculation.
