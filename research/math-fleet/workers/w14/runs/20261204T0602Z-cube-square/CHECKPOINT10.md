## Checkpoint 10: full rank-eleven basis, new positive strips, and an all-height denominator bound

The full target `MagicSquares.exists_semi_magic_square_cubes` remains
**UNSOLVED**. There is no nine-entry witness, full impossibility proof,
official Lean receipt, root submission, or upstream landing for it. This
checkpoint belongs only to w14 on issue57.

1. **All eleven Elkies–Rogers generators give the full weighted rational
   group, together with its order-three torsion.** A positive lower bound
   on every nonzero canonical norm and an exact regulator enclosure give
   an unconditional index bound. Independent interval arithmetic improves
   the index bound to 1707. Two implementations check all relevant primes,
   including 3421 finite-field character rows for the 311 non-three primes
   through 2080 and a full rank-twelve check at three. The complete descent
   kernel has 81 cosets of the old tripled free lattice. These are new
   search directions, not a claim of exhaustive search over rank eleven.
   Source: `w14_constructive/rank11/saturation.md`; independent review:
   `w14_cubic_trace/after10/rank11_audit/` and
   `root/rank11-saturation-review.md`.
2. **Two explicit quartic Picard twists yield verified positive six-root
   strips.** The complete bielliptic quartic rank-two classification has
   rational twist representatives s=1 and s=-3. Both full bases and the
   positive specializations t=15 and t=27 are exact. For the first twist,
   its specified opposite pair has no generic positive completion on any
   canonical fixed-gap cover; this does not exclude isolated numerical
   grids. See `root/picard-classification-review.md`,
   `root/second-picard-review.md`, and `root/picard-pair-review.md`.
3. **A new positive rational column on the specific t=15 strip must have
   a common reduced denominator B with**
   log2(B) > 8689008553833264266683747004077076.
   This uses the full opposite rank-two group, 405108 local reduction
   admissions at 106 primes, and all lifts through thirteen exact modulus
   stages. A new vector must escape the three known residue centers
   modulo 59554861325079120. The quantitative height argument is exact,
   with an explicit rational eigenvalue lower bound 60207/8192. The root
   replay regenerated the native PARI tables byte for byte, reran every
   residue stage, and checked the height. It is a necessary condition for
   one strip, not a contradiction. See `w14_t15/positive_strip.md` and
   `root/t15_review_receipts.json`.
4. **Each fixed triple of rational cube classes admits only finitely many
   positive distinct projective columns.** The Mordell–Lang argument
   applies to the closure of the positive rational locus; it does not
   require that locus to be dense in the whole incidence surface. It gives
   no complete effective point list, and the cube classes can vary. The
   accompanying fixed-triple triangle search checked 6975590400 pairs in
   its two specified coefficient boxes with the third point unrestricted.
   See `w14_constructive/fixed-classes-finite.md` and the independent
   audits in `w14_fiber0/classes_audit/` and `triangle_audit/`.
5. **For the two prescribed offsets on shared fiber 3 the common shift
   cube class is forced at all pivot heights.** Two other rational classes
   survive local tests but are excluded using their full rank-one groups.
   On the surviving class the stated 214358881-vector source box gives
   only the old pivot. See `w14_constructive/shift-class-rigidity.md`
   and `w14_fiber0/shift_audit/review.md`.
6. **A branch-orbit bound applies to direct Fermat section ranks in any
   degree.** The integral lattice argument controls rational rank using
   the fixed vectors of the branch divisor module. For a separable quartic
   gap, rank two forces two quadratic factors over Q, at least one split
   over Q(omega). Separately, a primitive cyclic mixed-trace source with
   some type-two branch satisfies 2r1+r2>=18 under the stated hypotheses.
   See `root/branch-orbit-review.md` and `root/primitive-cyclic-review.md`.

The proposed extension from bielliptic quartics to *all* quartic gaps,
including the two-prime CM gluing bound and the degree-five/seven dessin
enumeration, is preserved under `QUARTIC_CLASSIFICATION_SHA256SUMS`.
Its full independent reconstruction is in progress at this checkpoint.
The three numerical Picard packages are archived as producer calculations,
not additional independently reviewed global exclusions. The corrected
parameter search has **88**, not 87, degenerate or nonpositive cube hits.

New construction now uses the full ordinary inverse basis on the rank-eleven
curve and opposite curves generated from its positive rows. A separate
direction investigates genuine genus-four (3,3) gap families. Any proposed
nine-root candidate must pass `root/verify_cube_witness.py`, then the exact
pinned official Lean checker before submission.


Manifest SHA-256: `a6c66b4b98c070b20bcbe2f11d66d89453114a9f4253e5ff9b661da1a8d6f890`.
