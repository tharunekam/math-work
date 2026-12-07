# Exclusion of F=161 with six holes on thirteen vertices

Write T=E−2H. A candidate has E=167 and T=155. The sharp order-ten bound T≤66 and its deletion consequences force three tight vertices and six canonically marked hole systems. The reduction is in `near-equality/`; its order-ten prerequisite is in `../../uniform-ten/signed-sixty-six/`.

Remove any two tight vertices. The remaining eleven-point template has 94 ordinary triples and two holes meeting at the third tight vertex. Removing that third vertex leaves a hole-free ten-point template W with E=65−z, where z is zero or one according to whether the original three tight vertices form a fork or an ordinary triple. Every outsider has degree between 18 and 21. Its degree excess above 18 counts ordinary triples it forms with the three tight pairs. Each of the three associated zero-one columns sums to 5−z. The argument and marked link degrees are given in `twelve-point-projections/README.md` and `marked94-projection/README.md`.

The full ancestry search gives 1,383 rooted orientations at E64 and 187 at E65, representing 99 and 29 distinct directed isomorphism types. The separate terminal implementation checks 5,627,064 fork-compatible choices across all 1,570 labelled inputs. Forty meet the three-column conditions. All 120 resulting hole-pairings contain an ordinary tetrahedron. A second pass on the 128 directed types leaves three assignments, nine pairings and zero survivors. The independent regular-nine check confirms all five E45 labels arising from 11,346 E30 eight-point parent types.

This excludes every member of the six-case roster. The original problem remains open. The finite search has exact computational receipts. The full Lean combinatorial proof is pending.
