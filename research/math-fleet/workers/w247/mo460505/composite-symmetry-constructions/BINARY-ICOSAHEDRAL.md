# The binary icosahedral group cannot act faithfully

A Steiner 2-(66,6,1) has no automorphism subgroup isomorphic to SL₂(𝔽₅), the binary icosahedral group. This is a separate exclusion from A₅, whose elements are represented by even permutations in the adjacent verifier.

Run `node binary-icosahedral.cjs` for the summary or append `--all` for the action-by-action obstructions. The program builds the 120 determinant-one two-by-two matrices over the field of five elements, their multiplication table, and all 76 subgroups by repeated closure under adjoining one element. The twelve conjugacy classes of subgroups give coset actions of degrees 1, 5, 6, 10, 12, 15, 20, 24, 30, 40, 60 and 120.

The scalar matrix −I acts trivially on a transitive coset action exactly when it belongs to its point stabilizer. The program tests this directly for every conjugacy class. In degree at most 66, only the transitive constituents of degrees 24 and 40 act nontrivially on −I. A faithful action must have at least one of these constituents. This necessary condition and the fixed-point count of one or six for order-five elements leave 78 degree-66 profiles.

The pair-stabilizer and exact-cover procedure in `ALTERNATING-FIVE.md` applies with group order 120. The order-three and order-five subgroups are Sylow subgroups, so using one representative subgroup at either order covers its conjugacy class. For 75 profiles an explicit direction pair cannot belong to any compatible block orbit. In each of the three remaining profiles the complete set of admissible columns leaves a pair class uncovered. The final searches each stop at their first node. The receipt lists the 78 independent profiles. The argument uses necessary conditions for a faithful action throughout.
