# Fourteen-site, seven-distance cores inside seventeen or eighteen sites

Any plane set of seventeen or eighteen sites containing fourteen sites with at most seven distances satisfies the finite rare-distance assertion. In particular, a seventeen-site counterexample must have eight distances and the graph of its diameter must have vertex-cover number at least four. These are ordinary mathematical consequences of the cited classification and explicit exhaustive rational search. This is not a stock Lean receipt for the unrestricted seventeen- or eighteen-site statements.

For a seventeen-site counterexample the pair bound gives at most eight labels. For an eighteen-site counterexample it gives at most nine. The fourteen-site input necessarily has exactly seven labels; Amit and Claude (Theorem 22, hexagon:2610.00534v3) show that it is a regular 14-gon, the regular 15-gon minus a vertex, the regular 13-gon with its center, or one of 81 lattice sets. Every lattice type occurs among the fourteen-site subsets of the three specified shapes E1, E2 and F, by the classification and its extension table (paper pp. 15–17). The three polygonal alternatives put at least 13 sites on one circle; this exceeds two thirds of both 17 and 18. Apply the W50 all-cardinality two-thirds theorem in its mathematical form. The integrated Lean check is separate.

## Exhaustion of lattice extensions using at most eight distances

Each fourteen-site lattice core has the same seven squared labels 1,3,4,7,9,12,13. Any additional site in a configuration with at most eight labels has at most one new squared distance to the core. All its neighbors at that new distance lie on one circle. Across E1, E2 and F at most six sites lie on a circle and at most four on a line. To verify the bounds, enumerate each noncollinear triple and its rational circumcenter and each pair and its line; smaller incidences already meet the bound. Thus at least eight core sites have old distances to the outsider, including three noncollinear sites.

For each noncollinear triple p,q,r of the relevant template and each assignment of three old squared labels s_p,s_q,s_r, the differences of the squared-distance equations are two independent linear equations in the outsider's triangular coordinates. Solve by Cramer's rule over the rationals and check the first squared length. Each actual outsider is therefore in the resulting finite list. For each marked core, retain exactly the points that use at most one new label and are outside the chosen core. Enumerate subsets, permitting at most one common new length on *all* edges including between new sites. The code reduces rationals by their greatest common divisor, uses no approximations, and checks integer distance products for exact representation.

|template|marked fourteen-site cores|candidate positions before core filtering|marked 17-site extensions|marked 18-site extensions|marked 19-site extensions|
|---|---:|---:|---:|---:|---:|
|E1|120|214|1,338|637|121|
|E2|120|214|1,224|606|120|
|F|15|201|90|30|3|

Every one of the 2,652 marked seventeen-site extensions and 1,273 marked eighteen-site extensions has at least four rare distances. In the seventeen-site list the maximum multiplicity is at least 30 in every case. The marked counts deliberately retain embeddings and overlap between templates. The program extends through every possible cardinality; these template searches have no continuation beyond nineteen. There are also 244 marked nineteen-site extensions, all with at least four rare distances, under the explicit eight-label bound.

## The ninth label on eighteen sites

If there are nine labels and at most one rare distance, the pair budget forces a singleton diameter and eight labels of multiplicity exactly 19. On each eligible fourteen-site lattice core every one of its seven labels occurs at least twice (verified by the same enumeration in the receipt). Thus at least one endpoint of the singleton is outside the core. Delete that endpoint. The surviving seventeen sites still contain the fourteen-site core and use at most eight distances. One such distance occurs at least 30 times there, whereas the original eighteen-site palette has no distance of multiplicity above 19. This is impossible.

Finally, on seventeen sites at most seven labels are impossible since the maximum size of a seven-distance set is 16. If the diameter graph were covered by at most three vertices, delete these vertices and choose fourteen of the remaining sites. The entire diameter disappears, leaving at most seven labels, exactly the case just settled. A counterexample on seventeen sites must lack every such small cover.

## Source and reproducibility

The original configurations, classifications and their authorship come from Alon Amit and Claude, *The Largest Planar Seven-Distance Sets*, Theorems 1, 16, 22 and 28, version 3. https://hexagonmath.org/pdf/2610.00534v3

Run `node search.mjs` in this directory. It reads the named integer templates from the neighboring finite-sixteen certificate and reproduces `counts.json`. The known fourteen-site geometric classification and the W50 circle result enter the mathematical proof separately from this exact finite computation.

## Independent integer-grid proof

Every rational candidate with at least eight old distances must in fact be integral in the triangular lattice. To see this, write it as (A/Z,B/Z) in lowest common terms. For any prime p dividing Z, the integrality of one old squared distance forces Q(A,B)=0 modulo p. The pair is nonzero mod p. There are no projective zeros for p=2 or 5 (enumerate the residues); for p=3, A=B mod 3 with A nonzero. Then Q(A,B) is 3 mod 9 while 2A+B and A+2B vanish mod 3. Subtracting a lattice point cannot remove this obstruction modulo 9. For p≥7 the map (A,B)↦(2A+B,A+2B) is nonsingular modulo p. Subtract the integral squared-distance equations at any two old neighbors. All the old neighbors lie on one affine line over F_p, namely (2A+B)a+(A+2B)b=constant modulo p. Each template is contained in the five-by-five integer box from −2 to 2, which injects modulo p. Every such line contains at most five template sites, even if vertical. This contradicts eight old neighbors. Thus Z=1. At least one old squared distance is at most 13, so Q(a,b)≥3a²/4 and ≥3b²/4 for the displacement give the conservative absolute coordinate bound 7. As a separate verification, grid.mjs enumerates every integer site in this box and then every Boolean subset of possible additional sites. All counts, minimum rare counts, and minimum peak frequencies agree with the rational triple solver for every size in all three templates.
