# Second research checkpoint

The original JSP-000899 / Erdős 1082(i) problem remains unresolved. These results are restricted mathematical statements and finite computational exclusions. No priority, prize, original-target Lean verification, or upstream acceptance is claimed.

## Reviewed all-order geometry

The following arguments have separate written mathematical reviews with their exact source hashes.

- If m≥7 is coprime to 30, a no-three-collinear planar set containing a complete regular m-gon and having at most 2m+1 points satisfies the conjectured half-distance bound. All additional points are arbitrary. The prime-order proof uses Galois conjugates of squared chords to restrict a possible signed radius, then proves equality of any new distance palettes forces the same radius. The coprime-30 extension uses an explicit argument about conjugates indexed by the Chinese remainder theorem. Sources: `dihedral/prime_core.md`, `dihedral/regular_core_coprime30.md`; independent reviews in `eisenstein/ring_proof_audit.md` and `eisenstein/coprime_core_audit.md`.
- The bound holds for a union of two complete regular polygons with equal order and distinct centers, if the union has at least 16 points. It also holds for orders n and n+d whenever d≥1 and n≥2d+5, with arbitrary centers. Radii, rotations and overlaps are allowed. The proof constrains the Fourier coefficients of one polygon on the reflection axes of the other. Source: `dihedral/nonconcentric.md`; separate review in `eisenstein/ring_proof_audit.md`.
- For any odd m≥5, a set containing a regular m-gon and having at most (m+1)/2 distances is contained in the polygon plus its center. The proof is a uniform cyclotomic nonsquare argument. The m=13 case was already proved in a recent preprint; no novelty is asserted. Source: `eisenstein/odd_polygon_extension.md`; independent review and prior-work audit in `theory/prior-work-update.md`.

The exact computational regular-polygon extension proof separately covers every order 8 through 32, including orders divisible by 2, 3 or 5. See the updated geometric argument and execution receipts. Neither this nor the all-order statements assumes that every possible counterexample contains such a polygon.

## Harborth seed

Exact real algebraic enumeration and moment identities exclude every counterexample with at most 25 points that contains a similar copy of Harborth's eight-point configuration. A larger set with at most ten distances has at most ten sites; with at most eleven distances it has at most twenty. The common-distance subsets and all allowed extra pair lengths were checked exactly. The one-old-distance case uses the first four moment identities and a six-pair nonvanishing calculation. Sources and exact records are in `theory/harborth-extension.md`, `theory/harborth_old_hits.py`, `theory/harborth_old_hits.json`, and `harborth/moment_certificate.py`.

These are calculations for a specified seed, not a classification of all planar point sets. The ten-point construction in that report has ten distances and is not a counterexample to the conjecture.

## Expanded lattice checkpoint

The frozen `eisenstein/checkpoint_220_2400` directory excludes every cardinality at squared lattice diameter at most 220. It also excludes every 16-point seven-distance candidate at squared diameter at most 2400, plus the two additional tested diameters 2821 and 3367. Commands, immutable versions, source and executable hashes, complete endpoint logs, and independent small-instance controls are included. Larger diameters and nonlattice configurations remain open.

## Prior work and future search

A fresh primary-source audit found Alon Amit's computer-assisted preprint claiming the unrestricted maximum cardinality of a seven-distance planar set is sixteen. Its m=13 extension lemma and convex-hull restriction precede parts of this research. We read its scope but have not independently rebuilt its full computation; see `theory/prior-work-update.md`. It neither exhibits a general-position counterexample nor settles the all-cardinality target.

Further research is testing Minkowski sums of two independently rotated templates: two squares, an unequal rectangle and square, and an equilateral triangle with a hexagon. These allow nonpolygonal configurations outside the previously excluded families. Any numerical candidate must be verified with exact coordinates, all triple determinants, and global distance count before a solution claim.

The Lean directory, if present, concerns only a supporting moment-uniqueness lemma. Its actual receipt determines its check status. It is not the canonical original statement and must not be submitted as a complete solution.
