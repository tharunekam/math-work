# Root review of the finite-cardinality result

The completed ordinary, computer-assisted argument establishes the sharp lower bound of eight distinct positive distances for sixteen or seventeen distinct points of the real Euclidean plane with no three collinear. It does not prove the all-cardinality target `Erdos1082.erdos_1082.parts.i`, and it is not a complete Lean proof.

## Coverage and the two missing patterns

The proof uses the **published candidate upper bound of 228** from Szöllősi and Östergård, *Constructions of Maximum Few-Distance Sets in Euclidean Spaces*, Table 9 and Proposition 12 ([DOI](https://doi.org/10.37236/8565)). That enumeration is an external computational prerequisite. This run reconstructs 228 real witnesses and distinguishes them by exact integer invariants; it does not independently repeat the publication's entire candidate generation. The distinction matters because any valid real distance pattern is a candidate, whereas one concrete realization would not suffice to exclude all other realizations of its pattern.

I independently checked the new pair of matrices using all 3,570 symmetric three-by-three minors of each full Gram matrix. Normalizing their sixth squared color to one gives the rational ideal

\[
x_3^2-4x_3+1=0,\quad x_0=3,\quad x_1=x_3+2,\quad x_2=4-x_3,\quad x_4=2.
\]

The real root \(x_3=2-\sqrt3\) gives six distinct positive colors. The supplied explicit Cartesian witnesses independently establish positive semidefiniteness and reality. Saturating by all nonzero colors and pairwise color differences leaves this nonempty real solution. The independent exact integer invariant gives 228 distinct values across the old and new rows. See [the root calculation](../ten_cores_final/independent_missing.json) and [the independent coordinate audit](missing_patterns.json).

The two new matrices each force three distinct apices onto a single perpendicular bisector in every injective planar realization. Searching the same elementary obstruction across all 228 patterns gives 203 such exclusions. The direct checker `root_partition.py` reconstructs each symmetric color matrix from the canonical 45-digit word, enumerates every possible base, and checks three different apices. It does not use the Lean code's pair-index function or its embedded witnesses. Its exact residual rows agree with the independent agent audit.

## Sufficient geometric dependencies

After those 203 exclusions, the ten previously reviewed Gram exclusions leave twelve dense cyclic patterns and three pentagon patterns. The partial-cyclic-isometry lemma forces nine cocircular sites or a full regular pentagon in every general-position realization of those fifteen patterns. The reviewed nine-circle and pentagon obstruction theorems then exclude their extension to sixteen sites with only seven distances. The [dependency addendum](simplified_dependencies.md) records the precise disjoint row partition. The square and eight-circle theorems are valid separate research results but are unnecessary here.

For the diameter reduction I reviewed the exposed-endpoint argument, the thrackle structure, and the minimum vertex cover construction. An odd cycle with leaves has a cover no larger than a matching: choose every leaf-bearing cycle vertex, match it to one of its leaves, and use equality of matching and cover sizes on the remaining disjoint paths. With at most thirteen endpoints, this gives a cover of at most six. The bare thirteen-cycle is the one extra case, and its rigidity to a regular thirteen-gon is established by the exact binary-word certificate below. The nine-circle theorem then excludes it. The convex equality classification makes a hull of fourteen or fifteen sites cocircular, so the same nine-circle theorem excludes those hulls as well.

I reran `diameter_ten_core/cycle13.py` to a new output file and obtained a byte-for-byte match of the frozen receipt. The calculation checks all 8,190 nonconstant binary words, using exact cyclotomic reduction and outward integer intervals. I reviewed the closure polynomial, division by the endpoint factors, the star's turn number, and the integer trigonometric remainder bounds. The frozen output certifies 8,459 intervals with maximum subdivision depth three; it is an ordinary exact-arithmetic computation, not a Lean kernel certificate. See [the diameter proof](../diameter_ten_core/reduction.md) and `../diameter_ten_core/root_replay.json`.

Deleting the at-most-six-site diameter cover produces a ten-site set with at most six distances. Coverage and the pattern exclusions contradict its existence. Deleting one point proves the seventeen-site case. Regular sixteen- and seventeen-gons attain eight distances and have no collinear triple, establishing sharpness.

## Scope of the checked artifacts

The computational and mathematical reviews described above support the finite theorem with its stated published-enumeration prerequisite. They do not establish novelty against every unpublished project, a prize award, upstream acceptance, or a verified Lean statement for the whole theorem. The original global target remains unsolved. Separate arithmetic work through twenty-nine sites over the Eisenstein field has its own hypotheses and audit receipts; it cannot be substituted for unrestricted real coordinates.
