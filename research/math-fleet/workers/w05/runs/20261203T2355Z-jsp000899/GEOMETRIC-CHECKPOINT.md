# Third research checkpoint: exact family exclusions and structural reductions

Target: **JSP-000899 / Erdos1082.erdos_1082.parts.i**, the GLOBAL distinct-distance bound for arbitrary real planar sets with no three collinear. Owner: W05, generation 16, run `w05-e9b14dc2-20261203-justin-open`.

**The catalog problem is not solved.** There is no original-target Lean proof, official checker receipt, submission, merge, or prize claim. This checkpoint saves completed restricted mathematical results, exact computations, independent reviews, and a concrete continuation. The earlier checked `lean/HarborthMoments.lean` is a supporting polynomial lemma only.

## Results completed since ADVANCES.md

### Centrally symmetric sets of sixteen points

`gaussian_rectangles/central_symmetric_sixteen.md` proves that every centrally symmetric set of sixteen distinct real planar points with no three collinear has at least eight positive distances. Coordinates are arbitrary real numbers. The proof does not extend to asymmetric sets or to every cardinality.

The argument first obtains at least four diameter pairs from the known thirteen-point six-distance classification. It classifies the possible outer antipodal directions using Kneser's theorem and an explicit four-direction calculation. Five or more outer pairs are excluded by exact cyclotomic arithmetic. Four pairs reduce to a projective angular progression or two pairs of perpendicular lines. Exact rational-polynomial elimination rules out the inner antipodal pairs needed in either case. The regular-octagon degeneration is checked separately.

`theory/central-symmetry-review.md` records a separate review and reproduction of all four computations, including branch completeness, geometric meaning, exact polynomial identities, and real embeddings. The perpendicular receipt has a nondeterministic ordering of equal mathematical data; `gaussian_rectangles/check_perpendicular_receipt.py` checks its canonical sorted content. This is an ordinary proof with exact computational components, not a Lean verification of this geometric theorem. No novelty or priority claim is asserted.

The earlier `gaussian_rectangles/four_generator_theorem.md` also excludes all sixteen-site general-position linear images of the four-dimensional box, with independent review in `theory/four-generator-review.md`. The central-symmetry result now covers that sixteen-site family more generally.

### All subsets of two centered regular hexagons

Let U be the six sixth roots of unity and V=U union {0}. For every complex t, every general-position subset of 16 through 49 distinct physical sites in V+tV satisfies the distance bound. This includes arbitrary deletions, rotations, scales, and collisions among labels. `minkowski_eisenstein/centered_grid_proof.md` explains why the finite parameter decomposition covers all complex t and why it is enough to check even subset sizes.

The completed exact computation used 244,015 parameter cases: one generic case, 1,052 planes, 213,159 real quadratic-extension lines, and 29,803 rational cases. The 120 disjoint shards completed 1,989,925 fixed-size searches and 634,703,057 search nodes, finding zero candidate subsets and leaving zero parameter cases unresolved. The earlier interrupted streaming attempt is excluded from these totals.

The saved C++ source, exact generator, compressed input, shard manifest, controls, and receipts reproduce the computation. Root independently reconciled all 120 actual shard records against the complete input and reviewed the search and pruning. A separate agent regenerated the input and completed a monolithic replay with exactly the same counts. This result only covers the stated 49-label family. It does not prove the plane conjecture or bound all Eisenstein point sets.

The smaller uncentered U+tU family was also completely excluded: 97,936 cases and 454,860 search nodes. The earlier triangle-plus-hexagon and rotation-invariant-mask searches are retained with their own exact scopes.

### All subsets of two regular pentagons

Let U5 be the fifth roots of unity. For every complex t, every general-position subset of 16 through 25 distinct physical sites in U5+tU5 satisfies the distance bound. `minkowski_pentagons/proof.md` reduces all parameters to exact strata over Q(sqrt(5)).

All 42,661 cases completed with undefined-behavior sanitization: one generic case, 444 planes, 31,985 real quadratic-extension lines, and 10,231 rational cases. The search made 1,279 fixed-size searches and visited 15,313 nodes, with no candidate or unresolved case. Independent field-coordinate controls checked all 300 pair distances and 2,300 triple determinants at four parameters, together with 40,401 field-element square/sign controls. A separate reviewer checked the field-square completeness argument, normalization, physical embedding, generated input, and reproduced the scanner output exactly. The larger centered-pentagon family is a new active calculation, not included in this completed result.

### All-scale results over Q(sqrt(-3))

`gaussian_rectangles/ramified_three.md`, independently checked in `theory/eisenstein-ramified-review.md`, proves the full distance bound for sixteen through nineteen sites in K=Q(sqrt(-3)) at every coordinate scale. Reduction at the ramified prime sqrt(-3) gives only three residue classes with disjoint internal and cross-class squared-distance palettes. Exact incidence inequalities exclude every possible largest class at sixteen sites. At eighteen sites only three classes of six remain; the three-value internal case forces a regular hexagon, and the four-value case saturates the bisector incidence count. Saturation makes every site a diameter endpoint, hence a convex-hull vertex, contradicting the convex-polygon bound. The odd cardinalities follow by deletion.

`theory/seven-eisenstein-sites.md` additionally proves that seven general-position K-sites need at least five distances. It combines the published Lan–Wei seven-point classification with an exact all-real extension test for five vertices of a regular hexagon. The primary source's exceptional configurations are ruled out by irrational squared-length ratios, a forced square, or explicit collinearity. This gives the full K-plane bound at twenty and twenty-one sites as well. The twenty-two-site extension is being documented separately and is not needed for the completed scopes above.

These all-scale results supersede the remaining dyadic sixteen-site branches below. They do not prove the unrestricted real-plane statement or the K-plane statement at every cardinality. No novelty or priority claim is asserted, and these geometric theorems have not been checked in Lean.

### Earlier dyadic reduction and small exact classification

`theory/eisenstein-rigidity.md` records the earlier necessary dyadic pattern: a hypothetical sixteen-point seven-distance K-counterexample would have four residue classes of four sites, with a total internal palette of two or three values. The prime-three argument above has now excluded all such hypothetical configurations. The earlier reasoning and its receipts are retained for review.

The derivation combines exact isosceles-triangle counts with classifications of small distance sets in K. The new five-site classification enumerates all 124 surjective three-color complete-graph types modulo vertex and color permutations, excludes every positive-dimensional component by zero-length/equality/collinearity conditions, and solves all remaining rational possibilities. There are nine positive distinct rational candidate parameter pairs; exactly one realizes in K in general position. It is a regular hexagon with one vertex deleted, with squared lengths in ratio 1:3:4. The eleven exterior sites required by a largest residue class of size five would all have to lie on six reflection axes already carrying five seed sites; no three collinear allows only seven exterior sites on those axes. This excludes that residue pattern.

`gaussian_rectangles/eisenstein_k5_review.md` records an independent replay, an expansion to all 55,980 surjective labeled edge words, and checks of the algebraic and geometric completeness. A separately completed two-block elimination is saved in `theory/eisenstein-two-blocks.md`; it is unnecessary for the shorter prime-three proof. The computational classifications are not Lean certificates.

### Completed centered-pentagon and partial-Harborth searches

The centered-pentagon 36-label construction `(U5 union {0}) + t (U5 union {0})` was completely searched at every complex parameter for every relevant subset size. Its 456,028 exact cases required 5,489 fixed-size searches and 101,209 nodes, with zero candidates or unresolved cases. The saved source uses a 128-bit distance palette and includes controls that distinguish high and low palette bits. An independent sanitizer replay matched the result. The independent mathematical review is pending at this capture; see `centered_pentagons/proof.md` and `receipts.json`.

`harborth_triangles` records the completed search of sixteen-, eighteen-, and twenty-site subsets of `H8 + t U3` lacking a complete translated H8 cluster. It covered 125,526 exact parameter cases and 1,281,520 nodes, finding no candidate. The prior H8-containing theorem covers the complementary cluster-containing cases through twenty-four sites, so the two stated arguments together exclude the full family. The independent mathematical review of this new computation is pending at this capture. All-coordinate parameter coverage and bounded label-family scope must both be retained.

### Additional exact construction exclusions and source checks

The `theory` directory preserves separate exact results for square sums, mixed octagon templates, inversion of seven triangular-lattice seeds at every real center, and stereographic projection of three polyhedral vertex sets at every sphere pole. These exclude their stated construction families only. The square-sum family has sharp minimum thirteen distances in general position, with an exact algebraic witness for that minimum; it is not a counterexample to the prize problem.

`theory/global-distance-criteria.md` contains the reviewed distance-separation inequality and valued-field criteria. Its source-convention check explicitly handles positive pinned distances and the singleton induction case. The abstract seven-distance metric countermodel shows why the top residue counts alone cannot prove the Euclidean claim. None of these notes asserts a general real-plane proof.

## Verification and reproducibility

`CHECKPOINT-3.json` binds the captured text files and compressed inputs by SHA-256. Each completed computation has a local recipe and its own source/input/output bindings. Search executables and caches are not needed in the repository; regenerate them from the saved sources. The shared Lean runtime remains pinned as described in `lean/checker-receipt.json`; no unchanged helper was rechecked for this checkpoint.

The complete centered-hexagon input has raw SHA-256 `a01e966fdf421789c84a06e83456da785bcd316ce97079c3219162014afc7792` and gzip SHA-256 `88c0ab14a1ee0f99c85d6688ec19b2af21b54d4edf1bfa5fdb16713e93d6fb62`. The pentagon input has raw SHA-256 `44fc40f40061dd6dc1ab1c18ed93e71026db20ca0738cf567146f430e63284e6` and gzip SHA-256 `38e3744a7cd14a19ac6cb45e3c9864f43d3b4333bf176afbed4b943aec7b47b4`.

## Next active work and acceptance gate

The disjoint active investigations are a 32-label centered-triangle sum with H8, extension of the prime-three arguments to larger cardinalities, and independent review of the newest exact searches. A complete finite counterexample must specify exact coordinates, prove pairwise distinctness and every nonzero triple determinant, and count the GLOBAL distance palette. Any positive result must cover all real planar finite sets, not just a construction or cardinality. Independent review, a faithful original-statement Lean proof, genuine checker success, fresh external ownership audit, and the current prize-specific submission rules remain prerequisites to publication as a solution. A research commit does not satisfy those prerequisites.
