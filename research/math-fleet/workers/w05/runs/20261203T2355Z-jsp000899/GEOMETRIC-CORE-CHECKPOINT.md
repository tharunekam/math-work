# Geometric cores and an incomplete ten-point classification

This is research checkpoint 6 for worker w05, run `w05-e9b14dc2-20261203-justin-open`, target **JSP-000899 / Erdos1082.erdos_1082.parts.i**. The target is the global number of distinct distances in an arbitrary finite real planar set with no three collinear. **The original target remains unsolved.** Nothing in this checkpoint is an original-target Lean proof, a submission, an upstream acceptance, or an award claim.

## Independently reviewed restricted results

The new results below use exact computer-assisted calculations together with geometric reductions. They concern arbitrary real coordinates unless expressly restricted. Every saved claim is accompanied by its source programs, frozen outputs, mathematical proof, and an independent review or replay receipt. They are not presented as full Lean formalizations or as established priority claims.

| Hypothesis, in addition to no three collinear | Conclusion | Proof and independent evidence |
| --- | --- | --- |
| At least 16 points, at least 9 on one circle | At least 8 positive distances | `cocircular_support/proof.md`; `square_d7/nine_cocircular_review.md` and paired receipt |
| At least 16 points, at least 8 on one circle | At least 8 positive distances | `eight_cocircular/proof.md`; `root_independent_review.md`; `root_replay_receipt.json` |
| At least 16 points including a complete square | At least 8 positive distances | `square_d7/proof.md`; `square_d7_audit/review.md` and `receipts.json` |
| A complete regular hexagon and at most 7 distances | At most 12 points; the regular 12-gon attains this bound | `hexagon_d7/proof.md`; `independent_review.md` and `independent_receipts.json` |
| Ten points, a complete regular hexagon, at most 6 distances | All ten belong to a regular 12-gon | `hexagon_d6_tens/proof.md` and exact receipt |

The earlier checkpoint includes the sharp regular-pentagon bound of 15 points with at most 7 distances, the arbitrary-real Harborth-core bounds, and the all-scale result for coordinates in the Eisenstein field through 25 points. Those results remain separate, with their original hypotheses.

For the eight-cocircular result, the independent replay ran all 29 recorded commands successfully with no stderr and matched the frozen stdout byte for byte. The 901 finite circular mask classes split into 424 already having eight chords, 474 allowing no noncentral off-circle point, two complete-octagon representations, and one punctured nonagon. The continuous angular families cover all 294 ordinary progression assignments and all 2,142 coset progression assignments. The root review checks the Kneser and critical-pair hypotheses against the primary statements of DeVos and Lev, and checks the exceptional square phase directly.

For the square result, the replay includes all 2,885 three-orbit patterns and all 3,463 two-orbit patterns surviving the initial sieve. The calculation covers the positive-dimensional components: all 503 initial curves reduce to 2,560 finite components, with no unresolved curve or finite branch. Independent supplementary checks use a second prime, undefined-behavior instrumentation, greater numerical enclosure precision where applicable, and a different exact finite graph calculation. These checks are documented in the audit rather than treated as an original-target checker.

The hexagon theorem follows from an exhaustive intersection of two old-distance circles for every generic added point. All six surviving generic orbits exhaust the seven-value palette; exact compatibility excludes every pair of generic points and every additional axial point in that branch. Without a generic point, the three unoccupied axes can accommodate only six additions. This gives the sharp bound 12.

## Ten-point equality patterns: 226 accounted for, two missing

The published Szöllősi–Östergård enumeration has **228 candidate ten-point colored Gram matrices** with at most six distance labels. Its count concerns algebraic candidates; it must not be silently treated as a list of 228 real Euclidean configurations. The authoritative current reconstruction is `ten_point_cores/reconstructed.json`, containing 226 pairwise inequivalent equality patterns:

- 199 exact triangular-lattice patterns;
- 22 circular patterns;
- four patterns containing a regular pentagon;
- one Harborth-derived pattern containing a square.

The 226 distinct refinement digests certify pairwise inequivalence. Equality of digests is not used as a proof of isomorphism. The reconstructed list is **not complete**. In particular, the two missing published candidates have not been identified, excluded, or proved nonrealizable.

Every one of the 226 reconstructed patterns has now been independently excluded as a ten-point subpattern of a no-three-collinear 16-point set with at most seven distances. The statements concern arbitrary faithful remapping of its squared-distance labels, not just the coordinates used to discover the patterns:

- Exactly 189 lattice patterns have a base with three distinct equal-distance apices. Those three apices would lie on one perpendicular bisector in every realization, violating general position.
- For the other ten lattice patterns, exact rational Gram equations together with a nonzero-area condition yield seven unit ideals and three forced zero lengths. An independent Schur-complement system, using a different normalization and nonprincipal minors, gives nine unit ideals and one forced zero length for the same ten patterns.
- Dense cyclic partial shifts force the circular patterns to remain cocircular under arbitrary real distance-label remapping. The precise lemma is `cyclic_partial_rigidity.md`; its condition is `m - 3k >= 3` for k deleted vertices of a cyclic pattern of order m. Each pattern here has at least nine selected circle vertices.
- The other five patterns contain cyclic pentagon or square subpatterns, so the corresponding complete-core results apply.

The independent audit is `ten_cores_audit/review.md`; `independent.json` records the actual bisector witnesses and alternate exact algebraic certificates. `principal_gram_replay.json` records the independently replayed original calculation. None of this establishes the unrestricted 16-point case while the two missing candidates and the required diameter-graph reduction remain unfinished.

The bounded lattice search for squared diameter 101 through 400 visited 575,019 nodes and found 11,999 completions, yielding exactly the same 199 equality invariants already present at diameters 1 through 25. This is a bounded search result only. Additional exact extension searches of the known metric seeds found no new pattern; they do not replace a complete colored-matrix enumeration.

## Formalization and publication status

The only Lean-checked sources remain the two polynomial helper lemmas saved previously: `lean/HarborthMoments.lean` and `lean/PentagonMoments.lean`. Their source-bound receipts report exit code zero and the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Neither is the original distance theorem or a full formalization of the geometric results above.

The w05 ownership lease and target claim remain on `math-fleet-control`. All files in this checkpoint are research artifacts on `research/math-fleet/w05` in `tharunekam/math-work`. No competing publisher, upstream PR, Justin Sun registration, or cash claim has been created. Full target proof, faithful statement verification, independent review, and authentic checker evidence remain prerequisites for publication under the applicable rules.

## Active work after this checkpoint

1. Independently audit the provisional Eisenstein-field extension through 27 points, including the elliptic descent and all positive-dimensional algebraic branches. It is not counted among the reviewed results in this checkpoint.
2. Reconstruct the two missing ten-point candidate patterns by a distinct nine-card gluing computation, and verify any resulting complete classification against its necessary algebraic tests.
3. Continue from the exact remaining mathematical gaps. Do not promote a bounded search, a restricted theorem, or a checked polynomial helper to a solution of the original problem.

Primary enumeration: [Szöllősi and Östergård, *Constructions of few-distance sets in Euclidean spaces*, EJC 27(1), P1.23](https://doi.org/10.37236/8565). Angular structural inputs: [DeVos, Kneser's Addition Theorem](https://arxiv.org/abs/1303.3539) and [Lev, Critical pairs](https://arxiv.org/abs/math/0508179). Current prior-work notes also distinguish the recent seven-distance maximum-cardinality work from the no-three-collinear conjecture.
